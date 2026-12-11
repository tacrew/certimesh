// SPDX-License-Identifier: GPL-3.0-or-later
//! PLY (ASCII or binary) → `Mesh`, as `lean/Certimesh/Parse/Ply.lean` reads it, with the same
//! messages. See there for the format accepted.

use crate::parse::{Index, Mesh, parse_double};

#[derive(Clone, Copy, PartialEq)]
enum Ty {
    I8,
    U8,
    I16,
    U16,
    I32,
    U32,
    F32,
    F64,
}

impl Ty {
    fn of_name(s: &str) -> Option<Ty> {
        Some(match s {
            "char" | "int8" => Ty::I8,
            "uchar" | "uint8" => Ty::U8,
            "short" | "int16" => Ty::I16,
            "ushort" | "uint16" => Ty::U16,
            "int" | "int32" => Ty::I32,
            "uint" | "uint32" => Ty::U32,
            "float" | "float32" => Ty::F32,
            "double" | "float64" => Ty::F64,
            _ => return None,
        })
    }
    fn size(self) -> usize {
        match self {
            Ty::I8 | Ty::U8 => 1,
            Ty::I16 | Ty::U16 => 2,
            Ty::I32 | Ty::U32 | Ty::F32 => 4,
            Ty::F64 => 8,
        }
    }
    fn is_int(self) -> bool {
        !matches!(self, Ty::F32 | Ty::F64)
    }
    /// The value of `size` bytes (as an unsigned integer `bits`), exactly; `None` if infinite
    /// or NaN. Every value of these types is a double.
    fn decode(self, bits: u64) -> Option<f64> {
        let v = match self {
            Ty::I8 => bits as u8 as i8 as f64,
            Ty::U8 | Ty::U16 | Ty::U32 => bits as f64,
            Ty::I16 => bits as u16 as i16 as f64,
            Ty::I32 => bits as u32 as i32 as f64,
            Ty::F32 => f32::from_bits(bits as u32) as f64,
            Ty::F64 => f64::from_bits(bits),
        };
        v.is_finite().then_some(if v == 0.0 { 0.0 } else { v })
    }
}

enum Prop {
    Scalar(Ty, String),
    List(Ty, Ty, String),
}

struct Element {
    name: String,
    count: usize,
    props: Vec<Prop>,
}

#[derive(Clone, Copy, PartialEq)]
enum Format {
    Ascii,
    Little,
    Big,
}

#[derive(Clone, Copy)]
enum Use {
    Coord(usize),
    Corners,
    Skip,
}

/// The header's lines (CR before LF dropped), with where the data starts.
fn header_lines(b: &[u8]) -> Result<(Vec<String>, usize), String> {
    let mut lines = Vec::new();
    let mut start = 0;
    for i in 0..b.len() {
        if b[i] == b'\n' {
            let stop = if i > start && b[i - 1] == b'\r' {
                i - 1
            } else {
                i
            };
            let line = std::str::from_utf8(&b[start..stop])
                .map_err(|_| format!("PLY header line {}: not text", lines.len() + 1))?
                .to_string();
            start = i + 1;
            let end = line == "end_header";
            lines.push(line);
            if lines.len() == 1 && lines[0] != "ply" {
                return Err("not a PLY file (no 'ply' line)".into());
            }
            if end {
                return Ok((lines, start));
            }
        }
    }
    if lines.is_empty() {
        return Err("not a PLY file (no 'ply' line)".into());
    }
    Err("PLY header: no end_header".into())
}

fn words(line: &str) -> Vec<&str> {
    line.split([' ', '\t']).filter(|w| !w.is_empty()).collect()
}

fn digits(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|c| c.is_ascii_digit())
}

fn parse_header(lines: &[String]) -> Result<(Format, Vec<Element>), String> {
    let mut format = None;
    let mut elems: Vec<Element> = Vec::new();
    for (n, line) in lines.iter().enumerate().take(lines.len() - 1).skip(1) {
        let at = |m: &str| format!("PLY header line {}: {m}", n + 1);
        let w = words(line);
        match w.as_slice() {
            [] => {}
            ["comment", ..] | ["obj_info", ..] => {}
            ["format", f, "1.0"] => {
                format = Some(match *f {
                    "ascii" => Format::Ascii,
                    "binary_little_endian" => Format::Little,
                    "binary_big_endian" => Format::Big,
                    _ => return Err(at(&format!("unsupported format: {f}"))),
                })
            }
            ["format", ..] => return Err(at("unsupported format line")),
            ["element", name, c] => {
                if !digits(c) {
                    return Err(at("bad element line"));
                }
                // a count too large for memory fails at the data's end, as in Lean
                let count = c.parse::<usize>().unwrap_or(usize::MAX);
                elems.push(Element {
                    name: name.to_string(),
                    count,
                    props: Vec::new(),
                });
            }
            ["element", ..] => return Err(at("bad element line")),
            ["property", rest @ ..] => {
                let ty = |t: &str| Ty::of_name(t).ok_or_else(|| at(&format!("unknown type: {t}")));
                let p = match rest {
                    ["list", c, i, name] => {
                        let c = ty(c)?;
                        if !c.is_int() {
                            return Err(at("a list length must have an integer type"));
                        }
                        Prop::List(c, ty(i)?, name.to_string())
                    }
                    [t, name] => Prop::Scalar(ty(t)?, name.to_string()),
                    _ => return Err(at("bad property line")),
                };
                match elems.last_mut() {
                    Some(e) => e.props.push(p),
                    None => return Err(at("property before any element")),
                }
            }
            [w, ..] => return Err(at(&format!("unknown keyword: {w}"))),
        }
    }
    let f = format.ok_or("PLY header: no format line")?;
    Ok((f, elems))
}

fn uses(e: &Element) -> Result<Vec<Use>, String> {
    if e.name == "vertex" {
        let has = |x: &str| {
            e.props
                .iter()
                .any(|p| matches!(p, Prop::Scalar(_, n) if n == x))
        };
        if !(has("x") && has("y") && has("z")) {
            return Err("PLY: the vertex element has no x, y and z".into());
        }
        let mut seen: Vec<&str> = Vec::new();
        return Ok(e
            .props
            .iter()
            .map(|p| match p {
                Prop::Scalar(_, n) => {
                    let first = !seen.contains(&n.as_str());
                    seen.push(n);
                    match n.as_str() {
                        "x" if first => Use::Coord(0),
                        "y" if first => Use::Coord(1),
                        "z" if first => Use::Coord(2),
                        _ => Use::Skip,
                    }
                }
                Prop::List(..) => Use::Skip,
            })
            .collect());
    }
    if e.name == "face" {
        let k = e
            .props
            .iter()
            .position(|p| matches!(p, Prop::List(_, _, n) if n == "vertex_indices" || n == "vertex_index"))
            .ok_or("PLY: the face element has no vertex_indices list")?;
        if let Prop::List(c, i, _) = &e.props[k]
            && !(c.is_int() && i.is_int())
        {
            return Err("PLY: vertex_indices is not a list of integers".into());
        }
        return Ok((0..e.props.len())
            .map(|j| if j == k { Use::Corners } else { Use::Skip })
            .collect());
    }
    Ok(e.props.iter().map(|_| Use::Skip).collect())
}

type Words<'a> = std::iter::Filter<std::str::Split<'a, [char; 4]>, fn(&&'a str) -> bool>;

fn data_words(text: &str) -> Words<'_> {
    text.split([' ', '\t', '\n', '\r'])
        .filter(|t| !t.is_empty())
}

struct Reader<'a> {
    bytes: &'a [u8],
    format: Format,
    pos: usize,
    /// ASCII: the words still to read
    words: Words<'a>,
}

impl Reader<'_> {
    fn scalar(&mut self, t: Ty) -> Result<Option<f64>, String> {
        let n = t.size();
        if self.pos + n > self.bytes.len() {
            return Ok(None);
        }
        let b = &self.bytes[self.pos..self.pos + n];
        let mut bits = 0u64;
        for (i, &x) in b.iter().enumerate() {
            let k = if self.format == Format::Little {
                i
            } else {
                n - 1 - i
            };
            bits |= (x as u64) << (8 * k);
        }
        self.pos += n;
        t.decode(bits)
            .map(Some)
            .ok_or_else(|| "infinite or NaN".to_string())
    }
    fn int(&mut self, t: Ty) -> Result<Option<i128>, String> {
        if self.format == Format::Ascii {
            let Some(s) = self.words.next() else {
                return Ok(None);
            };
            let (neg, ds) = match s.as_bytes().first() {
                Some(b'-') => (true, &s[1..]),
                Some(b'+') => (false, &s[1..]),
                _ => (false, s),
            };
            if !digits(ds) {
                return Err(format!("not an integer: {s}"));
            }
            // beyond i128 only for absurd files; Lean reads any size and then fails the same way
            // (a length too large for the data, or an index out of range)
            let t = ds.trim_start_matches('0');
            let v = if t.is_empty() {
                0
            } else {
                t.parse::<i128>().unwrap_or(i128::MAX)
            };
            return Ok(Some(if neg { -v } else { v }));
        }
        Ok(self.scalar(t)?.map(|x| x as i128))
    }
    fn coord(&mut self, t: Ty) -> Result<Option<f64>, String> {
        if self.format == Format::Ascii {
            let Some(s) = self.words.next() else {
                return Ok(None);
            };
            return parse_double(s).map(Some);
        }
        self.scalar(t)
    }
    fn skip(&mut self, t: Ty) -> bool {
        if self.format == Format::Ascii {
            return self.words.next().is_some();
        }
        if self.pos + t.size() <= self.bytes.len() {
            self.pos += t.size();
            return true;
        }
        false
    }
}

pub fn parse_ply(b: &[u8]) -> Result<Mesh, String> {
    let (lines, start) = header_lines(b)?;
    let (format, elems) = parse_header(&lines)?;
    if !elems.iter().any(|e| e.name == "vertex") {
        return Err("PLY: no vertex element".into());
    }
    let text = if format == Format::Ascii {
        std::str::from_utf8(&b[start..]).map_err(|_| "PLY: the data is not text".to_string())?
    } else {
        ""
    };
    let mut r = Reader {
        bytes: b,
        format,
        pos: start,
        words: data_words(text),
    };
    let mut mesh = Mesh::default();
    let (mut seen_vertex, mut seen_face) = (false, false);
    for e in &elems {
        let reading = (e.name == "vertex" && !seen_vertex) || (e.name == "face" && !seen_face);
        let us = if reading {
            uses(e)?
        } else {
            e.props.iter().map(|_| Use::Skip).collect()
        };
        seen_vertex |= e.name == "vertex";
        seen_face |= e.name == "face";
        for k in 0..e.count {
            let at = |m: &str| format!("PLY: {} {}: {m}", e.name, k + 1);
            let eod = || format!("PLY: end of data in {} {}", e.name, k + 1);
            let mut xyz = [0.0; 3];
            let mut corners: Vec<i128> = Vec::new();
            for (p, u) in e.props.iter().zip(&us) {
                match (p, u) {
                    (Prop::Scalar(t, _), Use::Coord(i)) => {
                        xyz[*i] = r.coord(*t).map_err(|m| at(&m))?.ok_or_else(eod)?;
                    }
                    (Prop::Scalar(t, _), _) => {
                        if !r.skip(*t) {
                            return Err(eod());
                        }
                    }
                    (Prop::List(c, i, _), u) => {
                        let n = r.int(*c).map_err(|m| at(&m))?.ok_or_else(eod)?;
                        if n < 0 {
                            return Err(at("negative list length"));
                        }
                        for _ in 0..n {
                            if matches!(u, Use::Corners) {
                                corners.push(r.int(*i).map_err(|m| at(&m))?.ok_or_else(eod)?);
                            } else if !r.skip(*i) {
                                return Err(eod());
                            }
                        }
                    }
                }
            }
            if reading && e.name == "vertex" {
                mesh.vertices.push(xyz);
            }
            if reading && e.name == "face" {
                if corners.len() != 3 {
                    let more = if corners.len() > 3 {
                        " (only triangles are supported)"
                    } else {
                        ""
                    };
                    return Err(at(&format!("{} vertices{more}", corners.len())));
                }
                let num = |v: i128| if v < 0 { 0 } else { v as u128 + 1 };
                mesh.faces.push(Index::face_n([
                    num(corners[0]),
                    num(corners[1]),
                    num(corners[2]),
                ]));
            }
        }
    }
    if format == Format::Ascii {
        if r.words.next().is_some() {
            return Err("PLY: data after the last element".into());
        }
    } else if r.pos < b.len() {
        return Err(format!(
            "PLY: {} bytes after the last element",
            b.len() - r.pos
        ));
    }
    Ok(mesh)
}

// SPDX-License-Identifier: GPL-3.0-or-later
//! The OBJ subset, read exactly as `lean/Certimesh/Parse/Obj.lean` reads it.

/// A vertex number as read from a file (1-based), before it goes into a face. Numbers too large
/// for `u128` are kept as their digits (no leading zeros), so that equality is still exact.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Number {
    N(u128),
    Big(String),
}

/// A vertex number in a face (1-based; 0 names no vertex), in 8 bytes. A number of `MARK` or
/// more names no vertex either (no mesh has that many), and the checks only ask whether it
/// equals another number of its face: it is kept as `MARK + t`, `t` the first item of the face
/// with the same number (see `Index::face`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Index(u64);

const MARK: u64 = u64::MAX - 2;

impl Index {
    /// A face from the three numbers read.
    pub fn face(ns: [Number; 3]) -> [Index; 3] {
        let one = |j: usize| match ns[j] {
            Number::N(v) if v < MARK as u128 => Index(v as u64),
            _ => Index(MARK + (0..j).find(|&t| ns[t] == ns[j]).unwrap_or(j) as u64),
        };
        [one(0), one(1), one(2)]
    }

    /// A face from three numbers.
    pub fn face_n(ns: [u128; 3]) -> [Index; 3] {
        Index::face(ns.map(Number::N))
    }

    /// The 0-based position if `1 ≤ self ≤ n`.
    pub fn position(self, n: usize) -> Option<usize> {
        (self.0 >= 1 && self.0 < MARK && self.0 <= n as u64).then(|| self.0 as usize - 1)
    }
}

#[derive(Clone, Debug, Default)]
pub struct Mesh {
    pub vertices: Vec<[f64; 3]>,
    pub faces: Vec<[Index; 3]>,
}

/// Decimal text `[+-]digits[.digits][(e|E)[+-]digits]` → nearest double. Errors as in Lean.
pub(crate) fn parse_double(s: &str) -> Result<f64, String> {
    let b = s.as_bytes();
    let mut i = 0;
    if i < b.len() && (b[i] == b'+' || b[i] == b'-') {
        i += 1;
    }
    let int_start = i;
    while i < b.len() && b[i].is_ascii_digit() {
        i += 1;
    }
    let mut digits = i - int_start;
    if i < b.len() && b[i] == b'.' {
        i += 1;
        let f = i;
        while i < b.len() && b[i].is_ascii_digit() {
            i += 1;
        }
        digits += i - f;
    }
    let bad = || format!("not a decimal number: {s}");
    if digits == 0 {
        return Err(bad());
    }
    if i < b.len() {
        if b[i] != b'e' && b[i] != b'E' {
            return Err(bad());
        }
        i += 1;
        if i < b.len() && (b[i] == b'+' || b[i] == b'-') {
            i += 1;
        }
        if i == b.len() || !b[i..].iter().all(u8::is_ascii_digit) {
            return Err(bad());
        }
    }
    // The syntax is a subset of what Rust's correctly rounded parser accepts.
    let x: f64 = s.parse().map_err(|_| bad())?;
    if x.is_infinite() {
        return Err(format!("too large for a double: {s}"));
    }
    Ok(if x == 0.0 { 0.0 } else { x })
}

/// Parse a run of ASCII digits exactly (leading zeros dropped).
fn parse_digits(ds: &str) -> Number {
    let t = ds.trim_start_matches('0');
    match t.parse::<u128>() {
        Ok(v) => Number::N(v),
        Err(_) if t.is_empty() => Number::N(0),
        Err(_) => Number::Big(t.to_string()),
    }
}

fn face_index(nv: usize, item: &str) -> Result<Number, String> {
    let v = item.split('/').next().unwrap_or("");
    let (neg, ds) = match v.strip_prefix('-') {
        Some(r) => (true, r),
        None => (false, v),
    };
    if ds.is_empty() || !ds.bytes().all(|c| c.is_ascii_digit()) {
        return Err(format!("bad face item: {item}"));
    }
    let i = parse_digits(ds);
    if !neg {
        return Ok(i);
    }
    // nv + 1 - i, natural subtraction (≤ 0 becomes 0)
    let top = nv as u128 + 1;
    Ok(Number::N(match i {
        Number::N(i) => top.saturating_sub(i),
        Number::Big(_) => 0,
    }))
}

fn parse_line(m: &mut Mesh, line: &str) -> Result<(), String> {
    let line = line.split('#').next().unwrap_or("");
    let toks: Vec<&str> = line
        .split([' ', '\t', '\r'])
        .filter(|t| !t.is_empty())
        .collect();
    match toks.first() {
        Some(&"v") => {
            let rest = &toks[1..];
            if rest.iter().any(|t| t.ends_with('\\')) {
                return Err("line continuation (\\) is not supported".into());
            }
            if rest.len() < 3 {
                return Err("a vertex needs 3 coordinates".into());
            }
            let p = [
                parse_double(rest[0])?,
                parse_double(rest[1])?,
                parse_double(rest[2])?,
            ];
            m.vertices.push(p);
        }
        Some(&"f") => {
            let rest = &toks[1..];
            if rest.iter().any(|t| t.ends_with('\\')) {
                return Err("line continuation (\\) is not supported".into());
            }
            if rest.len() != 3 {
                return Err(if rest.len() > 3 {
                    format!(
                        "face with {} vertices (only triangles are supported)",
                        rest.len()
                    )
                } else {
                    format!("face with {} vertices", rest.len())
                });
            }
            let nv = m.vertices.len();
            let f = [
                face_index(nv, rest[0])?,
                face_index(nv, rest[1])?,
                face_index(nv, rest[2])?,
            ];
            m.faces.push(Index::face(f));
        }
        _ => {}
    }
    Ok(())
}

/// Parse a whole OBJ text. Errors carry the line number.
pub fn parse_obj(text: &str) -> Result<Mesh, String> {
    let text = text.strip_prefix('\u{feff}').unwrap_or(text);
    let mut m = Mesh::default();
    for (n, line) in text.split('\n').enumerate() {
        parse_line(&mut m, line).map_err(|e| format!("line {}: {e}", n + 1))?;
    }
    Ok(m)
}

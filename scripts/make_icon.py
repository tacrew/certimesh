# SPDX-License-Identifier: GPL-3.0-or-later
"""Draw blender/screenshots/icon.png (usage: python3 scripts/make_icon.py OUT.png)."""
import struct, zlib, math, sys
N, SS = 256, 4
W = N * SS
img = [[(0, 0, 0, 0)] * W for _ in range(W)]

def inside_round(x, y, r=0.18 * W):
    cx = min(max(x, r), W - r); cy = min(max(y, r), W - r)
    return (x - cx) ** 2 + (y - cy) ** 2 <= r * r

def seg_dist(px, py, ax, ay, bx, by):
    dx, dy = bx - ax, by - ay
    t = max(0, min(1, ((px - ax) * dx + (py - ay) * dy) / (dx * dx + dy * dy)))
    return math.hypot(px - ax - t * dx, py - ay - t * dy)

s = W / 256
A, B, C = (128 * s, 36 * s), (30 * s, 206 * s), (226 * s, 206 * s)
mid = lambda p, q: ((p[0] + q[0]) / 2, (p[1] + q[1]) / 2)
AB, BC, CA = mid(A, B), mid(B, C), mid(C, A)
edges = [(A, B), (B, C), (C, A), (AB, BC), (BC, CA), (CA, AB)]
def in_tri(x, y, p, q, r):
    d = lambda a, b, c: (a[0] - c[0]) * (b[1] - c[1]) - (b[0] - c[0]) * (a[1] - c[1])
    d1, d2, d3 = d((x, y), p, q), d((x, y), q, r), d((x, y), r, p)
    return not ((d1 < 0 or d2 < 0 or d3 < 0) and (d1 > 0 or d2 > 0 or d3 > 0))
check_c, check_r = (190 * s, 186 * s), 50 * s
check = [(166 * s, 188 * s), (184 * s, 206 * s), (216 * s, 168 * s)]
for y in range(W):
    row = img[y]
    for x in range(W):
        if not inside_round(x, y):
            continue
        col = (40, 40, 44, 255)
        if in_tri(x, y, A, B, C):
            col = (64, 56, 50, 255)
        if min(seg_dist(x, y, *a, *b) for a, b in edges) < 7 * s:
            col = (232, 125, 13, 255)
        if math.hypot(x - check_c[0], y - check_c[1]) < check_r + 6 * s:
            col = (40, 40, 44, 255)
        if math.hypot(x - check_c[0], y - check_c[1]) < check_r:
            col = (58, 170, 90, 255)
        if min(seg_dist(x, y, *check[0], *check[1]), seg_dist(x, y, *check[1], *check[2])) < 8 * s:
            col = (255, 255, 255, 255)
        row[x] = col
raw = bytearray()
for Y in range(N):
    raw.append(0)
    for X in range(N):
        acc = [0, 0, 0, 0]
        for yy in range(SS):
            for xx in range(SS):
                p = img[Y * SS + yy][X * SS + xx]
                a = p[3]
                for k in range(3):
                    acc[k] += p[k] * a
                acc[3] += a
        a = acc[3]
        raw += bytes([round(acc[0] / a) if a else 0, round(acc[1] / a) if a else 0,
                      round(acc[2] / a) if a else 0, round(a / (SS * SS))])
chunk = lambda t, d: struct.pack(">I", len(d)) + t + d + struct.pack(">I", zlib.crc32(t + d))
png = b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", N, N, 8, 6, 0, 0, 0)) \
    + chunk(b"IDAT", zlib.compress(bytes(raw), 9)) + chunk(b"IEND", b"")
open(sys.argv[1], "wb").write(png)

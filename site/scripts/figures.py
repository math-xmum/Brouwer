"""Draw the SVG figures of the site from the worked example.

Run from the site folder:  python3 scripts/figures.py
"""
import math, os, sys
sys.path.insert(0, os.path.dirname(__file__))
from scarf_example import grid, rooms_and_doors, doors_of, key, color, colorful, typed_nc, walk, fast_walk, A, F

INK, GREY, RULE = "#1f2826", "#8e928c", "#cbd6ce"
COL = ["#8a3324", "#1c6156", "#b0782f"]          # colors 1, 2, 3
FONT = "'Source Serif 4', Georgia, 'Times New Roman', serif"

def fixed_point():
    # power iteration for the column-stochastic matrix A
    p = [1 / 3] * 3
    for _ in range(500):
        p = [sum(float(A[r][k]) * p[k] for k in range(3)) for r in range(3)]
    return p

def placer(ox, oy, side):
    h = side * math.sqrt(3) / 2
    V = [(ox, oy + h), (ox + side, oy + h), (ox + side / 2, oy)]   # e1 left, e2 right, e3 top
    def pos(b):
        s = sum(b)
        return (sum(b[k] * V[k][0] for k in range(3)) / s,
                sum(b[k] * V[k][1] for k in range(3)) / s)
    return V, pos

def marker(x, y, c, r):
    if c == 0:
        return f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{r:.1f}" fill="{COL[0]}"/>'
    if c == 1:
        return f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{r*0.85:.1f}" fill="#fff" stroke="{COL[1]}" stroke-width="{r*0.5:.1f}"/>'
    s = r * 1.25
    return (f'<polygon points="{x:.1f},{y-s:.1f} {x+s*0.95:.1f},{y+s*0.65:.1f} {x-s*0.95:.1f},{y+s*0.65:.1f}" '
            f'fill="{COL[2]}"/>')

def triangle_panel(l, ox, oy, side, rooms_to_draw, r, label=None, show_fp=True, vlabels=True):
    V, pos = placer(ox, oy, side)
    T = grid(3, l)
    c = {x: color(x, l) for x in T}
    out = [f'<polygon points="{" ".join(f"{a:.1f},{b:.1f}" for a, b in V)}" fill="none" '
           f'stroke="{GREY}" stroke-width="1.4" stroke-linejoin="round"/>']
    for sigma, style in rooms_to_draw:
        pts = [pos(x) for x in sorted(sigma)]
        if len(pts) >= 3:
            out.append(f'<polygon points="{" ".join(f"{a:.1f},{b:.1f}" for a, b in pts)}" {style}/>')
        elif len(pts) == 2:
            out.append(f'<line x1="{pts[0][0]:.1f}" y1="{pts[0][1]:.1f}" x2="{pts[1][0]:.1f}" y2="{pts[1][1]:.1f}" {style}/>')
    for x in T:
        a, b = pos(x)
        out.append(marker(a, b, c[x], r))
    if show_fp:
        a, b = pos(fixed_point())
        s = r * 1.6
        out.append(f'<g stroke="{INK}" stroke-width="1.6" stroke-linecap="round">'
                   f'<line x1="{a-s:.1f}" y1="{b-s:.1f}" x2="{a+s:.1f}" y2="{b+s:.1f}"/>'
                   f'<line x1="{a-s:.1f}" y1="{b+s:.1f}" x2="{a+s:.1f}" y2="{b-s:.1f}"/></g>')
    if vlabels:
        fs = side * 0.055
        out.append(f'<g fill="{INK}" font-size="{fs:.1f}" font-style="italic">'
                   f'<text x="{V[0][0]-fs*0.9:.1f}" y="{V[0][1]+fs*1.1:.1f}">e<tspan font-size="{fs*0.7:.1f}" dy="{fs*0.25:.1f}">1</tspan></text>'
                   f'<text x="{V[1][0]+fs*0.2:.1f}" y="{V[1][1]+fs*1.1:.1f}">e<tspan font-size="{fs*0.7:.1f}" dy="{fs*0.25:.1f}">2</tspan></text>'
                   f'<text x="{V[2][0]-fs*0.3:.1f}" y="{V[2][1]-fs*0.6:.1f}">e<tspan font-size="{fs*0.7:.1f}" dy="{fs*0.25:.1f}">3</tspan></text></g>')
    if label:
        out.append(f'<text x="{ox+side/2:.1f}" y="{oy+side*math.sqrt(3)/2+side*0.16:.1f}" text-anchor="middle" '
                   f'fill="{INK}" font-size="{side*0.07:.1f}">{label}</text>')
    return out, c

ROOM_STYLE = f'fill="{COL[0]}" fill-opacity="0.13" stroke="{INK}" stroke-width="1.5" stroke-linejoin="round"'

def svg(view, title, body):
    return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="{view}" role="img" font-family="{FONT}">\n'
            f'  <title>{title}</title>\n  ' + "\n  ".join(body) + "\n</svg>\n")

def home():
    l = 8
    T = grid(3, l); rooms, _ = rooms_and_doors(T, 3)
    c = {x: color(x, l) for x in T}
    cf = [(r[0], ROOM_STYLE) for r in rooms if colorful(r, c)]
    body, _ = triangle_panel(l, 40, 40, 440, cf, 6.2)
    # label the colorful rooms A, B, C, from the bottom edge upward
    V, pos = placer(40, 40, 440)
    names = {frozenset({(3, 4, 1), (4, 4, 0), (5, 3, 0)}): ("A", 0, 30),
             frozenset({(3, 4, 1), (4, 3, 1), (5, 3, 0)}): ("B", 44, 4),
             frozenset({(3, 3, 2), (4, 3, 1), (5, 2, 1)}): ("C", -40, -10)}
    for sigma, _ in cf:
        name, dx, dy = names[frozenset(sigma)]
        pts = [pos(x) for x in sigma]
        a = sum(p[0] for p in pts) / 3; b = sum(p[1] for p in pts) / 3
        body.append(f'<text x="{a+dx:.1f}" y="{b+dy:.1f}" text-anchor="middle" dominant-baseline="central" '
                    f'font-size="21" font-style="italic" fill="{INK}" paint-order="stroke" stroke="#fff" stroke-width="5">{name}</text>')
    return svg("0 0 520 470", "The grid of spacing 1/8 on a triangle, colored by the rule of the Brouwer proof. "
               "Three colorful rooms are outlined; a cross marks the fixed point.", body)

def walk_figure():
    l, i = 8, 0
    T = grid(3, l); rooms, _ = rooms_and_doors(T, 3)
    c = {x: color(x, l) for x in T}
    path = walk(T, 3, c, i, rooms)
    rms = [p for p in path if len(p[1]) == len(p[0])]
    V, pos = placer(40, 40, 440)
    draw = [(r[0], f'fill="none" stroke="{GREY}" stroke-width="5" stroke-opacity="0.45" stroke-linejoin="round" stroke-linecap="round"')
            for r in rms[:-1] if len(r[0]) >= 2]
    draw.append((rms[-1][0], ROOM_STYLE))
    body, _ = triangle_panel(l, 40, 40, 440, draw, 6.2, show_fp=False)
    # number the rooms at their centroids
    fs = 15
    for k, r in enumerate(rms, 1):
        pts = [pos(x) for x in r[0]]
        a = sum(p[0] for p in pts) / len(pts); b = sum(p[1] for p in pts) / len(pts)
        dx, dy = (0, -14) if len(pts) == 1 else (0, -9)
        if len(pts) == 2:
            # offset perpendicular to the segment
            (x1, y1), (x2, y2) = pts
            nx, ny = -(y2 - y1), (x2 - x1); nn = math.hypot(nx, ny); dx, dy = 13 * nx / nn, 13 * ny / nn
            if dy > 0: dx, dy = -dx, -dy
        if len(pts) == 3: dx, dy = 34, -14
        body.append(f'<text x="{a+dx:.1f}" y="{b+dy:.1f}" text-anchor="middle" dominant-baseline="central" '
                    f'font-size="{fs}" fill="{INK}" font-weight="600" paint-order="stroke" stroke="#fff" stroke-width="4">{k}</text>')
    return svg("0 0 520 470", "The walk of type 1 on the grid of spacing 1/8: six rooms, numbered in order, "
               "from the corner to a colorful room.", body), path, c

def shrink():
    body = []
    for k, l in enumerate((4, 16, 64)):
        T = grid(3, l)
        c = {x: color(x, l) for x in T}
        path = fast_walk(T, 3, c, 0)
        body += triangle_panel(l, 20 + k * 300, 30, 260, [(path[-1][0], ROOM_STYLE)],
                               {4: 5.2, 16: 2.9, 64: 0.9}[l], label=f"spacing 1/{l}", vlabels=False)[0]
    return svg("0 0 900 300", "Colorful rooms on grids of spacing 1/4, 1/16 and 1/64 close in on the fixed point.", body)

def six_points():
    l = 2
    V, pos = placer(60, 40, 400)
    T = grid(3, l)
    body = [f'<polygon points="{" ".join(f"{a:.1f},{b:.1f}" for a, b in V)}" fill="none" stroke="{GREY}" stroke-width="1.4"/>']
    for x in T:
        a, b = pos(x)
        body.append(f'<circle cx="{a:.1f}" cy="{b:.1f}" r="6" fill="{INK}"/>')
        lab = "(" + ",".join(map(str, x)) + ")"
        dy = -16 if x[2] == 2 else 30
        dx = {(2,0,0): -10, (0,2,0): 10}.get(x, 0)
        if x in ((1, 0, 1),): dx, dy = -48, 4
        if x in ((0, 1, 1),): dx, dy = 48, 4
        body.append(f'<text x="{a+dx:.1f}" y="{b+dy:.1f}" text-anchor="middle" font-size="21" fill="{INK}">{lab}</text>')
    return svg("0 0 520 430", "The six points of the grid with n = 3 and l = 2.", body)

# ---------------------------------------------------------------------
# Chapter 1: the building of the six-point example.

def nm(x): return "".join(map(str, x))

def sub(base, k, fs):
    return f'{base}<tspan font-size="{fs*0.7:.1f}" dy="{fs*0.25:.1f}">{k}</tspan>'

def set_text(names):
    return "{" + ", ".join(names) + "}" if names else "∅"

def cell_text(cell):
    s, C = cell
    return set_text(sorted(nm(x) for x in s)), set_text([str(i + 1) for i in sorted(C)])

def cell_key(cell):
    s, C = cell
    return " ".join(sorted(nm(x) for x in s)) + "|" + "".join(str(i + 1) for i in sorted(C))

MUTED = "#9aa09a"
MARK = ["\u25cf", "\u25cb", "\u25b2"]              # the marks of colors 1, 2, 3 in the grid figures

def room_box(x, y, cell, emph=False, c=None, muted=False):
    s, C = cell
    ink = MUTED if muted else INK
    if c is None:
        w = {1: 64, 2: 100, 3: 138}[len(s)]
        st = cell_text(cell)[0]
    else:                                             # each good carries the mark of its color
        w = {1: 78, 2: 126, 3: 174}[len(s)]
        st = "{" + ", ".join(f'<tspan font-size="12" fill="{COL[c[g]]}"{" fill-opacity=\"0.45\"" if muted else ""}>'
                             f'{MARK[c[g]]}</tspan>\u2009{nm(g)}' for g in sorted(s)) + "}"
    ct = cell_text(cell)[1]
    return (f'<rect x="{x-w/2:.1f}" y="{y-22:.1f}" width="{w}" height="44" rx="4" fill="#fff" '
            f'stroke="{ink}" stroke-width="{2.4 if emph else 1.2}"/>'
            f'<text x="{x:.1f}" y="{y-3:.1f}" text-anchor="middle" font-size="15" fill="{ink}">{st}</text>'
            f'<text x="{x:.1f}" y="{y+14:.1f}" text-anchor="middle" font-size="13" '
            f'fill="{ink if c is not None else COL[1]}">{ct}</text>')

def door_mark(x1, y1, x2, y2, at=0.5, ink=INK):
    # a small leaf across the passage, where the door stands
    mx, my = x1 + (x2 - x1) * at, y1 + (y2 - y1) * at
    ang = math.degrees(math.atan2(y2 - y1, x2 - x1))
    return (f'<rect x="-3" y="-7" width="6" height="14" fill="#fff" stroke="{ink}" stroke-width="1.2" '
            f'transform="translate({mx:.1f},{my:.1f}) rotate({ang:.1f})"/>')

def passage(x1, y1, x2, y2, ink=GREY, width=1.4):
    return (f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" '
            f'stroke="{ink}" stroke-width="{width}" stroke-linecap="round"/>')

def incidence(rooms, doors):
    inc = {d: [] for d in doors}
    for r in rooms:
        for d in doors_of(r, 3):
            inc[d].append(r)
    return inc

BUILDING_AT = {
    "002|3": (325, 84),
    "002 101|13": (205, 176), "002 101|23": (445, 176),
    "101 200|13": (88, 326), "011 101|23": (452, 262),
    "011 101 200|123": (278, 312), "011 110 200|123": (312, 412),
    "011 110|23": (436, 346), "020 110|23": (584, 398),
    "110 200|12": (200, 492), "020 110|12": (430, 492),
    "200|1": (56, 492), "020|2": (598, 496),
}
# where each outside door leads, and where its label sits
OUTSIDE_TO = {"3": (325, 22, 14, 6, "start"), "1": (56, 556, 14, 0, "start"), "2": (598, 558, -14, 0, "end")}

def building():
    T = grid(3, 2); rooms, doors = rooms_and_doors(T, 3)
    assert {cell_key(r) for r in rooms} == set(BUILDING_AT)
    inc = incidence(rooms, doors)
    lines, marks, labels = [], [], []
    for d, rs in inc.items():
        if d[0]:
            assert len(rs) == 2                       # an internal door joins two rooms
            (x1, y1), (x2, y2) = (BUILDING_AT[cell_key(r)] for r in rs)
            lines.append(passage(x1, y1, x2, y2)); marks.append(door_mark(x1, y1, x2, y2))
        else:
            assert len(rs) == 1                       # an outside door opens into one room
            x1, y1 = BUILDING_AT[cell_key(rs[0])]
            x2, y2, dx, dy, anchor = OUTSIDE_TO[cell_key(d).split("|")[1]]
            lines.append(passage(x1, y1, x2, y2)); marks.append(door_mark(x1, y1, x2, y2, 0.7))
            st, ct = cell_text(d)
            labels.append(f'<text x="{x2+dx:.1f}" y="{y2+dy:.1f}" text-anchor="{anchor}" font-size="14" '
                          f'font-style="italic" fill="{INK}">outside door ({st}, {ct})</text>')
    boxes = [room_box(*BUILDING_AT[cell_key(r)], r) for r in rooms]
    return svg("0 0 656 574", "The 13 rooms of the six-point example, joined by its 18 internal doors. "
               "Three outside doors lead out of the corner rooms.", lines + marks + boxes + labels)

def one_room():
    T = grid(3, 2); rooms, doors = rooms_and_doors(T, 3)
    inc = incidence(rooms, doors)
    room = next(r for r in rooms if cell_key(r) == "110 200|12")
    cx, cy = 325, 96
    removed = sorted((d for d in doors_of(room, 3) if d[1] == room[1]), key=lambda d: cell_key(d))
    added = [d for d in doors_of(room, 3) if d[1] != room[1]]
    spots = [(62, cy), (588, cy)] + [(cx, 232)]
    lines, marks, labels, boxes = [], [], [], [room_box(cx, cy, room, emph=True)]
    for d, (x, y) in zip(removed + added, spots):
        (other,) = [r for r in inc[d] if r != room]
        lines.append(passage(cx, cy, x, y)); boxes.append(room_box(x, y, other))
        st, ct = cell_text(d)
        if d[1] == room[1]:
            (g,) = room[0] - d[0]
            move = f"remove {nm(g)}"
            w_room, w_other = 50, {1: 32, 2: 50, 3: 69}[len(other[0])]
            a, b = (cx - w_room, x + w_other) if x < cx else (cx + w_room, x - w_other)
            mx = (a + b) / 2
            marks.append(door_mark(a, cy, b, cy))
            labels.append(f'<text x="{mx:.1f}" y="{cy-16:.1f}" text-anchor="middle" font-size="14" fill="{INK}">({st}, {ct})</text>')
            labels.append(f'<text x="{mx:.1f}" y="{cy+28:.1f}" text-anchor="middle" font-size="13.5" font-style="italic" fill="{COL[0]}">{move}</text>')
        else:
            (j,) = d[1] - room[1]
            my = (cy + 22 + y - 22) / 2
            marks.append(door_mark(cx, cy + 22, cx, y - 22))
            labels.append(f'<text x="{cx+16:.1f}" y="{my-3:.1f}" font-size="14" fill="{INK}">({st}, {ct})</text>')
            labels.append(f'<text x="{cx+16:.1f}" y="{my+15:.1f}" font-size="13.5" font-style="italic" fill="{COL[0]}">add index {j+1}</text>')
    return svg("0 0 650 266", "The room ({110, 200}, {1, 2}) with its three doors and the room on the far side of each.",
               lines + marks + boxes + labels)

def internal_door():
    T = grid(3, 2)
    V, pos = placer(70, 52, 400)
    tau, D = frozenset({(1, 1, 0)}), frozenset({1, 2})
    mins = {k: min(tau, key=key(k)) for k in D}
    M, m = {}, {}
    for i in D:
        M[i] = [y for y in T if all((mins[k][k], mins[k]) < (y[k], y) for k in D if k != i)]
        m[i] = max(M[i], key=key(i))
    tint = {1: COL[1], 2: COL[2]}
    body = [f'<polygon points="{" ".join(f"{a:.1f},{b:.1f}" for a, b in V)}" fill="none" stroke="{GREY}" stroke-width="1.4"/>']
    for i in sorted(D):
        pts = [pos(y) for y in M[i]]
        if len(pts) == 1:
            shape = f'<circle cx="{pts[0][0]:.1f}" cy="{pts[0][1]:.1f}" r="27" fill="{tint[i]}"/>'
        else:
            gx = sum(p[0] for p in pts) / len(pts); gy = sum(p[1] for p in pts) / len(pts)
            pts.sort(key=lambda p: math.atan2(p[1] - gy, p[0] - gx))
            shape = (f'<polygon points="{" ".join(f"{a:.1f},{b:.1f}" for a, b in pts)}" fill="{tint[i]}" '
                     f'stroke="{tint[i]}" stroke-width="54" stroke-linejoin="round"/>')
        body.append(f'<g opacity="0.16">{shape}</g>')
    t0 = pos(next(iter(tau)))
    for i in sorted(D):                                # the two rooms through the door
        a, b = pos(m[i])
        body.append(f'<line x1="{t0[0]:.1f}" y1="{t0[1]:.1f}" x2="{a:.1f}" y2="{b:.1f}" stroke="{INK}" '
                    f'stroke-width="3.2" stroke-linecap="round"/>')
    place = {(0, 0, 2): (0, -18, "middle"), (2, 0, 0): (-14, 26, "middle"), (0, 2, 0): (14, 26, "middle"),
             (1, 1, 0): (0, 28, "middle"), (1, 0, 1): (-16, 6, "end"), (0, 1, 1): (16, 6, "start")}
    for x in T:
        a, b = pos(x)
        if x in m.values():
            i = next(k for k in D if m[k] == x)
            body.append(f'<circle cx="{a:.1f}" cy="{b:.1f}" r="11.5" fill="#fff" stroke="{tint[i]}" stroke-width="2.6"/>')
        body.append(f'<circle cx="{a:.1f}" cy="{b:.1f}" r="6" fill="{INK}"/>')
        dx, dy, anchor = place[x]
        body.append(f'<text x="{a+dx:.1f}" y="{b+dy:.1f}" text-anchor="{anchor}" font-size="19" fill="{INK}">{nm(x)}</text>')
    fs = 21
    note = lambda x, y, t, c, anchor="middle": (f'<text x="{x:.1f}" y="{y:.1f}" text-anchor="{anchor}" font-size="{fs}" '
                                                 f'font-style="italic" fill="{c}">{t}</text>')
    gx = sum(pos(y)[0] for y in M[1]) / len(M[1]); gy = sum(pos(y)[1] for y in M[1]) / len(M[1])
    body.append(note(gx - 6, gy + 12, sub("M", 2, fs), COL[1]))
    a, b = pos(m[2]); body.append(note(a + 6, b - 40, sub("M", 3, fs), COL[2]))
    a, b = pos(m[1]); body.append(note(a + 62, b + 6, "= " + sub("m", 2, fs), COL[1], "start"))
    a, b = pos(m[2]); body.append(note(a + 44, b + 26, "= " + sub("m", 3, fs), COL[2], "start"))
    body.append(note(t0[0], t0[1] + 52, "τ", INK))
    return svg("0 0 590 480", "The door ({110}, {2, 3}) of the six-point example: the sets M2 and M3, "
               "their greatest elements, and the two rooms through the door.", body)

# ---------------------------------------------------------------------
# Chapter 4: the product inside the large simplex.

def arrowhead(name, c):
    return (f'<marker id="{name}" viewBox="0 0 10 10" refX="8.5" refY="5" markerWidth="7" markerHeight="7" '
            f'orient="auto-start-reverse"><path d="M0,0.8 L9.5,5 L0,9.2 z" fill="{c}"/></marker>')

def retraction_triangle():
    # Blocks of sizes 2 and 1: the large simplex is a triangle with coordinates
    # (x11, x12, x21), and the product is a segment.
    w = (2 / 3, 1 / 3); u = (1 / 3, 1 / 3, 1 / 3)
    V, pos = placer(70, 56, 440)
    def push(x):
        s = (x[0] + x[1], x[2])
        d = sum(max(0.0, w[i] - s[i]) for i in range(2)); t = d / (1 + d)
        return tuple((1 - t) * x[k] + t * u[k] for k in range(3))
    def retract(x):                                     # e(p(x)), a point of the segment
        y = push(x); s1 = y[0] + y[1]
        return (w[0] * y[0] / s1, w[0] * y[1] / s1, w[1])
    def fibre(a):                                       # the points sent to (a, 1 - a)
        x1 = lambda s: a * s + abs(s - w[0]) * (2 * a - 1) / 3
        out = []
        for s_end in (1.0, 0.0):
            lo, hi = 0.0, 1.0                           # farthest valid point toward s_end
            ok = lambda lam: -1e-12 <= x1(w[0] + lam * (s_end - w[0])) <= w[0] + lam * (s_end - w[0]) + 1e-12
            if ok(1.0): lo = 1.0
            else:
                for _ in range(60):
                    mid = (lo + hi) / 2
                    lo, hi = (mid, hi) if ok(mid) else (lo, mid)
            s = w[0] + lo * (s_end - w[0])
            out.append((x1(s), s - x1(s), 1 - s))
        return out
    body = [f'<defs>{arrowhead("ar", COL[0])}</defs>',
            f'<polygon points="{" ".join(f"{a:.1f},{b:.1f}" for a, b in V)}" fill="none" stroke="{GREY}" stroke-width="1.4" stroke-linejoin="round"/>']
    for k in range(11):
        a = k / 10
        base, top = fibre(a)
        mid = (w[0] * a, w[0] * (1 - a), w[1])
        pts = [pos(base), pos(mid), pos(top)]
        body.append(f'<polyline points="{" ".join(f"{p:.1f},{q:.1f}" for p, q in pts)}" fill="none" stroke="{GREY}" '
                    f'stroke-width="1" stroke-opacity="0.75" stroke-linejoin="round"/>')
    e0, e1 = pos((w[0], 0, w[1])), pos((0, w[0], w[1]))
    body.append(f'<line x1="{e0[0]:.1f}" y1="{e0[1]:.1f}" x2="{e1[0]:.1f}" y2="{e1[1]:.1f}" stroke="{COL[1]}" stroke-width="3.6" stroke-linecap="round"/>')
    # a worked point: push toward u, then project from the top vertex
    x = (0.15, 0.0, 0.85); y = push(x); z = retract(x)
    px, py, pz, pu = pos(x), pos(y), pos(z), pos(u)
    body.append(f'<line x1="{py[0]:.1f}" y1="{py[1]:.1f}" x2="{pu[0]:.1f}" y2="{pu[1]:.1f}" stroke="{COL[0]}" stroke-width="1.2" stroke-dasharray="2 5" stroke-opacity="0.7"/>')
    body.append(f'<line x1="{px[0]:.1f}" y1="{px[1]:.1f}" x2="{py[0]:.1f}" y2="{py[1]:.1f}" stroke="{COL[0]}" stroke-width="1.8" marker-end="url(#ar)"/>')
    body.append(f'<line x1="{py[0]:.1f}" y1="{py[1]:.1f}" x2="{pz[0]:.1f}" y2="{pz[1]:.1f}" stroke="{COL[0]}" stroke-width="1.8" marker-end="url(#ar)"/>')
    for p, r, c in ((px, 5, COL[0]), (py, 4, COL[0]), (pu, 5, INK)):
        body.append(f'<circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="{r}" fill="{c}"/>')
    fs = 20
    t = lambda a, b, s, c=INK, anchor="start", style="italic", size=fs: (
        f'<text x="{a:.1f}" y="{b:.1f}" text-anchor="{anchor}" font-size="{size}" font-style="{style}" fill="{c}" '
        f'paint-order="stroke" stroke="#fff" stroke-width="5" stroke-linejoin="round">{s}</text>')
    body.append(t(px[0] - 12, px[1] + 4, "x", COL[0], "end"))
    body.append(t(py[0] + 4, py[1] - 12, "x′", COL[0]))
    body.append(t(pz[0] - 6, pz[1] + 26, "e(p(x))", COL[0], "middle"))
    body.append(t(pu[0] + 8, pu[1] - 10, "u"))
    body.append(t(e1[0] + 14, e1[1] + 6, "e(P)", COL[1]))
    body.append(t(V[0][0] - 8, V[0][1] + 26, "(1,1)", INK, "middle", "normal", 17))
    body.append(t(V[1][0] + 8, V[1][1] + 26, "(1,2)", INK, "middle", "normal", 17))
    body.append(t(V[2][0] + 14, V[2][1] + 2, "(2,1)", INK, "start", "normal", 17))
    body.append(t((V[0][0] + V[1][0]) / 2, V[0][1] + 44, "block 1", GREY, "middle", "italic", 16))
    body.append(t(V[2][0] - 14, V[2][1] + 2, "block 2", GREY, "end", "italic", 16))
    return svg("0 0 580 490", "The retraction for blocks of sizes 2 and 1. The large simplex is a triangle, the product is a "
               "segment across it, and each thin line is sent to one point of the segment.", body)

def square_in_tetrahedron():
    # Blocks of sizes 2 and 2: the product of two segments is the middle
    # section of a tetrahedron.
    P = {"11": (84, 372), "12": (326, 446), "21": (524, 330), "22": (292, 62)}
    mid = lambda a, b: ((P[a][0] + P[b][0]) / 2, (P[a][1] + P[b][1]) / 2)
    seg = lambda p, q, extra: f'<line x1="{p[0]:.1f}" y1="{p[1]:.1f}" x2="{q[0]:.1f}" y2="{q[1]:.1f}" {extra}/>'
    thin = f'stroke="{GREY}" stroke-width="1.3"'
    body = [seg(P["11"], P["21"], thin + ' stroke-dasharray="5 5"')]          # the hidden edge
    for a, b in (("11", "22"), ("12", "22"), ("12", "21")):
        body.append(seg(P[a], P[b], thin))
    q = [mid("11", "21"), mid("11", "22"), mid("12", "22"), mid("12", "21")]   # back, left, front, right
    body.append(f'<polygon points="{" ".join(f"{a:.1f},{b:.1f}" for a, b in q)}" fill="{COL[1]}" fill-opacity="0.16"/>')
    lerp = lambda p, r, s: (p[0] + (r[0] - p[0]) * s, p[1] + (r[1] - p[1]) * s)
    for s in (0.25, 0.5, 0.75):
        body.append(seg(lerp(q[1], q[0], s), lerp(q[2], q[3], s), f'stroke="{COL[1]}" stroke-width="0.9" stroke-opacity="0.45"'))
        body.append(seg(lerp(q[1], q[2], s), lerp(q[0], q[3], s), f'stroke="{COL[1]}" stroke-width="0.9" stroke-opacity="0.45"'))
    body.append(seg(q[0], q[1], f'stroke="{COL[1]}" stroke-width="1.6" stroke-dasharray="5 5"'))
    body.append(seg(q[0], q[3], f'stroke="{COL[1]}" stroke-width="1.6" stroke-dasharray="5 5"'))
    body.append(seg(q[1], q[2], f'stroke="{COL[1]}" stroke-width="2.6" stroke-linecap="round"'))
    body.append(seg(q[2], q[3], f'stroke="{COL[1]}" stroke-width="2.6" stroke-linecap="round"'))
    heavy = f'stroke="{INK}" stroke-width="2.6" stroke-linecap="round"'
    body.append(seg(P["11"], P["12"], heavy)); body.append(seg(P["21"], P["22"], heavy))
    for p in q:
        body.append(f'<circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="3.6" fill="{COL[1]}"/>')
    c = (sum(p[0] for p in q) / 4, sum(p[1] for p in q) / 4)
    body.append(f'<circle cx="{c[0]:.1f}" cy="{c[1]:.1f}" r="5" fill="{INK}"/>')
    for p in P.values():
        body.append(f'<circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="4.4" fill="{INK}"/>')
    fs = 20
    t = lambda a, b, s, col=INK, anchor="start", style="italic", size=fs: (
        f'<text x="{a:.1f}" y="{b:.1f}" text-anchor="{anchor}" font-size="{size}" font-style="{style}" fill="{col}" '
        f'paint-order="stroke" stroke="#fff" stroke-width="5" stroke-linejoin="round">{s}</text>')
    body.append(t(P["11"][0] - 12, P["11"][1] + 8, "(1,1)", INK, "end", "normal", 17))
    body.append(t(P["12"][0] + 4, P["12"][1] + 28, "(1,2)", INK, "middle", "normal", 17))
    body.append(t(P["21"][0] + 12, P["21"][1] + 8, "(2,1)", INK, "start", "normal", 17))
    body.append(t(P["22"][0], P["22"][1] - 14, "(2,2)", INK, "middle", "normal", 17))
    a = mid("11", "12"); body.append(t(a[0] - 16, a[1] + 30, "block 1", INK, "middle", "italic", 16))
    a = mid("21", "22"); body.append(t(a[0] + 18, a[1] - 6, "block 2", INK, "start", "italic", 16))
    body.append(f'<text x="{c[0]+10:.1f}" y="{c[1]-8:.1f}" font-size="{fs}" font-style="italic" fill="{INK}">u</text>')
    a = lerp(q[1], q[2], 0.5); body.append(t(a[0] - 4, a[1] - 12, sub("y", 1, fs), COL[1], "middle"))
    a = lerp(q[2], q[3], 0.5); body.append(t(a[0] + 12, a[1] - 10, sub("y", 2, fs), COL[1], "start"))
    a = q[3]; body.append(t(a[0] + 16, a[1] + 26, "e(P)", COL[1], "start"))
    return svg("0 0 620 490", "The product of two segments, a square, embedded as the middle section of a tetrahedron.", body)


def orders():
    # the three orders of the six-point example, as ranks 1 to 6
    T = grid(3, 2)
    body = []
    for i in range(3):
        V, pos = placer(50 + i * 290, 34, 220)
        ranked = sorted(T, key=key(i))
        body.append(f'<polygon points="{" ".join(f"{a:.1f},{b:.1f}" for a, b in V)}" fill="none" stroke="{GREY}" stroke-width="1.2"/>')
        for v in range(3):                            # one band for each value of x_i
            row = [pos(x) for x in ranked if x[i] == v]
            body.append(f'<polyline points="{" ".join("%.1f,%.1f" % q for q in row + row[-1:])}" fill="none" stroke="{COL[i]}" '
                        f'stroke-opacity="0.2" stroke-width="38" stroke-linecap="round" stroke-linejoin="round"/>')
        for r, x in enumerate(ranked, 1):
            a, b = pos(x); top = r == len(ranked)
            body.append(f'<circle cx="{a:.1f}" cy="{b:.1f}" r="13" fill="{INK if top else "#fff"}" stroke="{INK}" stroke-width="1.3"/>')
            body.append(f'<text x="{a:.1f}" y="{b+5.5:.1f}" text-anchor="middle" font-size="16" fill="{"#fff" if top else INK}">{r}</text>')
        cx = (V[0][0] + V[1][0]) / 2
        body.append(f'<text x="{cx:.1f}" y="{V[0][1]+52:.1f}" text-anchor="middle" font-size="21" fill="{INK}">{sub("&lt;", i + 1, 21)}</text>')
    return svg("0 0 900 300", "The three orders of the six-point example. Each panel numbers the six points from least to greatest.", body)

def building_walk():
    # the building with the coloring of Chapter 2 and the walk of type 1
    i = 0
    T = grid(3, 2); rooms, doors = rooms_and_doors(T, 3)
    c = {x: color(x, 2) for x in T}
    inc = incidence(rooms, doors)
    path = walk(T, 3, c, i, rooms)
    step = {cell: k for k, cell in enumerate(path, 1)}
    open_cell = lambda cell: colorful(cell, c) or typed_nc(cell, c, i)
    under, lines, marks, labels, badges = [], [], [], [], []
    def badge(x, y, k):
        badges.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="9.5" fill="{COL[0]}"/>'
                      f'<text x="{x:.1f}" y="{y+4.3:.1f}" text-anchor="middle" font-size="12.5" font-weight="600" fill="#fff">{k}</text>')
    for d, rs in inc.items():
        x1, y1 = BUILDING_AT[cell_key(rs[0])]
        if d[0]:
            x2, y2 = BUILDING_AT[cell_key(rs[1])]; at = 0.5
        else:
            x2, y2, dx, dy, anchor = OUTSIDE_TO[cell_key(d).split("|")[1]]; at = 0.7
            st, ct = cell_text(d)
            labels.append(f'<text x="{x2+dx:.1f}" y="{y2+dy:.1f}" text-anchor="{anchor}" font-size="14" font-style="italic" '
                          f'fill="{INK if d in step else MUTED}">outside door ({st}, {ct})</text>')
        unlocked = open_cell(d)
        if d in step:
            under.append(passage(x1, y1, x2, y2, COL[0], 7).replace("/>", ' stroke-opacity="0.35"/>'))
        lines.append(passage(x1, y1, x2, y2, GREY if unlocked else MUTED, 1.4 if unlocked else 1))
        marks.append(door_mark(x1, y1, x2, y2, at, INK if unlocked else MUTED))
        if d in step:
            mx, my = x1 + (x2 - x1) * at, y1 + (y2 - y1) * at
            nx, ny = -(y2 - y1), (x2 - x1); nn = math.hypot(nx, ny); nx, ny = nx / nn, ny / nn
            if ny > 0 or (ny == 0 and nx > 0): nx, ny = -nx, -ny
            badge(mx + 19 * nx, my + 19 * ny, step[d])
    boxes = []
    for r in rooms:
        x, y = BUILDING_AT[cell_key(r)]
        boxes.append(room_box(x, y, r, emph=colorful(r, c), c=c, muted=not open_cell(r)))
        if r in step:
            w = {1: 78, 2: 126, 3: 174}[len(r[0])]
            badge(x + w / 2, y - 22, step[r])
    return svg("0 0 656 574", "The building of the six-point example with its goods colored. The walk of type 1 runs "
               "from the outside door through two rooms to the colorful room.", under + lines + marks + boxes + labels + badges)

def push_bars():
    # the worked example of Chapter 4: x, the pushed point, and the result
    sizes = (2, 3); N = sum(sizes); w = [n / N for n in sizes]; u = 1 / N
    x = [0.7, 0.3, 0.0, 0.0, 0.0]
    blocks = [range(0, 2), range(2, 5)]
    s = lambda v: [sum(v[k] for k in b) for b in blocks]
    d = sum(max(0.0, w[i] - s(x)[i]) for i in range(2)); t = d / (1 + d)
    y = [(1 - t) * v + t * u for v in x]
    sy = s(y)
    p = [[y[k] / sy[i] for k in b] for i, b in enumerate(blocks)]
    X0, W, H = 96, 520, 36
    tint = (COL[1], COL[2])
    def num(v):
        if abs(v - 1 / 3) < 1e-9: return "1/3"
        return ("%.4f" % v).rstrip("0").rstrip(".") if abs(v * 1e4 - round(v * 1e4)) < 1e-6 else "%.3f" % v
    body = []
    def bar(top, widths, values, gap=0.0):
        a = X0
        for i, b in enumerate(blocks):
            for j, k in enumerate(b):
                wd = widths[k] * W
                if wd > 0:
                    body.append(f'<rect x="{a:.1f}" y="{top}" width="{wd:.1f}" height="{H}" fill="{tint[i]}" '
                                f'fill-opacity="{0.42 if j % 2 == 0 else 0.24}" stroke="{INK}" stroke-width="1"/>')
                    if wd > 34:
                        body.append(f'<text x="{a+wd/2:.1f}" y="{top+H/2+4.5:.1f}" text-anchor="middle" font-size="13" fill="{INK}">{num(values[k])}</text>')
                a += wd
            a += gap
    label = lambda top, t_: body.append(f'<text x="{X0-16}" y="{top+H/2+6:.1f}" text-anchor="end" font-size="20" font-style="italic" fill="{INK}">{t_}</text>')
    rows = (46, 116, 186)
    label(rows[0], "x"); bar(rows[0], x, x)
    label(rows[1], "x′"); bar(rows[1], y, y)
    flat = [w[i] * p[i][j] for i in range(2) for j in range(sizes[i])]
    label(rows[2], "p(x)"); bar(rows[2], flat, [v for q in p for v in q])
    gx = X0 + w[0] * W
    body.append(f'<line x1="{gx:.1f}" y1="{rows[0]-14}" x2="{gx:.1f}" y2="{rows[2]+H+12}" stroke="{INK}" stroke-width="1.2" stroke-dasharray="4 4"/>')
    body.append(f'<text x="{gx:.1f}" y="{rows[0]-22}" text-anchor="middle" font-size="15" font-style="italic" fill="{INK}">'
                f'{sub("w", 1, 15)}<tspan dy="-3.75"> = 2/5</tspan></text>')
    for i, name in enumerate(("block 1", "block 2")):
        a = X0 + (w[0] / 2 if i == 0 else w[0] + w[1] / 2) * W
        body.append(f'<text x="{a:.1f}" y="{rows[2]+H+30}" text-anchor="middle" font-size="15" font-style="italic" fill="{tint[i]}">{name}</text>')
    return svg("0 0 650 270", "The worked example as three bars: the point x with an empty second block, "
               "the pushed point, and the result with each block rescaled.", body)

def retraction_diagram():
    # g = e o f o p on X, built from f on Y
    L, R, T_, B = 150, 400, 60, 190
    node = lambda x, y, t_: (f'<text x="{x}" y="{y+8}" text-anchor="middle" font-size="26" font-style="italic" fill="{INK}">{t_}</text>')
    arrow = lambda x1, y1, x2, y2: (f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" stroke="{INK}" stroke-width="1.5" marker-end="url(#ah)"/>')
    lab = lambda x, y, t_, anchor="middle", c=INK: (f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-size="19" font-style="italic" fill="{c}">{t_}</text>')
    # the composite is set letter by letter, with the rings drawn, so that
    # it does not depend on the composition glyph of the fallback font
    cx, cy = (L + R) / 2, T_ - 14
    comp = "".join(lab(cx + dx, cy, t_) for dx, t_ in ((-50, "g"), (-30, "="), (-10, "e"), (20, "f"), (50, "p")))
    comp += "".join(f'<circle cx="{cx + dx}" cy="{cy - 5}" r="2.8" fill="none" stroke="{INK}" stroke-width="1.2"/>' for dx in (5, 35))
    body = [f'<defs>{arrowhead("ah", INK)}</defs>',
            node(L, T_, "X"), node(R, T_, "X"), node(L, B, "Y"), node(R, B, "Y"),
            arrow(L + 26, T_, R - 26, T_), arrow(L + 26, B, R - 26, B),
            arrow(L, T_ + 24, L, B - 22), arrow(R, B - 22, R, T_ + 24),
            comp, lab((L + R) / 2, B + 28, "f"),
            lab(L - 16, (T_ + B) / 2 + 6, "p", "end"), lab(R + 16, (T_ + B) / 2 + 6, "e", "start"),
            lab(L - 30, T_ + 7, sub("Δ", "N", 19) + '<tspan dy="-4.75"> =</tspan>', "end", GREY), lab(L - 30, B + 7, "P =", "end", GREY)]
    return svg("30 14 440 216", "A square of maps: p from X down to Y, f from Y to Y, e from Y up to X, "
               "and the composite g from X to X.", body)

if __name__ == "__main__":
    os.makedirs("assets", exist_ok=True)
    open("assets/colorful-rooms.svg", "w").write(home())
    s, path, c = walk_figure(); open("assets/walk.svg", "w").write(s)
    open("assets/shrinking-rooms.svg", "w").write(shrink())
    open("assets/six-points.svg", "w").write(six_points())
    open("assets/one-room.svg", "w").write(one_room())
    open("assets/building.svg", "w").write(building())
    open("assets/internal-door.svg", "w").write(internal_door())
    open("assets/retraction-triangle.svg", "w").write(retraction_triangle())
    open("assets/square-in-tetrahedron.svg", "w").write(square_in_tetrahedron())
    open("assets/orders.svg", "w").write(orders())
    open("assets/building-walk.svg", "w").write(building_walk())
    open("assets/push-bars.svg", "w").write(push_bars())
    open("assets/retraction-diagram.svg", "w").write(retraction_diagram())
    print("fixed point", fixed_point())
    for p in path:
        s_, C = p
        kind = "room" if len(C) == len(s_) else "door"
        print(kind, sorted(s_), sorted(i + 1 for i in C), [c[x] + 1 for x in sorted(s_)])

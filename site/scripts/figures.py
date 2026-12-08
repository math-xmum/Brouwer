"""Draw the SVG figures of the site from the worked example.

Run from the site folder:  python3 scripts/figures.py
"""
import math, os, sys
sys.path.insert(0, os.path.dirname(__file__))
from scarf_example import grid, rooms_and_doors, color, colorful, walk, fast_walk, A, F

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

if __name__ == "__main__":
    os.makedirs("assets", exist_ok=True)
    open("assets/colorful-rooms.svg", "w").write(home())
    s, path, c = walk_figure(); open("assets/walk.svg", "w").write(s)
    open("assets/shrinking-rooms.svg", "w").write(shrink())
    open("assets/six-points.svg", "w").write(six_points())
    print("fixed point", fixed_point())
    for p in path:
        s_, C = p
        kind = "room" if len(C) == len(s_) else "door"
        print(kind, sorted(s_), sorted(i + 1 for i in C), [c[x] + 1 for x in sorted(s_)])

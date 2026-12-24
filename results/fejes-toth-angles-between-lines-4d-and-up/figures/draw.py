"""Recreate the pictures. Python 3 and Pillow. They illustrate the question and are not a part of any proof.

six-lines.gif, six-lines.png   six lines in ordinary space, spread out evenly and in three piles
"""
from functools import lru_cache
import math
import os
from pathlib import Path
from PIL import Image, ImageDraw, ImageFont

HERE = Path(__file__).resolve().parent
BG, PANEL, EDGE, INK, SOFT = "#0e1728", "#152238", "#2a3c56", "#f0f5ff", "#adbed7"
GREEN, ORANGE, BLUE = "#1fa88f", "#d0812a", "#5b8def"
EVEN = math.atan(2 / (1 + math.sqrt(5)))       # the six diagonals of the icosahedron


@lru_cache(None)
def font(size, bold):
    for name in (os.getenv("FONT_BOLD" if bold else "FONT_REGULAR"),
                 "segoeuib.ttf" if bold else "segoeui.ttf",
                 "DejaVuSans-Bold.ttf" if bold else "DejaVuSans.ttf"):
        if name:
            try:
                return ImageFont.truetype(name, size)
            except OSError:
                pass
    raise RuntimeError("Set FONT_REGULAR and FONT_BOLD to TrueType font paths.")


# ---------- six lines ----------
def lines(a):
    """Three pairs of lines. The two lines of a pair enclose the angle 2a. a = EVEN: evenly spread, a = 0: three piles."""
    s, c = math.sin(a), math.cos(a)
    return [((s, 0, c), BLUE), ((-s, 0, c), BLUE), ((c, s, 0), ORANGE), ((c, -s, 0), ORANGE), ((0, c, s), GREEN), ((0, c, -s), GREEN)]


def angle_sum(a):
    v = [x for x, _ in lines(a)]
    return sum(math.degrees(math.acos(min(1, abs(sum(p*q for p, q in zip(v[i], v[j]))))))
               for i in range(6) for j in range(i+1, 6))


assert round(angle_sum(EVEN)) == 952 and round(angle_sum(0)) == 1080
W, H = 1152, 648


def picture(a, turn):
    k = 2                                      # draw at double size, then reduce
    im = Image.new("RGB", (k*W, k*H), BG)
    draw = ImageDraw.Draw(im)

    def label(x, y, msg, size, color=INK, bold=False, anchor="lm"):
        draw.text((k*x, k*y), msg, font=font(k*size, bold), anchor=anchor, fill=color)

    label(46, 48, "Six lines through one point", 36, INK, True)
    label(47, 94, "How should they point so that the angles between them add up to as much as possible?", 21, SOFT)
    draw.rounded_rectangle((k*28, k*126, k*(W-28), k*(H-22)), radius=k*18, fill=PANEL, outline=EDGE, width=k*2)
    cx, cy, r = 322, 376, 212
    draw.ellipse((k*(cx-r), k*(cy-r), k*(cx+r), k*(cy+r)), outline=EDGE, width=k*2)
    ct, st, cu, su = math.cos(turn), math.sin(turn), math.cos(0.42), math.sin(0.42)

    def project(p):
        x, y, z = p
        x, y = ct*x - st*y, st*x + ct*y
        return x, -(cu*z - su*y), cu*y + su*z   # right, down, distance from the viewer

    halves = []
    for n, (v, color) in enumerate(lines(a)):
        x, y, z = project(v)
        size = math.hypot(x, y) or 1
        shift = (1 - a/EVEN) * (4.6 if n % 2 else -4.6)
        ox, oy = -y/size*shift, x/size*shift
        for s in (1, -1):
            halves.append((-s*z, s*x, s*y, ox, oy, color))
    for depth, x, y, ox, oy, color in sorted(halves):
        rgb = [int(color[i:i+2], 16) for i in (1, 3, 5)]
        back = [int(PANEL[i:i+2], 16) for i in (1, 3, 5)]
        t = 0.62 + 0.38*max(-1, min(1, depth))
        c = tuple(round(b + (f-b)*t) for f, b in zip(rgb, back))
        x0, y0, x1, y1 = cx+ox, cy+oy, cx+ox+r*x, cy+oy+r*y
        draw.line((k*x0, k*y0, k*x1, k*y1), fill=c, width=k*7)
        for px, py in ((x0, y0), (x1, y1)):
            draw.ellipse((k*(px-3.4), k*(py-3.4), k*(px+3.4), k*(py+3.4)), fill=c)
    total = angle_sum(a)
    label(640, 214, "Sum of the 15 angles", 24, SOFT)
    label(636, 278, f"{total:.0f}°", 76, INK, True)
    lo, hi, left, right = 940, 1080, 640, 1066
    draw.rounded_rectangle((k*left, k*344, k*right, k*358), radius=k*7, fill=EDGE)
    draw.rounded_rectangle((k*left, k*344, k*(left+14+(right-left-14)*(total-lo)/(hi-lo)), k*358), radius=k*7, fill=GREEN)
    even, piles = a > 0.97*EVEN, a < 0.03*EVEN
    label(640, 418, "Spread out evenly: 952°", 25, INK if even else SOFT, even)
    label(640, 458, "Three piles at right angles: 1080°", 25, INK if piles else SOFT, piles)
    label(640, 512, "In ordinary space nothing beats the piles", 19, SOFT)
    label(640, 540, "(six lines: Fejes Tóth 1959, any number", 19, SOFT)
    label(640, 568, "of lines: Chen, Hu and Xu 2026).", 19, SOFT)
    return im.resize((W, H), Image.LANCZOS)


def animation():
    ease = lambda t: t*t*(3-2*t)
    steps = [EVEN]*14 + [EVEN*(1-ease(i/34)) for i in range(1, 35)] + [0]*24 + [EVEN*ease(i/22) for i in range(1, 23)]
    n = len(steps)
    frames = [picture(a, 0.52 + 0.24*math.sin(2*math.pi*i/n)) for i, a in enumerate(steps)]
    palette = frames[30].quantize(96, method=Image.Quantize.MEDIANCUT)
    small = [f.quantize(palette=palette, dither=Image.Dither.NONE) for f in frames]
    small[0].save(HERE/"six-lines.gif", save_all=True, append_images=small[1:], duration=70, loop=0, optimize=True)
    pair = Image.new("RGB", (W, H), BG)
    pair.paste(picture(0, 0.52))
    pair.save(HERE/"six-lines.png", optimize=True)


if __name__ == "__main__":
    animation()
    print({p.name: p.stat().st_size for p in sorted(HERE.glob("*.[gp][in][fg]"))})

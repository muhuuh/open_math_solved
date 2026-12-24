"""Recreate the pictures. Python 3 and Pillow. They illustrate the question and are not a part of any proof.

coins.gif, coins.png   six people, six chairs, the plan "three pairs": one coin for all against one coin each
"""
from functools import lru_cache
from itertools import permutations
import os
from pathlib import Path
from PIL import Image, ImageDraw, ImageFont

HERE = Path(__file__).resolve().parent
BG, PANEL, EDGE, INK, SOFT = "#0e1728", "#152238", "#2a3c56", "#f0f5ff", "#adbed7"
GREEN, ORANGE, BLUE = "#1fa88f", "#d0812a", "#5b8def"
W, H, N = 1152, 648, 6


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


# ---------- the two chances ----------
def chance(i, j, t):
    """Person i takes chair j: random pick with probability 1 - t, the plan 'three pairs' with probability t."""
    return (1 - t)/N + (t/2 if i//2 == j//2 else 0)


@lru_cache(None)
def each(t):
    """One coin each: the permanent of the mixed matrix."""
    total = 0
    for p in permutations(range(N)):
        x = 1
        for i, j in enumerate(p):
            x *= chance(i, j, t)
        total += x
    return total


def together(t):
    """One coin for all."""
    return (1 - t)*each(0) + t*each(1)


assert round(100*each(0), 2) == 1.54 and each(1) == 0.125
assert round(100*each(0.5), 2) == 2.34 and round(100*together(0.5), 2) == 7.02
CURVE = [(i/60, each(i/60)) for i in range(31)]


def picture(t):
    k = 2                                      # draw at double size, then reduce
    im = Image.new("RGB", (k*W, k*H), BG)
    draw = ImageDraw.Draw(im)

    def label(x, y, msg, size, color=INK, bold=False, anchor="lm"):
        draw.text((k*x, k*y), msg, font=font(k*size, bold), anchor=anchor, fill=color)

    def mix(color, share, back=PANEL):
        f, b = ([int(c[i:i+2], 16) for i in (1, 3, 5)] for c in (color, back))
        return tuple(round(y + (x-y)*share) for x, y in zip(f, b))

    label(46, 48, "One coin for the whole group, or one coin each?", 36, INK, True)
    label(47, 94, "Six people pick six chairs. What is the chance that all six chairs are different?", 21, SOFT)
    draw.rounded_rectangle((k*28, k*126, k*(W-28), k*(H-22)), radius=k*18, fill=PANEL, outline=EDGE, width=k*2)

    # left: people, chairs and the probabilities of one person
    xs = [92 + 78*i for i in range(N)]
    top, bottom = 246, 440
    pairs = sorted(((chance(i, j, t), i, j) for i in range(N) for j in range(N)))
    for p, i, j in pairs:
        color = (BLUE, ORANGE, GREEN)[i//2] if i//2 == j//2 else SOFT
        strength = 0.14 + 0.86*(p - 1/12)/(1/3 - 1/12)
        draw.line((k*xs[i], k*(top+22), k*xs[j], k*(bottom-20)), fill=mix(color, strength), width=round(k*(1 + 5*(p - 1/12)/(1/4))))
    label(287, 176, "People", 21, SOFT, anchor="mm")
    label(287, 512, "Chairs", 21, SOFT, anchor="mm")
    for i, x in enumerate(xs):
        color = (BLUE, ORANGE, GREEN)[i//2]
        draw.ellipse((k*(x-10), k*(top-32), k*(x+10), k*(top-12)), fill=color)
        draw.pieslice((k*(x-19), k*(top-10), k*(x+19), k*(top+34)), 180, 360, fill=color)
        draw.rounded_rectangle((k*(x-17), k*(bottom-12), k*(x+17), k*(bottom+4)), radius=k*4, fill=color)
        draw.rectangle((k*(x-15), k*(bottom+4), k*(x-10), k*(bottom+34)), fill=color)
        draw.rectangle((k*(x+10), k*(bottom+4), k*(x+15), k*(bottom+34)), fill=color)
    label(287, 556, "Random pick, or the plan: each pair has two chairs of its own", 18, SOFT, anchor="mm")
    draw.line((k*560, k*150, k*560, k*(H-46)), fill=EDGE, width=k*2)

    # right: the two chances
    left, right, low, high, most = 652, 1084, 520, 236, 0.075
    px = lambda s: left + (right-left)*s/0.5
    py = lambda c: low - (low-high)*c/most
    label(604, 176, "Chance that all six chairs are different", 21, SOFT)
    for c in (0, 0.02, 0.04, 0.06):
        draw.line((k*left, k*py(c), k*right, k*py(c)), fill=EDGE, width=k*(2 if c == 0 else 1))
        label(left-12, py(c), f"{100*c:.0f} %", 17, SOFT, anchor="rm")
    for s in (0, 0.25, 0.5):
        label(px(s), low+22, f"{100*s:.0f} %", 17, SOFT, anchor="mm")
    label((left+right)/2, low+50, "How often the coin chooses the plan", 18, SOFT, anchor="mm")
    draw.line([(k*px(s), k*py(together(s))) for s, _ in CURVE], fill=mix(GREEN, 0.35), width=k*3)
    draw.line([(k*px(s), k*py(c)) for s, c in CURVE], fill=mix(ORANGE, 0.35), width=k*3)
    done = [s for s, _ in CURVE if s < t] + [t]
    if len(done) > 1:
        draw.line([(k*px(s), k*py(together(s))) for s in done], fill=GREEN, width=k*6, joint="curve")
        draw.line([(k*px(s), k*py(each(s))) for s in done], fill=ORANGE, width=k*6, joint="curve")
    draw.line((k*px(t), k*py(together(t)), k*px(t), k*py(each(t))), fill=SOFT, width=k*2)
    for c, color in ((together(t), GREEN), (each(t), ORANGE)):
        draw.ellipse((k*(px(t)-8), k*(py(c)-8), k*(px(t)+8), k*(py(c)+8)), fill=color, outline=INK, width=k*2)
    label(672, 222, f"One coin for all: {100*together(t):.2f} %", 24, GREEN, True)
    label(672, 256, f"One coin each: {100*each(t):.2f} %", 24, ORANGE, True)
    return im.resize((W, H), Image.LANCZOS)


def animation():
    ease = lambda s: s*s*(3-2*s)
    steps = [0]*10 + [0.5*ease(i/38) for i in range(1, 39)] + [0.5]*26 + [0.5*ease(1-i/20) for i in range(1, 21)]
    steps = [round(s, 4) for s in steps]
    frames = [picture(s) for s in steps]
    palette = frames[50].quantize(96, method=Image.Quantize.MEDIANCUT)
    small = [f.quantize(palette=palette, dither=Image.Dither.NONE) for f in frames]
    small[0].save(HERE/"coins.gif", save_all=True, append_images=small[1:], duration=70, loop=0, optimize=True)
    picture(0.5).save(HERE/"coins.png", optimize=True)


if __name__ == "__main__":
    animation()
    print({p.name: p.stat().st_size for p in sorted(HERE.glob("*.[gp][in][fg]"))})

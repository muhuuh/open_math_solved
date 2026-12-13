"""Plot the four complex summands at t = 13.87. Run with Python 3.11+."""
from math import cos, log, sin
from pathlib import Path

T = 13.87
SCALE = 900
START = complex(80, 244)
parts = [
    '<svg xmlns="http://www.w3.org/2000/svg" width="1060" height="336" viewBox="0 0 1060 336" role="img" aria-labelledby="title desc">',
    '<title id="title">Four arrows at t = 13.87</title>',
    '<desc id="desc">The unit arrow points right. The arrows for 5, 2 and 3 return close to the start, leaving a gap of about 0.0241 units.</desc>',
    '<rect width="1060" height="336" fill="#fafaf7" rx="18"/>',
    '<g font-family="DejaVu Sans, Arial, sans-serif" font-size="24" fill="#142e44">',
]


def point(z):
    return f"{z.real:.3f},{z.imag:.3f}"


def label(x, y, text, color="#142e44", size=24):
    parts.append(f'<text x="{x}" y="{y}" text-anchor="middle" fill="{color}" '
                 f'font-size="{size}" font-weight="600">{text}</text>')


def arrow(a, b, color):
    u = (b - a) / abs(b - a)
    tip_base = b - 20 * u
    parts.append(f'<path d="M {point(a)} L {point(b - 14 * u)}" stroke="{color}" '
                 'stroke-linecap="round" stroke-width="6"/>')
    parts.append(f'<polygon points="{point(b)} {point(tip_base + 9j*u)} '
                 f'{point(tip_base - 9j*u)}" fill="{color}"/>')


def plot():
    end = START
    # Positive screen y points down, so exp(-it log n) uses +sin here.
    for n, color, x, y in [(1, "#142e44", 530, 278), (5, "#86500e", 914, 192),
                            (2, "#126e66", 596, 116), (3, "#4056ab", 210, 146)]:
        angle = T * log(n)
        origin = end
        end += SCALE * complex(cos(angle), sin(angle)) / n
        arrow(origin, end, color)
        label(x, y, "1" if n == 1 else f"1/{n}", color)
    label(941, 47, f"t = {T}", size=22)
    gap = abs(end - START) / SCALE
    parts.extend([
        f'<path d="M {point(START)} L {point(end)}" stroke="#b12d42" stroke-width="4" stroke-dasharray="4 3"/>',
        '<circle cx="80" cy="244" r="6" fill="#142e44"/>',
        f'<circle cx="{end.real:.3f}" cy="{end.imag:.3f}" r="5" fill="#b12d42"/>',
        '<path d="M 90 255 L 90 277 L 108 292" fill="none" stroke="#b12d42" stroke-width="2"/>',
    ])
    label(193, 302, f"gap ≈ {gap:.4f}", "#a02337", 23)
    parts.append("</g>\n</svg>")
    Path(__file__).with_name("arrows.svg").write_text("\n".join(parts) + "\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    plot()

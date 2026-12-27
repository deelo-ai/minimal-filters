"""Render a region graph over its label image (sanity check)."""
import sys
import numpy as np
from PIL import Image, ImageDraw
import regions


def render(g, lab, path, scale=1):
    rng = np.random.default_rng(1)
    pal = rng.integers(60, 230, size=(lab.max() + 1, 3)).astype(np.uint8)
    pal[0] = (0, 0, 0)
    img = Image.fromarray(pal[lab]).convert("RGB")
    if scale != 1:
        img = img.resize((img.width * scale, img.height * scale), Image.NEAREST)
    d = ImageDraw.Draw(img)
    for r in g["rooms"]:
        d.text((r["cx"] * scale, r["cy"] * scale), str(r["id"]) + (r["cat"] or "")[:3], fill=(0, 0, 0))
    for k, e in enumerate(g["doors"]):
        x, y = e["cx"] * scale, e["cy"] * scale
        d.ellipse([x - 4, y - 4, x + 4, y + 4], outline=(255, 0, 0), width=2)
    img.save(path)


if __name__ == "__main__":
    src, name, out = sys.argv[1], sys.argv[2], sys.argv[3]
    g, lab = regions.load_ipa(name) if src == "ipa" else regions.load_houseexpo(name)
    render(g, lab, out, int(sys.argv[4]) if len(sys.argv) > 4 else 1)

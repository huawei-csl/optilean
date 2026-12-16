"""Rebuild the standalone array simulator from its Spire designs and recorded results."""
import base64
import hashlib
import json
from pathlib import Path

from experiments.archive import RESULTS, ROOT, read
from .emit_js import emit, load_netlist

HERE = Path(__file__).resolve().parent
# The recorded comparisons cover this catalog, generated JavaScript and array harness.
CHECKED_SIMULATION = "078ed3aac31c9d61e9ef7cd0ef42213548409c6e70a117ebd8bf49f830429873"

# Font family, CSS weights and Latin subset file (see fonts/README.md).
FONTS = [("Inter", "400 600", "inter-latin.woff2"), ("JetBrains Mono", "400 500", "jetbrains-mono-latin.woff2"),
         ("Poppins", "600", "poppins-600-latin.woff2"), ("Poppins", "700", "poppins-700-latin.woff2")]
FONT_NOTE = ("/* Fonts: Inter (Copyright 2016 The Inter Project Authors, https://github.com/rsms/inter), JetBrains "
             "Mono (Copyright 2020 The JetBrains Mono Project Authors, https://github.com/JetBrains/JetBrainsMono) and "
             "Poppins (Copyright 2020 The Poppins Project Authors, https://github.com/itfoundry/Poppins), each under "
             "the SIL Open Font License 1.1, https://openfontlicense.org */")


def b64(path: Path) -> str:
    return base64.b64encode(path.read_bytes()).decode()


def fonts() -> str:
    """The fonts as `@font-face` rules with the files written in, so the page loads nothing from another server."""
    face = ("@font-face {{ font-family: '{}'; font-style: normal; font-weight: {}; font-display: swap; "
            "src: url(data:font/woff2;base64,{}) format('woff2'); }}")
    return "\n".join([FONT_NOTE] + [face.format(fam, w, b64(HERE / "fonts" / f)) for fam, w, f in FONTS])


def design_path(contract, ident):
    archived = RESULTS / contract / "lean" / "designs" / ident / "design.py"
    if archived.is_file():
        return archived
    return HERE / "designs" / f"{ident}.py"


def simulation():
    catalog = read(HERE / "catalog.json")
    models = []
    for contract, designs in (("c1", catalog["cores"]), ("c3", catalog["routers"])):
        for design in designs:
            ident = design["id"]
            netlist = load_netlist(design_path(contract, ident))
            models.append(f"{json.dumps(ident)}:{emit(netlist, ident)}")

    data = ("const OPTILEAN = Object.assign(" + json.dumps(catalog) + ",{designs:{\n"
            + ",\n".join(models) + "\n}});")
    harness = (HERE / "harness.js").read_text()
    script = data + "\n" + harness
    if hashlib.sha256(script.encode()).hexdigest() != CHECKED_SIMULATION:
        raise SystemExit("Simulation differs from the recorded checks. Review the designs, "
                         "Spire version, emitter, harness and catalog before reusing those results.")
    return script


def main():
    page = (HERE / "template.html").read_text()
    parts = {
        "@LOGO@": b64(ROOT / "assets" / "optilean_logo.png"),
        "@FONTS@": fonts(),
        "@SIMULATION@": simulation(),
        "@UI@": (HERE / "ui.js").read_text(),
    }
    for key, value in parts.items():
        if page.count(key) != 1:
            raise ValueError(f"Expected {key} once in template.html")
        page = page.replace(key, value)

    out = ROOT / "build" / "simulator" / "index.html"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(page)
    print(f"Wrote {out.relative_to(ROOT)}")


if __name__ == "__main__":
    main()

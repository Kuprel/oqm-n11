# /// script
# requires-python = ">=3.11"
# dependencies = ["pypdf", "reportlab"]
# ///
"""Build the local research note with Tectonic and add navigation and page marks."""
from io import BytesIO
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from pypdf import PdfReader, PdfWriter
from reportlab.lib.colors import HexColor
from reportlab.pdfgen import canvas

BASE = Path(__file__).resolve().parent
OUT = BASE.parent / "output" / "pdf" / "N11-visibility-series.pdf"
SECTIONS = (
    "The threshold formula",
    "Signs and spherical quadrature",
    "The axial radius and the averaging kernel",
    "The local model and boundary measure",
    "The determinant estimate",
    "Rational moments",
    "Convergence and error",
    "Interpretation and checks",
    "Paired certificates",
)


def frame(index, title):
    stream = BytesIO()
    c = canvas.Canvas(stream, pagesize=(612, 792))
    c.setFont("Helvetica-Bold", 9)
    c.setFillColor(HexColor("#006961"))
    c.drawString(75.6, 747, "N11     /     BELL LOCALITY")
    c.setFillColor(HexColor("#435E6A"))
    c.setFont("Helvetica", 9)
    c.drawRightString(536.4, 747, title)
    c.setLineWidth(0.65)
    c.setStrokeColor(HexColor("#A5BBB9"))
    for y in [738, 58]:
        c.line(75.6, y, 536.4, y)
    c.drawString(75.6, 41, "Projective Werner threshold    /    Local research draft")
    c.drawRightString(536.4, 41, f"{index}   /   {len(SECTIONS)}")
    c.save()
    return PdfReader(stream).pages[0]


def main():
    with TemporaryDirectory() as tmp:
        subprocess.run(["tectonic", "Visibility.tex", "--outdir", tmp], cwd=BASE, check=True)
        pdf = PdfReader(BytesIO((Path(tmp) / "Visibility.pdf").read_bytes()))
    document = PdfWriter()
    for index, (page, title) in enumerate(zip(pdf.pages, SECTIONS, strict=True), 1):
        document.add_page(page).merge_page(frame(index, title))
        document.add_outline_item(title=title, page_number=index-1)
    document.add_metadata({
        "/Title": "A determinant series for the projective Werner threshold",
        "/Subject": "Open Quantum Problems N11. Local research draft.",
    })
    OUT.parent.mkdir(parents=True, exist_ok=True)
    with OUT.open("wb") as f:
        document.write(f)
    print(OUT)


if __name__ == "__main__":
    main()

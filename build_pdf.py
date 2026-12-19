"""Build the six-page draft with pdflatex, pypdf and ReportLab."""
from io import BytesIO
from pathlib import Path
import subprocess
import tempfile

from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen.canvas import Canvas

ROOT = Path(__file__).resolve().parent


def footer(width, height, number, count):
    buf = BytesIO()
    canvas = Canvas(buf, pagesize=(width, height), invariant=True)
    margin = 26 * 72 / 25.4
    canvas.setLineWidth(0.45)
    canvas.setStrokeColorRGB(0.72, 0.79, 0.81)
    canvas.line(margin, 64, width - margin, 64)
    canvas.setFont("Helvetica", 8.5)
    canvas.setFillColorRGB(0.26, 0.36, 0.43)
    canvas.drawString(margin, 48, "LETIAN CHENG    /    NEW SCOTTISH BOOK 4")
    canvas.setFillColorRGB(0, 0.37, 0.34)
    canvas.drawRightString(width - margin, 48, f"{number}   /   {count}")
    canvas.showPage()
    canvas.save()
    buf.seek(0)
    return PdfReader(buf).pages[0]


def main():
    with tempfile.TemporaryDirectory() as tmp:
        for _ in range(2):
            subprocess.run(["pdflatex", "-interaction=nonstopmode",
                            "-halt-on-error", "-output-directory=" + tmp,
                            "paper.tex"], cwd=ROOT, check=True)
        reader = PdfReader(Path(tmp) / "paper.pdf")
        pdf = PdfWriter(clone_from=reader)
        assert len(pdf.pages) == 6
        for n, page in enumerate(pdf.pages, 1):
            box = page.mediabox
            page.merge_page(footer(float(box.width), float(box.height), n, 6))
        pdf.write(ROOT / "paper.pdf")


if __name__ == "__main__":
    main()

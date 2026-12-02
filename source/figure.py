"""Draw the three marked circle packings from the worked example."""
from math import cos, pi, sin
from pathlib import Path
import reportlab
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas


def draw():
    fonts = Path(reportlab.__file__).resolve().parent / "fonts"
    pdfmetrics.registerFont(TTFont("FigureText", str(fonts / "Vera.ttf")))
    pdfmetrics.registerFont(TTFont("FigureItalic", str(fonts / "VeraIt.ttf")))
    canvas = Canvas(str(Path(__file__).with_name("rings.pdf")),
                    pagesize=(465, 105), invariant=True, initialFontName="FigureText")
    canvas.setTitle("Three cyclic packings of the seven-point tile")
    canvas.setAuthor("梁家聪")
    tile = (0, 1, 2, 3, 9, 15, 21)
    colors = ["#184F63", "#A65431", "#4C7851"]
    for cx, length, centers in [(79, 27, (0, 5, 10)),
                                (232.5, 27, (0, 5, 16)),
                                (386, 32, (0, 5, 10))]:
        cy, radius = 59, 35
        occupied = {(a + s) % length: j
                    for j, a in enumerate(centers) for s in tile}
        assert len(occupied) == len(tile)*len(centers)
        canvas.setLineWidth(0.6)
        canvas.setStrokeColor(HexColor("#C3C9C8"))
        canvas.circle(cx, cy, radius, fill=0)
        for site in range(length):
            angle = 2*pi*site/length
            x, y = cx + radius*sin(angle), cy + radius*cos(angle)
            ink = colors[occupied[site]] if site in occupied else "#D3D6D5"
            canvas.setFillColor(HexColor(ink))
            canvas.circle(x, y, 2.5 if site in occupied else 1.75, fill=1, stroke=0)
            if site in centers:
                canvas.setStrokeColor(HexColor(ink))
                canvas.setLineWidth(0.9)
                canvas.circle(x, y, 4.3, fill=0)
        canvas.setFillColor(HexColor("#232C2D"))
        canvas.setFont("FigureItalic", 10)
        canvas.drawCentredString(cx, cy-3, f"L = {length}")
        canvas.setFont("FigureText", 9)
        canvas.drawCentredString(cx, 5, "{" + ", ".join(map(str, centers)) + "}")
    canvas.showPage()
    canvas.save()


if __name__ == "__main__":
    draw()

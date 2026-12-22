"""Validate the ID namespace of each rendered textbook diagram."""
import re
from html.parser import HTMLParser


class DiagramParser(HTMLParser):
    def __init__(self):
        super().__init__()
        self.diagram = None
        self.svg_depth = 0

    def handle_starttag(self, tag, attrs):
        if tag == "figure" and not self.svg_depth:
            figure = dict(attrs)
            if "pl-figure" in figure.get("class", "").split():
                self.diagram = figure["data-diagram"]
                assert re.fullmatch("[a-z0-9-]+", self.diagram)
        if not self.diagram:
            return
        if tag == "svg":
            self.svg_depth += 1
        node = dict(attrs)
        if "id" in node or tag in ("title", "desc", "marker"):
            legacy = (not self.svg_depth and self.diagram == "ch01-syntax"
                      and tag == "span" and node["id"] == "ch01-syn-arrow")
            assert legacy or node.get("id", "").startswith(self.diagram + "-"), (self.diagram, node)

    def handle_endtag(self, tag):
        if tag == "svg" and self.svg_depth:
            self.svg_depth -= 1
        if tag == "figure" and not self.svg_depth:
            self.diagram = None

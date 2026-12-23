namespace Verso.Genre.Manual.Diagrams

/-- Part modules register fixed manuscript illustrations. The instance scope
    comes from figureDiagram, including its suffix for repeat occurrences. -/
abbrev Registry := List (String × (String → Bool → String))

private def styles : String := r#"<style>
@font-face{font-family:'Pretendard Variable';src:url('static/slides/s1/talk-kit/fonts/PretendardVariable.woff2') format('woff2');font-weight:100 900;font-display:swap}
@font-face{font-family:JuliaMono;src:url('static/slides/s1/talk-kit/fonts/JuliaMono-Regular.woff2') format('woff2');font-display:swap}
.pl-figure:has(.dv2) {
  --dv-label:'Pretendard Variable',Pretendard,var(--verso-structure-font-family,system-ui,-apple-system,sans-serif);
  --dv-code:'JuliaMono',var(--verso-code-font-family,ui-monospace,SFMono-Regular,Menlo,monospace);
  margin-inline:0;
}
.dv2 {
  --paper:var(--syn-panel-bg,#fff); --ink:var(--syn-ink,#1f2933);
  --teal:var(--syn-accent,#1d5046); --rust:var(--fig-warn,#974506);
  --line:var(--fig-border,#c9d8d3); --edge:var(--syn-edge,#617681);
  --mist:var(--fig-surface,#f5f8fa); --mint:#e2f3ee; --sand:#fff0dc;
  --change:#bdebd9;
}
@media screen {
  .pl-figure .dv2-scroll {
    min-width:0;max-width:100%;overflow-x:auto;-webkit-overflow-scrolling:touch
  }
  .pl-figure .dv2-scroll:focus-visible {outline:2px solid var(--fig-accent);outline-offset:2px}
  .pl-figure .dv2-scroll > svg.dv2 {min-width:560px}
  html[data-textbook-dark] .dv2 {
    --mint:#163f3b; --sand:#493327; --edge:#a5bec7; --change:#16534b;
  }
}
.dv2 text {text-anchor:middle;fill:var(--ink);font:550 14px var(--dv-label)}
.dv2 .heading {text-anchor:start;font-weight:720;font-size:15px}
.dv2 .code {font:14px var(--dv-code)}
.dv2 .formula {font-family:var(--dv-code)}
.dv2 .key {font-weight:700;font-size:15px}
.dv2 .good {fill:var(--teal);font-weight:700}
.dv2 .bad {fill:var(--rust);font-weight:700}
.dv2 .paper {fill:var(--paper);stroke:var(--line)}
.dv2 .soft {fill:var(--mist);stroke:var(--line)}
.dv2 .positive {fill:var(--mint);stroke:var(--teal)}
.dv2 .negative {fill:var(--sand);stroke:var(--rust)}
.dv2 .band {fill:var(--mint)}
.dv2 .warning {fill:var(--sand)}
.dv2 .change {fill:var(--change);stroke:var(--teal)}
.dv2 .edge,.dv2 .arrow,.dv2 .divider {fill:none;stroke:var(--edge);stroke-width:1.5;stroke-linejoin:round}
.dv2 .arrow {stroke:var(--teal);stroke-width:1.8}
.dv2 .tip {fill:var(--teal)}
.dv2 .divider {stroke:var(--line);stroke-dasharray:4 4}
.pl-figure:has(.dv2) figcaption {margin-top:.6rem}
.pl-figure .pl-trace {
  min-width:0;margin:.7rem 0 0;padding:.6rem;border:1px solid var(--fig-border);
  border-radius:10px;background:var(--fig-panel);font-family:var(--dv-label)
}
.pl-figure .pl-trace legend {font-weight:650;color:var(--fig-accent);padding-inline:.35rem}
.pl-trace-options {display:flex;flex-wrap:wrap;gap:.35rem}
.pl-trace-options > label {
  display:flex;align-items:center;justify-content:center;gap:.25rem;cursor:pointer;
  min-height:44px;min-width:44px;padding-inline:.35rem;border-radius:8px;
  background:var(--fig-surface);accent-color:var(--fig-accent)
}
.pl-trace-options > label:has(:checked) {outline:2px solid var(--fig-accent);font-weight:bold}
.pl-trace-options > div {
  order:1;flex:1 0 100%;min-width:0;margin-top:.25rem;background:var(--fig-surface);
  padding:.65rem;border-radius:8px;box-sizing:border-box;overflow-wrap:anywhere;
  font: .92rem/1.6 var(--dv-code)
}
@supports selector(label:has(:checked)) {
  .pl-trace-options > label:not(:has(:checked)) + div {display:none}
}
@media print {
  .pl-figure .dv2-scroll, .pl-figure .dv2-scroll > svg.dv2 {
    min-width:0;width:100%;overflow:visible
  }
  .pl-figure .pl-trace {display:none}
  .dv2 {
    --paper:white; --mist:white; --ink:#101820; --teal:#123f38; --rust:#712c05;
    --line:#647580; --edge:#354752; --mint:#e5f3ef; --sand:#fff2e2; --change:#d4eee6;
  }
}
@media (forced-colors:active) {
  html .pl-figure .dv2 {
    --paper:Canvas; --mist:Canvas; --mint:Canvas; --sand:Canvas; --change:Canvas;
    --ink:CanvasText; --teal:CanvasText; --rust:CanvasText; --line:CanvasText; --edge:CanvasText;
  }
  .dv2 .negative {stroke-dasharray:5 3}
}
</style>"#

/-- All fragment IDs and reference targets are allocated here. -/
def diagram (scope : String) (height : Nat) (title desc body : String) (syntaxTree := false) : String :=
  let stem := if syntaxTree then scope ++ "-fig" else scope
  let classes := if syntaxTree then "syntax-diagram dv2" else "dv2"
  s!"<div class=\"dv2-scroll\" role=\"region\" aria-labelledby=\"{stem}-title\">" ++
  s!"<svg class=\"{classes}\" viewBox=\"0 0 680 {height}\" role=\"img\" aria-labelledby=\"{stem}-title {stem}-desc\" xmlns=\"http://www.w3.org/2000/svg\">" ++
  s!"<title id=\"{stem}-title\">{title}</title><desc id=\"{stem}-desc\">{desc}</desc>" ++
  s!"<defs><marker id=\"{scope}-arrow\" markerUnits=\"userSpaceOnUse\" viewBox=\"0 0 10 10\" refX=\"10\" refY=\"5\" markerWidth=\"10\" markerHeight=\"10\" orient=\"auto\">" ++
  r#"<path d="M0 0 L10 5 L0 10 L2 5 Z" class="tip"/></marker></defs>"# ++ styles ++ body ++ "</svg></div>"

/-- A mathematical run inside a prose label uses the same face as code nodes. -/
def formula (markup : String) : String :=
  "<tspan class=\"formula\">" ++ markup ++ "</tspan>"

-- Coordinates refer to the visual centre, including the 5-unit baseline offset.
def labelAt (x y : Nat) (markup : String) (kind := "code") : String :=
  s!"<text x=\"{x}\" y=\"{y+5}\" class=\"{kind}\">{markup}</text>"

def stateBox (x y width height : Nat) (tone := "paper") (radius := 8) : String :=
  s!"<rect x=\"{x-width/2}\" y=\"{y-height/2}\" width=\"{width}\" height=\"{height}\" rx=\"{radius}\" class=\"{tone}\"/>"

def edge (path : String) (kind := "edge") : String :=
  s!"<path d=\"{path}\" class=\"{kind}\"/>"

def curvedArrow (scope path : String) : String :=
  s!"<path d=\"{path}\" class=\"arrow\" marker-end=\"url(#{scope}-arrow)\"/>"

def badgePill (x y width : Nat) (value : String) (tone := "positive") (kind := "code good") : String :=
  stateBox x y width 28 tone 14 ++ labelAt x y value kind

/-- Keep the 28-unit rule label above the shaft, with a 7-unit gap. -/
def labeledArrow (scope : String) (left right y width : Nat) (value : String) : String :=
  curvedArrow scope s!"M{left} {y} H{right}" ++ badgePill ((left+right)/2) (y-21) width value "soft" "code"

def opNode (x y : Nat) (op : String) : String :=
  badgePill x y 64 op "positive" "code key good"

def leafNode (x y : Nat) (value : String) : String :=
  stateBox x y 82 28 "soft" ++ labelAt x y value

def stateChip (x y width : Nat) (binding : String) : String :=
  stateBox x y width 24 "change" 6 ++ labelAt x y binding "code good"

def verdict (x y width : Nat) (ok : Bool) (value : String) (math := true) : String :=
  let kind := if math then "key formula " else "key "
  if ok then badgePill x y width ("✓ " ++ value) "positive" (kind ++ "good")
  else badgePill x y width ("✗ " ++ value) "negative" (kind ++ "bad")

/-- A card has a 40-unit title band. Its origin is the top left corner. -/
def panelCard (x y width height step : Nat) (title : String) (warning := false) : String :=
  let tone := if warning then "warning" else "band"
  let ink := if warning then "bad" else "good"
  stateBox (x+width/2) (y+height/2) width height "paper" 10 ++
  edge s!"M{x+1} {y+40} v-30 q0 -9 9 -9 h{width-20} q9 0 9 9 v30 Z" tone ++
  s!"<circle cx=\"{x+24}\" cy=\"{y+20}\" r=\"13\" class=\"paper\"/>" ++
  labelAt (x+24) (y+20) (toString step) ink ++ labelAt (x+46) (y+20) title ("heading " ++ ink)

-- Native radios provide direct selection and previous/next with arrow keys.
-- The static diagram and Table 16.B remain available in print.
def traceChoices (name legend : String) (steps : List (String × String)) : String :=
  let options := steps.zipIdx.map fun ((label, content), i) =>
    let selected := if i == 0 then " checked" else ""
    s!"<label><input type=\"radio\" name=\"{name}\"{selected}/>{label}</label><div aria-live=\"polite\">{content}</div>"
  s!"<fieldset class=\"pl-trace\"><legend>{legend}</legend><div class=\"pl-trace-options\">" ++
    String.join options ++ "</div></fieldset>"

end Verso.Genre.Manual.Diagrams

import PLBook.Diagrams
import VersoManual

open Verso Doc Elab Genre.Manual

namespace Verso.Genre.Manual

/- The first paragraph names the disclosure; the remaining blocks are its contents. -/
block_extension Block.disclosure where
  traverse _ _ _ := pure none
  toTeX := some fun _ render _ _ blocks => blocks.mapM render
  toHtml :=
    open Verso.Output.Html in
    some fun inlineHtml blockHtml _ _ blocks => do
      let some (Lean.Doc.Block.para title) := blocks[0]? | pure .empty
      pure {{<details class="reading-detail"><summary>{{← title.mapM inlineHtml}}</summary>{{← (blocks.extract 1 blocks.size).mapM blockHtml}}</details>}}

@[directive]
meta def disclosure : DirectiveExpanderOf Unit
  | (), blocks => do
    unless blocks.size >= 2 && blocks[0]!.raw.isOfKind ``Lean.Doc.Syntax.para do
      Lean.throwError "Expected a title paragraph followed by disclosure content"
    let args ← blocks.mapM elabBlock
    ``(Verso.Doc.Block.other Block.disclosure #[$[$args],*])

block_extension Block.proofExercise where
  traverse _ _ _ := pure none
  toTeX := some fun _ render _ _ blocks => blocks.mapM render
  toHtml :=
    open Verso.Output.Html in
    some fun _ render _ _ blocks => do
      pure {{<div id="board-exercise">{{← blocks.mapM render}}</div>}}

@[directive]
meta def proofExercise : DirectiveExpanderOf Unit
  | (), blocks => do
    let args ← blocks.mapM elabBlock
    ``(Verso.Doc.Block.other Block.proofExercise #[$[$args],*])

block_extension Block.chapterGuide where
  traverse _ _ _ := pure none
  toTeX := some fun _ render _ _ blocks => blocks.mapM render
  toHtml :=
    open Verso.Output.Html in
    some fun _ render _ _ blocks => do
      pure {{<aside class="chapter-guide">{{← blocks.mapM render}}</aside>}}

@[directive]
meta def chapterGuide : DirectiveExpanderOf Unit
  | (), blocks => do
    let args ← blocks.mapM elabBlock
    ``(Verso.Doc.Block.other Block.chapterGuide #[$[$args],*])

private def hasHangulStr (s : String) : Bool :=
  s.toList.any fun c => 0xAC00 ≤ c.toNat && c.toNat ≤ 0xD7A3

private partial def hasHangulHtml : Verso.Output.Html → Bool
  | Verso.Output.Html.text _ s => hasHangulStr s
  | Verso.Output.Html.tag _ _ c => hasHangulHtml c
  | Verso.Output.Html.seq xs => xs.any hasHangulHtml

open Verso.Output Verso.Output.Html

-- Only render inline contents. Paragraphs are addressable passages in both editions.
block_extension Block.keyTerms where
  traverse _ _ _ := pure none
  toTeX := some fun _ render _ _ blocks => blocks.mapM render
  toHtml := some fun render _ id _ blocks => do
    let #[.ul rows] := blocks | throw <| IO.userError "Expected a key terms table"
    let rows ← rows.mapIdxM fun i row => do
      let #[.ul cells] := row.contents | throw <| IO.userError "Expected a row of terms"
      unless cells.size == 4 do throw <| IO.userError "Expected four columns"
      let cells ← cells.mapM fun cell => do
        let #[.para inlines] := cell.contents | throw <| IO.userError "Expected inline term text"
        let content ← inlines.mapM render
        if i == 0 then pure {{<th scope="col">{{content}}</th>}}
        else pure {{<td>{{content}}</td>}}
      pure {{<tr>{{cells}}</tr>}}
    let ko := hasHangulHtml (.seq rows)
    let heading := "key-terms-" ++ (Lean.toJson id).compress
    let title := if ko then "새 용어와 기호" else "New terms & notation"
    let link := if ko then "전체 용어집" else "Full glossary"
    pure {{<aside class="key-terms" aria-labelledby={{heading}}>
      <div class="key-terms-head"><span id={{heading}} class="key-terms-title">{{title}}</span>
        <a class="key-terms-glossary-link" href="glossary/index.html">{{link}}</a></div>
      <div class="table-scroll"><table class="key-terms-table">
        <thead>{{rows.take 1}}</thead><tbody>{{rows.drop 1}}</tbody>
      </table></div></aside>}}

@[directive]
meta def keyTerms : DirectiveExpanderOf Unit
  | (), blocks => do
    let args ← blocks.mapM elabBlock
    ``(Verso.Doc.Block.other Block.keyTerms #[$[$args],*])

block_extension Block.annotatedFormula where
  traverse _ _ _ := pure none
  toTeX := some fun _ render _ _ blocks => blocks.mapM render
  toHtml := some fun render _ id _ blocks => do
    let #[.para title, .para formula, .ul items] := blocks
      | throw <| IO.userError "Expected title, display formula and callout list"
    let cards ← items.mapIdxM fun i item => do
      let #[.para inlines] := item.contents | throw <| IO.userError "Expected inline callout"
      pure {{<li><span class="af-badge" aria-hidden="true">{{toString (i+1)}}</span>
        <div class="af-body">{{← inlines.mapM render}}</div></li>}}
    let heading := "af-" ++ (Lean.toJson id).compress
    pure {{<figure class="annotated-formula" role="group" aria-labelledby={{heading}}>
      <figcaption id={{heading}} class="af-title">{{← title.mapM render}}</figcaption>
      <div class="af-math">{{← formula.mapM render}}</div>
      <ol class="af-callouts">{{cards}}</ol></figure>}}

@[directive]
meta def annotatedFormula : DirectiveExpanderOf Unit
  | (), blocks => do
    let args ← blocks.mapM elabBlock
    ``(Verso.Doc.Block.other Block.annotatedFormula #[$[$args],*])

-- Keep the first occurrence's published fragments on each page. Verso may
-- traverse a block repeatedly, so remember the block ID instead of counting visits.
private def firstDiagrams (st : TraverseState) :
    Array (Verso.Multi.Path × String × Verso.Multi.InternalId) :=
  ((st.get? `PLBook.firstDiagrams).bind Except.toOption).getD #[]

block_extension Block.figureDiagram (name : String) where
  data := Lean.toJson name
  traverse id data _ := do
    let .str name := data | pure none
    let path := (← read).path
    let first := firstDiagrams (← get)
    unless first.any (fun (p, n, _) => p == path && n == name) do
      modify (·.set `PLBook.firstDiagrams (first.push (path, name, id)))
    pure none
  toTeX := some fun _ render _ _ blocks => blocks.mapM render
  toHtml := some fun render _ id data blocks => do
    let .str name := data | pure .empty
    let #[.para caption] := blocks | pure .empty
    let captionHtml ← caption.mapM render
    let first := (firstDiagrams (← Doc.Html.HtmlT.state)).any (fun (_, _, i) => i == id)
    let scope := if first then name else name ++ "-" ++ (Lean.toJson id).compress
    let some svg := renderDiagram name (hasHangulHtml (.seq captionHtml)) scope | pure .empty
    let classes := if name == "ch01-syntax" then "pl-figure syntax-figure" else "pl-figure"
    -- Keep the old marker fragment outside the newly namespaced SVG.
    let legacy := if first && name == "ch01-syntax" then {{<span id="ch01-syn-arrow"></span>}} else Html.empty
    pure {{<figure class={{classes}} data-diagram={{scope}}>{{legacy}}{{Html.text false svg}}
      <figcaption>{{captionHtml}}</figcaption></figure>}}

structure DiagramArgs where
  name : String

meta instance : ArgParse.FromArgs DiagramArgs DocElabM where
  fromArgs := DiagramArgs.mk <$> .positional `name .string

@[directive]
meta def figureDiagram : DirectiveExpanderOf DiagramArgs
  | ⟨name⟩, blocks => do
    if (renderDiagram name false).isNone then Lean.throwError "Unknown diagram: {name}"
    unless blocks.size == 1 && blocks[0]!.raw.isOfKind ``Lean.Doc.Syntax.para do
      Lean.throwError "Expected a single diagram caption"
    let args ← blocks.mapM elabBlock
    ``(Verso.Doc.Block.other (Block.figureDiagram $(Lean.quote name)) #[$[$args],*])

@[directive]
meta def ch01SyntaxFigure : DirectiveExpanderOf Unit
  | (), blocks => figureDiagram ⟨"ch01-syntax"⟩ blocks

end Verso.Genre.Manual

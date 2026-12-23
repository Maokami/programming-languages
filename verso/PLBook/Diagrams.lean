import PLBook.Diagrams.Part1
import PLBook.Diagrams.Part2
import PLBook.Diagrams.Part2b
import PLBook.Diagrams.Part3
import PLBook.Diagrams.AppendixA

namespace Verso.Genre.Manual

open Diagrams

def renderDiagram (id : String) (ko : Bool) (scope : String := id) : Option String := do
  let some draw := (part1 ++ part2 ++ part3 ++ appendixA).lookup id | Part2b.renderDiagram id ko scope
  return draw scope ko

end Verso.Genre.Manual

-- Chapter 17 workbook: type safety for arithmetic (§17.3–§17.5).
import PLBook.Lambda.ArithSafety

open PLBook.Lambda.Arith

-- 1. Invert the typing judgment and recover the type of the operand.
example {t : Tm} {T : Ty} (h : HasType (.iszero t) T) :
    HasType t .nat := by
  sorry

-- 2. Combine inversion with the canonical form for a value of type Nat.
example {v : Tm} {T : Ty} (hv : Value v) (h : HasType (.iszero v) T) :
    NumVal v := by
  sorry

-- 3. At the end of a path, use preservation and progress together via safety.
example {t t' : Tm} (ht : HasType t .nat) (steps : Steps t t') :
    HasType t' .nat ∧ (Value t' ∨ ∃ next, Step t' next) := by
  sorry

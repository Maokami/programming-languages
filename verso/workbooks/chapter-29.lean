-- Chapter 29 workbook: type safety with an invariant (§29.3).
import PLBook.Lambda.Safety

open PLBook.Lambda.Safety

section
variable {Cfg Ty StTy : Type}
variable {step : Cfg → Cfg → Prop} {typed : StTy → Cfg → Ty → Prop}
variable {le : StTy → StTy → Prop} {isFinal : Cfg → Prop}
variable {st : StTy} {c c' : Cfg} {T : Ty}

-- 1. In the zero-step case, choose a witness for the final store typing.
example (refl : ∀ a, le a a) (ht : typed st c T) :
    ∃ st', le st st' ∧ typed st' c T := by
  sorry

-- 2. Apply progress at the store typing supplied by multi-step preservation.
example (progress : ∀ s d U, typed s d U → isFinal d ∨ ∃ next, step d next)
    (hinv : ∃ st', le st st' ∧ typed st' c' T) :
    isFinal c' ∨ ∃ next, step c' next := by
  sorry

-- 3. Combine the multi-step invariant and the final progress argument for a whole path.
example (refl : ∀ a, le a a) (trans : ∀ a b d, le a b → le b d → le a d)
    (progress : ∀ s d U, typed s d U → isFinal d ∨ ∃ next, step d next)
    (preservation : ∀ s d e U, typed s d U → step d e →
        ∃ s', le s s' ∧ typed s' e U)
    (ht : typed st c T) (path : Steps step c c') :
    (∃ st', le st st' ∧ typed st' c' T) ∧ (isFinal c' ∨ ∃ next, step c' next) := by
  sorry

end

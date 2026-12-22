-- Chapter 16 workbook: the CEK machine (§16.3, §16.5).
import PLBook.Lambda.CEK

open PLBook.CEK

-- 1. Apply M-Abs: evaluating an abstraction returns a closure that saves its environment.
example (x : String) (body : Tm) (env : Env) (k : Kont) :
    Step (.ev (.lam x body) env k) (.ret (.mk x body env) k) := by
  sorry

-- 2. Apply M-Arg: pass the returned function closure to an fn frame.
example (f : Clo) (arg : Tm) (env : Env) (k : Kont) :
    Step (.ret f (.arg arg env k)) (.ev arg env (.fn f k)) := by
  sorry

-- 3. Use the M-Arg transition and Lemma 16.12 to identify the only successor.
example (f : Clo) (arg : Tm) (env : Env) (k : Kont) (next : State)
    (h : Step (.ret f (.arg arg env k)) next) :
    next = .ev arg env (.fn f k) := by
  sorry

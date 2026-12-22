-- Chapter 31 workbook: representation independence for typed counters (§§31.3–31.4).
-- The definitions from the TypedCounter listings are included here so the
-- workbook can run independently of the manuscript.
namespace Chapter31Workbook

inductive Ty where
  | rep | nat | arr (a b : Ty)

def Val (S : Type) : Ty → Type
  | .rep => S
  | .nat => Nat
  | .arr a b => Val S a → Val S b

def Rel {S T : Type} (R : S → T → Prop) :
    (a : Ty) → Val S a → Val T a → Prop
  | .rep => R
  | .nat => Eq
  | .arr a b => fun f g =>
      ∀ x y, Rel R a x y → Rel R b (f x) (g y)

inductive Var : List Ty → Ty → Type where
  | here : Var (a :: Γ) a
  | there : Var Γ a → Var (b :: Γ) a

inductive Term : List Ty → Ty → Type where
  | var : Var Γ a → Term Γ a
  | lam : Term (a :: Γ) b → Term Γ (.arr a b)
  | app : Term Γ (.arr a b) → Term Γ a → Term Γ b

abbrev Env (S : Type) (Γ : List Ty) :=
  ∀ {a}, Var Γ a → Val S a

def extend (ρ : Env S Γ) (x : Val S a) : Env S (a :: Γ)
  | _, .here => x
  | _, .there i => ρ i

def denote {S : Type} : Term Γ a → Env S Γ → Val S a
  | .var i, ρ => ρ i
  | .lam body, ρ => fun x => denote body (extend ρ x)
  | .app f u, ρ => denote f ρ (denote u ρ)

def EnvRel (R : S → T → Prop) (ρ : Env S Γ) (η : Env T Γ) :=
  ∀ {a} (i : Var Γ a), Rel R a (ρ i) (η i)

def ctr : List Ty := [.arr .rep .nat, .arr .rep .rep, .rep]

def mkCounterEnv {S : Type} (start : S)
    (tick : S → S) (get : S → Nat) : Env S ctr
  | _, .here => get
  | _, .there .here => tick
  | _, .there (.there .here) => start

def natTick (n : Nat) : Nat := n + 1
def pairTick (p : Nat × Nat) : Nat × Nat := (p.1 + 1, p.2 + 1)
def natPairRel (n : Nat) (p : Nat × Nat) : Prop := n = p.1

def natCounterEnv : Env Nat ctr := mkCounterEnv 0 natTick id
def pairCounterEnv : Env (Nat × Nat) ctr := mkCounterEnv (0, 0) pairTick Prod.fst

-- 1. Unfold the arrow relation and show that tick preserves the relation.
theorem tickRelated : Rel natPairRel (.arr .rep .rep) natTick pairTick := by
  sorry

-- 2. Split on the lookup of get, tick, or start. Use tickRelated in the tick case.
theorem counterEnvsRelated : EnvRel natPairRel natCounterEnv pairCounterEnv := by
  sorry

-- 3. Prove the fundamental theorem by induction on the client term.
-- For a lambda, related arguments extend the two related environments.
theorem clientRelated (R : S → T → Prop) (e : Term Γ a)
    (ρ : Env S Γ) (η : Env T Γ) (h : EnvRel R ρ η) :
    Rel R a (denote e ρ) (denote e η) := by
  sorry

-- At type nat the relation is equality, so every numeric client agrees.
example (e : Term ctr .nat) : denote e natCounterEnv = denote e pairCounterEnv :=
  clientRelated natPairRel e natCounterEnv pairCounterEnv counterEnvsRelated

end Chapter31Workbook

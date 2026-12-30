import Mathlib

/-!
# Johnson-scheme Delsarte LP: definitions

All objects of the paper "The Johnson Linear Program at the Packing Transition".
Indices are natural numbers; real-valued objects use `ch a b = (a.choose b : ℝ)`.
-/

namespace InfoTheory.PaperProofs.JohnsonLpTransition

open Finset

/-- Real binomial coefficient. -/
noncomputable def ch (a b : ℕ) : ℝ := (a.choose b : ℝ)

/-- Delsarte's normalized second-eigenmatrix polynomial of the Johnson scheme `J(n,w)`
(Hahn polynomial), evaluated at intersection size `s` (Johnson distance `w - s`):
`q_j(s) = Σ_i (-1)^i C(j,i) C(n+1-j,i) / (C(w,i) C(n-w,i)) · C(w-s,i)`.
This is `Q_j(w-s)/Q_j(0)` in Delsarte's notation. -/
noncomputable def qD (n w j s : ℕ) : ℝ :=
  ∑ i ∈ range (j + 1),
    (-1 : ℝ) ^ i * ch j i * ch (n + 1 - j) i / (ch w i * ch (n - w) i) * ch (w - s) i

/-- Hahn transform `B_j = Σ_{s ≤ w} a_s q_j(s)` of an intersection vector `a`. -/
noncomputable def Bt (n w : ℕ) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ s ∈ range (w + 1), a s * qD n w j s

/-- Feasibility in the Johnson LP for codes whose supports share no `k`-subset. -/
structure Feasible (n w k : ℕ) (a : ℕ → ℝ) : Prop where
  diag : a w = 1
  forbidden : ∀ s, k ≤ s → s < w → a s = 0
  nonneg : ∀ s, s < k → 0 ≤ a s
  transform : ∀ j, 1 ≤ j → j ≤ w → 0 ≤ Bt n w a j

/-- Binomial moments `m_r = Σ_s a_s C(s,r)`. -/
noncomputable def mom (w : ℕ) (a : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ s ∈ range (w + 1), a s * ch s r

/-- Multiplicity `C(n,i) - C(n,i-1)`. -/
noncomputable def mult (n i : ℕ) : ℝ := ch n i - (if i = 0 then 0 else ch n (i - 1))

/-- Coefficients of `C(s,r)` in the `q_i` basis (closed form). -/
noncomputable def ee (n w r i : ℕ) : ℝ :=
  if i ≤ r then mult n i * ch (w - i) (r - i) * ch (n - r - i) (w - r) / ch n w else 0

/-- Coefficients of `q_j` in the binomial basis `C(s,r)` (closed form). -/
noncomputable def cc (n w j r : ℕ) : ℝ :=
  if r ≤ j then
    (-1 : ℝ) ^ (j - r) * (ch n w / (mult n j * ch (n - 2 * j) (w - j))) *
      (ch (w - r) (j - r) ^ 2 / ch (n + 1 - j - r) (j - r))
  else 0

/-- Packing bound `J = C(n,k)/C(w,k)`. -/
noncomputable def Jb (n w k : ℕ) : ℝ := ch n k / ch w k

end InfoTheory.PaperProofs.JohnsonLpTransition

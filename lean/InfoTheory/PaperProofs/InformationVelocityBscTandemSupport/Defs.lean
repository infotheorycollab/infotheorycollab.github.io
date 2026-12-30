import Mathlib

/-!
# Information velocity of BSC tandems: the finite operator inequality

Definitions shared by the converse part of the paper.

* `Word B = Fin B → Bool` is `{0,1}^B`; coordinate `j : Fin B` is the paper's time index `j+1`.
* `bscProd p x y = W^{⊗B}(y | x)` for `W = BSC(p)`.
* `condPrefix P h j x = E_P[h(X) | X_1^j = x_1^j]` (prefix of length `j`), as a finite ratio
  (it is `0` on prefixes of `P`-probability `0`, where it is never weighted).
* `mdNormSq P h j = E_P[(E_P[h | X_1^{j+1}] - E_P[h | X_1^{j}])^2]`, the squared norm of the
  `(j+1)`-st martingale difference; it equals `E_P[Var_P(E_P[h | X_1^{j+1}] | X_1^{j})]`.
* `DualOp p β` is inequality (dual-op) of the paper, for every probability distribution `P` on
  `{0,1}^B` and every `g : {0,1}^B → ℝ`, with `h = W^{⊗B} g`.
-/

namespace InfoTheory.PaperProofs.InformationVelocityBscTandem

open Finset

/-- `{0,1}^B`. -/
abbrev Word (B : ℕ) := Fin B → Bool

/-- `W^{⊗B}(y | x)` for `W = BSC(p)`. -/
noncomputable def bscProd (p : ℝ) {B : ℕ} (x y : Word B) : ℝ :=
  ∏ i, if y i = x i then 1 - p else p

/-- The words `x` and `x'` agree on their first `j` coordinates. -/
def PrefixEq {B : ℕ} (j : ℕ) (x x' : Word B) : Prop :=
  ∀ i : Fin B, (i : ℕ) < j → x i = x' i

instance {B : ℕ} (j : ℕ) (x x' : Word B) : Decidable (PrefixEq j x x') := by
  unfold PrefixEq; infer_instance

/-- Expectation of `f` under the weights `P`. -/
noncomputable def expect {α : Type*} [Fintype α] (P f : α → ℝ) : ℝ := ∑ x, P x * f x

/-- Variance of `f` under the weights `P`. -/
noncomputable def variance {α : Type*} [Fintype α] (P f : α → ℝ) : ℝ :=
  expect P (fun x => f x ^ 2) - expect P f ^ 2

/-- `E_P[h(X) | X_1^j = x_1^j]`. -/
noncomputable def condPrefix {B : ℕ} (P h : Word B → ℝ) (j : ℕ) (x : Word B) : ℝ :=
  (∑ x', if PrefixEq j x x' then P x' * h x' else 0) /
    (∑ x', if PrefixEq j x x' then P x' else 0)

/-- `E_P[(E_P[h | X_1^{j+1}] - E_P[h | X_1^j])^2]` for `j : Fin B` (paper index `j+1`). -/
noncomputable def mdNormSq {B : ℕ} (P h : Word B → ℝ) (j : ℕ) : ℝ :=
  expect P (fun x => (condPrefix P h (j + 1) x - condPrefix P h j x) ^ 2)

/-- The output law `P W^{⊗B}`. -/
noncomputable def outDist (p : ℝ) {B : ℕ} (P : Word B → ℝ) (y : Word B) : ℝ :=
  ∑ x, P x * bscProd p x y

/-- `h = W^{⊗B} g`, i.e. `h(x) = E[g(Y) | X = x]`. -/
noncomputable def chan (p : ℝ) {B : ℕ} (g : Word B → ℝ) (x : Word B) : ℝ :=
  ∑ y, bscProd p x y * g y

/-- `P` is a probability distribution. -/
def IsDist {α : Type*} [Fintype α] (P : α → ℝ) : Prop :=
  (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1

/-- Inequality (dual-op) of the paper with weights `β_1, …, β_B` (here `β : Fin B → ℝ`,
`β j` is the paper's `β_{j+1}`). -/
def DualOp (p : ℝ) {B : ℕ} (β : Fin B → ℝ) : Prop :=
  ∀ P : Word B → ℝ, IsDist P → ∀ g : Word B → ℝ,
    ∑ j : Fin B, (1 / β j) * mdNormSq P (chan p g) j ≤ variance (outDist p P) g

/-- The velocity bound `v_B = β_1 / (B - Σ_{j ≥ 2} β_j)` of the paper. -/
noncomputable def vB {B : ℕ} (β : Fin B → ℝ) : ℝ :=
  (∑ j : Fin B, if (j : ℕ) = 0 then β j else 0) /
    ((B : ℝ) - ∑ j : Fin B, if (j : ℕ) = 0 then 0 else β j)

/-- Sum over `Fin (n+1) → α` split at the first coordinate. -/
theorem sum_word_succ {α : Type*} [Fintype α] {n : ℕ} (f : (Fin (n + 1) → α) → ℝ) :
    ∑ x, f x = ∑ a : α, ∑ xs : Fin n → α, f (Fin.cons a xs) := by
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  rfl

end InfoTheory.PaperProofs.InformationVelocityBscTandem

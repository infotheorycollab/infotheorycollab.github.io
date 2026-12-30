import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.Staircase
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.GaussModel

/-!
# The channel-level objects of the paper

* `minimaxRisk Q n` is `R_n(Q)` (Eq. (3)): infimum over full-support estimators of the worst-case
  expected KL loss, as an extended nonnegative real;
* `infoM Q p` is `M(p,Q) = Qᵀ D(p)⁻¹ Q` (unused outputs contribute `0`);
* `Identifying Q`, `zeroSet p`, `covZ Q p Z = (M(p,Q)⁻¹)_{ZZ}`, and `Cgauss Q = C(Q)`.
-/

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory Set Filter Topology Matrix

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {k : ℕ} {α : Type*} [Fintype α]

/-- Relative interior of the simplex: probability vectors with full support. -/
abbrev FullDist (k : ℕ) := {q : ProbDist (Fin k) // ∀ i, 0 < q.pmf i}

/-- Expected KL loss `E_{Yⁿ ~ (Qp)^{⊗n}} D(p ‖ p̂(Yⁿ))` of an estimator. -/
noncomputable def expRisk (Q : DMC (Fin k) α) (n : ℕ) (est : (Fin n → α) → FullDist k)
    (p : ProbDist (Fin k)) : ℝ :=
  ∑ y : Fin n → α, (∏ r, outputMarginal Q p.pmf (y r)) * klNat p.pmf (est y).1.pmf

/-- The minimax expected forward-KL risk `R_n(Q)`. -/
noncomputable def minimaxRisk (Q : DMC (Fin k) α) (n : ℕ) : ℝ≥0∞ :=
  ⨅ est : (Fin n → α) → FullDist k, ⨆ p : ProbDist (Fin k), ENNReal.ofReal (expRisk Q n est p)

/-- The unreduced information matrix `M(p,Q)`. -/
noncomputable def infoM (Q : DMC (Fin k) α) (p : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i i' => ∑ y, Q.trans i y * Q.trans i' y / outputMarginal Q p y

/-- `Q` is identifying: `p ↦ Qp` is injective on the simplex. -/
def Identifying (Q : DMC (Fin k) α) : Prop :=
  Function.Injective fun p : ProbDist (Fin k) => outputMarginal Q p.pmf

open Classical in
/-- Zero set `Z(p) = {i : p_i = 0}`. -/
noncomputable def zeroSet (p : Fin k → ℝ) : Finset (Fin k) := Finset.univ.filter fun i => p i = 0

@[simp] lemma mem_zeroSet {p : Fin k → ℝ} {i : Fin k} : i ∈ zeroSet p ↔ p i = 0 := by
  simp [zeroSet]

/-- `C_Z(p,Q) = (M(p,Q)⁻¹)_{ZZ}`. -/
noncomputable def covZ (Q : DMC (Fin k) α) (p : Fin k → ℝ) (Z : Finset (Fin k)) : Matrix Z Z ℝ :=
  ((infoM Q p)⁻¹).submatrix (fun i => (i : Fin k)) fun i => (i : Fin k)

open Classical in
/-- The boundary Gaussian KL functional `C(Q)`. -/
noncomputable def Cgauss (Q : DMC (Fin k) α) : ℝ≥0∞ :=
  if Identifying Q then
    ⨆ (p₀ : ProbDist (Fin k)) (_ : (zeroSet p₀.pmf).Nonempty), gaussV (covZ Q p₀.pmf (zeroSet p₀.pmf))
  else ⊤

/-- Every used output has positive probability under every input. -/
def UsedPositive (Q : DMC (Fin k) α) : Prop :=
  ∀ y, (∀ x, Q.trans x y = 0) ∨ ∀ x, 0 < Q.trans x y

/-! ### Basic facts -/

lemma ProbDist.sum_pmf (p : ProbDist (Fin k)) : ∑ i, p.pmf i = 1 := p.sum_one

lemma outputMarginal_nonneg (Q : DMC (Fin k) α) {p : Fin k → ℝ} (hp : ∀ i, 0 ≤ p i) (y : α) :
    0 ≤ outputMarginal Q p y :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (Q.nonneg i y)

lemma sum_outputMarginal (Q : DMC (Fin k) α) (p : Fin k → ℝ) :
    ∑ y, outputMarginal Q p y = ∑ i, p i := by
  unfold outputMarginal
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, Q.sum_one, mul_one]

/-- For two probability vectors the normalization terms cancel. -/
lemma klNat_eq_sum_phi {p q : Fin k → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hq : ∀ i, 0 < q i) (hq1 : ∑ i, q i = 1) : klNat p q = ∑ i, phi (p i) (q i) := by
  have h : ∀ i, phi (p i) (q i) = (if p i = 0 then 0 else p i * Real.log (p i / q i)) - p i + q i := by
    intro i
    rcases (hp i).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · rw [phi_of_pos h0, if_neg h0.ne']
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp1, hq1, klNat]
  ring

lemma expRisk_nonneg (Q : DMC (Fin k) α) (n : ℕ) (est : (Fin n → α) → FullDist k)
    (p : ProbDist (Fin k)) : 0 ≤ expRisk Q n est p := by
  refine Finset.sum_nonneg fun y _ => mul_nonneg (Finset.prod_nonneg fun r _ =>
    outputMarginal_nonneg Q p.nonneg _) ?_
  rw [klNat_eq_sum_phi p.nonneg p.sum_one (est y).2 (est y).1.sum_one]
  exact Finset.sum_nonneg fun i _ => phi_nonneg (p.nonneg i) ((est y).2 i)

end InfoTheory.PaperProofs.LdpMinimaxKlSharp

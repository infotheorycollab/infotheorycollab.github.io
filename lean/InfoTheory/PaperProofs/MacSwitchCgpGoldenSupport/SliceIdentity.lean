import InfoTheory.PaperProofs.MacSwitchCgpGoldenSupport.Defs

/-!
# Cell Identity (6) and Bit-Valued Slice Bound (7)

Connects `InfoTheory.shannonEntropy` / `condEntropy` (in bits, `log2`) to `Real.negMulLog` /
`Real.binEntropy` / `K` (in nats), proves the cell identity (6) for any `SliceLaw`,
and deduces the bit-valued slice inequality (7) from `slice_relax_le_log_goldenRatio'`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.MacSwitchCgpGolden

lemma negPLogP_mul_log_two {p : ℝ} (hp : 0 ≤ p) :
    negPLogP p * Real.log 2 = Real.negMulLog p := by
  by_cases h0 : p ≤ 0
  · have hp0 : p = 0 := le_antisymm h0 hp
    subst hp0
    simp [negPLogP, Real.negMulLog]
  · have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    simp only [negPLogP, ite_eq_right_iff.mpr (fun h => absurd h h0), log2, Real.negMulLog]
    field_simp [hlog2]

lemma binaryEntropy_mul_log_two {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    binaryEntropy p * Real.log 2 = Real.binEntropy p := by
  unfold binaryEntropy
  rw [add_mul, negPLogP_mul_log_two hp.1, negPLogP_mul_log_two (by linarith [hp.2]),
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

lemma shannonEntropy_mul_log_two {α : Type*} [Fintype α] (P : ProbDist α) :
    shannonEntropy P * Real.log 2 = ∑ a : α, Real.negMulLog (P.pmf a) := by
  unfold shannonEntropy
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => negPLogP_mul_log_two (P.nonneg a)

lemma shannonEntropy_bool_mul_log_two (P : ProbDist Bool) :
    shannonEntropy P * Real.log 2 = Real.binEntropy (P.pmf true) := by
  rw [shannonEntropy_mul_log_two, Fintype.sum_bool,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hsum : P.pmf true + P.pmf false = 1 := by
    simpa [Fintype.sum_bool] using P.sum_one
  have hfalse : P.pmf false = 1 - P.pmf true := by linarith
  rw [hfalse]

lemma slice_entS_mul_log_two (sl : SliceLaw) :
    sl.entS * Real.log 2 = Real.binEntropy sl.σ := by
  unfold SliceLaw.entS
  rw [shannonEntropy_bool_mul_log_two]
  congr 1
  simp only [ProbDist.map, SliceLaw.joint]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

lemma slice_entY_mul_log_two (sl : SliceLaw) :
    sl.entY * Real.log 2 = Real.binEntropy ((1 - sl.σ) * sl.α + sl.σ * sl.δ) := by
  unfold SliceLaw.entY
  rw [shannonEntropy_bool_mul_log_two]
  congr 1
  simp only [ProbDist.map, SliceLaw.joint, switchOut]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

lemma slice_condEntS_mul_log_two (sl : SliceLaw) :
    sl.condEntS * Real.log 2 =
      K ((1 - sl.σ) * (1 - sl.α) * (1 - sl.β)) (sl.σ * (1 - sl.δ) * (1 - sl.γ)) +
      K ((1 - sl.σ) * sl.α * sl.β) (sl.σ * sl.δ * sl.γ) := by
  unfold SliceLaw.condEntS condEntropy
  rw [sub_mul, shannonEntropy_mul_log_two, shannonEntropy_mul_log_two]
  simp only [ProbDist.snd, ProbDist.map, SliceLaw.joint, switchOut]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false,
    and_true, ↓reduceIte, add_zero, zero_add, Real.negMulLog_zero]
  unfold K
  have h1 : sl.σ * sl.γ * sl.δ = sl.σ * sl.δ * sl.γ := by ring
  have h2 : sl.σ * (1 - sl.γ) * (1 - sl.δ) = sl.σ * (1 - sl.δ) * (1 - sl.γ) := by ring
  rw [h1, h2, add_comm (sl.σ * sl.δ * sl.γ), add_comm (sl.σ * (1 - sl.δ) * (1 - sl.γ))]
  ring

/-- **Cell identity (6):** `[H(S | V₁, V₂, Y) + ½(H(Y) - H(S))] ln 2 = Ψ(σ, α, β, γ, δ)`. -/
theorem slice_cell_identity (sl : SliceLaw) :
    (sl.condEntS + (sl.entY - sl.entS) / 2) * Real.log 2 = sl.psi := by
  unfold SliceLaw.psi
  have h1 := slice_condEntS_mul_log_two sl
  have h2 := slice_entY_mul_log_two sl
  have h3 := slice_entS_mul_log_two sl
  linarith

/-- **Bit-valued slice inequality (7):** for every binary slice,
    `H(S | V₁, V₂, Y) + ½(H(Y) - H(S)) ≤ log₂ φ`. -/
theorem slice_bits_le_log2_goldenRatio (sl : SliceLaw) :
    sl.condEntS + (sl.entY - sl.entS) / 2 ≤ log2 Real.goldenRatio := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold log2
  rw [le_div_iff₀ hlog2, slice_cell_identity]
  exact slice_relax_le_log_goldenRatio' sl.hσ sl.hα sl.hβ sl.hγ sl.hδ

end InfoTheory.PaperProofs.MacSwitchCgpGolden

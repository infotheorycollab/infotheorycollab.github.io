import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.DirectWitnessThree

/-! Exact scalar comparisons and unconditional specializations of witnesses 1 and 3. -/
namespace InfoTheory.PaperProofs.Dmbc.Examples
open Finset Bridge
open scoped Classical
attribute [local instance 2000] boolFn
noncomputable section

lemma binary_pos {p : ℝ} (h : 0 < p) (h' : p < 1) : 0 < binaryEntropy p := by
  rw [Known.binaryEntropy_eq_binEntropy h.le h'.le]
  exact div_pos (Real.binEntropy_pos h h') (Real.log_pos (by norm_num))

lemma quarter_gap : 0 < 1 - binaryEntropy (1/4) := by
  rw [Known.binaryEntropy_eq_binEntropy (by norm_num) (by norm_num)]
  exact sub_pos.mpr ((div_lt_one (Real.log_pos (by norm_num))).mpr
    (Real.binEntropy_lt_log_two.mpr (by norm_num)))

lemma eighth_gap : 13/32 < 1 - binaryEntropy (1/8) := by
  have h : 4 * Real.log (8/7) < Real.log 2 := by
    have he := Real.log_lt_log (show (0:ℝ) < (8/7)^4 by norm_num)
      (show (8/7:ℝ)^4 < 2 by norm_num)
    rw [Real.log_pow] at he
    norm_num at he
    exact he
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₁ : log2 (1/8) = -3 := by
    rw [show (1/8 : ℝ) = ((2 : ℝ)^3)⁻¹ by norm_num, log2, Real.log_inv, Real.log_pow]
    field_simp
    norm_num
  have h₂ : -(1/4) < log2 (7/8) := by
    rw [show (7/8 : ℝ) = ((8/7 : ℝ))⁻¹ by norm_num, log2, Real.log_inv, lt_div_iff₀ ht]
    linarith
  rw [binaryEntropy, show (1:ℝ) - 1/8 = 7/8 by norm_num]
  unfold negPLogP
  rw [ite_eq_right (by norm_num : ¬ (1/8:ℝ) ≤ 0), ite_eq_right (by norm_num : ¬ (7/8:ℝ) ≤ 0),h₁]
  linarith

lemma nf {A : Type} [Fintype A] (μ : Law A) (h : baseline μ = 0) :
    sumCap (poly (baseline μ) (common μ)) = common μ := by
  have e := (poly_peak (baseline_nonneg μ) (common_nonneg μ)).csSup_eq
  rw [show sumCap (poly (baseline μ) (common μ)) = _ from e,h]
  simp

theorem witness_one :
    baseline law₁ = 0 ∧ common law₁ = 1 - binaryEntropy (1/8) ∧
    sumCap (poly (baseline law₁) (common law₁)) = common law₁ ∧
    13/32 < common law₁ ∧ (∀ w, 0 < law₁.pmf w) ∧
    (∀ i, shannonEntropy (law₁.map (fun x => (x.1,x.2 i))) = 1 + binaryEntropy (1/8) ∧
      1 < shannonEntropy (law₁.map (fun x => (x.1,x.2 i)))) ∧
    (∀ i, Pair.t law₁ proj i = 1/8 ∧ Pair.t law₁ proj i < common law₁) ∧
    region (baseline law₁) (common law₁) (auxSet law₁) =
      Pair.cuts 0 (common law₁) ((1/8)*(1 - binaryEntropy (1/4))) ∧
    sumCap (region (baseline law₁) (common law₁) (auxSet law₁)) =
      1 - binaryEntropy (1/8) + (1/8)*(1 - binaryEntropy (1/4)) := by
  obtain ⟨hp,hb,hc,hr⟩ := beyond_entropy eighth_gap (binary_pos (by norm_num) (by norm_num))
  exact ⟨hb,hc,nf _ hb,hc.symm ▸ eighth_gap,hp,hr⟩

theorem witness_three :
    baseline law₃ = 0 ∧ common law₃ = 1 - binaryEntropy (1/4) ∧
    sumCap (poly (baseline law₃) (common law₃)) = common law₃ ∧
    Pair.CommonPart law₃ proj sharedBit ∧ Pair.κ law₃ sharedBit = 1 ∧
    common law₃ < Pair.κ law₃ sharedBit ∧ Pair.κ law₃ sharedBit < Pair.J law₃ proj ∧
    region (baseline law₃) (common law₃) (auxSet law₃) =
      {R | (∀ i, 0 ≤ R i) ∧ ∀ i, R i ≤ common law₃} ∧
    sumCap (region (baseline law₃) (common law₃) (auxSet law₃)) = 2 * common law₃ ∧
    2 * common law₃ = common law₃ + Pair.J law₃ proj - 1 := by
  obtain ⟨hb,hc,hr⟩ := rectangle_witness quarter_gap (binary_pos (by norm_num) (by norm_num))
  exact ⟨hb,hc,nf _ hb,hr⟩

open Lean in
run_cmd do
  for decl in [``uniformizable_add, ``witness_one, ``witness_three] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end
end InfoTheory.PaperProofs.Dmbc.Examples

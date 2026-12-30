import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiTestingTransverse

/-! One-dimensional Berry–Esseen applied to the physical warden score.
The only probabilistic input is the named finite independent-row bound. -/
open InfoTheory InfoTheory.Bridge Real MeasureTheory Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

open Finset
open scoped InnerProductSpace

universe v
variable {Z : Type v} [Fintype Z] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem multiTesting_berry {C B : ℝ} (hc : 0 < C) (hBE : PetrovIndependentRows.{v} C)
    {n : ℕ} (hn : 0 < n) (R : Fin n → ProbDist Z) (G : Z → E) (g : E)
    (hb : ∀ i z, |⟪g,G z - ∑ a, (R i).pmf a • G a⟫_ℝ| ≤ B)
    (hv : 0 < multiWardenCov (trueWordLaw R) (multiWardenScore G) g g) (t : ℝ) :
    let μ := ∑ y, (trueWordLaw R).pmf y • multiWardenScore G y
    let σ := √(multiWardenCov (trueWordLaw R) (multiWardenScore G) g g)
    |multiChance (trueWordLaw R) {y | ⟪g,multiWardenScore G y⟫_ℝ ≤ ⟪g,μ⟫_ℝ + σ*t} -
      stdNormalCDF t| ≤ C * B / (√(n:ℝ)*σ) := by
  intro μ σ
  let f := fun (_ : Fin n) z => ⟪g,G z⟫_ℝ
  let d := fun i => ∑ z, (R i).pmf z * f i z
  let V := ∑ i, ∑ z, (R i).pmf z * (f i z - d i)^2
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm : μ = (√(n:ℝ))⁻¹ • ∑ i, ∑ z, (R i).pmf z • G z :=
    (multiWardenScore_moments R G hn (B := ∑ a, ‖G a‖^2)
      (fun z => single_le_sum (f := fun a => ‖G a‖^2)
        (fun _ _ => sq_nonneg _) (mem_univ z))).1
  have he (i z) : ⟪g,G z - ∑ a, (R i).pmf a • G a⟫_ℝ = f i z - d i := by
    simp only [inner_sub_right,inner_sum,real_inner_smul_right,d,f]
  have hv' : multiWardenCov (trueWordLaw R) (multiWardenScore G) g g = V / (n:ℝ) := by
    rw [multiWardenScore_cov _ _ hn]
    simp only [V,multiWardenCov,he,sq]
  have hV : 0 < V := (div_pos_iff_of_pos_right hp).mp (hv' ▸ hv)
  have hs : 0 < √V := by positivity
  have hσ : √(n:ℝ)*σ = √V := by
    unfold σ
    rw [hv',Real.sqrt_div hV.le,mul_div_cancel₀ _ (by positivity)]

  have hi (y : Fin n → Z) : (⟪g,multiWardenScore G y⟫_ℝ ≤ ⟪g,μ⟫_ℝ + σ*t) ↔
      (∑ i, f i (y i)) ≤ (∑ i, d i) + √V * t := by
    rw [hm,multiWardenScore,real_inner_smul_right,real_inner_smul_right,
      inv_mul_le_iff₀ (by positivity),mul_add,mul_inv_cancel_left₀ (by positivity : √(n:ℝ) ≠ 0),
      ← mul_assoc,hσ]
    simp only [inner_sum,real_inner_smul_right,f,d]
  unfold multiChance
  simp only [Set.mem_setOf_eq,hi,hσ]
  refine (hBE R f hV t).trans ?_
  have ht : (∑ i, ∑ z, (R i).pmf z * |f i z - d i|^3) ≤ B * V := by
    unfold V
    simp_rw [mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun z _ => ?_
    rw [pow_succ,sq_abs,mul_left_comm B,mul_comm B]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((he i z) ▸ hb i z) (sq_nonneg _)) ((R i).nonneg _)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hc.le)
    (pow_nonneg hs.le 3)).trans_eq ?_
  have hsq := Real.sq_sqrt hV.le
  rw [show (√V)^3 = V * √V by rw [pow_succ, hsq]]
  field_simp

end
open Lean in
run_cmd do
  for decl in [``multiTesting_berry] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder


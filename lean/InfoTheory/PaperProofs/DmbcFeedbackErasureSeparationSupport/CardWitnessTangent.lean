import InfoTheory.Known.Entropy
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! Supporting quadratic for binary entropy, sharp at 1/4 and 3/4. -/
namespace InfoTheory.PaperProofs.Dmbc.Witness
noncomputable section
open Set

private def D (x : ℝ) := Real.log (1 - x) - Real.log x

private theorem D_deriv {x : ℝ} (hx : x ∈ Ioc (0:ℝ) (1/2)) :
    HasDerivAt D (-1 / (x * (1-x))) x := by
  obtain ⟨h,h'⟩ := hx
  have he : 0 < 1-x := by linarith
  have h₁ := ((hasDerivAt_id' x).const_sub 1).log he.ne'
  have h₂ := Real.hasDerivAt_log h.ne'
  convert h₁.sub h₂ using 1 <;> try rfl
  field_simp
  ring

private theorem D_convex : ConvexOn ℝ (Ioc 0 (1/2)) D := by
  have hd : DifferentiableOn ℝ D (Ioc 0 (1/2)) :=
    fun _ h => (D_deriv h).differentiableAt.differentiableWithinAt
  refine MonotoneOn.convexOn_of_deriv (convex_Ioc _ _) hd.continuousOn
    (hd.mono interior_subset) ?_
  intro x hx y hy h
  rw [(D_deriv (interior_subset hx)).deriv,(D_deriv (interior_subset hy)).deriv]
  obtain ⟨hx0,hx1⟩ := interior_subset hx
  obtain ⟨hy0,hy1⟩ := interior_subset hy
  rw [div_le_div_iff₀ (mul_pos hx0 (by linarith)) (mul_pos hy0 (by linarith))]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-x-y by linarith)]

private def F (x : ℝ) := Real.binEntropy x + (2 * Real.log 3) * (x - 1/2)^2

private theorem F_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivAt F (D x + 4 * Real.log 3 * (x - 1/2)) x := by
  have he := Real.hasDerivAt_binEntropy hx.1.ne' (show x ≠ 1 by linarith [hx.2])
  convert he.add ((((hasDerivAt_id' x).sub_const (1/2)).pow 2).const_mul (2 * Real.log 3)) using 1 <;> try rfl
  unfold D
  ring

private theorem F_max_half {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) : F x ≤ F (1/4) := by
  have hD : D (1/4) = Real.log 3 := by
    unfold D
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hD' : D (1/2) = 0 := by unfold D; norm_num
  have hq : (1:ℝ)/4 ∈ Ioc (0:ℝ) (1/2) := by constructor <;> norm_num
  have hh : (1:ℝ)/2 ∈ Ioc (0:ℝ) (1/2) := by constructor <;> norm_num
  have hF : Continuous F := by unfold F; fun_prop
  have hd : DifferentiableOn ℝ F (Ioo 0 (1/2)) :=
    fun _ h => (F_deriv h).differentiableAt.differentiableWithinAt
  rcases le_total x (1/4) with h | h
  · have hm : MonotoneOn F (Icc 0 (1/4)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hF.continuousOn
      · rw [interior_Icc]
        exact hd.mono (Ioo_subset_Ioo_right (by norm_num))
      rw [interior_Icc]
      intro y hy
      have hy' : y < 1/2 := by linarith [hy.2]
      have e := D_convex.secant_mono hh ⟨hy.1,hy'.le⟩ hq hy'.ne (by norm_num) hy.2.le
      rw [hD,hD',div_le_iff_of_neg (by linarith)] at e
      ring_nf at e
      rw [(F_deriv ⟨hy.1,hy'⟩).deriv]
      linarith
    exact hm ⟨hx.1,h⟩ ⟨by norm_num,le_rfl⟩ h
  · have hm : AntitoneOn F (Icc (1/4) (1/2)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hF.continuousOn
      · rw [interior_Icc]
        exact hd.mono (Ioo_subset_Ioo_left (by norm_num))
      rw [interior_Icc]
      intro y hy
      have hy' : 0 < y := by linarith [hy.1]
      have e := D_convex.secant_mono hh hq ⟨hy',hy.2.le⟩ (by norm_num) hy.2.ne hy.1.le
      rw [hD,hD',le_div_iff_of_neg (by linarith [hy.2])] at e
      ring_nf at e
      rw [(F_deriv ⟨hy',hy.2⟩).deriv]
      linarith
    exact hm ⟨le_rfl,by norm_num⟩ ⟨h,hx.2⟩ h

theorem quadratic {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    binaryEntropy x ≤ binaryEntropy (1/4) +
      2 * log2 3 * (1/16 - (x - 1/2)^2) := by
  have he : F x ≤ F (1/4) := by
    rcases le_total x (1/2) with h|h
    · exact F_max_half ⟨hx,h⟩
    have e := F_max_half (show 1-x ∈ Icc (0:ℝ) (1/2) from ⟨by linarith,by linarith⟩)
    unfold F at *
    rw [Real.binEntropy_one_sub] at e
    linarith
  rw [Known.binaryEntropy_eq_binEntropy hx hx',
    Known.binaryEntropy_eq_binEntropy (by norm_num) (by norm_num),log2]
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp
  unfold F at he
  linarith

theorem pair_quadratic {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    binaryEntropy x + binaryEntropy y ≤ 2 * binaryEntropy (1/4) +
      2 * log2 3 * (x*(1-y) + (1-x)*y - 3/8) := by
  have hp : 0 ≤ log2 3 := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  linarith [quadratic hx hx',quadratic hy hy',mul_nonneg hp (sq_nonneg (x-y))]

open Lean in
run_cmd do
  let decl := ``pair_quadratic
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end
end InfoTheory.PaperProofs.Dmbc.Witness

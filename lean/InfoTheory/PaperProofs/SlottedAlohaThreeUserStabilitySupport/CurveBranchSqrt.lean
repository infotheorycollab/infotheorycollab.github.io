import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! Explicit holomorphic square roots for a paired real cut and outer
real factors of the dual kernel discriminant. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex Set
open scoped BigOperators

/-- The complex line segment containing the two inner branch points. -/
def realBranchCut (a b : ℝ) : Set ℂ := ((↑) : ℝ → ℂ) '' Icc a b

private lemma cut_ne_right {a b : ℝ} (hab : a < b) {z : ℂ}
    (hz : z ∉ realBranchCut a b) : z ≠ (b : ℂ) := by
  intro h
  exact hz ⟨b, ⟨hab.le, le_rfl⟩, h.symm⟩

private lemma branch_ratio_mem_slitPlane {a b : ℝ} (hab : a < b) {z : ℂ}
    (hz : z ∉ realBranchCut a b) : (z - (a : ℂ)) / (z - (b : ℂ)) ∈ slitPlane := by
  have hden : z - (b : ℂ) ≠ 0 := sub_ne_zero.mpr (cut_ne_right hab hz)
  rw [mem_slitPlane_iff]
  by_cases him : z.im = 0
  · left
    have hzreal : (z.re : ℂ) = z := Complex.ext (by simp) (by simpa using him.symm)
    have hnot : z.re ∉ Icc a b := fun h => hz ⟨z.re, h, hzreal⟩
    rw [← hzreal, ← ofReal_sub, ← ofReal_sub, ← ofReal_div, ofReal_re]
    by_cases hleft : z.re < a
    · exact div_pos_of_neg_of_neg (sub_neg.mpr hleft) (sub_neg.mpr (hleft.trans hab))
    · have hright : b < z.re := lt_of_not_ge fun he => hnot ⟨le_of_not_gt hleft, he⟩
      exact div_pos (sub_pos.mpr (hab.trans hright)) (sub_pos.mpr hright)
  · right
    rw [Complex.div_im]
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.sub_re, Complex.ofReal_re]
    have heq : z.im * (z.re - b) - (z.re - a) * z.im = (a - b) * z.im := by ring
    rw [← sub_div, heq]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab.ne) him)
      (Complex.normSq_pos.mpr hden).ne'

/-- A square root of the product of the two inner linear factors away from
the segment joining their zeros. -/
def pairedBranchSqrt (a b : ℝ) (z : ℂ) : ℂ :=
  (z - (b : ℂ)) * (((z - (a : ℂ)) / (z - (b : ℂ))) ^ (2⁻¹ : ℂ))

theorem pairedBranchSqrt_holomorphic {a b : ℝ} (hab : a < b) :
    DifferentiableOn ℂ (pairedBranchSqrt a b) (realBranchCut a b)ᶜ := by
  intro z hz
  have ha : DifferentiableAt ℂ (fun w : ℂ => w - (a : ℂ)) z :=
    differentiableAt_id.sub_const _
  have hb : DifferentiableAt ℂ (fun w : ℂ => w - (b : ℂ)) z :=
    differentiableAt_id.sub_const _
  have hq := ha.div hb (sub_ne_zero.mpr (cut_ne_right hab hz))
  exact (hb.mul (hq.cpow_const (branch_ratio_mem_slitPlane hab hz))).differentiableWithinAt

theorem pairedBranchSqrt_sq {a b : ℝ} (hab : a < b) {z : ℂ} (hz : z ∉ realBranchCut a b) :
    pairedBranchSqrt a b z ^ 2 = (z - (a : ℂ)) * (z - (b : ℂ)) := by
  have hden : z - (b : ℂ) ≠ 0 := sub_ne_zero.mpr (cut_ne_right hab hz)
  rw [pairedBranchSqrt, mul_pow, Complex.cpow_ofNat_inv_pow]
  field_simp [hden]

/-- A square root of an outer factor, normalized to one at the origin. -/
def outerBranchSqrt (r : ℝ) (z : ℂ) : ℂ :=
  (1 - z / (r : ℂ)) ^ (2⁻¹ : ℂ)

theorem outerBranchSqrt_holomorphic {r : ℝ} (hr : 0 < r) :
    DifferentiableOn ℂ (outerBranchSqrt r) {z : ℂ | ‖z‖ < r} := by
  intro z hz
  have hre : (1 - z / (r : ℂ)).re = 1 - z.re / r := by
    rw [Complex.sub_re, Complex.one_re, div_eq_mul_inv, ← ofReal_inv,
      Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
  have hcut : 1 - z / (r : ℂ) ∈ slitPlane := by
    rw [mem_slitPlane_iff, hre]
    exact Or.inl (sub_pos.mpr ((div_lt_one₀ hr).mpr (Complex.re_le_norm z |>.trans_lt hz)))
  have hc : DifferentiableAt ℂ (fun _ : ℂ => (1 : ℂ)) z := differentiableAt_const _
  have hi : DifferentiableAt ℂ (fun w : ℂ => 1 - w / (r : ℂ)) z :=
    hc.sub (differentiableAt_id.div_const _)
  exact (hi.cpow_const hcut).differentiableWithinAt

theorem outerBranchSqrt_sq (r : ℝ) (z : ℂ) :
    outerBranchSqrt r z ^ 2 = 1 - z / (r : ℂ) := by
  rw [outerBranchSqrt, Complex.cpow_ofNat_inv_pow]

end

open Lean Elab Command in
run_cmd do
  for n in [``pairedBranchSqrt_holomorphic, ``pairedBranchSqrt_sq,
      ``outerBranchSqrt_holomorphic, ``outerBranchSqrt_sq] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

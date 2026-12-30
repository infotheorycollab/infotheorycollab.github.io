import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Inverse
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A soluble comparison integrand for the high-noise radius. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set MeasureTheory

def parabola (D t : ℝ) := 1-D^2/(1/2-t)^2

variable {D t R : ℝ}

lemma parabola_cont (hd : 0 < D) :
    ContinuousOn (parabola D) (Icc 0 (1/2-D)) := by
  unfold parabola
  exact continuousOn_const.sub (continuousOn_const.div
    ((continuousOn_const.sub continuousOn_id).pow 2) (fun x ht =>
      pow_ne_zero 2 (show 1/2 - x ≠ 0 by linarith [ht.2])))


lemma parabola_area (hd : D ∈ Ioc (0:ℝ) (1/2)) :
    (∫ t in (0:ℝ)..(1/2-D), parabola D t) = 1/2-2*D+2*D^2 := by
  let g (t : ℝ) := t-D^2/(1/2-t)
  have ha : 0 ≤ 1/2-D := sub_nonneg.mpr hd.2
  have hi : IntervalIntegrable (parabola D) volume 0 (1/2-D) := (parabola_cont hd.1).intervalIntegrable_of_Icc ha
  have hg (t : ℝ) (ht : t ∈ uIcc 0 (1/2-D)) : HasDerivAt g (parabola D t) t := by
    rw [uIcc_of_le ha] at ht
    have hn : 1/2-t ≠ 0 := by linarith [ht.2,hd.1]
    convert (hasDerivAt_id' t).sub ((hasDerivAt_const t (D^2)).div
      ((hasDerivAt_id' t).const_sub (1/2)) hn) using 1
    simp only [parabola,Pi.div_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg hi]
  unfold g
  rw [show 1/2-(1/2-D) = D by ring]
  field_simp [hd.1.ne']
  ring

lemma gain_full (hr : R ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) (1/2)) :
    level 0 1 R t = gain R (c t) := by
  have hh := c_strict.antitoneOn (left_mem_Icc.mpr (by norm_num)) ht ht.1
  rw [c_zero] at hh
  rw [level,min_eq_left hh,sub_zero]

lemma parabola_cmp (hr : R ∈ Ioo (0:ℝ) 1) (hd : D ∈ Ioc (0:ℝ) (1/2))
    (he : D^2 = R*log 2/2) (ht : t ∈ Icc (0:ℝ) (1/2-D)) :
    parabola D t ≤ level 0 1 R t ∧ level 0 1 R t ≤ parabola D t + 4*D^2 := by
  have h : t < 1/2 := by linarith [hd.1,ht.2]
  rw [gain_full hr ⟨ht.1,h.le⟩]
  rcases ht.1.eq_or_lt with h₀|h₀
  · rw [← h₀,c_zero,gain_active hr.2.le,parabola]
    norm_num
    constructor <;> ring_nf <;> nlinarith [hr.1,mul_lt_mul_of_pos_left log_two_gt_d9 hr.1]
  let y := 1/2-t
  have hy : y ∈ Ioo (0:ℝ) (1/2) := ⟨by dsimp [y];linarith,by dsimp [y];linarith⟩
  have hs := (near_half (Ioo_subset_Ico_self hy)).2
  rw [show 1/2-y = t by dsimp [y];ring] at hs
  have hk : 0 < 1-4*y^2 := by nlinarith [hy.1,hy.2]
  have hp := (c_maps ⟨h₀,h⟩).1
  have hm : R ≤ c t := by
    apply le_trans _ hs.1
    rw [le_div_iff₀ ln2]
    nlinarith [show D ≤ y by dsimp [y];linarith [ht.2],hd.1,hy.1]
  rw [gain_active hm]
  have ht' := (div_le_iff₀ ln2).mp hs.1
  have hl := (le_div_iff₀ (mul_pos ln2 hk)).mp hs.2
  have hyl : 0 < y^2 := sq_pos_of_pos hy.1
  have h₁ : R/c t ≤ D^2/y^2 := by
    rw [div_le_div_iff₀ hp hyl,he]
    nlinarith only [mul_le_mul_of_nonneg_left ht' hr.1.le]
  have h₂ : D^2/y^2-4*D^2 ≤ R/c t := by
    rw [div_sub' hyl.ne',div_le_div_iff₀ hyl hp,he]
    nlinarith only [mul_le_mul_of_nonneg_left hl hr.1.le]
  change 1-D^2/y^2 ≤ 1-R/c t ∧ 1-R/c t ≤ 1-D^2/y^2 + 4*D^2
  constructor <;> linarith only [h₁,h₂]

open Lean in
run_cmd do
  for n in #[``parabola, ``parabola_cont, ``parabola_area, ``gain_full, ``parabola_cmp] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end

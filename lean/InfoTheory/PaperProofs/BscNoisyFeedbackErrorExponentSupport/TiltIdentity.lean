import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.BinaryCosts

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

theorem atomKL_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : x-y ≤ atomKL x y := by
  have h := mul_le_mul_of_nonneg_left (self_sub_one_le_mul_log (div_nonneg hx hy.le)) hy.le
  rwa [mul_sub,mul_div_cancel₀ _ hy.ne',mul_one,← mul_assoc,mul_div_cancel₀ _ hy.ne'] at h

theorem bern_nonneg {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 < y ∧ y < 1) :
    0 ≤ bernCost x y := by
  rw [bernCost_atoms _ hy]
  linarith only [atomKL_lower hx.1 hy.1,
    atomKL_lower (sub_nonneg.mpr hx.2) (sub_pos.mpr hy.2)]

theorem bias_nonneg {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| < 1) : 0 ≤ biasCost x y := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  obtain ⟨h₃,h₄⟩ := abs_lt.mp hy
  apply bern_nonneg <;> constructor <;> linarith

theorem bern_tilt (x : ℝ) {y a b w : ℝ} (hy : 0 < y ∧ y < 1)
    (ha : 0 < a) (hb : 0 < b) (hw : y*a + (1-y)*b = w) :
    bernCost x y = bernCost x (y*a/w) + x*log a + (1-x)*log b - log w := by
  have h := sub_pos.mpr hy.2
  have hw' : 0 < w := hw ▸ add_pos (mul_pos hy.1 ha) (mul_pos h hb)
  have he : 1-y*a/w = (1-y)*b/w := by field_simp; linarith
  unfold bernCost
  rw [he,log_div (mul_pos hy.1 ha).ne' hw'.ne', log_div (mul_pos h hb).ne' hw'.ne',
    log_mul hy.1.ne' ha.ne',log_mul h.ne' hb.ne']
  ring

def tiltBias (v z : ℝ) := (v+z)/(1+v*z)
def tiltSlope (z : ℝ) := (log (1+z)-log (1-z))/2
def tiltBase (z : ℝ) := log (1-z^2)/2

theorem tilt_pos {v z : ℝ} (hv : |v| < 1) (hz : |z| < 1) : 0 < 1+v*z := by
  have h : |v*z| < 1 := by
    rw [abs_mul]
    simpa using mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hv.le hz (abs_nonneg z) zero_lt_one
  linarith [(abs_lt.mp h).1]

theorem tilt_interior {v z : ℝ} (hv : |v| < 1) (hz : |z| < 1) : |tiltBias v z| < 1 := by
  rw [tiltBias, abs_div, abs_of_pos (tilt_pos hv hz), div_lt_iff₀ (tilt_pos hv hz),abs_lt]
  obtain ⟨ha,hb⟩ := abs_lt.mp hv
  obtain ⟨hc,hd⟩ := abs_lt.mp hz
  constructor
  · linarith only [mul_pos (by linarith : 0 < 1+v) (by linarith : 0 < 1+z)]
  · linarith only [mul_pos (sub_pos.mpr hb) (sub_pos.mpr hd)]

theorem bias_tilt (m : ℝ) {v z : ℝ} (hv : |v| < 1) (hz : |z| < 1) :
    biasCost m v = biasCost m (tiltBias v z) + m * tiltSlope z + tiltBase z - log (1+v*z) := by
  have hv' := abs_lt.mp hv
  have hz' := abs_lt.mp hz
  have ha : 0 < 1+z := by linarith [hz'.1]
  have hb : 0 < 1-z := sub_pos.mpr hz'.2
  have hy : 0 < (1+v)/2 ∧ (1+v)/2 < 1 := by constructor <;> linarith [hv'.1,hv'.2]
  have he : (1+v)/2 * (1+z) + (1-(1+v)/2)*(1-z) = 1+v*z := by ring
  have h := bern_tilt ((1+m)/2) hy ha hb he
  have ht : (1+v)/2*(1+z)/(1+v*z) = (1+tiltBias v z)/2 := by
    have := tilt_pos hv hz
    unfold tiltBias
    field_simp
    ring
  rw [ht] at h
  unfold tiltBase tiltSlope biasCost
  rw [show 1-z^2 = (1+z)*(1-z) by ring,log_mul ha.ne' hb.ne']
  linarith only [h]

end
open Lean Elab Command in
run_cmd do
  for result in #[``bern_nonneg, ``bias_nonneg, ``bern_tilt, ``tilt_interior, ``bias_tilt] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

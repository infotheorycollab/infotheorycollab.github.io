import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.TiltObjectives
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.BiasCurvature

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

def targetMean (s : ℝ) := s/(1-2*s^2)

theorem small_tilt {r v z : ℝ} (hr : 0 < r ∧ r ≤ 1/8) (hv : |v| ≤ r) (hz : |z| ≤ r) :
    1/2 ≤ 1+v*z ∧ |tiltBias v z| ≤ 1/2 := by
  have h : |v*z| ≤ r*r := by rw [abs_mul]; exact mul_le_mul hv hz (abs_nonneg _) hr.1.le
  have hh : 1/2 ≤ 1+v*z := by nlinarith [(abs_le.mp h).1,hr.1,hr.2]
  have hp : 0 < 1+v*z := by linarith
  refine ⟨hh,?_⟩
  rw [tiltBias,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  linarith [abs_add_le v z,hr.2]

theorem target_bounds {r s : ℝ} (hr : 0 < r ∧ r ≤ 1/8) (hs : 0 ≤ s ∧ s ≤ r) :
    1/2 ≤ 1-2*s^2 ∧ 0 ≤ targetMean s ∧ targetMean s ≤ 2*r := by
  have hd : 1/2 ≤ 1-2*s^2 := by nlinarith [hs.1,hs.2,hr.2]
  have hp : 0 < 1-2*s^2 := by linarith
  refine ⟨hd,div_nonneg hs.1 hp.le,(div_le_iff₀ hp).mpr ?_⟩
  linarith only [hs.2, mul_le_mul_of_nonneg_left hd hr.1.le]

theorem tilt_residual {r s v : ℝ} (hr : 0 < r ∧ r ≤ 1/8) (hs : 0 ≤ s ∧ s ≤ r)
    (hv : |v| ≤ r) :
    biasCost (targetMean s+v) (tiltBias v s) ≤ 64*r^6 := by
  obtain ⟨hd,hg,hg'⟩ := target_bounds hr hs
  obtain ⟨hb,ht⟩ := small_tilt hr hv (show |s| ≤ r by rw [abs_of_nonneg hs.1]; exact hs.2)
  have h₁ : 0 < 1-2*s^2 := by linarith
  have h₂ : 0 < 1+v*s := by linarith
  have hγ : |targetMean s - s| ≤ 4*r^3 := by
    rw [show targetMean s - s = 2*s^3/(1-2*s^2) by unfold targetMean; rw [eq_div_iff h₁.ne',sub_mul,div_mul_cancel₀ _ h₁.ne']; ring,
      abs_div,abs_of_pos h₁,abs_of_nonneg (by have := hs.1; positivity), div_le_iff₀ h₁]
    have h : s^3 ≤ r^3 := by have := hs.1; gcongr; exact hs.2
    linarith only [h,mul_le_mul_of_nonneg_left hd (pow_nonneg hr.1.le 3)]
  have hδ : |v+s-tiltBias v s| ≤ 4*r^3 := by
    rw [show v+s-tiltBias v s = (v+s)*v*s/(1+v*s) by unfold tiltBias; field_simp; ring,
      abs_div,abs_of_pos h₂,abs_mul,abs_mul,abs_of_nonneg hs.1,div_le_iff₀ h₂]
    have hh : |v+s| ≤ 2*r := by linarith [abs_add_le v s,abs_of_nonneg hs.1,hs.2]
    have ht' : |v+s| * |v| * s ≤ 2*r*r*r := by
      exact mul_le_mul (mul_le_mul hh hv (abs_nonneg _) (by linarith [hr.1])) hs.2 hs.1
        (by have := hr.1; positivity)
    linarith only [ht',mul_le_mul_of_nonneg_left hb (pow_nonneg hr.1.le 3)]
  have he : |targetMean s+v-tiltBias v s| ≤ 8*r^3 := by
    rw [show targetMean s+v-tiltBias v s = targetMean s-s+(v+s-tiltBias v s) by ring]
    exact (abs_add_le _ _).trans (by linarith only [hγ,hδ])
  have ha : |targetMean s+v| ≤ 1/2 := by
    linarith only [abs_add_le (targetMean s) v,abs_of_nonneg hg,hg',hv,hr.2]
  refine (bias_quadratic (by norm_num : (1:ℝ)/2 < 1) ha ht).trans ?_
  have hsquare := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hsquare
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2*(1-(1/2)^2))]
  linarith only [hsquare,pow_nonneg hr.1.le 6]

theorem tilted_agreement_mean {p r s : ℝ} (hr : 0 < r ∧ r ≤ 1/8)
    (hs : 0 ≤ s ∧ s ≤ r) (he : (1-2*p)*r = 2*s) :
    tiltedWeight p r (-s) * tiltBias r (-s) +
    (1-tiltedWeight p r (-s)) * tiltBias (-r) (-s) = targetMean s := by
  have hv : |r| < 1 := by rw [abs_of_pos hr.1]; linarith [hr.2]
  have hz : |-s| < 1 := by rw [abs_neg,abs_of_nonneg hs.1]; linarith [hs.2,hr.2]
  have ha := tilt_pos hv hz
  have hb := tilt_pos (v := -r) (by simpa using hv) hz
  have hd : 0 < 1+((1-2*p)*r)*(-s) := by
    rw [he]
    linarith [(target_bounds hr hs).1]
  have hc : 1-tiltedWeight p r (-s) = p*(1+(-r)*(-s))/(1+((1-2*p)*r)*(-s)) := by
    unfold tiltedWeight
    rw [eq_div_iff hd.ne',sub_mul,div_mul_cancel₀ _ hd.ne']
    ring
  rw [hc,tiltedWeight,tiltBias,tiltBias]
  have hm (x y z d : ℝ) (hy : 0 < y) : x*y/d*(z/y) = x*z/d := by field_simp
  rw [hm _ _ _ _ ha,hm _ _ _ _ hb,← add_div,he]
  rw [show (1-p)*(r+ -s)+p*(-r+ -s) = s by linarith only [he],
    show 1+2*s*(-s) = 1-2*s^2 by ring]
  rfl

theorem tilt_sandwich_upper {p r s : ℝ} (hp : 0 < p ∧ p < 1)
    (hr : 0 < r ∧ r ≤ 1/8) (hs : 0 ≤ s ∧ s ≤ r) (he : (1-2*p)*r = 2*s) :
    ∃ x ∈ agreeSet (targetMean s), |r| ≤ (1-(targetMean s)^2)/2 ∧
      (agreeObj p r x + disagreeObj p r (targetMean s) r)/2 ≤ tiltBenchmark p r s + 32*r^6 := by
  have hvr : |r| ≤ r := (abs_of_pos hr.1).le
  have hv : |r| < 1 := by linarith [hr.2]
  have hw : |-r| ≤ r := by simpa using hvr
  have hz : |-s| ≤ r := by rw [abs_neg,abs_of_nonneg hs.1]; exact hs.2
  have hz' : |-s| < 1 := by linarith [hr.2]
  let u := tiltedWeight p r (-s)
  let a := tiltBias r (-s)
  let b := tiltBias (-r) (-s)
  have hu : 0 < u ∧ u < 1 := tiltedWeight_interior hp hv hz'
  have ha : |a| ≤ 1/2 := (small_tilt hr hvr hz).2
  have hb : |b| ≤ 1/2 := (small_tilt hr hw hz).2
  have hm : u*a+(1-u)*b = targetMean s := tilted_agreement_mean hr hs he
  obtain ⟨_,hγ,hγ'⟩ := target_bounds hr hs
  refine ⟨(u,a,b),⟨⟨⟨hu.1.le,hu.2.le⟩,abs_le.mp (by linarith : |a| ≤ 1),
    abs_le.mp (by linarith : |b| ≤ 1)⟩,hm,?_⟩,?_,?_⟩
  · change u*|a|+(1-u)*|b| ≤ (1+(targetMean s)^2)/2
    linarith only [mul_le_mul_of_nonneg_left ha hu.1.le,
      mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hu.2.le),sq_nonneg (targetMean s)]
  · nlinarith [hr.2,show targetMean s ≤ 1/4 by linarith [hr.2]]
  · have hz₀ : |s| < 1 := by simpa using hz'
    have h₁ := tilt_residual hr hs hvr
    have h₂ := tilt_residual hr hs hw
    rw [← sub_eq_add_neg] at h₂
    have h₃ := agree_tilt hp hv hz' u a b
    have hslope : tiltSlope (-s) = -tiltSlope s := by
      unfold tiltSlope
      rw [sub_neg_eq_add, ← sub_eq_add_neg]
      ring
    rw [hm, hslope, show tiltBase (-s) = tiltBase s by simp [tiltBase],
      mul_neg _ s, ← sub_eq_add_neg, show bernCost u (tiltedWeight p r (-s)) = 0 by simp [u,bernCost],
      show biasCost a (tiltBias r (-s)) = 0 by simp [a,biasCost,bernCost],
      show biasCost b (tiltBias (-r) (-s)) = 0 by simp [b,biasCost,bernCost]] at h₃
    rw [disagree_tilt hv hz₀, h₃]
    unfold tiltBenchmark
    linarith only [h₁,h₂]

end
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``tilt_sandwich_upper
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "tilt_sandwich_upper depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

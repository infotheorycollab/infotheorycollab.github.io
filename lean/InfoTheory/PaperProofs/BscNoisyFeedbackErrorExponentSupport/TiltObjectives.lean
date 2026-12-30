import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.TiltIdentity

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

def tiltedWeight (p r z : ℝ) := (1-p)*(1+r*z)/(1+((1-2*p)*r)*z)

theorem tiltedWeight_identity (p r z : ℝ) :
    (1-p)*(1+r*z) + (1-(1-p))*(1+(-r)*z) = 1+((1-2*p)*r)*z := by ring

theorem tiltedWeight_interior {p r z : ℝ} (hp : 0 < p ∧ p < 1)
    (hr : |r| < 1) (hz : |z| < 1) : 0 < tiltedWeight p r z ∧ tiltedWeight p r z < 1 := by
  have ha := mul_pos (sub_pos.mpr hp.2) (tilt_pos hr hz)
  have hb := mul_pos (sub_pos.mpr (show 1-p < 1 by linarith [hp.1]))
    (tilt_pos (v := -r) (by simpa using hr) hz)
  unfold tiltedWeight
  rw [← tiltedWeight_identity]
  exact ⟨div_pos ha (add_pos ha hb),(div_lt_iff₀ (add_pos ha hb)).mpr (by linarith)⟩

theorem agree_tilt {p r z : ℝ} (hp : 0 < p ∧ p < 1) (hr : |r| < 1)
    (hz : |z| < 1) (u a b : ℝ) :
    agreeObj p r (u,a,b) =
      (u*a+(1-u)*b)*tiltSlope z + tiltBase z - log (1+((1-2*p)*r)*z) +
      (bernCost u (tiltedWeight p r z) + u*biasCost a (tiltBias r z) +
        (1-u)*biasCost b (tiltBias (-r) z)) := by
  have hn : |-r| < 1 := by simpa using hr
  have he := bern_tilt u (show 0 < 1-p ∧ 1-p < 1 by constructor <;> linarith [hp.1,hp.2])
    (tilt_pos hr hz) (tilt_pos hn hz) (tiltedWeight_identity p r z)
  simp only [agreeObj, tiltedWeight]
  rw [he,bias_tilt a hr hz,bias_tilt b hn hz]
  ring

theorem agree_tilt_lower {p r z γ : ℝ} (hp : 0 < p ∧ p < 1) (hr : |r| < 1)
    (hz : |z| < 1) {x : Params} (hx : x ∈ agreeSet γ) :
    γ*tiltSlope z + tiltBase z - log (1+((1-2*p)*r)*z) ≤ agreeObj p r x := by
  rcases x with ⟨u,a,b⟩
  have hm : u*a+(1-u)*b = γ := hx.2.1
  have hu : 0 ≤ u ∧ u ≤ 1 := hx.1.1
  have ha : |a| ≤ 1 := abs_le.mpr hx.1.2.1
  have hb : |b| ≤ 1 := abs_le.mpr hx.1.2.2
  rw [agree_tilt hp hr hz,hm]
  exact le_add_of_nonneg_right (add_nonneg (add_nonneg
    (bern_nonneg hu (tiltedWeight_interior hp hr hz))
    (mul_nonneg hu.1 (bias_nonneg ha (tilt_interior hr hz))))
    (mul_nonneg (sub_nonneg.mpr hu.2) (bias_nonneg hb (tilt_interior (by simpa using hr) hz))))

theorem disagree_tilt {r z : ℝ} (hr : |r| < 1) (hz : |z| < 1) (p γ t : ℝ) :
    disagreeObj p r γ t =
      bernCost (1/2) (1-p) + γ*tiltSlope z + tiltBase z - log (1-(r*z)^2)/2 +
      (biasCost (γ+t) (tiltBias r z) + biasCost (γ-t) (tiltBias (-r) z))/2 := by
  have hn : |-r| < 1 := by simpa using hr
  unfold disagreeObj
  rw [bias_tilt _ hr hz,bias_tilt _ hn hz,
    show 1-(r*z)^2 = (1+r*z)*(1+(-r)*z) by ring,
    log_mul (tilt_pos hr hz).ne' (tilt_pos hn hz).ne']
  ring

def tiltBenchmark (p r z : ℝ) :=
  bernCost (1/2) (1-p)/2 + tiltBase z - log (1-((1-2*p)*r)*z)/2 - log (1-(r*z)^2)/4

theorem tilt_sandwich_lower {p r z γ t : ℝ} (hp : 0 < p ∧ p < 1) (hr : |r| < 1)
    (hz : |z| < 1) (hg : 0 ≤ γ ∧ γ ≤ 1) {x : Params} (hx : x ∈ agreeSet γ)
    (ht : |t| ≤ (1-γ^2)/2) :
    tiltBenchmark p r z ≤ (agreeObj p r x + disagreeObj p r γ t)/2 := by
  have h := agree_tilt_lower hp hr (z := -z) (by simpa using hz) hx
  have hs : tiltSlope (-z) = -tiltSlope z := by
    unfold tiltSlope
    rw [sub_neg_eq_add, ← sub_eq_add_neg]
    ring
  have hb : tiltBase (-z) = tiltBase z := by simp [tiltBase]
  rw [hs,hb,mul_neg _ z,← sub_eq_add_neg] at h
  obtain ⟨ha,hc,_⟩ := disagree_to_agree hg ht
  have h₁ := bias_nonneg ha (tilt_interior hr hz)
  have h₂ := bias_nonneg hc (tilt_interior (v := -r) (by simpa using hr) hz)
  unfold tiltBenchmark
  rw [disagree_tilt hr hz]
  linarith only [h,h₁,h₂]
end
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``tilt_sandwich_lower
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "tilt_sandwich_lower depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

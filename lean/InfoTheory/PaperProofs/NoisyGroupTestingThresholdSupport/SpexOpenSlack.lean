import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexSignedThreshold
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.TiltedLaw

/-! Uniform positive signed-score slack when a design has some layers
with fewer competing items, as at an open boundary. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Set Filter
open scoped Topology

private theorem load_slack {p x s θ β : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) (hx : 0 < x)
    (hs : s ∈ Ioo (0:ℝ) (1/2))
    (hi : θ+s*(1-θ) < β*x*logMoment p s (Real.exp (-x))) :
    ∃ d > (0:ℝ), θ+s*(1-θ) < β*x*logMoment p s (Real.exp (-(x+d))) := by
  have hh := tiltGain_mem_Ioo hp hs
  have hm : 0 < 1-Real.exp (-x)*tiltGain p s := by
    have h := mul_le_mul_of_nonneg_right
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.le)) hh.1.le
    linarith only [h,hh.2]
  have hc : ContinuousAt (fun y => β*x*logMoment p s (Real.exp (-y))) x := by
    unfold logMoment
    have he : ContinuousAt (fun y : ℝ => 1-Real.exp (-y)*tiltGain p s) x := by fun_prop
    exact continuousAt_const.mul (he.log hm.ne').neg
  obtain ⟨y,hy,hx'⟩ := ((hc.eventually (Ioi_mem_nhds hi)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi x))).and self_mem_nhdsWithin |>.exists
  exact ⟨y-x,sub_pos.mpr hx',by simpa using hy⟩

theorem open_slack {p x θ β : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2))
    (hθ : θ ∈ Ioo (0:ℝ) 1) (hx : 0 < x) (hb : 0 < β)
    (hl : spexLocalStrict θ p x β) :
    ∃ s ∈ Ioo (0:ℝ) (1/2), ∃ d > (0:ℝ), ∃ c : ℚ, 0 < c ∧ ∃ η > (0:ℝ),
      θ < β*x*(logMoment p s (Real.exp (-(x+d))) - s*logLikelihoodStep p*((c:ℝ)+η)) ∧
      1 < β*x*(logMoment p s (Real.exp (-(x+d))) + (1-s)*logLikelihoodStep p*((c:ℝ)-η)) := by
  have hf := (spex_local_threshold_iff hθ.1 hθ.2 hp.1 hp.2 hx hb).mp hl
  obtain ⟨s,hs,_,hδ,_⟩ := spex_local_threshold_above hθ.1 hθ.2 hp.1 hp.2 hx hf
  obtain ⟨d,hd,hi⟩ := load_slack hp hx hs (sub_pos.mp hδ)
  let D := β*x*logLikelihoodStep p
  have hℓ : 0 < logLikelihoodStep p :=
    Real.log_pos ((one_lt_div hp.1).mpr (by linarith [hp.2]))
  have hD : 0 < D := mul_pos (mul_pos hb hx) hℓ
  let δ := β*x*logMoment p s (Real.exp (-(x+d))) - (θ+s*(1-θ))
  have hδ' : 0 < δ := sub_pos.mpr hi
  let η := δ/4/D
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨c,hc,hc'⟩ := exists_rat_btwn (lt_add_of_pos_right ((1-θ)/D) hη)
  have hc₀ : 0 < c := by exact_mod_cast (div_pos (sub_pos.mpr hθ.2) hD).trans hc
  have hh := (div_lt_iff₀ hD).mp hc
  have hu := mul_lt_mul_of_pos_right hc' hD
  have he : η*D = δ/4 := div_mul_cancel₀ _ hD.ne'
  rw [add_mul, div_mul_cancel₀ _ hD.ne',he] at hu
  refine ⟨s,hs,d,hd,c,hc₀,η,hη,?_,?_⟩
  · have hh' := mul_lt_mul_of_pos_left hu hs.1
    have hj := congrArg (fun u => s*u) he
    have hk := mul_pos (show 0 < 1-s by linarith [hs.2]) hδ'
    unfold D at hh' hj
    unfold δ at hh' hj hk
    linarith only [hh',hj,hk,hi]
  · have hh' := mul_lt_mul_of_pos_left hh (show 0 < 1-s by linarith [hs.2])
    have hj := congrArg (fun u => (1-s)*u) he
    have hk := mul_pos hs.1 hδ'
    unfold D at hh' hj
    unfold δ at hj hk
    linarith only [hh',hj,hk,hi]

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``open_slack
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"

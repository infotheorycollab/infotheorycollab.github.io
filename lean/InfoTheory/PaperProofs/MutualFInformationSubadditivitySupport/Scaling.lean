import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Bound

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



namespace Duo
variable {f w : ℝ → ℝ} {u l r : ℝ}

theorem scaled_mean_limit (hc : ContinuousAt f 1) (h1 : f 1 = 0)
    (hw : Tendsto w (𝓝[>] 0) (𝓝 u))
    (hr : Tendsto (fun t => w t * ratioF f (big t)) (𝓝[>] 0) (𝓝 r)) :
    Tendsto (fun t => w t * meanF f t) (𝓝[>] 0) (𝓝 0) := by
  have h := (hw.mul (((limit_t.pow 3).const_sub 1).mul
    (hc.tendsto.comp limit_b))).add (limit_t.mul hr)
  simp [h1] at h
  apply h.congr
  intro t
  simp only [meanF,Function.comp_apply]
  ring

theorem scaled_grad_limit (hc : ContinuousAt (deriv f) 1) (hw : Tendsto w (𝓝[>] 0) (𝓝 u))
    (hd : Tendsto (fun t => w t * deriv f (big t)) (𝓝[>] 0) (𝓝 l)) :
    Tendsto (fun t => w t * meanGrad f t) (𝓝[>] 0) (𝓝 (u * deriv f 1)) := by
  have h := (hw.mul (((limit_t.pow 3).const_sub 1).mul
    (limit_b.mul (hc.tendsto.comp limit_b)))).add (limit_t.mul hd)
  simp at h
  apply h.congr
  intro t
  simp only [meanGrad,Function.comp_apply]
  ring

theorem scaled_t_limit (hc : ContinuousAt (deriv f) 1) (hw : Tendsto w (𝓝[>] 0) (𝓝 0))
    (hd : Tendsto (fun t => w t * deriv f (big t)) (𝓝[>] 0) (𝓝 0))
    (hm : Tendsto (fun t => w t * meanF f t) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => w t * scaledT f t) (𝓝[>] 0) (𝓝 0) := by
  have h := ((hw.mul (limit_t.mul (((limit_t.pow 3).const_sub 1).mul
    ((limit_b.mul (limit_b.sub_const 1)).mul (hc.tendsto.comp limit_b))))).add
    (((limit_t.pow 2).const_sub 1).mul hd)).add
    ((limit_c.sub limit_t).mul (hm.sub (scaled_grad_limit hc hw hd)))
  simp at h
  apply h.congr
  intro t
  simp only [scaledT,Function.comp_apply]
  ring

theorem scaled_failure (hc : ContinuousAt f 1) (h1 : f 1 = 0)
    (hc' : ContinuousAt (deriv f) 1) (hw : Tendsto w (𝓝[>] 0) (𝓝 0))
    (hw' : ∀ t, small t → 0 ≤ w t)
    (hr : Tendsto (fun t => w t * ratioF f (big t)) (𝓝[>] 0) (𝓝 0))
    (hd : Tendsto (fun t => w t * deriv f (big t)) (𝓝[>] 0) (𝓝 0))
    (hl : Tendsto (fun t => w t*f (low t)) (𝓝[>] 0) (𝓝 l))
    (hh : Tendsto (fun t => w t*ratioF f (high t)) (𝓝[>] 0) (𝓝 r))
    (hp : 0 < l+r) : ¬ Four f := by
  intro h4
  have hm := scaled_mean_limit hc h1 hw hr
  have ht := scaled_t_limit hc' hw hd hm
  have hj : Tendsto (fun t => w t * scaledJ f t) (𝓝[>] 0) (𝓝 (l+r)) := by
    have h := ((limit_c.mul ((limit_t.pow 3).const_sub 1)).mul hl).add hh
    simp at h
    apply h.congr
    intro t
    unfold scaledJ
    ring
  have hb := le_of_tendsto_of_tendsto ((hj.sub (limit_t.mul hm)).sub (limit_t.mul hm))
    ((ht.add ht).sub ((hw.mul (limit_c.sub limit_t)).const_mul (deriv (deriv f) 1)))
    (by
      filter_upwards [eventually_small] with t hs
      have e := mul_le_mul_of_nonneg_left (scaled_bound f h4 hs) (hw' t hs)
      linarith only [e])
  exact hp.not_ge (by simpa using hb)
end Duo

open Lean in
run_cmd do
  for n in #[``Duo.scaled_mean_limit, ``Duo.scaled_grad_limit, ``Duo.scaled_t_limit, ``Duo.scaled_failure] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end

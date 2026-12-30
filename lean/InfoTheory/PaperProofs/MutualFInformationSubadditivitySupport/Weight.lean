import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Scaling
import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Fraction

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



namespace Duo
variable {a x : ℝ} {w : ℝ → ℝ} {u : ℝ → ℝ}

theorem weighted_ratio (a : ℝ) (hw : Tendsto w (𝓝[>] 0) (𝓝 0))
    (hu : Tendsto u (𝓝[>] 0) atTop) {L : ℝ}
    (he : Tendsto (fun t => w t * (u t)^(a-1)) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun t => w t * ratioF (rawPower a) (u t)) (𝓝[>] 0) (𝓝 (L/(a*(a-1)))) := by
  have h := (he.sub (hw.mul (tendsto_inv_atTop_zero.comp hu))).div_const (a*(a-1))
  rw [zero_mul,sub_zero] at h
  apply h.congr'
  filter_upwards [hu.eventually (eventually_gt_atTop 0)] with t ht
  simp only [ratioF,rawPower,Function.comp_apply,Real.rpow_sub_one ht.ne']
  ring

theorem weighted_obstruction (ha : a*(a-1) > 0)
    (hw : Tendsto w (𝓝[>] 0) (𝓝 0)) (hw' : ∀ t, small t → 0 ≤ w t)
    (hd : Tendsto (fun t => w t * (big t)^(a-1)) (𝓝[>] 0) (𝓝 0))
    {L R : ℝ} (hl : Tendsto (fun t => w t * (low t)^a) (𝓝[>] 0) (𝓝 L))
    (hr : Tendsto (fun t => w t * (high t)^(a-1)) (𝓝[>] 0) (𝓝 R))
    (hp : 0 < L+R) : ¬Subadd (rawPower a) := by
  intro h
  have ha' : a ≠ 0 := left_ne_zero_of_mul ha.ne'
  have hb : a ≠ 1 := sub_ne_zero.mp (right_ne_zero_of_mul ha.ne')
  have h₁ := rawPower_deriv ha' (show (0:ℝ)<1 by simp)
  have h₂ := rawPower_second ha' hb
  have hm := weighted_ratio a hw limit_big hd
  rw [zero_div] at hm
  have hgrad : Tendsto (fun t => w t*deriv (rawPower a) (big t)) (𝓝[>] 0) (𝓝 0) := by
    have he := hd.div_const (a-1)
    rw [zero_div] at he
    apply he.congr'
    filter_upwards [limit_big.eventually (eventually_gt_atTop 0)] with t ht
    rw [(rawPower_deriv ha' ht).deriv,mul_div_assoc]
  have hlow : Tendsto (fun t => w t*rawPower a (low t)) (𝓝[>] 0) (𝓝 (L/(a*(a-1)))) := by
    have he := (hl.sub hw).div_const (a*(a-1))
    rw [sub_zero] at he
    apply he.congr
    intro t
    unfold rawPower
    ring
  apply scaled_failure h₁.continuousAt (rawPower_one a) h₂.continuousAt hw hw' hm hgrad hlow
    (weighted_ratio a hw limit_high hr) _ (rawPower_four ha' hb h)
  rw [← add_div]
  exact div_pos hp ha
end Duo

open Lean in
run_cmd do
  for n in #[``Duo.weighted_ratio, ``Duo.weighted_obstruction] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end

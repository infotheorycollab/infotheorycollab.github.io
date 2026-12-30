import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.PosteriorScalar
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.PosteriorSquare
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.TiltIdentity

/-! Pointwise dual of the posterior inequality. One response works
simultaneously for every competing word, irrespective of its prior weight. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
noncomputable section
namespace Posterior
open Real Set
variable {p : ℝ}

theorem balance {U V : ℝ → ℝ} {b : ℝ}
    (hu : ContinuousOn U (Icc 0 1)) (hv : ContinuousOn V (Icc 0 1))
    (h : ∀ v ∈ Icc (0:ℝ) 1, (1-v)*U v + v*V v ≤ b) :
    ∃ v ∈ Icc (0:ℝ) 1, U v ≤ b ∧ V v ≤ b := by
  have h₀ : U 0 ≤ b := by simpa using h 0 (by simp)
  have h₁ : V 1 ≤ b := by simpa using h 1 (by simp)
  by_cases ha : V 0 ≤ b
  · exact ⟨0,by simp,h₀,ha⟩
  by_cases hb : U 1 ≤ b
  · exact ⟨1,by simp,hb,h₁⟩
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc zero_le_one (hu.sub hv)
    (show (0:ℝ) ∈ Icc ((U-V) 0) ((U-V) 1) by simp only [mem_Icc,Pi.sub_apply]; constructor <;> linarith)
  change U v - V v = 0 at he
  have ha := h v hv
  rw [sub_eq_zero.mp he] at ha
  exact ⟨v,hv,by linarith,by linarith⟩

def logMix (p a b : ℝ) := log (p*exp b+(1-p)*exp a)

theorem test_bound (hp : 0 < p ∧ p < 1/2) {r v : ℝ} (hr : 0 < r ∧ r < 1)
    (hv : r = p+(1/2-p)*v) (a b : ℝ) :
    (1-r)*a+r*b ≤ logMix p a b + bernCost (criticalBias p) p +
      slope (criticalBias p)*correction r v := by
  have hp' : 0 < p ∧ p < 1 := ⟨hp.1,by linarith [hp.2]⟩
  have h := bern_tilt r hp' (exp_pos b) (exp_pos a) rfl
  rw [log_exp,log_exp] at h
  have h₀ := mul_pos hp.1 (exp_pos b)
  have h₁ := mul_pos (sub_pos.mpr hp'.2) (exp_pos a)
  have h₂ := bern_nonneg ⟨hr.1.le,hr.2.le⟩
    (show 0 < p*exp b/(p*exp b+(1-p)*exp a) ∧ p*exp b/(p*exp b+(1-p)*exp a) < 1 from
      ⟨div_pos h₀ (add_pos h₀ h₁),(div_lt_one (add_pos h₀ h₁)).mpr (by linarith)⟩)
  unfold logMix
  linarith only [h,h₂,scalar_bound hp hr hv]

def agree (p c a b g f : ℝ) := (1-p)*(a+c*g^2)+p*(b+c*f^2)
def differ (c a b g f : ℝ) := (a+b)/2+c*((g^2+f^2)/2-g-f+1/2)

theorem value_identity (p c a b v r : ℝ) (hr : 0 < r ∧ r < 1) (hv : r = p+(1/2-p)*v) :
    let g := v/(2*(1-r))
    let f := v/(2*r)
    (1-v)*agree p c a b g f+v*differ c a b g f =
      (1-r)*a+r*b-c*correction r v := by
  intro g f
  have h : (1-r)*g^2+r*f^2-v*(g+f)+v/2 = -correction r v := by
    have h₀ := hr.1
    have h₁ := sub_pos.mpr hr.2
    unfold g f correction
    field_simp
    ring
  unfold agree differ
  linear_combination c*h + (a-b+c*(g^2-f^2))*hv

set_option maxHeartbeats 600000 in
theorem strategy (hp : 0 < p ∧ p < 1/2) (a b : ℝ) :
    ∃ g ∈ Icc (0:ℝ) 1, ∃ f ∈ Icc (0:ℝ) 1,
      agree p (slope (criticalBias p)) a b g f ≤ logMix p a b + bernCost (criticalBias p) p ∧
      differ (slope (criticalBias p)) a b g f ≤ logMix p a b + bernCost (criticalBias p) p := by
  let c := slope (criticalBias p)
  let r := fun v : ℝ => p+(1/2-p)*v
  let g := fun v : ℝ => v/(2*(1-r v))
  let f := fun v : ℝ => v/(2*r v)
  let U := fun v => agree p c a b (g v) (f v)
  let V := fun v => differ c a b (g v) (f v)
  have hr (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : 0 < r v ∧ r v ≤ 1/2 := by
    dsimp [r]
    constructor <;> nlinarith [hp.1,hp.2,hv.1,hv.2]
  have hg : ContinuousOn g (Icc (0:ℝ) 1) := by
    have hd : ContinuousOn (fun v => 2*(1-r v)) (Icc (0:ℝ) 1) := by unfold r; fun_prop
    refine continuousOn_id.div hd ?_
    intro v hv
    exact (show 0 < 2*(1-r v) by linarith [(hr v hv).2]).ne'
  have hf : ContinuousOn f (Icc (0:ℝ) 1) := by
    have hd : ContinuousOn (fun v => 2*r v) (Icc (0:ℝ) 1) := by unfold r; fun_prop
    refine continuousOn_id.div hd ?_
    intro v hv
    exact (show 0 < 2*r v by linarith [(hr v hv).1]).ne'
  have hu : ContinuousOn U (Icc (0:ℝ) 1) := by unfold U agree; fun_prop
  have hv : ContinuousOn V (Icc (0:ℝ) 1) := by unfold V differ; fun_prop
  have hh (v : ℝ) (h : v ∈ Icc (0:ℝ) 1) :
      (1-v)*U v+v*V v ≤ logMix p a b + bernCost (criticalBias p) p := by
    have h' : 0 < r v ∧ r v < 1 := ⟨(hr v h).1,by linarith [(hr v h).2]⟩
    exact (value_identity p c a b v (r v) h' rfl).trans_le
      (sub_le_iff_le_add.mpr (test_bound hp h' rfl a b))
  obtain ⟨v,hv,hu,hv'⟩ := balance hu hv hh
  refine ⟨g v,?_,f v,?_,hu,hv'⟩
  · have hh : 0 < 2*(1-r v) := by linarith [(hr v hv).2]
    exact ⟨div_nonneg hv.1 hh.le,(div_le_one hh).mpr (by linarith [hv.2,(hr v hv).2])⟩
  · have hh : 0 < 2*r v := by linarith [(hr v hv).1]
    refine ⟨div_nonneg hv.1 hh.le,(div_le_one hh).mpr ?_⟩
    unfold r
    nlinarith [hp.1,hv.2]

end Posterior
end
open Lean Elab Command Posterior in
run_cmd do
  for result in #[``balance,``test_bound,``value_identity,``strategy] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

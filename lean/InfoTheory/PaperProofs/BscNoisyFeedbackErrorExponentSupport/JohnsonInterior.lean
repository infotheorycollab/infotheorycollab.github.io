import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonSlack

/-! The LP2 minimizing parameter has strictly positive auxiliary degree.
This also makes the tilt toward the selected shell strict. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Real Set Filter Topology
variable {a p t d z : ℝ}

theorem interior (hp : 0 < p ∧ p < 1/2) :
    ∃ a t : ℝ, 0 < t ∧ t < a ∧ a ≤ 1/2 ∧ lpDistance a t = shellDistance p ∧
      log 2 - binEntropy a + binEntropy t = burnashevRate p := by
  obtain ⟨⟨a,t⟩,⟨ht,ht',ha,hg⟩,he,_⟩ := burnashev_minimum hp
  change 0 ≤ t at ht
  change t ≤ a at ht'
  change a ≤ 1/2 at ha
  change lpDistance a t = shellDistance p at hg
  change log 2-binEntropy a+binEntropy t=burnashevRate p at he
  have ht'' : t < a := ht'.lt_of_ne (by
    intro h
    have hh := (random_parameters hp).1
    rw [← hg,h] at hh
    simp [lpDistance] at hh)
  refine ⟨a,t,?_,ht'',ha,hg,he⟩
  by_contra! hh
  have h₀ : t = 0 := le_antisymm hh ht
  subst t
  have h₁ := (critical_parameters hp).2.2.1
  have h₂ := (critical_bias_slope hp).1.2
  simp only [lpDistance,zero_mul,sub_zero,sqrt_zero,mul_zero,add_zero,div_one] at hg
  have h₃ : (a-criticalBias p)*(1-a-criticalBias p) = 0 := by
    linarith only [hg,h₁]
  have h₄ := (mul_eq_zero.mp h₃).resolve_right (show 1-a-criticalBias p ≠ 0 by linarith)
  rw [sub_eq_zero.mp h₄,binEntropy_zero,add_zero] at he
  exact (burnashev_subcritical hp).ne he.symm

def conditionalBias (a d : ℝ) := (a-d/2)/(1-d)
def shellFactor (a d : ℝ) :=
  2*sqrt (conditionalBias a d*(1-conditionalBias a d))

theorem tilt_strict (hz : 0 < z) (hd : d = z/(1+z)) (ht : 0 < t ∧ t < a)
    (ha : a ≤ 1/2) (hg : lpDistance a t = d) :
    0 < conditionalBias a d ∧ conditionalBias a d < 1 ∧ z < shellFactor a d := by
  have hd₀ : 0 < d := hd.symm ▸ div_pos hz (by positivity)
  have hw : 0 < t*(1-t) := mul_pos ht.1 (by linarith [ht.2])
  have hh : d < 2*a*(1-a) := by
    rw [lpDistance,div_eq_iff (by positivity)] at hg
    linarith only [hg,hw,mul_nonneg hd₀.le (sqrt_nonneg (t*(1-t)))]
  have hd₁ : d < 1/2 := by nlinarith [sq_nonneg (a-1/2)]
  have hb : 0 < 1-d := by linarith
  have hm : 0 < conditionalBias a d := div_pos (by nlinarith [sq_nonneg a]) hb
  have hm' : conditionalBias a d < 1 := (div_lt_one hb).mpr (by linarith)
  refine ⟨hm,hm',?_⟩
  have he : z = d/(1-d) := by
    rw [eq_div_iff hb.ne']
    rw [eq_div_iff (by positivity)] at hd
    linarith only [hd]
  have hi : (z/2)^2 < conditionalBias a d*(1-conditionalBias a d) := by
    rw [he,conditionalBias]
    field_simp
    linarith only [hh]
  exact (div_lt_iff₀' (by norm_num : (0:ℝ)<2)).mp (Real.lt_sqrt_of_sq_lt hi)

end
open Lean Elab Command in
run_cmd do
  for result in #[``interior,``tilt_strict] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson

import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonAsymptotic
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonAchieve
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.PosteriorEndpoint

/-! Exact LP2 endpoint and the whole threshold interval of Theorem 6(2).
The proof makes no assumption on the ordinary reliability function. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Real Filter Topology Set
variable {p R : ℝ} {n M : ℕ}

theorem energy_eq (hp : 0 < p ∧ p < 1/2) (C : Fin M → Word n) :
    Posterior.energy p C = pairs C (2*sqrt (p*(1-p))) := by
  have he (x y : Word n) :
      Posterior.affinity p x y = (2*sqrt (p*(1-p)))^wordDistance x y := by
    rw [Posterior.affinity,bscB,neg_mul_neg,exp_nat_mul,exp_log (bsc_factor_range hp).1]
  simp only [Posterior.energy,pairs,he]

theorem lp_energy (hp : 0 < p ∧ p < 1/2) :
    Posterior.energyLower p (burnashevRate p) (randomIntercept p-burnashevRate p) := by
  intro H hH
  have h : 0 < H-(randomIntercept p-burnashevRate p) := sub_pos.mpr hH
  obtain ⟨a,u,e,hu,hua,ha,hg,he,he',hD,hs,h₀,h₁,h₂⟩ := strict_choice hp h
  have hh : randomIntercept p-burnashevRate p+bernCost e (shellDistance p) < H := by
    linarith only [hD]
  filter_upwards [eventual_energy (burnashev_positive hp) (bsc_factor_range hp)
    ⟨hu.trans hua,ha⟩ ⟨hu,hua⟩ ⟨he,he'⟩ hg h₀ h₁ h₂ hs hh] with n hn
  intro C
  rw [energy_eq hp]
  exact hn C

theorem endpoint_upper (hp : 0 < p ∧ p < 1/2) :
    upperExponent p (1/2) (rateMessages (burnashevRate p)) ≤
      randomIntercept p - burnashevRate p := by
  apply Posterior.exponent_of_energy hp (burnashev_positive hp) _ (lp_energy hp)
  rw [critical_intercept hp]
  linarith only [burnashev_subcritical hp]

theorem ordinary_interval (hp : 0 < p ∧ p < 1/2)
    (hR : R ∈ Icc (burnashevRate p) (criticalRate p)) :
    lowerRate p (1/2) R = randomIntercept p-R ∧
    upperExponent p (1/2) (rateMessages R) = randomIntercept p-R := by
  have h₀ := (burnashev_positive hp).trans_le hR.1
  have hh := closed_bounded hp (by norm_num : 0 ≤ (1:ℝ)/2 ∧ (1:ℝ)/2 ≤ 1/2) (eventually_rate_two h₀)
  have h₁ := line_extension hp (burnashev_positive hp) hR (endpoint_upper hp)
  have h₂ := fair_lower hp h₀
  have h₃ : lowerRate p (1/2) R ≤ upperExponent p (1/2) (rateMessages R) :=
    liminf_le_limsup hh.2 hh.1
  exact ⟨le_antisymm (h₃.trans h₁) h₂,le_antisymm h₁ (h₂.trans h₃)⟩

theorem positive_threshold (hp : 0 < p ∧ p < 1/2)
    (hR : R ∈ Ico (burnashevRate p) (criticalRate p)) :
    expurgatedRate p ≤ burnashevRate p ∧ burnashevRate p < criticalRate p ∧
    ∃ q ∈ Ioc (0:ℝ) (1/2), identificationInfo p q (shellDistance p) = R-expurgatedRate p ∧
      (q = 1/2 ↔ R = expurgatedRate p) ∧
      (∀ t ∈ Icc (0:ℝ) (1/2),
        identificationInfo p t (shellDistance p) = R-expurgatedRate p ↔ t = q) ∧
      Ico (0:ℝ) q ⊆ strictGainSet p R ∧
      q ≤ strictThreshold p R ∧ strictThreshold p R ≤ 1/2 ∧
      (R = expurgatedRate p → strictThreshold p R = 1/2) := by
  have h₀ := random_interval hp (burnashev_positive hp) (endpoint_upper hp)
  have h₁ := (burnashev_positive hp).trans_le hR.1
  obtain ⟨q,hq,hq',he,hu⟩ := identification_threshold hp ⟨h₀.trans hR.1,hR.2⟩
  obtain ⟨r,hr,hr',hh⟩ := threshold_from_endpoint hp hR (endpoint_upper hp)
  have heq := (hu r ⟨hr.1.le,hr.2⟩).1.mp hr'
  subst r
  refine ⟨h₀,burnashev_subcritical hp,q,hq,hq',he,fun t ht => (hu t ht).1,?_,hh⟩
  intro t ht
  have ht' := And.intro ht.1 (ht.2.trans_le hq.2)
  exact ⟨ht',(ordinary_interval hp ⟨hR.1,hR.2.le⟩).2.trans_lt
    (random_rate_gain hp ht' h₁ ((hu t ⟨ht'.1,ht'.2.le⟩).2.mpr ht.2))⟩

end
open Lean Elab Command in
run_cmd do
  for result in #[``energy_eq,``lp_energy,``endpoint_upper,``ordinary_interval,``positive_threshold] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson

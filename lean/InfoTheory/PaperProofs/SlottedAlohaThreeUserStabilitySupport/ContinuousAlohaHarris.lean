import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaAssociation
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaMarkExpectation
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaHarrisLimit
import Lean.Util.CollectAxioms

/-! End-to-end Harris inequality for the operational dominant queue law. -/

open MeasureTheory Filter unitInterval
open scoped Topology NNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- The dominant system started at any deterministic queue state is
associated at each elapsed time, including unit access probabilities. -/
theorem aloha_ct_transient_association {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I) (p : Fin m → I)
    (t : ℝ≥0) (q : AlohaCTState m) :
    alohaCTAssociated (⟨(alohaCTLaw rates p₁ p t q).toMeasure, inferInstance⟩ :
      ProbabilityMeasure (AlohaCTState m)) := by
  rintro f g hf hg ⟨C, hC⟩ ⟨D, hD⟩
  have hC₀ : 0 ≤ C := (abs_nonneg (f q)).trans (hC q)
  have hD₀ : 0 ≤ D := (abs_nonneg (g q)).trans (hD q)
  have hfg (x : AlohaCTState m) : |f x * g x| ≤ C * D := by
    rw [abs_mul]
    exact mul_le_mul (hC x) (hD x) (abs_nonneg _) hC₀
  let w := fun z => (alohaCTMarkLaw rates p₁ p z).toReal
  let r : ℝ := ↑(alohaCTClockRate rates * t)
  have hmono_f : Monotone f := fun _ _ h => hf _ _ h
  have hmono_g : Monotone g := fun _ _ h => hg _ _ h
  have h := harris_poisson_mark_covariance w alohaCTUpdate
    (fun _ => ENNReal.toReal_nonneg) (aloha_ct_mark_weights_sum rates p₁ p)
    aloha_ct_update_mono aloha_ct_update_comparable r (by exact_mod_cast (alohaCTClockRate rates * t).2)
    f g hmono_f hmono_g hC₀ hD₀ hC hD q
  change (∫ x, f x ∂(alohaCTLaw rates p₁ p t q).toMeasure) *
      (∫ x, g x ∂(alohaCTLaw rates p₁ p t q).toMeasure) ≤
    ∫ x, f x * g x ∂(alohaCTLaw rates p₁ p t q).toMeasure
  rw [aloha_ct_law_integral_poisson_marks rates p₁ p t q f hC,
    aloha_ct_law_integral_poisson_marks rates p₁ p t q g hD,
    aloha_ct_law_integral_poisson_marks rates p₁ p t q (fun x => f x * g x) hfg]
  exact h

/-- The actual stationary law reached from empty is positively associated
under weak convergence of the continuous-time queue. -/
theorem aloha_ct_stationary_association {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I) (p : Fin m → I)
    {π : ProbabilityMeasure (AlohaCTState m)}
    (hstable : Tendsto (alohaCTEmptyLaw rates p₁ p) atTop (𝓝 π)) :
    alohaCTAssociated π :=
  aloha_ct_association_weak_limit hstable (fun t => aloha_ct_transient_association rates p₁ p t 0)

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_transient_association, ``aloha_ct_stationary_association] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

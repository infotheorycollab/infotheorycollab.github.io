import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.LikelihoodMoment
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.SoftCoveringMoment
import Lean.Util.CollectAxioms

/-! Exponential soft covering under the precise one-letter information-moment condition. -/

open InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

open DirtyPaperWiretapCapacity (books expectedTV)

/-- At a rate above the mutual information, a positive exponential moment and the
right derivative of its logarithm at zero give exponential total-variation soft covering. -/
theorem iid_soft_covering_of_information_moment {V U : Type*}
    [MeasurableSpace V] [MeasurableSpace U] (ρ : Measure (V × U)) [IsProbabilityMeasure ρ]
    (hFinite : klDiv ρ (ρ.fst.prod ρ.snd) ≠ ∞)
    (hmoment : ∃ t > 0, Integrable (fun p => Real.exp (t * llr ρ (ρ.fst.prod ρ.snd) p)) ρ)
    (hderiv : HasDerivWithinAt
      (fun t => Real.log (∫ p, Real.exp (t * llr ρ (ρ.fst.prod ρ.snd) p) ∂ρ))
      (klDiv ρ (ρ.fst.prod ρ.snd)).toReal (Set.Ici 0) 0)
    {R : ℝ} (hR : (klDiv ρ (ρ.fst.prod ρ.snd)).toReal < R) :
    ∃ L : V × U → ℝ, Measurable L ∧ (∀ p, 0 ≤ L p) ∧
      (∀ y, (∫ x, L (y, x) ∂ρ.snd) = 1) ∧
      (∀ x, (∫ y, L (y, x) ∂ρ.fst) = 1) ∧
      (L =ᵐ[ρ.fst.prod ρ.snd] fun p => (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal) ∧
      ∃ β : ℝ, 0 < β ∧ ∀ n : ℕ, expectedTV (books ρ.snd n) (books ρ.fst n)
        ⌊Real.exp ((n : ℝ) * R)⌋₊ (fun p => ∏ i, L (p.1 i, p.2 i)) ≤
          2 * Real.exp (-(n : ℝ) * β) := by
  have hAC := (klDiv_ne_top_iff.mp hFinite).1
  obtain ⟨a, hIa, haR⟩ := exists_between hR
  obtain ⟨t, hat, htR⟩ := exists_between haR
  obtain ⟨raw, hRaw, hRawNonneg, _, hRawRows, hRawEq⟩ := exists_normalized_likelihood ρ hAC
  have hDensity : (ρ.fst.prod ρ.snd).withDensity (fun p => ENNReal.ofReal (raw p)) = ρ := by
    calc
      _ = (ρ.fst.prod ρ.snd).withDensity (ρ.rnDeriv (ρ.fst.prod ρ.snd)) := by
        apply withDensity_congr_ae
        filter_upwards [hRawEq, Measure.rnDeriv_lt_top ρ (ρ.fst.prod ρ.snd)] with p hp htop
        rw [hp, ENNReal.ofReal_toReal htop.ne]
      _ = ρ := Measure.withDensity_rnDeriv_eq ρ (ρ.fst.prod ρ.snd) hAC
  obtain ⟨L, hL, hLChoice, hNormalized, hColumns, hLEq⟩ :=
    normalize_likelihood_columns ρ hRaw hRawNonneg hRawRows hDensity
  have hNonnegative (p : V × U) : 0 ≤ L p := by
    rcases hLChoice p with h | h
    · rw [h]
      exact hRawNonneg p
    · rw [h]
      exact zero_le_one
  have hRows (y : V) : Integrable (fun x => L (y, x)) ρ.snd := by
    by_contra h
    simpa only [integral_undef h, zero_ne_one] using hNormalized y
  have hEq := hLEq.trans hRawEq
  obtain ⟨s, hs, hInt, hMoment⟩ := exists_likelihood_power_moment hAC hIa hmoment hderiv
  have hEqPow : (fun p => L p ^ (1 + s)) =ᵐ[ρ.fst.prod ρ.snd]
      (fun p => (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal ^ (1 + s)) :=
    hEq.mono fun p hp => by simp only [hp]
  have hMomentL : (∫ p, L p ^ (1 + s) ∂ρ.fst.prod ρ.snd) ≤ Real.exp (s * a) :=
    (integral_congr_ae hEqPow).le.trans hMoment
  refine ⟨L, hL, hNonnegative, hNormalized, hColumns, hEq, ?_⟩
  exact iid_expectedTV_le_power_gap hL hNonnegative hRows hNormalized
    hs hat htR (ENNReal.toReal_nonneg.trans_lt hR)
    (hInt.congr hEqPow.symm) hMomentL

open Lean in
run_cmd do
  let decl := ``iid_soft_covering_of_information_moment
  let extra := (← Lean.collectAxioms decl).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowFinitePrice
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowSupportCompression

/-! Finite support and exact reconstruction for the full two-row channel. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open MeasureTheory Real Set
open scoped BigOperators

theorem tanh_logOdds {r : ℝ} (hr : r ∈ Ioo (-1) 1) : tanh (logOdds r) = r := by
  let b := logOdds r
  have hp := twoReferenceMass_logOdds hr.1 hr.2 (true, true)
  have hn := twoReferenceMass_logOdds hr.1 hr.2 (true, false)
  simp only [twoReferenceMass, twoSignProduct, outputSign, Bool.false_eq_true, ↓reduceIte,
    mul_one, mul_neg] at hp hn
  have hc : 4 * cosh b ≠ 0 := by positivity
  have he := (div_eq_iff hc).mp hp
  have hf := (div_eq_iff hc).mp hn
  rw [cosh_eq] at he hf
  change tanh b = r
  rw [tanh_eq]
  apply (div_eq_iff (show exp b + exp (-b) ≠ 0 by positivity)).mpr
  nlinarith only [he, hf]

/-- Every optimal law is carried by the finite common dual maximizer set.
The reconstruction moments and both support bounds hold for that same set. -/
theorem twoRow_finite_optimality {a₁ a₂ : Fin 2 → ℝ} (hne : a₁ ≠ 0 ∨ a₂ ≠ 0)
    {P : ℝ} (hP : 0 < P) :
    let optimal := fun ν : ProbabilityMeasure (Fin 2 → ℝ) =>
      ν ∈ powerFeasible 2 P ∧ gaussianMimoInformation ![a₁, a₂] ν = gaussianMimoCapacity ![a₁, a₂] P
    ∃ μ, optimal μ ∧ ∃ price > 0, GaussianPowerSupergradient ![a₁, a₂] P price ∧
      let r := twoOutputCorrelation a₁ a₂ μ
      let F := twoDualPayoff a₁ a₂ (logOdds r) price
      let S := {x | ∀ y, F y ≤ F x}
      S.Finite ∧
        (a₂ = 0 → S = {(sqrt P / sqrt (inputPower a₁)) • a₁,
          -((sqrt P / sqrt (inputPower a₁)) • a₁)}) ∧
        (a₁ = 0 → S = {(sqrt P / sqrt (inputPower a₂)) • a₂,
          -((sqrt P / sqrt (inputPower a₂)) • a₂)}) ∧
        (∀ ν, optimal ν → ν.toMeasure.support ⊆ S ∧ ν.toMeasure.support.Finite) ∧
        (∀ (ι : Type) [Fintype ι] (x : ι → Fin 2 → ℝ) (w : ι → ℝ)
          (h₀ : ∀ i, 0 ≤ w i) (h₁ : ∑ i, w i = 1), (∀ i, x i ∈ S) →
          (optimal (atomicInput x w h₀ h₁) ↔
            ∑ i, w i • reconstructionMoments a₁ a₂ (x i) = ![P, tanh (logOdds r), 0, 0])) ∧
        (∃ ν, optimal ν ∧ ν.toMeasure.support ⊆ S ∧ ν.toMeasure.support.ncard ≤ 5) ∧
        ∃ ν, optimal ν ∧ ν.toMeasure.map Neg.neg = ν.toMeasure ∧
          ∃ (κ : Type) (_ : Fintype κ) (z : κ → Fin 2 → ℝ), Fintype.card κ ≤ 3 ∧
            ν.toMeasure.support ⊆ Set.range (antipodalPoint z) ∧ Set.range (antipodalPoint z) ⊆ S := by
  obtain ⟨μ, hμ, hC⟩ := gaussianMimoCapacity_attained ![a₁, a₂] hP.le
  obtain ⟨price, hp, hprice, hfinite, hzero₂, hzero₁⟩ := twoRow_optimal_finite_price hne hP hμ hC
  let F := twoDualPayoff a₁ a₂ (logOdds (twoOutputCorrelation a₁ a₂ μ)) price
  let S := {x | ∀ y, F y ≤ F x}
  have hsubset (ν : ProbabilityMeasure (Fin 2 → ℝ)) (hν : ν ∈ powerFeasible 2 P)
      (hCν : gaussianMimoInformation ![a₁, a₂] ν = gaussianMimoCapacity ![a₁, a₂] P) :
      ν.toMeasure.support ⊆ S := by
    have he := gaussianMimoOutput_unique ![a₁, a₂] hP.le hν hμ hCν hC
    have hr : twoOutputCorrelation a₁ a₂ ν = twoOutputCorrelation a₁ a₂ μ := by
      exact congrArg (fun m : (Fin 2 → Bool) → ℝ =>
        m ![false, false] + m ![true, true] - m ![false, true] - m ![true, false]) he
    have h := twoDualPayoff_optimal a₁ a₂ hP.le hp.le hprice hν hCν
    intro x hx y
    simpa only [F, hr] using (h.1 y).trans_eq (h.2 x hx).symm
  have hcompressed := optimal_twoRow_support_compression a₁ a₂ hP.le hp hprice hμ hC
    (hfinite.subset (hsubset μ hμ hC))
  refine ⟨μ, ⟨hμ, hC⟩, price, hp, hprice, hfinite, hzero₂, hzero₁, ?_, ?_, hcompressed⟩
  · intro ν hν
    exact ⟨hsubset ν hν.1 hν.2, hfinite.subset (hsubset ν hν.1 hν.2)⟩
  · intro ι hι x w h₀ h₁ hxs
    rw [tanh_logOdds (twoOutputCorrelation_mem a₁ a₂ μ)]
    exact ⟨fun h => atomicInput_moments_of_optimal a₁ a₂ hP.le hp hprice hμ hC x w h₀ h₁ h.1 h.2,
      fun h => atomicInput_optimal_of_moments a₁ a₂ hP.le hp.le hprice hμ hC x w h₀ h₁ h (fun i => hxs i)⟩

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``tanh_logOdds, ``twoRow_finite_optimality] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

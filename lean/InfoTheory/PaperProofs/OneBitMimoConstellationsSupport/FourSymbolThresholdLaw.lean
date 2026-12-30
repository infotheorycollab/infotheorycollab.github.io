import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolOptimalLaw
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowFiniteOptimality

/-! The optimal Borel input above the universal four-symbol threshold. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open MeasureTheory Real Set

/-- At the threshold, the unique optimal Borel law has four antipodal atoms,
one in each open receive orthant, and exhausts the power budget. -/
theorem fourSymbol_threshold_optimal_input {a₁ a₂ : Fin 2 → ℝ} (hd : twoRowDet a₁ a₂ ≠ 0)
    {P : ℝ} (hP : 12 * inverseGramTrace a₁ a₂ ≤ P) :
    ∃ (μ : ProbabilityMeasure (Fin 2 → ℝ)) (p q : Fin 2 → ℝ),
      μ ∈ powerFeasible 2 P ∧
      gaussianMimoInformation ![a₁, a₂] μ = gaussianMimoCapacity ![a₁, a₂] P ∧
      (∫ x, inputPower x ∂μ.toMeasure) = P ∧
      (∀ ν ∈ powerFeasible 2 P,
        gaussianMimoInformation ![a₁, a₂] ν = gaussianMimoCapacity ![a₁, a₂] P → ν = μ) ∧
      μ.toMeasure.support = range (fourOrthantPoints p q) ∧
      Function.Injective (fourOrthantPoints p q) ∧
      (∀ y, receiveSigns a₁ a₂ (fourOrthantPoints p q y) = y) ∧
      (∀ x ∈ μ.toMeasure.support,
        (3/2 : ℝ) < |rowReadout a₁ x| ∧ (3/2 : ℝ) < |rowReadout a₂ x|) ∧
      (∀ y : Bool × Bool,
        let w := (μ.toMeasure {fourOrthantPoints p q y}).toReal
        (1/8 : ℝ) < w ∧
          (μ.toMeasure {fourOrthantPoints p q (!y.1, !y.2)}).toReal = w ∧
          w = fourSymbolMass (tanh (logOdds (twoOutputCorrelation a₁ a₂ μ)))
            (reconstructionMoments a₁ a₂ p 1) (reconstructionMoments a₁ a₂ q 1) y) := by
  have hPt : 0 < P := (mul_pos (by norm_num : (0 : ℝ) < 12) (inverseGramTrace_pos hd)).trans_le hP
  have ha : a₁ ≠ 0 := fun he => hd (by simp [he, twoRowDet])
  obtain ⟨μ, hμ, hC⟩ := gaussianMimoCapacity_attained ![a₁, a₂] hPt.le
  obtain ⟨price, hprice₀, hprice, _⟩ := twoRow_optimal_finite_price (Or.inl ha) hPt hμ hC
  obtain ⟨hr, hβ, _, hM₀⟩ := fourSymbol_localization hd hP hprice₀.le hprice hμ hC
  have hM (ν : ProbabilityMeasure (Fin 2 → ℝ)) (hν : ν ∈ powerFeasible 2 P)
      (hCν : gaussianMimoInformation ![a₁, a₂] ν = gaussianMimoCapacity ![a₁, a₂] P) :=
    (fourSymbol_localization hd hP hprice₀.le hprice hν hCν).2.2.2
  obtain ⟨p, q, _, _, hinj, hsupp, hsign, hmass, hunique⟩ :=
    fourSymbol_unique_law_of_localization hd hPt.le hprice₀ hprice hμ hC hr hβ.le hM
  have hfull := (gaussianMimo_penalized_optimal ![a₁, a₂] hPt.le hprice₀.le hprice hμ hC).1
  have hPow : (∫ x, inputPower x ∂μ.toMeasure) = P :=
    (sub_eq_zero.mp ((mul_eq_zero.mp hfull).resolve_left hprice₀.ne')).symm
  refine ⟨μ, p, q, hμ, hC, hPow, hunique, hsupp, hinj, hsign, hM₀, ?_⟩
  intro y
  refine ⟨(hmass y).2, (hmass (!y.1, !y.2)).1.trans
    ((fourSymbolMass_antipodal _ _ _ y).trans (hmass y).1.symm), ?_⟩
  rw [tanh_logOdds (twoOutputCorrelation_mem a₁ a₂ μ)]
  exact (hmass y).1

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  let result := ``fourSymbol_threshold_optimal_input
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

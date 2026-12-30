import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolDual
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolThresholdLaw

/-! Exact restricted dual above the universal two-row power threshold. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open MeasureTheory Real Set

/-- The minimizing bias and power price are unique. Every orthant minimizer
at this pair is the receive margin vector of the corresponding optimal atom. -/
theorem fourSymbol_threshold_dual {a₁ a₂ : Fin 2 → ℝ} (hd : twoRowDet a₁ a₂ ≠ 0)
    {P : ℝ} (hP : 12 * inverseGramTrace a₁ a₂ ≤ P)
    {μ : ProbabilityMeasure (Fin 2 → ℝ)} (hμ : μ ∈ powerFeasible 2 P)
    (hC : gaussianMimoInformation ![a₁, a₂] μ = gaussianMimoCapacity ![a₁, a₂] P) :
    let B := Icc (-(12/100 : ℝ)) (12/100) ×ˢ Icc 0 (2 * log 2 / P)
    let D := Ici (3/2 : ℝ) ×ˢ Ici (3/2 : ℝ)
    let b := logOdds (twoOutputCorrelation a₁ a₂ μ)
    ∃ price > 0, (b, price) ∈ B ∧
      fourSymbolDualObjective a₁ a₂ P (b, price) = gaussianMimoCapacity ![a₁, a₂] P ∧
      IsLeast (fourSymbolDualObjective a₁ a₂ P '' B) (gaussianMimoCapacity ![a₁, a₂] P) ∧
      (∀ z ∈ B, fourSymbolDualObjective a₁ a₂ P z = gaussianMimoCapacity ![a₁, a₂] P →
        z = (b, price)) ∧
      ∀ y : Bool × Bool, ∃ x ∈ μ.toMeasure.support, receiveSigns a₁ a₂ x = y ∧
        absoluteMargins a₁ a₂ x ∈ D ∧
        IsMinOn (fourSymbolOrthantPayoff a₁ a₂ y b price) D (absoluteMargins a₁ a₂ x) ∧
        ∀ t ∈ D, IsMinOn (fourSymbolOrthantPayoff a₁ a₂ y b price) D t →
          t = absoluteMargins a₁ a₂ x := by
  let b := logOdds (twoOutputCorrelation a₁ a₂ μ)
  let D := Ici (3/2 : ℝ) ×ˢ Ici (3/2 : ℝ)
  have hPt : 0 < P := (mul_pos (by norm_num : (0 : ℝ) < 12) (inverseGramTrace_pos hd)).trans_le hP
  have ha : a₁ ≠ 0 := fun he => hd (by simp [he, twoRowDet])
  obtain ⟨price, hp₀, hp, _⟩ := twoRow_optimal_finite_price (Or.inl ha) hPt hμ hC
  obtain ⟨hr, hβ, _, hM₀⟩ := fourSymbol_localization hd hP hp₀.le hp hμ hC
  have hM (ν : ProbabilityMeasure (Fin 2 → ℝ)) (hν : ν ∈ powerFeasible 2 P)
      (hCν : gaussianMimoInformation ![a₁, a₂] ν = gaussianMimoCapacity ![a₁, a₂] P) :=
    (fourSymbol_localization hd hP hp₀.le hp hν hCν).2.2.2
  have hD (x : Fin 2 → ℝ) (hx : x ∈ μ.toMeasure.support) : absoluteMargins a₁ a₂ x ∈ D :=
    ⟨(hM₀ x hx).1.le, (hM₀ x hx).2.le⟩
  have hEq := fourSymbolDual_at_optimal_pair hd hPt.le hp₀.le hp hμ hC hD
  obtain ⟨p, q, _, _, _, hS, hsign, _, _⟩ :=
    fourSymbol_unique_law_of_localization hd hPt.le hp₀ hp hμ hC hr hβ.le hM
  refine ⟨price, hp₀, ⟨abs_le.mp hβ.le, ⟨hp₀.le, twoRowSupergradient_le a₁ a₂ hPt hp⟩⟩,
    hEq, fourSymbolDual_minimum hd hP, ?_, ?_⟩
  · intro z hz he
    exact fourSymbolDual_unique_pair hd hPt hp₀ hp hμ hC hM₀ hEq hz.2.1 he
  · intro y
    let x := fourOrthantPoints p q y
    have hx : x ∈ μ.toMeasure.support := hS.symm ▸ ⟨y, rfl⟩
    have hopt := twoDualPayoff_optimal a₁ a₂ hPt.le hp₀.le hp hμ hC
    have hm := isMinOn_orthantPayoff_of_dual_max hd
      (fun z => (hopt.1 z).trans_eq (hopt.2 x hx).symm)
    change IsMinOn (fourSymbolOrthantPayoff a₁ a₂ (receiveSigns a₁ a₂ x) b price) D
      (absoluteMargins a₁ a₂ x) at hm
    rw [show receiveSigns a₁ a₂ x = y from hsign y] at hm
    refine ⟨x, hx, hsign y, hD x hx, hm, ?_⟩
    intro t ht htmin
    exact (strictConvexOn_fourSymbolOrthantPayoff a₁ a₂ y hβ.le hp₀.le).eq_of_isMinOn
      htmin hm ht (hD x hx)

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  let result := ``fourSymbol_threshold_dual
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

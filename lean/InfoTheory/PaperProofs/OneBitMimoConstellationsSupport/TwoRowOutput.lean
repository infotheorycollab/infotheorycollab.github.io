import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.CapacitySymmetry
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.Reconstruction

/-! The symmetric output law for two Gaussian sign observations. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open MeasureTheory Set
open scoped BigOperators

variable {n : ℕ}

private def twoWordEquiv : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun y := (y 0, y 1)
  invFun y := ![y.1, y.2]
  left_inv y := by ext i; fin_cases i <;> simp
  right_inv y := by rcases y with ⟨u, v⟩; simp

/-- The general finite-output kernel specializes to the existing exact two-row kernel. -/
theorem gaussianMimoMass_twoRows (a b x : Fin n → ℝ) (y : Bool × Bool) :
    gaussianMimoMass ![a, b] x ![y.1, y.2] = twoRowKernel a b x y := by
  rw [gaussianMimoMass, Fin.prod_univ_two]
  rcases y with ⟨u, v⟩
  cases u <;> cases v <;> simp [twoRowKernel, gaussianPlus_neg]

private noncomputable def twoOutput (a b : Fin n → ℝ) (μ : ProbabilityMeasure (Fin n → ℝ))
    (u v : Bool) : ℝ := gaussianMimoOutputMass ![a, b] μ ![u, v]

private theorem twoOutput_sum (a b : Fin n → ℝ) (μ : ProbabilityMeasure (Fin n → ℝ)) :
    twoOutput a b μ false false + twoOutput a b μ false true + twoOutput a b μ true false +
      twoOutput a b μ true true = 1 := by
  have he := Fintype.sum_equiv twoWordEquiv (gaussianMimoOutputMass ![a, b] μ)
    (fun y => twoOutput a b μ y.1 y.2) (fun y => by
      change gaussianMimoOutputMass ![a, b] μ y =
        gaussianMimoOutputMass ![a, b] μ (twoWordEquiv.symm (twoWordEquiv y))
      simp)
  rw [gaussianMimoOutputMass_sum, Fintype.sum_prod_type] at he
  simp only [Fintype.sum_bool] at he
  linarith only [he]

/-- The correlation of the two observed signs under the actual averaged output law. -/
noncomputable def twoOutputCorrelation (a b : Fin n → ℝ) (μ : ProbabilityMeasure (Fin n → ℝ)) : ℝ :=
  twoOutput a b μ false false + twoOutput a b μ true true -
    twoOutput a b μ false true - twoOutput a b μ true false

theorem twoOutputCorrelation_mem (a b : Fin n → ℝ) (μ : ProbabilityMeasure (Fin n → ℝ)) :
    twoOutputCorrelation a b μ ∈ Ioo (-1) 1 := by
  have hpos u v : 0 < twoOutput a b μ u v := gaussianMimoOutputMass_pos ![a, b] μ ![u, v]
  have hsum := twoOutput_sum a b μ
  constructor <;> unfold twoOutputCorrelation <;>
    linarith only [hpos false false, hpos false true, hpos true false, hpos true true, hsum]

/-- Central symmetry fixes all four output atoms in terms of the correlation. -/
theorem twoOutput_eq_of_optimal (a b : Fin n → ℝ) {P : ℝ} (hP : 0 ≤ P)
    {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ powerFeasible n P)
    (hCμ : gaussianMimoInformation ![a, b] μ = gaussianMimoCapacity ![a, b] P) (u v : Bool) :
    gaussianMimoOutputMass ![a, b] μ ![u, v] =
      (1 + twoOutputCorrelation a b μ * outputSign u * outputSign v) / 4 := by
  have hs i j : twoOutput a b μ (!i) (!j) = twoOutput a b μ i j := by
    have h := gaussianMimoOutput_symmetric ![a, b] hP hμ hCμ ![i, j]
    have he : reverseSigns ![i, j] = ![!i, !j] := by ext k; fin_cases k <;> rfl
    rw [he] at h
    exact h
  have h00 := hs false false
  have h01 := hs false true
  have htotal := twoOutput_sum a b μ
  change twoOutput a b μ u v = _
  cases u <;> cases v <;> simp only [twoOutputCorrelation, outputSign, Bool.false_eq_true,
    ↓reduceIte, Bool.not_false, Bool.not_true] at * <;> linarith

/-- Independence of the row noises adds the two scalar conditional entropies. -/
theorem conditionalSignEntropy_twoRows (a b x : Fin n → ℝ) :
    conditionalSignEntropy ![a, b] x =
      Real.binEntropy (gaussianPlus (rowReadout a x)) + Real.binEntropy (gaussianPlus (rowReadout b x)) := by
  unfold conditionalSignEntropy
  calc
    _ = ∑ y : Bool × Bool, Real.negMulLog (twoRowKernel a b x y) := by
      apply Fintype.sum_equiv twoWordEquiv
      intro y
      rw [← gaussianMimoMass_twoRows]
      change Real.negMulLog (gaussianMimoMass ![a, b] x y) =
        Real.negMulLog (gaussianMimoMass ![a, b] x (twoWordEquiv.symm (twoWordEquiv y)))
      simp
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, twoRowKernel, Bool.false_eq_true, ↓reduceIte,
        Real.negMulLog_mul, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      ring

/-- The sum of the two divergences from fair output bits. -/
noncomputable def twoAmplitude (a b x : Fin n → ℝ) : ℝ :=
  gaussianDivergence (rowReadout a x) + gaussianDivergence (rowReadout b x)

theorem twoAmplitude_eq_entropy_deficit (a b x : Fin n → ℝ) :
    twoAmplitude a b x = 2 * Real.log 2 - conditionalSignEntropy ![a, b] x := by
  rw [conditionalSignEntropy_twoRows]
  unfold twoAmplitude gaussianDivergence
  simp only [gaussianPlus_neg, Real.binEntropy_one_sub]
  ring

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``gaussianMimoMass_twoRows, ``twoOutputCorrelation_mem, ``twoOutput_eq_of_optimal,
      ``conditionalSignEntropy_twoRows, ``twoAmplitude_eq_entropy_deficit] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

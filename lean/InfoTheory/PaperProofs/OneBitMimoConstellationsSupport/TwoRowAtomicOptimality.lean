import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowWeakDual

/-! Moment equations for probability weights on the dual maximizers. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Function MeasureTheory Real Set
open scoped BigOperators

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- A finite constellation interpreted as a Borel probability law. -/
noncomputable def atomicInput (x : ι → Fin n → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) : ProbabilityMeasure (Fin n → ℝ) := by
  refine ⟨∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i), ⟨?_⟩⟩
  rw [← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hsum, ENNReal.ofReal_one]

theorem atomicInput_integrable (x : ι → Fin n → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (f : (Fin n → ℝ) → ℝ) :
    Integrable f (atomicInput x w hw hsum).toMeasure := by
  apply integrable_finsetSum_measure.mpr
  intro i _
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem atomicInput_integral (x : ι → Fin n → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (f : (Fin n → ℝ) → ℝ) :
    ∫ v, f v ∂(atomicInput x w hw hsum).toMeasure = ∑ i, w i * f (x i) := by
  change (∫ v, f v ∂(∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i))) = _
  rw [integral_finsetSum_measure (fun i _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  simp_rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw _), smul_eq_mul]

/-- A law carried by a finite list of distinct points is the atomic measure
with its original singleton masses on those points. -/
theorem atomicInput_eq_of_support_subset_range (μ : ProbabilityMeasure (Fin n → ℝ))
    (x : ι → Fin n → ℝ) (hx : Function.Injective x) (hcover : μ.toMeasure.support ⊆ Set.range x) :
    let w := fun i => (μ.toMeasure {x i}).toReal
    ∃ (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1), atomicInput x w hw hsum = μ := by
  classical
  let w : ι → ℝ := fun i => (μ.toMeasure {x i}).toReal
  have hw (i : ι) : 0 ≤ w i := ENNReal.toReal_nonneg
  have hsets : (⋃ i : ι, {x i}) = Set.range x := by ext; simp
  have hd : Pairwise (Disjoint on (fun i : ι => ({x i} : Set (Fin n → ℝ)))) := by
    intro i j hij
    exact disjoint_singleton.mpr (hx.ne hij)
  have hae : ∀ᵐ z ∂μ.toMeasure, z ∈ Set.range x :=
    Filter.mem_of_superset Measure.support_mem_ae hcover
  have hμ : μ.toMeasure = Measure.sum (fun i : ι => μ.toMeasure {x i} • Measure.dirac (x i)) := by
    calc
      μ.toMeasure = μ.toMeasure.restrict (Set.range x) := (Measure.restrict_eq_self_of_ae_mem hae).symm
      _ = Measure.sum (fun i : ι => μ.toMeasure.restrict {x i}) := by
        rw [← hsets, Measure.restrict_iUnion hd (fun i => measurableSet_singleton (x i))]
      _ = _ := by simp_rw [Measure.restrict_singleton]
  have hsumENN : ∑ i : ι, μ.toMeasure {x i} = 1 := by
    calc
      _ = Measure.sum (fun i : ι => μ.toMeasure {x i} • Measure.dirac (x i)) univ := by
        rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
        simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      _ = μ.toMeasure univ := congrArg (fun m : Measure (Fin n → ℝ) => m univ) hμ.symm
      _ = 1 := measure_univ
  have hsum : ∑ i : ι, w i = 1 := by
    apply ENNReal.ofReal_eq_one.mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i)]
    simpa only [w, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hsumENN
  refine ⟨hw, hsum, Subtype.ext ?_⟩
  change (∑ i : ι, ENNReal.ofReal (w i) • Measure.dirac (x i)) = μ.toMeasure
  calc
    _ = Measure.sum (fun i : ι => μ.toMeasure {x i} • Measure.dirac (x i)) := by
      rw [Measure.sum_fintype]
      simp only [w, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ = μ.toMeasure := hμ.symm

/-- Every finitely supported Borel input has a finite exact representation. -/
theorem atomicInput_eq_of_finite_support (μ : ProbabilityMeasure (Fin n → ℝ))
    (hfinite : μ.toMeasure.support.Finite) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → Fin n → ℝ) (w : ι → ℝ)
      (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1),
      (∀ i, x i ∈ μ.toMeasure.support) ∧ atomicInput x w hw hsum = μ := by
  classical
  let S := μ.toMeasure.support
  letI : Fintype S := hfinite.fintype
  let x : S → Fin n → ℝ := Subtype.val
  have hx : μ.toMeasure.support ⊆ Set.range x := fun t ht => ⟨⟨t, ht⟩, rfl⟩
  obtain ⟨hw, hsum, hEq⟩ := atomicInput_eq_of_support_subset_range μ x Subtype.val_injective hx
  exact ⟨S, inferInstance, x, _, hw, hsum, fun i => i.property, hEq⟩

theorem atomicInput_support_subset_range (x : ι → Fin n → ℝ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    (atomicInput x w hw hsum).toMeasure.support ⊆ Set.range x := by
  have hc : IsClosed (Set.range x) := (Set.finite_range x).isClosed
  apply Measure.support_subset_of_isClosed hc
  rw [mem_ae_iff]
  change (∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)) (Set.range x)ᶜ = 0
  rw [← Measure.sum_fintype, Measure.sum_apply _ hc.measurableSet.compl]
  have hdirac (i : ι) : Measure.dirac (x i) (Set.range x)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ hc.measurableSet.compl]
    simp
  simp [Measure.smul_apply, hdirac]

theorem atomicInput_output_of_moments (a₁ a₂ : Fin n → ℝ)
    (x : ι → Fin n → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    {P r : ℝ} (hMom : ∑ i, w i • reconstructionMoments a₁ a₂ (x i) = ![P, r, 0, 0])
    (y : Bool × Bool) :
    gaussianMimoOutputMass ![a₁, a₂] (atomicInput x w hw hsum) ![y.1, y.2] =
      (1 + r * outputSign y.1 * outputSign y.2) / 4 := by
  rw [gaussianMimoOutputMass, atomicInput_integral]
  simp_rw [gaussianMimoMass_twoRows]
  exact reconstructed_output_law a₁ a₂ x w hsum hMom y

/-- The reconstructed finite law is feasible and optimal when its points maximize
the dual payoff and its masses solve the exact printed moment equations. -/
theorem atomicInput_optimal_of_moments (a₁ a₂ : Fin n → ℝ) {P price : ℝ}
    (hP : 0 ≤ P) (hprice₀ : 0 ≤ price) (hprice : GaussianPowerSupergradient ![a₁, a₂] P price)
    {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ powerFeasible n P)
    (hCμ : gaussianMimoInformation ![a₁, a₂] μ = gaussianMimoCapacity ![a₁, a₂] P)
    (x : ι → Fin n → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hMom : ∑ i, w i • reconstructionMoments a₁ a₂ (x i) = ![P, twoOutputCorrelation a₁ a₂ μ, 0, 0])
    (hmax : ∀ i z, twoDualPayoff a₁ a₂ (logOdds (twoOutputCorrelation a₁ a₂ μ)) price z ≤
      twoDualPayoff a₁ a₂ (logOdds (twoOutputCorrelation a₁ a₂ μ)) price (x i)) :
    let ν := atomicInput x w hw hsum
    ν ∈ powerFeasible n P ∧
      gaussianMimoInformation ![a₁, a₂] ν = gaussianMimoCapacity ![a₁, a₂] P := by
  let ν := atomicInput x w hw hsum
  let b := logOdds (twoOutputCorrelation a₁ a₂ μ)
  let C := gaussianMimoCapacity ![a₁, a₂] P
  have hPow : ∑ i, w i * inputPower (x i) = P := by
    simpa only [reconstructionMoments, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      using congrFun hMom 0
  have hν : ν ∈ powerFeasible n P := by
    refine (powerFeasible_iff hP ν).mpr ⟨atomicInput_integrable x w hw hsum _, ?_⟩
    rw [atomicInput_integral, hPow]
  have hout (y : Fin 2 → Bool) :
      gaussianMimoOutputMass ![a₁, a₂] ν y = twoReferenceMass b (y 0, y 1) := by
    have hy : ![y 0, y 1] = y := (finTwoArrowEquiv Bool).left_inv y
    have hνy := atomicInput_output_of_moments a₁ a₂ x w hw hsum hMom (y 0, y 1)
    have hμy := twoOutput_eq_of_optimal a₁ a₂ hP hμ hCμ (y 0) (y 1)
    have he : gaussianMimoOutputMass ![a₁, a₂] ν ![y 0, y 1] =
        gaussianMimoOutputMass ![a₁, a₂] μ ![y 0, y 1] := hνy.trans hμy.symm
    calc
      _ = gaussianMimoOutputMass ![a₁, a₂] ν ![y 0, y 1] :=
        congrArg (gaussianMimoOutputMass ![a₁, a₂] ν) hy.symm
      _ = gaussianMimoOutputMass ![a₁, a₂] μ ![y 0, y 1] := he
      _ = _ := (twoReferenceMass_optimal a₁ a₂ hP hμ hCμ (y 0, y 1)).symm
  have hne : μ.toMeasure ≠ 0 := by
    intro he
    have hu : μ.toMeasure univ = 1 := measure_univ
    simp [he] at hu
  obtain ⟨y, hy⟩ := μ.toMeasure.nonempty_support hne
  have hopt := twoDualPayoff_optimal a₁ a₂ hP hprice₀ hprice hμ hCμ
  have hpoint (i : ι) : twoReferenceDivergence a₁ a₂ (x i) b = C - price * P + price * inputPower (x i) := by
    have h := le_antisymm (hopt.1 (x i)) ((hopt.2 y hy).symm.le.trans (hmax i y))
    change twoDualPayoff a₁ a₂ b price (x i) = C - price * P - log (cosh b) at h
    simp only [twoDualPayoff] at h
    rw [twoReferenceDivergence_eq]
    linarith only [h]
  have hInt : (∫ z, twoReferenceDivergence a₁ a₂ z b ∂ν.toMeasure) = C := by
    rw [atomicInput_integral]
    simp_rw [hpoint, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      show ∀ i : ι, w i * (price * inputPower (x i)) = price * (w i * inputPower (x i)) from
        fun _ => by ring, ← Finset.mul_sum, hPow, hsum]
    ring
  rw [twoReferenceDivergence_average] at hInt
  change gaussianMimoInformation ![a₁, a₂] ν + (∑ y, gaussianMimoOutputMass ![a₁, a₂] ν y *
    log (gaussianMimoOutputMass ![a₁, a₂] ν y / twoReferenceMass b (y 0, y 1))) = C at hInt
  refine ⟨hν, ?_⟩
  simp_rw [hout, div_self (twoReferenceMass_pos b _).ne', log_one, mul_zero, Finset.sum_const_zero,
    add_zero] at hInt
  exact hInt

private theorem atomicInput_output_expansion (a₁ a₂ : Fin n → ℝ)
    (x : ι → Fin n → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (y : Bool × Bool) :
    let z (j : Fin 4) := ∑ i, w i * reconstructionMoments a₁ a₂ (x i) j
    gaussianMimoOutputMass ![a₁, a₂] (atomicInput x w hw hsum) ![y.1, y.2] =
      (1 + outputSign y.1 * z 2 + outputSign y.2 * z 3 + outputSign y.1 * outputSign y.2 * z 1) / 4 := by
  let z (j : Fin 4) := ∑ i, w i * reconstructionMoments a₁ a₂ (x i) j
  let s₁ := outputSign y.1
  let s₂ := outputSign y.2
  rw [gaussianMimoOutputMass, atomicInput_integral]
  simp_rw [gaussianMimoMass_twoRows, twoRowKernel_eq_moments]
  change (∑ i, w i * ((1 + s₁ * reconstructionMoments a₁ a₂ (x i) 2 +
      s₂ * reconstructionMoments a₁ a₂ (x i) 3 + s₁ * s₂ * reconstructionMoments a₁ a₂ (x i) 1) / 4)) =
    (1 + s₁ * z 2 + s₂ * z 3 + s₁ * s₂ * z 1) / 4
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  have he (i : ι) : w i * (1 + s₁ * reconstructionMoments a₁ a₂ (x i) 2 +
      s₂ * reconstructionMoments a₁ a₂ (x i) 3 + s₁ * s₂ * reconstructionMoments a₁ a₂ (x i) 1) =
    w i + s₁ * (w i * reconstructionMoments a₁ a₂ (x i) 2) +
      s₂ * (w i * reconstructionMoments a₁ a₂ (x i) 3) +
      s₁ * s₂ * (w i * reconstructionMoments a₁ a₂ (x i) 1) := by ring
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum, hsum] <;> rfl

/-- An optimal finite law satisfies the printed power, correlation and
one-sign mean equations. -/
theorem atomicInput_moments_of_optimal (a₁ a₂ : Fin n → ℝ) {P price : ℝ}
    (hP : 0 ≤ P) (hprice₀ : 0 < price) (hprice : GaussianPowerSupergradient ![a₁, a₂] P price)
    {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ powerFeasible n P)
    (hCμ : gaussianMimoInformation ![a₁, a₂] μ = gaussianMimoCapacity ![a₁, a₂] P)
    (x : ι → Fin n → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hν : atomicInput x w hw hsum ∈ powerFeasible n P)
    (hCν : gaussianMimoInformation ![a₁, a₂] (atomicInput x w hw hsum) = gaussianMimoCapacity ![a₁, a₂] P) :
    ∑ i, w i • reconstructionMoments a₁ a₂ (x i) = ![P, twoOutputCorrelation a₁ a₂ μ, 0, 0] := by
  let z (j : Fin 4) := ∑ i, w i * reconstructionMoments a₁ a₂ (x i) j
  let r := twoOutputCorrelation a₁ a₂ μ
  have hfull := (gaussianMimo_penalized_optimal ![a₁, a₂] hP hprice₀.le hprice hν hCν).1
  have hPz : z 0 = P := by
    have h := (sub_eq_zero.mp ((mul_eq_zero.mp hfull).resolve_left hprice₀.ne')).symm
    rw [atomicInput_integral] at h
    exact h
  have hout := gaussianMimoOutput_unique ![a₁, a₂] hP hν hμ hCν hCμ
  have he (y : Bool × Bool) :
      (1 + outputSign y.1 * z 2 + outputSign y.2 * z 3 + outputSign y.1 * outputSign y.2 * z 1) / 4 =
        (1 + r * outputSign y.1 * outputSign y.2) / 4 := by
    have h := atomicInput_output_expansion a₁ a₂ x w hw hsum y
    rw [hout] at h
    exact h.symm.trans (twoOutput_eq_of_optimal a₁ a₂ hP hμ hCμ y.1 y.2)
  have h₀₀ := he (false, false)
  have h₀₁ := he (false, true)
  have h₁₀ := he (true, false)
  have h₁₁ := he (true, true)
  norm_num [outputSign] at h₀₀ h₀₁ h₁₀ h₁₁
  have h1 : z 1 = r := by linarith only [h₀₀, h₀₁, h₁₀, h₁₁]
  have h2 : z 2 = 0 := by linarith only [h₀₀, h₀₁, h₁₀, h₁₁]
  have h3 : z 3 = 0 := by linarith only [h₀₀, h₀₁, h₁₀, h₁₁]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change z j = (![P, r, 0, 0] : Fin 4 → ℝ) j
  fin_cases j
  · exact hPz
  · exact h1
  · exact h2
  · exact h3

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``atomicInput_integrable, ``atomicInput_integral, ``atomicInput_eq_of_support_subset_range,
      ``atomicInput_eq_of_finite_support,
      ``atomicInput_support_subset_range, ``atomicInput_output_of_moments, ``atomicInput_optimal_of_moments,
      ``atomicInput_moments_of_optimal] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

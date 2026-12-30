import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.CitedInputs
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Prod

/-! The first-moment argument for random spherical cap coverings. -/

open MeasureTheory Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.AwgnFourthOrderConeConverse

private lemma innerProd_comm_finite {n : ℕ} (x y : Fin n → ℝ) :
    innerProd x y = innerProd y x := by
  unfold innerProd
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma sphere_unit_compl_null (sph : SphericalDisintegrationInput) {n : ℕ} (hn : 1 ≤ n) :
    unifSphere n {x | ¬ OnUnitSphere x} = 0 := by
  exact ae_iff.mp (sph.unifSphere_ae_unit n hn)

private lemma sphere_unit_measurable (n : ℕ) :
    MeasurableSet {x : Fin n → ℝ | OnUnitSphere x} :=
  (isClosed_eq (by unfold sqNorm; fun_prop) continuous_const).measurableSet

/-- Almost every catalogue drawn from the product spherical law consists of unit vectors. -/
lemma sphere_catalogue_unit_compl_null (sph : SphericalDisintegrationInput) {n m : ℕ}
    (hn : 1 ≤ n) :
    Measure.pi (fun _ : Fin m => unifSphere n) {x | ¬ ∀ i, OnUnitSphere (x i)} = 0 := by
  letI : IsProbabilityMeasure (unifSphere n) := sph.unifSphere_prob n hn
  let A : Set (Fin n → ℝ) := {x | OnUnitSphere x}
  have hA : unifSphere n A = 1 := by
    rw [measure_of_measure_compl_eq_zero (sphere_unit_compl_null sph hn), measure_univ]
  let U : Set (Fin m → Fin n → ℝ) := Set.pi univ (fun _ => A)
  have hU : MeasurableSet U := MeasurableSet.pi (Set.to_countable _) fun _ _ => sphere_unit_measurable n
  have hμU : Measure.pi (fun _ : Fin m => unifSphere n) U = 1 := by
    simp only [U, Measure.pi_pi, hA, Finset.prod_const_one]
  rw [show {x : Fin m → Fin n → ℝ | ¬ ∀ i, OnUnitSphere (x i)} = Uᶜ by
    ext x
    simp [U, A]]
  rw [measure_compl hU (measure_ne_top _ _), measure_univ, hμU, tsub_self]

/-- Independent uniform cap centres have mean uncovered fraction
`(1 - v_n n c)^m`. A deterministic choice attains at most that mean. -/
theorem exists_random_covering_proved (sph : SphericalDisintegrationInput) {n m : ℕ}
    (hn : 4 ≤ n) (c : ℝ) :
    ∃ x : Fin m → Fin n → ℝ, (∀ i, OnUnitSphere (x i)) ∧
      uncoveredFrac x c ≤ (1 - v_n n c) ^ m := by
  classical
  let X := Fin n → ℝ
  let ν := unifSphere n
  let μ := Measure.pi (fun _ : Fin m => unifSphere n)
  have hn1 : 1 ≤ n := by omega
  letI : IsProbabilityMeasure ν := sph.unifSphere_prob n hn1
  letI : IsProbabilityMeasure (unifSphere n) := sph.unifSphere_prob n hn1
  letI : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  let A : ((Fin m → X) × X) → Prop := fun z => ∀ i : Fin m, innerProd (z.1 i) z.2 < c
  let F : (Fin m → X) → X → ℝ := fun x θ => ({z | A z} : Set ((Fin m → X) × X)).indicator 1 (x, θ)
  have hA : MeasurableSet {z | A z} := by
    rw [show {z | A z} = ⋂ i : Fin m, {z | innerProd (z.1 i) z.2 < c} by
      ext z
      simp [A]]
    apply MeasurableSet.iInter
    intro i
    exact (isOpen_lt (by unfold innerProd; fun_prop) continuous_const).measurableSet
  have hF : Integrable (Function.uncurry F) (μ.prod ν) := (integrable_const 1).indicator hA
  have hx_section (x : Fin m → X) :
      (∫ θ, F x θ ∂ν) = uncoveredFrac x c := by
    have hs : MeasurableSet {θ : X | ∀ i : Fin m, innerProd (x i) θ < c} := by
      rw [show {θ : X | ∀ i : Fin m, innerProd (x i) θ < c} =
          ⋂ i : Fin m, {θ : X | innerProd (x i) θ < c} by
        ext θ
        simp]
      apply MeasurableSet.iInter
      intro i
      exact (isOpen_lt (by unfold innerProd; fun_prop) continuous_const).measurableSet
    unfold uncoveredFrac
    rw [← integral_indicator_one hs]
    rfl
  have hθ_section (θ : X) (hθ : OnUnitSphere θ) :
      (∫ x, F x θ ∂μ) = (1 - v_n n c) ^ m := by
    let B : Set X := {y | innerProd θ y < c}
    let C : Set X := {y | c ≤ innerProd θ y}
    have hB : B = Cᶜ := by
      ext y
      simp [B, C]
    have hC : MeasurableSet C :=
      (isClosed_le continuous_const (by unfold innerProd; fun_prop)).measurableSet
    have hνB : ν.real B = 1 - v_n n c := by
      rw [hB, measureReal_compl hC, probReal_univ]
      exact congrArg (fun z => 1 - z) (sph.cap_measure hn θ hθ c)
    let D : Set (Fin m → X) := Set.pi univ (fun _ => B)
    have hD : MeasurableSet D :=
      MeasurableSet.pi (Set.to_countable _) fun _ _ => hB.symm ▸ hC.compl
    have hEq : (fun x => F x θ) = D.indicator 1 := by
      funext x
      simp only [F, Set.indicator_apply, mem_ofPred_eq, A, D, Set.mem_pi, Set.mem_univ,
        true_implies, B, innerProd_comm_finite, Pi.one_apply]
    rw [hEq, integral_indicator_one hD]
    simp only [measureReal_def, D, μ, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ENNReal.toReal_pow]
    exact congrArg (fun z => z ^ m) hνB
  have hIntegrable : Integrable (fun x => uncoveredFrac x c) μ := by
    exact hF.integral_prod_left.congr (Filter.Eventually.of_forall hx_section)
  have hMean : (∫ x, uncoveredFrac x c ∂μ) = (1 - v_n n c) ^ m := by
    simp_rw [← hx_section]
    rw [integral_integral_swap hF]
    calc
      _ = ∫ _ : X, (1 - v_n n c) ^ m ∂ν :=
        integral_congr_ae ((sph.unifSphere_ae_unit n hn1).mono hθ_section)
      _ = _ := by rw [integral_const, probReal_univ, one_smul]
  obtain ⟨x, hx, hle⟩ := exists_notMem_null_le_integral hIntegrable
    (sphere_catalogue_unit_compl_null sph (m := m) hn1)
  exact ⟨x, by simpa only [mem_ofPred_eq, not_not] using hx, hMean ▸ hle⟩

run_cmd do
  let result := ``exists_random_covering_proved
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.AwgnFourthOrderConeConverse

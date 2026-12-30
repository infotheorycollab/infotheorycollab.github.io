import InfoTheory.External.AnalyticEstimates.EvenAnalyticRadial
import InfoTheory.External.AnalyticEstimates.EvenFiniteProduct
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.LowSnrAntipodalTrial

/-! Jointly analytic squared-radius coordinates for antipodal sign probabilities. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Filter
open scoped Topology
open InfoTheory.External.AnalyticEstimates
  (analyticAt_odd_exists_eventually_eq_mul_sq even_finiteProduct_eq_sum_sq)

variable {n r : ℕ}

private theorem gaussianPlus_eq_signMean (t : ℝ) :
    gaussianPlus t = gaussianSignMean t / 2 + 1 / 2 := by
  unfold gaussianSignMean
  ring

private noncomputable def radialGaussianFactor (m : ℝ → ℝ)
    (H : Fin r → Fin n → ℝ) (y : Fin r → Bool) (p : ℝ × (Fin n → ℝ)) (i : Fin r) : ℝ :=
  outputSign (y i) * rowReadout (H i) p.2 * m (p.1 * (rowReadout (H i) p.2) ^ 2) / 2

private theorem analyticAt_radialGaussianFactor {m : ℝ → ℝ} (hm : AnalyticAt ℝ m 0)
    (H : Fin r → Fin n → ℝ) (y : Fin r → Bool) (u : Fin n → ℝ) (i : Fin r) :
    AnalyticAt ℝ (fun p => radialGaussianFactor m H y p i) (0, u) := by
  let ℓ := fun p : ℝ × (Fin n → ℝ) => rowReadout (H i) p.2
  have hℓ : AnalyticAt ℝ ℓ (0, u) := by
    unfold ℓ rowReadout
    apply Finset.analyticAt_fun_sum
    intro j _
    let eval : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have heval : AnalyticAt ℝ (fun p : ℝ × (Fin n → ℝ) => p.2 j) (0, u) :=
      (eval.comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))).analyticAt (0, u)
    exact analyticAt_const.fun_mul heval
  have harg : AnalyticAt ℝ (fun p => p.1 * ℓ p ^ 2) (0, u) := analyticAt_fst.mul (hℓ.pow 2)
  have hma : AnalyticAt ℝ (fun p => m (p.1 * ℓ p ^ 2)) (0, u) := by
    apply AnalyticAt.comp _ harg
    simpa using hm
  exact ((analyticAt_const.fun_mul hℓ).fun_mul hma).div_const

private noncomputable def radialGaussianMass (m : ℝ → ℝ)
    (H : Fin r → Fin n → ℝ) (y : Fin r → Bool) (p : ℝ × (Fin n → ℝ)) : ℝ :=
  ∑ a ∈ (Finset.univ : Finset (Fin r)).powerset, if a.card % 2 = 0 then
    p.1 ^ (a.card / 2) * (∏ i ∈ a, radialGaussianFactor m H y p i) *
      ∏ _i ∈ Finset.univ \ a, (1 / 2 : ℝ) else 0

private theorem analyticAt_radialGaussianMass {m : ℝ → ℝ} (hm : AnalyticAt ℝ m 0)
    (H : Fin r → Fin n → ℝ) (y : Fin r → Bool) (u : Fin n → ℝ) :
    AnalyticAt ℝ (radialGaussianMass m H y) (0, u) := by
  unfold radialGaussianMass
  apply Finset.analyticAt_fun_sum
  intro a _
  by_cases ha : a.card % 2 = 0
  · simp only [ite_eq_left ha]
    exact ((analyticAt_fst.pow _).fun_mul (Finset.analyticAt_fun_prod a
      (fun i _ => analyticAt_radialGaussianFactor hm H y u i))).fun_mul analyticAt_const
  · simp only [ite_eq_right ha]
    exact analyticAt_const

private theorem gaussianMimoMass_eq_radial_product (m : ℝ → ℝ)
    (H : Fin r → Fin n → ℝ) (y : Fin r → Bool) (t : ℝ) (u : Fin n → ℝ)
    (h : ∀ i, gaussianSignMean (t * rowReadout (H i) u) =
      (t * rowReadout (H i) u) * m ((t * rowReadout (H i) u) ^ 2)) :
    gaussianMimoMass H (t • u) y =
      ∏ i, (t * radialGaussianFactor m H y (t ^ 2, u) i + 1 / 2) := by
  simp only [gaussianMimoMass, rowReadout_smul]
  apply Finset.prod_congr rfl
  intro i _
  cases hy : y i
  · simp only [hy, Bool.false_eq_true, ite_false, gaussianPlus_eq_signMean, gaussianSignMean_odd,
      h, mul_pow, radialGaussianFactor, outputSign]
    ring
  · simp only [hy, ite_true, gaussianPlus_eq_signMean, h, mul_pow, radialGaussianFactor, outputSign]
    ring

/-- In a neighborhood of each radius-zero direction, the antipodal output mass depends
jointly analytically on the squared radius and direction. -/
theorem gaussianMimoOutputMass_antipodal_joint_analytic (H : Fin r → Fin n → ℝ)
    (y : Fin r → Bool) :
    ∃ W : ℝ × (Fin n → ℝ) → ℝ, ∀ u : Fin n → ℝ, AnalyticAt ℝ W (0, u) ∧
      ∀ᶠ p : ℝ × (Fin n → ℝ) in 𝓝 (0, u),
        gaussianMimoOutputMass H (gaussianAntipodalInput (p.1 • p.2)) y = W (p.1 ^ 2, p.2) := by
  obtain ⟨m, hm, heq⟩ := analyticAt_odd_exists_eventually_eq_mul_sq
    (analyticAt_gaussianSignMean 0) gaussianSignMean_odd
  refine ⟨radialGaussianMass m H y, fun u => ⟨analyticAt_radialGaussianMass hm H y u, ?_⟩⟩
  have heach (i : Fin r) :
      ∀ᶠ p : ℝ × (Fin n → ℝ) in 𝓝 (0, u),
        gaussianSignMean (p.1 * rowReadout (H i) p.2) =
          (p.1 * rowReadout (H i) p.2) * m ((p.1 * rowReadout (H i) p.2) ^ 2) := by
    have hc : Continuous (fun p : ℝ × (Fin n → ℝ) => p.1 * rowReadout (H i) p.2) := by
      unfold rowReadout
      fun_prop
    have hl : Tendsto (fun p : ℝ × (Fin n → ℝ) => p.1 * rowReadout (H i) p.2) (𝓝 (0, u)) (𝓝 0) := by
      have ht := (hc.continuousAt (x := (0, u))).tendsto
      simpa only [zero_mul] using ht
    exact hl.eventually heq
  filter_upwards [eventually_all.mpr heach] with p hp
  have hneg (i : Fin r) : gaussianSignMean ((-p.1) * rowReadout (H i) p.2) =
      ((-p.1) * rowReadout (H i) p.2) * m (((-p.1) * rowReadout (H i) p.2) ^ 2) := by
    rw [neg_mul, gaussianSignMean_odd, hp i, neg_sq, neg_mul]
  rw [gaussianMimoOutputMass_antipodal, ← neg_smul, gaussianMimoMass_eq_radial_product m H y p.1 p.2 hp,
    gaussianMimoMass_eq_radial_product m H y (-p.1) p.2 hneg, neg_sq]
  exact even_finiteProduct_eq_sum_sq Finset.univ (fun _ => 1 / 2)
    (fun i => radialGaussianFactor m H y (p.1 ^ 2, p.2) i) p.1

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  let result := ``gaussianMimoOutputMass_antipodal_joint_analytic
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

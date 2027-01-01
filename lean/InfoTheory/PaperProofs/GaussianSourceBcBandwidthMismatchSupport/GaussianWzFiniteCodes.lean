import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianWzGridMoments
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianWzGridExpectations
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianQuantizedCodeConverse

/-! Finite Wyner--Ziv block codes for the quantized Gaussian source and side observation. -/

noncomputable section

open MeasureTheory ProbabilityTheory InfoTheory.Bridge Real
open InfoTheory.PaperProofs.CascadeRateDistortion
open scoped NNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

def gaussianWzFinitePairMap (j : ℕ) (z : ℝ × ℝ) :
    GaussianWzGridAlphabet j × GaussianWzGridAlphabet j :=
  (gaussianWzGridQuantize j z.1, gaussianWzGridQuantize j (z.1 + z.2))

theorem gaussianWzFinitePairMap_measurable (j : ℕ) : Measurable (gaussianWzFinitePairMap j) :=
  ((gaussianWzGridQuantize_measurable j).comp measurable_fst).prodMk
    ((gaussianWzGridQuantize_measurable j).comp (measurable_fst.add measurable_snd))

def gaussianWzFiniteSource (N : ℝ≥0) (j : ℕ) :
    ProbDist (GaussianWzGridAlphabet j × GaussianWzGridAlphabet j) :=
  gaussianWzMeasuredPrior ((gaussianReal 0 1).prod (gaussianReal 0 N))
    (gaussianWzFinitePairMap j) (gaussianWzFinitePairMap_measurable j)

def gaussianWzFiniteReconstruction (N τ : ℝ≥0) (j l : ℕ)
    (zy : GaussianWzGridAlphabet l × GaussianWzGridAlphabet j) : ℝ :=
  (1 - gaussianWzTestScale N τ) * gaussianWzSideScale N * gaussianWzGridValue j zy.2 +
    gaussianWzTestScale N τ * gaussianWzGridValue l zy.1

/-- The finite source has long block codes at the chosen rate when there
is slack above the innovation rate. Each code's finite distortion is
controlled by the Gaussian test-channel error and the specified grid
and coding tolerances. -/
theorem gaussianWz_exists_finite_codes (N τ : ℝ≥0) (hτ : 0 < τ)
    {η ε rate : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (hRate : (1 / 2 : ℝ) * log2 (1 + (sqrt (gaussianWzInnovation N : ℝ) + η) ^ 2 / (τ : ℝ)) < rate) :
    let μ := gaussianWzScalarLaw N τ
    let d := gaussianWzInnovation N
    ∃ j l N₀ : ℕ,
      cascadeRms μ (fun z => gaussianWzSource z - gaussianWzGridValue j
        (gaussianWzGridQuantize j (gaussianWzSource z))) ≤ η ∧
      ∀ n ≥ N₀,
        let M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * rate)))
        let X := GaussianWzGridAlphabet j
        let H := GaussianWzGridAlphabet l × X
        let P := gaussianWzFiniteSource N j
        let cost := cascadeRealSquaredDistortion (gaussianWzGridValue j) (gaussianWzFiniteReconstruction N τ j l)
        ∃ (enc : (Fin n → X) → Fin M) (dec : Fin M → (Fin n → X) → Fin n → H),
          ∑ xy : Fin n → X × X, (iidDist P n).pmf xy * blockDist cost
            (fun i => (xy i).1) (dec (enc (fun i => (xy i).1)) (fun i => (xy i).2)) ≤
            (sqrt ((d : ℝ) * (τ : ℝ) / ((d : ℝ) + (τ : ℝ))) + η)^2 + ε := by
  intro μ d
  let a := gaussianWzSideScale N
  let b := gaussianWzTestScale N τ
  obtain ⟨j, l, hSrc, hMom, hDist⟩ := gaussianWzGrid_exists_moment_bounds N τ hτ hη
  let P := gaussianWzFiniteSource N j
  let Q := gaussianWzFinitePairMap j
  let f := gaussianWzGridValue j
  let g := gaussianWzFiniteReconstruction N τ j l
  let W (x : GaussianWzGridAlphabet j) :=
    cascadeGaussianQuantizedOutput (gaussianWzGridQuantize l) (gaussianWzGridQuantize_measurable l) (f x) τ
  let J := (gaussianReal 0 1).prod (gaussianReal 0 N)
  let cost := cascadeRealSquaredDistortion f g
  have hQ := gaussianWzFinitePairMap_measurable j
  have hFst : MeasurePreserving (Prod.fst : ((ℝ × ℝ) × ℝ) → ℝ × ℝ) μ J := measurePreserving_fst
  have hM : ∑ xy, P.pmf xy * (f xy.1 - a * f xy.2)^2 ≤ (sqrt (d : ℝ) + η)^2 := by
    let C (z : ℝ × ℝ) := (f (Q z).1 - a * f (Q z).2)^2
    have hE : (∫ z, C z ∂J) = ∑ xy, P.pmf xy * (f xy.1 - a * f xy.2)^2 :=
      gaussianWzMeasuredPrior_integral J Q hQ (fun xy => (f xy.1 - a * f xy.2)^2)
    have hFinite : Measurable (fun xy : GaussianWzGridAlphabet j × GaussianWzGridAlphabet j =>
        (f xy.1 - a * f xy.2)^2) := measurable_of_finite _
    have hC : Measurable C := hFinite.comp hQ
    have hLift := integral_map (μ := μ) hFst.measurable.aemeasurable hC.aestronglyMeasurable
    rw [hFst.map_eq] at hLift
    exact hE.symm.le.trans (hLift.le.trans hMom)
  have hD : ∑ x, ∑ y, ∑ u, P.pmf (x, y) * (W x).pmf u * cost.dist x (u, y) ≤
      (sqrt ((d : ℝ) * (τ : ℝ) / ((d : ℝ) + (τ : ℝ))) + η)^2 := by
    have hE :
        (∫ z : (ℝ × ℝ) × ℝ, cost.dist (Q z.1).1
          (gaussianWzGridQuantize l (f (Q z.1).1 + z.2), (Q z.1).2) ∂μ) =
        ∑ x, ∑ y, ∑ u, P.pmf (x, y) * (W x).pmf u * cost.dist x (u, y) :=
      gaussianWzMeasuredPrior_quantized_gaussian_expectation J Q hQ f
        (gaussianWzGridQuantize l) (gaussianWzGridQuantize_measurable l) τ
        (fun z => cost.dist z.1 (z.2.1, z.2.2))
    exact hE.symm.le.trans hDist
  obtain ⟨N₀, hCode⟩ := finite_wynerZiv_of_quantized_gaussian (by omega)
    P cost f (fun y => a * f y) (gaussianWzGridQuantize l) (gaussianWzGridQuantize_measurable l)
    hτ (fun u y => (u, y)) (sq_nonneg _) hε hRate hM
  refine ⟨j, l, N₀, hSrc, fun n hn => ?_⟩
  obtain ⟨enc, dec, h⟩ := hCode n hn
  exact ⟨enc, dec, h.trans (add_le_add_left hD _)⟩

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.DualMultiplierFailure
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateIndependent
import Lean.Util.CollectAxioms

/-! The low-rate parameter assembly for the two-sided dual multiplier code. -/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

universe v

/-- With the actual low-rate rounded parameters, a second one-point code on
each sufficiently large tower level supplies the two-sided multiplier law.
The statement includes the exact binary seed, its fixed-parameter rate limit,
and the dimension of the encoded binary image for every nonzero multiplier. -/
theorem lowRate_dual_tower
    {p c : ℝ} (hp : 0 < p) (hc : Real.sqrt (2 / Real.log 2) < c)
    (hD : 3 ≤ p * (1 - Real.sqrt (2 / Real.log 2) / c)) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ {x : ℝ}, 0 < x → x ≤ x₀ →
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      let u := x ^ 2 / ((k : ℝ) / (m : ℝ))
      ∀ (F : Type v) [Field F] [Fintype F] [DecidableEq F]
        (iso : F ≃+ (Fin k → ZMod 2)) (tower : AbstractAGTower F),
        ∃ (b : ℝ) (s : ℚ) (G : Matrix (Fin k) (Fin m) (ZMod 2)),
          0 < b ∧ b < 1 / 2 ∧ 0 < (s : ℝ) ∧ (s : ℝ) ≤ b ∧ b ≤ (s : ℝ) + x ^ 4 ∧
          let δ := (1 - b) / 2
          let bPlus := (s : ℝ) + x ^ 4
          let γ := (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹
          let τ := thetaUpper (s : ℝ) * (bPlus * (m : ℝ) / 2 + (u + γ) * (m : ℝ) / 2)
          let t := fun i => twoSidedMomentOrder (tower.n i) m
            (⌊u * (tower.n i : ℝ)⌋₊ + tower.g i - 1) (s : ℝ) bPlus
          RGV δ = x ^ 2 + x ^ 4 ∧ Function.Injective (innerEncode G) ∧
          (∀ a : Fin k → ZMod 2, a ≠ 0 →
            (m : ℝ) * (1 / 2 - Real.sqrt ((k : ℝ) / (m : ℝ))) ≤ (hammingWt (innerEncode G a) : ℝ)) ∧
          Tendsto (fun i => ((k * (t i + tower.g i) : ℕ) : ℝ) / ((m * tower.n i : ℕ) : ℝ))
            atTop (𝓝 (((k : ℝ) / m) * (τ + γ))) ∧
          ∀ᶠ i in atTop,
            let n := tower.n i
            let g := tower.g i
            let K := ⌊u * (n : ℝ)⌋₊
            let tMax := t i
            ∃ (Cout : AbstractAGCode F n K g) (Cmult : AbstractAGCode F n (tMax + g) g)
              (hDual : tMax ≤ tMax + g - g),
              Even tMax ∧ (K + g - 1) + (tMax + 2 * g - 1) < n ∧
              dualMultiplierFailureFraction iso G Cout Cmult hDual δ ≤
                (2 : ℝ) ^ (-(x ^ 4 / 2 * ((n : ℝ) * (m : ℝ)))) ∧
              (∀ seed : (Fin (tMax + g) × Fin k) → ZMod 2,
                (agCode_tWiseIndep Cmult hDual).pmf (agCode_binarySeedEquiv iso Cmult seed).1 =
                  ((2 : ℝ) ^ (k * (tMax + g)))⁻¹) ∧
              ∀ α : Fin n → F, α ∈ Cmult.code → α ≠ 0 →
                n - hammingWt α ≤ tMax + 2 * g - 1 ∧
                Function.Injective (scaledEncoder iso G Cout α) ∧
                Module.finrank (ZMod 2) (scaledConcatenatedCode iso G Cout α) = k * K := by
  obtain ⟨x₀, hx₀, hParams⟩ := lowRate_exists_failureParameters.{v} hp hc hD
  refine ⟨x₀, hx₀, ?_⟩
  intro x hx0 hx k m u F _ _ _ iso tower
  obtain ⟨b, s, G, _, hm, hb0, hb1, hs0, hsb, hbs, _, hRate, hInj, hWeight, hu0, hu1,
    hγu, hPole, _, hSum, _, hZ, hContract, hMargin⟩ := hParams hx0 hx F iso
  let δ := (1 - b) / 2
  let bPlus := (s : ℝ) + x ^ 4
  have hbδ : 1 - 2 * δ = b := by dsimp only [δ]; ring
  have hbPlus : 1 - 2 * δ ≤ bPlus := by rw [hbδ]; exact hbs
  have hbPlus0 : 0 ≤ bPlus := hb0.le.trans hbs
  have hs1 : (s : ℝ) < 1 := (hsb.trans hb1.le).trans_lt (by norm_num)
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith only [hb1]
  have hδ1 : δ < 1 / 2 := by dsimp only [δ]; linarith only [hb0]
  have hPoleδ : u + (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹ < (1 - 2 * δ) / 2 := by
    rw [hbδ]
    exact hPole
  have hQ : (0 : ℝ) < Fintype.card F := by exact_mod_cast (Fintype.card_pos (α := F))
  have hZlt : ZVal G (s : ℝ) < 1 := hZ.trans_le (sub_le_self _ (inv_nonneg.mpr hQ.le))
  have hθ : 0 ≤ thetaUpper (s : ℝ) :=
    ((mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs0.le).trans (thetaParam_bounds hs0 hs1).1).trans
      (thetaParam_bounds hs0 hs1).2
  have hOrder := multiplierOrder_div_tendsto m hθ hbPlus0 tower.n_tendsto
    (agTower_poleDegree_tendsto tower hu0)
  have hSeed := multiplierSeedRate_tendsto k m hOrder tower.g_ratio
  have hFailure := agTower_dualMultiplierFailure_exponent hm tower iso G hs0 hs1 hδ0 hδ1 hu0 hu1
    hbPlus hZlt hγu hPoleδ hSum hContract hMargin
  have hCodes := agTower_eventually_multiplier_codes tower hm hu0 hδ1 hs0 hs1
    hbPlus hγu hPoleδ hSum
  refine ⟨b, s, G, hb0, hb1, hs0, hsb, hbs, hRate, hInj, hWeight, hSeed, ?_⟩
  filter_upwards [hFailure, hCodes] with i hi hc_i
  obtain ⟨Cout, Cmult, hDual, hBad⟩ := hi
  obtain ⟨_, _, _, htEven, hDegrees, _⟩ := hc_i
  refine ⟨Cout, Cmult, hDual, htEven, hDegrees, hBad, agCode_binarySeed_probability iso Cmult hDual, ?_⟩
  intro α hα hα0
  have hDist := Cmult.primal_dist α hα hα0
  have hWtLe := hammingWt_le α
  have hZeros : tower.n i - hammingWt α ≤
      twoSidedMomentOrder (tower.n i) m (⌊u * (tower.n i : ℝ)⌋₊ + tower.g i - 1) s bPlus +
        2 * tower.g i - 1 := by
    have h1 : tower.n i - (twoSidedMomentOrder (tower.n i) m (⌊u * (tower.n i : ℝ)⌋₊ + tower.g i - 1) s bPlus +
        tower.g i + tower.g i - 1) ≤ hammingWt α := hDist
    omega
  have hStrict : tower.n i - hammingWt α < tower.n i - (⌊u * (tower.n i : ℝ)⌋₊ + tower.g i - 1) := by
    have h2 : (⌊u * (tower.n i : ℝ)⌋₊ + tower.g i - 1) +
        (twoSidedMomentOrder (tower.n i) m (⌊u * (tower.n i : ℝ)⌋₊ + tower.g i - 1) s bPlus +
          2 * tower.g i - 1) < tower.n i := hDegrees
    omega
  have hEnc := scaledEncoder_injective iso G Cout α hInj hStrict
  exact ⟨hZeros, hEnc, scaledConcatenatedCode_finrank iso G Cout α hEnc⟩

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  let axioms ← collectAxioms ``lowRate_dual_tower
  unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected axioms for lowRate_dual_tower: {axioms}"

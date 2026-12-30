import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateJoint
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateOperationalRadius
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.SeedSampling

/-! Simultaneous construction and GMD recovery for the three multiplier ensembles. -/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

universe v

/-- For the printed rounded parameters, the expected cost of sampling the
independent nonzero multipliers is at most `2cxN` fair bits. -/
theorem lowRate_expected_sampling_bits_le {p c x : ℝ}
    (hp : 0 < p) (hc : 0 < c) (hx0 : 0 < x) (hx1 : x < 1) (n : ℕ) :
    let k := lowRateDimension p x
    let m := lowRateLength c x k
    (n : ℝ) * k * (∑' j : ℕ, (((2 ^ k : ℕ) : ℝ)⁻¹) ^ j) ≤
      2 * c * x * ((m * n : ℕ) : ℝ) := by
  intro k m
  have hk : 0 < k := (lowRate_block_parameters_pos hp hc hx0 hx1).1
  have hQ : 2 ≤ (2 : ℕ) ^ k := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.succ_le_of_lt hk)
  have hLength : (k : ℝ) / (c * x) ≤ m := Nat.le_ceil _
  have hBits : (k : ℝ) ≤ (m : ℝ) * (c * x) := (div_le_iff₀ (mul_pos hc hx0)).mp hLength
  calc
    _ ≤ 2 * (n : ℝ) * k := rejectionSampling_expected_bits_le hQ k n
    _ ≤ 2 * (n : ℝ) * ((m : ℝ) * (c * x)) :=
      mul_le_mul_of_nonneg_left hBits (by positivity)
    _ = _ := by push_cast; ring

/-- The one inner matrix and outer code used in the failure bounds also admit
the quarter-length GMD decoding guarantee. -/
theorem lowRate_construction_with_decoding {p c : ℝ} (hp : 0 < p)
    (hc : Real.sqrt (2 / Real.log 2) < c)
    (hD : 3 ≤ p * (1 - Real.sqrt (2 / Real.log 2) / c)) :
    ∃ x₀ C₀ : ℝ, 0 < x₀ ∧ 0 < C₀ ∧ ∀ xq : ℚ,
      let x := (xq : ℝ)
      0 < x → x ≤ x₀ →
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      let r := (k : ℝ) / (m : ℝ)
      let u := x ^ 2 / r
      let inner := (m : ℝ) * (1 / 2 - Real.sqrt r)
      let radius := 1 / 4 - C₀ * Real.sqrt x
      ∀ (F : Type v) [Field F] [Fintype F] [DecidableEq F]
        (iso : F ≃+ (Fin k → ZMod 2)) (tower : AbstractAGTower F),
        ∃ (b : ℝ) (s : ℚ),
          let G := lowRateGreedyMatrix k m s
          let δ := (1 - b) / 2
          s = lowRateAlgorithmTilt xq ∧ 0 < (s : ℝ) ∧ (s : ℝ) ≤ b ∧ b ≤ (s : ℝ) + x ^ 4 ∧ RGV δ = x ^ 2 + x ^ 4 ∧
          Function.Injective (innerEncode G) ∧
          (∀ a : Fin k → ZMod 2, a ≠ 0 → inner ≤ hammingWt (innerEncode G a)) ∧
          Tendsto (fun i => r * ((⌊u * (tower.n i : ℝ)⌋₊ : ℝ) / tower.n i)) atTop (𝓝 (x ^ 2)) ∧
          ∀ᶠ i in atTop,
            let n := tower.n i
            let g := tower.g i
            let K := ⌊u * (n : ℝ)⌋₊
            let tL := rationalMomentOrder n m 0 s (s + xq ^ 4)
            let tB := rationalMomentOrder n m (K + g - 1) s (s + xq ^ 4)
            let bound := (2 : ℝ) ^ (-(x ^ 4 / 2 * ((n : ℝ) * (m : ℝ))))
            ∃ (Cout : AbstractAGCode F n K g)
              (Clower : AbstractAGCode F n (tL + g) g) (Cboth : AbstractAGCode F n (tB + g) g)
              (hL : tL ≤ tL + g - g) (hB : tB ≤ tB + g - g),
              independentFailureFraction iso G Cout δ ≤ bound ∧
              lowerTailMultiplierFailureFraction iso G Cout Clower hL δ ≤ bound ∧
              dualMultiplierFailureFraction iso G Cout Cboth hB δ ≤ bound ∧
              ∀ α : Fin n → F,
                ((∀ j, α j ≠ 0) ∨ (α ∈ Clower.code ∧ α ≠ 0) ∨ (α ∈ Cboth.code ∧ α ≠ 0)) →
                Function.Injective (scaledEncoder iso G Cout α) ∧
                Module.finrank (ZMod 2) (scaledConcatenatedCode iso G Cout α) = k * K ∧
                scaledGmdRecoversThrough iso G Cout α inner radius := by
  have hc0 : 0 < c := (Real.sqrt_pos.mpr (by positivity)).trans hc
  have hp3 : 3 ≤ p := hD.trans (mul_le_of_le_one_right hp.le
    (sub_le_self _ (div_nonneg (Real.sqrt_nonneg _) hc0.le)))
  have hp2 : 2 < p := (by norm_num : (2 : ℝ) < 3).trans_le hp3
  obtain ⟨xJoint, hJoint0, hJoint⟩ := lowRate_joint_tower.{v} hp hc hD
  obtain ⟨xDecode, C₀, E, hDecode0, hC₀, hE, hDecode⟩ := lowRate_tower_gmd_recovers.{v} hp2 hc0
  refine ⟨min xJoint xDecode, C₀, lt_min hJoint0 hDecode0, hC₀, ?_⟩
  intro xq x hx0 hx k m r u inner radius F _ _ _ iso tower
  obtain ⟨b, s, G, hGreedy, hAlgorithm, hb0, hb1, hs0, hsb, hbs, hGV, hInj, hInner, hRate, _, _, hJoint⟩ :=
    hJoint xq hx0 (hx.trans (min_le_left _ _)) F iso tower
  subst G
  have hBalance : balanceDeficit b = Real.log 2 * (x ^ 2 + x ^ 4) := by
    rw [balanceDeficit_eq_log_mul_RGV (by linarith only [hb0]) (hb1.trans (by norm_num)), hGV]
  refine ⟨b, s, hAlgorithm, hs0, hsb, hbs, hGV, hInj, hInner, hRate, ?_⟩
  have hRadius := hDecode hx0 (hx.trans (min_le_right _ _)) hs0.le hsb hb1.le hBalance F iso tower
  filter_upwards [hJoint, hRadius] with i hJoint hRadius
  obtain ⟨Cout, Clower, Cboth, hL, hB, hOrderL, hOrderB, _, _, hDegreeL, hDegreeB, hI, hFailL, hFailB,
    hInjI, _, _, hInjL, hInjB⟩ := hJoint
  obtain ⟨_, _, hRecover⟩ := hRadius
  dsimp only at hOrderL hOrderB ⊢
  rw [← hOrderL, ← hOrderB]
  refine ⟨Cout, Clower, Cboth, hL, hB, hI, hFailL, hFailB, ?_⟩
  intro α hα
  rcases hα with hi | ⟨hl, hne⟩ | ⟨hb, hne⟩
  · obtain ⟨hInject, hDim⟩ := hInjI α hi
    have hZero : tower.n i - hammingWt α ≤ 0 := by
      have hWt : hammingWt α = tower.n i := by simp [hammingWt, hi]
      rw [hWt, Nat.sub_self]
    exact ⟨hInject, hDim, hRecover _ Cout hInner 0 (Or.inl rfl) (by simpa using Cout.hmu_lt.le) α hZero⟩
  · obtain ⟨hZeros, hInject, hDim⟩ := hInjL α hl hne
    exact ⟨hInject, hDim, hRecover _ Cout hInner _ (Or.inr (Or.inl rfl)) hDegreeL.le α hZeros⟩
  · obtain ⟨hZeros, hInject, hDim⟩ := hInjB α hb hne
    exact ⟨hInject, hDim, hRecover _ Cout hInner _ (Or.inr (Or.inr rfl)) hDegreeB.le α hZeros⟩

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``lowRate_expected_sampling_bits_le, ``lowRate_construction_with_decoding] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"

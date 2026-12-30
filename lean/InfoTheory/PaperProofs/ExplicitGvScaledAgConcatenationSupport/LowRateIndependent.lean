import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.IndependentAssembly
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateInnerChoice
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateTowerMargins
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ScaledEncoder
import Lean.Util.CollectAxioms

/-! The low-rate parameter assembly for independent nonzero field multipliers. -/

open Filter

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

universe v

/-- The low-rate inner choice supplies all strict scalar margins for both
multiplier distributions. -/
theorem lowRate_exists_failureParameters
    {p c : ℝ} (hp : 0 < p) (hc : Real.sqrt (2 / Real.log 2) < c)
    (hD : 3 ≤ p * (1 - Real.sqrt (2 / Real.log 2) / c)) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ {x : ℝ}, 0 < x → x ≤ x₀ →
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      let u := x ^ 2 / ((k : ℝ) / (m : ℝ))
      ∀ (F : Type v) [Field F] [Fintype F] [DecidableEq F]
        (iso : F ≃+ (Fin k → ZMod 2)),
        ∃ (b : ℝ) (s : ℚ) (G : Matrix (Fin k) (Fin m) (ZMod 2)),
          G = lowRateGreedyMatrix k m s ∧
          0 < m ∧ 0 < b ∧ b < 1 / 2 ∧ 0 < (s : ℝ) ∧ (s : ℝ) ≤ b ∧ b ≤ (s : ℝ) + x ^ 4 ∧
          (∀ xq : ℚ, (xq : ℝ) = x → s = lowRateAlgorithmTilt xq) ∧
          let δ := (1 - b) / 2
          let Q := (Fintype.card F : ℝ)
          let γ := (Real.sqrt Q - 1)⁻¹
          let τ := thetaUpper (s : ℝ) * (((s : ℝ) + x ^ 4) * (m : ℝ) / 2 + (u + γ) * (m : ℝ) / 2)
          RGV δ = x ^ 2 + x ^ 4 ∧ Function.Injective (innerEncode G) ∧
          (∀ a : Fin k → ZMod 2, a ≠ 0 →
            (m : ℝ) * (1 / 2 - Real.sqrt ((k : ℝ) / (m : ℝ))) ≤ (hammingWt (innerEncode G a) : ℝ)) ∧
          0 < u ∧ u < 1 ∧ γ < u ∧ u + γ < b / 2 ∧ u + γ < 1 ∧ u + γ + τ + 2 * γ < 1 ∧
          1 < Q * UParam m (s : ℝ) ∧ ZVal G (s : ℝ) < 1 - Q⁻¹ ∧
          Q ^ γ * (Real.exp 1 * (Q * UParam m (s : ℝ))⁻¹ / (u - γ)) ^ (u - γ) < 1 ∧
          -(δ * (m : ℝ)) * Real.log (zParam (s : ℝ)) + u * Real.log Q +
            Real.log (ZVal G (s : ℝ) + Q⁻¹) < -(x ^ 4 / 2 * (m : ℝ)) * Real.log 2 := by
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0 : 0 < c := (Real.sqrt_pos.mpr (by positivity)).trans hc
  have hp3 : 3 ≤ p := hD.trans (mul_le_of_le_one_right hp.le
    (sub_le_self _ (div_nonneg (Real.sqrt_nonneg _) hc0.le)))
  have hp2 : 2 < p := (by norm_num : (2 : ℝ) < 3).trans_le hp3
  obtain ⟨xI, M, hxI, hM, hInner⟩ := lowRate_exists_injective_inner hp hc0 hD
  obtain ⟨xT, hxT, hTower⟩ := lowRate_exists_towerMargins hp2 hc
  obtain ⟨xG, hxG, hGenus⟩ := lowRate_exists_genusTail_contraction hp2 hc0 hM
  let K := ⌈8 * c * (2 * M) / Real.log 2⌉₊
  obtain ⟨xK, hxK, hDim⟩ := lowRate_exists_scale_cutoff hp2 hc0 zero_lt_one K
  let cap := min (1 / 2 : ℝ) ((3 / 32 : ℝ) * Real.log 2)
  let x₀ := min (min xI xT) (min (min xG xK) cap)
  have hcap : 0 < cap := lt_min (by norm_num) (mul_pos (by norm_num) hln)
  refine ⟨x₀, lt_min (lt_min hxI hxT) (lt_min (lt_min hxG hxK) hcap), ?_⟩
  intro x hx0 hx k m u F _ _ _ iso
  have hxIT : x ≤ min xI xT := hx.trans (min_le_left _ _)
  have hxGK : x ≤ min xG xK := (hx.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hxCap : x ≤ cap := (hx.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hxhalf : x ≤ 1 / 2 := hxCap.trans (min_le_left _ _)
  have hxlt : x < 1 := hxhalf.trans_lt (by norm_num)
  have hxTilt : x ^ 4 ≤ (3 / 32 : ℝ) * Real.log 2 := by
    have hx4 : x ^ 4 ≤ x := by
      rw [pow_succ x 3]
      exact mul_le_of_le_one_left hx0.le (pow_le_one₀ hx0.le hxlt.le)
    exact hx4.trans (hxCap.trans (min_le_right _ _))
  have ⟨hk, hm⟩ : 0 < k ∧ 0 < m := lowRate_block_parameters_pos hp hc0 hx0 hxlt
  obtain ⟨b, s, G, hGreedy, hb0, hb1, hs0, hsb, hbs, hAlgorithm, hRate, hbdef, hInj, hE, hCubic, hPotential, hU, hWeight⟩ :=
    hInner hx0 (hxIT.trans (min_le_left _ _))
  let Q := (2 : ℝ) ^ k
  let W := (Q * UParam m (s : ℝ))⁻¹
  let Φ := W + (Q - 1) * Real.exp (-2 * (k : ℝ))
  let γ := (Real.sqrt Q - 1)⁻¹
  let δ := (1 - b) / 2
  have hsHalf : (s : ℝ) ≤ 1 / 2 := hsb.trans hb1.le
  have hs1 : (s : ℝ) < 1 := hsHalf.trans_lt (by norm_num)
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith only [hb1]
  have hδ1 : δ < 1 / 2 := by dsimp only [δ]; linarith only [hb0]
  have hQ0 : 0 < Q := by dsimp only [Q]; positivity
  have hQ2 : 2 ≤ Q := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hk))
  have hQeq : (Fintype.card F : ℝ) = Q := by
    have hCard : Fintype.card F = 2 ^ k := by
      rw [Fintype.card_congr iso.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    dsimp only [Q]
    exact_mod_cast hCard
  have hγ0 : 0 ≤ γ := by
    apply inv_nonneg.mpr
    exact sub_nonneg.mpr (Real.one_le_sqrt.mpr (by linarith only [hQ2]))
  have hWΦ : W ≤ Φ := le_add_of_nonneg_right (mul_nonneg (by linarith only [hQ2]) (Real.exp_nonneg _))
  have hW : 0 < W := by dsimp only [W, UParam]; positivity
  have hMass : 1 < Q * UParam m (s : ℝ) :=
    (inv_lt_one₀ (by unfold UParam; positivity)).mp ((hWΦ.trans hPotential).trans_lt (by norm_num))
  have hZ : ZVal G (s : ℝ) < 1 - Q⁻¹ :=
    lowRate_innerMoment_lt_of_normalizer G hs0 hQ2 (hW.le.trans hWΦ) hPotential hE hU
  have hWBound : W ≤ M * x ^ 3 := hWΦ.trans hCubic
  have hContract := (hGenus hx0 (hxGK.trans (min_le_left _ _)) hW hWBound).2
  obtain ⟨hγu, hPole, hSum⟩ := hTower hx0 (hxIT.trans (min_le_right _ _)) hb0 hb1.le hbdef hs0.le hsb
  have hu0 : 0 < u := hγ0.trans_lt hγu
  have hu1 : u < 1 := by dsimp only [u, γ, Q] at hγ0 ⊢; linarith only [hγ0, hPole, hb1]
  have hPole1 : u + γ < 1 := by dsimp only [u, γ, Q]; linarith only [hPole, hb1]
  have hRound : |(s : ℝ) - (1 - 2 * δ)| ≤ x ^ 4 := by
    rw [show 1 - 2 * δ = b by dsimp only [δ]; ring, abs_of_nonpos (sub_nonpos.mpr hsb)]
    linarith only [hbs]
  have hTilt := lowRate_roundedTilt_penalty hδ0 hδ1 hs0.le hsHalf hx0.le hRound hxTilt hRate
  have hkK := (hDim hx0 (hxGK.trans (min_le_right _ _))).1
  have hKCast : (K : ℝ) ≤ k := by exact_mod_cast hkK
  have hKMargin : 8 * c * (2 * M) ≤ (k : ℝ) * Real.log 2 :=
    (div_le_iff₀ hln).mp ((Nat.le_ceil _).trans hKCast)
  have hEs : EsVal G (s : ℝ) ≤ M * x ^ 3 := hE.trans hCubic
  have hCost : EsVal G (s : ℝ) + W ≤ (2 * M) * x ^ 3 := by
    nlinarith only [hEs, hWBound]
  have hMoment : Real.log (1 + EsVal G (s : ℝ) + W) ≤ (m : ℝ) * Real.log 2 * x ^ 4 / 8 := by
    rw [add_assoc]
    exact lowRate_log_moment_cost hx0 hc0 (Nat.le_ceil _) hKMargin
      (add_nonneg (EsVal_nonneg G hs0.le) hW.le) hCost
  have hLogRate : u * Real.log Q = (m : ℝ) * Real.log 2 * x ^ 2 := by
    rw [← hQeq]
    exact lowRate_logRate_eq iso hk hm x
  have hMargin := lowRate_margin_of_tilt_and_moment hx0 hm hQ0 hs0 hs1 (EsVal_nonneg G hs0.le)
    hLogRate hTilt hMoment
  have hsPlus : 1 + (s : ℝ) ≠ 0 := (show 0 < 1 + (s : ℝ) by positivity).ne'
  rw [← lemma1_walsh_Z G hsPlus] at hMargin
  refine ⟨b, s, G, hGreedy, hm, hb0, hb1, hs0, hsb, hbs, hAlgorithm, hRate, hInj, hWeight, hu0, hu1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hQeq] using hγu
  · simpa only [hQeq] using hPole
  · simpa only [hQeq] using hPole1
  · simpa only [hQeq] using hSum
  · simpa only [hQeq] using hMass
  · simpa only [hQeq] using hZ
  · simpa only [hQeq] using hContract
  · simpa only [hQeq] using hMargin

/-- At every sufficiently small positive rate, a single injective inner matrix
with the stated weight bound gives the stated exponential failure probability
at all sufficiently large levels of a compatible one-point tower. -/
theorem lowRate_independent_tower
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
          RGV δ = x ^ 2 + x ^ 4 ∧ Function.Injective (innerEncode G) ∧
          (∀ a : Fin k → ZMod 2, a ≠ 0 →
            (m : ℝ) * (1 / 2 - Real.sqrt ((k : ℝ) / (m : ℝ))) ≤ (hammingWt (innerEncode G a) : ℝ)) ∧
          ∀ᶠ i in atTop,
            ∃ C : AbstractAGCode F (tower.n i) ⌊u * (tower.n i : ℝ)⌋₊ (tower.g i),
              independentFailureFraction iso G C δ ≤
                (2 : ℝ) ^ (-(x ^ 4 / 2 * ((tower.n i : ℝ) * (m : ℝ)))) ∧
              ∀ α : Fin (tower.n i) → F, (∀ j, α j ≠ 0) →
                Function.Injective (scaledEncoder iso G C α) ∧
                Module.finrank (ZMod 2) (scaledConcatenatedCode iso G C α) =
                  k * ⌊u * (tower.n i : ℝ)⌋₊ := by
  obtain ⟨x₀, hx₀, hParams⟩ := lowRate_exists_failureParameters.{v} hp hc hD
  refine ⟨x₀, hx₀, ?_⟩
  intro x hx0 hx k m u F _ _ _ iso tower
  obtain ⟨b, s, G, _, _, hb0, hb1, hs0, hsb, hbs, _, hRate, hInj, hWeight, hu0, hu1,
    hγu, _, hPole1, _, hMass, hZ, hContract, hMargin⟩ := hParams hx0 hx F iso
  let δ := (1 - b) / 2
  have hs1 : (s : ℝ) < 1 := (hsb.trans hb1.le).trans_lt (by norm_num)
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith only [hb1]
  have hδ1 : δ < 1 / 2 := by dsimp only [δ]; linarith only [hb0]
  refine ⟨b, s, G, hb0, hb1, hs0, hsb, hbs, hRate, hInj, hWeight, ?_⟩
  have hFailure := agTower_independentFailure_exponent tower iso G hs0 hs1 hδ0 hδ1 hu0 hu1
    hγu hPole1 hMass hZ hContract hMargin
  filter_upwards [hFailure] with i hi
  obtain ⟨C, hC⟩ := hi
  refine ⟨C, hC, ?_⟩
  intro α hα
  have hWt : hammingWt α = tower.n i := by simp [hammingWt, hα]
  have hZero : tower.n i - hammingWt α < tower.n i - (⌊u * (tower.n i : ℝ)⌋₊ + tower.g i - 1) := by
    rw [hWt, Nat.sub_self]
    exact Nat.sub_pos_of_lt C.hmu_lt
  have hEnc := scaledEncoder_injective iso G C α hInj hZero
  exact ⟨hEnc, scaledConcatenatedCode_finrank iso G C α hEnc⟩

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``lowRate_exists_failureParameters, ``lowRate_independent_tower] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"

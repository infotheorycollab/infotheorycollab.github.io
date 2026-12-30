import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ConstDeltaParameters
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ConstDeltaOperationalRadius
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ConstDeltaWalkMargins
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.IndependentAssembly
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.GvPositive
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ScaledEncoder
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateInnerChoice
import Lean.Util.CollectAxioms

/-! The actual rounded constant-distance tower for independent multipliers. -/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

universe v

/-- Positivity of the binary GV rate in the constant-distance regime. -/
theorem constantDistance_RGV_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) : 0 < RGV δ :=
  RGV_pos_of_lt_half hδ0 hδ1

/-- The rounded constant-distance code has the exact limiting rate and the
stated independent-multiplier error exponent on every compatible tower. -/
theorem constDelta_independent_tower
    {δ r δin : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hr : rCrit δ < r) (hr1 : r < 1)
    (hd0 : 0 < δin) (hd1 : δin < 1 / 2) (hGap : r < RGV δin) :
    ∃ m₁ : ℕ, ∀ {m : ℕ}, m₁ ≤ m → ∀ {ε : ℝ}, 0 < ε → ε ≤ RGV δ / 2 →
      log2 (40 / (ε * Real.log 2)) ≤ (r - rCrit δ) * (m : ℝ) →
      let k := constDeltaDimension r m
      let u := (RGV δ - ε) / ((k : ℝ) / (m : ℝ))
      ∀ (F : Type v) [Field F] [Fintype F] [DecidableEq F]
        (iso : F ≃+ (Fin k → ZMod 2)) (tower : AbstractAGTower F),
        ∃ (s : ℚ) (G : Matrix (Fin k) (Fin m) (ZMod 2)),
          G = constDeltaGreedyMatrix k m s ⌈δin * (m : ℝ)⌉₊ ∧
          0 < m ∧ 0 < k ∧ 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧ (s : ℝ) ≤ 1 - 2 * δ ∧
          Bdelta δ (s : ℝ) ≤ -RGV δ + ε / 8 ∧
          (∃ bits numerator : ℕ, numerator < 2 ^ bits ∧ s = (numerator : ℚ) / (2 : ℚ) ^ bits ∧
            (bits : ℝ) < log2 (1 / constDeltaTiltScale δ ε) + 3) ∧
          let Q := (2 : ℝ) ^ k
          let U := UParam m (s : ℝ)
          let W := (Q * U)⁻¹
          16 ≤ Q * U ∧ U < 5 / 12 ∧ W ≤ (2 : ℝ) ^ (-(r - rCrit δ) * (m : ℝ)) ∧
          W ≤ ε * Real.log 2 / 40 ∧ EsVal G (s : ℝ) < 2 * W ∧
          Function.Injective (innerEncode G) ∧
          (∀ a : Fin k → ZMod 2, a ≠ 0 →
            δin * (m : ℝ) ≤ (hammingWt (innerEncode G a) : ℝ) ∧
            (hammingWt (innerEncode G a) : ℝ) ≤ (1 - δin) * (m : ℝ)) ∧
          Tendsto (fun i => ((k : ℝ) / (m : ℝ)) * ((⌊u * (tower.n i : ℝ)⌋₊ : ℕ) : ℝ) / (tower.n i : ℝ))
            atTop (𝓝 (RGV δ - ε)) ∧
          ∀ᶠ i in atTop,
            let n := tower.n i
            let K := ⌊u * (n : ℝ)⌋₊
            let g := tower.g i
            ∃ C : AbstractAGCode F n K g,
              independentFailureFraction iso G C δ ≤ (2 : ℝ) ^ (-(ε / 2 * ((n : ℝ) * (m : ℝ)))) ∧
              ∀ α : Fin n → F, (∀ j, α j ≠ 0) →
                Function.Injective (scaledEncoder iso G C α) ∧
                Module.finrank (ZMod 2) (scaledConcatenatedCode iso G C α) = k * K ∧
                scaledGmdRecoversThrough iso G C α (δin * (m : ℝ))
                  ((1 - ((K + g - 1 : ℕ) : ℝ) / (n : ℝ)) * δin / 2) := by
  have hR := constantDistance_RGV_pos hδ0 hδ1
  have hRr : RGV δ < r := (sub_pos.mp (rCrit_identities hδ0 hδ1).2.1).trans hr
  have hr0 := hR.trans hRr
  have hη : 0 < r - rCrit δ := sub_pos.mpr hr
  obtain ⟨mI, hInner⟩ := constDelta_select_inner hδ0 hδ1 hr0 hr1 hη (sub_pos.mpr hGap) hd0 hd1
  obtain ⟨mO, hOuter⟩ := constDelta_exists_uniform_outer_margins hR hRr hr1 hη
  refine ⟨max mI mO, ?_⟩
  intro m hm₁ ε hε hεR hLength k u F _ _ _ iso tower
  obtain ⟨s, G, hGreedy, hm, hk, hs0, hs1, hsOpt, hTilt, hPrecision, hQU, hU, hMass, hBudget, hEs, hWeight⟩ :=
    hInner ((le_max_left _ _).trans hm₁) hε hLength
  let Q := (2 : ℝ) ^ k
  let U := UParam m (s : ℝ)
  let W := (Q * U)⁻¹
  let E := EsVal G (s : ℝ)
  let Z := ZVal G (s : ℝ)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hQeq : (Fintype.card F : ℝ) = Q := by
    have hCard : Fintype.card F = 2 ^ k := by
      rw [Fintype.card_congr iso.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    dsimp only [Q]
    exact_mod_cast hCard
  have hQ0 : 0 < Q := by dsimp only [Q]; positivity
  have hU0 : 0 < U := by unfold U UParam; positivity
  have hW0 : 0 < W := inv_pos.mpr (mul_pos hQ0 hU0)
  have hE0 : 0 ≤ E := EsVal_nonneg G hs0.le
  have hU1 : U ≤ 1 := by dsimp only [U]; linarith only [hU]
  have hQ16 : (16 : ℝ) ≤ Q := hQU.trans (mul_le_of_le_one_right hQ0.le hU1)
  have hW16 : W ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) hQU
  have hE8 : E ≤ 1 / 8 := by linarith only [hW16, hEs]
  have hZid : Z = U * (1 + E) := lemma1_walsh_Z G (show 1 + (s : ℝ) ≠ 0 by positivity)
  have hZ0 : 0 < Z := by rw [hZid]; positivity
  have hZsmall : Z < 1 - Q⁻¹ := by
    have hInv := inv_anti₀ (show (0 : ℝ) < 16 by norm_num) hQ16
    have hZhi : Z ≤ 9 / 8 * U := by
      rw [hZid]
      linarith only [mul_le_mul_of_nonneg_left hE8 hU0.le]
    norm_num at hInv
    linarith only [hInv, hZhi, hU]
  have hMoment : Z + Q⁻¹ ≤ U * (1 + 5 * W) := by
    have hUW : U * W = Q⁻¹ := by
      unfold W
      field_simp [hQ0.ne', hU0.ne']
      <;> ring
    nlinarith only [hUW, hZid, mul_le_mul_of_nonneg_left hEs.le hU0.le, mul_pos hU0 hW0]
  have hRs : 0 ≤ RGV δ - ε := by linarith only [hR, hεR]
  have hRate := lowRate_logRate_eq iso hk hm (Real.sqrt (RGV δ - ε))
  rw [Real.sq_sqrt hRs, hQeq] at hRate
  have hMargin := constDelta_log_failure_margin hm hε hs0 hs1 hQ0 (le_refl (0 : ℝ))
    (add_pos hZ0 (inv_pos.mpr hQ0)) hRate hTilt (by positivity) hBudget
    (by simpa only [mul_zero, add_zero, one_mul] using hMoment)
  have hMass2 := hMass.trans (le_mul_of_one_le_left (Real.rpow_nonneg (by norm_num) _) (by norm_num : (1 : ℝ) ≤ 2))
  obtain ⟨hu0, hu1, hGenus, hPole, hContract⟩ :=
    hOuter ((le_max_right _ _).trans hm₁) hε hεR hW0 hMass2
  have hFailure := agTower_independentFailure_exponent tower iso G hs0 hs1 hδ0 hδ1 hu0 hu1
    (by simpa only [hQeq] using hGenus) (by simpa only [hQeq] using hPole)
    (by rw [hQeq]; exact (by norm_num : (1 : ℝ) < 16).trans_le hQU)
    (by simpa only [hQeq] using hZsmall) (by simpa only [hQeq] using hContract)
    (by simpa only [hQeq] using hMargin)
  have hInj := innerEncode_injective_of_weightBound G (mul_pos hd0 hmR) fun a ha => (hWeight a ha).1
  have hLim := (agTower_floorDimension_tendsto tower hu0.le).const_mul ((k : ℝ) / (m : ℝ))
  have hrLim : ((k : ℝ) / (m : ℝ)) * u = RGV δ - ε :=
    mul_div_cancel₀ _ (div_ne_zero hkR.ne' hmR.ne')
  rw [hrLim] at hLim
  refine ⟨s, G, hGreedy, hm, hk, hs0, hs1, hsOpt, hTilt, hPrecision, hQU, hU, hMass, hBudget, hEs, hInj, hWeight, ?_, ?_⟩
  · exact hLim.congr fun i => by rw [mul_div_assoc]
  · filter_upwards [hFailure, tower.n_tendsto.eventually_gt_atTop 0] with i hi hn
    have hn' : 0 < tower.n i := by exact_mod_cast hn
    obtain ⟨C, hC⟩ := hi
    refine ⟨C, hC, ?_⟩
    intro α hα
    have hWt : hammingWt α = tower.n i := by simp [hammingWt, hα]
    have hZero : tower.n i - hammingWt α < tower.n i - (⌊u * (tower.n i : ℝ)⌋₊ + tower.g i - 1) := by
      rw [hWt, Nat.sub_self]
      exact Nat.sub_pos_of_lt C.hmu_lt
    have hEnc := scaledEncoder_injective iso G C α hInj hZero
    exact ⟨hEnc, scaledConcatenatedCode_finrank iso G C α hEnc,
      constDelta_gmd_recovers_at_pole_fraction hm hn' iso G C hd0.le
        (fun a ha => (hWeight a ha).1) α hα⟩

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  let axioms ← collectAxioms ``constDelta_independent_tower
  unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected axioms for constDelta_independent_tower: {axioms}"

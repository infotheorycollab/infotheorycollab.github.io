import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateParameters
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateInnerChoice
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateSeedCoefficient
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.MultiplierAssembly
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.RaoAsymptotics
import Lean.Util.CollectAxioms

/-! Polynomial-alphabet bounds on the number of zero multiplier coordinates. -/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- The limiting normalized multiplier pole degree has order
`x log₂(1/x)`. The bound for the two-sided order also bounds the lower-tail order. -/
theorem lowRate_multiplierPoleDegree_le {p c : ℝ} (hp : 2 < p) (hc : 0 < c)
    {b s : ℝ → ℝ}
    (hchoice : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 ≤ b x ∧ b x ≤ 1 / 2 ∧
      balanceDeficit (b x) = Real.log 2 * (x ^ 2 + x ^ 4) ∧
      |s x - b x| ≤ x ^ 4)
    (htilt : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 ≤ s x ∧ s x ≤ 1 / 2) :
    ∃ C > (0 : ℝ), ∀ᶠ x : ℝ in 𝓝[>] 0,
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      let γ := (Real.sqrt ((2 : ℝ) ^ k) - 1)⁻¹
      let u := x ^ 2 / ((k : ℝ) / (m : ℝ))
      thetaUpper (s x) * ((s x + x ^ 4) * (m : ℝ) / 2 + (u + γ) * (m : ℝ) / 2) +
        2 * γ ≤ C * x * log2 (1 / x) := by
  let a := Real.sqrt (2 * Real.log 2)
  let A := a + 1
  let B := 1 / c + 1
  let M := p / c + 1
  let coeff := 3 * A * (A + B) / 2
  have hp0 : 0 < p := zero_lt_two.trans hp
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hcoeff : 0 ≤ coeff := by dsimp [coeff, A, B]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨coeff * M + 2, by linarith only [mul_nonneg hcoeff hM], ?_⟩
  obtain ⟨hs, hb⟩ := lowRate_roundedTilt_slopes hchoice
  have hS := (tendsto_order.1 hs).2 A (by dsimp [A, a]; linarith)
  have hB := (tendsto_order.1 hb).2 A (by dsimp [A, a]; linarith)
  have hV := (tendsto_order.1 (lowRate_poleDegreeRatio_div_tendsto hp hc)).2 B
    (by dsimp [B]; linarith)
  have hγ := (tendsto_order.1 (lowRate_genusRatio_div_tendsto_zero hp)).2 1 zero_lt_one
  have hLen := (tendsto_order.1 (lowRateLength_normalized_tendsto hp0 hc)).2 M
    (by dsimp [M]; linarith)
  have hxSmall : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 / 2 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds
  have hxPos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  filter_upwards [hxPos, htilt, hxSmall, hS, hB, hV, hγ, hLen]
    with x hx hsx hxHalf hsA hbA hvB hg hmx
  intro k m γ u
  let L := log2 (1 / x)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hInv : (2 : ℝ) ≤ 1 / x := (le_div_iff₀ hx).2 (by linarith only [hxHalf])
  have hL : 1 ≤ L := (le_div_iff₀ hlog).2 (by
    simpa only [one_mul] using Real.log_le_log (by norm_num : (0 : ℝ) < 2) hInv)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hXL : x ≤ x * L := le_mul_of_one_le_right hx.le hL
  have hγ0 : 0 ≤ γ := by
    apply inv_nonneg.mpr
    exact sub_nonneg.mpr (Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num)))
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have hPole := lowRate_multiplier_limit_le m hsx.1 hsx.2 ((div_lt_iff₀ hx).mp hsA).le
    (add_nonneg hsx.1 (pow_nonneg hx.le 4)) ((div_lt_iff₀ hx).mp hbA).le
    (add_nonneg hu hγ0) ((div_lt_iff₀ hx).mp hvB).le
  have hGamma : γ ≤ x := by simpa only [one_mul] using ((div_lt_iff₀ hx).mp hg).le
  have hLength : (m : ℝ) * x ^ 2 ≤ M * (x * L) := by
    calc
      (m : ℝ) * x ^ 2 = ((m : ℝ) * x) * x := by ring
      _ ≤ (M * L) * x :=
        mul_le_mul_of_nonneg_right ((div_lt_iff₀ hL0).mp hmx).le hx.le
      _ = M * (x * L) := by ring
  calc
    _ ≤ coeff * (m : ℝ) * x ^ 2 + 2 * x :=
      add_le_add hPole (mul_le_mul_of_nonneg_left hGamma (by norm_num))
    _ ≤ coeff * (M * (x * L)) + 2 * (x * L) := by
      rw [mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left hLength hcoeff)
        (mul_le_mul_of_nonneg_left hXL (by norm_num))
    _ = _ := by dsimp only [L]; ring

/-- A strict upper bound on the limit of the normalized multiplier degree
also bounds the normalized degree at every sufficiently large tower level. -/
theorem agTower_multiplierPoleDegree_eventually_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (tower : AbstractAGTower F)
    (t : ℕ → ℕ) {τ E : ℝ}
    (ht : Tendsto (fun i => (t i : ℝ) / (tower.n i : ℝ)) atTop (𝓝 τ))
    (hE : τ + 2 * (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹ < E) :
    ∀ᶠ i in atTop, ((t i + 2 * tower.g i - 1 : ℕ) : ℝ) / (tower.n i : ℝ) ≤ E := by
  have hLimit := ht.add (tower.g_ratio.const_mul 2)
  have hEventual := (tendsto_order.1 hLimit).2 E hE
  filter_upwards [hEventual] with i hi
  have hle : (t i + 2 * tower.g i - 1 : ℕ) ≤ t i + 2 * tower.g i := Nat.sub_le _ _
  refine (div_le_div_of_nonneg_right (show ((t i + 2 * tower.g i - 1 : ℕ) : ℝ) ≤
    ((t i + 2 * tower.g i : ℕ) : ℝ) by exact_mod_cast hle) (Nat.cast_nonneg _)).trans ?_
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, mul_div_assoc] using hi.le

/-- At low rate, the erasure scale is bounded by the square-root scale
of the inner-code distance loss. -/
theorem lowRate_logScale_le_sqrt :
    ∀ᶠ x : ℝ in 𝓝[>] 0, x * log2 (1 / x) ≤ Real.sqrt x := by
  have hScale := (tendsto_log_mul_rpow_nhdsGT_zero (r := (1 / 2 : ℝ)) (by norm_num)).const_mul
    ((-1 : ℝ) / Real.log 2)
  have hLimit : Tendsto (fun x : ℝ => Real.sqrt x * log2 (1 / x)) (𝓝[>] 0) (𝓝 0) := by
    rw [mul_zero] at hScale
    refine hScale.congr fun x => ?_
    simp only [Real.sqrt_eq_rpow, log2, one_div, Real.log_inv]
    ring
  have hxPos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hSmall := (tendsto_order.1 hLimit).2 1 zero_lt_one
  filter_upwards [hxPos, hSmall] with x hx hSmall
  calc
    x * log2 (1 / x) = Real.sqrt x * (Real.sqrt x * log2 (1 / x)) := by
      rw [← mul_assoc, ← pow_two, Real.sq_sqrt hx.le]
    _ ≤ Real.sqrt x * 1 := mul_le_mul_of_nonneg_left hSmall.le (Real.sqrt_nonneg x)
    _ = Real.sqrt x := by simp

/-- The inner rate, outer pole degree, and both multiplier pole degrees meet
the scales used by the normalized half-distance estimate. -/
theorem lowRate_radius_scales {p c : ℝ} (hp : 2 < p) (hc : 0 < c)
    {b s : ℝ → ℝ}
    (hchoice : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 ≤ b x ∧ b x ≤ 1 / 2 ∧
      balanceDeficit (b x) = Real.log 2 * (x ^ 2 + x ^ 4) ∧ |s x - b x| ≤ x ^ 4)
    (htilt : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 ≤ s x ∧ s x ≤ 1 / 2) :
    ∃ Cp Ce : ℝ, 0 < Cp ∧ 0 < Ce ∧ ∀ᶠ x : ℝ in 𝓝[>] 0,
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      let r := (k : ℝ) / (m : ℝ)
      let u := x ^ 2 / r
      r ≤ c * x ∧ ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F]
        (iso : F ≃+ (Fin k → ZMod 2)) (tower : AbstractAGTower F),
        ∀ᶠ i in atTop,
          let n := tower.n i
          let g := tower.g i
          let μ := ⌊u * (n : ℝ)⌋₊ + g - 1
          let tLower := twoSidedMomentOrder n m 0 (s x) (s x + x ^ 4)
          let tBoth := twoSidedMomentOrder n m μ (s x) (s x + x ^ 4)
          ((μ : ℕ) : ℝ) / (n : ℝ) ≤ Cp * Real.sqrt x ∧
          ((tLower + 2 * g - 1 : ℕ) : ℝ) / (n : ℝ) ≤ Ce * (x * log2 (1 / x)) ∧
          ((tBoth + 2 * g - 1 : ℕ) : ℝ) / (n : ℝ) ≤ Ce * (x * log2 (1 / x)) ∧
          Ce * (x * log2 (1 / x)) ≤ Ce * Real.sqrt x := by
  have hp0 : 0 < p := zero_lt_two.trans hp
  obtain ⟨E, hE, hErase⟩ := lowRate_multiplierPoleDegree_le hp hc hchoice htilt
  let D : ℝ := 1 / c + 1
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D, E + 1, hD, by linarith only [hE], ?_⟩
  have hPole := (tendsto_order.1 (lowRate_poleDegreeRatio_div_tendsto hp hc)).2 D
    (by dsimp only [D]; linarith)
  have hxUnit : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0), hxUnit,
    htilt, hPole, hErase, lowRate_logScale_le_sqrt] with x hx hx1 hs hPole hErase hRoot
  intro k m r u
  have hx0 : 0 < x := hx
  have ⟨hk, hm⟩ : 0 < k ∧ 0 < m := lowRate_block_parameters_pos hp0 hc hx0 hx1
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hu : 0 < u := div_pos (sq_pos_of_pos hx0) (div_pos hkR hmR)
  have hRate : r ≤ c * x := by
    apply (div_le_iff₀ hmR).2
    exact ((div_le_iff₀ (mul_pos hc hx0)).mp (Nat.le_ceil ((k : ℝ) / (c * x)))).trans_eq (mul_comm _ _)
  refine ⟨hRate, ?_⟩
  intro F _ _ _ iso tower
  let γ := (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹
  have hQ : (Fintype.card F : ℝ) = (2 : ℝ) ^ k := by
    have hCard : Fintype.card F = 2 ^ k := by
      rw [Fintype.card_congr iso.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact_mod_cast hCard
  have hγ : 0 ≤ γ := by
    dsimp only [γ]
    rw [hQ]
    exact inv_nonneg.mpr (sub_nonneg.mpr (Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num))))
  have hxSqrt : x ≤ Real.sqrt x := by
    calc
      x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx0.le).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt (by
        rw [pow_two]
        exact mul_le_of_le_one_right hx0.le hx1.le)
  have hPoleSize : u + γ < D * Real.sqrt x := by
    dsimp only [γ]
    rw [hQ]
    exact ((div_lt_iff₀ hx0).mp hPole).trans_le (mul_le_mul_of_nonneg_left hxSqrt hD.le)
  let θ := thetaUpper (s x)
  let B := s x + x ^ 4
  have hθ : 0 ≤ θ := by
    have hs0 := hs.1
    have hDen : 0 ≤ 1 - (s x) ^ 2 := by
      nlinarith only [hs.2, mul_nonneg hs0 (sub_nonneg.mpr hs.2)]
    dsimp only [θ, thetaUpper]
    positivity
  have hB : 0 ≤ B := add_nonneg hs.1 (pow_nonneg hx0.le 4)
  have hZero : Tendsto (fun i : ℕ => ((0 : ℕ) : ℝ) / (tower.n i : ℝ)) atTop (𝓝 0) := by
    simp only [Nat.cast_zero, zero_div]
    exact tendsto_const_nhds
  have htLower := multiplierOrder_div_tendsto m hθ hB tower.n_tendsto hZero
  have htBoth := multiplierOrder_div_tendsto m hθ hB tower.n_tendsto (agTower_poleDegree_tendsto tower hu)
  have hLogScale : 0 < x * log2 (1 / x) :=
    mul_pos hx0 (div_pos (Real.log_pos ((one_lt_div hx0).mpr hx1)) (Real.log_pos (by norm_num)))
  have hBothCap : θ * (B * (m : ℝ) / 2 + (u + γ) * (m : ℝ) / 2) + 2 * γ <
      (E + 1) * (x * log2 (1 / x)) := by
    calc
      _ ≤ E * (x * log2 (1 / x)) := by simpa only [θ, B, γ, hQ, mul_assoc] using hErase
      _ < _ := mul_lt_mul_of_pos_right (by linarith) hLogScale
  have hLowerCap : θ * (B * (m : ℝ) / 2 + 0 * (m : ℝ) / 2) + 2 * γ <
      (E + 1) * (x * log2 (1 / x)) := by
    refine lt_of_le_of_lt ?_ hBothCap
    simp only [zero_mul, zero_div, add_zero]
    have hPolePart : 0 ≤ (u + γ) * (m : ℝ) / 2 :=
      div_nonneg (mul_nonneg (add_nonneg hu.le hγ) hmR.le) (by norm_num)
    exact add_le_add_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hPolePart) hθ) _
  have hLowBound := agTower_multiplierPoleDegree_eventually_le tower _ htLower hLowerCap
  have hBothBound := agTower_multiplierPoleDegree_eventually_le tower _ htBoth hBothCap
  filter_upwards [(tendsto_order.1 (agTower_poleDegree_tendsto tower hu)).2 _ hPoleSize,
    hLowBound, hBothBound] with i hi hL hB
  exact ⟨hi.le, hL, hB, mul_le_mul_of_nonneg_left hRoot (by linarith only [hE])⟩

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``lowRate_multiplierPoleDegree_le, ``agTower_multiplierPoleDegree_eventually_le,
      ``lowRate_logScale_le_sqrt, ``lowRate_radius_scales] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"

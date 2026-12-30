import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateErasures

/-! Uniform low-rate radius parameters for every rational tilt in the certified interval. -/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- The entropy-defined balance parameter is at most twice the rate parameter. -/
theorem lowRate_balance_le_twice {x b : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2)
    (hBalance : balanceDeficit b = Real.log 2 * (x ^ 2 + x ^ 4)) : b ≤ 2 * x := by
  have hLn : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hx4 : x ^ 4 ≤ x ^ 2 := by
    have h := pow_le_one₀ (n := 2) hx0.le hx1
    nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg x)]
  have hb := (balanceDeficit_quadratic hb0 hb1).1
  rw [hBalance] at hb
  apply (sq_le_sq₀ hb0 (by positivity)).mp
  nlinarith only [mul_le_mul_of_nonneg_right hLn (add_nonneg (sq_nonneg x) (pow_nonneg hx0.le 4)), hb, hx4]

/-- The constants controlling the pole and the multiplier moments depend only on
the fixed construction parameters. They are uniform over all permitted tilts. -/
theorem lowRate_uniform_moment_scales {p c : ℝ} (hp : 2 < p) (hc : 0 < c) :
    ∃ D E : ℝ, 0 < D ∧ 0 < E ∧ ∀ᶠ x : ℝ in 𝓝[>] 0,
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      let r := (k : ℝ) / (m : ℝ)
      let u := x ^ 2 / r
      let γ := (Real.sqrt ((2 : ℝ) ^ k) - 1)⁻¹
      r ≤ c * x ∧ 0 < u ∧ 0 ≤ γ ∧ u + γ < D * x ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ 2 * x →
        let θ := thetaUpper s
        let B := s + x ^ 4
        0 ≤ θ ∧ 0 ≤ B ∧
        θ * (B * (m : ℝ) / 2 + (u + γ) * (m : ℝ) / 2) + 2 * γ < E * (x * log2 (1 / x)) := by
  have hp0 : 0 < p := zero_lt_two.trans hp
  let D := 1 / c + 1
  let M := p / c + 1
  let coeff := 3 * (3 : ℝ) * (3 + D) / 2
  have hD : 0 < D := by dsimp only [D]; positivity
  have hM : 0 < M := by dsimp only [M]; positivity
  have hCoeff : 0 ≤ coeff := by dsimp only [coeff]; positivity
  refine ⟨D, coeff * M + 3, hD, by positivity, ?_⟩
  have hPole := (tendsto_order.1 (lowRate_poleDegreeRatio_div_tendsto hp hc)).2 D (by dsimp only [D]; linarith)
  have hLen := (tendsto_order.1 (lowRateLength_normalized_tendsto hp0 hc)).2 M (by dsimp only [M]; linarith)
  have hGenus := (tendsto_order.1 (lowRate_genusRatio_div_tendsto_zero hp)).2 1 zero_lt_one
  have hSmall : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 / 4 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0), hSmall, hPole, hLen, hGenus]
    with x hx hxs hPole hLen hGenus
  intro k m r u γ
  have hx0 : 0 < x := hx
  have hx1 : x < 1 := hxs.trans (by norm_num)
  have ⟨hk, hm⟩ : 0 < k ∧ 0 < m := lowRate_block_parameters_pos hp0 hc hx0 hx1
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hu : 0 < u := div_pos (sq_pos_of_pos hx0) (div_pos hkR hmR)
  have hRate : r ≤ c * x := by
    apply (div_le_iff₀ hmR).mpr
    exact ((div_le_iff₀ (mul_pos hc hx0)).mp (Nat.le_ceil ((k : ℝ) / (c * x)))).trans_eq (mul_comm _ _)
  have hγ0 : 0 ≤ γ := inv_nonneg.mpr (sub_nonneg.mpr (Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num))))
  have hγ : γ ≤ x := by simpa only [one_mul] using ((div_lt_iff₀ hx0).mp hGenus).le
  have hPole := (div_lt_iff₀ hx0).mp hPole
  refine ⟨hRate, hu, hγ0, hPole, ?_⟩
  intro s hs hS θ B
  have hsHalf : s ≤ 1 / 2 := hS.trans (by linarith only [hxs])
  have hB0 : 0 ≤ B := add_nonneg hs (pow_nonneg hx0.le 4)
  have hx4 : x ^ 4 ≤ x := by
    rw [pow_succ]
    exact mul_le_of_le_one_left hx0.le (pow_le_one₀ hx0.le hx1.le)
  have hB : B ≤ 3 * x := by dsimp only [B]; linarith only [hS, hx4]
  have hS' : s ≤ 3 * x := by linarith only [hS, hx0]
  have hθ : 0 ≤ θ := by
    have hsq := pow_le_pow_left₀ hs hsHalf 2
    have hDen : 0 ≤ 1 - s ^ 2 := by linarith only [hsq]
    dsimp only [θ, thetaUpper]
    positivity
  have hMoment := lowRate_multiplier_limit_le m hs hsHalf hS' hB0 hB (add_nonneg hu.le hγ0) hPole.le
  have hLogTwo := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hL : 1 ≤ log2 (1 / x) := (le_div_iff₀ hLogTwo).mpr (by
    simpa only [one_mul] using Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      ((le_div_iff₀ hx0).mpr (by linarith only [hxs])))
  have hL0 : 0 < log2 (1 / x) := zero_lt_one.trans_le hL
  have hXL : x ≤ x * log2 (1 / x) := le_mul_of_one_le_right hx0.le hL
  have hML : (m : ℝ) * x ^ 2 ≤ M * (x * log2 (1 / x)) := by
    calc
      _ = ((m : ℝ) * x) * x := by ring
      _ ≤ (M * log2 (1 / x)) * x := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hL0).mp hLen).le hx0.le
      _ = _ := by ring
  refine ⟨hθ, hB0, ?_⟩
  calc
    _ ≤ coeff * (m : ℝ) * x ^ 2 + 2 * x := add_le_add hMoment (mul_le_mul_of_nonneg_left hγ (by norm_num))
    _ ≤ coeff * (M * (x * log2 (1 / x))) + 2 * (x * log2 (1 / x)) := by
      rw [mul_assoc coeff]
      exact add_le_add (mul_le_mul_of_nonneg_left hML hCoeff) (mul_le_mul_of_nonneg_left hXL (by norm_num))
    _ < _ := by nlinarith only [mul_pos hx0 hL0]

/-- The finite-level pole and erasure bounds hold for both moment orders. -/
theorem lowRate_uniform_radius_scales {p c : ℝ} (hp : 2 < p) (hc : 0 < c) :
    ∃ D E : ℝ, 0 < D ∧ 0 < E ∧ ∀ᶠ x : ℝ in 𝓝[>] 0,
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      let r := (k : ℝ) / (m : ℝ)
      let u := x ^ 2 / r
      0 < m ∧ r ≤ c * x ∧ E * (x * log2 (1 / x)) ≤ E * Real.sqrt x ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ 2 * x →
        ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F]
          (iso : F ≃+ (Fin k → ZMod 2)) (tower : AbstractAGTower F),
          ∀ᶠ i in atTop,
            let n := tower.n i
            let g := tower.g i
            let μ := ⌊u * (n : ℝ)⌋₊ + g - 1
            let tLower := twoSidedMomentOrder n m 0 s (s + x ^ 4)
            let tBoth := twoSidedMomentOrder n m μ s (s + x ^ 4)
            0 < n ∧ ((μ : ℕ) : ℝ) / (n : ℝ) ≤ D * Real.sqrt x ∧
            ((tLower + 2 * g - 1 : ℕ) : ℝ) / (n : ℝ) ≤ E * (x * log2 (1 / x)) ∧
            ((tBoth + 2 * g - 1 : ℕ) : ℝ) / (n : ℝ) ≤ E * (x * log2 (1 / x)) := by
  obtain ⟨D, E, hD, hE, hScales⟩ := lowRate_uniform_moment_scales hp hc
  refine ⟨D, E, hD, hE, ?_⟩
  have hxUnit : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0), hxUnit,
    hScales, lowRate_logScale_le_sqrt] with x hx hx1 hxSc hRoot
  intro k m r u
  have hx0 : 0 < x := hx
  obtain ⟨hRate, hu, hγ0, hPole, hMoment⟩ := hxSc
  refine ⟨(lowRate_block_parameters_pos (zero_lt_two.trans hp) hc hx0 hx1).2,
    hRate, mul_le_mul_of_nonneg_left hRoot hE.le, ?_⟩
  intro s hs hS F _ _ _ iso tower
  have hQeq : (Fintype.card F : ℝ) = (2 : ℝ) ^ k := by
    have hQ : Fintype.card F = 2 ^ k := by
      rw [Fintype.card_congr iso.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact_mod_cast hQ
  let γ := (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹
  have hγeq : γ = (Real.sqrt ((2 : ℝ) ^ k) - 1)⁻¹ := by simp only [γ, hQeq]
  let θ := thetaUpper s
  let B := s + x ^ 4
  obtain ⟨hθ, hB, hLimit⟩ := hMoment s hs hS
  rw [← hγeq] at hγ0 hPole hLimit
  have hxRoot : x ≤ Real.sqrt x := by
    calc
      x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx0.le).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt (by rw [pow_two]; exact mul_le_of_le_one_right hx0.le hx1.le)
  have hPoleCap : u + γ < D * Real.sqrt x := hPole.trans_le (mul_le_mul_of_nonneg_left hxRoot hD.le)
  have hZero : Tendsto (fun i : ℕ => ((0 : ℕ) : ℝ) / (tower.n i : ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_zero, zero_div] using tendsto_const_nhds
  have htLower := multiplierOrder_div_tendsto m hθ hB tower.n_tendsto hZero
  have htBoth := multiplierOrder_div_tendsto m hθ hB tower.n_tendsto (agTower_poleDegree_tendsto tower hu)
  have hLowLimit : θ * (B * (m : ℝ) / 2 + 0 * (m : ℝ) / 2) + 2 * γ <
      E * (x * log2 (1 / x)) := by
    refine lt_of_le_of_lt ?_ hLimit
    simp only [zero_mul, zero_div, add_zero]
    have hPolePart : 0 ≤ (u + γ) * (m : ℝ) / 2 := by positivity
    exact add_le_add_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hPolePart) hθ) _
  have hLower := agTower_multiplierPoleDegree_eventually_le tower _ htLower hLowLimit
  have hBoth := agTower_multiplierPoleDegree_eventually_le tower _ htBoth hLimit
  have hn := tower.n_tendsto.eventually_gt_atTop 0
  filter_upwards [hn, (tendsto_order.1 (agTower_poleDegree_tendsto tower hu)).2 _ hPoleCap, hLower, hBoth]
    with i hi hpole hl hb
  exact ⟨by exact_mod_cast hi, hpole.le, hl, hb⟩

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``lowRate_balance_le_twice, ``lowRate_uniform_moment_scales, ``lowRate_uniform_radius_scales] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"

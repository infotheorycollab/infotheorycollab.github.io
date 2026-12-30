import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Theorem2Bound

/-!
# Theorem 2, upper bound

`asym_upper`: for every `d ∈ [0,1/2)` and `ε > 0` there is `σ₀ > 0` such that
`G_d(σ) ≤ (1 + ε) √((κ ln 2/8) σ ln(1/σ))` for all `σ ∈ (0, σ₀)`; that is,
`G_d(σ) ≤ (1 + o(1)) √((κ ln 2/8) σ ln(1/σ))` as `σ ↓ 0`.

The proof passes from the code-level bound `code_bound2` to the region as in Theorem 1
(`approx_code2`, `region_bound2`), compares `Φ` with the target (`asym_real`), and removes the
slack `τ` in the excess by continuity of the target (`Bf_contAt`).
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real Finset

/-- The target `√((κ ln 2/8) σ ln(1/σ))`. -/
noncomputable def Bf (σ : ℝ) : ℝ := Real.sqrt (kappaC * Real.log 2 / 8 * (σ * Real.log (1 / σ)))

lemma Bf_nonneg (σ : ℝ) : 0 ≤ Bf σ := Real.sqrt_nonneg _

lemma Bf_contAt {σ : ℝ} (hσ : 0 < σ) : ContinuousAt Bf σ := by
  unfold Bf
  have h1 : ContinuousAt (fun x : ℝ => 1 / x) σ :=
    continuousAt_const.div continuousAt_id hσ.ne'
  have h2 : ContinuousAt (fun x : ℝ => Real.log (1 / x)) σ := h1.log (by positivity)
  exact (continuousAt_const.mul (continuousAt_id.mul h2)).sqrt

/-- From a point of the region, a code near it. -/
lemma approx_code2 (R1 R2 d D1 D2 : ℝ) (hmem : (R1, R2, d, D1, D2) ∈ MDRegion) (hd0 : 0 ≤ d) (ρ : ℝ)
    (hρ : 0 < ρ) (hρd : d + 2 * ρ < 1 / 2) :
    ∃ (n K1 K2 : ℕ) (C : MDCode n K1 K2) (d' : ℝ), 0 < n ∧ 0 < d' ∧ d' < 1 / 2 ∧
      |d' - d| < 2 * ρ ∧ C.dist0 ≤ d' ∧
      Real.logb 2 K1 / n + Real.logb 2 K2 / n ≤ R1 + R2 + 2 * ρ ∧
      C.dist1 + C.dist2 ≤ D1 + D2 + 4 * ρ := by
  obtain ⟨b, hb, hdist⟩ := Metric.mem_closure_iff.mp hmem ρ hρ
  obtain ⟨R1', R2', d'', D1', D2'⟩ := b
  have hc1 : |R1 - R1'| < ρ := by
    have : dist R1 R1' ≤ dist (R1, R2, d, D1, D2) (R1', R2', d'', D1', D2') := by
      rw [Prod.dist_eq]; exact le_max_left _ _
    rw [Real.dist_eq] at this; linarith
  have hrest : dist (R2, d, D1, D2) (R2', d'', D1', D2') < ρ := by
    have : dist (R2, d, D1, D2) (R2', d'', D1', D2')
        ≤ dist (R1, R2, d, D1, D2) (R1', R2', d'', D1', D2') := by
      rw [Prod.dist_eq (x := (R1, R2, d, D1, D2))]; exact le_max_right _ _
    linarith
  have hc2 : |R2 - R2'| < ρ := by
    have : dist R2 R2' ≤ dist (R2, d, D1, D2) (R2', d'', D1', D2') := by
      rw [Prod.dist_eq]; exact le_max_left _ _
    rw [Real.dist_eq] at this; linarith
  have hrest2 : dist (d, D1, D2) (d'', D1', D2') < ρ := by
    have : dist (d, D1, D2) (d'', D1', D2') ≤ dist (R2, d, D1, D2) (R2', d'', D1', D2') := by
      rw [Prod.dist_eq (x := (R2, d, D1, D2))]; exact le_max_right _ _
    linarith
  have hc3 : |d - d''| < ρ := by
    have : dist d d'' ≤ dist (d, D1, D2) (d'', D1', D2') := by
      rw [Prod.dist_eq]; exact le_max_left _ _
    rw [Real.dist_eq] at this; linarith
  have hrest3 : dist (D1, D2) (D1', D2') < ρ := by
    have : dist (D1, D2) (D1', D2') ≤ dist (d, D1, D2) (d'', D1', D2') := by
      rw [Prod.dist_eq (x := (d, D1, D2))]; exact le_max_right _ _
    linarith
  have hc4 : |D1 - D1'| < ρ := by
    have : dist D1 D1' ≤ dist (D1, D2) (D1', D2') := by
      rw [Prod.dist_eq]; exact le_max_left _ _
    rw [Real.dist_eq] at this; linarith
  have hc5 : |D2 - D2'| < ρ := by
    have : dist D2 D2' ≤ dist (D1, D2) (D1', D2') := by
      rw [Prod.dist_eq]; exact le_max_right _ _
    rw [Real.dist_eq] at this; linarith
  have hb' : Achievable R1' R2' d'' D1' D2' := hb
  obtain ⟨N0, hN0⟩ := hb' ρ hρ
  obtain ⟨K1, K2, C, hK1, hK2, hD0, hD1, hD2⟩ := hN0 (N0 + 1) (by omega)
  have hn : 0 < N0 + 1 := by omega
  set d' := max d'' 0 + ρ with hd'
  have hdd : |d' - d| < 2 * ρ := by
    have h1 : |max d'' 0 - d| ≤ |d'' - d| := by
      rcases le_total d'' 0 with h | h
      · rw [max_eq_right h, abs_of_nonpos (show (0 : ℝ) - d ≤ 0 by linarith),
          abs_of_nonpos (show d'' - d ≤ 0 by linarith)]; linarith
      · rw [max_eq_left h]
    have h2 : |d' - d| ≤ |max d'' 0 - d| + ρ := by
      rw [hd']; calc |max d'' 0 + ρ - d| = |(max d'' 0 - d) + ρ| := by ring_nf
        _ ≤ |max d'' 0 - d| + |ρ| := abs_add_le _ _
        _ = |max d'' 0 - d| + ρ := by rw [abs_of_pos hρ]
    rw [abs_sub_comm] at hc3
    linarith
  have hd'0 : 0 < d' := by have := le_max_right d'' 0; linarith
  have hd'1 : d' < 1 / 2 := by have := (abs_lt.mp hdd).2; linarith
  have hdist0 : C.dist0 ≤ d' := by have := le_max_left d'' 0; linarith
  have hr1 := logb_le_rate (N0 + 1) K1 hn C.K1_pos R1' hK1
  have hr2 := logb_le_rate (N0 + 1) K2 hn C.K2_pos R2' hK2
  refine ⟨N0 + 1, K1, K2, C, d', hn, hd'0, hd'1, hdd, hdist0, ?_, ?_⟩
  · have := (abs_lt.mp hc1).1; have := (abs_lt.mp hc2).1; linarith
  · have := (abs_lt.mp hc4).1; have := (abs_lt.mp hc5).1; linarith

/-- The region version of `code_bound2`, with slack `τ` in the excess. -/
theorem region_bound2 (hC : LowerEnvelopeAttained) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1 / 2)
    (ε γ : ℝ) (hε : 0 < ε) (hγ0 : 0 < γ) (hγ : CellBound ε γ) (σ τ : ℝ) (hσ : 0 < σ)
    (hτ : 0 < τ) (hστ : σ + τ ≤ 1 / 4) (R1 R2 D1 D2 : ℝ) (hmem : (R1, R2, d, D1, D2) ∈ MDRegion)
    (hR : R1 + R2 ≤ 1 - InfoTheory.binaryEntropy d + σ) :
    2 * Dstar d - (D1 + D2) ≤ Phi2 d ε γ (σ + τ) := by
  apply le_of_forall_pos_le_add
  intro e he
  have hAd : 0 < Ad d := by unfold Ad; linarith
  obtain ⟨ρh, hρh, hcont⟩ := binaryEntropy_cont d (τ / 2) (by positivity)
  set ρ := min (min (e / 16) (ρh / 4)) (min ((1 - 2 * d) / 16) (τ / 4)) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by linarith) (by positivity))
  have hρ1 : ρ ≤ e / 16 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ ρh / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ3 : ρ ≤ (1 - 2 * d) / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ4 : ρ ≤ τ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨n, K1, K2, C, d', hn, hd'0, hd'1, hdd, hdist0, hrate, hD⟩ :=
    approx_code2 R1 R2 d D1 D2 hmem hd0 ρ hρ0 (by linarith)
  have hh := hcont d' hd'0.le (by linarith) hd0 (by linarith) (by linarith)
  have hA : Ad d ≤ 2 * Ad d' := by
    unfold Ad; have := (abs_lt.mp hdd).2; linarith
  have hσc : Real.logb 2 K1 / n + Real.logb 2 K2 / n - 1 + InfoTheory.binaryEntropy d'
      ≤ σ + τ := by
    have := (abs_lt.mp hh).2; linarith
  have hb := code_bound2 hC C hn d d' hd1 hd'0 hd'1 hA hdist0 ε γ hε hγ0 hγ (σ + τ)
    (by linarith) hστ hσc
  have hsC := sC_bounds
  have hDs : 2 * Dstar d ≤ 2 * d' + Ad d' * sC + 4 * ρ := by
    unfold Dstar Ad
    have h1 : d - d' ≤ 2 * ρ := by have := (abs_lt.mp hdd).1; linarith
    have h2 : (d - d') * (1 - sC) ≤ 2 * ρ * (1 - sC) :=
      mul_le_mul_of_nonneg_right h1 (by linarith [hsC.2])
    have h3 : 0 ≤ ρ * sC := mul_nonneg hρ0.le (by linarith [hsC.1])
    nlinarith
  linarith

/-- The asymptotic comparison of `Φ` with the target. -/
theorem asym_real (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1 / 2) (ε γ : ℝ) (hε : 0 < ε) (hγ0 : 0 < γ) :
    ∃ σ0 : ℝ, 0 < σ0 ∧ σ0 ≤ 1 / 4 ∧ ∀ σ, 0 < σ → σ ≤ σ0 →
      Phi2 d (kappaC * ε / 4) γ σ ≤ 2 * (1 + ε) * Bf σ := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hAd : 0 < Ad d := by unfold Ad; linarith
  have hk := kappaC_pos
  have hc2 : 0 < c2c d γ := by unfold c2c; have := mul_pos hAd b0C_pos; positivity
  have hK3 : 0 < 4 * K2c γ + 1 := by have := K2c_pos hγ0; linarith
  have hc1 := c1c_pos hd1
  have hK2 := K2c_pos hγ0
  have hkε : 0 < kappaC * ε / 2 := by positivity
  set r1 := kappaC * ε / (4 * c2c d γ) with hr1
  have hr10 : 0 < r1 := by positivity
  set ℓ1 := (2 * kappaC * (1 + ε / 2) + (4 * K2c γ + 1)) / (kappaC * ε / 2) with hℓ1
  set ℓ2 := 4 * c1c d ^ 2 / (ε ^ 2 * kappaC * Real.log 2) with hℓ2
  set ℓs := max ℓ1 ℓ2 with hℓs
  have hℓs0 : 0 ≤ ℓs := (le_of_lt (by positivity : (0 : ℝ) < ℓ1)).trans (le_max_left _ _)
  set σ0 := min (1 / 4) (min (r1 ^ 4) (Real.exp (-ℓs) ^ 2)) with hσ0
  have hσ00 : 0 < σ0 := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨σ0, hσ00, min_le_left _ _, fun σ hσ hσle => ?_⟩
  have hσ1 : σ ≤ r1 ^ 4 := hσle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hσ2 : σ ≤ Real.exp (-ℓs) ^ 2 := hσle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hσ3 : σ ≤ 1 / 4 := hσle.trans (min_le_left _ _)
  unfold Phi2
  set δ := Real.sqrt σ with hδ
  have hδ0 : 0 < δ := Real.sqrt_pos.mpr hσ
  have hδsq : δ ^ 2 = σ := Real.sq_sqrt hσ.le
  have hδ1 : δ ≤ r1 ^ 2 := by
    have e4 : (r1 ^ 2) ^ 2 = r1 ^ 4 := by ring
    have : Real.sqrt σ ≤ Real.sqrt ((r1 ^ 2) ^ 2) := Real.sqrt_le_sqrt (by linarith)
    rwa [Real.sqrt_sq (by positivity)] at this
  have hδ2 : δ ≤ Real.exp (-ℓs) := by
    have : Real.sqrt σ ≤ Real.sqrt (Real.exp (-ℓs) ^ 2) := Real.sqrt_le_sqrt hσ2
    rwa [Real.sqrt_sq (by positivity)] at this
  have hrδ : Real.sqrt δ ≤ r1 := by
    have : Real.sqrt δ ≤ Real.sqrt (r1 ^ 2) := Real.sqrt_le_sqrt hδ1
    rwa [Real.sqrt_sq hr10.le] at this
  set ℓ := Real.log (1 / δ) with hℓ
  have hℓge : ℓs ≤ ℓ := by
    rw [hℓ, one_div, Real.log_inv]
    have := Real.log_le_log hδ0 hδ2
    rw [Real.log_exp] at this
    linarith
  have hℓ1' : ℓ1 ≤ ℓ := (le_max_left _ _).trans hℓge
  have hℓ2' : ℓ2 ≤ ℓ := (le_max_right _ _).trans hℓge
  have hℓ0 : 0 ≤ ℓ := hℓs0.trans hℓge
  -- `E* ≤ κ (1 + ε) ℓ`
  have hE : Estar d (kappaC * ε / 4) γ δ ≤ kappaC * (1 + ε) * ℓ := by
    unfold Estar
    rw [← hℓ]
    have h1 : c2c d γ * Real.sqrt δ ≤ kappaC * ε / 4 := by
      have := mul_le_mul_of_nonneg_left hrδ hc2.le
      have e : c2c d γ * r1 = kappaC * ε / 4 := by
        rw [hr1]; first | (field_simp; done) | (field_simp; ring)
      linarith
    have h2 : (kappaC + kappaC * ε / 4 + c2c d γ * Real.sqrt δ) * (2 + ℓ)
        ≤ kappaC * (1 + ε / 2) * (2 + ℓ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h3 : 2 * kappaC * (1 + ε / 2) + (4 * K2c γ + 1) ≤ kappaC * ε / 2 * ℓ := by
      have := mul_le_mul_of_nonneg_left hℓ1' hkε.le
      rw [hℓ1, mul_div_cancel₀ _ hkε.ne'] at this
      linarith
    nlinarith
  -- the two square roots
  set W := Real.sqrt (kappaC * Real.log 2 * ℓ) with hW
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  have hWsq : W ^ 2 = kappaC * Real.log 2 * ℓ := Real.sq_sqrt (by positivity)
  have hs1 : Real.sqrt (Real.log 2 * Estar d (kappaC * ε / 4) γ δ) ≤ (1 + ε / 2) * W := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, hWsq]
    have : Real.log 2 * Estar d (kappaC * ε / 4) γ δ ≤ Real.log 2 * (kappaC * (1 + ε) * ℓ) :=
      mul_le_mul_of_nonneg_left hE hl2.le
    have h4 : 0 ≤ ε ^ 2 / 4 * (kappaC * Real.log 2 * ℓ) := by positivity
    nlinarith
  have hs2 : c1c d ≤ ε / 2 * W := by
    rw [← Real.sqrt_sq hc1.le, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ε / 2 * W)]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, hWsq]
    have := mul_le_mul_of_nonneg_left hℓ2' (by positivity : (0 : ℝ) ≤ ε ^ 2 * kappaC * Real.log 2)
    rw [hℓ2, mul_div_cancel₀ _ (by positivity)] at this
    nlinarith
  -- the target
  have hBf : Bf σ = δ / 2 * W := by
    unfold Bf
    have hlog : Real.log (1 / σ) = 2 * ℓ := by
      rw [← hδsq, hℓ, show 1 / δ ^ 2 = (1 / δ) ^ 2 by ring, Real.log_pow]; push_cast; ring
    rw [hlog, ← hδsq, hW]
    rw [show kappaC * Real.log 2 / 8 * (δ ^ 2 * (2 * ℓ)) = (δ / 2) ^ 2 * (kappaC * Real.log 2 * ℓ)
      by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [hBf]
  have : δ * (Real.sqrt (Real.log 2 * Estar d (kappaC * ε / 4) γ δ) + c1c d)
      ≤ δ * ((1 + ε / 2) * W + ε / 2 * W) := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
  linarith

/-- **Theorem 2, upper bound.** `G_d(σ) ≤ (1 + o(1)) √((κ ln 2/8) σ ln(1/σ))` as `σ ↓ 0`. -/
theorem asym_upper (hC : LowerEnvelopeAttained) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1 / 2) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ σ0 > 0, ∀ σ, 0 < σ → σ < σ0 →
      Gd d σ ≤ (1 + ε) * Real.sqrt (kappaC * Real.log 2 / 8 * (σ * Real.log (1 / σ))) := by
  have hk := kappaC_pos
  obtain ⟨γ, hγ0, -, hγ⟩ := cell_bound (kappaC * ε / 4) (by positivity)
  obtain ⟨σ0, hσ00, hσ01, hσ0⟩ := asym_real d hd0 hd1 ε γ hε hγ0
  refine ⟨σ0, hσ00, fun σ hσ hσσ => ?_⟩
  show Gd d σ ≤ (1 + ε) * Bf σ
  apply Real.sSup_le _ (mul_nonneg (by linarith) (Bf_nonneg σ))
  rintro g ⟨R1, R2, D1, D2, hmem, hR, rfl⟩
  -- for every slack `τ`
  have hτ : ∀ τ, 0 < τ → σ + τ ≤ σ0 → 2 * Dstar d - (D1 + D2) ≤ 2 * (1 + ε) * Bf (σ + τ) := by
    intro τ hτ hστ
    have h1 := region_bound2 hC d hd0 hd1 (kappaC * ε / 4) γ (by positivity) hγ0 hγ σ τ hσ hτ
      (hστ.trans hσ01) R1 R2 D1 D2 hmem hR
    exact h1.trans (hσ0 (σ + τ) (by linarith) hστ)
  -- continuity of the target
  have key : ∀ e > 0, 2 * Dstar d - (D1 + D2) ≤ 2 * (1 + ε) * Bf σ + e := by
    intro e he
    obtain ⟨r, hr, hcont⟩ := Metric.continuousAt_iff.mp (Bf_contAt hσ) (e / (2 * (1 + ε)))
      (by positivity)
    set τ := min (r / 2) ((σ0 - σ) / 2) with hτdef
    have hτ0 : 0 < τ := lt_min (by positivity) (by linarith)
    have hτ1 : τ ≤ r / 2 := min_le_left _ _
    have hτ2 : τ ≤ (σ0 - σ) / 2 := min_le_right _ _
    have h1 := hτ τ hτ0 (by linarith)
    have h2 := hcont (x := σ + τ) (by rw [Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith)
    rw [Real.dist_eq] at h2
    have h3 : Bf (σ + τ) ≤ Bf σ + e / (2 * (1 + ε)) := by linarith [(abs_lt.mp h2).2]
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * (1 + ε))
    have e2 : 2 * (1 + ε) * (Bf σ + e / (2 * (1 + ε))) = 2 * (1 + ε) * Bf σ + e := by
      first | (field_simp; done) | (field_simp; ring)
    linarith
  have := le_of_forall_pos_le_add key
  unfold Dstar at this ⊢
  linarith

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

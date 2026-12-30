import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.CitedCoding

/-! The operational exterior gap theorem from the Gaussian rate bounds. -/

noncomputable section

open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

private theorem gaussian_rate_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ gaussianRate q :=
  div_nonneg (Real.log_nonneg (le_add_of_nonneg_right hq))
    (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))

private theorem decode_forward_nonneg {a s P : ℝ} (hs : 0 ≤ s) (hP : 0 ≤ P) :
    0 ≤ decodeForwardRate a s P := by
  by_cases hSat : a ^ 2 ≤ 1 + s ^ 2
  · rw [decode_forward_at_zero hP hSat]
    exact gaussian_rate_nonneg (mul_nonneg (sq_nonneg _) hP)
  · have ha₀ : 1 < a ^ 2 := by nlinarith only [lt_of_not_ge hSat, sq_nonneg s]
    have hAbs : 1 < |a| := (sq_lt_sq₀ zero_le_one (abs_nonneg _)).mp (by simpa only [one_pow, sq_abs])
    have hSat' : s ^ 2 ≤ |a| ^ 2 - 1 := by rw [sq_abs]; linarith
    have hEqual : decodeForwardRate a s P = decodeForwardRate |a| s P := by
      unfold decodeForwardRate relaySnr
      simp only [sq_abs]
    rw [hEqual, decode_forward_at_crossing hAbs hs hSat' hP]
    have ⟨hρ, _⟩ := crossingCorrelation_spec hAbs hs hSat'
    exact gaussian_rate_nonneg (mul_nonneg (relaySnr_nonneg _ ⟨hρ.1, hρ.2.le⟩) hP)

private theorem compress_forward_nonneg (a s : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ compressForwardRate a s P := by
  unfold compressForwardRate
  apply gaussian_rate_nonneg
  positivity

private theorem egn_rate_nonneg {a b P₁ P₂ : ℝ} (hb : 0 ≤ b) (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂) :
    0 ≤ egnRate a b P₁ P₂ := by
  let t : EgnTuple := ⟨0, 0, 0, 0, 1, 0⟩
  have ht : t.Feasible a b P₁ P₂ := by
    norm_num [t, EgnTuple.Feasible, EgnTuple.F, EgnTuple.G, EgnTuple.w, EgnTuple.residual,
      EgnTuple.firstBound, EgnTuple.secondBound, EgnTuple.quadraticLead, EgnTuple.quadraticLinear, hP₁.le, hP₂]
  have h := le_csSup (egn_objectives_bddAbove (a := a) hb hP₁)
    (Set.mem_image_of_mem (fun t : EgnTuple ↦ t.objective a / (2 * Real.log 2)) ht)
  simpa [t, EgnTuple.objective, EgnTuple.F, EgnTuple.w, EgnTuple.residual, egnRate] using h

/-- All cited operational bounds transported to real-valued rates. -/
theorem gaussian_relay_real_rate_bounds (hDF : GaussianDecodeForwardAchievable)
    (hCF : GaussianCompressForwardAchievable) (hEGN : GaussianEgnConverse)
    (hBC : GaussianCutsetConverse) {a b P₁ P₂ : ℝ}
    (ha : 1 < a) (hb : 0 ≤ b) (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂) :
    let C := (relayCapacity a b P₁ P₂).toReal
    let s := relayStrength b P₁ P₂
    decodeForwardRate a s P₁ ≤ C ∧ compressForwardRate a s P₁ ≤ C ∧
      C ≤ egnRate a b P₁ P₂ ∧ C ≤ gaussianRate ((1 + a ^ 2) * P₁) := by
  intro C s
  have ha₀ : 0 < a := by linarith
  have hBroadcast := (hBC ha₀ hb hP₁ hP₂).trans (ENNReal.ofReal_le_ofReal (gaussian_cutset_le_broadcast hP₁.le))
  have hFin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBroadcast
  have hs : 0 ≤ s := mul_nonneg hb (Real.sqrt_nonneg _)
  have h₁ := ENNReal.toReal_mono hFin (hDF ha₀ hb hP₁ hP₂)
  have h₂ := ENNReal.toReal_mono hFin (hCF ha₀ hb hP₁ hP₂)
  have h₃ := ENNReal.toReal_mono ENNReal.ofReal_ne_top (relay_capacity_le_egn hEGN hBC ha hb hP₁ hP₂)
  have h₄ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBroadcast
  rw [ENNReal.toReal_ofReal (decode_forward_nonneg hs hP₁.le)] at h₁
  rw [ENNReal.toReal_ofReal (compress_forward_nonneg a s hP₁.le)] at h₂
  rw [ENNReal.toReal_ofReal (egn_rate_nonneg hb hP₁ hP₂)] at h₃
  rw [ENNReal.toReal_ofReal (gaussian_rate_nonneg (mul_nonneg (by positivity) hP₁.le))] at h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

/-- The transition-strip part of the exterior capacity-gap theorem. -/
theorem exterior_capacity_gap_transition (hDF : GaussianDecodeForwardAchievable)
    (hCF : GaussianCompressForwardAchievable) (hEGN : GaussianEgnConverse)
    (hBC : GaussianCutsetConverse) {a b P₁ P₂ : ℝ}
    (ha : 1 < a) (hb : 0 ≤ b) (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂)
    (hOutside : thresholdSq a < relayStrength b P₁ P₂ ^ 2)
    (hSat : relayStrength b P₁ P₂ ^ 2 ≤ a ^ 2 - 1) :
    let C := (relayCapacity a b P₁ P₂).toReal
    let s := relayStrength b P₁ P₂
    let df := decodeForwardRate a s P₁
    let upper := gaussianRate (transitionGap a s * P₁ / (1 + relaySnr a (crossingCorrelation a s) * P₁))
    0 ≤ C - df ∧ C - df ≤ upper ∧ egnRate a b P₁ P₂ - df ≤ upper ∧
      upper ≤ gaussianRate (1 / a ^ 6) := by
  intro C s df upper
  have hs : 0 ≤ s := mul_nonneg hb (Real.sqrt_nonneg _)
  have hA : 1 < a ^ 2 := by nlinarith only [ha, sq_nonneg (a - 1)]
  have hμ : 1 - 1 / a ^ 2 ∈ Set.Icc (0 : ℝ) (1 - 1 / a ^ 2) :=
    ⟨sub_nonneg.mpr ((div_le_one (show 0 < a ^ 2 by linarith)).mpr hA.le), le_rfl⟩
  have ⟨hLower, _, hCap, _⟩ := gaussian_relay_real_rate_bounds hDF hCF hEGN hBC ha
    hb hP₁ hP₂
  have hUpper := (sub_le_sub_right (egn_le_weighted_cut ha hb hP₁ hP₂ hμ) df).trans
    (weighted_cut_transition_gap ha hs hP₁ hSat)
  exact ⟨sub_nonneg.mpr hLower, (sub_le_sub_right hCap df).trans hUpper, hUpper,
    transition_gap_uniform ha hs hP₁ hOutside hSat⟩

/-- The high-relay-power part of the exterior capacity-gap theorem. -/
theorem exterior_capacity_gap_high (hDF : GaussianDecodeForwardAchievable)
    (hCF : GaussianCompressForwardAchievable) (hEGN : GaussianEgnConverse)
    (hBC : GaussianCutsetConverse) {a b P₁ P₂ : ℝ}
    (ha : 1 < a) (hb : 0 ≤ b) (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂)
    (hSat : a ^ 2 - 1 < relayStrength b P₁ P₂ ^ 2) :
    let C := (relayCapacity a b P₁ P₂).toReal
    let s := relayStrength b P₁ P₂
    let best := max (decodeForwardRate a s P₁) (compressForwardRate a s P₁)
    0 ≤ C - best ∧ C - best ≤ gaussianRate
      (min (saturationGap a s * P₁ / (1 + a ^ 2 * P₁)) (min (P₁ / (1 + a ^ 2 * P₁))
        (a ^ 2 * P₁ / (1 + (1 + s ^ 2) * P₁)))) := by
  intro C s best
  have hs : 0 ≤ s := mul_nonneg hb (Real.sqrt_nonneg _)
  have hA : 1 < a ^ 2 := by nlinarith only [ha, sq_nonneg (a - 1)]
  have hμ : 1 - 1 / a ^ 2 ∈ Set.Icc (0 : ℝ) (1 - 1 / a ^ 2) :=
    ⟨sub_nonneg.mpr ((div_le_one (show 0 < a ^ 2 by linarith)).mpr hA.le), le_rfl⟩
  have ⟨hLower, hCf, hCap, hBroadcast⟩ := gaussian_relay_real_rate_bounds hDF hCF hEGN hBC
    ha hb hP₁ hP₂
  exact high_relay_gap_of_rate_bounds ha hs hP₁ hSat hLower hCf
    (hCap.trans (egn_le_weighted_cut ha hb hP₁ hP₂ hμ)) hBroadcast

/-- The uniform sub-half-bit bound and the large-relay-power envelope. -/
theorem exterior_capacity_gap_uniform (hDF : GaussianDecodeForwardAchievable)
    (hCF : GaussianCompressForwardAchievable) (hEGN : GaussianEgnConverse)
    (hBC : GaussianCutsetConverse) {a b P₁ P₂ : ℝ}
    (ha : 1 < a) (hb : 0 ≤ b) (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂) :
    let C := (relayCapacity a b P₁ P₂).toReal
    let s := relayStrength b P₁ P₂
    let best := max (decodeForwardRate a s P₁) (compressForwardRate a s P₁)
    C - best < gaussianRate (1 / a ^ 2) ∧ gaussianRate (1 / a ^ 2) < 1 / 2 ∧
      C - best ≤ gaussianRate (a ^ 2 / (1 + s ^ 2)) := by
  intro C s best
  have hA : 1 < a ^ 2 := by nlinarith only [ha, sq_nonneg (a - 1)]
  have hA₀ : 0 < a ^ 2 := by linarith
  have hA₂ : 0 < 1 / a ^ 2 := div_pos zero_lt_one hA₀
  have hDen : 0 < 1 + (1 + s ^ 2) * P₁ := by positivity
  have ⟨_, _, hCap, hBroadcast⟩ := gaussian_relay_real_rate_bounds hDF hCF hEGN hBC
    ha hb hP₁ hP₂
  have hDf : C - best ≤ C - decodeForwardRate a s P₁ := sub_le_sub_left (le_max_left _ _) _
  have hCf : C - best ≤ C - compressForwardRate a s P₁ := sub_le_sub_left (le_max_right _ _) _
  have hEnvelope : C - best ≤ gaussianRate (a ^ 2 / (1 + s ^ 2)) := by
    refine (hCf.trans ((sub_le_sub_right hBroadcast _).trans_eq (broadcast_cut_sub_cf hP₁.le))).trans ?_
    apply gaussianRate_mono (div_nonneg (mul_nonneg hA₀.le hP₁.le) hDen.le)
    apply (div_le_div_iff₀ hDen (show 0 < 1 + s ^ 2 by positivity)).mpr
    nlinarith only [hA₀]
  have hHalf : gaussianRate (1 / a ^ 2) < 1 / 2 := by
    have hp : gaussianRate (1 : ℝ) = 1 / 2 := by
      unfold gaussianRate
      rw [one_add_one_eq_two]
      field_simp [ne_of_gt (Real.log_pos (show (1 : ℝ) < 2 by norm_num))]
    exact (gaussian_rate_lt hA₂.le ((div_lt_one hA₀).mpr hA)).trans_eq hp
  refine ⟨?_, hHalf, hEnvelope⟩
  by_cases hSat : s ^ 2 ≤ a ^ 2 - 1
  · by_cases hExact : s ^ 2 ≤ thresholdSq a
    · have hEq := egn_eq_df_of_threshold ha hb hP₁ hP₂ hExact
      have hZero := sub_nonpos.mpr (hCap.trans_eq hEq)
      refine (hDf.trans hZero).trans_lt ?_
      have hPos := gaussian_rate_lt le_rfl hA₂
      simpa [gaussianRate] using hPos
    · have h := exterior_capacity_gap_transition hDF hCF hEGN hBC ha hb hP₁ hP₂
        (lt_of_not_ge hExact) hSat
      have hA₆ : a ^ 2 < a ^ 6 := by
        have hA₄ : 1 < a ^ 4 := by
          simpa only [one_pow] using pow_lt_pow_left₀ ha zero_le_one (show (4 : ℕ) ≠ 0 by norm_num)
        calc
          _ = a ^ 2 * 1 := by ring
          _ < a ^ 2 * a ^ 4 := mul_lt_mul_of_pos_left hA₄ hA₀
          _ = _ := by ring
      exact ((hDf.trans h.2.1).trans h.2.2.2).trans_lt
        (gaussian_rate_lt (div_nonneg zero_le_one (hA₀.trans hA₆).le)
          (div_lt_div_of_pos_left zero_lt_one hA₀ hA₆))
  · have hSat' : a ^ 2 ≤ 1 + s ^ 2 := by linarith only [lt_of_not_ge hSat]
    have hDfEq := decode_forward_at_zero hP₁.le hSat'
    have hUpper : C - decodeForwardRate a s P₁ ≤ gaussianRate (P₁ / (1 + a ^ 2 * P₁)) := by
      refine (sub_le_sub_right hBroadcast _).trans_eq ?_
      rw [hDfEq, show (1 + a ^ 2) * P₁ = a ^ 2 * P₁ + P₁ by ring,
        gaussian_rate_sub (mul_nonneg hA₀.le hP₁.le) hP₁.le]
    have hd : 0 < 1 + a ^ 2 * P₁ := by positivity
    exact (hDf.trans hUpper).trans_lt (gaussian_rate_lt (div_nonneg hP₁.le hd.le)
      ((div_lt_div_iff₀ hd hA₀).mpr (by nlinarith)))

/-- The capacity and EGN gaps vanish at least quadratically at the exact threshold. -/
theorem exterior_capacity_gap_quadratic (hDF : GaussianDecodeForwardAchievable)
    (hCF : GaussianCompressForwardAchievable) (hEGN : GaussianEgnConverse)
    (hBC : GaussianCutsetConverse) {a : ℝ} (ha : 1 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {b P₁ P₂ : ℝ}, 0 ≤ b → 0 < P₁ → 0 ≤ P₂ →
      let s := relayStrength b P₁ P₂
      thresholdSq a < s ^ 2 → s ^ 2 ≤ a ^ 2 - 1 →
      let cap := (relayCapacity a b P₁ P₂).toReal
      let df := decodeForwardRate a s P₁
      cap - df ≤ K * (s - Real.sqrt (thresholdSq a)) ^ 2 ∧
        egnRate a b P₁ P₂ - df ≤ K * (s - Real.sqrt (thresholdSq a)) ^ 2 := by
  obtain ⟨k, hk, hQuad⟩ := transition_gap_quadratic ha
  let L := 2 * Real.log 2
  have hL : 0 < L := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  refine ⟨k / L, div_nonneg hk hL.le, ?_⟩
  intro b P₁ P₂ hb hP₁ hP₂ s hOutside hSat cap df
  let q := relaySnr a (crossingCorrelation a s)
  let δ := transitionGap a s
  have hs : 0 ≤ s := mul_nonneg hb (Real.sqrt_nonneg _)
  have hOutside' : Real.sqrt (thresholdSq a) ≤ s := Real.sqrt_le_left hs |>.mpr hOutside.le
  have hδ : 0 ≤ δ := div_nonneg (sq_nonneg _)
    (mul_nonneg (pow_nonneg (by linarith) _) (sub_nonneg.mpr (by nlinarith only [ha, sq_nonneg (a - 1)])))
  have ⟨hρ, hCross, _⟩ := crossingCorrelation_spec ha hs hSat
  have hq : 1 ≤ q := by
    rw [show q = destinationSnr s (crossingCorrelation a s) from hCross]
    unfold destinationSnr
    nlinarith only [sq_nonneg s, mul_nonneg hs hρ.1]
  have hDen : 0 < 1 + q * P₁ := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (zero_le_one.trans hq) hP₁.le)
  have hRatio : δ * P₁ / (1 + q * P₁) ≤ δ := by
    apply (div_le_iff₀ hDen).mpr
    have h := mul_le_mul_of_nonneg_right hq hP₁.le
    nlinarith only [hδ, mul_le_mul_of_nonneg_left h hδ]
  have hRate : gaussianRate (δ * P₁ / (1 + q * P₁)) ≤ (k / L) *
      (s - Real.sqrt (thresholdSq a)) ^ 2 := by
    let x := δ * P₁ / (1 + q * P₁)
    have hx : 0 ≤ x := div_nonneg (mul_nonneg hδ hP₁.le) hDen.le
    have hLog : Real.log (1 + x) ≤ x := by
      simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)
    change Real.log (1 + x) / L ≤ _
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hLog.trans (hRatio.trans (hQuad s hOutside' hSat))) hL.le
  have ⟨_, hCap, hEgn, _⟩ := exterior_capacity_gap_transition hDF hCF hEGN hBC ha hb hP₁ hP₂
    hOutside hSat
  exact ⟨hCap.trans hRate, hEgn.trans hRate⟩

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

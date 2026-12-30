import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BoxEnergyPrimal
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.ChristoffelDarboux
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.DualConcentration
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.DualShellBound

/-! # Dual converse for the exact asymptotic Delsarte energy -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Filter Set
open scoped Topology

private theorem tendsto_log2_succ_div_nat :
    Tendsto (fun n : ℕ => log2 ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSucc := tendsto_atTop_add_const_right atTop (1 : ℝ) hNat
  have h := ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hSucc).div_const
    (Real.log 2)
  simpa only [Function.comp_apply, pow_one, one_mul, add_neg_cancel_right, zero_div,
    log2, div_right_comm] using h

private theorem exists_rate_between_away_from_half {a b : ℝ} (h : a < b) :
    ∃ r : ℝ, a < r ∧ r < b ∧ r ≠ 1 / 2 := by
  obtain ⟨r, har, hrb⟩ := exists_between h
  by_cases hr : r = 1 / 2
  · obtain ⟨s, has, hsr⟩ := exists_between har
    exact ⟨s, has, hsr.trans hrb, (hsr.trans_eq hr).ne⟩
  · exact ⟨r, har, hrb, hr⟩

/-- For any cutoff just above both relevant distances, the available dual
certificates bound the normalized logarithm eventually. -/
theorem eventually_SD_exponent_lt_of_hard_dual (H : SalmonHypothesisH1)
    (H₂ : SalmonHypothesisH2 H) {z R d t : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (hR0 : 0 < R) (hR1 : R < 1)
    (hd : max (qParam z) (H.dInv R) < d) (hd1 : d < 1 / 2)
    (hW : ∀ r σ : ℝ, 0 < r → r < 1 → r ≠ 1 / 2 → 0 ≤ σ →
      H.W r σ ≤ Real.log (Real.cosh σ + (1 - 2 * H.dInv r) * Real.sinh σ))
    (ht : Gz z d - R < t) :
    ∀ᶠ n : ℕ in atTop, -(1 / (n : ℝ)) * log2 (SD n (Mn n R : ℝ) z) < t := by
  have hq0 := qParam_pos hz0
  have hqd := (le_max_left _ _).trans_lt hd
  have hId := (le_max_right _ _).trans_lt hd
  have hd0 := hq0.trans hqd
  have hdMem : d ∈ Icc 0 (1 / 2) := ⟨hd0.le, hd1.le⟩
  have hqMem : qParam z ∈ Icc 0 (1 / 2) := ⟨hq0.le, (hqd.trans hd1).le⟩
  obtain ⟨hI0, hI1⟩ := H.dInv_mem R hR0 hR1
  have hJ0 : 0 < H.J d := by
    simpa only [H.J_half] using H.J_strictAnti hdMem ⟨by norm_num, le_rfl⟩ hd1
  have hJR : H.J d < R := by
    simpa only [H.J_dInv R hR0 hR1] using H.J_strictAnti ⟨hI0.le, hI1.le⟩ hdMem hId
  have hJq := H.J_strictAnti hqMem hdMem hqd
  obtain ⟨r, hJr, hr, hrhalf⟩ := exists_rate_between_away_from_half (lt_min hJR hJq)
  have hr0 := hJ0.trans hJr
  have hr1 := (hr.trans_le (min_le_left _ _)).trans hR1
  obtain ⟨ha0, ha1⟩ := H.dInv_mem r hr0 hr1
  have haMem : H.dInv r ∈ Icc 0 (1 / 2) := ⟨ha0.le, ha1.le⟩
  have hqa : qParam z ≤ H.dInv r := by
    by_contra! h
    have h' := H.J_strictAnti haMem hqMem h
    rw [H.J_dInv r hr0 hr1] at h'
    exact (not_lt_of_ge (hr.trans_le (min_le_right _ _)).le) h'
  have had : H.dInv r ≤ d := by
    by_contra! h
    have h' := H.J_strictAnti hdMem haMem h
    rw [H.J_dInv r hr0 hr1] at h'
    exact (not_lt_of_ge hJr.le) h'
  obtain ⟨c, hC, hEval, hNorm⟩ := salmon_hard_dual_with_subexponential_norm H H₂ hd0 hd1
  let g (n : ℕ) (i : Fin (n + 1)) := ∑ j, c n j * krawtchoukNorm n j.1 i.1
  let L (n : ℕ) := ∑ i, binomWeight n i.1 * |g n i|
  let error (n : ℕ) := (1 / (n : ℝ)) * log2 (L n) +
    log2 ((n : ℝ) + 1) / (n : ℝ) + 2 / (n : ℝ)
  have hError : Tendsto error atTop (𝓝 0) := by
    have h := (hNorm.add tendsto_log2_succ_div_nat).add (tendsto_const_div_atTop_nhds_zero_nat 2)
    simpa only [add_zero] using h
  have hEvalPlus : Tendsto (fun n : ℕ => (1 / (n : ℝ)) * log2 (g n 0) + 1 / (n : ℝ))
      atTop (𝓝 (H.J d)) := by
    simpa only [g, Fin.val_zero, add_zero] using hEval.add (tendsto_const_div_atTop_nhds_zero_nat 1)
  have hBoxes := box_capped_spectra H.boxConcentration hR0 hR1 (half_pos hI0)
    (by linarith : H.dInv R / 2 < H.dInv R)
  filter_upwards [hC, hEval.eventually (Iio_mem_nhds hJr),
    hEvalPlus.eventually (Iio_mem_nhds hJR), hError.eventually (Iio_mem_nhds (sub_pos.mpr ht)),
    hBoxes, eventually_gt_atTop (0 : ℕ)] with n hc hSmall hMargin hErr hBox hn
  obtain ⟨A₀, hA₀, _, _⟩ := hBox
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnInv : (1 / (n : ℝ)) * (n : ℝ) = 1 := by field_simp
  let M : ℝ := Mn n R
  let B : ℝ := ((n : ℝ) + 1) * L n * (2 : ℝ) ^ ((n : ℝ) * Gz z d)
  have hM : (2 : ℝ) ^ ((n : ℝ) * R) ≤ M := Nat.le_ceil _
  have hMean : ∑ i, binomWeight n i.1 * g n i = 1 :=
    normalized_krawtchouk_polynomial_mean (c n) hc.1
  have hL1 : 1 ≤ L n := by
    rw [← hMean]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_abs_self _)
      (by unfold binomWeight; positivity)
  have hL0 := zero_lt_one.trans_le hL1
  have hB : 0 < B := by dsimp [B]; positivity
  have hG0 : 0 < g n 0 := by
    have hP (j : Fin (n + 1)) : krawtchoukNorm n j.1 0 = 1 := by
      simp [krawtchoukNorm_zero, Nat.le_of_lt_succ j.2]
    change 0 < ∑ j : Fin (n + 1), c n j * krawtchoukNorm n j.1 0
    simp only [hP, mul_one]
    have h := Finset.single_le_sum (s := Finset.univ) (f := c n)
      (fun j _ => hc.2.1 j) (Finset.mem_univ 0)
    rw [hc.1] at h
    exact zero_lt_one.trans_le h
  have hRate : (1 / (n : ℝ)) * log2 (g n 0 / L n) ≤ r := by
    rw [log2_div hG0.ne' hL0.ne']
    have hLog := log2_le_log2 zero_lt_one hL1
    rw [log2_one] at hLog
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ hLog) (by positivity)).trans hSmall.le
  have hHalf : 2 * g n 0 ≤ M := by
    apply le_trans _ hM
    by_contra! h
    have hLog := log2_lt_log2 (Real.rpow_pos_of_pos (by norm_num) _) h
    rw [log2_rpow (by norm_num), log2_two, mul_one, log2_mul (by norm_num) hG0.ne', log2_two] at hLog
    change (1 / (n : ℝ)) * log2 (g n 0) + 1 / (n : ℝ) < R at hMargin
    nlinarith only [hMargin, mul_lt_mul_of_pos_left hLog (one_div_pos.mpr hn'),
      congrArg (fun a : ℝ => a * R) hnInv]
  have hLower : M / (4 * B) ≤ SD n M z := by
    unfold SD
    have hFeasible : {e : ℝ | ∃ A : Fin (n + 1) → ℝ,
        DelsarteFeasible n M A ∧ e = delsarteEnergy z A}.Nonempty :=
      ⟨delsarteEnergy z A₀, A₀, hA₀, rfl⟩
    apply le_csInf hFeasible
    rintro _ ⟨A, hA, rfl⟩
    have hFinite := cd_dual_energy_finite hz0 hB.le hA hc.2.1 hc.2.2 (by
      intro i hi0 hi
      refine (div_le_div_of_nonneg_right (le_abs_self _) (pow_nonneg hz0.le _)).trans ?_
      exact hard_dual_shell_ratio_le hn H hz0 hz1 hr0 hr1 hqa had hd1
        (fun σ hσ => hW r σ hr0 hr1 hrhalf hσ) (c n) hc.1 hc.2.1 i hi0 hi hL0 hRate)
    rw [hc.1, mul_one] at hFinite
    change M ≤ g n 0 + 2 * B * delsarteEnergy z A at hFinite
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hM0 : 0 < M := (Real.rpow_pos_of_pos (by norm_num) _).trans_le hM
  have hLog := log2_le_log2 (div_pos hM0 (by positivity)) hLower
  have hLogM := log2_le_log2 (Real.rpow_pos_of_pos (by norm_num) _) hM
  rw [log2_rpow (by norm_num), log2_two, mul_one] at hLogM
  have hLogB : log2 (4 * B) = 2 + log2 ((n : ℝ) + 1) + log2 (L n) +
      (n : ℝ) * Gz z d := by
    have h4 : log2 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log2_pow, log2_two]
      norm_num
    dsimp only [B]
    rw [log2_mul (by norm_num) hB.ne', h4, log2_mul (by positivity) (by positivity),
      log2_mul (by positivity) hL0.ne', log2_rpow (by norm_num), log2_two, mul_one]
    ring
  rw [log2_div hM0.ne' (by positivity), hLogB] at hLog
  change error n < t - (Gz z d - R) at hErr
  have hScale := mul_le_mul_of_nonneg_left (hLogM.trans (sub_le_iff_le_add.mp hLog))
    (one_div_nonneg.mpr hn'.le)
  change -(1 / (n : ℝ)) * log2 (SD n M z) < t
  unfold error at hErr
  rw [div_eq_mul_inv (log2 _), div_eq_mul_inv (2 : ℝ)] at hErr
  simp only [one_div] at hErr hScale hnInv ⊢
  nlinarith only [hErr, hScale, congrArg (fun a : ℝ => a * R) hnInv,
    congrArg (fun a : ℝ => a * Gz z d) hnInv]

/-- The full energy limit follows from the printed hard-distance certificates
and the Schwarz–Pick potential bound. -/
theorem box_energy_limit_of_potential (H : SalmonHypothesisH1) (H₂ : SalmonHypothesisH2 H)
    {z R : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hR0 : 0 < R) (hR1 : R < 1)
    (hW : ∀ r σ : ℝ, 0 < r → r < 1 → r ≠ 1 / 2 → 0 ≤ σ →
      H.W r σ ≤ Real.log (Real.cosh σ + (1 - 2 * H.dInv r) * Real.sinh σ)) :
    let value := Gz z (max (qParam z) (H.dInv R)) - R
    Tendsto (fun n : ℕ => -(1 / (n : ℝ)) * log2 (SD n (Mn n R : ℝ) z)) atTop (𝓝 value) ∧
      FD_minus z R = value ∧ FD_plus z R = value := by
  intro value
  obtain ⟨hI0, hI1⟩ := H.dInv_mem R hR0 hR1
  let d₀ := max (qParam z) (H.dInv R)
  have hd₀ : d₀ < 1 / 2 := max_lt (qParam_lt_half hz0 hz1) hI1
  have hCont : Continuous (fun d : ℝ => Gz z d - R) := by
    unfold Gz h2
    fun_prop
  have hContMax : Continuous (fun d : ℝ => Gz z (max (qParam z) d) - R) := by
    exact hCont.comp (continuous_const.max continuous_id)
  have hLim : Tendsto (fun n : ℕ => -(1 / (n : ℝ)) * log2 (SD n (Mn n R : ℝ) z))
      atTop (𝓝 value) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro t ht
      have hLeft : Tendsto (fun d : ℝ => Gz z (max (qParam z) d) - R)
          (𝓝[<] (H.dInv R)) (𝓝 value) :=
        hContMax.continuousAt.continuousWithinAt
      have hNear : ∀ᶠ d in 𝓝[<] (H.dInv R), d ∈ Ioo 0 (H.dInv R) := Ioo_mem_nhdsLT hI0
      obtain ⟨d, hd, htd⟩ := (hNear.and
        (hLeft.eventually (Ioi_mem_nhds ht))).exists
      have hTD : t < Gz z (max (qParam z) d) - R := htd
      have hEventually := box_capped_spectra H.boxConcentration hR0 hR1 hd.1 hd.2
      have hError : Tendsto (fun n : ℕ => Gz z (max (qParam z) d) - R - 1 / (n : ℝ))
          atTop (𝓝 (Gz z (max (qParam z) d) - R)) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := Gz z (max (qParam z) d) - R)).sub
          (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
      filter_upwards [eventually_gt_atTop (0 : ℕ), hEventually,
        hError.eventually (Ioi_mem_nhds hTD)] with n hn ⟨A, hA, hZero, hCap⟩ hApproach
      exact (show t < Gz z (max (qParam z) d) - R - 1 / (n : ℝ) from hApproach).trans_le
        (SD_exponent_bracket_of_box_capped hn hz0 hz1 hR0 hd.1 (by linarith [hd.2]) hA hZero hCap).1
    · intro t ht
      have hRight : Tendsto (fun d : ℝ => Gz z d - R) (𝓝[>] d₀) (𝓝 value) :=
        hCont.continuousAt.continuousWithinAt
      have hNear : ∀ᶠ d in 𝓝[>] d₀, d ∈ Ioo d₀ (1 / 2) := Ioo_mem_nhdsGT hd₀
      obtain ⟨d, hd, hdt⟩ := (hNear.and
        (hRight.eventually (Iio_mem_nhds ht))).exists
      exact eventually_SD_exponent_lt_of_hard_dual H H₂ hz0 hz1 hR0 hR1 hd.1 hd.2 hW hdt
  exact ⟨hLim, hLim.liminf_eq, hLim.limsup_eq⟩

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in [``eventually_SD_exponent_lt_of_hard_dual, ``box_energy_limit_of_potential] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryCompactPhase
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryThresholdCrossing
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryNearThresholdPhase
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryLargeWidth

/-! # The first Poisson threshold and the global binary phase -/

open Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma exists_centered_endpoint_equalizing_weight {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let P := 2 * b * a + a ^ 2
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧
      poissonKL (b ^ 2 + P) (twoPointQ (b ^ 2) P p) = poissonKL (b ^ 2) (twoPointQ (b ^ 2) P p) := by
  intro P
  have hP : 0 < P := by unfold P; positivity
  obtain ⟨p, hp₀, hp₁, _, h⟩ := exists_binary_kkt_maximizer (sq_pos_of_pos hb) hP hP le_rfl
  rcases h with h | ⟨h, _⟩
  · exact ⟨p, hp₀, hp₁, h⟩
  · rw [div_self hP.ne'] at h
    linarith only [h, hp₁]

private lemma centered_shamai_binary_small {a b : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 2) (hb : 1 / 4 ≤ b)
    (opt : ShamaiOptimizer (b ^ 2) (2 * b * a + a ^ 2)) : opt.k = 2 := by
  let P := 2 * b * a + a ^ 2
  have hb' : 0 < b := by linarith only [hb]
  have hP : 0 < P := by unfold P; positivity
  obtain ⟨p, hp₀, hp₁, hpstat⟩ := exists_centered_endpoint_equalizing_weight ha hb'
  have hpeak : P ≤ 2 * Real.sqrt (b ^ 2) := by
    rw [Real.sqrt_sq hb'.le]
    have ha₂ := pow_le_pow_left₀ ha.le ha' 2
    have hmul := mul_le_mul_of_nonneg_left ha' (show 0 ≤ 2 * b by positivity)
    unfold P
    linarith only [ha₂, hmul, hb]
  have hγ := twoPointGamma_nonneg_of_le_two_sqrt (sq_pos_of_pos hb') hP hpeak
  have hcap := (twoPoint_optimality_and_gap (sq_pos_of_pos hb') hP hP le_rfl hp₀ hp₁
    (by rw [div_self hP.ne']; exact hp₁.le) hγ (Or.inl hpstat)).2
  exact (shamaiOptimizer_binary_iff_capacity_eq (sq_pos_of_pos hb') hP hp₀ hp₁ hpstat opt).2 hcap

private lemma centered_shamai_binary_large {a b : ℝ}
    (ha : 6 ≤ a) (hb : 0 < b) (opt : ShamaiOptimizer (b ^ 2) (2 * b * a + a ^ 2)) : opt.k ≠ 2 := by
  intro hbin
  have ha' : 0 < a := by linarith only [ha]
  let P := 2 * b * a + a ^ 2
  obtain ⟨p, hp₀, hp₁, hpstat⟩ := exists_centered_endpoint_equalizing_weight ha' hb
  have hP : b ^ 2 + P = (b + a) ^ 2 := by unfold P; ring
  have hE : centeredPoissonBinaryEndpointDifference b a p = 0 := by
    unfold centeredPoissonBinaryEndpointDifference
    exact sub_eq_zero.mpr (hP ▸ hpstat)
  have hViolate := centered_poisson_binary_large_width_kkt_fail ha hb hp₀ hp₁ (hP ▸ hpstat)
  have hK := (centered_shamaiOptimizer_binary_iff_curve ha' hb hp₀ hp₁ hE opt).1 hbin 0
    ⟨by linarith only [ha'], ha'.le⟩
  dsimp only at hK
  rw [show b + a / 2 + -a / 2 = b by ring] at hK
  simp only [zero_div, add_zero] at hK
  exact hViolate.not_ge hK

private lemma binary_threshold_rate_from_gauss_gap {aStar δ c K ab b : ℝ}
    (haStar : 0 < aStar) (hδ : 0 < δ) (hc : 0 < c) (hK : 0 ≤ K) (hb : 1 ≤ b)
    (hroot : symBinaryGaussContrast aStar = 0)
    (hcont : ContinuousOn symBinaryGaussContrast (Icc (aStar - δ) (aStar + δ)))
    (hder : ∀ x ∈ Ioo (aStar - δ) (aStar + δ),
      HasDerivAt symBinaryGaussContrast (deriv symBinaryGaussContrast x) x ∧
        c ≤ deriv symBinaryGaussContrast x)
    (hab : ab ∈ Icc (aStar - δ) (aStar + δ)) (habPos : 0 < ab)
    (hsmall : |symBinaryGaussContrast ab| ≤ K / b ^ 2) :
    |ab - aStar| ≤ (K / c) / b ^ 2 ∧
      |(2 * ab * b + ab ^ 2) - (2 * aStar * b + aStar ^ 2)| ≤
        ((K / c) * (2 + 2 * aStar + δ)) / b := by
  let H := symBinaryGaussContrast
  have hroot' : H aStar = 0 := hroot
  have hmid : aStar ∈ Icc (aStar - δ) (aStar + δ) := ⟨by linarith only [hδ], by linarith only [hδ]⟩
  have hsmall' : c * |ab - aStar| ≤ |H ab| := by
    rcases lt_trichotomy ab aStar with hablt | rfl | h
    · have hsub : Icc ab aStar ⊆ Icc (aStar - δ) (aStar + δ) := Icc_subset_Icc hab.1 hmid.2
      have hsub' : Ioo ab aStar ⊆ Ioo (aStar - δ) (aStar + δ) := Ioo_subset_Ioo hab.1 hmid.2
      obtain ⟨x, hx, hD⟩ := exists_deriv_eq_slope H hablt (hcont.mono hsub)
        (fun x hx => (hder x (hsub' hx)).1.differentiableAt.differentiableWithinAt)
      have hpos := sub_pos.mpr hablt
      have h := mul_le_mul_of_nonneg_right (hder x (hsub' hx)).2 hpos.le
      change c * (aStar - ab) ≤ deriv H x * (aStar - ab) at h
      rw [hD, div_mul_cancel₀ _ hpos.ne', hroot', zero_sub] at h
      rw [abs_of_neg (sub_neg.mpr hablt)]
      linarith only [h, neg_abs_le (H ab)]
    · simp only [sub_self, abs_zero, mul_zero, abs_nonneg]
    · have hsub : Icc aStar ab ⊆ Icc (aStar - δ) (aStar + δ) := Icc_subset_Icc hmid.1 hab.2
      have hsub' : Ioo aStar ab ⊆ Ioo (aStar - δ) (aStar + δ) := Ioo_subset_Ioo hmid.1 hab.2
      obtain ⟨x, hx, hD⟩ := exists_deriv_eq_slope H h (hcont.mono hsub)
        (fun x hx => (hder x (hsub' hx)).1.differentiableAt.differentiableWithinAt)
      have hpos := sub_pos.mpr h
      have h := mul_le_mul_of_nonneg_right (hder x (hsub' hx)).2 hpos.le
      change c * (ab - aStar) ≤ deriv H x * (ab - aStar) at h
      rw [hD, div_mul_cancel₀ _ hpos.ne', hroot', sub_zero] at h
      rw [abs_of_pos hpos]
      exact h.trans (le_abs_self _)
  have habRate : |ab - aStar| ≤ (K / c) / b ^ 2 :=
    ((le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hsmall'.trans hsmall)).trans_eq (by ring)
  refine ⟨habRate, ?_⟩
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hAb : ab + aStar ≤ (2 * aStar + δ) * b := by
    have hpos : 0 ≤ 2 * aStar + δ := by positivity
    have h := mul_le_mul_of_nonneg_left hb hpos
    linarith only [h, hab.2]
  rw [show (2 * ab * b + ab ^ 2) - (2 * aStar * b + aStar ^ 2) =
    (ab - aStar) * (2 * b + ab + aStar) by ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * b + ab + aStar)]
  calc
    _ ≤ (K / c / b ^ 2) * ((2 + 2 * aStar + δ) * b) :=
      mul_le_mul habRate (by linarith only [hAb]) (by positivity) (by positivity)
    _ = _ := by field_simp [hb0.ne'] <;> ring

set_option maxHeartbeats 2000000 in
/-- The first Poisson transition has a unique binary threshold. The optimized
binary branch has a transverse crossing there, with the two-term physical
amplitude expansion. Existence of the finite KKT optimizer is the cited
Poisson capacity input. -/
theorem centered_poisson_binary_phase_threshold
    (hOpt : ∀ {a b : ℝ}, 0 < a → 0 < b →
      Nonempty (ShamaiOptimizer (b ^ 2) (2 * b * a + a ^ 2))) :
    ∃ aStar δ B Cw CA D T R : ℝ, 0 < aStar ∧ gaussBinaryThresholdMean aStar = 1 / 2 ∧
      0 < δ ∧ 0 < B ∧ 0 ≤ Cw ∧ 0 ≤ CA ∧ 0 ≤ D ∧ 0 ≤ T ∧ 0 ≤ R ∧
      ∀ {b : ℝ}, B ≤ b → ∃ (ab : ℝ) (β : ℝ → ℝ × ℝ),
        let I := Icc (aStar - δ) (aStar + δ)
        let g := centeredBinaryContrastProfile b β
        let f := centeredBinaryTestingDiv b ab (β ab).1
        0 < ab ∧ ab ∈ Ioo (aStar - δ) (aStar + δ) ∧ g ab = 0 ∧
        DifferentiableAt ℝ g ab ∧ 0 < deriv g ab ∧
        |(β ab).1 - 1 / 2| ≤ D / b ∧ |(β ab).2| ≤ T / b ∧
        |deriv g ab - symBinaryGaussContrastWidthSlope ab (β ab).2| ≤ R / b ∧
        deriv f (-ab) < 0 ∧ 0 < deriv f ab ∧ deriv (deriv f) (β ab).2 < 0 ∧
        (∀ x ∈ Icc (-ab) ab, x ≠ -ab → x ≠ (β ab).2 → x ≠ ab → f x < f (-ab)) ∧
        (∀ x ∈ I, ContDiffAt ℝ 2 β x ∧ centeredBinaryStationarity b (x, β x) = (0, 0) ∧
          (β x).1 ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ (β x).2 ∈ Ioo (-x) x) ∧
        (∀ a > 0, ∀ opt : ShamaiOptimizer (b ^ 2) (2 * b * a + a ^ 2), opt.k = 2 ↔ a ≤ ab) ∧
        (∀ a', 0 < a' →
          (∀ a > 0, ∀ opt : ShamaiOptimizer (b ^ 2) (2 * b * a + a ^ 2), opt.k = 2 ↔ a ≤ a') →
          a' = ab) ∧
        (∀ a ∈ I, a ≤ ab →
          dtpcCapNats (b ^ 2) (2 * b * a + a ^ 2) (2 * b * a + a ^ 2) =
          binaryMI (b ^ 2) (2 * b * a + a ^ 2) (β a).1) ∧
        |ab - aStar| ≤ Cw / b ^ 2 ∧
        |(2 * ab * b + ab ^ 2) - (2 * aStar * b + aStar ^ 2)| ≤ CA / b := by
  obtain ⟨aStar, δT, c, haStar, hδT, hlow, hc, hroot, hcont, hder⟩ :=
    symBinaryGaussContrast_transverse_local
  have hRootMean : gaussBinaryThresholdMean aStar = 1 / 2 := by
    have h := hroot
    rw [symBinaryGaussContrast_eq_thresholdMean, mul_eq_zero] at h
    exact sub_eq_zero.mp (h.resolve_left (pow_ne_zero 2 haStar.ne'))
  have hDer : 0 < deriv symBinaryGaussContrast aStar := hc.trans_le
    (hder _ ⟨by linarith only [hδT], by linarith only [hδT]⟩).2
  obtain ⟨Δ, hΔ, hΔa, hNear⟩ := centered_poisson_binary_near_gaussian_iff_central_contrast haStar hroot
  obtain ⟨δ, Bc, K, D, T, R, hδ, hδmin, hδa, hBc, hK, hD, hT, hR, hCross⟩ :=
    centered_poisson_binary_critical_contrast_unique_crossing haStar hroot hDer (lt_min hΔ hδT)
  have hδΔ : δ ≤ Δ := hδmin.trans (min_le_left _ _)
  have hδδT : δ ≤ δT := hδmin.trans (min_le_right _ _)
  obtain ⟨Bn, hBn, hN⟩ := hNear hD hT
  let l := min (1 / 2) ((aStar - δ) / 2)
  let r := max 6 (aStar + δ)
  have hl : 0 < l := lt_min (by norm_num) (half_pos hδa)
  have hla : l ≤ aStar - δ := (min_le_right _ _).trans (by linarith only [hδa])
  have hla' : l ≤ 1 / 2 := min_le_left _ _
  have hra : aStar + δ ≤ r := le_max_right _ _
  have hra' : 6 ≤ r := le_max_left _ _
  obtain ⟨Bl, hBl, hBelow⟩ := centered_poisson_binary_below_gaussian_compact hl hla
    (by linarith only [hδ]) hroot
  obtain ⟨Br, hBr, hAbove⟩ := centered_poisson_binary_above_gaussian_compact haStar
    (by linarith only [hδ]) hra hroot
  let B := max 1 (max (max Bc Bn) (max Bl Br))
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  let Cw := K / c
  let CA := Cw * (2 + 2 * aStar + δT)
  have hCw : 0 ≤ Cw := div_nonneg hK hc.le
  have hCA : 0 ≤ CA := by unfold CA; positivity
  refine ⟨aStar, δ, B, Cw, CA, D, T, R, haStar, hRootMean, hδ, hB, hCw, hCA, hD, hT, hR, fun {b} hb => ?_⟩
  have hb₁ : 1 ≤ b := (le_max_left _ _).trans hb
  have hb' : 0 < b := hB.trans_le hb
  have hbc : Bc ≤ b := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hb
  have hbn : Bn ≤ b := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hb
  have hbl : Bl ≤ b := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hb
  have hbr : Br ≤ b := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hb
  obtain ⟨ab, β, hab, hz, hm, hβ, hdg, hpos, hRRate, hRate, hdata⟩ := hCross hbc
  let I := Icc (aStar - δ) (aStar + δ)
  let g := centeredBinaryContrastProfile b β
  have habI : ab ∈ I := Ioo_subset_Icc_self hab
  have habPos : 0 < ab := hδa.trans hab.1
  have hI : I ⊆ Icc (aStar - Δ) (aStar + Δ) :=
    Icc_subset_Icc (by linarith only [hδΔ]) (by linarith only [hδΔ])
  have hloc (a : ℝ) (ha : a ∈ I) (opt : ShamaiOptimizer (b ^ 2) (2 * b * a + a ^ 2)) :
      opt.k = 2 ↔ g a ≤ 0 := by
    obtain ⟨hZ, hp, ht, hpRate, htRate⟩ := hdata a ha
    exact (hN (hI ha) hbn (Ioo_subset_Icc_self hp) hpRate (Ioo_subset_Icc_self ht) htRate
      (congrArg Prod.fst hZ) (congrArg Prod.snd hZ)).1 opt
  obtain ⟨hZb, hpb, htb, hpRate, htRate⟩ := hdata ab habI
  obtain ⟨_, hleft, hright, hcenter, hstrict⟩ :=
    hN (hI habI) hbn (Ioo_subset_Icc_self hpb) hpRate (Ioo_subset_Icc_self htb) htRate
      (congrArg Prod.fst hZb) (congrArg Prod.snd hZb)
  have hGap : ∀ x ∈ Icc (-ab) ab, x ≠ -ab → x ≠ (β ab).2 → x ≠ ab →
      centeredBinaryTestingDiv b ab (β ab).1 x < centeredBinaryTestingDiv b ab (β ab).1 (-ab) :=
    hstrict (le_of_eq hz)
  have hGlobal (a : ℝ) (ha : 0 < a) (opt : ShamaiOptimizer (b ^ 2) (2 * b * a + a ^ 2)) :
      opt.k = 2 ↔ a ≤ ab := by
    by_cases hL : a < aStar - δ
    · have hbin : opt.k = 2 := by
        by_cases haL : a ≤ l
        · exact centered_shamai_binary_small ha (haL.trans hla') (by linarith only [hb₁]) opt
        · exact hBelow ⟨le_of_not_ge haL, hL.le⟩ hbl opt
      exact ⟨fun _ => hL.le.trans hab.1.le, fun _ => hbin⟩
    by_cases hR : aStar + δ < a
    · have hNot : opt.k ≠ 2 := by
        by_cases haR : r ≤ a
        · exact centered_shamai_binary_large (hra'.trans haR) hb' opt
        · exact hAbove ⟨hR.le, le_of_not_ge haR⟩ hbr opt
      exact ⟨fun h => (hNot h).elim, fun h => (hR.not_ge (h.trans hab.2.le)).elim⟩
    have haI : a ∈ I := ⟨le_of_not_gt hL, le_of_not_gt hR⟩
    rw [hloc a haI opt, ← hz]
    exact hm.le_iff_le haI habI
  have hUnique (a' : ℝ) (ha' : 0 < a')
      (h : ∀ a > 0, ∀ opt : ShamaiOptimizer (b ^ 2) (2 * b * a + a ^ 2),
        opt.k = 2 ↔ a ≤ a') : a' = ab := by
    obtain ⟨o⟩ := hOpt ha' hb'
    obtain ⟨o'⟩ := hOpt habPos hb'
    exact le_antisymm ((hGlobal a' ha' o).1 ((h a' ha' o).2 le_rfl))
      ((h ab habPos o').1 ((hGlobal ab habPos o').2 le_rfl))
  have hLeftCapacity (a : ℝ) (ha : a ∈ I) (hle : a ≤ ab) :
      dtpcCapNats (b ^ 2) (2 * b * a + a ^ 2) (2 * b * a + a ^ 2) =
        binaryMI (b ^ 2) (2 * b * a + a ^ 2) (β a).1 := by
    have haa : 0 < a := hδa.trans_le ha.1
    obtain ⟨opt⟩ := hOpt haa hb'
    have hbin := (hGlobal a haa opt).2 hle
    obtain ⟨hZ, hp, _, _, _⟩ := hdata a ha
    have he := sub_eq_zero.mp (congrArg Prod.fst hZ)
    change poissonKL ((b + a) ^ 2) (twoPointQ (b ^ 2) (2 * b * a + a ^ 2) (β a).1) =
      poissonKL (b ^ 2) (twoPointQ (b ^ 2) (2 * b * a + a ^ 2) (β a).1) at he
    have h := (shamaiOptimizer_binary_iff_capacity_eq (sq_pos_of_pos hb')
      (show 0 < 2 * b * a + a ^ 2 by positivity)
      (by linarith only [hp.1]) (by linarith only [hp.2])
      (show _ = _ from by rw [show b ^ 2 + (2 * b * a + a ^ 2) = (b + a) ^ 2 by ring]; exact he) opt).1 hbin
    exact h
  have hRate' := hRate ab habI
  rw [hz, zero_sub, abs_neg] at hRate'
  have habT : ab ∈ Icc (aStar - δT) (aStar + δT) :=
    ⟨by linarith only [habI.1, hδδT], by linarith only [habI.2, hδδT]⟩
  have hR := binary_threshold_rate_from_gauss_gap haStar hδT hc hK hb₁ hroot hcont hder habT habPos hRate'
  exact ⟨ab, β, habPos, hab, hz, hdg, hpos, hpRate, htRate, hRRate, hleft, hright, hcenter, hGap,
    fun x hx => ⟨hβ x hx, (hdata x hx).1,
    (hdata x hx).2.1, (hdata x hx).2.2.1⟩, hGlobal, hUnique, hLeftCapacity, hR.1, hR.2⟩

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centered_poisson_binary_phase_threshold
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"

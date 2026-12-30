import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.BinaryReduction

/-!
# Proposition 1(b), (c)

* (b) `M_{1/3} = N_{1/3} = max_x f_x(1/3) ∈ [z, z^{2/3}]`,
  `κ_{1/3} = 2 + 3 ln M_{1/3} / (2 d₀) ∈ [1/2, 1]`, hence `κ_bin ∈ [1/2, 1]`.
  The upper bound uses the three-point Hölder (log-convexity) inequality
  `f_x(1/3) ≤ f_x(0⁺)^{1/3} f_x(1/2)^{2/3}`, proved here from the weighted AM–GM inequality.
* (c) If `f_0(s) = f_1(s) = z` for all `s ∈ (0, 1)`, then `κ_u = 1/2` for every `u ∈ (0, 1/2]`
  (the value at `s = 1` follows by continuity of `s ↦ f_x(s)`).
-/

open scoped BigOperators Topology
open Filter

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

variable {d : ℕ} (W : CQChannel Bool d)

/-- Pointwise Hölder identity behind `f(1/3) ≤ f(0⁺)^{1/3} f(1/2)^{2/3}`. -/
lemma term_holder {p q c : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : 0 ≤ c) :
    pw p (2 / 3) * pw q (1 / 3) * c =
      (pw p 1 * pw q 0 * c) ^ (1 / 3 : ℝ) * (pw p (1 / 2) * pw q (1 / 2) * c) ^ (2 / 3 : ℝ) := by
  rcases hp.eq_or_lt with rfl | hp'
  · have : pw 0 1 * pw q 0 * c = 0 := by simp [pw_zero_left]
    rw [this, Real.zero_rpow (by norm_num)]; simp [pw_zero_left]
  rcases hq.eq_or_lt with rfl | hq'
  · have : pw p 1 * pw 0 0 * c = 0 := by simp [pw_zero_left]
    rw [this, Real.zero_rpow (by norm_num)]; simp [pw_zero_left]
  have hp0 : p ≠ 0 := hp'.ne'
  have hq0 : q ≠ 0 := hq'.ne'
  simp only [pw, if_neg hp0, if_neg hq0, Real.rpow_one, Real.rpow_zero, mul_one]
  rw [Real.mul_rpow hp hc, Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hp _)
    (Real.rpow_nonneg hq _)) hc, Real.mul_rpow (Real.rpow_nonneg hp _) (Real.rpow_nonneg hq _),
    ← Real.rpow_mul hp, ← Real.rpow_mul hq]
  have e1 : p ^ (2 / 3 : ℝ) = p ^ (1 / 3 : ℝ) * p ^ (1 / 2 * (2 / 3) : ℝ) := by
    rw [← Real.rpow_add hp']; norm_num
  have e2 : q ^ (1 / 3 : ℝ) = q ^ (1 / 2 * (2 / 3) : ℝ) := by norm_num
  have e3 : c = c ^ (1 / 3 : ℝ) * c ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add' hc (by norm_num)]; norm_num
  rw [e1, e2]
  conv_lhs => rw [e3]
  ring

/-- Three-point Hölder inequality for the Petz–Chernoff moments:
`f(2/3, 1/3) ≤ f(1, 0)^{1/3} f(1/2, 1/2)^{2/3}`. -/
lemma momC_holder (x y : Bool) (hA : 0 < momC W x y 1 0) (hB : 0 < momC W x y (1 / 2) (1 / 2)) :
    momC W x y (2 / 3) (1 / 3) ≤
      momC W x y 1 0 ^ (1 / 3 : ℝ) * momC W x y (1 / 2) (1 / 2) ^ (2 / 3 : ℝ) := by
  set A := momC W x y 1 0
  set B := momC W x y (1 / 2) (1 / 2)
  set K := A ^ (1 / 3 : ℝ) * B ^ (2 / 3 : ℝ)
  have hK : 0 < K := by positivity
  set a : Fin d → Fin d → ℝ := fun r s =>
    pw (eLam W x r) 1 * pw (eLam W y s) 0 * ‖ov W x y r s‖ ^ 2
  set b : Fin d → Fin d → ℝ := fun r s =>
    pw (eLam W x r) (1 / 2) * pw (eLam W y s) (1 / 2) * ‖ov W x y r s‖ ^ 2
  have ha : ∀ r s, 0 ≤ a r s := fun r s =>
    mul_nonneg (mul_nonneg (pw_nonneg (eLam_nonneg W _ _) _) (pw_nonneg (eLam_nonneg W _ _) _))
      (sq_nonneg _)
  have hb : ∀ r s, 0 ≤ b r s := fun r s =>
    mul_nonneg (mul_nonneg (pw_nonneg (eLam_nonneg W _ _) _) (pw_nonneg (eLam_nonneg W _ _) _))
      (sq_nonneg _)
  have hpt : ∀ r s, pw (eLam W x r) (2 / 3) * pw (eLam W y s) (1 / 3) * ‖ov W x y r s‖ ^ 2 ≤
      K * ((1 / 3) * (a r s / A) + (2 / 3) * (b r s / B)) := by
    intro r s
    rw [term_holder (eLam_nonneg W _ _) (eLam_nonneg W _ _) (sq_nonneg _)]
    have h1 : a r s = A * (a r s / A) := by field_simp
    have h2 : b r s = B * (b r s / B) := by field_simp
    have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / 3) (w₂ := 2 / 3)
      (p₁ := a r s / A) (p₂ := b r s / B) (by norm_num) (by norm_num)
      (div_nonneg (ha r s) hA.le) (div_nonneg (hb r s) hB.le) (by norm_num)
    change a r s ^ (1 / 3 : ℝ) * b r s ^ (2 / 3 : ℝ) ≤ _
    rw [h1, h2, Real.mul_rpow hA.le (div_nonneg (ha r s) hA.le),
      Real.mul_rpow hB.le (div_nonneg (hb r s) hB.le)]
    rw [← h1, ← h2]
    calc A ^ (1 / 3 : ℝ) * (a r s / A) ^ (1 / 3 : ℝ) * (B ^ (2 / 3 : ℝ) * (b r s / B) ^ (2 / 3 : ℝ))
        = K * ((a r s / A) ^ (1 / 3 : ℝ) * (b r s / B) ^ (2 / 3 : ℝ)) := by simp only [K]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgm hK.le
  unfold momC
  calc ∑ r, ∑ s, pw (eLam W x r) (2 / 3) * pw (eLam W y s) (1 / 3) * ‖ov W x y r s‖ ^ 2
      ≤ ∑ r, ∑ s, K * ((1 / 3) * (a r s / A) + (2 / 3) * (b r s / B)) :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => hpt r s
    _ = K * ((1 / 3) * ((∑ r, ∑ s, a r s) / A) + (2 / 3) * ((∑ r, ∑ s, b r s) / B)) := by
        simp only [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_div, mul_add]
    _ = K := by
        have hA' : (∑ r, ∑ s, a r s) = A := rfl
        have hB' : (∑ r, ∑ s, b r s) = B := rfl
        rw [hA', hB', div_self hA.ne', div_self hB.ne']; ring

/-- `z² ≤ f(1, 0) f(0, 1)` (Cauchy–Schwarz), so `f_x(0⁺) > 0` when `z > 0`. -/
lemma momC_one_zero_pos (hz0 : 0 < zB W) (x : Bool) : 0 < momC W x (!x) 1 0 := by
  have h := momC_cs W x (!x) (fun p q => pw p 1 * pw q 0) (fun p q => pw p 0 * pw q 1)
    (fun p q => √p * √q)
    (fun p q hp hq => mul_nonneg (pw_nonneg hp _) (pw_nonneg hq _))
    (fun p q hp hq => mul_nonneg (pw_nonneg hp _) (pw_nonneg hq _))
    (fun p q hp hq => by
      rcases hp.eq_or_lt with rfl | hp'
      · simp [pw_zero_left]
      rcases hq.eq_or_lt with rfl | hq'
      · simp [pw_zero_left]
      simp only [pw, if_neg hp'.ne', if_neg hq'.ne', Real.rpow_one, Real.rpow_zero, mul_one,
        one_mul])
  have hz : affinity W x (!x) = zB W := by
    cases x
    · rfl
    · simp [zB, affinity_symm]
  have haff := affinity_eq W x (!x)
  rw [hz] at haff
  rw [← haff] at h
  have h1 : 0 < zB W ^ 2 := by positivity
  have h2 : 0 ≤ ∑ r, ∑ s, pw (eLam W x r) 0 * pw (eLam W (!x) s) 1 * ‖ov W x (!x) r s‖ ^ 2 :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ =>
      mul_nonneg (mul_nonneg (pw_nonneg (eLam_nonneg W _ _) _) (pw_nonneg (eLam_nonneg W _ _) _))
        (sq_nonneg _)
  by_contra hcon
  push Not at hcon
  have h0 : momC W x (!x) 1 0 = 0 := le_antisymm hcon (momC_nonneg W _ _ _ _)
  unfold momC at h0
  rw [h0, zero_mul] at h
  linarith

lemma mom_two_thirds (x : Bool) : mom W x (2 / 3) = mom W (!x) (1 / 3) := by
  rw [mom_eq, mom_eq, Bool.not_not, ← momC_swap W x (!x)]
  norm_num

/-- `f_x(1/3) ≤ z^{2/3}`. -/
lemma mom_third_le (hz0 : 0 < zB W) (x : Bool) : mom W x (1 / 3) ≤ zB W ^ (2 / 3 : ℝ) := by
  have hz : affinity W x (!x) = zB W := by
    cases x
    · rfl
    · simp [zB, affinity_symm]
  have hB : momC W x (!x) (1 / 2) (1 / 2) = zB W := by rw [momC_half, hz]
  have hA := momC_one_zero_pos W hz0 x
  have hh := momC_holder W x (!x) hA (by rw [hB]; exact hz0)
  rw [hB] at hh
  have hA1 : momC W x (!x) 1 0 ^ (1 / 3 : ℝ) ≤ 1 :=
    Real.rpow_le_one hA.le (momC_one_zero_le W _ _) (by norm_num)
  rw [mom_eq, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num]
  calc momC W x (!x) (2 / 3) (1 / 3) ≤ _ := hh
    _ ≤ 1 * zB W ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right hA1 (Real.rpow_nonneg hz0.le _)
    _ = _ := one_mul _

/-- **Proposition 1(b)**. -/
theorem prop1b (hz0 : 0 < zB W) (hz1 : zB W < 1) :
    Mu W (1 / 3) = Nu W (1 / 3) ∧
    Nu W (1 / 3) = max (mom W false (1 / 3)) (mom W true (1 / 3)) ∧
    zB W ≤ Mu W (1 / 3) ∧ Mu W (1 / 3) ≤ zB W ^ (2 / 3 : ℝ) ∧
    kappaU W (1 / 3) = 2 + 3 * Real.log (Mu W (1 / 3)) / (2 * d0B W) ∧
    1 / 2 ≤ kappaU W (1 / 3) ∧ kappaU W (1 / 3) ≤ 1 ∧
    1 / 2 ≤ kbin W ∧ kbin W ≤ 1 := by
  have hMN : Mu W (1 / 3) = Nu W (1 / 3) := by
    unfold Mu Nu
    rw [show (2 : ℝ) * (1 / 3) = 2 / 3 by norm_num, mom_two_thirds, mom_two_thirds]
    simp only [Bool.not_false, Bool.not_true]
    exact max_comm _ _
  have hlo : zB W ≤ Mu W (1 / 3) := Mu_ge W _ hz0.le
  have hhi : Mu W (1 / 3) ≤ zB W ^ (2 / 3 : ℝ) := by
    rw [hMN]; unfold Nu
    exact max_le (mom_third_le W hz0 false) (mom_third_le W hz0 true)
  have hd := d0B_pos W hz0 hz1
  have hMpos : 0 < Mu W (1 / 3) := lt_of_lt_of_le hz0 hlo
  set L := Real.log (Mu W (1 / 3))
  have hL1 : -d0B W ≤ L := by
    have := Real.log_le_log hz0 hlo; simp only [d0B]; linarith
  have hL2 : L ≤ -(2 / 3) * d0B W := by
    have := Real.log_le_log hMpos hhi
    rw [Real.log_rpow hz0] at this
    simp only [d0B]; linarith
  have hk : kappaU W (1 / 3) = 2 + 3 * L / (2 * d0B W) := by
    unfold kappaU
    rw [← hMN]
    have h1 : 1 + L / d0B W ≤ 2 + (L / 2 + L) / d0B W := by
      have e : (L / 2 + L) / d0B W = L / d0B W + (L / 2) / d0B W := by ring
      have h2 : -(1 / 2) ≤ (L / 2) / d0B W := by rw [le_div_iff₀ hd]; linarith
      linarith
    rw [max_eq_right h1]
    field_simp; ring
  have hkb1 : 1 / 2 ≤ kappaU W (1 / 3) := kappaU_ge_half W _ hz0 hz1
  have hkb2 : kappaU W (1 / 3) ≤ 1 := by
    rw [hk]
    have : 3 * L / (2 * d0B W) ≤ -1 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  refine ⟨hMN, rfl, hlo, hhi, hk, hkb1, hkb2, kbin_ge_half W hz0 hz1, ?_⟩
  exact (kbin_le W hz0 hz1 (1 / 3) (by norm_num) (by norm_num)).trans hkb2

/-! ## Proposition 1(c) -/

lemma continuous_pw {t : ℝ} (ht : 0 ≤ t) : Continuous fun s => pw t s := by
  unfold pw
  by_cases h : t = 0
  · simp only [h, if_true]; exact continuous_const
  · simp only [h, if_false]
    exact continuous_const.rpow continuous_id fun _ => Or.inl h

lemma continuous_mom (x : Bool) : Continuous fun s => mom W x s := by
  have : (fun s => mom W x s) = fun s => momC W x (!x) (1 - s) s := funext fun s => mom_eq W x s
  rw [this]
  unfold momC
  refine continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun s _ => ?_
  exact (((continuous_pw (eLam_nonneg W _ _)).comp (continuous_const.sub continuous_id)).mul
    (continuous_pw (eLam_nonneg W _ _))).mul continuous_const

/-- **Proposition 1(c)**: if `f_0(s) = f_1(s) = z` for all `s ∈ (0, 1)`, then `κ_u = 1/2` for
every `u ∈ (0, 1/2]`. -/
theorem prop1c (hz0 : 0 < zB W) (hz1 : zB W < 1)
    (h : ∀ s : ℝ, 0 < s → s < 1 → mom W false s = zB W ∧ mom W true s = zB W)
    {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 2) : kappaU W u = 1 / 2 := by
  have hone : ∀ x, mom W x 1 = zB W := by
    intro x
    have hcl : IsClosed {s : ℝ | mom W x s = zB W} := isClosed_eq (continuous_mom W x)
      continuous_const
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ {s : ℝ | mom W x s = zB W} := by
      intro s hs
      cases x
      · exact (h s hs.1 hs.2).1
      · exact (h s hs.1 hs.2).2
    have := hcl.closure_subset_iff.mpr hsub
    rw [closure_Ioo zero_ne_one] at this
    exact this ⟨zero_le_one, le_rfl⟩
  have hall : ∀ x s, 0 < s → s ≤ 1 → mom W x s = zB W := by
    intro x s hs0 hs1
    rcases hs1.lt_or_eq with hlt | rfl
    · cases x
      · exact (h s hs0 hlt).1
      · exact (h s hs0 hlt).2
    · exact hone x
  have hM : Mu W u = zB W := by
    unfold Mu; rw [hall false _ (by linarith) (by linarith), hall true _ (by linarith)
      (by linarith), max_self]
  have hN : Nu W u = zB W := by
    unfold Nu; rw [hall false _ hu0 (by linarith), hall true _ hu0 (by linarith), max_self]
  have hd := d0B_pos W hz0 hz1
  have hlog : Real.log (zB W) = -d0B W := by simp [d0B]
  unfold kappaU
  rw [hM, hN, hlog]
  have e1 : 1 + -d0B W / d0B W = 0 := by field_simp; ring
  have e2 : 2 + (-d0B W / 2 + -d0B W) / d0B W = 1 / 2 := by field_simp; ring
  rw [e1, e2]; norm_num

end InfoTheory.PaperProofs.CqChannelLowRateReliability

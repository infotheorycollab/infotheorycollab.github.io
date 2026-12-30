import InfoTheory.PaperProofs.CourtadeKumarMultibitFourierSupport.SignData

/-!
# The sign statements of Lemma 7

For `m ∈ [-1,1]^n` with `‖m‖² = v ∈ [2.1, 4.74]`: `M(v, α m) ≥ 0`; `M ≥ 1.52·10⁻⁶` off
`(2.986, 3.014)`; and `Δ(α m) ≥ 0` on `[2.986, 3.014]`.
-/

open Real

namespace InfoTheory.PaperProofs.CourtadeKumarMultibitFourier

/-- Either `P(w) ≤ exp(-π²‖w‖²/8)`, or exactly two coordinates have `|w_i| > 1`. -/
theorem Pw_dichotomy {n : ℕ} (w : Fin n → ℝ) {α : ℝ} (hα : α < 3 / 2)
    (hw : ∀ i, |w i| ≤ α) (hs4 : ∑ i, w i ^ 2 ≤ 4) :
    Pw w ≤ Real.exp (-(π ^ 2 * (∑ i, w i ^ 2) / 8)) ∨
      ∃ j k, j ≠ k ∧ 1 < |w j| ∧ 1 < |w k| ∧
        ∀ i ∈ (Finset.univ.erase j).erase k, |w i| ≤ 1 := by
  classical
  set K := Finset.univ.filter (fun i => 1 < |w i|) with hK
  set c : Fin n → ℝ := fun i => Real.cos (π * w i / 2)
  have hsplit : Pw w = (∏ i ∈ K, c i) *
      ∏ i ∈ Finset.univ.filter (fun i => ¬ 1 < |w i|), c i := by
    unfold Pw; rw [Finset.prod_filter_mul_prod_filter_not]
  have hKneg : ∀ i ∈ K, c i ≤ 0 := fun i hi => by
    simp only [hK, Finset.mem_filter] at hi
    exact (cos_half_neg hi.2 (by linarith [hw i])).le
  have hrest_nn : 0 ≤ ∏ i ∈ Finset.univ.filter (fun i => ¬ 1 < |w i|), c i :=
    Finset.prod_nonneg fun i hi => by
      simp only [Finset.mem_filter, not_lt] at hi; exact cos_half_nonneg hi.2
  have hKsq : ∀ i ∈ K, 1 < w i ^ 2 := fun i hi => by
    simp only [hK, Finset.mem_filter] at hi
    have := hi.2; rw [← sq_abs]; nlinarith
  have hKcard : K.card ≤ 3 := by
    by_contra h
    push_neg at h
    have h2 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ 1 < |w i|), w i ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsumK : ∑ i, w i ^ 2 = ∑ i ∈ K, w i ^ 2 +
        ∑ i ∈ Finset.univ.filter (fun i => ¬ 1 < |w i|), w i ^ 2 :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h4 : (4:ℝ) ≤ K.card := by exact_mod_cast h
    obtain ⟨j, hj⟩ : K.Nonempty := Finset.card_pos.mp (by omega)
    have hstrict : (K.card : ℝ) < ∑ i ∈ K, w i ^ 2 := by
      rw [← mul_one (K.card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_lt_sum (fun i hi => (hKsq i hi).le) ⟨j, hj, hKsq j hj⟩
    linarith
  by_cases h2 : K.card = 2
  · right
    obtain ⟨j, k, hjk, hJK⟩ := Finset.card_eq_two.mp h2
    have hjK : j ∈ K := by rw [hJK]; simp
    have hkK : k ∈ K := by rw [hJK]; simp
    refine ⟨j, k, hjk, (Finset.mem_filter.mp hjK).2, (Finset.mem_filter.mp hkK).2, ?_⟩
    intro i hi
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
    by_contra hgt; push_neg at hgt
    have : i ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
    rw [hJK] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h
    · exact hi.2 h
    · exact hi.1 h
  · left
    rw [hsplit, prod_of_nonpos K c hKneg]
    rcases Nat.even_or_odd K.card with hev | hodd
    · have h0 : K.card = 0 := by obtain ⟨r, hr⟩ := hev; omega
      have hKe : K = ∅ := Finset.card_eq_zero.mp h0
      rw [hev.neg_one_pow, one_mul, hKe, Finset.prod_empty, one_mul]
      have hall : Finset.univ.filter (fun i => ¬ 1 < |w i|) = Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro hi
        have : i ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        rw [hKe] at this; simp at this
      rw [hall]
      exact prod_cos_half_le w Finset.univ fun i _ => by
        by_contra hgt; push_neg at hgt
        have : i ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
        rw [hKe] at this; simp at this
    · rw [hodd.neg_one_pow]
      have : 0 ≤ ∏ i ∈ K, |c i| := Finset.prod_nonneg fun _ _ => abs_nonneg _
      have := Real.exp_pos (-(π ^ 2 * (∑ i, w i ^ 2) / 8))
      nlinarith

/-- **Lemma 7, sign statements.** -/
theorem rescaled_sign {n : ℕ} (m : Fin n → ℝ) (hm : ∀ i, |m i| ≤ 1) {v : ℝ}
    (hv : ∑ i, m i ^ 2 = v) (h1 : 21 / 10 ≤ v) (h2 : v ≤ 474 / 100) :
    0 ≤ Mvw v (fun i => αv v * m i) ∧
      ((v ≤ 2986 / 1000 ∨ 3014 / 1000 ≤ v) →
        (152 / 100000000 : ℝ) ≤ Mvw v (fun i => αv v * m i)) ∧
      (2986 / 1000 ≤ v → v ≤ 3014 / 1000 → 0 ≤ Δw (fun i => αv v * m i)) := by
  have hMU : ((MU : ℚ) : ℝ) = 152 / 100000000 := by unfold MU; push_cast; ring
  -- the margin part
  have hmargin : (v ≤ 2986 / 1000 ∨ 3014 / 1000 ≤ v) →
      (152 / 100000000 : ℝ) ≤ Mvw v (fun i => αv v * m i) := by
    intro hv'
    rw [← hMU]
    rcases le_or_gt v (222 / 100) with hlow | hhigh
    · -- `[2.1, 2.22]`
      obtain ⟨hR, -⟩ := (⟨box1R_ok, trivial⟩ : box1R.ok MU ∧ True)
      obtain ⟨hR1, hR2⟩ := box1R_range
      have hv1 : ((box1R.v1 : ℚ) : ℝ) ≤ v := by rw [hR1]; push_cast; linarith
      have hv2 : v ≤ ((box1R.v2 : ℚ) : ℝ) := by rw [hR2]; push_cast; linarith
      obtain ⟨hw, hsmin, hs4⟩ := box1R.w_bounds hR m hm hv hv1 hv2
      have ham32 : ((box1R.am : ℚ) : ℝ) < 3 / 2 := by
        have := qcast_lt hR.2.2.2.1; push_cast at this; exact this
      rcases Pw_dichotomy _ ham32 hw hs4 with hP | ⟨j, k, hjk, hj, hk, hr⟩
      · have hPw : Pw (fun i => αv v * m i) ≤ box1R.P := by
          refine hP.trans ?_
          obtain ⟨-, -, -, -, hsm0, -, hP0, hP1, -⟩ := hR
          apply exp_neg_le 24 (by positivity) _ hP0 hP1
          push_cast
          have h0 : (0 : ℝ) ≤ box1R.smin := by exact_mod_cast hsm0
          have := mul_le_mul PL_sq_le_pi_sq hsmin h0 (sq_nonneg π)
          linarith
        exact (box1R.sound hR m hm hv hv1 hv2 hPw).1
      · -- exactly two large coordinates: the strips
        obtain ⟨st, hst, hst1, hst2⟩ := coversB_sound _ _ strips _ _ cover_strips v
          (by push_cast; linarith) (by push_cast; linarith)
        obtain ⟨hcov, hbs⟩ := strips_ok st hst
        set R := (Finset.univ.erase j).erase k
        have hsw : ∑ i, (αv v * m i) ^ 2 = 16 * v / (v + 1) ^ 2 := sum_w_sq m hv
        have hsplit := sum_split2 (fun i => (αv v * m i) ^ 2) hjk
        have hj2 : 1 < (αv v * m j) ^ 2 := by rw [← sq_abs]; nlinarith
        have hk2 : 1 < (αv v * m k) ^ 2 := by rw [← sq_abs]; nlinarith
        have hvr0 : 0 ≤ ∑ i ∈ R, (αv v * m i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hvrTop : ∑ i ∈ R, (αv v * m i) ^ 2 ≤ ((stripTop : ℚ) : ℝ) := by
          have htop : (16 * (21 / 10 : ℚ) * 100 : ℝ) ≤ ((stripTop : ℚ) + 2) * 961 := by
            exact_mod_cast stripTop_ge
          have hle : 16 * v / (v + 1) ^ 2 ≤ 16 * (21 / 10) / ((21 / 10) + 1) ^ 2 :=
            sw_le (by norm_num) h1 (by norm_num)
          push_cast at htop
          have : (16 * (21 / 10) / ((21 / 10) + 1) ^ 2 : ℝ) ≤ (stripTop : ℝ) + 2 := by
            rw [div_le_iff₀ (by norm_num)]; nlinarith
          simp only [R] at *
          linarith
        obtain ⟨b, hb, hb1, hb2⟩ := coversB_sound _ _ st.2.2 _ _ hcov
          (∑ i ∈ R, (αv v * m i) ^ 2) (by push_cast; linarith) hvrTop
        obtain ⟨hbv1, hbv2, hbok⟩ := hbs b hb
        exact b.sound hbok m hm hv (by rw [hbv1]; exact hst1) (by rw [hbv2]; exact hst2)
          hjk hj hk hr hb1 hb2
    · rcases hv' with hle | hge
      · obtain ⟨b, hb, hb1, hb2⟩ := coversB_sound _ _ boxes1A _ _ cover1A v
          (by push_cast; linarith) (by push_cast; linarith)
        obtain ⟨hok, hsin⟩ := boxes1A_ok b hb
        exact (b.sound hok m hm hv hb1 hb2 (b.Pw_le_P hok hsin m hm hv hb1 hb2)).1
      · obtain ⟨b, hb, hb1, hb2⟩ := coversB_sound _ _ boxes1B _ _ cover1B v
          (by push_cast; linarith) (by push_cast; linarith)
        obtain ⟨hok, hsin⟩ := boxes1B_ok b hb
        exact (b.sound hok m hm hv hb1 hb2 (b.Pw_le_P hok hsin m hm hv hb1 hb2)).1
  have hmid : 2986 / 1000 ≤ v → v ≤ 3014 / 1000 →
      0 ≤ Mvw v (fun i => αv v * m i) ∧ 0 ≤ Δw (fun i => αv v * m i) := by
    intro ha hb
    obtain ⟨hok, hsin, hD⟩ := box1C_ok
    obtain ⟨hc1, hc2⟩ := box1C_range
    have hv1 : ((box1C.v1 : ℚ) : ℝ) ≤ v := by rw [hc1]; push_cast; linarith
    have hv2 : v ≤ ((box1C.v2 : ℚ) : ℝ) := by rw [hc2]; push_cast; linarith
    have := box1C.sound hok m hm hv hv1 hv2 (box1C.Pw_le_P hok hsin m hm hv hv1 hv2)
    exact ⟨by simpa using this.1, this.2 hD⟩
  refine ⟨?_, hmargin, fun ha hb => (hmid ha hb).2⟩
  by_cases hc : v ≤ 2986 / 1000 ∨ 3014 / 1000 ≤ v
  · exact le_trans (by norm_num) (hmargin hc)
  · push_neg at hc
    exact (hmid hc.1.le hc.2.le).1

end InfoTheory.PaperProofs.CourtadeKumarMultibitFourier

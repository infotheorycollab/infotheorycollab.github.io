import InfoTheory.PaperProofs.CourtadeKumarMultibitFourierSupport.Numeric

/-!
# The equality case at `v = 3`

If `m ∈ [-1,1]^n`, `‖m‖² = 3` and `Δ(m) ≤ 0`, then `m` has exactly three coordinates in
`{±1}` and all others zero.
-/

open Real

namespace InfoTheory.PaperProofs.CourtadeKumarMultibitFourier

theorem abs_eq_one_of_cos_eq_neg_one {t : ℝ} (ht : |t| ≤ 1) (h : Real.cos (π * t) = -1) :
    |t| = 1 := by
  have hpi := Real.pi_pos
  have h' : Real.cos (π * |t|) = Real.cos π := by
    rw [← Real.cos_abs (π * t), abs_mul, abs_of_pos hpi] at h; rw [h, Real.cos_pi]
  have := Real.injOn_cos ⟨by positivity, by nlinarith [abs_nonneg t]⟩
    ⟨hpi.le, le_rfl⟩ h'
  exact mul_left_cancel₀ hpi.ne' (this.trans (mul_one π).symm)

/-- **Equality case at `v = 3`.** -/
theorem delta_zero_struct {n : ℕ} (m : Fin n → ℝ) (hm : ∀ i, |m i| ≤ 1)
    (hv : ∑ i, m i ^ 2 = 3) (hΔ : Δw m ≤ 0) :
    ∃ I : Finset (Fin n), I.card = 3 ∧ (∀ i ∈ I, |m i| = 1) ∧ ∀ i ∉ I, m i = 0 := by
  classical
  have hpi := Real.pi_pos
  -- `P ≤ 1/40`
  have hP : Pw m ≤ 1 / 40 := by
    have h1 := prod_cos_half_le m Finset.univ (fun i _ => hm i)
    have h2 : Real.exp (-(π ^ 2 * (∑ i, m i ^ 2) / 8)) ≤ ((1 / 40 : ℚ) : ℝ) := by
      refine exp_neg_le 24 (x := PL ^ 2 * 3 / 8) (by decide +kernel) ?_ (by decide +kernel)
        (by decide +kernel)
      rw [hv]; push_cast
      have := PL_sq_le_pi_sq; linarith
    unfold Pw; push_cast at h2; linarith
  have hQ : Qw m ≤ -7 / 10 := by unfold Δw at hΔ; linarith
  obtain ⟨N, hN⟩ : ∃ N : Finset (Fin n),
      N = Finset.univ.filter (fun i => Real.cos (π * m i) < 0) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin n),
      S = Finset.univ.filter (fun i => ¬ Real.cos (π * m i) < 0) := ⟨_, rfl⟩
  have hQsplit : Qw m = (∏ i ∈ N, Real.cos (π * m i)) * ∏ i ∈ S, Real.cos (π * m i) := by
    rw [hN, hS]; exact (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  have hmemN : ∀ i, i ∈ N ↔ Real.cos (π * m i) < 0 := fun i => by rw [hN]; simp
  have hmemS : ∀ i, i ∈ S ↔ ¬ Real.cos (π * m i) < 0 := fun i => by rw [hS]; simp
  have hrest_nn : 0 ≤ ∏ i ∈ S, Real.cos (π * m i) :=
    Finset.prod_nonneg fun i hi => not_lt.mp ((hmemS i).mp hi)
  have hNneg : ∀ i ∈ N, Real.cos (π * m i) ≤ 0 := fun i hi => ((hmemN i).mp hi).le
  have hsmall : ∀ i, i ∉ N → |m i| ≤ 1 / 2 := by
    intro i hi
    by_contra h; push_neg at h
    have : Real.cos (π * m i) < 0 := by
      rw [← Real.cos_abs, abs_mul, abs_of_pos hpi]
      apply Real.cos_neg_of_pi_div_two_lt_of_lt
      · nlinarith [hm i]
      · nlinarith [hm i]
    exact hi ((hmemN i).mpr this)
  rcases Nat.even_or_odd N.card with hev | hodd
  · exfalso
    have hprod := prod_of_nonpos N (fun i => Real.cos (π * m i)) hNneg
    rw [hev.neg_one_pow, one_mul] at hprod
    have : 0 ≤ Qw m := by
      rw [hQsplit, hprod]
      exact mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _) hrest_nn
    linarith
  obtain ⟨r, hr⟩ := hodd
  rcases Nat.lt_or_ge N.card 3 with hlt | hge
  · exfalso
    have h1 : N.card = 1 := by omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
    have hQabs : |Qw m| ≤ Real.exp (-(π ^ 2 * (∑ i ∈ Finset.univ.erase j, m i ^ 2) / 2)) := by
      unfold Qw
      rw [Finset.abs_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      have hrest := prod_abs_cos_full_le m (Finset.univ.erase j) (fun i hi => by
        have hiN : i ∉ N := by
          rw [hj, Finset.mem_singleton]; exact Finset.ne_of_mem_erase hi
        exact hsmall i hiN)
      calc |Real.cos (π * m j)| * ∏ i ∈ Finset.univ.erase j, |Real.cos (π * m i)|
          ≤ 1 * Real.exp (-(π ^ 2 * (∑ i ∈ Finset.univ.erase j, m i ^ 2) / 2)) :=
            mul_le_mul (Real.abs_cos_le_one _) hrest
              (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hsum := Finset.add_sum_erase Finset.univ (fun i => m i ^ 2) (Finset.mem_univ j)
    have hmj : m j ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hm j)
    have h2 : (2 : ℝ) ≤ ∑ i ∈ Finset.univ.erase j, m i ^ 2 := by
      linarith
    have hexp : Real.exp (-(π ^ 2 * (∑ i ∈ Finset.univ.erase j, m i ^ 2) / 2)) ≤
        ((1 / 100 : ℚ) : ℝ) := by
      refine exp_neg_le 24 (x := PL ^ 2) (by decide +kernel) ?_ (by decide +kernel)
        (by decide +kernel)
      push_cast
      have := PL_sq_le_pi_sq
      nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg π)]
    push_cast at hexp
    have := neg_abs_le (Qw m)
    linarith
  -- at least three negative factors
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < N.card)
  have hqa := (hmemN a).mp ha
  have hqb := (hmemN b).mp hb
  have hqc := (hmemN c).mp hc
  have hla := Real.neg_one_le_cos (π * m a)
  have hlb := Real.neg_one_le_cos (π * m b)
  have hlc := Real.neg_one_le_cos (π * m c)
  obtain ⟨G, hG0, hG1, hGprod, hGam⟩ := amgm_three
    (q₁ := -Real.cos (π * m a)) (q₂ := -Real.cos (π * m b)) (q₃ := -Real.cos (π * m c))
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hQabs : |Qw m| ≤ G ^ 3 := by
    unfold Qw; rw [Finset.abs_prod]
    refine (prod_abs_le_three (fun i => Real.cos (π * m i)) (fun i => Real.abs_cos_le_one _)
      hab hac hbc).trans (le_of_eq ?_)
    rw [← hGprod, abs_of_neg hqa, abs_of_neg hqb, abs_of_neg hqc]
  have hpsq : ∀ i, Real.cos (π * m i / 2) ^ 2 = (1 - -Real.cos (π * m i)) / 2 := fun i => by
    rw [cos_half_sq]; ring
  have hPabs : |Pw m| ≤ Real.sqrt (((1 - G) / 2) ^ 3) := by
    unfold Pw; rw [Finset.abs_prod]
    refine (prod_abs_le_three (fun i => Real.cos (π * m i / 2))
      (fun i => Real.abs_cos_le_one _) hab hac hbc).trans ?_
    rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ |Real.cos (π * m a / 2)| *
      |Real.cos (π * m b / 2)| * |Real.cos (π * m c / 2)|)]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, mul_pow, sq_abs, sq_abs, sq_abs, hpsq a, hpsq b, hpsq c]
    linarith
  -- `G ≥ 0.88`
  have hG3 : 7 / 10 ≤ G ^ 3 := by
    have := neg_abs_le (Qw m); linarith
  have hG88 : 88 / 100 ≤ G := by
    by_contra h; push_neg at h
    have : G ^ 3 < (88 / 100) ^ 3 := pow_lt_pow_left₀ h hG0 (by norm_num)
    norm_num at this; linarith
  -- `0 ≥ Δ ≥ (1 - G) φ(G)` with `φ(G) > 0`
  have hsq8 : Real.sqrt ((1 - G) / 8) ≤ 123 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have hfac : Real.sqrt (((1 - G) / 2) ^ 3) = (1 - G) * Real.sqrt ((1 - G) / 8) := by
    rw [show ((1 - G) / 2) ^ 3 = (1 - G) ^ 2 * ((1 - G) / 8) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
  have hΔlow : (1 - G) * (1 + G + G ^ 2 - 12 * Real.sqrt ((1 - G) / 8)) ≤ Δw m := by
    unfold Δw
    have h1 := neg_abs_le (Qw m)
    have h2 := le_abs_self (Pw m)
    have : (1 - G) * (1 + G + G ^ 2 - 12 * Real.sqrt ((1 - G) / 8)) =
        1 - G ^ 3 - 12 * Real.sqrt (((1 - G) / 2) ^ 3) := by rw [hfac]; ring
    rw [this]; linarith
  have hφ : 0 < 1 + G + G ^ 2 - 12 * Real.sqrt ((1 - G) / 8) := by nlinarith
  have hG1' : G = 1 := by
    by_contra hne
    have h1G : 0 < 1 - G := by
      rcases lt_or_eq_of_le hG1 with h | h
      · linarith
      · exact absurd h hne
    have := mul_pos h1G hφ
    linarith
  -- all three factors are `-1`
  set xa := -Real.cos (π * m a) with hxa
  set xb := -Real.cos (π * m b) with hxb
  set xc := -Real.cos (π * m c) with hxc
  have hq3 : xa * xb * xc = 1 := by rw [hGprod, hG1']; norm_num
  have hxa1 : xa ≤ 1 := by rw [hxa]; linarith
  have hxb1 : xb ≤ 1 := by rw [hxb]; linarith
  have hxc1 : xc ≤ 1 := by rw [hxc]; linarith
  have hxa0 : 0 ≤ xa := by rw [hxa]; linarith
  have hxb0 : 0 ≤ xb := by rw [hxb]; linarith
  have hxc0 : 0 ≤ xc := by rw [hxc]; linarith
  have hbc1 : xb * xc ≤ 1 := by have := mul_le_mul hxb1 hxc1 hxc0 zero_le_one; linarith
  have hac1 : xa * xc ≤ 1 := by have := mul_le_mul hxa1 hxc1 hxc0 zero_le_one; linarith
  have hab1 : xa * xb ≤ 1 := by have := mul_le_mul hxa1 hxb1 hxb0 zero_le_one; linarith
  have ea : Real.cos (π * m a) = -1 := by
    have : 1 ≤ xa := by
      have := mul_le_mul_of_nonneg_left hbc1 hxa0
      have e : xa * (xb * xc) = 1 := by rw [← mul_assoc]; exact hq3
      linarith
    linarith
  have eb : Real.cos (π * m b) = -1 := by
    have : 1 ≤ xb := by
      have := mul_le_mul_of_nonneg_left hac1 hxb0
      have e : xb * (xa * xc) = 1 := by rw [show xb * (xa * xc) = xa * xb * xc by ring]; exact hq3
      linarith
    linarith
  have ec : Real.cos (π * m c) = -1 := by
    have : 1 ≤ xc := by
      have := mul_le_mul_of_nonneg_left hab1 hxc0
      have e : xc * (xa * xb) = 1 := by rw [show xc * (xa * xb) = xa * xb * xc by ring]; exact hq3
      linarith
    linarith
  have hma := abs_eq_one_of_cos_eq_neg_one (hm a) ea
  have hmb := abs_eq_one_of_cos_eq_neg_one (hm b) eb
  have hmc := abs_eq_one_of_cos_eq_neg_one (hm c) ec
  refine ⟨{a, b, c}, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_pair hbc]
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h | h | h
    · rw [h]; exact hma
    · rw [h]; exact hmb
    · rw [h]; exact hmc
  · intro i hi
    have hsum : ∑ j, m j ^ 2 = ∑ j ∈ {a, b, c}, m j ^ 2 +
        ∑ j ∈ Finset.univ \ {a, b, c}, m j ^ 2 := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ _)]
    have h3 : ∑ j ∈ ({a, b, c} : Finset (Fin n)), m j ^ 2 = 3 := by
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc,
        ← sq_abs (m a), ← sq_abs (m b), ← sq_abs (m c), hma, hmb, hmc]; norm_num
    have h0 : ∑ j ∈ Finset.univ \ {a, b, c}, m j ^ 2 = 0 := by linarith
    have hi' : i ∈ Finset.univ \ ({a, b, c} : Finset (Fin n)) := by simp [hi]
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (m j))).mp h0 i hi'
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this

end InfoTheory.PaperProofs.CourtadeKumarMultibitFourier

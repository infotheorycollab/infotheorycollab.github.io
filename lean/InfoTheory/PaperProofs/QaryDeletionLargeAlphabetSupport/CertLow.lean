import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Cert

/-! A rational certificate checker for the repetition lower bound, and conversion to bits. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Real ProbabilityTheory
namespace InfoTheory.PaperProofs.QaryDeletion

/-- Checks a lower bound `R` for `ℓ` from repetition with mean `s`. The remaining arguments are
lower bounds for the logarithms that occur. -/
def lowOK (q : ℕ) (s b lu lth lc R : ℚ) : Bool :=
  let elo := rdn (1 / expUp s)
  let eup := rup (1 / expLo s)
  let u0 := 1 - eup
  let u1 := 1 - elo
  let th := u1 / (s * q)
  decide (0 < s ∧ s ≤ 512 ∧ 2 ≤ q ∧ 0 < expLo s ∧ 0 < u0 ∧ th ≤ 1 / 2 ∧ lu ≤ 0) &&
    leLog b q && leLog lu u0 && leLog lth th && leLog lc (1 - th) &&
    decide (R ≤ b * u0 / s + u1 * lu / s - eup + th * lth + (1 - th) * lc)

theorem exp_neg_enclosure {x : ℚ} (hx : 0 < x) (hx5 : x ≤ 512) (h : 0 < expLo x) :
    ((rdn (1 / expUp x) : ℚ) : ℝ) ≤ exp (-x) ∧ exp (-x) ≤ ((rup (1 / expLo x) : ℚ) : ℝ) := by
  constructor
  · have : ((rdn (1 / expUp x) : ℚ) : ℝ) ≤ ((1 / expUp x : ℚ) : ℝ) := by
      exact_mod_cast rdn_le _
    refine this.trans ?_
    push_cast
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) (le_expUp hx.le hx5)
  · have : ((1 / expLo x : ℚ) : ℝ) ≤ ((rup (1 / expLo x) : ℚ) : ℝ) := by
      exact_mod_cast le_rup _
    refine le_trans ?_ this
    push_cast
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by exact_mod_cast h) (expLo_le hx.le)

/-- Soundness of the lower-bound check. -/
theorem low_sound {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {q : ℕ} {s b lu lth lc R : ℚ}
    (h : lowOK q s b lu lth lc R = true) (hq : Fintype.card α = q) : (R:ℝ) ≤ ell α := by
  simp only [lowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hs, hs5, hq2, hL, hu0, hth, hlu⟩, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩ := h
  obtain ⟨e1, e2⟩ := exp_neg_enclosure hs hs5 hL
  set elo := rdn (1 / expUp s)
  set eup := rup (1 / expLo s)
  set th : ℚ := (1 - elo) / (s * q) with hthd
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hqQ : (0:ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq' : (0:ℝ) < q := by exact_mod_cast hqQ
  have hu0' : (0:ℝ) < 1 - eup := by
    have := (Rat.cast_pos (K := ℝ)).mpr hu0
    push_cast at this; exact this
  have hu : 0 < 1 - exp (-(s:ℝ)) := by linarith
  have hu1 : (0:ℝ) < 1 - elo := by linarith
  have hu1Q : (0:ℚ) < 1 - elo := by exact_mod_cast hu1
  have hthp : 0 < th := div_pos hu1Q (mul_pos hs hqQ)
  have b1 := leLog_sound c1 hqQ
  have b2 := leLog_sound c2 hu0
  have b3 := leLog_sound c3 hthp
  have b4 := leLog_sound c4 (by linarith)
  push_cast at b1 b2 b4
  have h1 := (repetition_bound (α := α) (by omega) hs').1
  rw [hq] at h1
  have k1 : (b:ℝ) * (1 - eup) ≤ log q * (1 - exp (-(s:ℝ))) :=
    mul_le_mul b1 (by linarith) hu0'.le (log_nonneg (by exact_mod_cast (by omega : 1 ≤ q)))
  have k2 : hb (1 - exp (-(s:ℝ))) ≤ -((1 - elo) * lu) + s * eup := by
    have a1 : (lu:ℝ) ≤ log (1 - exp (-(s:ℝ))) := b2.trans (log_le_log hu0' (by linarith))
    have a2 : (lu:ℝ) ≤ 0 := by exact_mod_cast hlu
    have a3 := mul_le_mul_of_nonneg_left a1 hu.le
    have a4 : (1 - (elo:ℝ)) * lu ≤ (1 - exp (-(s:ℝ))) * lu :=
      mul_le_mul_of_nonpos_right (by linarith) a2
    have a5 := mul_le_mul_of_nonneg_left e2 hs'.le
    unfold hb negMulLog
    rw [show 1 - (1 - exp (-(s:ℝ))) = exp (-(s:ℝ)) by ring, log_exp]
    linarith
  have k3 : hb ((1 - exp (-(s:ℝ))) / (s * q)) ≤ -(th * lth) - (1 - th) * lc := by
    have t1 : (1 - exp (-(s:ℝ))) / (s * q) ≤ (th:ℝ) := by
      rw [hthd]; push_cast
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have t2 : (th:ℝ) ≤ 1 / 2 := by
      have := (Rat.cast_le (K := ℝ)).mpr hth
      push_cast at this; exact this
    have t3 : (0:ℝ) < th := by exact_mod_cast hthp
    refine (hb_mono (by positivity) t1 t2).trans ?_
    have a1 := mul_le_mul_of_nonneg_left b3 t3.le
    have a2 := mul_le_mul_of_nonneg_left b4 (by linarith : (0:ℝ) ≤ 1 - th)
    unfold hb negMulLog
    linarith
  have k4 : (R:ℝ) ≤ b * (1 - eup) / s + (1 - elo) * lu / s - eup + th * lth + (1 - th) * lc := by
    have := (Rat.cast_le (K := ℝ)).mpr c5
    push_cast at this; exact this
  refine le_trans ?_ h1
  have e : log (q:ℝ) - repLoss (log q) s =
      log q * (1 - exp (-(s:ℝ))) / s - hb (1 - exp (-(s:ℝ))) / s := by
    unfold repLoss rdef; field_simp; ring
  rw [e]
  have k5 := div_le_div_of_nonneg_right k1 hs'.le
  have k6 := div_le_div_of_nonneg_right k2 hs'.le
  have k7 : (-((1 - (elo:ℝ)) * lu) + s * eup) / s = -((1 - elo) * lu / s) + eup := by
    field_simp
  linarith

/-- Checks a decimal upper bound in bits: `c ≥ ln q` and `c - P ≤ D ln 2`. -/
def bitsUp (q : ℕ) (c P D : ℚ) : Bool :=
  geLog c q && decide (0 < q ∧ 0 ≤ D ∧ c - P ≤ D * (6931471803 / 10000000000))

theorem bitsUp_sound {q : ℕ} {c P D : ℚ} (h : bitsUp q c P D = true) {l : ℝ}
    (hl : l ≤ log q - P) : l / log 2 ≤ D := by
  simp only [bitsUp, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have a1 := geLog_sound h1 (z := q) (by exact_mod_cast h2) (by simp)
  have a2 : (c:ℝ) - P ≤ D * (6931471803 / 10000000000) := by
    have := (Rat.cast_le (K := ℝ)).mpr h4
    push_cast at this; exact this
  have a3 : (0:ℝ) ≤ D := by exact_mod_cast h3
  rw [div_le_iff₀ (log_pos one_lt_two)]
  have := mul_le_mul_of_nonneg_left (show (6931471803 / 10000000000 : ℝ) ≤ log 2 by
    have := log_two_gt_d9; norm_num at this ⊢; linarith) a3
  linarith

/-- A penalty in nats, converted to a decimal penalty in bits. -/
theorem penalty_bits {q : ℕ} {P D : ℚ} (h : 0 ≤ D ∧ D * (6931471808 / 10000000000) ≤ P) {l : ℝ}
    (hl : l ≤ log q - P) : l / log 2 ≤ logb 2 q - D := by
  have a2 : (D:ℝ) * (6931471808 / 10000000000) ≤ P := by
    have := (Rat.cast_le (K := ℝ)).mpr h.2
    push_cast at this; exact this
  have a3 : (0:ℝ) ≤ D := by exact_mod_cast h.1
  have h2 := log_pos one_lt_two
  rw [div_le_iff₀ h2, sub_mul, logb, div_mul_cancel₀ _ h2.ne']
  have := mul_le_mul_of_nonneg_left (show log 2 ≤ (6931471808 / 10000000000 : ℝ) by
    have := log_two_lt_d9; norm_num at this ⊢; linarith) a3
  linarith

theorem bitsLow_sound {D R : ℚ} (h : 0 ≤ D ∧ D * (6931471808 / 10000000000) ≤ R) {l : ℝ}
    (hl : (R:ℝ) ≤ l) : D ≤ l / log 2 := by
  have a2 : (D:ℝ) * (6931471808 / 10000000000) ≤ R := by
    have := (Rat.cast_le (K := ℝ)).mpr h.2
    push_cast at this; exact this
  have a3 : (0:ℝ) ≤ D := by exact_mod_cast h.1
  rw [le_div_iff₀ (log_pos one_lt_two)]
  have := mul_le_mul_of_nonneg_left (show log 2 ≤ (6931471808 / 10000000000 : ℝ) by
    have := log_two_lt_d9; norm_num at this ⊢; linarith) a3
  linarith

end InfoTheory.PaperProofs.QaryDeletion

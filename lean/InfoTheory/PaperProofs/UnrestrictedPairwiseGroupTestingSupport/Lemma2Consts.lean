import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.ProdMarks

/-!
# Constants and scalar facts of Lemma 2 (the finite correction)
-/

namespace InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

open Real

/-- Zero probability of one specified member of a positive triple. -/
noncomputable def ac (p : ℝ) : ℝ := ((1 - p) - (1 - p) ^ 3) / (1 - (1 - p) ^ 3)
/-- Zero probability of two specified members of a positive triple. -/
noncomputable def bc (p : ℝ) : ℝ := ((1 - p) ^ 2 - (1 - p) ^ 3) / (1 - (1 - p) ^ 3)
/-- The oscillating term `X(s,r)`. -/
noncomputable def Xc (p : ℝ) (s r : ℕ) : ℝ := if r = 0 then (-(1 - p)) ^ s else 0
noncomputable def Sc (p t : ℝ) : ℝ := Lk 3 t ((1 - p) ^ 3) - 3 * Bc p t
noncomputable def dc (p t : ℝ) : ℝ := KK p - Sc p t / (1 - (1 - p) ^ 3)
noncomputable def fc (p : ℝ) : ℝ := 2 * KK p * (1 - p) ^ 3 / (1 - (1 - p) ^ 3)
noncomputable def F0 (p : ℝ) (s r : ℕ) : ℝ := KK p * (1 - Xc p s r)
noncomputable def F1 (p t : ℝ) (s r : ℕ) : ℝ := dc p t + fc p * Xc p s r
/-- The correction of a state with fresh count `s`, pair count `r` and triple `Tr`. -/
noncomputable def Fst {n : ℕ} (p t : ℝ) (Tr : Finset (Fin n)) (s r : ℕ) : ℝ :=
  if Tr = ∅ then F0 p s r else F1 p t s r

/-- Hypotheses of Lemma 2: those of Lemma 1, `W ≥ 0`, and the certified inequalities
(limits (16), Table III, and (12)–(14) with the additive `W`). -/
structure L2Hyp (p t M N ρ z : ℝ) : Prop extends L1Hyp p t M N ρ z where
  W_nonneg : 0 ≤ Wc p
  lim1 : 0 < Sc p t
  lim2 : dc p t + fc p * (1 - p) ^ 4 < Sc p t
  lim3 : dc p t + fc p * (1 - p) ^ 2 < KK p
  lim4 : dc p t + fc p < Wc p
  row1 : Wc p < g (bc p)
  row2 : Dc p t + KK p < g (ac p * uu p)
  row3 : Bc p t + KK p < Lk 2 t (ac p * (1 - p)) + ac p * (1 - p) * (Dc p t + KK p)
  row4 : Bc p t + Dc p t + KK p < Lk 2 t (uu p * (1 - p))
  row5 : 2 * Dc p t + KK p < g (uu p * uu p)
  row6 : 3 * Dc p t + Wc p < g (uu p * (1 - p) ^ 2)
  row7 : 2 * Bc p t + Wc p < g (ac p * (1 - p) ^ 2)
  row8 : 4 * Bc p t + Wc p < g ((1 - p) ^ 4)
  row9 : 4 * Dc p t + Wc p < g (uu p * (1 - p) ^ 3)
  largeW : ∀ k : ℕ, 5 ≤ k → k ≤ 10 → k * Dc p t + Wc p < g ((1 - p) ^ k)
  tailW : 11 * (7 / 100 * Qc ^ 11 + 46 / 100 * Qc ^ 10) + Wc p < g (Qc ^ 11)

/-! ### The triple entropy identity -/

lemma binEntropy_triple {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    binEntropy ((1 - p) ^ 3) + (1 - (1 - p) ^ 3) * binEntropy (ac p)
      + (1 - (1 - p) ^ 3) * ac p * binEntropy ((1 - p) / (1 + (1 - p)))
      + ((1 - (1 - p) ^ 3) * ac p * (1 - (1 - p) / (1 + (1 - p)))
          + 2 * (1 - (1 - p) ^ 3) * (1 - ac p)) * binEntropy p
      = 3 * binEntropy p := by
  have hq : 0 < 1 - p := by linarith
  have hs : 0 < 2 - p := by linarith
  have hm : 0 < 3 - 3 * p + p ^ 2 := by nlinarith
  have r1 : 1 - (1 - p) ^ 3 = p * (3 - 3 * p + p ^ 2) := by ring
  have r2 : ac p = (1 - p) * (2 - p) / (3 - 3 * p + p ^ 2) := by
    unfold ac; rw [r1]; field_simp; ring
  have r3 : 1 - (1 - p) * (2 - p) / (3 - 3 * p + p ^ 2) = (3 - 3 * p + p ^ 2)⁻¹ := by
    field_simp; ring
  have r4 : 1 + (1 - p) = 2 - p := by ring
  have r5 : 1 - (1 - p) / (2 - p) = (2 - p)⁻¹ := by field_simp; ring
  rw [r2, r4]
  simp only [binEntropy]
  rw [r3, r5, r1]
  simp only [log_inv, neg_neg, log_pow, log_mul hp0.ne' hm.ne',
    log_div (mul_ne_zero hq.ne' hs.ne') hm.ne', log_mul hq.ne' hs.ne', log_div hq.ne' hs.ne']
  push_cast
  field_simp
  ring

/-! ### Exact transitions of the correction -/

lemma Xc_succ_r (p : ℝ) (s r : ℕ) : Xc p s (r + 1) = 0 := by unfold Xc; simp

lemma Xc_add_two (p : ℝ) (s r : ℕ) : Xc p (s + 2) r = (1 - p) ^ 2 * Xc p s r := by
  unfold Xc; split_ifs <;> ring

lemma Xc_add_three (p : ℝ) (s r : ℕ) : Xc p (s + 3) r = -(1 - p) ^ 3 * Xc p s r := by
  unfold Xc; split_ifs <;> ring

/-- Creating a pair. -/
lemma F_create (p t : ℝ) {n : ℕ} (Tr : Finset (Fin n)) (s r : ℕ) :
    (1 - p) ^ 2 * Fst p t Tr s r + (1 - (1 - p) ^ 2) * Fst p t Tr s (r + 1)
      = Fst p t Tr (s + 2) r := by
  unfold Fst F0 F1
  split_ifs
  · rw [Xc_succ_r, Xc_add_two]; ring
  · rw [Xc_succ_r, Xc_add_two]; ring

/-! ### Scalar facts -/

section
variable {p t M N ρ z : ℝ} (h : L2Hyp p t M N ρ z)
include h

lemma L2Hyp.q3_lt : 0 < 1 - (1 - p) ^ 3 := by
  have : (1 - p) ^ 3 < 1 := pow_lt_one₀ h.q_pos.le h.q_lt (by norm_num)
  linarith

lemma L2Hyp.K_nonneg : 0 ≤ KK p := by
  unfold KK; have := h.W_nonneg; have := h.q_pos; positivity

lemma L2Hyp.f_nonneg : 0 ≤ fc p := by
  unfold fc; have := h.K_nonneg; have := h.q_pos; have := h.q3_lt; positivity

lemma L2Hyp.K_le_W : KK p ≤ Wc p := by
  unfold KK; have := h.W_nonneg; have := h.q_pos
  rw [div_le_iff₀ (by linarith)]; nlinarith

lemma L2Hyp.W_eq : Wc p = (1 + (1 - p)) * KK p := by
  unfold KK; have := h.q_pos; field_simp

lemma L2Hyp.X_le_one (s r : ℕ) : Xc p s r ≤ 1 := by
  unfold Xc; split_ifs
  · have hq := h.q_pos; have hq1 := h.q_lt
    calc (-(1 - p)) ^ s ≤ |(-(1 - p)) ^ s| := le_abs_self _
      _ = (1 - p) ^ s := by rw [abs_pow, abs_neg, abs_of_pos hq]
      _ ≤ 1 := pow_le_one₀ hq.le hq1.le
  · norm_num

lemma L2Hyp.X_ge (s r : ℕ) : -(1 - p) ≤ Xc p s r := by
  have hq := h.q_pos; have hq1 := h.q_lt
  unfold Xc; split_ifs
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp; linarith
    · have : |(-(1 - p)) ^ s| ≤ 1 - p := by
        rw [abs_pow, abs_neg, abs_of_pos hq]
        calc (1 - p) ^ s ≤ (1 - p) ^ 1 := pow_le_pow_of_le_one hq.le hq1.le hs
          _ = 1 - p := pow_one _
      linarith [neg_abs_le ((-(1 - p)) ^ s)]
  · linarith

lemma L2Hyp.X_le_pow {s r m : ℕ} (hs : m ≤ s ∨ r ≠ 0) (hm : Even m ∨ m < s) :
    Xc p s r ≤ (1 - p) ^ m := by
  have hq := h.q_pos; have hq1 := h.q_lt
  unfold Xc; split_ifs with hr
  · rcases hs with hs | hs
    · calc (-(1 - p)) ^ s ≤ |(-(1 - p)) ^ s| := le_abs_self _
        _ = (1 - p) ^ s := by rw [abs_pow, abs_neg, abs_of_pos hq]
        _ ≤ (1 - p) ^ m := pow_le_pow_of_le_one hq.le hq1.le hs
    · exact absurd hr hs
  · positivity

lemma L2Hyp.F_le_W {n : ℕ} (Tr : Finset (Fin n)) (s r : ℕ) : Fst p t Tr s r ≤ Wc p := by
  unfold Fst F0 F1; split_ifs
  · have := h.X_ge s r; have := h.K_nonneg; rw [h.W_eq]; nlinarith
  · have := h.X_le_one s r; have := h.f_nonneg; have := h.lim4; nlinarith

lemma L2Hyp.F_le_K {n : ℕ} (Tr : Finset (Fin n)) {s r : ℕ} (hr : r ≠ 0) :
    Fst p t Tr s r ≤ KK p := by
  unfold Fst F0 F1 Xc; simp only [hr, if_false]
  split_ifs
  · simp
  · have := h.lim3; have := h.f_nonneg; have : 0 ≤ (1 - p) ^ 2 := by positivity
    nlinarith

lemma L2Hyp.F1_le_K {s r : ℕ} (hs : 1 ≤ s ∨ r ≠ 0) : F1 p t s r ≤ KK p := by
  unfold F1
  have hX : Xc p s r ≤ (1 - p) ^ 2 := by
    unfold Xc; split_ifs with hr
    · rcases hs with hs | hs
      · rcases Nat.lt_or_ge s 2 with hs2 | hs2
        · have : s = 1 := by omega
          subst this; simp; have := h.q_pos; nlinarith
        · exact h.X_le_pow (s := s) (r := 0) (Or.inl hs2) (Or.inl even_two) |>.trans_eq'
            (by unfold Xc; simp)
      · exact absurd hr hs
    · positivity
  have := h.lim3; have := h.f_nonneg; nlinarith

lemma L2Hyp.F1_le_S {s r : ℕ} (hs : 3 ≤ s) : F1 p t s r ≤ Sc p t := by
  unfold F1
  have hX : Xc p s r ≤ (1 - p) ^ 4 := by
    unfold Xc; split_ifs
    · rcases Nat.lt_or_ge s 4 with hs4 | hs4
      · have : s = 3 := by omega
        subst this; have := h.q_pos; have : 0 ≤ (1 - p) ^ 4 := by positivity
        have : 0 ≤ (1 - p) ^ 3 := by positivity
        nlinarith
      · exact h.X_le_pow (s := s) (r := 0) (Or.inl hs4) (Or.inl (by decide)) |>.trans_eq'
          (by unfold Xc; simp)
    · positivity
  have := h.lim2; have := h.f_nonneg; nlinarith

lemma L2Hyp.F1_lt_S {s r : ℕ} (hs : 3 ≤ s) : F1 p t s r < Sc p t := by
  unfold F1
  have hX : Xc p s r ≤ (1 - p) ^ 4 := by
    unfold Xc; split_ifs
    · rcases Nat.lt_or_ge s 4 with hs4 | hs4
      · have : s = 3 := by omega
        subst this; have := h.q_pos; have : 0 ≤ (1 - p) ^ 4 := by positivity
        have : 0 ≤ (1 - p) ^ 3 := by positivity
        nlinarith
      · exact h.X_le_pow (s := s) (r := 0) (Or.inl hs4) (Or.inl (by decide)) |>.trans_eq'
          (by unfold Xc; simp)
    · positivity
  have := h.lim2; have := h.f_nonneg; nlinarith

lemma L2Hyp.F1_lt_W (s r : ℕ) : F1 p t s r < Wc p := by
  unfold F1
  have := h.X_le_one s r; have := h.f_nonneg; have := h.lim4; nlinarith

/-- A fresh singleton: `L₁(q) − B = W`. -/
lemma L2Hyp.L1q : Lk 1 t (1 - p) - Bc p t = Wc p := by
  unfold Lk g Bc Wc h2
  rw [binEntropy_one_sub]
  push_cast; ring

/-- Resolving a pair. -/
lemma L2Hyp.F_pairres {n : ℕ} (Tr : Finset (Fin n)) (s r : ℕ) :
    uu p * Fst p t Tr s r + (1 - uu p) * Fst p t Tr (s + 1) r = Fst p t Tr s (r + 1) := by
  have hq := h.q_pos
  have hX : uu p * Xc p s r + (1 - uu p) * Xc p (s + 1) r = 0 := by
    unfold Xc uu; split_ifs
    · field_simp; ring
    · ring
  unfold Fst F0 F1
  split_ifs
  · rw [Xc_succ_r]; linear_combination (-KK p) * hX
  · rw [Xc_succ_r]; linear_combination (fc p) * hX

/-- Testing three fresh items: equation (pass). -/
lemma L2Hyp.F_pass (s r : ℕ) :
    Sc p t + (1 - p) ^ 3 * F0 p s r + (1 - (1 - p) ^ 3) * F1 p t s r = F0 p (s + 3) r := by
  have := h.q3_lt
  unfold F0 F1 dc fc
  rw [Xc_add_three]
  field_simp
  ring

/-- The tie value: the surplus of a triple member test at `X = 1`. -/
lemma L2Hyp.tie_identity :
    Lk 1 t (ac p) + ac p * Dc p t + 2 * (1 - ac p) * Bc p t + ac p * KK p
      + (1 - ac p) * KK p * (1 - (1 - p) ^ 2) - dc p t - fc p
      = (1 - p) * (1 - 2 * (1 - p) ^ 2) / (1 - (1 - p) ^ 3) := by
  have hp0 := h.p_pos; have hp1 := h.p_lt
  have hq : 0 < 1 - p := by linarith
  have hs : 0 < 2 - p := by linarith
  have hm : 0 < 3 - 3 * p + p ^ 2 := by nlinarith
  have hl := log_two_pos'
  have hent := binEntropy_triple hp0 hp1
  have e3 : binEntropy ((1 - p) ^ 3) = 3 * binEntropy p - ((1 - (1 - p) ^ 3) * binEntropy (ac p)
      + (1 - (1 - p) ^ 3) * ac p * binEntropy ((1 - p) / (1 + (1 - p)))
      + ((1 - (1 - p) ^ 3) * ac p * (1 - (1 - p) / (1 + (1 - p)))
          + 2 * (1 - (1 - p) ^ 3) * (1 - ac p)) * binEntropy p) := by linarith
  have r1 : 1 - (1 - p) ^ 3 = p * (3 - 3 * p + p ^ 2) := by ring
  have r2 : ac p = (1 - p) * (2 - p) / (3 - 3 * p + p ^ 2) := by
    unfold ac; rw [r1]; field_simp; ring
  unfold dc fc Sc Dc Bc KK Wc cc uu Lk g h2
  rw [e3]
  generalize binEntropy (ac p) = Ha
  generalize binEntropy ((1 - p) / (1 + (1 - p))) = Hv
  generalize binEntropy p = Hp
  rw [r2]
  have r4 : 1 + (1 - p) = 2 - p := by ring
  rw [r4, r1]
  push_cast
  field_simp
  ring

lemma L2Hyp.tie_nonneg : 0 ≤ (1 - p) * (1 - 2 * (1 - p) ^ 2) / (1 - (1 - p) ^ 3) := by
  have hq := h.q_pos; have hq2 := h.q_sq_le; have h3 := h.q3_lt
  apply div_nonneg _ h3.le
  apply mul_nonneg hq.le; linarith

lemma L2Hyp.ac_lt_one : ac p < 1 := by
  have h3 := h.q3_lt; have hq := h.q_pos
  unfold ac; rw [div_lt_one h3]; linarith [h.p_pos]

lemma L2Hyp.ac_pos : 0 < ac p := by
  have := h.q3_lt; have := h.q_pos; have := h.q_lt
  unfold ac
  have : (1 - p) ^ 3 < 1 - p := by
    have : (1 - p) ^ 2 < 1 := by nlinarith
    nlinarith
  positivity

/-- Testing a member of the positive triple. -/
lemma L2Hyp.F_triple (s r : ℕ) :
    s * Bc p t + r * Dc p t + F1 p t s r
      ≤ Lk 1 t (ac p) + ac p * (s * Bc p t + (r + 1 : ℕ) * Dc p t + F0 p s (r + 1))
        + (1 - ac p) * ((s + 2 : ℕ) * Bc p t + r * Dc p t + F0 p (s + 2) r) := by
  have hid := h.tie_identity
  have h0 := h.tie_nonneg
  have hX := h.X_le_one s r
  have hK := h.K_nonneg
  have hf := h.f_nonneg
  have ha := h.ac_lt_one
  unfold F0 F1 at *
  rw [Xc_succ_r, Xc_add_two]
  push_cast
  have : 0 ≤ (1 - Xc p s r) * ((1 - ac p) * KK p * (1 - p) ^ 2 + fc p) := by
    apply mul_nonneg (by linarith)
    have : 0 ≤ (1 - ac p) * KK p * (1 - p) ^ 2 := by
      apply mul_nonneg (mul_nonneg (by linarith) hK); positivity
    linarith
  nlinarith

end

end InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

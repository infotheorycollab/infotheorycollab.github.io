import InfoTheory.PaperProofs.PoissonIsiHighPeakConstantSupport.Upper

/-! Choice of the parameters, and the rate `O(A^{-1/8} log A)` in the upper bound. -/

noncomputable section
namespace InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
open Set
open scoped ENNReal NNReal

/-- The high-peak constant for the eigenvalue `r`. -/
def constOf (p0 r : ℝ) : ℝ := Real.log (p0 * r) - 1 / 2 * Real.log (2 * Real.pi * Real.exp 1)

variable {p0 p1 r l0 : ℝ} {psi : ℝ → ℝ}

/-- The parameters used at peak `a ^ 8`. -/
def choice (l0 p0 p1 r : ℝ) (psi : ℝ → ℝ) (a : ℝ) : Params where
  l0 := l0
  p0 := p0
  p1 := p1
  A := a ^ 8
  r := r
  d := p0 * a ^ 6
  eta := (2 * a)⁻¹
  Z := p0 * a ^ 4 * r + 4 * (Real.sqrt (2 * p0) * a ^ 3) * (psi 0 / psi 1)
  B := Real.log (2 * a) + (Real.log (psi 0) - Real.log (psi 1)) +
    2 * Real.log (l0 + (p0 + p1) * a ^ 8 + 2)
  M := l0 + (p0 + p1) * a ^ 8
  psi := psi
  T := ⌈a⌉₊
  G := ⌈a ^ 8⌉₊

lemma sqrt_pow_eight {a : ℝ} (ha : 0 ≤ a) : Real.sqrt (a ^ 8) = a ^ 4 := by
  rw [show a ^ 8 = (a ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]

lemma choice_good (h : PerronPair p0 p1 r psi) (h0 : 0 < p0) (h1 : 0 ≤ p1) (h01 : p1 ≤ p0)
    (hl : 0 ≤ l0) {a : ℝ} (ha : 1 ≤ a) (ha1 : 1 / p0 ≤ a) (ha2 : 1 / (p0 * r) ≤ a) :
    (choice l0 p0 p1 r psi a).Good := by
  have ha0 : 0 < a := by linarith
  have hr := h.r_pos
  have hp0 := h.pos 0
  have hp1 := h.pos 1
  have hpow : ∀ k : ℕ, 0 < k → a ≤ a ^ k := fun k hk => le_self_pow₀ ha hk.ne'
  refine
    { perron := h, h0 := h0, h1 := h1, h01 := h01, hl := hl, hA := by simp only [choice]; positivity
      hd := ?_, eta0 := by simp only [choice]; positivity, eta1 := ?_, hZ1 := ?_, hZ := ?_
      hM := le_rfl, hB := ?_, hT := Nat.ceil_pos.mpr ha0
      hG := Nat.ceil_pos.mpr (by positivity) }
  · have h2 := (div_le_iff₀ h0).mp ha1
    have h3 := mul_le_mul_of_nonneg_left (hpow 6 (by norm_num)) h0.le
    simp only [choice]; linarith
  · simp only [choice]; exact inv_lt_one_of_one_lt₀ (by linarith)
  · have hpr : 0 < p0 * r := by positivity
    have h2 := (div_le_iff₀ hpr).mp ha2
    have h3 := mul_le_mul_of_nonneg_left (hpow 4 (by norm_num)) hpr.le
    have h4 : 0 ≤ 4 * (Real.sqrt (2 * p0) * a ^ 3) * (psi 0 / psi 1) := by positivity
    simp only [choice]; nlinarith
  · have e : Real.sqrt (2 * (p0 * a ^ 6)) = Real.sqrt (2 * p0) * a ^ 3 := by
      rw [show 2 * (p0 * a ^ 6) = 2 * p0 * (a ^ 3) ^ 2 by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    simp only [choice]
    rw [sqrt_pow_eight ha0.le, e]
  · simp only [choice, Params.osc]
    rw [Real.log_inv, neg_neg]

/-! Elementary estimates used below, stated for real numbers. -/

lemma aux_B {a S M L b : ℝ} (ha : 1 ≤ a) (hS : 0 < S) (hL : 0 ≤ L) (hM : 0 < M)
    (hMle : M ≤ S * a ^ 8) (hb : b = L + Real.log 2 + 2 * Real.log (S + 2) + 17) :
    Real.log (2 * a) + L + 2 * Real.log (M + 2) ≤ b * (1 + Real.log a) := by
  have ha0 : 0 < a := by linarith
  have hl0 : 0 ≤ Real.log a := Real.log_nonneg ha
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlS : 0 ≤ Real.log (S + 2) := Real.log_nonneg (by linarith)
  have h2 : Real.log (M + 2) ≤ Real.log (S + 2) + 8 * Real.log a := by
    have h3 : M + 2 ≤ (S + 2) * a ^ 8 := by
      have : 1 ≤ a ^ 8 := one_le_pow₀ ha
      rw [add_mul]; linarith
    have h4 := Real.log_le_log (by positivity) h3
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h4
    push_cast at h4; exact h4
  have h5 : 0 ≤ (L + Real.log 2 + 2 * Real.log (S + 2)) * Real.log a := by positivity
  have e : b * (1 + Real.log a) = b + (L + Real.log 2 + 2 * Real.log (S + 2)) * Real.log a +
      17 * Real.log a := by rw [hb]; ring
  rw [Real.log_mul two_ne_zero ha0.ne', e]; linarith

lemma aux_rst {a G T x L b : ℝ} (ha : 1 ≤ a) (hb0 : 0 < b) (hL : 0 ≤ L) (hG1 : a ^ 8 ≤ G)
    (hG2 : G ≤ a ^ 8 + 1) (hT1 : a ≤ T) (hx : x ≤ 2 * b * (1 + Real.log a) * a ^ 3)
    (h0 : 0 ≤ Real.log (G + 1) + L + x / G) :
    (Real.log (G + 1) + L + x / G) / T ≤
      (Real.log 3 + 8 + L + 2 * b) * ((1 + Real.log a) / a) := by
  have ha0 : 0 < a := by linarith
  have hl0 : 0 ≤ Real.log a := Real.log_nonneg ha
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h8 : 1 ≤ a ^ 8 := one_le_pow₀ ha
  have hG0 : 0 < G := by linarith
  have h2 : Real.log (G + 1) ≤ Real.log 3 + 8 * Real.log a := by
    have h3 : G + 1 ≤ 3 * a ^ 8 := by linarith
    have h4 := Real.log_le_log (by positivity) h3
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h4
    push_cast at h4; exact h4
  have h3 : x / G ≤ 2 * b * (1 + Real.log a) := by
    rw [div_le_iff₀ hG0]
    exact hx.trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ ha (by norm_num)).trans hG1) (by positivity))
  have h4 : Real.log (G + 1) + L + x / G ≤
      (Real.log 3 + 8 + L + 2 * b) * (1 + Real.log a) := by
    have h5 : 0 ≤ (Real.log 3 + L) * Real.log a := by positivity
    have e : (Real.log 3 + 8 + L + 2 * b) * (1 + Real.log a) = Real.log 3 + 8 + L +
        (Real.log 3 + L) * Real.log a + 8 * Real.log a + 2 * b * (1 + Real.log a) := by ring
    rw [e]; linarith
  calc _ ≤ (Real.log (G + 1) + L + x / G) / a := div_le_div_of_nonneg_left h0 ha0 hT1
    _ ≤ (Real.log 3 + 8 + L + 2 * b) * (1 + Real.log a) / a :=
        div_le_div_of_nonneg_right h4 ha0.le
    _ = _ := by ring

lemma aux_eta {a : ℝ} (ha : 1 ≤ a) : -Real.log (1 - (2 * a)⁻¹) ≤ 1 / a := by
  have ha0 : 0 < a := by linarith
  have e2 : (2 * a)⁻¹ = 1 / a / 2 := by field_simp
  have h6 : 0 < 1 / a := by positivity
  have h7 : 1 / a ≤ 1 := (div_le_one ha0).mpr ha
  rw [e2]
  set t := 1 / a
  have h3 : 0 < 1 - t / 2 := by linarith
  have h4 := Real.one_sub_inv_le_log_of_pos h3
  have h5 : (1 - t / 2)⁻¹ ≤ 1 + t := by
    rw [inv_le_iff_one_le_mul₀ h3]
    nlinarith
  linarith

lemma aux_root {a M : ℝ} (ha : 1 ≤ a) (h0 : 0 < p0) (hMge : p0 * a ^ 8 ≤ M) :
    2 * Real.sqrt M / (M + 2) ≤ 2 / Real.sqrt p0 * (1 / a) := by
  have ha0 : 0 < a := by linarith
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hMge
  have h2 : Real.sqrt p0 * a ≤ Real.sqrt M := by
    have h3 : Real.sqrt p0 * a ^ 4 ≤ Real.sqrt M := by
      rw [← sqrt_pow_eight ha0.le, ← Real.sqrt_mul h0.le]; exact Real.sqrt_le_sqrt hMge
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ ha (by norm_num)) (Real.sqrt_nonneg _)).trans h3
  have hsp := Real.sqrt_pos.mpr h0
  have hsM0 := Real.sqrt_pos.mpr hM0
  calc _ ≤ 2 * Real.sqrt M / M := div_le_div_of_nonneg_left (by positivity) hM0 (by linarith)
    _ = 2 / Real.sqrt M := by
        rw [div_eq_div_iff hM0.ne' hsM0.ne', mul_assoc, Real.mul_self_sqrt hM0.le]
    _ ≤ 2 / (Real.sqrt p0 * a) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
    _ = _ := by field_simp

set_option maxHeartbeats 1000000 in
/-- **Upper bound with rate**, in the variable `a = A^{1/8}`. -/
theorem capN_le_rate (h : PerronPair p0 p1 r psi) (h0 : 0 < p0) (h1 : 0 ≤ p1) (h01 : p1 ≤ p0)
    (hl : 0 ≤ l0) : ∃ C : ℝ, 0 ≤ C ∧ ∃ a0 : ℝ, 1 ≤ a0 ∧ ∀ a, a0 ≤ a → ∀ n : ℕ, 0 < n →
      capN l0 p0 p1 (a ^ 8) n ≤ ENNReal.ofReal (4 * Real.log a + constOf p0 r +
        (Real.log (psi 0) - Real.log (psi 1)) / n + C * ((1 + Real.log a) / a)) := by
  have hr := h.r_pos
  have hp0 := h.pos 0
  have hp1 := h.pos 1
  set L := Real.log (psi 0) - Real.log (psi 1) with hL
  have hL0 : 0 ≤ L := sub_nonneg.mpr (Real.log_le_log hp1 (h.le_zero h0 h1 ⟨zero_le_one, le_rfl⟩))
  set S := l0 + (p0 + p1) with hS
  have hS0 : 0 < S := by positivity
  set b := L + Real.log 2 + 2 * Real.log (S + 2) + 17 with hb
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlS : 0 ≤ Real.log (S + 2) := Real.log_nonneg (by linarith)
  have hb0 : 0 < b := by positivity
  set c1 := 4 * Real.sqrt (2 * p0) * (psi 0 / psi 1) / (p0 * r) with hc1
  have hc10 : 0 ≤ c1 := by positivity
  set K := 2 * b * (Real.sqrt S + 1) / p0 with hK
  have hK0 : 0 ≤ K := by positivity
  set D := 1 + c1 + 5 / 2 + 2 / Real.sqrt p0 + K with hD
  have hD0 : 0 ≤ D := by positivity
  set E := Real.log 3 + 8 + L + 2 * b with hE
  have hE0 : 0 ≤ E := by positivity
  set c2 := Real.log 2 + L + 2 * Real.log 3 + |constOf p0 r| with hc2
  refine ⟨D + E, by positivity, max 1 (max (1 / p0) (max (1 / (p0 * r)) (Real.exp c2))),
    le_max_left _ _, fun a haa n hn => ?_⟩
  obtain ⟨ha, haa⟩ := max_le_iff.mp haa
  obtain ⟨ha1, haa⟩ := max_le_iff.mp haa
  obtain ⟨ha2, ha3⟩ := max_le_iff.mp haa
  have ha0 : 0 < a := by linarith
  set l := Real.log a with hla
  have hl0 : 0 ≤ l := Real.log_nonneg ha
  have hlc : c2 ≤ l := (Real.le_log_iff_exp_le ha0).mpr ha3
  have hpow : ∀ k : ℕ, 1 ≤ a ^ k := fun k => one_le_pow₀ ha
  set P := choice l0 p0 p1 r psi a with hP
  have hg : P.Good := choice_good h h0 h1 h01 hl ha ha1 ha2
  have hosc : P.osc = L := rfl
  have hT1 : a ≤ (P.T : ℝ) := Nat.le_ceil a
  have hT2 : (P.T : ℝ) ≤ 2 * a := by
    have := (Nat.ceil_lt_add_one ha0.le).le
    calc (P.T : ℝ) ≤ a + 1 := this
      _ ≤ 2 * a := by linarith
  have hG1 : a ^ 8 ≤ (P.G : ℝ) := Nat.le_ceil _
  have hG2 : (P.G : ℝ) ≤ a ^ 8 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hM : P.M = l0 + (p0 + p1) * a ^ 8 := rfl
  have fB : P.B = Real.log (2 * a) + L + 2 * Real.log (P.M + 2) := rfl
  have fkap : P.kap = P.B * (p0 * a ^ 8) / (p0 * a ^ 6) := rfl
  have fdrift : P.drift = P.kap * P.T * ((Real.sqrt P.M + 1) / (p0 * a ^ 8)) := rfl
  have frst : P.rst = Real.log ((P.G : ℝ) + 1) + L + P.kap * P.T / P.G := rfl
  have feta : P.eta = (2 * a)⁻¹ := rfl
  have fZ : P.Z = p0 * a ^ 4 * r + 4 * (Real.sqrt (2 * p0) * a ^ 3) * (psi 0 / psi 1) := rfl
  have fcap : capN P.l0 P.p0 P.p1 P.A n = capN l0 p0 p1 (a ^ 8) n := rfl
  clear_value P l c2 E D K c1 b S L
  have hMle : P.M ≤ S * a ^ 8 := by
    rw [hM, hS]; nlinarith [mul_le_mul_of_nonneg_left (hpow 8) hl]
  have hMge : p0 * a ^ 8 ≤ P.M := by
    rw [hM]; nlinarith [mul_nonneg h1 (show 0 ≤ a ^ 8 by positivity)]
  have hM0 : 0 < P.M := lt_of_lt_of_le (by positivity) hMge
  have hlog2a : Real.log (2 * a) = Real.log 2 + l := by
    rw [hla]; exact Real.log_mul two_ne_zero ha0.ne'
  -- the penalty rate
  have hB : P.B ≤ b * (1 + l) := by
    rw [fB, hla]; exact aux_B ha hS0 hL0 hM0 hMle hb
  have hB0 := hg.B0
  have hkap : P.kap = P.B * a ^ 2 := by
    rw [fkap]; field_simp
  have hkT : P.kap * P.T ≤ 2 * b * (1 + l) * a ^ 3 := by
    rw [hkap]
    calc _ ≤ (b * (1 + l)) * a ^ 2 * (2 * a) := by gcongr
      _ = _ := by ring
  have hkT0 : 0 ≤ P.kap * P.T := by have := hg.kap0; positivity
  set q := (1 + l) / a with hq
  clear_value q
  have hq1 : 1 / a ≤ q := by rw [hq]; gcongr; linarith
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hsM : Real.sqrt P.M ≤ Real.sqrt S * a ^ 4 := by
    rw [← sqrt_pow_eight ha0.le, ← Real.sqrt_mul hS0.le]
    exact Real.sqrt_le_sqrt hMle
  have hdrift : P.drift ≤ K * q := by
    rw [fdrift]
    have h2 : Real.sqrt P.M + 1 ≤ (Real.sqrt S + 1) * a ^ 4 := by nlinarith [hpow 4]
    calc _ ≤ (2 * b * (1 + l) * a ^ 3) * (((Real.sqrt S + 1) * a ^ 4) / (p0 * a ^ 8)) := by gcongr
      _ = _ := by rw [hK, hq]; field_simp
  have hrst : P.rst / P.T ≤ E * q := by
    have hr0 := hg.rst0
    rw [frst] at hr0 ⊢
    rw [hE, hq, hla]
    rw [hla] at hkT
    exact aux_rst ha hb0 hL0 hG1 hG2 hT1 hkT hr0
  -- the remaining small terms
  have heta : -Real.log (1 - P.eta) ≤ 1 / a := by rw [feta]; exact aux_eta ha
  have hZ : Real.log P.Z ≤ Real.log (p0 * r) + 4 * l + c1 * (1 / a) := by
    have e : P.Z = p0 * r * a ^ 4 * (1 + c1 * (1 / a)) := by
      rw [fZ, hc1]; field_simp
    have h2 : 0 < 1 + c1 * (1 / a) := by positivity
    rw [e, Real.log_mul (by positivity) h2.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow, ← hla]
    have := Real.log_le_sub_one_of_pos h2
    push_cast; linarith
  have hroot : 2 * Real.sqrt P.M / (P.M + 2) ≤ 2 / Real.sqrt p0 * (1 / a) :=
    aux_root ha h0 hMge
  set V := 4 * l + constOf p0 r + D * q with hV
  clear_value V
  have hc := neg_abs_le (constOf p0 r)
  have hDq : K * q ≤ D * q := by
    refine mul_le_mul_of_nonneg_right ?_ hq0
    have : 0 ≤ 2 / Real.sqrt p0 := by positivity
    rw [hD]; linarith
  have hDq0 : 0 ≤ D * q := by positivity
  have hV0 : 0 ≤ V := by rw [hV]; linarith
  have hsmall : -Real.log P.eta + P.osc + 2 * Real.log (a + 2) + P.drift ≤ V := by
    have e : -Real.log P.eta = Real.log 2 + l := by
      rw [feta, Real.log_inv, neg_neg, hlog2a]
    have h2 : Real.log (a + 2) ≤ Real.log 3 + l := by
      rw [hla, ← Real.log_mul (by norm_num) ha0.ne']
      exact Real.log_le_log (by positivity) (by linarith)
    rw [e, hosc, hV]; linarith
  have hbig : -Real.log (1 - P.eta) + Real.log P.Z -
      1 / 2 * Real.log (2 * Real.pi * Real.exp 1) + 5 / (2 * a) +
        2 * Real.sqrt P.M / (P.M + 2) + P.drift ≤ V := by
    have e5 : 5 / (2 * a) = 5 / 2 * (1 / a) := by field_simp
    have h2 := mul_le_mul_of_nonneg_left hq1 (show 0 ≤ 1 + c1 + 5 / 2 + 2 / Real.sqrt p0 by
      positivity)
    have h3 : D * q = (1 + c1 + 5 / 2 + 2 / Real.sqrt p0) * q + K * q := by rw [hD]; ring
    rw [e5, hV, h3]
    unfold constOf
    linarith
  have hfin := Params.capN_le_param hg ha0 hV0 hsmall hbig hn
  rw [fcap] at hfin
  refine hfin.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hosc, hV]
  have : (D + E) * q = D * q + E * q := by ring
  linarith

end InfoTheory.PaperProofs.PoissonIsiHighPeakConstant

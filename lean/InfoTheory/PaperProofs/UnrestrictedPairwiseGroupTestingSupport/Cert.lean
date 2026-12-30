import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.Root

/-!
# Lemma 3: the certified scalar inequalities, and the hypotheses of Lemmas 1–2

`CertChecks p t M N ρ z top` is the list of the 44 strict inequalities (43 when `top`) that the
interval-arithmetic script `verify_group_audit.py` (function `pair` with `finite=True`, called by
`certify` on the five rows of Table IV) checks on every accepted closed box. The fields are written
in the order of the script, each as `0 < (larger side) - (smaller side)` with the script's
expressions. The constants are the exact reals of `Constants.lean` and `Lemma2Consts.lean`:
`B = c - 1 + g(q) + tq` (`Bc_script`), `D = g(u) + tu + (1-u) B`, `L = J`, `A`, `x`, `v`,
`H = 1 - c = W`, `K = H/(1+q)`, `a`, `b`, `s = S`, `d`, `f`. Products `q*q` of the script are
written `(1-p)^2`.

`NumericCert` states that the checks hold on the five closed parameter intervals of Table IV
(`[.29289,.31]`, `[.31,.33]`, `[.33,.36]`, `[.36,.376]`, `[.376,.382]`). It is the statement that the
script certifies (NUMERIC); it is not proved in Lean.

Everything else needed by Lemmas 1–2 is proved here from `p ∈ [R, U]`: `q² ≤ 1/2`, `q ≤ .72`,
`W ≥ 0`, the signs of `t`, the bounds `M, N ≤ .46`, `ρ, z ∈ (0,1)` and the last-row singleton
intercept (which equals `W`).
-/

namespace InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

open Real

/-- The lower cutoff `R = 1 - 1/√2`. -/
noncomputable def Rc : ℝ := 1 - 1 / √2
/-- The upper cutoff `U = (3 - √5)/2`. -/
noncomputable def Uc : ℝ := (3 - √5) / 2

/-- The certified inequalities of one row of Table IV (script order). -/
structure CertChecks (p t M N ρ z : ℝ) (top : Bool) : Prop where
  c01 : 0 < Bc p t - t * (1 - p)
  c02 : 0 < Dc p t
  c03 : 0 < M - Bc p t
  c04 : 0 < N - Dc p t
  c05 : 0 < M - (1 - p) * (g' ρ + t)
  c06 : 0 < Jc p t
  c07 : 0 < N - ((1 - p) - uu p) * Jc p t - p * M
  c08 : 0 < N + uu p * Jc p t - M
  c09 : 0 < Ac p t + 2 * uu p * M
  c10 : 0 < Ac p t + M - N
  c11 : 0 < -g' z - 2 * t
  c12 : 0 < g' z + 2 * t + N / (1 - p) ^ 2 - Dc p t
  c13 : 0 < g z + g' z * (xc p t N - z) + 2 * t * xc p t N - Bc p t
  c14 : top = false → 0 < g ρ + g' ρ * ((1 - p) - ρ) + t * (1 - p) - Bc p t
  c15 : 0 < Dc p t - Bc p t
  c16 : 0 < 7 / 100 - Dc p t
  c17 : 0 < -g' ((1 - p) * vc p t N) - 2 * t
  c18 : 0 < g ((1 - p) * vc p t N) + 2 * t * ((1 - p) * vc p t N) - 2 * Dc p t
  c19 : 0 < -g' ((1 - p) ^ 2 * vc p t N) - 3 * t
  c20 : 0 < g ((1 - p) ^ 2 * vc p t N) + 3 * t * ((1 - p) ^ 2 * vc p t N) - 3 * Dc p t
  c21 : 0 < -g' ((1 - p) ^ 3) - 3 * t
  c22 : 0 < g ((1 - p) ^ 3) + 3 * t * (1 - p) ^ 3 - 3 * Bc p t
  c23 : 0 < -g' ((1 - p) ^ 4) - 4 * t
  c24 : 0 < g ((1 - p) ^ 4) + 4 * t * (1 - p) ^ 4 - 4 * Dc p t
  /-- Six checks, `k = 5, …, 10`. -/
  c25_30 : ∀ k : ℕ, 5 ≤ k → k ≤ 10 → 0 < g ((1 - p) ^ k) - k * Dc p t - Wc p
  c31 : 0 < g (Qc ^ 11) - 11 * (7 / 100 * Qc ^ 11 + 46 / 100 * Qc ^ 10) - Wc p
  c32 : 0 < Sc p t
  c33 : 0 < Sc p t - dc p t - fc p * (1 - p) ^ 4
  c34 : 0 < KK p - dc p t - fc p * (1 - p) ^ 2
  c35 : 0 < Wc p - dc p t - fc p
  c36 : 0 < g (bc p) - Wc p
  c37 : 0 < g (ac p * (1 - p)) + 2 * t * (ac p * (1 - p)) - Bc p t
      + ac p * (1 - p) * (Dc p t + KK p) - KK p
  c38 : 0 < g (ac p * uu p) - Dc p t - KK p
  c39 : 0 < g (uu p * (1 - p)) + 2 * t * (uu p * (1 - p)) - Bc p t - Dc p t - KK p
  c40 : 0 < g (uu p * uu p) - 2 * Dc p t - KK p
  c41 : 0 < g (uu p * (1 - p) ^ 2) - 3 * Dc p t - Wc p
  c42 : 0 < g (ac p * (1 - p) ^ 2) - 2 * Bc p t - Wc p
  c43 : 0 < g ((1 - p) ^ 4) - 4 * Bc p t - Wc p
  c44 : 0 < g (uu p * (1 - p) ^ 3) - 4 * Dc p t - Wc p

/-- `N` on the first row of Table IV. -/
noncomputable def N1 (p : ℝ) : ℝ := 211 / 1000 + 65 / 100 * (p - 2928 / 10000)

/-- **Lemma 3** (numerical statement): the checks hold on the five rows of Table IV, with the
parameters `(t, M, N, ρ, z)` of the table (`z = x` on the first three rows). Certified by
outward-rounded interval arithmetic; not proved in Lean. -/
def NumericCert : Prop :=
  (∀ p : ℝ, 29289 / 100000 ≤ p → p ≤ 31 / 100 →
      CertChecks p (8 / 1000) (21 / 100) (N1 p) (54 / 100) (xc p (8 / 1000) (N1 p)) false) ∧
  (∀ p : ℝ, 31 / 100 ≤ p → p ≤ 33 / 100 →
      CertChecks p (24 / 1000) (46 / 100) (35 / 100) (60 / 100) (xc p (24 / 1000) (35 / 100)) false) ∧
  (∀ p : ℝ, 33 / 100 ≤ p → p ≤ 36 / 100 →
      CertChecks p 0 (46 / 100) (35 / 100) (60 / 100) (xc p 0 (35 / 100)) false) ∧
  (∀ p : ℝ, 36 / 100 ≤ p → p ≤ 376 / 1000 →
      CertChecks p 0 (46 / 100) (35 / 100) (60 / 100) (38 / 100) false) ∧
  (∀ p : ℝ, 376 / 1000 ≤ p → p ≤ 382 / 1000 →
      CertChecks p 0 (46 / 100) (35 / 100) (1 - p) (38 / 100) true)

/-! ### The script's form of `B` -/

lemma g_one_sub' (p : ℝ) : g (1 - p) = 1 - h2 p := by
  unfold g h2; rw [binEntropy_one_sub]

lemma Bc_script (p t : ℝ) : Bc p t = cc p - 1 + g (1 - p) + t * (1 - p) := by
  rw [g_one_sub']; unfold Bc; ring

/-! ### The cutoffs -/

lemma sqrt2_gt : (141421 / 100000 : ℝ) < √2 := by
  rw [lt_sqrt (by norm_num)]; norm_num

lemma sqrt5_gt : (2236 / 1000 : ℝ) < √5 := by
  rw [lt_sqrt (by norm_num)]; norm_num

lemma Rc_gt : (29289 / 100000 : ℝ) < Rc := by
  unfold Rc
  have h := sqrt2_gt
  have hpos : (0 : ℝ) < √2 := by positivity
  have : 1 / √2 < 70711 / 100000 := by
    rw [div_lt_iff₀ hpos]; nlinarith
  linarith

lemma Uc_lt : Uc < 382 / 1000 := by
  unfold Uc; have := sqrt5_gt; linarith

lemma Rc_pos : 0 < Rc := lt_trans (by norm_num) Rc_gt

lemma Uc_lt_one : Uc < 1 := lt_trans Uc_lt (by norm_num)

lemma q_sq_le_of_R {p : ℝ} (hp : Rc ≤ p) (hp1 : p ≤ 1) : (1 - p) ^ 2 ≤ 1 / 2 := by
  unfold Rc at hp
  have h2 : (0 : ℝ) < √2 := by positivity
  have hs : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have hq : 1 - p ≤ 1 / √2 := by linarith
  have hq0 : 0 ≤ 1 - p := by linarith
  have : (1 - p) ^ 2 ≤ (1 / √2) ^ 2 := pow_le_pow_left₀ hq0 hq 2
  calc (1 - p) ^ 2 ≤ (1 / √2) ^ 2 := this
    _ = 1 / 2 := by field_simp; linarith

lemma W_nonneg_of_U {p : ℝ} (hp : p ≤ Uc) : 0 ≤ Wc p := by
  unfold Uc at hp
  have hs : √5 * √5 = 5 := mul_self_sqrt (by norm_num)
  have h5 : 0 ≤ √5 := sqrt_nonneg 5
  have hpos : 0 < 1 + (1 - p) := by nlinarith
  have hfac : (1 - p) ^ 2 - p = (p - (3 - √5) / 2) * (p - (3 + √5) / 2) := by nlinarith
  have hW : Wc p = ((1 - p) ^ 2 - p) / (1 + (1 - p)) := by
    unfold Wc cc; field_simp; ring
  rw [hW]
  apply div_nonneg _ hpos.le
  rw [hfac]
  apply mul_nonneg_of_nonpos_of_nonpos <;> nlinarith

/-- `x ∈ (0,1)` when `0 < D < N` and `q ∈ (0,1)`. -/
lemma xc_mem {p t N : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hD : 0 < Dc p t) (hN : 0 < N - Dc p t) :
    0 < xc p t N ∧ xc p t N < 1 := by
  unfold xc
  have hq : 0 < 1 - p := by linarith
  have hq2 : (1 - p) ^ 2 < 1 := by nlinarith
  have hq2' : 0 < (1 - p) ^ 2 := by positivity
  have hden : 0 < N - Dc p t * (1 - p) ^ 2 := by nlinarith
  constructor
  · apply div_pos (mul_pos hq2' hN) hden
  · rw [div_lt_one hden]; nlinarith

/-- From the certified checks and the analytic side conditions to the hypotheses of Lemma 2. -/
theorem L2Hyp_of_checks {p t M N ρ z : ℝ} {top : Bool} (hR : Rc ≤ p) (hU : p ≤ Uc)
    (ht : 0 ≤ t) (hM : M ≤ 46 / 100) (hN : N ≤ 46 / 100) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hz0 : 0 < z) (hz1 : z < 1) (htop : top = true → ρ = 1 - p)
    (c : CertChecks p t M N ρ z top) : L2Hyp p t M N ρ z := by
  have hp0 : 0 < p := lt_of_lt_of_le Rc_pos hR
  have hp1 : p < 1 := lt_of_le_of_lt hU Uc_lt_one
  have hW := W_nonneg_of_U hU
  have hRp : (29289 / 100000 : ℝ) ≤ p := le_trans Rc_gt.le hR
  refine
    { p_pos := hp0, p_lt := hp1, q_sq_le := q_sq_le_of_R hR hp1.le,
      q_le_Q := by unfold Qc; linarith, t_nonneg := ht, M_le := hM, N_le := hN,
      rho_pos := hρ0, rho_lt := hρ1, z_pos := hz0, z_lt := hz1,
      B_tq := c.c01, D_pos := c.c02, M_B := c.c03, N_D := c.c04, single_slope := c.c05,
      J_pos := c.c06, pairJ1 := c.c07, pairJ2 := c.c08, A1 := c.c09, A2 := c.c10,
      corner_slope1 := c.c11, corner_slope2 := c.c12, corner_val := ?_,
      single_intercept := ?_, D_B := c.c15, D_small := c.c16,
      drop1_slope := by linarith [c.c17], drop1_val := c.c18,
      drop2_slope := by linarith [c.c19], drop2_val := c.c20,
      drop3_slope := by linarith [c.c21], drop3_val := c.c22,
      drop4_slope := by linarith [c.c23], drop4_val := c.c24,
      large := fun k h5 h10 => by linarith [c.c25_30 k h5 h10],
      tail := by linarith [c.c31],
      W_nonneg := hW,
      lim1 := c.c32, lim2 := by linarith [c.c33], lim3 := by linarith [c.c34],
      lim4 := by linarith [c.c35], row1 := by linarith [c.c36],
      row2 := by linarith [c.c38], row3 := by unfold Lk; push_cast; linarith [c.c37],
      row4 := by unfold Lk; push_cast; linarith [c.c39], row5 := by linarith [c.c40],
      row6 := by linarith [c.c41], row7 := by linarith [c.c42], row8 := by linarith [c.c43],
      row9 := by linarith [c.c44],
      largeW := fun k h5 h10 => by linarith [c.c25_30 k h5 h10],
      tailW := by linarith [c.c31] }
  · unfold ell; linarith [c.c13]
  · cases htop' : top
    · unfold ell; linarith [c.c14 htop']
    · have hρ := htop htop'
      subst hρ
      unfold ell
      have hL : Lk 1 t (1 - p) - Bc p t = Wc p := by
        unfold Lk g Bc Wc h2
        rw [binEntropy_one_sub]
        push_cast; ring
      unfold Lk at hL
      push_cast at hL
      simp only [sub_self, mul_zero, add_zero]
      linarith

/-- Lemma 3 delivers the hypotheses of Lemmas 1–2 at every `p ∈ [R, U]`. -/
theorem exists_L2Hyp (hc : NumericCert) {p : ℝ} (hR : Rc ≤ p) (hU : p ≤ Uc) :
    ∃ t M N ρ z, L2Hyp p t M N ρ z := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := hc
  have hp0 : 0 < p := lt_of_lt_of_le Rc_pos hR
  have hp1 : p < 1 := lt_of_le_of_lt hU Uc_lt_one
  have hRp : (29289 / 100000 : ℝ) ≤ p := le_trans Rc_gt.le hR
  have hUp : p ≤ 382 / 1000 := le_trans hU Uc_lt.le
  rcases le_or_gt p (31 / 100) with h1 | h1
  · have c := r1 p hRp h1
    obtain ⟨hz0, hz1⟩ := xc_mem hp0 hp1 c.c02 c.c04
    exact ⟨_, _, _, _, _, L2Hyp_of_checks hR hU (by norm_num) (by norm_num)
      (by unfold N1; linarith) (by norm_num) (by norm_num) hz0 hz1 (by simp) c⟩
  rcases le_or_gt p (33 / 100) with h2 | h2
  · have c := r2 p h1.le h2
    obtain ⟨hz0, hz1⟩ := xc_mem hp0 hp1 c.c02 c.c04
    exact ⟨_, _, _, _, _, L2Hyp_of_checks hR hU (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hz0 hz1 (by simp) c⟩
  rcases le_or_gt p (36 / 100) with h3 | h3
  · have c := r3 p h2.le h3
    obtain ⟨hz0, hz1⟩ := xc_mem hp0 hp1 c.c02 c.c04
    exact ⟨_, _, _, _, _, L2Hyp_of_checks hR hU le_rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hz0 hz1 (by simp) c⟩
  rcases le_or_gt p (376 / 1000) with h4 | h4
  · exact ⟨_, _, _, _, _, L2Hyp_of_checks hR hU le_rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp)
      (r4 p h3.le h4)⟩
  · exact ⟨_, _, _, _, _, L2Hyp_of_checks hR hU le_rfl (by norm_num)
      (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (fun _ => rfl)
      (r5 p h4.le hUp)⟩

end InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

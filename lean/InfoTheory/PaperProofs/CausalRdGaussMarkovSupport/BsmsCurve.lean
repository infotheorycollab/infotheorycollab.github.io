import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.BsmsBellman

/-!
# The corner sequence of the BSMS curve

Strict convexity of the points `(D_k, R_k)`: the chord slopes are strictly decreasing and converge to
`4p` (bits). The proof is a Cauchy mean value argument along a real parameter `s`, `u = e^{-s}`.
-/

open Real Filter
open scoped Topology

namespace InfoTheory.PaperProofs.CausalRdGaussMarkov

/-- `D_k = 1/2 - (1 - q^k)/(4 p k)`, `q = 1 - 2p`. -/
noncomputable def cornerD (p : ℝ) (k : ℕ) : ℝ := 1 / 2 - (1 - (1 - 2 * p) ^ k) / (4 * p * k)

/-- `R_k = h₂(p_k)/k` in bits. -/
noncomputable def cornerR (p : ℝ) (k : ℕ) : ℝ := binEntropy (pk p k) / log 2 / k

/-- Chord slope `s_k = (R_k - R_{k+1})/(D_{k+1} - D_k)` in bits. -/
noncomputable def chordSlope (p : ℝ) (k : ℕ) : ℝ :=
  (cornerR p k - cornerR p (k + 1)) / (cornerD p (k + 1) - cornerD p k)

namespace Curve

noncomputable def g (s : ℝ) : ℝ := (1 - exp (-s)) / 2
noncomputable def f (s : ℝ) : ℝ := binEntropy (g s)
noncomputable def f1 (s : ℝ) : ℝ := exp (-s) / 2 * (log (1 + exp (-s)) - log (1 - exp (-s)))
noncomputable def M (s : ℝ) : ℝ := s * (exp (-s) / 2) - g s
noncomputable def N (s : ℝ) : ℝ := s * f1 s - f s
noncomputable def rho (s : ℝ) : ℝ := N s / M s

lemma u_lt {s : ℝ} (hs : 0 < s) : exp (-s) < 1 := by simpa using hs
lemma one_sub_lt {s : ℝ} (hs : 0 < s) : 1 - exp (-s) < s := by
  have := add_one_lt_exp (x := -s) (by linarith); linarith

lemma hasDerivAt_g (s : ℝ) : HasDerivAt g (exp (-s) / 2) s := by
  have h : HasDerivAt (fun s : ℝ => exp (-s)) (exp (-s) * (-1)) s := (hasDerivAt_neg s).exp
  have := (h.const_sub 1).div_const 2
  refine HasDerivAt.congr_deriv this ?_; ring

lemma g_mem {s : ℝ} (hs : 0 < s) : 0 < g s ∧ g s < 1 / 2 := by
  have := u_lt hs; have := exp_pos (-s); unfold g; constructor <;> linarith

lemma hasDerivAt_f {s : ℝ} (hs : 0 < s) : HasDerivAt f (f1 s) s := by
  obtain ⟨h0, h1⟩ := g_mem hs
  have h := (hasDerivAt_binEntropy h0.ne' (by linarith : g s ≠ 1)).comp s (hasDerivAt_g s)
  refine HasDerivAt.congr_deriv h ?_
  have hu := u_lt hs
  have hu0 := exp_pos (-s)
  have e1 : 1 - g s = (1 + exp (-s)) / 2 := by unfold g; ring
  have e2 : g s = (1 - exp (-s)) / 2 := rfl
  rw [e1, e2, log_div (by linarith) two_ne_zero, log_div (by linarith) two_ne_zero]
  unfold f1; ring

lemma f_eq {s : ℝ} (hs : 0 < s) : f s = log 2 - 1 / 2 * ((1 - exp (-s)) * log (1 - exp (-s))
    + (1 + exp (-s)) * log (1 + exp (-s))) := by
  have hu := u_lt hs
  have hu0 := exp_pos (-s)
  have e1 : 1 - g s = (1 + exp (-s)) / 2 := by unfold g; ring
  have e2 : g s = (1 - exp (-s)) / 2 := rfl
  unfold f
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, e1, e2]
  unfold negMulLog
  rw [log_div (by linarith) two_ne_zero, log_div (by linarith) two_ne_zero]
  ring

lemma M_neg {s : ℝ} (hs : 0 < s) : M s < 0 := by
  have h1 : s + 1 < exp s := add_one_lt_exp hs.ne'
  have h2 : exp (-s) * exp s = 1 := by rw [← exp_add]; simp
  have h3 := exp_pos (-s)
  unfold M g
  nlinarith

lemma hasDerivAt_M (s : ℝ) : HasDerivAt M (s * (-(exp (-s) / 2))) s := by
  have h : HasDerivAt (fun s : ℝ => exp (-s)) (exp (-s) * (-1)) s := (hasDerivAt_neg s).exp
  have h2 := ((hasDerivAt_id s).mul (h.div_const 2)).sub (hasDerivAt_g s)
  refine HasDerivAt.congr_deriv h2 ?_
  simp only [id]; ring

/-- `f''`. -/
noncomputable def f2 (s : ℝ) : ℝ := -f1 s - exp (-s) ^ 2 / (1 - exp (-s) ^ 2)

lemma hasDerivAt_f1 {s : ℝ} (hs : 0 < s) : HasDerivAt f1 (f2 s) s := by
  have hu := u_lt hs
  have hu0 := exp_pos (-s)
  have h : HasDerivAt (fun s : ℝ => exp (-s)) (exp (-s) * (-1)) s := (hasDerivAt_neg s).exp
  have h1 := (h.const_add 1).log (by linarith : (1 + exp (-s)) ≠ 0)
  have h2 := (h.const_sub 1).log (by linarith : (1 - exp (-s)) ≠ 0)
  have h3 := (h.div_const 2).mul (h1.sub h2)
  refine HasDerivAt.congr_deriv h3 ?_
  unfold f2 f1
  have a1 : (1 + exp (-s)) ≠ 0 := by linarith
  have a2 : (1 - exp (-s)) ≠ 0 := by linarith
  have a3 : (1 - exp (-s) ^ 2) ≠ 0 := by
    have : 1 - exp (-s) ^ 2 = (1 + exp (-s)) * (1 - exp (-s)) := by ring
    rw [this]; exact mul_ne_zero a1 a2
  simp only [Pi.sub_apply]
  field_simp
  ring

lemma hasDerivAt_N {s : ℝ} (hs : 0 < s) : HasDerivAt N (s * f2 s) s := by
  have h2 := ((hasDerivAt_id s).mul (hasDerivAt_f1 hs)).sub (hasDerivAt_f hs)
  refine HasDerivAt.congr_deriv h2 ?_
  simp only [id]; ring

/-- The key sign: the numerator of `rho'` is negative. -/
lemma B_neg {s : ℝ} (hs : 0 < s) : f2 s * M s + exp (-s) / 2 * N s < 0 := by
  have hu := u_lt hs
  have hu0 := exp_pos (-s)
  have hs1 := one_sub_lt hs
  set u := exp (-s) with hudef
  have a2 : 0 < 1 - u ^ 2 := by nlinarith
  have key : f2 s * M s + u / 2 * N s
      = u / 2 * (log (1 + u) - log 2 + u * (1 - u - s * u) / (1 - u ^ 2)) := by
    unfold f2 M N
    rw [f_eq hs]
    unfold f1 g
    rw [← hudef]
    field_simp
    ring
  rw [key]
  refine mul_neg_of_pos_of_neg (by positivity) ?_
  have h1 : log (1 + u) - log 2 ≤ -(1 - u) / 2 := by
    rw [← log_div (by linarith) two_ne_zero]
    have := log_le_sub_one_of_pos (show 0 < (1 + u) / 2 by linarith)
    linarith
  have h2 : u * (1 - u - s * u) / (1 - u ^ 2) ≤ u * (1 - u) ^ 2 / (1 - u ^ 2) := by
    gcongr; nlinarith
  have h3 : u * (1 - u) ^ 2 / (1 - u ^ 2) = u * (1 - u) / (1 + u) := by
    have : (1 : ℝ) - u ≠ 0 := by linarith
    have : (1 : ℝ) + u ≠ 0 := by linarith
    rw [div_eq_div_iff a2.ne' (by linarith)]; ring
  have h4 : u * (1 - u) / (1 + u) < (1 - u) / 2 := by
    rw [div_lt_div_iff₀ (by linarith) two_pos]; nlinarith
  linarith

lemma hasDerivAt_rho {s : ℝ} (hs : 0 < s) :
    HasDerivAt rho (s * (f2 s * M s + exp (-s) / 2 * N s) / M s ^ 2) s := by
  have h := (hasDerivAt_N hs).div (hasDerivAt_M s) (M_neg hs).ne
  refine HasDerivAt.congr_deriv h ?_
  ring

lemma rho_strictAnti : StrictAntiOn rho (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro s hs; exact (hasDerivAt_rho hs).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    rw [(hasDerivAt_rho hs).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs (B_neg hs))
      (pow_pos_of_ne_zero_sq (M_neg hs).ne)
where
  pow_pos_of_ne_zero_sq {x : ℝ} (h : x ≠ 0) : 0 < x ^ 2 := by positivity

/-- Cauchy mean value theorem for the chord between parameters `s < t`. -/
lemma chord {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∃ x ∈ Set.Ioo s t, f t / t - f s / s = rho x * (g t / t - g s / s) := by
  have hd1 : ∀ x ∈ Set.Icc s t, HasDerivAt (fun x => g x / x) (M x / x ^ 2) x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    refine HasDerivAt.congr_deriv ((hasDerivAt_g x).div (hasDerivAt_id x) hx0) ?_
    unfold M; ring
  have hd2 : ∀ x ∈ Set.Icc s t, HasDerivAt (fun x => f x / x) (N x / x ^ 2) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    refine HasDerivAt.congr_deriv ((hasDerivAt_f hx0).div (hasDerivAt_id x) hx0.ne') ?_
    unfold N; ring
  obtain ⟨x, hx, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (fun x => f x / x)
    (fun x => N x / x ^ 2) hst (fun x hx => (hd2 x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd2 x (Set.Ioo_subset_Icc_self hx)) (fun x => g x / x) (fun x => M x / x ^ 2)
    (fun x hx => (hd1 x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd1 x (Set.Ioo_subset_Icc_self hx))
  refine ⟨x, hx, ?_⟩
  have hx0 : 0 < x := by linarith [hx.1]
  have hM := (M_neg hx0).ne
  unfold rho
  field_simp at h ⊢
  linarith

lemma g_div_strictAnti {s t : ℝ} (hs : 0 < s) (hst : s < t) : g t / t < g s / s := by
  have hA : StrictAntiOn (fun x => g x / x) (Set.Ioi 0) := by
    have hd1 : ∀ x : ℝ, 0 < x → HasDerivAt (fun x => g x / x) (M x / x ^ 2) x := by
      intro x hx
      refine HasDerivAt.congr_deriv ((hasDerivAt_g x).div (hasDerivAt_id x) hx.ne') ?_
      unfold M; ring
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
    · intro x hx; exact (hd1 x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hd1 x hx).deriv]
      have : (0 : ℝ) < x := hx
      exact div_neg_of_neg_of_pos (M_neg hx) (by positivity)
  exact hA hs (hs.trans hst) hst

lemma tendsto_exp_neg : Tendsto (fun s : ℝ => exp (-s)) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero

lemma tendsto_rho : Tendsto rho atTop (𝓝 (2 * log 2)) := by
  have hu := tendsto_exp_neg
  have hsu : Tendsto (fun s : ℝ => s * exp (-s)) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hg : Tendsto g atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto g atTop (𝓝 ((1 - 0) / 2)) := (hu.const_sub 1).div_const 2
    rwa [sub_zero] at h1
  have hf : Tendsto f atTop (𝓝 (log 2)) := by
    have := (binEntropy_continuous.tendsto (1 / 2)).comp hg
    have h2 : binEntropy (1 / 2) = log 2 := by simp
    rw [h2] at this; exact this
  have hl : Tendsto (fun s : ℝ => log (1 + exp (-s)) - log (1 - exp (-s))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => log (1 + exp (-s))) atTop (𝓝 (log (1 + 0))) :=
      (hu.const_add 1).log (by norm_num)
    have h2 : Tendsto (fun s : ℝ => log (1 - exp (-s))) atTop (𝓝 (log (1 - 0))) :=
      (hu.const_sub 1).log (by norm_num)
    simpa using h1.sub h2
  have hN : Tendsto N atTop (𝓝 (0 - log 2)) := by
    have h1 : Tendsto (fun s : ℝ => s * exp (-s) / 2 * (log (1 + exp (-s)) - log (1 - exp (-s))))
        atTop (𝓝 (0 / 2 * 0)) := (hsu.div_const 2).mul hl
    have h2 : Tendsto (fun s => s * f1 s) atTop (𝓝 0) := by
      simp only [zero_div, zero_mul] at h1
      refine h1.congr fun s => ?_
      unfold f1; ring
    exact h2.sub hf
  have hM : Tendsto M atTop (𝓝 (0 - 1 / 2)) := by
    have h1 : Tendsto (fun s : ℝ => s * (exp (-s) / 2)) atTop (𝓝 0) := by
      have := hsu.div_const 2
      simp only [zero_div] at this
      exact this.congr fun s => by ring
    exact h1.sub hg
  have h5 : Tendsto rho atTop (𝓝 ((0 - log 2) / (0 - 1 / 2))) := hN.div hM (by norm_num)
  rwa [show (0 - log 2) / (0 - 1 / 2) = 2 * log 2 by ring] at h5

end Curve

open Curve

section
variable {p : ℝ}

noncomputable def kap (p : ℝ) : ℝ := -log (1 - 2 * p)

lemma kap_pos (hp : 0 < p) (hp2 : p < 1 / 2) : 0 < kap p := by
  unfold kap; exact neg_pos.2 (log_neg (by linarith) (by linarith))

lemma exp_kap (hp2 : p < 1 / 2) (k : ℕ) : exp (-(k * kap p)) = (1 - 2 * p) ^ k := by
  unfold kap
  rw [mul_neg, neg_neg, exp_nat_mul, exp_log (by linarith)]

lemma cornerD_eq (hp : 0 < p) (hp2 : p < 1 / 2) {k : ℕ} (hk : 1 ≤ k) :
    cornerD p k = 1 / 2 - kap p / (2 * p) * (g (k * kap p) / (k * kap p)) := by
  have := kap_pos hp hp2
  have : (0 : ℝ) < k := by exact_mod_cast hk
  unfold cornerD g
  rw [exp_kap hp2]
  field_simp
  ring

lemma cornerR_eq (hp : 0 < p) (hp2 : p < 1 / 2) {k : ℕ} (hk : 1 ≤ k) :
    cornerR p k = kap p / log 2 * (f (k * kap p) / (k * kap p)) := by
  have := kap_pos hp hp2
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have : 0 < log 2 := log_pos one_lt_two
  unfold cornerR f g pk
  rw [exp_kap hp2]
  field_simp

lemma param_lt (hp : 0 < p) (hp2 : p < 1 / 2) {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    0 < (j : ℝ) * kap p ∧ (j : ℝ) * kap p < k * kap p := by
  have h := kap_pos hp hp2
  have : (0 : ℝ) < j := by exact_mod_cast hj
  have : (j : ℝ) < k := by exact_mod_cast hjk
  constructor <;> nlinarith

/-- `D_k` is strictly increasing. -/
lemma cornerD_lt (hp : 0 < p) (hp2 : p < 1 / 2) {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    cornerD p j < cornerD p k := by
  obtain ⟨h0, h1⟩ := param_lt hp hp2 hj hjk
  rw [cornerD_eq hp hp2 hj, cornerD_eq hp hp2 (hj.trans hjk.le)]
  have := g_div_strictAnti h0 h1
  have hk := kap_pos hp hp2
  have : 0 < kap p / (2 * p) := by positivity
  nlinarith

lemma chordSlope_eq (hp : 0 < p) (hp2 : p < 1 / 2) {k : ℕ} (hk : 1 ≤ k) :
    ∃ x ∈ Set.Ioo ((k : ℝ) * kap p) ((k + 1 : ℕ) * kap p),
      chordSlope p k = 2 * p / log 2 * rho x := by
  obtain ⟨h0, h1⟩ := param_lt hp hp2 hk (Nat.lt_succ_self k)
  obtain ⟨x, hx, h⟩ := chord h0 h1
  refine ⟨x, hx, ?_⟩
  unfold chordSlope
  have hlt := g_div_strictAnti h0 h1
  rw [cornerR_eq hp hp2 hk, cornerR_eq hp hp2 (by omega : 1 ≤ k + 1), cornerD_eq hp hp2 hk,
    cornerD_eq hp hp2 (by omega : 1 ≤ k + 1)]
  have hk0 := kap_pos hp hp2
  have hl2 : 0 < log 2 := log_pos one_lt_two
  set G1 := g (k * kap p) / (k * kap p)
  set G2 := g ((k + 1 : ℕ) * kap p) / ((k + 1 : ℕ) * kap p)
  set F1 := f (k * kap p) / (k * kap p)
  set F2 := f ((k + 1 : ℕ) * kap p) / ((k + 1 : ℕ) * kap p)
  have hG : G1 - G2 ≠ 0 := by
    have : G2 < G1 := hlt
    linarith
  have hF : F1 - F2 = rho x * (G1 - G2) := by linarith
  have e1 : kap p / log 2 * F1 - kap p / log 2 * F2 = kap p / log 2 * (rho x * (G1 - G2)) := by
    rw [← hF]; ring
  have e2 : 1 / 2 - kap p / (2 * p) * G2 - (1 / 2 - kap p / (2 * p) * G1)
      = kap p / (2 * p) * (G1 - G2) := by ring
  rw [e1, e2]
  field_simp

/-- **Chord slopes are strictly decreasing.** -/
theorem chordSlope_lt (hp : 0 < p) (hp2 : p < 1 / 2) {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    chordSlope p k < chordSlope p j := by
  obtain ⟨x, hx, ex⟩ := chordSlope_eq hp hp2 hj
  obtain ⟨y, hy, ey⟩ := chordSlope_eq hp hp2 (hj.trans hjk.le)
  have h := kap_pos hp hp2
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hle : ((j + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hjk
  have hx0 : 0 < x := lt_trans (by positivity) hx.1
  have hxy : x < y := hx.2.trans_le ((mul_le_mul_of_nonneg_right hle h.le).trans hy.1.le)
  rw [ex, ey]
  have hl2 : 0 < log 2 := log_pos one_lt_two
  exact mul_lt_mul_of_pos_left (rho_strictAnti hx0 (hx0.trans hxy) hxy) (by positivity)

/-- **The chord slopes converge to `4p`.** -/
theorem tendsto_chordSlope (hp : 0 < p) (hp2 : p < 1 / 2) :
    Tendsto (chordSlope p) atTop (𝓝 (4 * p)) := by
  have h := kap_pos hp hp2
  have hc : ∀ k : ℕ, ∃ x : ℝ, 1 ≤ k → (k : ℝ) * kap p < x ∧ chordSlope p k = 2 * p / log 2 * rho x := by
    intro k
    by_cases hk : 1 ≤ k
    · obtain ⟨x, hx, e⟩ := chordSlope_eq hp hp2 hk
      exact ⟨x, fun _ => ⟨hx.1, e⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose x hx using hc
  have hxt : Tendsto x atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop.atTop_mul_const h)
    filter_upwards [eventually_ge_atTop 1] with k hk using (hx k hk).1.le
  have h1 := (tendsto_rho.comp hxt).const_mul (2 * p / log 2)
  have hl2 : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  have e : 2 * p / log 2 * (2 * log 2) = 4 * p := by field_simp; ring
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk using (hx k hk).2.symm

lemma cornerD_one : cornerD p 1 = 0 ∨ p = 0 := by
  by_cases h : p = 0
  · exact Or.inr h
  · left; unfold cornerD; field_simp; ring

/-- **`D_k → 1/2`.** -/
theorem tendsto_cornerD (hp : 0 < p) (hp2 : p < 1 / 2) :
    Tendsto (cornerD p) atTop (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun k : ℕ => (1 - (1 - 2 * p) ^ k) / (4 * p) * (1 / (k : ℝ))) atTop
      (𝓝 ((1 - 0) / (4 * p) * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).const_sub 1
      |>.div_const _).mul tendsto_one_div_atTop_nhds_zero_nat
  have h2 := h1.const_sub (1 / 2)
  simp only [mul_zero, sub_zero] at h2
  refine h2.congr fun k => ?_
  unfold cornerD
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simp
  · have : (0 : ℝ) < k := by exact_mod_cast h
    field_simp

/-- **Supporting line at the corner `k`:** all corners lie above the line of slope `-s_k` through
`(D_k, R_k)`, which also passes through `(D_{k+1}, R_{k+1})`. -/
theorem corner_support (hp : 0 < p) (hp2 : p < 1 / 2) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    cornerR p k + chordSlope p k * cornerD p k ≤ cornerR p m + chordSlope p k * cornerD p m := by
  have step : ∀ j, 1 ≤ j → cornerR p j - cornerR p (j + 1)
      = chordSlope p j * (cornerD p (j + 1) - cornerD p j) := by
    intro j hj
    have := cornerD_lt hp hp2 hj (Nat.lt_succ_self j)
    unfold chordSlope
    rw [div_mul_cancel₀]
    have : cornerD p j < cornerD p (j + 1) := this
    linarith
  rcases le_total k m with h | h
  · induction m, h using Nat.le_induction with
    | base => exact le_rfl
    | succ m hkm ih =>
      have ih' := ih (hk.trans hkm)
      have h1 := step m (hk.trans hkm)
      have h2 : chordSlope p m ≤ chordSlope p k := by
        rcases eq_or_lt_of_le hkm with h | h
        · rw [h]
        · exact (chordSlope_lt hp hp2 hk h).le
      have h3 := cornerD_lt hp hp2 (hk.trans hkm) (Nat.lt_succ_self m)
      have : cornerD p m < cornerD p (m + 1) := h3
      nlinarith
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hjk ih =>
      have ih' := ih (by omega)
      have h1 := step j hm
      have h2 : chordSlope p k ≤ chordSlope p j := (chordSlope_lt hp hp2 hm hjk).le
      have h3 : cornerD p j < cornerD p (j + 1) := cornerD_lt hp hp2 hm (Nat.lt_succ_self j)
      nlinarith

/-- `k D_k` is the expected Hamming error of one reveal-and-hold cycle. -/
lemma cycErr_eq (hp : 0 < p) (k : ℕ) : cycErr p k = k * cornerD p k := by
  have h : ∀ k : ℕ, cycErr p k = k / 2 - (1 - (1 - 2 * p) ^ k) / (4 * p) := by
    intro k
    induction k with
    | zero => simp [cycErr]
    | succ n ih =>
      unfold cycErr at ih ⊢
      rw [Finset.sum_range_succ, ih]
      unfold pk
      push_cast
      field_simp
      ring
  rw [h]
  unfold cornerD
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simp
  · have : (0 : ℝ) < k := by exact_mod_cast h
    field_simp

end

end InfoTheory.PaperProofs.CausalRdGaussMarkov

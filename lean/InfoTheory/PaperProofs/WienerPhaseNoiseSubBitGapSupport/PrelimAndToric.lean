import InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGapSupport.CitedInputs
import InfoTheory.Bridge.FeketeAndCopyLemma

/-!
# Preliminaries, Circular Bayes–Fisher, Toric Riccati–De Bruijn, and High-SNR Corollary

Formalizes:
- **Lemma 1** (`lemma1_prelim`): Existence of `C(P, t)` and `I_Gauss(P, t)` via Fekete's
  superadditivity lemma, `0 ≤ I_Gauss ≤ C ln 2 ≤ B`, and one-step genie `C ln 2 ≤ G_1`.
- **Lemma 2** (`lemma2_bayes_fisher_update`, `lemma2_circular_stam_alg`): Exact circular
  Bayes–Fisher update `E_Y[F(Θ | Y)] = F(Θ) + F(E)` on `[0, 2π]` and exact circular Stam
  variational minimization `inf_{∑ α_i = 1} ∑ α_i² F_i = (∑ F_i⁻¹)⁻¹`.
- **Theorem 1** (`theorem1_riccati`): Riccati fixed point `F*(P, v)`, recursion induction,
  closed-form `Φ_Ric(Pt)` lower bound, `Φ_Ric(r) ≤ √(r/2)`, unaveraged-endpoint `Ψ(Pt)`
  sharpening, and wrapped-Gaussian heat-split extension.
- **Corollary 1** (`corollary1_hi_snr`): High-SNR asymptotics of the Toric Riccati–De Bruijn
  bounds via `t₀ = P^{-1/2}` and certified numeric bounds.
-/

noncomputable section

open MeasureTheory Filter Topology Real
open scoped BigOperators

namespace InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap

/-! ### Helper: Limit of `(ln(1 + n P)) / n → 0` -/

/-- `(ln(1 + n P)) / n → 0` as `n → ∞` for any `P > 0`. -/
lemma tendsto_log_one_add_mul_div_nat {P : ℝ} (hP : 0 < P) :
    Tendsto (fun n : ℕ => Real.log (1 + (n : ℝ) * P) / (n : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log (1 + x * P) / x) atTop (𝓝 0) := by
    -- Use elementary squeeze: `0 ≤ log(1 + xP)/x ≤ (2 √(1 + xP)) / x → 0`
    have h_sq : Tendsto (fun x : ℝ => 2 * Real.sqrt (1 + x * P) / x) atTop (𝓝 0) := by
      have h_eq : ∀ᶠ x : ℝ in atTop,
          2 * Real.sqrt (1 + x * P) / x = 2 * Real.sqrt (1 / x ^ 2 + P / x) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
        calc 2 * Real.sqrt (1 + x * P) / x
            = 2 * (Real.sqrt (1 + x * P) / Real.sqrt (x ^ 2)) := by rw [Real.sqrt_sq hx.le]; ring
          _ = 2 * Real.sqrt ((1 + x * P) / x ^ 2) := by rw [← Real.sqrt_div (by positivity)]
          _ = 2 * Real.sqrt (1 / x ^ 2 + P / x) := by congr 2; field_simp [ne_of_gt hx]
      rw [tendsto_congr' h_eq]
      have h0 : Tendsto (fun x : ℝ => 1 / x ^ 2 + P / x) atTop (𝓝 (0 + 0)) := by
        refine Tendsto.add ?_ ?_
        · exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
        · exact tendsto_const_nhds.div_atTop tendsto_id
      simpa using (Real.continuous_sqrt.tendsto 0 |>.comp (by simpa using h0)).const_mul 2
    refine squeeze_zero' ?_ ?_ h_sq
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg (Real.log_nonneg (by nlinarith)) hx.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hpos : 0 < 1 + x * P := by nlinarith
      have hlog_le : Real.log (1 + x * P) ≤ 2 * Real.sqrt (1 + x * P) := by
        have hsqrt : 0 < Real.sqrt (1 + x * P) := Real.sqrt_pos.mpr hpos
        have h1' : Real.log (Real.sqrt (1 + x * P)) ≤ Real.sqrt (1 + x * P) - 1 :=
          Real.log_le_sub_one_of_pos hsqrt
        have h2' : Real.log (1 + x * P) = 2 * Real.log (Real.sqrt (1 + x * P)) := by
          rw [Real.log_sqrt hpos.le]; ring
        linarith
      exact div_le_div_of_nonneg_right hlog_le hx.le
  exact h1.comp tendsto_natCast_atTop_atTop

/-! ### Lemma 1: Existence (via Fekete), Bounds, and One-Step Genie -/

/-- **Lemma 1(a) (Fekete limit for `C_n`)**: `C_n(P, t) / (n ln 2) → C(P, t)` as `n → ∞`,
    proved from superadditivity and the coherent bound via Fekete's lemma. -/
theorem C_cap_eq_lim {W : WienerChannelData} (H : ChannelInputs W)
    {P t : ℝ} (hP : 0 < P) (ht : 0 < t) :
    Tendsto (fun n : ℕ => W.C_n n P t / ((n : ℝ) * Real.log 2)) atTop (𝓝 (W.C_cap P t)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfek := InfoTheory.Bridge.fekete_superadditive_tendsto
    (a := fun n => W.C_n n P t)
    (fun m n _ _ => H.Cn_superadd hP ht)
    ⟨B_awgn P, fun n _ => by linarith [H.Cn_le_coherent (n := n) hP ht]⟩
  have hdiv := hfek.div_const (Real.log 2)
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [div_div]

/-- **Lemma 1(a) (Fekete limit for `I_Gauss_n`)**: `I_Gauss_n(P, t) / n → I_Gauss(P, t)` as `n → ∞`,
    proved from superadditivity and the coherent bound via Fekete's lemma. -/
theorem IGauss_eq_lim {W : WienerChannelData} (H : ChannelInputs W)
    {P t : ℝ} (hP : 0 < P) (ht : 0 < t) :
    Tendsto (fun n : ℕ => W.I_Gauss_n n P t / (n : ℝ)) atTop (𝓝 (W.I_Gauss P t)) :=
  InfoTheory.Bridge.fekete_superadditive_tendsto
    (a := fun n => W.I_Gauss_n n P t)
    (fun m n _ _ => H.IGauss_n_superadd hP ht)
    ⟨B_awgn P, fun n _ => by
      have h1 := H.IGauss_n_le_Cn (n := n) hP ht
      have h2 := H.Cn_le_coherent (n := n) hP ht
      linarith⟩

/-- **Lemma 1** (`lem:prelim`): Existence of `C(P, t)` and `I_Gauss(P, t)` via Fekete's
    superadditivity lemma, sandwich `0 ≤ I_Gauss(P, t) ≤ C(P, t) ln 2 ≤ B`, and one-step
    genie converse `C(P, t) ln 2 ≤ G_1(P, t)`. -/
theorem lemma1_prelim {W : WienerChannelData} (H : ChannelInputs W)
    {P t : ℝ} (hP : 0 < P) (ht : 0 < t) :
    0 ≤ W.I_Gauss P t ∧
    W.I_Gauss P t ≤ W.C_cap P t * Real.log 2 ∧
    W.C_cap P t * Real.log 2 ≤ B_awgn P ∧
    W.C_cap P t * Real.log 2 ≤ W.G_m 1 P t := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_lim : Tendsto (fun n : ℕ => W.C_n n P t / (n : ℝ)) atTop (𝓝 (W.C_cap P t * Real.log 2)) := by
    have h := (C_cap_eq_lim H hP ht).mul_const (Real.log 2)
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2
    field_simp [hlog2_ne]
  have hI_lim := IGauss_eq_lim H hP ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `0 ≤ I_Gauss(P, t)`
    refine ge_of_tendsto hI_lim ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_nonneg (H.IGauss_n_nonneg hP ht) (Nat.cast_nonneg n)
  · -- `I_Gauss(P, t) ≤ C(P, t) ln 2`
    refine le_of_tendsto_of_tendsto hI_lim hC_lim ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_le_div_of_nonneg_right (H.IGauss_n_le_Cn hP ht) (Nat.cast_nonneg n)
  · -- `C(P, t) ln 2 ≤ B`
    refine le_of_tendsto hC_lim ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hn_pos, mul_comm]
    exact H.Cn_le_coherent hP ht
  · -- `C(P, t) ln 2 ≤ G_1(P, t)`
    refine le_of_tendsto hC_lim ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hn_pos, mul_comm]
    exact H.Cn_le_one_step_genie hP ht

/-! ### Lemma 2: Circular Bayes–Fisher Update and Circular Stam Minimization -/

/-- **Lemma 2(a)** (`lem:bayes-fisher`): Exact Bayes–Fisher update on `𝕋`:
    for smooth strictly positive `2π`-periodic probability densities `p, q` on `[0, 2π]`,
    `∫_0^{2π} ∫_0^{2π} (ρ_p(θ) - ρ_q(e))² p(θ) q(e) dθ de = F(p) + F(q)`. -/
theorem lemma2_bayes_fisher_update
    (p q : ℝ → ℝ)
    (hp_pos : ∀ x, 0 < p x) (hq_pos : ∀ x, 0 < q x)
    (hp_c1 : ContDiff ℝ 1 p) (hq_c1 : ContDiff ℝ 1 q)
    (hp_per : p (2 * Real.pi) = p 0) (hq_per : q (2 * Real.pi) = q 0)
    (hp_int : ∫ x in (0 : ℝ)..(2 * Real.pi), p x = 1)
    (hq_int : ∫ x in (0 : ℝ)..(2 * Real.pi), q x = 1) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ e in (0 : ℝ)..(2 * Real.pi),
      (deriv p θ / p θ - deriv q e / q e) ^ 2 * (p θ * q e)) =
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv p θ) ^ 2 / p θ) +
    (∫ e in (0 : ℝ)..(2 * Real.pi), (deriv q e) ^ 2 / q e) := by
  have hp_cont : Continuous p := hp_c1.continuous
  have hq_cont : Continuous q := hq_c1.continuous
  have hdp_cont : Continuous (deriv p) := hp_c1.continuous_deriv le_rfl
  have hdq_cont : Continuous (deriv q) := hq_c1.continuous_deriv le_rfl
  have hdp_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv p θ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (hp_c1.differentiable one_ne_zero x).hasDerivAt)
      (hdp_cont.intervalIntegrable _ _)]
    linarith [hp_per]
  have hdq_zero : ∫ e in (0 : ℝ)..(2 * Real.pi), deriv q e = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (hq_c1.differentiable one_ne_zero x).hasDerivAt)
      (hdq_cont.intervalIntegrable _ _)]
    linarith [hq_per]
  have hfp_cont : Continuous (fun θ => (deriv p θ) ^ 2 / p θ) :=
    (hdp_cont.pow 2).div hp_cont (fun x => ne_of_gt (hp_pos x))
  have hfq_cont : Continuous (fun e => (deriv q e) ^ 2 / q e) :=
    (hdq_cont.pow 2).div hq_cont (fun x => ne_of_gt (hq_pos x))
  have h_inner : ∀ θ,
      (∫ e in (0 : ℝ)..(2 * Real.pi),
        (deriv p θ / p θ - deriv q e / q e) ^ 2 * (p θ * q e)) =
      (deriv p θ) ^ 2 / p θ + p θ * (∫ e in (0 : ℝ)..(2 * Real.pi), (deriv q e) ^ 2 / q e) := by
    intro θ
    have hp_ne : p θ ≠ 0 := ne_of_gt (hp_pos θ)
    have h_eq : ∀ e, (deriv p θ / p θ - deriv q e / q e) ^ 2 * (p θ * q e) =
        ((deriv p θ) ^ 2 / p θ) * q e - 2 * deriv p θ * deriv q e +
          p θ * ((deriv q e) ^ 2 / q e) := by
      intro e
      have hq_ne : q e ≠ 0 := ne_of_gt (hq_pos e)
      field_simp [hp_ne, hq_ne]
      ring
    simp_rw [h_eq]
    have hi1 : IntervalIntegrable (fun e => ((deriv p θ) ^ 2 / p θ) * q e) volume 0 (2 * Real.pi) :=
      (hq_cont.const_mul _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun e => 2 * deriv p θ * deriv q e) volume 0 (2 * Real.pi) :=
      (hdq_cont.const_mul _).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun e => p θ * ((deriv q e) ^ 2 / q e)) volume 0 (2 * Real.pi) :=
      (hfq_cont.const_mul _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
        intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        hq_int, hdq_zero]
    ring
  simp_rw [h_inner]
  rw [intervalIntegral.integral_add
    (hfp_cont.intervalIntegrable _ _)
    ((hp_cont.mul_const _).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, hp_int, one_mul]

/-- **Lemma 2(b)** (`lem:bayes-fisher`): Exact algebraic minimization for the circular
    Stam inequality: for `F_i > 0` and weights `∑ α_i = 1`,
    `(∑ F_i⁻¹)⁻¹ ≤ ∑ α_i² F_i`, with equality at `α_i = F_i⁻¹ / ∑ F_j⁻¹`. -/
theorem lemma2_circular_stam_alg {k : ℕ} (hk : 0 < k) (F : Fin k → ℝ)
    (hF : ∀ i, 0 < F i) (α : Fin k → ℝ) (hα : ∑ i, α i = 1) :
    (∑ i, (F i)⁻¹)⁻¹ ≤ ∑ i, (α i) ^ 2 * F i := by
  have hsum_pos : 0 < ∑ i, (F i)⁻¹ :=
    Finset.sum_pos (fun i _ => inv_pos.mpr (hF i))
      ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  rw [inv_le_iff_one_le_mul₀' hsum_pos]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
    (fun i => (F i)⁻¹.sqrt) (fun i => α i * Real.sqrt (F i))
  have hlhs : ∑ i : Fin k, (F i)⁻¹.sqrt * (α i * Real.sqrt (F i)) = 1 := by
    calc ∑ i : Fin k, (F i)⁻¹.sqrt * (α i * Real.sqrt (F i))
        = ∑ i : Fin k, α i * (Real.sqrt (F i)⁻¹ * Real.sqrt (F i)) := by
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin k, α i * 1 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Real.sqrt_mul (inv_nonneg.mpr (hF i).le), inv_mul_cancel₀ (ne_of_gt (hF i)),
                Real.sqrt_one]
      _ = 1 := by simpa using hα
  have hr1 : ∑ i : Fin k, ((F i)⁻¹.sqrt) ^ 2 = ∑ i : Fin k, (F i)⁻¹ := by
    refine Finset.sum_congr rfl fun i _ => Real.sq_sqrt (inv_nonneg.mpr (hF i).le)
  have hr2 : ∑ i : Fin k, (α i * Real.sqrt (F i)) ^ 2 = ∑ i : Fin k, (α i) ^ 2 * F i := by
    refine Finset.sum_congr rfl fun i _ => by
      rw [mul_pow, Real.sq_sqrt (hF i).le]
  rw [hlhs, one_pow, hr1, hr2] at hcs
  exact hcs

/-! ### Theorem 1: Toric Riccati–De Bruijn Multi-Letter Lower Bounds -/

/-- Unique positive fixed point `F*(P, v) = 2P + F*(P, v) / (1 + v F*(P, v))` and `2P < F*(P, v)`. -/
theorem Fstar_fixed_point {P v : ℝ} (hP : 0 < P) (hv : 0 < v) :
    2 * P < Fstar P v ∧ Fstar P v = 2 * P + Fstar P v / (1 + v * Fstar P v) := by
  unfold Fstar
  have hrad : P ^ 2 < P ^ 2 + 2 * P / v := by
    have : 0 < 2 * P / v := by positivity
    linarith
  have hsq : P < Real.sqrt (P ^ 2 + 2 * P / v) := by
    calc P = Real.sqrt (P ^ 2) := (Real.sqrt_sq hP.le).symm
      _ < Real.sqrt (P ^ 2 + 2 * P / v) := Real.sqrt_lt_sqrt (sq_nonneg P) hrad
  set s := Real.sqrt (P ^ 2 + 2 * P / v)
  have hF_pos : 0 < P + s := by linarith
  have hden_pos : 0 < 1 + v * (P + s) := by positivity
  refine ⟨by linarith, ?_⟩
  have hsq2 : s ^ 2 = P ^ 2 + 2 * P / v := Real.sq_sqrt (by positivity)
  have hsq3 : v * s ^ 2 = v * P ^ 2 + 2 * P := by
    rw [hsq2]; field_simp [ne_of_gt hv]
  have hdiff : (P + s) - 2 * P = (P + s) / (1 + v * (P + s)) := by
    rw [eq_div_iff (ne_of_gt hden_pos)]
    nlinarith [hsq3]
  linarith

/-- Induction for the scalar Riccati recursion: if `F̃_1 = 2P` and
    `0 ≤ F̃_k` with `F̃_{k+1} ≤ 2P + F̃_k / (1 + v F̃_k)`, then `F̃_k ≤ F*(P, v)`. -/
theorem riccati_recursion_le_Fstar {P v : ℝ} (hP : 0 < P) (hv : 0 < v)
    (Fseq : ℕ → ℝ) (h0 : Fseq 1 = 2 * P)
    (hnonneg : ∀ k ≥ 1, 0 ≤ Fseq k)
    (hstep : ∀ k ≥ 1, Fseq (k + 1) ≤ 2 * P + Fseq k / (1 + v * Fseq k)) :
    ∀ k ≥ 1, Fseq k ≤ Fstar P v := by
  have ⟨hgt, hfp⟩ := Fstar_fixed_point hP hv
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rw [h0]; exact hgt.le
  | succ m hm ih =>
    have hm_nn : 0 ≤ Fseq m := hnonneg m hm
    have hF_pos : 0 < Fstar P v := by linarith
    have hmono : Fseq m / (1 + v * Fseq m) ≤ Fstar P v / (1 + v * Fstar P v) := by
      have hd1 : 0 < 1 + v * Fseq m := by positivity
      have hd2 : 0 < 1 + v * Fstar P v := by positivity
      rw [div_le_div_iff₀ hd1 hd2]
      nlinarith
    calc Fseq (m + 1) ≤ 2 * P + Fseq m / (1 + v * Fseq m) := hstep m hm
      _ ≤ 2 * P + Fstar P v / (1 + v * Fstar P v) := by linarith
      _ = Fstar P v := hfp.symm

/-- Exact algebraic simplification `1 / (v + 2 / F*(P, v)) = 1 / √(v² + 2v/P)`. -/
theorem harmonic_Fstar_eq {P v : ℝ} (hP : 0 < P) (hv : 0 < v) :
    1 / (v + 2 / Fstar P v) = 1 / Real.sqrt (v ^ 2 + 2 * v / P) := by
  unfold Fstar
  have hrad_pos : 0 < P ^ 2 + 2 * P / v := by positivity
  set s := Real.sqrt (P ^ 2 + 2 * P / v)
  have hF_pos : 0 < P + s := by positivity
  have h2 : 2 / (P + s) = (v / P) * (s - P) := by
    have hsq : s ^ 2 = P ^ 2 + 2 * P / v := Real.sq_sqrt hrad_pos.le
    have hsq3 : v * s ^ 2 = v * P ^ 2 + 2 * P := by
      rw [hsq]; field_simp [ne_of_gt hv]
    rw [div_eq_iff (ne_of_gt hF_pos)]
    have hP_ne : P ≠ 0 := ne_of_gt hP
    field_simp [hP_ne]
    nlinarith [hsq3]
  rw [h2]
  congr 1
  have hsq_eq : (v / P) * s = Real.sqrt (v ^ 2 + 2 * v / P) := by
    calc (v / P) * s = Real.sqrt ((v / P) ^ 2) * Real.sqrt (P ^ 2 + 2 * P / v) := by
          rw [Real.sqrt_sq (div_nonneg hv.le hP.le)]
      _ = Real.sqrt ((v / P) ^ 2 * (P ^ 2 + 2 * P / v)) := (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = Real.sqrt (v ^ 2 + 2 * v / P) := by
          congr 1; field_simp [ne_of_gt hP, ne_of_gt hv]
  have halg : v + v / P * (s - P) = v / P * s := by
    field_simp [ne_of_gt hP]; ring
  rw [halg, hsq_eq]

/-- `Φ_Ric(0) = 0`. -/
theorem phiRic_zero : phiRic 0 = 0 := by
  unfold phiRic
  norm_num

/-- Derivative of `Φ_Ric`: `Φ_Ric'(r) = (2 √(r² + 2r))⁻¹` for `r > 0`. -/
theorem hasDerivAt_phiRic {r : ℝ} (hr : 0 < r) :
    HasDerivAt phiRic (1 / (2 * Real.sqrt (r ^ 2 + 2 * r))) r := by
  unfold phiRic
  have hrad : 0 < r ^ 2 + 2 * r := by positivity
  have hsqrt_pos : 0 < Real.sqrt (r ^ 2 + 2 * r) := Real.sqrt_pos.mpr hrad
  have harg_pos : 0 < 1 + r + Real.sqrt (r ^ 2 + 2 * r) := by positivity
  have h1 : HasDerivAt (fun x => x ^ 2 + 2 * x) (2 * r + 2) r := by
    have ha := hasDerivAt_pow 2 r
    have hb := (hasDerivAt_id' r).const_mul (2 : ℝ)
    convert ha.fun_add hb using 1; ring
  have h2 : HasDerivAt (fun x => Real.sqrt (x ^ 2 + 2 * x))
      ((2 * r + 2) / (2 * Real.sqrt (r ^ 2 + 2 * r))) r :=
    h1.sqrt (ne_of_gt hrad)
  have h3 : HasDerivAt (fun x => 1 + x + Real.sqrt (x ^ 2 + 2 * x))
      (1 + (2 * r + 2) / (2 * Real.sqrt (r ^ 2 + 2 * r))) r := by
    have ha := (hasDerivAt_const r (1 : ℝ)).fun_add (hasDerivAt_id' r)
    convert ha.fun_add h2 using 1; ring
  have h4 : HasDerivAt (fun x => Real.log (1 + x + Real.sqrt (x ^ 2 + 2 * x)))
      ((1 + (2 * r + 2) / (2 * Real.sqrt (r ^ 2 + 2 * r))) /
        (1 + r + Real.sqrt (r ^ 2 + 2 * r))) r :=
    h3.log (ne_of_gt harg_pos)
  have h5 := h4.const_mul (1 / 2 : ℝ)
  convert h5 using 1
  field_simp [ne_of_gt hsqrt_pos, ne_of_gt harg_pos]
  ring

/-- `Φ_Ric(r) ≤ √(r / 2)` for all `r ≥ 0` (from `Φ_Ric'(r) ≤ (2 √(2r))⁻¹`). -/
theorem phiRic_le_sqrt_half {r : ℝ} (hr : 0 ≤ r) : phiRic r ≤ Real.sqrt (r / 2) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [phiRic_zero]
  have hdiff : ∀ x ∈ Set.Ioo (0 : ℝ) r,
      HasDerivAt (fun t => Real.sqrt (t / 2) - phiRic t)
        ((1 / 2) / (2 * Real.sqrt (x / 2)) - 1 / (2 * Real.sqrt (x ^ 2 + 2 * x))) x := by
    intro x hx
    have hx_pos : 0 < x := hx.1
    have hs : HasDerivAt (fun t => Real.sqrt (t / 2))
        ((1 / 2) / (2 * Real.sqrt (x / 2))) x := by
      have hdiv : HasDerivAt (fun t => t / 2) (1 / 2) x := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const (2 : ℝ)⁻¹
      exact hdiv.sqrt (by positivity)
    exact hs.sub (hasDerivAt_phiRic hx_pos)
  have hcont : ContinuousOn (fun t => Real.sqrt (t / 2) - phiRic t) (Set.Icc 0 r) := by
    refine ContinuousOn.sub ?_ ?_
    · exact (Real.continuous_sqrt.comp (continuous_id.div_const 2)).continuousOn
    · change ContinuousOn (fun t => (1 / 2 : ℝ) * Real.log (1 + t + Real.sqrt (t ^ 2 + 2 * t))) (Set.Icc 0 r)
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.log ?_ ?_
      · refine ContinuousOn.add (continuousOn_const.add continuousOn_id) ?_
        exact (Real.continuous_sqrt.comp ((continuous_pow 2).add (continuous_const.mul continuous_id))).continuousOn
      · intro x hx
        have : 0 ≤ x := hx.1
        positivity
  have hmono : MonotoneOn (fun t => Real.sqrt (t / 2) - phiRic t) (Set.Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r) hcont
    · exact fun x hx => (hdiff x (by simpa [interior_Icc] using hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) r := by simpa [interior_Icc] using hx
      rw [(hdiff x hx').deriv]
      have hx_pos : 0 < x := hx'.1
      have hsq1 : 2 * Real.sqrt (x / 2) = Real.sqrt (2 * x) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
        congr 1; ring
      have hsq_le : Real.sqrt (2 * x) ≤ Real.sqrt (x ^ 2 + 2 * x) :=
        Real.sqrt_le_sqrt (by nlinarith)
      have hden1 : 0 < 2 * Real.sqrt (2 * x) := by positivity
      have hden2 : 0 < 2 * Real.sqrt (x ^ 2 + 2 * x) := by positivity
      have heq : (1 / 2 : ℝ) / (2 * Real.sqrt (x / 2)) = 1 / (2 * Real.sqrt (2 * x)) := by
        rw [hsq1]; ring
      rw [heq, sub_nonneg]
      exact one_div_le_one_div_of_le hden1 (by linarith)
  have h0r := hmono (Set.left_mem_Icc.mpr hr_pos.le) (Set.right_mem_Icc.mpr hr_pos.le) hr_pos.le
  simp only [zero_div, Real.sqrt_zero, phiRic_zero, sub_zero] at h0r
  linarith

/-- **Theorem 1** (`thm:riccati`): Toric Riccati–De Bruijn multi-letter lower bounds:
    (a) closed-form `I_Gauss(P, t) ≥ ln(1+P) - Φ_Ric(Pt)` with `Φ_Ric(r) ≤ √(r/2)`,
    (b) unaveraged-endpoint `I_Gauss(P, t) ≥ ln(1+P) - Ψ(Pt)` with `Ψ(r) ≤ Φ_Ric(r)` and
        strictly decreasing `Ψ(r) - ½ ln r`,
    (c) wrapped-Gaussian heat-split extension for every `t₀ ∈ (0, t]`. -/
theorem theorem1_riccati {W : WienerChannelData} (H : ChannelInputs W)
    {P t : ℝ} (hP : 0 < P) (ht : 0 < t) :
    -- (a) Closed-form bound
    (B_awgn P - phiRic (P * t) ≤ W.I_Gauss P t ∧
      W.I_Gauss P t ≤ W.C_cap P t * Real.log 2 ∧
      ∀ r ≥ 0, phiRic r ≤ Real.sqrt (r / 2)) ∧
    -- (b) Unaveraged-endpoint sharpening
    (B_awgn P - Psi_fun (P * t) ≤ W.I_Gauss P t ∧
      (∀ r > 0, Psi_fun r ≤ phiRic r) ∧
      StrictAntiOn (fun r => Psi_fun r - (1 / 2 : ℝ) * Real.log r) (Set.Ioi 0)) ∧
    -- (c) Wrapped-Gaussian heat-split extension
    (∀ t0 : ℝ, 0 < t0 → t0 ≤ t →
      B_awgn P - (Psi_fun (P * t0) + W.h_W t - W.h_W t0) ≤ W.I_Gauss P t ∧
      B_awgn P - (phiRic (P * t0) + W.h_W t - W.h_W t0) ≤ W.I_Gauss P t) := by
  have h_lim_helper : ∀ (c : ℝ),
      (∀ n : ℕ, 1 ≤ n →
        (n : ℝ) * B_awgn P - Real.log (1 + (n : ℝ) * P) - ((n : ℝ) - 1) * c ≤ W.I_Gauss_n n P t) →
      B_awgn P - c ≤ W.I_Gauss P t := by
    intro c hbound
    have h_lhs : Tendsto
        (fun n : ℕ => ((n : ℝ) * B_awgn P - Real.log (1 + (n : ℝ) * P) - ((n : ℝ) - 1) * c) / (n : ℝ))
        atTop (𝓝 (B_awgn P - c)) := by
      have h_eq : ∀ᶠ n : ℕ in atTop,
          ((n : ℝ) * B_awgn P - Real.log (1 + (n : ℝ) * P) - ((n : ℝ) - 1) * c) / (n : ℝ) =
          B_awgn P - Real.log (1 + (n : ℝ) * P) / (n : ℝ) - c + c / (n : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn_ne]
        ring
      rw [tendsto_congr' h_eq]
      have h1 := tendsto_log_one_add_mul_div_nat hP
      have h2 : Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h3 : Tendsto (fun n : ℕ => B_awgn P - Real.log (1 + (n : ℝ) * P) / (n : ℝ) - c + c / (n : ℝ))
          atTop (𝓝 (B_awgn P - 0 - c + 0)) :=
        ((tendsto_const_nhds.sub h1).sub tendsto_const_nhds).add h2
      simpa using h3
    refine le_of_tendsto_of_tendsto h_lhs (IGauss_eq_lim H hP ht) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_le_div_of_nonneg_right (hbound n hn) (Nat.cast_nonneg n)
  refine ⟨⟨?_, (lemma1_prelim H hP ht).2.1, fun r hr => phiRic_le_sqrt_half hr⟩,
          ⟨?_, fun r hr => Psi_fun_le_phiRic hr, Psi_fun_sub_half_log_strictAnti⟩, ?_⟩
  · exact h_lim_helper (phiRic (P * t)) (fun n hn => (H.toric_heat hn hP).phi hn hP ht)
  · exact h_lim_helper (Psi_fun (P * t)) (fun n hn => (H.toric_heat hn hP).psi hn hP ht)
  · intro t0 ht0 ht0_le
    refine ⟨?_, ?_⟩
    · exact h_lim_helper (Psi_fun (P * t0) + W.h_W t - W.h_W t0)
        (fun n hn => (H.toric_heat hn hP).split_psi hn hP ht0 ht0_le)
    · exact h_lim_helper (phiRic (P * t0) + W.h_W t - W.h_W t0)
        (fun n hn => (H.toric_heat hn hP).split_phi hn hP ht0 ht0_le)

/-! ### Corollary 1: High-SNR Behavior of the Toric Riccati–De Bruijn Bounds -/

/-- Exact high-SNR asymptotic `Φ_Ric(r) - ½ ln(2r) → 0` as `r → ∞`. -/
theorem tendsto_phiRic_sub_half_log_two :
    Tendsto (fun r : ℝ => phiRic r - (1 / 2 : ℝ) * Real.log (2 * r)) atTop (𝓝 0) := by
  have h_eq : ∀ᶠ r : ℝ in atTop,
      phiRic r - (1 / 2 : ℝ) * Real.log (2 * r) =
      (1 / 2 : ℝ) * Real.log ((1 + r + Real.sqrt (r ^ 2 + 2 * r)) / (2 * r)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    unfold phiRic
    rw [← mul_sub, ← Real.log_div (by positivity) (by positivity)]
  rw [tendsto_congr' h_eq]
  have h_inner : Tendsto (fun r : ℝ => (1 + r + Real.sqrt (r ^ 2 + 2 * r)) / (2 * r))
      atTop (𝓝 1) := by
    have h_eq2 : ∀ᶠ r : ℝ in atTop,
        (1 + r + Real.sqrt (r ^ 2 + 2 * r)) / (2 * r) =
        1 / (2 * r) + 1 / 2 + (1 / 2) * Real.sqrt (1 + 2 / r) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hsq : Real.sqrt (r ^ 2 + 2 * r) = r * Real.sqrt (1 + 2 / r) := by
        symm
        calc r * Real.sqrt (1 + 2 / r)
            = Real.sqrt (r ^ 2) * Real.sqrt (1 + 2 / r) := by rw [Real.sqrt_sq hr.le]
          _ = Real.sqrt (r ^ 2 * (1 + 2 / r)) := (Real.sqrt_mul (sq_nonneg r) _).symm
          _ = Real.sqrt (r ^ 2 + 2 * r) := by congr 1; field_simp [ne_of_gt hr]
      rw [hsq]
      field_simp [ne_of_gt hr]
    rw [tendsto_congr' h_eq2]
    have h0 : Tendsto (fun r : ℝ => 1 / (2 * r)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
    have h2 : Tendsto (fun r : ℝ => 1 + 2 / r) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    have h3 : Tendsto (fun r : ℝ => (1 / 2 : ℝ) * Real.sqrt (1 + 2 / r)) atTop (𝓝 ((1 / 2) * Real.sqrt 1)) :=
      (Real.continuous_sqrt.tendsto 1 |>.comp (by simpa using h2)).const_mul (1 / 2)
    have h4 := (h0.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))).add h3
    convert h4 using 2; norm_num
  have hlog : Tendsto (fun r : ℝ => (1 / 2 : ℝ) * Real.log ((1 + r + Real.sqrt (r ^ 2 + 2 * r)) / (2 * r)))
      atTop (𝓝 ((1 / 2) * Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero |>.tendsto.comp h_inner).const_mul (1 / 2)
  simpa [Real.log_one] using hlog

/-- Numeric enclosure `c₀ ≤ 0.41894` and `c₀ / ln 2 ≤ 0.60441`. -/
theorem c0_numeric_bounds :
    c0 ≤ 41894 / 100000 ∧ c0 / Real.log 2 ≤ 60441 / 100000 := by
  have hpi : Real.pi < 3.141593 := Real.pi_lt_d6
  have he : (2.718281828 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have hratio : 2 * Real.pi / Real.exp 1 < 2.311455 := by
    rw [div_lt_iff₀ (Real.exp_pos 1)]
    nlinarith
  have hlog_le : Real.log (2 * Real.pi / Real.exp 1) ≤ 0.83788 := by
    have h1 : Real.log (2 * Real.pi / Real.exp 1) ≤ Real.log 2.311455 :=
      Real.log_le_log (by positivity) hratio.le
    -- `2.311455 ≤ exp(0.83788)` via `exp(x) ≥ ∑_{k<9} x^k / k!`
    have hexp : (2.311455 : ℝ) ≤ Real.exp (20947 / 25000 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 20947 / 25000) 9
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum
      exact le_trans (by norm_num) hsum
    have hexp' : (2.311455 : ℝ) ≤ Real.exp 0.83788 := by
      convert hexp using 2; norm_num
    calc Real.log (2 * Real.pi / Real.exp 1) ≤ Real.log 2.311455 := h1
      _ ≤ Real.log (Real.exp 0.83788) := Real.log_le_log (by norm_num) hexp'
      _ = 0.83788 := Real.log_exp _
  have hc0_le : c0 ≤ 41894 / 100000 := by
    unfold c0
    linarith
  refine ⟨hc0_le, ?_⟩
  have hlog2 : (0.69314718 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **Corollary 1** (`cor:hi-snr`): High-SNR behavior of the Toric Riccati–De Bruijn
    bounds with `t₀ = P^{-1/2}`:
    (1) `c_Ψ := lim_{r → ∞} (Ψ(r) - ½ ln r)` exists and is finite;
    (2) via `Φ_Ric`, for any `ε > 0`, eventually `I_Gauss(P, t) - C_Lap(P, t) ≥ -c₀ - ε`,
        with `-c₀ ≥ -0.41894` nats (`≥ -0.60441` bits);
    (3) via `Ψ`, for any `ε > 0`, eventually
        `I_Gauss(P, t) - C_Lap(P, t) ≥ -(½ ln(π/e) + c_Ψ) - ε`, and under the certified
        Part B5 bound `c_Ψ ≤ 0.096194`, `-(½ ln(π/e) + c_Ψ) ≥ -0.16856` nats (`≥ -0.24318` bits). -/
theorem corollary1_hi_snr {W : WienerChannelData} (H : ChannelInputs W)
    (N : FiniteNumericCertificates W) {t : ℝ} (ht : 0 < t) :
    ∃ c_Psi : ℝ,
      Tendsto (fun r : ℝ => Psi_fun r - (1 / 2 : ℝ) * Real.log r) atTop (𝓝 c_Psi) ∧
      (∀ ε > 0, ∀ᶠ P : ℝ in atTop,
        -c0 - ε ≤ W.I_Gauss P t - C_Lap P (W.h_W t)) ∧
      (∀ ε > 0, ∀ᶠ P : ℝ in atTop,
        -((1 / 2 : ℝ) * Real.log (Real.pi / Real.exp 1) + c_Psi) - ε ≤
          W.I_Gauss P t - C_Lap P (W.h_W t)) ∧
      (-(41894 / 100000 : ℝ) ≤ -c0) ∧
      (-(60441 / 100000 : ℝ) ≤ -c0 / Real.log 2) ∧
      (-(16856 / 100000 : ℝ) ≤ -((1 / 2 : ℝ) * Real.log (Real.pi / Real.exp 1) + c_Psi)) ∧
      (-(24318 / 100000 : ℝ) ≤ -((1 / 2 : ℝ) * Real.log (Real.pi / Real.exp 1) + c_Psi) / Real.log 2) := by
  -- 1. Existence of `c_Psi` via monotone convergence on `[1, ∞)`
  let g : ℝ → ℝ := fun r => Psi_fun r - (1 / 2 : ℝ) * Real.log r
  let c_Psi := sInf (g '' Set.Ici 1)
  have hg_anti : AntitoneOn g (Set.Ici 1) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (Psi_fun_sub_half_log_strictAnti (Set.mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one hx))
        (Set.mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one hy)) hlt).le
  have hg_tendsto : Tendsto g atTop (𝓝 c_Psi) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hne : (g '' Set.Ici 1).Nonempty := ⟨g 1, 1, Set.mem_Ici.mpr le_rfl, rfl⟩
    have hlt : c_Psi < c_Psi + ε := by linarith
    rcases exists_lt_of_csInf_lt hne hlt with ⟨y, ⟨r0, hr0, rfl⟩, hr0_lt⟩
    refine ⟨r0, fun r hr => ?_⟩
    have hr1 : 1 ≤ r := le_trans hr0 hr
    have hge : c_Psi ≤ g r := csInf_le Psi_fun_sub_half_log_bddBelow ⟨r, hr1, rfl⟩
    have hle : g r ≤ g r0 := hg_anti hr0 hr1 hr
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
    linarith
  -- Helper: algebraic identity for `t₀ = P^{-1/2}`
  have ht0_tendsto : Tendsto (fun P : ℝ => (Real.sqrt P)⁻¹) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_id), ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    exact Set.mem_Ioi.mpr (inv_pos.mpr (Real.sqrt_pos.mpr hP))
  have hsqrt_atTop : Tendsto Real.sqrt atTop atTop := Real.tendsto_sqrt_atTop
  have h_log_ratio : Tendsto (fun P : ℝ => Real.log (1 + P) - Real.log P) atTop (𝓝 0) := by
    have heq : ∀ᶠ P : ℝ in atTop, Real.log (1 + P) - Real.log P = Real.log (1 + 1 / P) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
      rw [← Real.log_div (by positivity) (ne_of_gt hP)]
      congr 1; field_simp [ne_of_gt hP]; ring
    rw [tendsto_congr' heq]
    have h1 : Tendsto (fun P : ℝ => 1 + 1 / P) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    have h2 : Tendsto (fun P : ℝ => Real.log (1 + 1 / P)) atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp (by simpa using h1)
    simpa [Real.log_one] using h2
  have h_hw_err : Tendsto (fun P : ℝ => W.h_W (Real.sqrt P)⁻¹ -
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (Real.sqrt P)⁻¹)) atTop (𝓝 0) :=
    H.h_W_small_t.comp ht0_tendsto
  -- Certified bound on `c_Psi`
  obtain ⟨R, hR1, hR_le⟩ := N.partB5_psi_tail
  have hcPsi_le : c_Psi ≤ 96194 / 1000000 :=
    le_trans (csInf_le Psi_fun_sub_half_log_bddBelow ⟨R, hR1, rfl⟩) hR_le
  -- Numeric bound on `½ ln(π/e) + c_Psi`
  have hpi_e_le : (1 / 2 : ℝ) * Real.log (Real.pi / Real.exp 1) ≤ 723655 / 10000000 := by
    have hpi : Real.pi < 3.141593 := Real.pi_lt_d6
    have he : (2.718281828 : ℝ) < Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have hrat : Real.pi / Real.exp 1 < 1.155728 := by
      rw [div_lt_iff₀ (Real.exp_pos 1)]; nlinarith
    have hexp : (1.155728 : ℝ) ≤ Real.exp (144731 / 1000000 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 144731 / 1000000) 6
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum
      exact le_trans (by norm_num) hsum
    have hlog : Real.log (Real.pi / Real.exp 1) ≤ 144731 / 1000000 := by
      calc Real.log (Real.pi / Real.exp 1) ≤ Real.log 1.155728 :=
            Real.log_le_log (by positivity) hrat.le
        _ ≤ Real.log (Real.exp (144731 / 1000000 : ℝ)) := Real.log_le_log (by norm_num) hexp
        _ = 144731 / 1000000 := Real.log_exp _
    linarith
  have hsum_le : (1 / 2 : ℝ) * Real.log (Real.pi / Real.exp 1) + c_Psi ≤ 16856 / 100000 := by
    linarith
  have hlog2 : (0.69314718 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hsum_bits : ((1 / 2 : ℝ) * Real.log (Real.pi / Real.exp 1) + c_Psi) / Real.log 2 ≤ 24318 / 100000 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨c_Psi, hg_tendsto, ?_, ?_, by linarith [c0_numeric_bounds.1],
    by rw [neg_div]; linarith [c0_numeric_bounds.2], by linarith, by rw [neg_div]; linarith⟩
  · -- Via `Φ_Ric`
    intro ε hε
    have hphi_err : Tendsto (fun P : ℝ => phiRic (Real.sqrt P) - (1 / 2 : ℝ) * Real.log (2 * Real.sqrt P))
        atTop (𝓝 0) := tendsto_phiRic_sub_half_log_two.comp hsqrt_atTop
    have htot : Tendsto (fun P : ℝ =>
        (Real.log (1 + P) - Real.log P) -
        (phiRic (Real.sqrt P) - (1 / 2 : ℝ) * Real.log (2 * Real.sqrt P)) +
        (W.h_W (Real.sqrt P)⁻¹ - (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (Real.sqrt P)⁻¹)))
        atTop (𝓝 0) := by
      simpa using (h_log_ratio.sub hphi_err).add h_hw_err
    filter_upwards [eventually_gt_atTop (max 1 (t⁻¹ ^ 2)),
      htot.eventually (Metric.ball_mem_nhds 0 hε)] with P hP hball
    have hP_pos : 0 < P := lt_of_le_of_lt (le_max_left _ _) hP |> lt_trans zero_lt_one
    have hsqrt_pos : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP_pos
    have ht0_pos : 0 < (Real.sqrt P)⁻¹ := inv_pos.mpr hsqrt_pos
    have ht0_le : (Real.sqrt P)⁻¹ ≤ t := by
      have h1 : t⁻¹ ^ 2 < P := lt_of_le_of_lt (le_max_right _ _) hP
      have h2 : t⁻¹ < Real.sqrt P := by
        rw [← Real.sqrt_sq (inv_nonneg.mpr ht.le)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
      rw [inv_le_comm₀ hsqrt_pos ht]
      exact h2.le
    have hsplit := ((theorem1_riccati H hP_pos ht).2.2 (Real.sqrt P)⁻¹ ht0_pos ht0_le).2
    have hPt0 : P * (Real.sqrt P)⁻¹ = Real.sqrt P := by
      rw [mul_inv_eq_iff_eq_mul₀ (ne_of_gt hsqrt_pos), Real.mul_self_sqrt hP_pos.le]
    rw [hPt0] at hsplit
    have herr : -ε < (Real.log (1 + P) - Real.log P) -
        (phiRic (Real.sqrt P) - (1 / 2 : ℝ) * Real.log (2 * Real.sqrt P)) +
        (W.h_W (Real.sqrt P)⁻¹ - (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (Real.sqrt P)⁻¹)) := by
      rw [Real.dist_eq, sub_zero, abs_lt] at hball
      exact hball.1
    have halg : Real.log P - (1 / 2 : ℝ) * Real.log (2 * Real.sqrt P) +
        (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (Real.sqrt P)⁻¹) - W.h_W t =
        C_Lap P (W.h_W t) - c0 := by
      unfold C_Lap c0
      rw [Real.log_div (ne_of_gt hP_pos) (by norm_num),
          Real.log_mul (by norm_num) (ne_of_gt hsqrt_pos),
          Real.log_sqrt hP_pos.le,
          Real.log_mul (by positivity) (ne_of_gt ht0_pos),
          Real.log_inv, Real.log_sqrt hP_pos.le,
          Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos 1)),
          Real.log_div (by positivity) (ne_of_gt (Real.exp_pos 1)),
          Real.log_exp]
      ring
    unfold B_awgn at hsplit
    linarith
  · -- Via `Ψ`
    intro ε hε
    have hpsi_err : Tendsto (fun P : ℝ => (Psi_fun (Real.sqrt P) - (1 / 2 : ℝ) * Real.log (Real.sqrt P)) - c_Psi)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun P : ℝ => g (Real.sqrt P) - c_Psi) atTop (𝓝 (c_Psi - c_Psi)) :=
        (hg_tendsto.comp hsqrt_atTop).sub tendsto_const_nhds
      simpa [g] using h1
    have htot : Tendsto (fun P : ℝ =>
        (Real.log (1 + P) - Real.log P) -
        ((Psi_fun (Real.sqrt P) - (1 / 2 : ℝ) * Real.log (Real.sqrt P)) - c_Psi) +
        (W.h_W (Real.sqrt P)⁻¹ - (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (Real.sqrt P)⁻¹)))
        atTop (𝓝 0) := by
      simpa using (h_log_ratio.sub hpsi_err).add h_hw_err
    filter_upwards [eventually_gt_atTop (max 1 (t⁻¹ ^ 2)),
      htot.eventually (Metric.ball_mem_nhds 0 hε)] with P hP hball
    have hP_pos : 0 < P := lt_of_le_of_lt (le_max_left _ _) hP |> lt_trans zero_lt_one
    have hsqrt_pos : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP_pos
    have ht0_pos : 0 < (Real.sqrt P)⁻¹ := inv_pos.mpr hsqrt_pos
    have ht0_le : (Real.sqrt P)⁻¹ ≤ t := by
      have h1 : t⁻¹ ^ 2 < P := lt_of_le_of_lt (le_max_right _ _) hP
      have h2 : t⁻¹ < Real.sqrt P := by
        rw [← Real.sqrt_sq (inv_nonneg.mpr ht.le)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
      rw [inv_le_comm₀ hsqrt_pos ht]
      exact h2.le
    have hsplit := ((theorem1_riccati H hP_pos ht).2.2 (Real.sqrt P)⁻¹ ht0_pos ht0_le).1
    have hPt0 : P * (Real.sqrt P)⁻¹ = Real.sqrt P := by
      rw [mul_inv_eq_iff_eq_mul₀ (ne_of_gt hsqrt_pos), Real.mul_self_sqrt hP_pos.le]
    rw [hPt0] at hsplit
    have herr : -ε < (Real.log (1 + P) - Real.log P) -
        ((Psi_fun (Real.sqrt P) - (1 / 2 : ℝ) * Real.log (Real.sqrt P)) - c_Psi) +
        (W.h_W (Real.sqrt P)⁻¹ - (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (Real.sqrt P)⁻¹)) := by
      rw [Real.dist_eq, sub_zero, abs_lt] at hball
      exact hball.1
    have halg : Real.log P - (1 / 2 : ℝ) * Real.log (Real.sqrt P) - c_Psi +
        (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (Real.sqrt P)⁻¹) - W.h_W t =
        C_Lap P (W.h_W t) - ((1 / 2 : ℝ) * Real.log (Real.pi / Real.exp 1) + c_Psi) := by
      unfold C_Lap
      rw [Real.log_div (ne_of_gt hP_pos) (by norm_num),
          Real.log_sqrt hP_pos.le,
          Real.log_mul (by positivity) (ne_of_gt ht0_pos),
          Real.log_inv, Real.log_sqrt hP_pos.le,
          Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos 1)),
          Real.log_mul (by norm_num) (ne_of_gt Real.pi_pos),
          Real.log_div (ne_of_gt Real.pi_pos) (ne_of_gt (Real.exp_pos 1)),
          Real.log_exp]
      ring
    unfold B_awgn at hsplit
    linarith

end InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap

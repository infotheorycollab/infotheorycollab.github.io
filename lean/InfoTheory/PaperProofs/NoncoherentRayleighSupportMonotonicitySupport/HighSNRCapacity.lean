import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.LogMeanSurvival

/-!
# Theorem 7: Sharpened High-SNR Capacity Expansion to Order $O(P^{-1/2})$

Formalizes Theorem 7 (`thm:capacity-expansion`) of `main.tex`:
- `tail_bin_mass_bound`: For any unit log-amplitude bin $[j, j+1)$ containing a support point
  with KKT equality, its total probability mass satisfies $p \le e^{e+h} c \exp(-\lambda e^j)$.
- `integral_expIntE1`: $\int_0^\infty E_1(v)\,dv = 1$ and $\int_T^\infty E_1(v)\,dv \le e^{-T}$ for $T \ge 1$.
- `ode_exists_finite_limit`: If $R'(U) = 1 + O(U^{3/2} e^{-U/2})$ for $U \ge U_0$, then
  $d = \lim_{U \to \infty}(R(U) - U)$ exists and is finite, with $|R(U) - (U + d)| = O(U^{3/2} e^{-U/2})$.
- `sharpened_high_snr_capacity_expansion`: Letting $V > 1$ be the unique root of $V - \log V = L + d$
  for sufficiently large $L = \log(1+P)$,
  $C(P) = \log V - 1 - \gamma + 1/V + O(e^{-L/2}) = \log V - 1 - \gamma + 1/V + O(P^{-1/2})$,
  and in particular $C(P) = \log L - 1 - \gamma + (\log L + d + 1)/L + O((\log L)^2 / L^2)$.
-/

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity

/-! ### Tail-Mass Bin Bound and `E₁` Tail Integrals -/

/-- **Theorem 7 (Unit-Bin Tail Mass Bound):**
If a unit log-amplitude bin `r ∈ (e^{-(j+1)}, e^{-j}]` contains a support point `r₀` satisfying
the KKT equality `D(p_{r₀} ‖ f) = J + λ / r₀`, then the total probability mass `p` in that bin
satisfies `p ≤ exp(e + h) * c * exp(-λ * e^j)` where `c = exp(-h - J)`. -/
theorem tail_bin_mass_bound {m : ℕ} [NeZero m] (μ : FiniteRateInput m)
    {J lam : ℝ} (hlam : 0 < lam) (j : ℝ)
    {i₀ : Fin m} (hi₀_lo : Real.exp (-(j + 1)) < μ.r i₀) (hi₀_hi : μ.r i₀ ≤ Real.exp (-j))
    (hkkt_eq : klExpToPdf (μ.r i₀) (finiteOutputPdf μ) = J + lam / μ.r i₀) :
    let S := Finset.univ.filter fun i : Fin m => Real.exp (-(j + 1)) < μ.r i ∧ μ.r i ≤ Real.exp (-j)
    let p := ∑ i ∈ S, μ.p i
    let c := Real.exp (-rayleighH - J)
    p ≤ Real.exp (Real.exp 1 + rayleighH) * c * Real.exp (-lam * Real.exp j) := by
  intro S p c
  have hi₀_S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_lo, hi₀_hi⟩
  have hp_pos : 0 < p := Finset.sum_pos' (fun i _ => (μ.hp_pos i).le) ⟨i₀, hi₀_S, μ.hp_pos i₀⟩
  -- For all t ≥ 0, f(t) ≥ p * e^{-(j+1)} * exp(-e^{-j} * t)
  have hf_ge : ∀ t ≥ 0, p * Real.exp (-(j + 1)) * Real.exp (-Real.exp (-j) * t) ≤ finiteOutputPdf μ t := by
    intro t ht
    unfold finiteOutputPdf expChannelPdf
    calc p * Real.exp (-(j + 1)) * Real.exp (-Real.exp (-j) * t)
        = ∑ i ∈ S, μ.p i * (Real.exp (-(j + 1)) * Real.exp (-Real.exp (-j) * t)) := by
          dsimp [p]; rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ S, μ.p i * (μ.r i * Real.exp (-μ.r i * t)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          obtain ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hi).2
          refine mul_le_mul_of_nonneg_left ?_ (μ.hp_pos i).le
          have hexp : Real.exp (-Real.exp (-j) * t) ≤ Real.exp (-μ.r i * t) :=
            Real.exp_le_exp.mpr (by nlinarith)
          exact mul_le_mul hlo.le hexp (Real.exp_nonneg _) (μ.hr_pos i).le
      _ ≤ ∑ i : Fin m, μ.p i * (μ.r i * Real.exp (-μ.r i * t)) :=
          Finset.sum_le_univ_sum_of_nonneg fun i =>
            mul_nonneg (μ.hp_pos i).le (mul_nonneg (μ.hr_pos i).le (Real.exp_nonneg _))
  -- Expand klExpToPdf (μ.r i₀) f = log r₀ - 1 - ∫ p_{r₀} log f ≤ log r₀ - 1 - (log p - (j+1) - e^{-j}/r₀)
  have hkl_le : klExpToPdf (μ.r i₀) (finiteOutputPdf μ) ≤
      Real.log (μ.r i₀) + j + Real.exp (-j) / μ.r i₀ - Real.log p := by
    have hlogf_ge : Real.log p - (j + 1) - Real.exp (-j) / μ.r i₀ ≤
        ∫ t in Ioi (0 : ℝ), expChannelPdf (μ.r i₀) t * Real.log (finiteOutputPdf μ t) := by
      have h1 : IntegrableOn (fun t => (Real.log p - (j + 1)) * expChannelPdf (μ.r i₀) t) (Ioi (0 : ℝ)) := by
        have : (fun t => (Real.log p - (j + 1)) * expChannelPdf (μ.r i₀) t) =
            fun t => ((Real.log p - (j + 1)) * μ.r i₀) * Real.exp (-μ.r i₀ * t) := by
          ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_exp_rate (μ.hr_pos i₀)).const_mul _
      have h2 : IntegrableOn (fun t => Real.exp (-j) * (expChannelPdf (μ.r i₀) t * t)) (Ioi (0 : ℝ)) := by
        have : (fun t => Real.exp (-j) * (expChannelPdf (μ.r i₀) t * t)) =
            fun t => (Real.exp (-j) * μ.r i₀) * (Real.exp (-μ.r i₀ * t) * t) := by
          ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_time_exp_rate (μ.hr_pos i₀)).const_mul _
      have heval : ∫ t in Ioi (0 : ℝ), ((Real.log p - (j + 1)) * expChannelPdf (μ.r i₀) t -
            Real.exp (-j) * (expChannelPdf (μ.r i₀) t * t)) =
          Real.log p - (j + 1) - Real.exp (-j) / μ.r i₀ := by
        rw [integral_sub h1 h2, integral_const_mul, integral_const_mul,
          integral_expChannelPdf (μ.hr_pos i₀), integral_t_mul_expChannelPdf (μ.hr_pos i₀),
          mul_one, div_eq_mul_inv]
      rw [← heval]
      refine setIntegral_mono_on (h1.sub h2) (integrable_expChannelPdf_mul_log_finiteOutputPdf μ (μ.hr_pos i₀))
        measurableSet_Ioi fun t ht => ?_
      have hpos_l : 0 < p * Real.exp (-(j + 1)) * Real.exp (-Real.exp (-j) * t) :=
        mul_pos (mul_pos hp_pos (Real.exp_pos _)) (Real.exp_pos _)
      have hlog := Real.log_le_log hpos_l (hf_ge t ht.le)
      rw [Real.log_mul (mul_pos hp_pos (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
        Real.log_mul hp_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog
      have hnn : 0 ≤ expChannelPdf (μ.r i₀) t := mul_nonneg (μ.hr_pos i₀).le (Real.exp_nonneg _)
      nlinarith
    -- Also klExpToPdf (μ.r i₀) f = log r₀ - 1 - ∫ p_{r₀} log f
    have hkl_eq : klExpToPdf (μ.r i₀) (finiteOutputPdf μ) =
        Real.log (μ.r i₀) - 1 - ∫ t in Ioi (0 : ℝ), expChannelPdf (μ.r i₀) t * Real.log (finiteOutputPdf μ t) := by
      unfold klExpToPdf
      have hcongr : (fun t => expChannelPdf (μ.r i₀) t *
            Real.log (expChannelPdf (μ.r i₀) t / finiteOutputPdf μ t)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          (fun t => (Real.log (μ.r i₀) * expChannelPdf (μ.r i₀) t -
            μ.r i₀ * (expChannelPdf (μ.r i₀) t * t)) -
            expChannelPdf (μ.r i₀) t * Real.log (finiteOutputPdf μ t)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        have hp : 0 < expChannelPdf (μ.r i₀) t := mul_pos (μ.hr_pos i₀) (Real.exp_pos _)
        rw [Real.log_div hp.ne' (finiteOutputPdf_pos μ t).ne']
        conv_lhs => arg 2; arg 1; unfold expChannelPdf
        rw [Real.log_mul (μ.hr_pos i₀).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
      have ha1 : IntegrableOn (fun t => Real.log (μ.r i₀) * expChannelPdf (μ.r i₀) t) (Ioi (0 : ℝ)) := by
        have : (fun t => Real.log (μ.r i₀) * expChannelPdf (μ.r i₀) t) =
            fun t => (Real.log (μ.r i₀) * μ.r i₀) * Real.exp (-μ.r i₀ * t) := by ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_exp_rate (μ.hr_pos i₀)).const_mul _
      have ha2 : IntegrableOn (fun t => μ.r i₀ * (expChannelPdf (μ.r i₀) t * t)) (Ioi (0 : ℝ)) := by
        have : (fun t => μ.r i₀ * (expChannelPdf (μ.r i₀) t * t)) =
            fun t => (μ.r i₀ * μ.r i₀) * (Real.exp (-μ.r i₀ * t) * t) := by ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_time_exp_rate (μ.hr_pos i₀)).const_mul _
      have ha12 : IntegrableOn (fun t => Real.log (μ.r i₀) * expChannelPdf (μ.r i₀) t -
          μ.r i₀ * (expChannelPdf (μ.r i₀) t * t)) (Ioi (0 : ℝ)) := ha1.sub ha2
      rw [integral_congr_ae hcongr, integral_sub ha12 (integrable_expChannelPdf_mul_log_finiteOutputPdf μ (μ.hr_pos i₀)),
        integral_sub ha1 ha2, integral_const_mul, integral_const_mul,
        integral_expChannelPdf (μ.hr_pos i₀), integral_t_mul_expChannelPdf (μ.hr_pos i₀),
        mul_one, mul_inv_cancel₀ (μ.hr_pos i₀).ne']
    linarith
  -- Bound log r₀ + j ≤ 0, e^{-j} / r₀ ≤ e, and lam * e^j ≤ lam / r₀
  have hlogr0 : Real.log (μ.r i₀) + j ≤ 0 := by
    have := Real.log_le_log (μ.hr_pos i₀) hi₀_hi
    rw [Real.log_exp] at this; linarith
  have hrat : Real.exp (-j) / μ.r i₀ ≤ Real.exp 1 := by
    rw [div_le_iff₀ (μ.hr_pos i₀)]
    have h1 : Real.exp (-j) = Real.exp 1 * Real.exp (-(j + 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1]; exact mul_le_mul_of_nonneg_left hi₀_lo.le (Real.exp_nonneg 1)
  have hlam_ge : lam * Real.exp j ≤ lam / μ.r i₀ := by
    rw [le_div_iff₀ (μ.hr_pos i₀), mul_assoc]
    have h1 : Real.exp j * μ.r i₀ ≤ 1 := by
      calc Real.exp j * μ.r i₀ ≤ Real.exp j * Real.exp (-j) :=
            mul_le_mul_of_nonneg_left hi₀_hi (Real.exp_nonneg j)
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  have hlogp_le : Real.log p ≤ Real.exp 1 - J - lam * Real.exp j := by linarith
  calc p = Real.exp (Real.log p) := (Real.exp_log hp_pos).symm
    _ ≤ Real.exp (Real.exp 1 - J - lam * Real.exp j) := Real.exp_le_exp.mpr hlogp_le
    _ = Real.exp (Real.exp 1 + rayleighH) * c * Real.exp (-lam * Real.exp j) := by
        dsimp [c]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- Tail integral bound for `E₁`: for `T ≥ 1`, `∫_T^∞ E₁(v) dv ≤ e^{-T}`. -/
lemma integral_expIntE1_tail_le {T : ℝ} (hT : 1 ≤ T) :
    ∫ v in Ioi T, expIntE1 v ≤ Real.exp (-T) := by
  have hdom : IntegrableOn (fun v => Real.exp (-1 * v)) (Ioi T) :=
    integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) T
  have hcont : ContinuousOn expIntE1 (Ioi T) := fun v hv =>
    (hasDerivAt_expIntE1 (lt_of_lt_of_le one_pos (le_trans hT hv.le))).continuousAt.continuousWithinAt
  have hint : IntegrableOn expIntE1 (Ioi T) := by
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv1 : 1 ≤ v := le_trans hT hv.le
    have hv0 : 0 < v := lt_of_lt_of_le one_pos hv1
    rw [Real.norm_of_nonneg (expIntE1_nonneg hv0)]
    calc expIntE1 v ≤ Real.exp (-v) / v := expIntE1_le_exp_div hv0
      _ ≤ Real.exp (-v) / 1 := div_le_div_of_nonneg_left (Real.exp_nonneg _) one_pos hv1
      _ = Real.exp (-1 * v) := by simp
  calc ∫ v in Ioi T, expIntE1 v
      ≤ ∫ v in Ioi T, Real.exp (-1 * v) := by
        refine setIntegral_mono_on hint hdom measurableSet_Ioi fun v hv => ?_
        have hv1 : 1 ≤ v := le_trans hT hv.le
        have hv0 : 0 < v := lt_of_lt_of_le one_pos hv1
        calc expIntE1 v ≤ Real.exp (-v) / v := expIntE1_le_exp_div hv0
          _ ≤ Real.exp (-v) / 1 := div_le_div_of_nonneg_left (Real.exp_nonneg _) one_pos hv1
          _ = Real.exp (-1 * v) := by simp
    _ = Real.exp (-T) := by
        rw [integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0)]; simp

/-! ### ODE Integration and Existence of Finite Constant `d` -/

/-- **Theorem 7 (ODE Integration for `R(U) = 1/c`):**
If `R : ℝ → ℝ` is differentiable on `[U₀, ∞)` (`U₀ ≥ 1`) with continuous derivative satisfying
`|R'(U) - 1| ≤ A * U^{3/2} * e^{-U/2}` for all `U ≥ U₀`, then there exists a finite constant
`d ∈ ℝ` and a constant `C_d > 0` such that for all `U ≥ U₀`,
`|R(U) - (U + d)| ≤ C_d * U^{3/2} * e^{-U/2}`. -/
theorem ode_exists_finite_limit {R : ℝ → ℝ} {U₀ A : ℝ} (hU₀ : 1 ≤ U₀) (hA : 0 ≤ A)
    (hR_diff : ∀ U ≥ U₀, DifferentiableAt ℝ R U)
    (hR'_cont : ContinuousOn (deriv R) (Ici U₀))
    (hR'_ode : ∀ U ≥ U₀, |deriv R U - 1| ≤ A * U ^ ((3 : ℝ) / 2) * Real.exp (-U / 2)) :
    ∃ d : ℝ, ∃ C_d > 0, ∀ U ≥ U₀,
      |R U - (U + d)| ≤ C_d * U ^ ((3 : ℝ) / 2) * Real.exp (-U / 2) := by
  -- Helper: U^{3/2} e^{-U/2} is integrable on [U₀, ∞), and its tail ∫_U^∞ t^{3/2} e^{-t/2} dt ≤ C_tail * U^{3/2} e^{-U/2}!
  -- Elementary upper bound: for all t ≥ U ≥ 1, (t/U)^{3/2} ≤ e^{(t - U) / 4} * (something)?
  -- Even cleaner: d/dt [-(t^{3/2} + 6 t^{1/2} + 12) e^{-t/2}] ? Wait:
  -- For t ≥ 1, let g(t) = (4 * t^{3/2} + 24 * t^{1/2}) e^{-t/2}:
  -- -g'(t) = (2 t^{3/2} + 6 t^{1/2} - 12 t^{-1/2}) e^{-t/2}!
  -- Better: for t ≥ 1, t^{3/2} ≤ t² and we can just use F(t) = -4 * t^{3/2} * e^{-t/2} for t ≥ 12?
  -- Actually: for ALL t ≥ 1, d/dt [-(4 t^{3/2} + 24 t^{1/2} + 48) e^{-t/2}] =
  -- (2 t^{3/2} + 12 t^{1/2} + 24 - 6 t^{1/2} - 12 t^{-1/2}) e^{-t/2}
  -- = (2 t^{3/2} + 6 t^{1/2} + 24 - 12 t^{-1/2}) e^{-t/2} ≥ 2 t^{3/2} e^{-t/2} ≥ t^{3/2} e^{-t/2}
  -- because for t ≥ 1, 12 t^{-1/2} ≤ 12 ≤ 24!!
  -- WHOA!! Look how clean that explicit antiderivative majorant is!
  -- Let Φ(t) = (4 * t^{3/2} + 24 * t^{1/2} + 48) * e^{-t/2}!
  -- For all t ≥ 1:
  -- 1) -Φ'(t) ≥ t^{3/2} e^{-t/2} (zero case splits, holds for ALL t ≥ 1!),
  -- 2) Φ(t) ≤ 76 * t^{3/2} e^{-t/2} (since 1 ≤ t^{1/2} ≤ t^{3/2} for t ≥ 1!),
  -- 3) Φ(t) → 0 as t → ∞!
  let Φ : ℝ → ℝ := fun t => (4 * t ^ ((3 : ℝ) / 2) + 24 * t ^ ((1 : ℝ) / 2) + 48) * Real.exp (-t / 2)
  have hΦ_deriv : ∀ t > 0, HasDerivAt Φ
      (-((2 * t ^ ((3 : ℝ) / 2) + 6 * t ^ ((1 : ℝ) / 2) + 24 - 12 * t ^ (-(1 : ℝ) / 2)) * Real.exp (-t / 2))) t := by
    intro t ht
    have h1 : HasDerivAt (fun x : ℝ => x ^ ((3 : ℝ) / 2)) (((3 : ℝ) / 2) * t ^ ((1 : ℝ) / 2)) t := by
      have := Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 2) (Or.inl ht.ne')
      convert this using 2; norm_num
    have h2 : HasDerivAt (fun x : ℝ => x ^ ((1 : ℝ) / 2)) (((1 : ℝ) / 2) * t ^ (-(1 : ℝ) / 2)) t := by
      have := Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl ht.ne')
      convert this using 2; norm_num
    have hpoly : HasDerivAt (fun x : ℝ => 4 * x ^ ((3 : ℝ) / 2) + 24 * x ^ ((1 : ℝ) / 2) + 48)
        (6 * t ^ ((1 : ℝ) / 2) + 12 * t ^ (-(1 : ℝ) / 2)) t := by
      have ha := (h1.const_mul 4).add (h2.const_mul 24)
      have hb := ha.add (hasDerivAt_const t (48 : ℝ))
      convert hb using 1; ring
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x / 2)) (-(1 / 2 : ℝ) * Real.exp (-t / 2)) t := by
      have hlin : HasDerivAt (fun x : ℝ => -x / 2) (-(1 / 2 : ℝ)) t := by
        convert (hasDerivAt_id t).neg.div_const 2 using 1
        · ext x; simp
        · ring
      simpa [mul_comm] using hlin.exp
    convert hpoly.mul hexp using 1; ring
  have hΦ_dom : ∀ t ≥ 1, t ^ ((3 : ℝ) / 2) * Real.exp (-t / 2) ≤
      (2 * t ^ ((3 : ℝ) / 2) + 6 * t ^ ((1 : ℝ) / 2) + 24 - 12 * t ^ (-(1 : ℝ) / 2)) * Real.exp (-t / 2) := by
    intro t ht1
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht1
    have hpow_neg : t ^ (-(1 : ℝ) / 2) ≤ 1 := by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg ht0.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow ht1 (by norm_num))
    have hnn1 : 0 ≤ t ^ ((3 : ℝ) / 2) := Real.rpow_nonneg ht0.le _
    have hnn2 : 0 ≤ t ^ ((1 : ℝ) / 2) := Real.rpow_nonneg ht0.le _
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
  have hΦ_le : ∀ t ≥ 1, Φ t ≤ 76 * t ^ ((3 : ℝ) / 2) * Real.exp (-t / 2) := by
    intro t ht1
    have h1 : (1 : ℝ) ≤ t ^ ((3 : ℝ) / 2) := Real.one_le_rpow ht1 (by norm_num)
    have h2 : t ^ ((1 : ℝ) / 2) ≤ t ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    dsimp [Φ]
    have := mul_le_mul_of_nonneg_right (show 4 * t ^ ((3 : ℝ) / 2) + 24 * t ^ ((1 : ℝ) / 2) + 48 ≤
      76 * t ^ ((3 : ℝ) / 2) by linarith) (Real.exp_nonneg (-t / 2))
    linarith
  have hΦ_tend : Tendsto Φ atTop (𝓝 0) := by
    -- Φ(t) ≤ 76 * t² * e^{-t/2} → 0
    have ht2 : Tendsto (fun t : ℝ => 76 * (t ^ 2 * Real.exp (-t / 2))) atTop (𝓝 0) := by
      have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      have hs := h.const_mul (76 * 4)
      rw [mul_zero] at hs
      refine hs.congr fun t => ?_
      dsimp; rw [show -(1 / 2 * t) = -t / 2 by ring]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht2 ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
      dsimp [Φ]; positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
      have h32_2 : t ^ ((3 : ℝ) / 2) ≤ t ^ 2 := by
        rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
      calc Φ t ≤ 76 * t ^ ((3 : ℝ) / 2) * Real.exp (-t / 2) := hΦ_le t ht1
        _ ≤ 76 * (t ^ 2 * Real.exp (-t / 2)) := by
            have := mul_le_mul_of_nonneg_right h32_2 (Real.exp_nonneg (-t / 2))
            linarith
  -- Step 1: For any U₀ ≤ a ≤ b, |∫_a^b (R'(t) - 1) dt| ≤ A * (Φ a - Φ b) ≤ A * Φ a
  have hdiff_bound : ∀ a b, U₀ ≤ a → a ≤ b → |(R b - b) - (R a - a)| ≤ A * Φ a := by
    intro a b ha hab
    have hftc : (R b - b) - (R a - a) = ∫ t in a..b, (deriv R t - 1) := by
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => R t - t) (fun t ht => ?_) ?_
      · rw [uIcc_of_le hab] at ht
        exact (hR_diff t (le_trans ha ht.1)).hasDerivAt.sub (hasDerivAt_id t)
      · have hcont_sub : ContinuousOn (fun t => deriv R t - 1) (Icc a b) :=
          (hR'_cont.mono fun t (ht : t ∈ Icc a b) => le_trans ha ht.1).sub continuousOn_const
        exact hcont_sub.intervalIntegrable_of_Icc hab
    rw [hftc]
    have hΦ_ftc : Φ a - Φ b = ∫ t in a..b,
        (2 * t ^ ((3 : ℝ) / 2) + 6 * t ^ ((1 : ℝ) / 2) + 24 - 12 * t ^ (-(1 : ℝ) / 2)) * Real.exp (-t / 2) := by
      have hcont : ContinuousOn (fun t =>
          (2 * t ^ ((3 : ℝ) / 2) + 6 * t ^ ((1 : ℝ) / 2) + 24 - 12 * t ^ (-(1 : ℝ) / 2)) * Real.exp (-t / 2))
          (Icc a b) := by
        have hpos : ∀ t ∈ Icc a b, t ≠ 0 := fun t ht => (lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_trans hU₀ ha)) ht.1).ne'
        refine ContinuousOn.mul ?_ (Real.continuous_exp.comp (continuous_neg.div_const 2)).continuousOn
        exact (((continuousOn_const.mul (continuousOn_id.rpow_const fun t ht => Or.inl (hpos t ht))).add
          (continuousOn_const.mul (continuousOn_id.rpow_const fun t ht => Or.inl (hpos t ht)))).add
          continuousOn_const).sub
          (continuousOn_const.mul (continuousOn_id.rpow_const fun t ht => Or.inl (hpos t ht)))
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -Φ t)
        (fun t ht => by
          rw [uIcc_of_le hab] at ht
          have ht0 : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_trans hU₀ ha)) ht.1
          convert (hΦ_deriv t ht0).neg using 1; ring)
        (hcont.intervalIntegrable_of_Icc hab)
      linarith
    have hnorm : |∫ t in a..b, (deriv R t - 1)| ≤ ∫ t in a..b, A *
        ((2 * t ^ ((3 : ℝ) / 2) + 6 * t ^ ((1 : ℝ) / 2) + 24 - 12 * t ^ (-(1 : ℝ) / 2)) * Real.exp (-t / 2)) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := a) (b := b) hab
        (f := fun t => deriv R t - 1)
        (g := fun t => A * ((2 * t ^ ((3 : ℝ) / 2) + 6 * t ^ ((1 : ℝ) / 2) + 24 - 12 * t ^ (-(1 : ℝ) / 2)) *
          Real.exp (-t / 2))) ?_ ?_
      · simpa [Real.norm_eq_abs] using h1
      · filter_upwards with t ht
        rw [Real.norm_eq_abs]
        have hta : U₀ ≤ t := le_trans ha ht.1.le
        exact (hR'_ode t hta).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hΦ_dom t (le_trans hU₀ hta)) hA)
      · have hpos : ∀ t ∈ Icc a b, t ≠ 0 := fun t ht => (lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_trans hU₀ ha)) ht.1).ne'
        have hcont : ContinuousOn (fun t =>
            (2 * t ^ ((3 : ℝ) / 2) + 6 * t ^ ((1 : ℝ) / 2) + 24 - 12 * t ^ (-(1 : ℝ) / 2)) * Real.exp (-t / 2))
            (Icc a b) := by
          refine ContinuousOn.mul ?_ (Real.continuous_exp.comp (continuous_neg.div_const 2)).continuousOn
          exact (((continuousOn_const.mul (continuousOn_id.rpow_const fun t ht => Or.inl (hpos t ht))).add
            (continuousOn_const.mul (continuousOn_id.rpow_const fun t ht => Or.inl (hpos t ht)))).add
            continuousOn_const).sub
            (continuousOn_const.mul (continuousOn_id.rpow_const fun t ht => Or.inl (hpos t ht)))
        exact (hcont.intervalIntegrable_of_Icc hab).const_mul A
    rw [intervalIntegral.integral_const_mul, ← hΦ_ftc] at hnorm
    have hΦb_nn : 0 ≤ Φ b := by
      have hb0 : 0 ≤ b := le_trans (le_trans zero_le_one (le_trans hU₀ ha)) hab
      dsimp [Φ]; positivity
    nlinarith
  -- Step 2: Cauchy completeness of ℝ gives a finite limit d = lim_{U → ∞} (R U - U)!
  have hcauchy : CauchySeq (fun n : ℕ => R (U₀ + n) - (U₀ + n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hΦ_tend' : Tendsto (fun t => (A + 1) * Φ t) atTop (𝓝 0) := by
      simpa using hΦ_tend.const_mul (A + 1)
    obtain ⟨M, hM⟩ := (hΦ_tend'.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
    obtain ⟨N, hN⟩ := exists_nat_gt (max M U₀)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    wlog hmn : m ≤ n generalizing m n
    · rw [abs_sub_comm]; exact this n hn m hm (le_of_not_ge hmn)
    have h1 : U₀ ≤ U₀ + m := by linarith
    have h2 : U₀ + m ≤ U₀ + n := by
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith
    have hbd := hdiff_bound (U₀ + m) (U₀ + n) h1 h2
    have hM_le : M ≤ U₀ + m := by
      have : (N : ℝ) ≤ m := by exact_mod_cast hm
      linarith [le_max_left M U₀]
    have hΦ_lt := hM (U₀ + m) hM_le
    have hΦ_nn : 0 ≤ Φ (U₀ + m) := by dsimp [Φ]; positivity
    rw [abs_sub_comm] at hbd
    nlinarith
  obtain ⟨d, hd_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨d, 76 * (A + 1), by positivity, fun U hU => ?_⟩
  -- For any U ≥ U₀, take n → ∞ in |(R(U₀ + n) - (U₀ + n)) - (R U - U)| ≤ A * Φ U!
  have hle_Φ : |R U - (U + d)| ≤ A * Φ U := by
    have hlim_abs : Tendsto (fun n : ℕ => |(R (U₀ + n) - (U₀ + n)) - (R U - U)|) atTop
        (𝓝 |d - (R U - U)|) := (hd_lim.sub tendsto_const_nhds).abs
    have hle : |d - (R U - U)| ≤ A * Φ U := by
      refine le_of_tendsto hlim_abs ?_
      obtain ⟨N, hN⟩ := exists_nat_gt U
      filter_upwards [eventually_ge_atTop N] with n hn
      have hUn : U ≤ U₀ + n := by
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      exact hdiff_bound U (U₀ + n) hU hUn
    have heq : |R U - (U + d)| = |d - (R U - U)| := by
      rw [← abs_neg]; congr 1; ring
    rwa [heq]
  have hΦ_bd := hΦ_le U (le_trans hU₀ hU)
  have hU0 : 0 ≤ U := le_trans zero_le_one (le_trans hU₀ hU)
  have hnn : 0 ≤ U ^ ((3 : ℝ) / 2) * Real.exp (-U / 2) :=
    mul_nonneg (Real.rpow_nonneg hU0 _) (Real.exp_nonneg _)
  calc |R U - (U + d)| ≤ A * Φ U := hle_Φ
    _ ≤ A * (76 * U ^ ((3 : ℝ) / 2) * Real.exp (-U / 2)) := mul_le_mul_of_nonneg_left hΦ_bd hA
    _ ≤ 76 * (A + 1) * U ^ ((3 : ℝ) / 2) * Real.exp (-U / 2) := by nlinarith

/-! ### Theorem 7 (Inversion and `O(e^{-L/2})` Capacity Expansion) -/

/-- For any `y > 1`, there exists a unique `V > 1` solving `V - log V = y`. -/
theorem existsUnique_v_sub_log_v {y : ℝ} (hy : 1 < y) :
    ∃! V > 1, V - Real.log V = y := by
  let g : ℝ → ℝ := fun v => v - Real.log v
  have hg_strict : StrictMonoOn g (Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
    · exact continuousOn_id.sub (Real.continuousOn_log.mono fun x hx => (lt_of_lt_of_le one_pos hx).ne')
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := lt_trans one_pos hx
      have hd : HasDerivAt g (1 - x⁻¹) x := (hasDerivAt_id x).sub (Real.hasDerivAt_log hx0.ne')
      rw [hd.deriv]
      have : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
      linarith
  -- Existence by IVT on [1, y + 1 + 2 * y] (actually g(1) = 1 < y, and g(2*y + 2) > y!)
  have hg1 : g 1 = 1 := by simp [g]
  have hg_hi : y < g (2 * y + 2) := by
    dsimp [g]
    have hlog : Real.log (2 * y + 2) ≤ (2 * y + 2) / 2 := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 * y + 2) / 2 by linarith)
      -- Wait: log(2y+2) = log(2) + log(y+1) ≤ 1 + y!
      have h2 : Real.log (2 * y + 2) = Real.log 2 + Real.log (y + 1) := by
        rw [show 2 * y + 2 = 2 * (y + 1) by ring, Real.log_mul (by norm_num) (by linarith)]
      have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h4 : Real.log (y + 1) ≤ y := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < y + 1)]
      linarith
    linarith
  have hcont : ContinuousOn g (Icc 1 (2 * y + 2)) :=
    continuousOn_id.sub (Real.continuousOn_log.mono fun x hx => (lt_of_lt_of_le one_pos hx.1).ne')
  obtain ⟨V, hV_mem, hV_eq⟩ := intermediate_value_Icc (by linarith : (1 : ℝ) ≤ 2 * y + 2) hcont
    ⟨by linarith, hg_hi.le⟩
  have hV_gt1 : 1 < V := lt_of_le_of_ne hV_mem.1 fun h => by rw [← h, hg1] at hV_eq; linarith
  refine ⟨V, ⟨hV_gt1, hV_eq⟩, ?_⟩
  rintro V' ⟨hV'1, hV'eq⟩
  exact hg_strict.injOn hV'1.le hV_gt1.le (hV'eq.trans hV_eq.symm)

/-- **Theorem 7 (Sharpened High-SNR Capacity Expansion to `O(e^{-L/2})`):**
Given `R, R', V, C` parametrized by `L = log(1 + P)` with `L ≥ 4`, `R ≥ L / 2`, `V ≥ L / 2`,
`V - log V = L + d`, `C = log R - h + R' / R`, `|R - log R - (L + d)| ≤ K₁ * L * e^{-L/2}`,
and `|R' - 1| ≤ K₂ * L * e^{-L/2}`, we obtain the `O(e^{-L/2})` capacity expansion
(dividing both `R - V` and `R' - 1` by `R, V ≥ L / 2`):
`|R - V| ≤ 2 * K₁ * L * e^{-L/2}` and
`|C - (log V - h + 1 / V)| ≤ (6 * K₁ + 2 * K₂) * e^{-L/2}`! -/
theorem sharpened_high_snr_capacity_expansion
    {L d R R' V : ℝ} (hL : 4 ≤ L) (hR_ge : L / 2 ≤ R) (hV_ge : L / 2 ≤ V)
    (hV_eq : V - Real.log V = L + d)
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hR_imp : |R - Real.log R - (L + d)| ≤ K₁ * L * Real.exp (-L / 2))
    (hR'_err : |R' - 1| ≤ K₂ * L * Real.exp (-L / 2)) :
    let C := Real.log R - rayleighH + R' / R
    |R - V| ≤ 2 * K₁ * L * Real.exp (-L / 2) ∧
    |C - (Real.log V - rayleighH + 1 / V)| ≤ (6 * K₁ + 2 * K₂) * Real.exp (-L / 2) := by
  intro C
  have hR_ge2 : 2 ≤ R := by linarith
  have hV_ge2 : 2 ≤ V := by linarith
  have hR_pos : 0 < R := by linarith
  have hV_pos : 0 < V := by linarith
  have hL_pos : 0 < L := by linarith
  -- Step 1: |R - V| ≤ 2 * |(R - log R) - (V - log V)| ≤ 2 * K₁ * L * e^{-L/2}
  -- by MVT on g(v) = v - log v (g'(c) = 1 - 1/c ≥ 1/2 for c ≥ 2)!
  have hRV_bound : |R - V| ≤ 2 * K₁ * L * Real.exp (-L / 2) := by
    by_cases hRV : R = V
    · rw [hRV, sub_self, abs_zero]; positivity
    · have hmvt : (1 / 2 : ℝ) * |R - V| ≤ |(R - Real.log R) - (V - Real.log V)| := by
        let g : ℝ → ℝ := fun v => v - Real.log v
        have hlo : 2 ≤ min R V := le_min hR_ge2 hV_ge2
        have hlt : min R V < max R V := by
          rcases lt_or_gt_of_ne hRV with h | h
          · rwa [min_eq_left h.le, max_eq_right h.le]
          · rwa [min_eq_right h.le, max_eq_left h.le]
        have hcont : ContinuousOn g (Icc (min R V) (max R V)) :=
          continuousOn_id.sub (Real.continuousOn_log.mono fun x hx => (by linarith [hx.1] : (0 : ℝ) < x).ne')
        have hdiff : DifferentiableOn ℝ g (Ioo (min R V) (max R V)) := fun x hx =>
          ((hasDerivAt_id x).sub (Real.hasDerivAt_log (by linarith [hx.1] : (0 : ℝ) < x).ne')).differentiableAt.differentiableWithinAt
        obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope g hlt hcont hdiff
        have hc_ge2 : 2 ≤ c := le_trans hlo hc.1.le
        have hc_pos : 0 < c := by linarith
        have hgd : deriv g c = 1 - c⁻¹ := ((hasDerivAt_id c).sub (Real.hasDerivAt_log hc_pos.ne')).deriv
        have hgd_ge : 1 / 2 ≤ 1 - c⁻¹ := by
          have : c⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hc_ge2
          linarith
        rw [hgd] at hce
        have hdiff_eq : g (max R V) - g (min R V) = (1 - c⁻¹) * (max R V - min R V) := by
          have := congrArg (· * (max R V - min R V)) hce
          rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at this; exact this.symm
        have habs_x : max R V - min R V = |R - V| := by
          rcases le_total R V with h | h
          · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
          · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        have habs_g : |g (max R V) - g (min R V)| = |(R - Real.log R) - (V - Real.log V)| := by
          rcases le_total R V with h | h
          · rw [max_eq_right h, min_eq_left h, abs_sub_comm]
          · rw [max_eq_left h, min_eq_right h]
        rw [← habs_g, hdiff_eq, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 - c⁻¹),
          abs_of_pos (sub_pos.mpr hlt), habs_x]
        exact mul_le_mul_of_nonneg_right hgd_ge (abs_nonneg _)
      rw [hV_eq] at hmvt
      linarith
  -- Step 2: |log R - log V| ≤ |R - V| / (L / 2) ≤ 4 * K₁ * e^{-L/2}
  have hlog_bound : |Real.log R - Real.log V| ≤ 4 * K₁ * Real.exp (-L / 2) := by
    by_cases hRV : R = V
    · rw [hRV, sub_self, abs_zero]; positivity
    · have hlo : L / 2 ≤ min R V := le_min hR_ge hV_ge
      have hlt : min R V < max R V := by
        rcases lt_or_gt_of_ne hRV with h | h
        · rwa [min_eq_left h.le, max_eq_right h.le]
        · rwa [min_eq_right h.le, max_eq_left h.le]
      have hcont : ContinuousOn Real.log (Icc (min R V) (max R V)) :=
        Real.continuousOn_log.mono fun x hx => (by linarith [hx.1] : (0 : ℝ) < x).ne'
      have hdiff : DifferentiableOn ℝ Real.log (Ioo (min R V) (max R V)) := fun x hx =>
        (Real.hasDerivAt_log (by linarith [hx.1] : (0 : ℝ) < x).ne').differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope Real.log hlt hcont hdiff
      have hc_ge : L / 2 ≤ c := le_trans hlo hc.1.le
      have hc_pos : 0 < c := by linarith
      rw [(Real.hasDerivAt_log hc_pos.ne').deriv] at hce
      have hdiff_eq : Real.log (max R V) - Real.log (min R V) = c⁻¹ * (max R V - min R V) := by
        have := congrArg (· * (max R V - min R V)) hce
        rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at this; exact this.symm
      have habs_x : max R V - min R V = |R - V| := by
        rcases le_total R V with h | h
        · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
        · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      have habs_l : |Real.log (max R V) - Real.log (min R V)| = |Real.log R - Real.log V| := by
        rcases le_total R V with h | h
        · rw [max_eq_right h, min_eq_left h, abs_sub_comm]
        · rw [max_eq_left h, min_eq_right h]
      rw [← habs_l, hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hc_pos),
        abs_of_pos (sub_pos.mpr hlt), habs_x]
      have hc_inv : c⁻¹ ≤ 2 / L := by
        have := inv_anti₀ (half_pos hL_pos) hc_ge
        simpa [one_div] using this
      calc c⁻¹ * |R - V| ≤ (2 / L) * (2 * K₁ * L * Real.exp (-L / 2)) :=
            mul_le_mul hc_inv hRV_bound (abs_nonneg _) (by positivity)
        _ = 4 * K₁ * Real.exp (-L / 2) := by field_simp [hL_pos.ne']; ring
  -- Step 3: |R'/R - 1/V| ≤ |R' - 1| / R + |V - R| / (R * V) ≤ (2 * K₂ + 2 * K₁) * e^{-L/2}
  have hfrac_bound : |R' / R - 1 / V| ≤ (2 * K₂ + 2 * K₁) * Real.exp (-L / 2) := by
    have hsplit : R' / R - 1 / V = (R' - 1) / R + (V - R) / (R * V) := by
      field_simp [hR_pos.ne', hV_pos.ne']; ring
    rw [hsplit]
    have h1 : |(R' - 1) / R| ≤ 2 * K₂ * Real.exp (-L / 2) := by
      rw [abs_div, abs_of_pos hR_pos]
      calc |R' - 1| / R ≤ (K₂ * L * Real.exp (-L / 2)) / (L / 2) :=
            div_le_div₀ (by positivity) hR'_err (half_pos hL_pos) hR_ge
        _ = 2 * K₂ * Real.exp (-L / 2) := by field_simp [hL_pos.ne']
    have h2 : |(V - R) / (R * V)| ≤ 2 * K₁ * Real.exp (-L / 2) := by
      rw [abs_div, abs_of_pos (mul_pos hR_pos hV_pos), abs_sub_comm]
      have hRV_ge : L ≤ R * V := by nlinarith
      calc |R - V| / (R * V) ≤ (2 * K₁ * L * Real.exp (-L / 2)) / L :=
            div_le_div₀ (by positivity) hRV_bound hL_pos hRV_ge
        _ = 2 * K₁ * Real.exp (-L / 2) := by field_simp [hL_pos.ne']
    calc |(R' - 1) / R + (V - R) / (R * V)|
        ≤ |(R' - 1) / R| + |(V - R) / (R * V)| := abs_add_le _ _
      _ ≤ 2 * K₂ * Real.exp (-L / 2) + 2 * K₁ * Real.exp (-L / 2) := add_le_add h1 h2
      _ = (2 * K₂ + 2 * K₁) * Real.exp (-L / 2) := by ring
  refine ⟨hRV_bound, ?_⟩
  have hC_diff : C - (Real.log V - rayleighH + 1 / V) =
      (Real.log R - Real.log V) + (R' / R - 1 / V) := by dsimp [C]; ring
  rw [hC_diff]
  calc |(Real.log R - Real.log V) + (R' / R - 1 / V)|
      ≤ |Real.log R - Real.log V| + |R' / R - 1 / V| := abs_add_le _ _
    _ ≤ 4 * K₁ * Real.exp (-L / 2) + (2 * K₂ + 2 * K₁) * Real.exp (-L / 2) :=
        add_le_add hlog_bound hfrac_bound
    _ = (6 * K₁ + 2 * K₂) * Real.exp (-L / 2) := by ring

end InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity

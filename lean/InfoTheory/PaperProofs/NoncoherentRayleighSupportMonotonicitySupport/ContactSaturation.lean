import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.ZeroCount
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.RegularityKKT

/-!
# Theorem 1: Exact Contact Characterization and Multiplicity Saturation

Formalizes Theorem 1 (`thm:contact`) of `main.tex`:
- `ContactTest`: the $2m - 1$ contact equalities $L(r_i) = 0$ ($1 \le i \le m$),
  $L'(r_i) = 0$ ($2 \le i \le m$), together with the scalar inequality $r_m \le \lambda$.
- `contactTest_of_kkt` (Necessity): KKT nonnegativity $L \ge 0$ on $(0, 1]$ with equality at $r_i$
  implies `ContactTest`.
- `contact_saturation` (Multiplicity Saturation): `ContactTest` implies:
  1. $r_{m-1} > \lambda$ (exact count $b = m - 1$ of fast rates);
  2. $L'(1) < 0$ and $L''(r_i) > 0$ for all $2 \le i \le m$;
  3. $L(z) > 0$ for all $z \in (0, 1) \setminus \{r_2, \dots, r_m\}$ and $L(z) < 0$ for all $z > 1$.
- `contact_sufficiency_global_opt` (Sufficiency): recovering $M = \sum a_i / r_i$,
  $p_i = a_i / (M r_i)$, $B = \sum p_i / r_i$, $J = \log M - h$ gives global optimality
  $I(\nu) - \lambda \mathbb{E}_\nu[1/r] \le J$ for every finite discrete competitor $\nu$, with
  equality at $\mu$.
-/

open Filter MeasureTheory Set Polynomial
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity

/-- The contact test (eq. (8) of `main.tex`) for an ordered positive exponential mixture
with `m ≥ 2` components: `L(r_i) = 0` for all `i`, `L'(r_i) = 0` for `i ≥ 1`, and `r_{m-1} ≤ λ`. -/
def ContactTest {m : ℕ} (hm : 2 ≤ m) (a r : Fin m → ℝ) (lam : ℝ) : Prop :=
  (∀ i : Fin m, contactLaplace a r lam (r i) = 0) ∧
  (∀ i : Fin m, 0 < i.1 → deriv (contactLaplace a r lam) (r i) = 0) ∧
  r ⟨m - 1, by omega⟩ ≤ lam

/-- Integrability of `e^{-z t} U(t)` on `(0, ∞)` for any positive mixture and any `z > 0`. -/
lemma integrable_exp_contactIntegrand {m : ℕ} [NeZero m] {a r : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (lam : ℝ) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t => Real.exp (-z * t) * contactIntegrand a r lam t) (Ioi (0 : ℝ)) := by
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  have hrle : ∀ i, r j ≤ r i := fun i => hj i (Finset.mem_univ i)
  have he : (fun t => Real.exp (-z * t) * contactIntegrand a r lam t)
      =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun t => (Real.exp (-z * t) * Real.log t + Real.log (a j) * Real.exp (-z * t)) +
        (lam - r j) * (Real.exp (-z * t) * t) +
        Real.exp (-z * t) * Real.log (1 + mixtureRatio a r j t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [contactIntegrand_split j ha lam ht]; ring
  have h1 := integrable_log_exp_rate hz
  have h2 := (integrable_exp_rate hz).const_mul (Real.log (a j))
  have h3 := (integrable_time_exp_rate hz).const_mul (lam - r j)
  have h4 := integrable_ratio_log_exp j ha hrle hz
  exact (((h1.add h2).add h3).add h4).congr (EventuallyEq.symm he)

/-- Differentiability of `L(z) = contactLaplace a r lam z` at every `z > 0`. -/
lemma differentiableAt_contactLaplace {m : ℕ} [NeZero m] {a r : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (lam : ℝ) {z : ℝ} (hz : 0 < z) :
    DifferentiableAt ℝ (contactLaplace a r lam) z := by
  -- Use iteratedDeriv_laplace's one-step derivative: directly via hasDerivAt_integral_of_dominated_loc
  have hV_int : ∀ w > 0, IntegrableOn (fun t => Real.exp (-w * t) * contactIntegrand a r lam t) (Ioi (0 : ℝ)) :=
    fun w hw => integrable_exp_contactIntegrand ha lam hw
  -- Actually, iteratedDeriv 1 = deriv, or prove HasDerivAt directly:
  have hpow_int : ∀ (k : ℕ) {w : ℝ}, 0 < w →
      IntegrableOn (fun t => t ^ k * Real.exp (-w * t) * contactIntegrand a r lam t) (Ioi (0 : ℝ)) := by
    intro k w hw
    have hhalf := hV_int (w / 2) (half_pos hw)
    have hmeas : AEStronglyMeasurable (fun t => t ^ k * Real.exp (-w * t) * contactIntegrand a r lam t)
        (volume.restrict (Ioi (0 : ℝ))) := by
      have h1 : AEStronglyMeasurable (fun t => t ^ k * Real.exp (-(w / 2) * t))
          (volume.restrict (Ioi (0 : ℝ))) := by fun_prop
      have heq : (fun t => t ^ k * Real.exp (-w * t) * contactIntegrand a r lam t) =
          fun t => (t ^ k * Real.exp (-(w / 2) * t)) *
            (Real.exp (-(w / 2) * t) * contactIntegrand a r lam t) := by
        ext t
        have hexp : Real.exp (-w * t) = Real.exp (-(w / 2) * t) * Real.exp (-(w / 2) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      rw [heq]; exact h1.mul hhalf.aestronglyMeasurable
    have hbdd : ∃ C > 0, ∀ t > 0, t ^ k * Real.exp (-(w / 2) * t) ≤ C := by
      have htend : Tendsto (fun t => t ^ k * Real.exp (-(w / 2) * t)) atTop (𝓝 0) := by
        have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
          (tendsto_id.const_mul_atTop (half_pos hw))
        have hs := h.const_mul ((w / 2) ^ k)⁻¹
        rw [mul_zero] at hs
        refine hs.congr fun t => ?_
        dsimp
        have hw0 : (w / 2) ^ k ≠ 0 := pow_ne_zero k (half_pos hw).ne'
        rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul, neg_mul]
      obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds one_pos)).exists_forall_of_atTop
      obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (show ContinuousOn (fun t => t ^ k * Real.exp (-(w / 2) * t)) (Icc 0 (max M 1)) by fun_prop)
      refine ⟨max (max C₀ 1) 1, by positivity, fun t ht => ?_⟩
      by_cases htM : t ≤ max M 1
      · have h1 := hC₀ t ⟨ht.le, htM⟩
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.le k) (Real.exp_nonneg _))] at h1
        exact h1.trans (le_trans (le_max_left _ _) (le_max_left _ _))
      · push Not at htM
        exact (hM t (le_trans (le_max_left M 1) htM.le)).le.trans (le_max_right _ _)
    obtain ⟨C, _, hC_le⟩ := hbdd
    refine (hhalf.norm.const_mul C).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hsplit : t ^ k * Real.exp (-w * t) * contactIntegrand a r lam t =
        (t ^ k * Real.exp (-(w / 2) * t)) * (Real.exp (-(w / 2) * t) * contactIntegrand a r lam t) := by
      have hexp : Real.exp (-w * t) = Real.exp (-(w / 2) * t) * Real.exp (-(w / 2) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [hsplit, norm_mul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht'.le k) (Real.exp_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hC_le t ht') (norm_nonneg _)
  have hdom := (hpow_int 1 (half_pos hz)).norm
  have hmeas : ∀ᶠ u in 𝓝 z, AEStronglyMeasurable
      (fun t => Real.exp (-u * t) * contactIntegrand a r lam t) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [eventually_gt_nhds hz] with u hu
    exact (hV_int u hu).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ u ∈ Metric.ball z (z / 2),
      ‖-(t ^ 1 * Real.exp (-u * t) * contactIntegrand a r lam t)‖ ≤
        ‖t ^ 1 * Real.exp (-(z / 2) * t) * contactIntegrand a r lam t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u hu
    have ht' : 0 < t := ht
    have hu_ge : z / 2 ≤ u := by
      have := Metric.mem_ball.mp hu; rw [Real.dist_eq, abs_lt] at this; linarith
    rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_mul,
      Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _)]
    gcongr
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ u ∈ Metric.ball z (z / 2),
      HasDerivAt (fun u => Real.exp (-u * t) * contactIntegrand a r lam t)
        (-(t ^ 1 * Real.exp (-u * t) * contactIntegrand a r lam t)) u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ u _
    have h1 : HasDerivAt (fun u => Real.exp (-u * t)) (-t * Real.exp (-u * t)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).neg.mul_const t).exp
    convert h1.mul_const (contactIntegrand a r lam t) using 1; ring
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z (half_pos hz))
    hmeas (hV_int z hz) (hpow_int 1 hz).neg.aestronglyMeasurable hbound hdom hdiff
  exact hres.2.differentiableAt

/-- **Theorem 1 (Necessity):** If `L(z) ≥ 0` on `(0, 1]` with `L(r_i) = 0` for all `i`,
then `ContactTest` holds. -/
theorem contactTest_of_kkt {m : ℕ} (hm : 2 ≤ m) {a r : Fin m → ℝ} {lam : ℝ}
    (ha : ∀ i, 0 < a i) (hr_anti : StrictAnti r) (hr0 : r ⟨0, by omega⟩ = 1)
    (hr_pos : ∀ i, 0 < r i)
    (hL_nonneg : ∀ z ∈ Ioc (0 : ℝ) 1, 0 ≤ contactLaplace a r lam z)
    (hL_zero : ∀ i : Fin m, contactLaplace a r lam (r i) = 0) :
    ContactTest hm a r lam := by
  haveI : NeZero m := ⟨by omega⟩
  refine ⟨hL_zero, ?_, ?_⟩
  · intro i hi
    have hlt1 : r i < 1 := by
      rw [← hr0]; exact hr_anti (Fin.mk_lt_mk.mpr hi)
    have hmin : IsLocalMin (contactLaplace a r lam) (r i) := by
      rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
      let ε := min (r i / 2) ((1 - r i) / 2)
      refine ⟨ε, by have := hr_pos i; positivity, fun z hz => ?_⟩
      rw [Real.dist_eq, abs_lt] at hz
      have hz_pos : 0 < z := by have : ε ≤ r i / 2 := min_le_left _ _; linarith
      have hz_le1 : z ≤ 1 := by have : ε ≤ (1 - r i) / 2 := min_le_right _ _; linarith
      rw [hL_zero i]
      exact hL_nonneg z ⟨hz_pos, hz_le1⟩
    exact hmin.deriv_eq_zero
  · refine slowest_rate_le_multiplier ⟨m - 1, by omega⟩ ha ?_ lam hL_nonneg
    intro i
    exact hr_anti.antitone (by simp [Fin.le_def]; have := i.2; omega)

/-- Exact identity `t * F(t) * U'(t) = ∑ i, a_i * (1 + (λ - r_i) * t) * e^{-r_i * t}`. -/
lemma t_mul_F_mul_deriv_contactIntegrand {m : ℕ} [NeZero m] {a r : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    t * exponentialMixture a r t * deriv (contactIntegrand a r lam) t =
      expPoly (fun i => Polynomial.C (a i) + Polynomial.C (a i * (lam - r i)) * Polynomial.X) r t := by
  have hF_pos : 0 < exponentialMixture a r t := exponentialMixture_pos ha t
  have hF_deriv : HasDerivAt (exponentialMixture a r)
      (∑ i, a i * (-r i * Real.exp (-r i * t))) t := by
    unfold exponentialMixture
    refine HasDerivAt.fun_sum fun i _ => ?_
    have he : HasDerivAt (fun s => Real.exp (-r i * s)) (-r i * Real.exp (-r i * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-r i)).exp
    exact he.const_mul (a i)
  have htF_deriv : HasDerivAt (fun s => s * exponentialMixture a r s)
      (exponentialMixture a r t + t * ∑ i, a i * (-r i * Real.exp (-r i * t))) t := by
    convert (hasDerivAt_id t).mul hF_deriv using 1
    · ext s; rfl
    · simp [one_mul]
  have hU_deriv : HasDerivAt (contactIntegrand a r lam)
      ((exponentialMixture a r t + t * ∑ i, a i * (-r i * Real.exp (-r i * t))) /
        (t * exponentialMixture a r t) + lam) t := by
    unfold contactIntegrand
    have hlog := htF_deriv.log (mul_pos ht hF_pos).ne'
    have hlin : HasDerivAt (fun s => lam * s) lam t := by simpa using (hasDerivAt_id t).const_mul lam
    exact hlog.add hlin
  rw [hU_deriv.deriv]
  have hne : t * exponentialMixture a r t ≠ 0 := (mul_pos ht hF_pos).ne'
  rw [mul_add, mul_div_cancel₀ _ hne]
  unfold expPoly exponentialMixture
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Helper: applying `(D + ρ)` with `ρ > r` to a polynomial `Q` with nonnegative coefficients and
strictly positive constant term preserves nonnegativity of all coefficients and strict positivity
of the constant term. -/
lemma shiftPolyBlock_pos_coeffs {ρ r : ℝ} (hρr : r < ρ) {Q : Polynomial ℝ}
    (hnn : ∀ n, 0 ≤ Q.coeff n) (hpos0 : 0 < Q.coeff 0) :
    (∀ n, 0 ≤ (shiftPolyBlock ρ r Q).coeff n) ∧ 0 < (shiftPolyBlock ρ r Q).coeff 0 := by
  unfold shiftPolyBlock
  have hsub : 0 < ρ - r := sub_pos.mpr hρr
  constructor
  · intro n
    rw [Polynomial.coeff_add, Polynomial.coeff_derivative, Polynomial.coeff_C_mul]
    have h1 : 0 ≤ Q.coeff (n + 1) * ((n : ℝ) + 1) := mul_nonneg (hnn (n + 1)) (by positivity)
    have h2 : 0 ≤ (ρ - r) * Q.coeff n := mul_nonneg hsub.le (hnn n)
    linarith
  · rw [Polynomial.coeff_add, Polynomial.coeff_derivative, Polynomial.coeff_C_mul]
    have h1 : 0 ≤ Q.coeff 1 * ((0 : ℕ) + 1 : ℝ) := mul_nonneg (hnn 1) (by positivity)
    have h2 : 0 < (ρ - r) * Q.coeff 0 := mul_pos hsub hpos0
    simp only [Nat.cast_zero, zero_add, mul_one] at h1 ⊢
    linarith

/-- A polynomial with nonnegative coefficients and strictly positive constant term is strictly
positive on `(0, ∞)`. -/
lemma poly_eval_pos_of_nonneg_coeffs {Q : Polynomial ℝ}
    (hnn : ∀ n, 0 ≤ Q.coeff n) (hpos0 : 0 < Q.coeff 0) {t : ℝ} (ht : 0 < t) :
    0 < Q.eval t := by
  rw [Polynomial.eval_eq_sum_range]
  have h0_mem : 0 ∈ Finset.range (Q.natDegree + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ _)
  exact Finset.sum_pos' (fun n _ => mul_nonneg (hnn n) (pow_nonneg ht.le n))
    ⟨0, h0_mem, by simpa using hpos0⟩

/-- Large-`z` asymptotics: `z * L(z) → -∞` as `z → ∞`, hence `L(z) < 0` for sufficiently large `z`. -/
lemma contactLaplace_eventually_neg_atTop {m : ℕ} [NeZero m] {a r : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hr_pos : ∀ i, 0 < r i) (lam : ℝ) :
    ∀ᶠ z in atTop, contactLaplace a r lam z < 0 := by
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  have hrle : ∀ i, r j ≤ r i := fun i => hj i (Finset.mem_univ i)
  let C := ∑ i ∈ Finset.univ.erase j, a i / a j
  have hsplit_le : ∀ z > 0, z * contactLaplace a r lam z ≤
      (lam - r j) / z - Real.log z + Real.log (a j) - eulerLogConstant + C := by
    intro z hz
    rw [contact_laplace_split j ha hrle lam hz]
    have hbound : z * (∫ t in Ioi (0 : ℝ), Real.exp (-z * t) * Real.log (1 + mixtureRatio a r j t)) ≤ C := by
      have hi : (∫ t in Ioi (0 : ℝ), Real.exp (-z * t) * Real.log (1 + mixtureRatio a r j t)) ≤
          ∫ t in Ioi (0 : ℝ), C * Real.exp (-z * t) := by
        apply integral_mono_ae (integrable_ratio_log_exp j ha hrle hz) ((integrable_exp_rate hz).const_mul C)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hC : mixtureRatio a r j t ≤ C := by
          unfold mixtureRatio C
          refine Finset.sum_le_sum fun i _ => ?_
          have h := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (sub_nonneg.mpr (hrle i))) (le_of_lt ht))
          simpa only [mul_one] using mul_le_mul_of_nonneg_left h (div_nonneg (ha i).le (ha j).le)
        rw [mul_comm C]
        exact mul_le_mul_of_nonneg_left ((ratio_log_bounds j ha t).2.trans hC) (Real.exp_nonneg _)
      rw [integral_const_mul, integral_exp_rate hz] at hi
      have he : z * (C * z⁻¹) = C := by field_simp
      exact (mul_le_mul_of_nonneg_left hi hz.le).trans_eq he
    linarith
  have htend : Tendsto (fun z : ℝ => (lam - r j) / z - Real.log z + Real.log (a j) - eulerLogConstant + C)
      atTop atBot := by
    have h1 : Tendsto (fun z : ℝ => (lam - r j) / z) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun z : ℝ => -Real.log z) atTop atBot :=
      tendsto_neg_atTop_atBot.comp Real.tendsto_log_atTop
    have h3 : Tendsto (fun z : ℝ => (lam - r j) / z + (-Real.log z)) atTop atBot :=
      h1.add_atBot h2
    have h4 := h3.atBot_add (tendsto_const_nhds (x := Real.log (a j) - eulerLogConstant + C))
    refine h4.congr fun z => by ring
  filter_upwards [eventually_gt_atTop (0 : ℝ), htend.eventually (Iio_mem_atBot 0)] with z hz hneg
  have h1 := (hsplit_le z hz).trans_lt hneg
  exact (mul_neg_iff.mp h1).resolve_right (fun h => not_lt_of_gt hz h.1) |>.2

/-- **Theorem 1 (Multiplicity Saturation & Exact Contact Properties):**
Whenever `ContactTest hm a r lam` holds for an ordered positive exponential mixture (`r 0 = 1`,
`StrictAnti r`, `0 < r i`, `0 < a i`), we have:
1. `r ⟨m - 2, _⟩ > lam` (so `r_{m-1}` is the unique rate `≤ lam`);
2. `HasAtMostPosZerosWithMult (contactLaplace a r lam) (2 * m - 1)`;
3. `deriv (contactLaplace a r lam) 1 < 0` and `0 < iteratedDeriv 2 (contactLaplace a r lam) (r i)`
   for all `i` with `0 < i.1`;
4. `0 < contactLaplace a r lam z` for all `z ∈ Ioo 0 1` not in `Set.range r`, and
   `contactLaplace a r lam z < 0` for all `z > 1`. -/
theorem contact_saturation {m : ℕ} (hm : 2 ≤ m) {a r : Fin m → ℝ} {lam : ℝ}
    (ha : ∀ i, 0 < a i) (hr_anti : StrictAnti r) (hr0 : r ⟨0, by omega⟩ = 1)
    (hr_pos : ∀ i, 0 < r i)
    (hct : ContactTest hm a r lam) :
    lam < r ⟨m - 2, by omega⟩ ∧
    HasAtMostPosZerosWithMult (contactLaplace a r lam) (2 * m - 1) ∧
    deriv (contactLaplace a r lam) 1 < 0 ∧
    (∀ i : Fin m, 0 < i.1 → 0 < iteratedDeriv 2 (contactLaplace a r lam) (r i)) ∧
    (∀ z ∈ Ioo (0 : ℝ) 1, (∀ i, z ≠ r i) → 0 < contactLaplace a r lam z) ∧
    (∀ z > 1, contactLaplace a r lam z < 0) := by
  classical
  haveI : NeZero m := ⟨by omega⟩
  obtain ⟨hL_zero, hL'_zero, hrm_le⟩ := hct
  let L := contactLaplace a r lam
  let U := contactIntegrand a r lam
  -- Count fast rates Sfast = {i | lam < r i}
  let Sfast := Finset.univ.filter fun i : Fin m => lam < r i
  let b := Sfast.card
  have hb_le : b ≤ m - 1 := by
    have hnot : (⟨m - 1, by omega⟩ : Fin m) ∉ Sfast := by
      simp only [Sfast, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; exact hrm_le
    have hsub : Sfast ⊆ Finset.univ.erase ⟨m - 1, by omega⟩ := fun i hi =>
      Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hi), Finset.mem_univ _⟩
    exact (Finset.card_le_card hsub).trans (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin])
  -- Apply ∏_{i ∈ Sfast} (D + r_i)^2 (2*b factors) to Q₀(t) = t * F(t) * U'(t)
  let P₀ : Fin m → Polynomial ℝ := fun i =>
    Polynomial.C (a i) + Polynomial.C (a i * (lam - r i)) * Polynomial.X
  let opList : List (Fin m) := Sfast.toList.flatMap fun i => [i, i]
  have hop_len : opList.length = 2 * b := by
    simp only [opList, List.length_flatMap, List.length_cons, List.length_nil]
    have : (Sfast.toList.map fun _ => 2).sum = 2 * Sfast.toList.length := by
      induction Sfast.toList with
      | nil => simp
      | cons _ l ih => simp [ih]; ring
    rw [this, Finset.length_toList]
  let applyOps : List (Fin m) → (Fin m → Polynomial ℝ) → (Fin m → Polynomial ℝ) :=
    fun ops Q => ops.foldl (fun acc i => fun k => shiftPolyBlock (r i) (r k) (acc k)) Q
  -- Show that after applying opList to P₀, every fast block is 0 and every slow block (r_k ≤ lam)
  -- has nonnegative coefficients and strictly positive constant term!
  have hfast_killed : ∀ i ∈ Sfast, applyOps opList P₀ i = 0 := by
    -- In fact, applying (D + r_i) twice kills any polynomial of degree ≤ 1 in block i,
    -- and subsequent shiftPolyBlock (r j) (r i) preserves 0!
    have hmem_pair : ∀ i ∈ Sfast, ∃ l₁ l₂ : List (Fin m), opList = l₁ ++ [i, i] ++ l₂ := by
      intro i hi
      have hmem_toList : i ∈ Sfast.toList := Finset.mem_toList.mpr hi
      obtain ⟨u, v, huv⟩ := List.append_of_mem hmem_toList
      refine ⟨u.flatMap (fun k => [k, k]), v.flatMap (fun k => [k, k]), ?_⟩
      simp [opList, huv, List.flatMap_append]
    intro i hi
    obtain ⟨l₁, l₂, hl⟩ := hmem_pair i hi
    have hdeg1 : (applyOps l₁ P₀ i).natDegree ≤ 1 := by
      have hgen : ∀ l : List (Fin m), (applyOps l P₀ i).natDegree ≤ (P₀ i).natDegree := by
        intro l
        induction l using List.reverseRecOn with
        | nil => simp [applyOps]
        | append_singleton l a ih =>
          have : applyOps (l ++ [a]) P₀ i = shiftPolyBlock (r a) (r i) (applyOps l P₀ i) := by
            simp [applyOps]
          rw [this]; exact (natDegree_shiftPolyBlock_le _ _ _).trans ih
      refine (hgen l₁).trans ?_
      dsimp [P₀]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    have hkill : applyOps (l₁ ++ [i, i]) P₀ i = 0 := by
      have hstep1 : applyOps (l₁ ++ [i]) P₀ i = Polynomial.derivative (applyOps l₁ P₀ i) := by
        simp [applyOps, natDegree_shiftPolyBlock_same]
      have hstep2 : applyOps (l₁ ++ [i, i]) P₀ i = Polynomial.derivative (applyOps (l₁ ++ [i]) P₀ i) := by
        have : l₁ ++ [i, i] = (l₁ ++ [i]) ++ [i] := by simp
        rw [this]; simp [applyOps, natDegree_shiftPolyBlock_same]
      rw [hstep2, hstep1]
      have hd0 : (Polynomial.derivative (applyOps l₁ P₀ i)).natDegree = 0 := by
        by_cases h0 : (applyOps l₁ P₀ i).natDegree = 0
        · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]; simp
        · have := Polynomial.natDegree_derivative_lt h0; omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.derivative_C]
    have hpres : ∀ l : List (Fin m), ∀ Q : Fin m → Polynomial ℝ, Q i = 0 → applyOps l Q i = 0 := by
      intro l
      induction l using List.reverseRecOn with
      | nil => intro Q hQ; simpa [applyOps] using hQ
      | append_singleton l a ih =>
        intro Q hQ
        have : applyOps (l ++ [a]) Q i = shiftPolyBlock (r a) (r i) (applyOps l Q i) := by
          simp [applyOps]
        rw [this, ih Q hQ]; simp [shiftPolyBlock]
    rw [hl]
    have : applyOps (l₁ ++ [i, i] ++ l₂) P₀ i = applyOps l₂ (applyOps (l₁ ++ [i, i]) P₀) i := by
      simp [applyOps, List.foldl_append]
    rw [this]; exact hpres l₂ _ hkill
  have hslow_pos : ∀ k : Fin m, r k ≤ lam →
      (∀ n, 0 ≤ (applyOps opList P₀ k).coeff n) ∧ 0 < (applyOps opList P₀ k).coeff 0 := by
    intro k hk
    have hgen : ∀ l : List (Fin m), (∀ i ∈ l, lam < r i) →
        (∀ n, 0 ≤ (applyOps l P₀ k).coeff n) ∧ 0 < (applyOps l P₀ k).coeff 0 := by
      intro l
      induction l using List.reverseRecOn with
      | nil =>
        intro _
        simp only [applyOps, List.foldl_nil, P₀]
        constructor
        · intro n
          rcases n with _ | _ | n
          · simp [(ha k).le]
          · simp [mul_nonneg (ha k).le (sub_nonneg.mpr hk)]
          · simp
        · simp [ha k]
      | append_singleton l a ih =>
        intro hfast
        have hfast_l : ∀ i ∈ l, lam < r i := fun i hi => hfast i (by simp [hi])
        have ha_gt : r k < r a := lt_of_le_of_lt hk (hfast a (by simp))
        obtain ⟨hnn, hpos0⟩ := ih hfast_l
        have hfold : applyOps (l ++ [a]) P₀ k = shiftPolyBlock (r a) (r k) (applyOps l P₀ k) := by
          simp [applyOps]
        rw [hfold]
        exact shiftPolyBlock_pos_coeffs ha_gt hnn hpos0
    refine hgen opList fun i hi => ?_
    simp only [opList, List.mem_flatMap, Finset.mem_toList, List.mem_cons, List.not_mem_nil, or_false] at hi
    obtain ⟨j, hj, rfl | rfl⟩ := hi <;> exact (Finset.mem_filter.mp hj).2
  -- Therefore expPoly (applyOps opList P₀) r t > 0 for all t > 0!
  have hfinal_pos : ∀ t > 0, 0 < expPoly (applyOps opList P₀) r t := by
    intro t ht
    unfold expPoly
    refine Finset.sum_pos' (fun k _ => ?_) ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    · by_cases hk : r k ≤ lam
      · obtain ⟨hnn, hpos0⟩ := hslow_pos k hk
        exact mul_nonneg (poly_eval_pos_of_nonneg_coeffs hnn hpos0 ht).le (Real.exp_nonneg _)
      · push Not at hk
        rw [hfast_killed k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)]; simp
    · obtain ⟨hnn, hpos0⟩ := hslow_pos ⟨m - 1, by omega⟩ hrm_le
      exact mul_pos (poly_eval_pos_of_nonneg_coeffs hnn hpos0 ht) (Real.exp_pos _)
  -- Hence expPoly (applyOps opList P₀) r has 0 positive zeros!
  have hfinal_zeros : HasAtMostPosZerosWithMult (expPoly (applyOps opList P₀) r) 0 := by
    intro s z mult _ hz_pos hm_pos hvan
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · exfalso
      have h0 : expPoly (applyOps opList P₀) r (z ⟨0, hs⟩) = 0 := by
        simpa [iteratedDeriv_zero] using hvan ⟨0, hs⟩ 0 (by have := hm_pos ⟨0, hs⟩; omega)
      linarith [hfinal_pos (z ⟨0, hs⟩) (hz_pos ⟨0, hs⟩)]
  -- Unwind opList via shiftDeriv_pos_zeros_with_mult: expPoly P₀ r has ≤ 2*b positive zeros!
  have hP0_zeros : HasAtMostPosZerosWithMult (expPoly P₀ r) (2 * b) := by
    have hgen : ∀ (l : List (Fin m)) (Q : Fin m → Polynomial ℝ),
        HasAtMostPosZerosWithMult (expPoly (applyOps l Q) r) 0 →
        HasAtMostPosZerosWithMult (expPoly Q r) l.length := by
      intro l
      induction l with
      | nil => intro Q hQ; simpa [applyOps] using hQ
      | cons a l' ih =>
        intro Q hQ
        have hstep : HasAtMostPosZerosWithMult (expPoly (fun k => shiftPolyBlock (r a) (r k) (Q k)) r) l'.length :=
          ih _ (by simpa [applyOps] using hQ)
        rw [← shiftDeriv_expPoly] at hstep
        simpa using shiftDeriv_pos_zeros_with_mult (r a) (fun x _ => (contDiff_expPoly Q r).contDiffAt) hstep
    rw [← hop_len]
    exact hgen opList P₀ hfinal_zeros
  -- Hence U' has ≤ 2*b positive zeros, U has ≤ 2*b + 1 positive zeros, and L has ≤ 2*b + 1 positive zeros!
  have hU_smooth : ∀ x > 0, ContDiffAt ℝ (⊤ : ℕ∞) U x := by
    intro x hx
    have hF_sm : ContDiff ℝ (⊤ : ℕ∞) (exponentialMixture a r) := by
      unfold exponentialMixture
      exact ContDiff.sum fun i _ =>
        contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    unfold U contactIntegrand
    have hprod_sm : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => t * exponentialMixture a r t) x :=
      contDiffAt_id.mul hF_sm.contDiffAt
    have hlog_sm : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => Real.log (t * exponentialMixture a r t)) x :=
      hprod_sm.log (mul_pos hx (exponentialMixture_pos ha x)).ne'
    exact hlog_sm.add (contDiffAt_const.mul contDiffAt_id)
  have hU'_zeros : HasAtMostPosZerosWithMult (deriv U) (2 * b) := by
    have htF_sm : ∀ x > 0, ContDiffAt ℝ (⊤ : ℕ∞) (fun t => t * exponentialMixture a r t) x := by
      intro x _
      have hF_sm : ContDiff ℝ (⊤ : ℕ∞) (exponentialMixture a r) := by
        unfold exponentialMixture
        exact ContDiff.sum fun i _ =>
          contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
      exact contDiffAt_id.mul hF_sm.contDiffAt
    have hdU_sm : ∀ x > 0, ContDiffAt ℝ (⊤ : ℕ∞) (deriv U) x :=
      fun x hx => contDiffAt_top_deriv (hU_smooth x hx)
    refine hasAtMostPosZerosWithMult_of_mul_ne_zero htF_sm hdU_sm ?_
    intro s z mult hsm hpos hm_p hv
    refine hP0_zeros s z mult hsm hpos hm_p fun i => ?_
    refine vanishesToOrder_congr_nhds ?_ (hv i)
    filter_upwards [eventually_gt_nhds (hpos i)] with t ht
    exact t_mul_F_mul_deriv_contactIntegrand ha lam ht
  have hU_zeros : HasAtMostPosZerosWithMult U (2 * b + 1) :=
    rolle_pos_zeros_with_mult (fun x hx => (hU_smooth x hx).differentiableAt (by simp)) hU'_zeros
  have hU_cont : ContinuousOn U (Ioi (0 : ℝ)) :=
    fun x hx => (hU_smooth x hx).continuousAt.continuousWithinAt
  have hU_ne : ∃ t₀ > 0, U t₀ ≠ 0 := by
    -- If U ≡ 0 on (0, ∞), then L ≡ 0 on (0, ∞), contradicting contactLaplace_eventually_neg_atTop!
    by_contra hall; push Not at hall
    obtain ⟨z, hz_pos, hz_neg⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (contactLaplace_eventually_neg_atTop ha hr_pos lam)).exists
    have hL0 : contactLaplace a r lam z = 0 := by
      unfold contactLaplace
      have : (fun t => Real.exp (-z * t) * contactIntegrand a r lam t) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          fun _ => (0 : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        dsimp only [U] at hall
        simp [hall t ht]
      rw [integral_congr_ae this, integral_zero]
    linarith
  have hL_zeros_b : HasAtMostPosZerosWithMult L (2 * b + 1) :=
    laplace_zero_count_le hU_cont hU_ne (fun z hz => integrable_exp_contactIntegrand ha lam hz)
      (hasAtMostSignChanges_of_hasAtMostPosZeros hU_cont hU_zeros)
  -- On the other hand, the contact equalities supply 2*m - 1 zeros counting multiplicity!
  -- Order the rates strictly increasingly: z_k = r (m - 1 - k) for k : Fin m
  let z_ord : Fin m → ℝ := fun k => r ⟨m - 1 - k.1, by omega⟩
  let mult_ord : Fin m → ℕ := fun k => if k.1 = m - 1 then 1 else 2
  have hz_ord_sm : StrictMono z_ord := by
    intro a b hab
    exact hr_anti (by simp [Fin.lt_def]; omega)
  have hz_ord_pos : ∀ k, 0 < z_ord k := fun k => hr_pos _
  have hmult_sum : ∑ k : Fin m, mult_ord k = 2 * m - 1 := by
    rw [← Finset.sum_erase_add Finset.univ mult_ord (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m))]
    have hrest : ∑ k ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m), mult_ord k = 2 * (m - 1) := by
      calc ∑ k ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m), mult_ord k
          = ∑ _k ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m), 2 := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hne : k ≠ ⟨m - 1, by omega⟩ := (Finset.mem_erase.mp hk).1
              have : k.1 ≠ m - 1 := fun h => hne (Fin.ext h)
              simp [mult_ord, this]
        _ = 2 * (m - 1) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
              simp [mul_comm]
    rw [hrest]; simp [mult_ord]; omega
  have hz_ord_van : ∀ k : Fin m, VanishesToOrder L (z_ord k) (mult_ord k) := by
    intro k j hj
    dsimp [mult_ord] at hj
    split_ifs at hj with hk
    · obtain rfl : j = 0 := by omega
      simpa [iteratedDeriv_zero] using hL_zero _
    · interval_cases j
      · simpa [iteratedDeriv_zero] using hL_zero _
      · rw [iteratedDeriv_one]
        exact hL'_zero ⟨m - 1 - k.1, by omega⟩ (by dsimp; have := k.2; omega)
  have hsat : 2 * m - 1 ≤ 2 * b + 1 := by
    rw [← hmult_sum]
    exact hL_zeros_b m z_ord mult_ord hz_ord_sm hz_ord_pos
      (fun k => by dsimp [mult_ord]; split_ifs <;> omega) hz_ord_van
  have hb_eq : b = m - 1 := by omega
  have hL_zeros : HasAtMostPosZerosWithMult L (2 * m - 1) := by
    have : 2 * b + 1 = 2 * m - 1 := by omega
    rwa [this] at hL_zeros_b
  -- 1. r_{m-2} > lam (since b = m - 1 and r_{m-1} ≤ lam, every i < m - 1 is in Sfast!)
  have hrm2_gt : lam < r ⟨m - 2, by omega⟩ := by
    have hnot : (⟨m - 1, by omega⟩ : Fin m) ∉ Sfast := by
      simp only [Sfast, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; exact hrm_le
    have hsub : Sfast ⊆ Finset.univ.erase ⟨m - 1, by omega⟩ := fun i hi =>
      Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hi), Finset.mem_univ _⟩
    have hcard_eq : Sfast.card = (Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; exact hb_eq
    have hSfast_eq : Sfast = Finset.univ.erase ⟨m - 1, by omega⟩ := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    have hmem : (⟨m - 2, by omega⟩ : Fin m) ∈ Sfast := by
      rw [hSfast_eq]; exact Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
    exact (Finset.mem_filter.mp hmem).2
  -- No other positive zeros of L, and exact multiplicities at every r_i!
  have hL_no_other : ∀ z > 0, (∀ i, z ≠ r i) → L z ≠ 0 := by
    intro z hz hne hz0
    let Sz : Finset ℝ := insert z (Finset.image z_ord Finset.univ)
    have hz_not_mem : z ∉ Finset.image z_ord Finset.univ := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro k hk; exact hne _ hk.symm
    have hcard : Sz.card = m + 1 := by
      rw [Finset.card_insert_of_notMem hz_not_mem, Finset.card_image_of_injective _ hz_ord_sm.injective, Finset.card_fin]
    let ez : Fin (m + 1) ≃o Sz := Sz.orderIsoOfFin hcard
    let mult' : Fin (m + 1) → ℕ := fun q => if (ez q).1 = 1 then 1 else if (ez q).1 = z then 1 else 2
    -- Total multiplicity ≥ (2*m - 1) + 1 = 2*m, contradicting hL_zeros!
    have hsum' : ∑ q : Fin (m + 1), mult' q = 2 * m := by
      have heq_f : ∀ x ∈ Sz, (if x = 1 then 1 else if x = z then 1 else 2) =
          (if x = z then 1 else if x = 1 then 1 else 2) := by
        intro x _; split_ifs <;> rfl
      calc ∑ q : Fin (m + 1), mult' q
          = ∑ x : Sz, (if x.1 = 1 then 1 else if x.1 = z then 1 else 2) :=
              Equiv.sum_comp ez.toEquiv (fun x : Sz => if x.1 = 1 then 1 else if x.1 = z then 1 else 2)
        _ = ∑ x ∈ Sz, (if x = 1 then 1 else if x = z then 1 else 2) :=
              Finset.sum_coe_sort Sz (fun x => if x = 1 then 1 else if x = z then 1 else 2)
        _ = (if z = 1 then 1 else if z = z then 1 else 2) +
              ∑ x ∈ Finset.image z_ord Finset.univ, (if x = 1 then 1 else if x = z then 1 else 2) :=
              Finset.sum_insert hz_not_mem
        _ = 1 + ∑ k : Fin m, (if z_ord k = 1 then 1 else if z_ord k = z then 1 else 2) := by
              rw [Finset.sum_image (fun a _ b _ h => hz_ord_sm.injective h)]
              have hz1 : z ≠ 1 := by rw [← hr0]; exact hne _
              simp [hz1]
        _ = 1 + ∑ k : Fin m, mult_ord k := by
              congr 1; refine Finset.sum_congr rfl fun k _ => ?_
              have hkz : z_ord k ≠ z := fun h => hne _ h.symm
              have hk1 : z_ord k = 1 ↔ k.1 = m - 1 := by
                rw [← hr0]; constructor
                · intro h; have := congrArg Fin.val (hr_anti.injective h); dsimp [z_ord] at this; omega
                · intro h; dsimp [z_ord]; congr 1; exact Fin.ext (by dsimp; omega)
              simp only [hkz, ↓reduceIte, mult_ord, hk1]
        _ = 2 * m := by rw [hmult_sum]; omega
    have hle : ∑ q : Fin (m + 1), mult' q ≤ 2 * m - 1 := by
      refine hL_zeros (m + 1) (fun q => (ez q).1) mult' (fun a b hab => ez.strictMono hab)
        (fun q => by
          rcases Finset.mem_insert.mp (ez q).2 with h | h
          · rw [h]; exact hz
          · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h; rw [← hk]; exact hz_ord_pos k)
        (fun q => by dsimp [mult']; split_ifs <;> omega)
        (fun q j hj => by
          rcases Finset.mem_insert.mp (ez q).2 with h | h
          · have hz1 : z ≠ 1 := by rw [← hr0]; exact hne _
            have hm1 : mult' q = 1 := by dsimp [mult']; rw [h]; simp [hz1]
            rw [hm1] at hj; obtain rfl : j = 0 := by omega
            rw [h, iteratedDeriv_zero]; exact hz0
          · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
            have hkz : z_ord k ≠ z := fun h => hne _ h.symm
            have hk1 : z_ord k = 1 ↔ k.1 = m - 1 := by
              rw [← hr0]; constructor
              · intro he; have := congrArg Fin.val (hr_anti.injective he); dsimp [z_ord] at this; omega
              · intro he; dsimp [z_ord]; congr 1; exact Fin.ext (by dsimp; omega)
            have hmq : mult' q = mult_ord k := by
              dsimp [mult', mult_ord]; rw [← hk]; simp [hkz, hk1]
            rw [hmq] at hj; rw [← hk]; exact hz_ord_van k j hj)
    omega
  have hL'_one_ne : deriv L 1 ≠ 0 := by
    intro hd0
    let mult' : Fin m → ℕ := fun _ => 2
    have hle : ∑ k : Fin m, mult' k ≤ 2 * m - 1 := by
      refine hL_zeros m z_ord mult' hz_ord_sm hz_ord_pos (fun _ => by dsimp [mult']; omega) fun k j hj => ?_
      by_cases hk : k.1 = m - 1
      · have hz1 : z_ord k = 1 := by dsimp [z_ord]; rw [← hr0]; congr 1; exact Fin.ext (by dsimp; omega)
        rw [hz1]; interval_cases j
        · rw [iteratedDeriv_zero, ← hr0]; exact hL_zero _
        · rw [iteratedDeriv_one]; exact hd0
      · exact hz_ord_van k j (by dsimp [mult_ord]; simp [hk]; dsimp [mult'] at hj; omega)
    simp [mult'] at hle; omega
  have hL''_ne : ∀ i : Fin m, 0 < i.1 → iteratedDeriv 2 L (r i) ≠ 0 := by
    intro i hi hd2
    let k₀ : Fin m := ⟨m - 1 - i.1, by omega⟩
    have hk₀_eq : z_ord k₀ = r i := by dsimp [z_ord, k₀]; congr 1; exact Fin.ext (by dsimp; omega)
    let mult' : Fin m → ℕ := fun k => if k = k₀ then 3 else mult_ord k
    have hsum' : ∑ k : Fin m, mult' k = 2 * m := by
      rw [← Finset.sum_erase_add Finset.univ mult' (Finset.mem_univ k₀)]
      have hrest : ∑ k ∈ Finset.univ.erase k₀, mult' k = ∑ k ∈ Finset.univ.erase k₀, mult_ord k :=
        Finset.sum_congr rfl fun k hk => by simp [mult', (Finset.mem_erase.mp hk).1]
      have hk₀_ne : k₀.1 ≠ m - 1 := by dsimp [k₀]; omega
      have horig := Finset.sum_erase_add Finset.univ mult_ord (Finset.mem_univ k₀)
      rw [hrest]; simp only [mult', ↓reduceIte]
      have hmo : mult_ord k₀ = 2 := by simp [mult_ord, hk₀_ne]
      omega
    have hle : ∑ k : Fin m, mult' k ≤ 2 * m - 1 := by
      refine hL_zeros m z_ord mult' hz_ord_sm hz_ord_pos
        (fun k => by dsimp [mult', mult_ord]; split_ifs <;> omega) fun k j hj => ?_
      dsimp [mult'] at hj
      split_ifs at hj with hk
      · subst hk; rw [hk₀_eq]
        interval_cases j
        · rw [iteratedDeriv_zero]; exact hL_zero i
        · rw [iteratedDeriv_one]; exact hL'_zero i hi
        · exact hd2
      · exact hz_ord_van k j hj
    omega
  -- Continuity of L on (0, ∞)
  have hL_cont : ContinuousOn L (Ioi (0 : ℝ)) :=
    fun z hz => (differentiableAt_contactLaplace ha lam hz).continuousAt.continuousWithinAt
  -- L(z) < 0 for all z > 1 (since L(z) < 0 eventually and has no zeros on (1, ∞))
  have hL_neg_gt1 : ∀ z > 1, L z < 0 := by
    obtain ⟨z₁, hz₁_gt1, hz₁_neg⟩ := ((eventually_gt_atTop (1 : ℝ)).and
      (contactLaplace_eventually_neg_atTop ha hr_pos lam)).exists
    intro z hz
    by_contra hge; push Not at hge
    have hne0 : L z ≠ 0 := hL_no_other z (lt_trans one_pos hz) fun i => by
      have : r i ≤ 1 := by rw [← hr0]; exact hr_anti.antitone (Nat.zero_le _)
      linarith
    have hpos : 0 < L z := lt_of_le_of_ne hge hne0.symm
    have hcontI : ContinuousOn L (Icc (min z z₁) (max z z₁)) :=
      hL_cont.mono fun x hx => lt_of_lt_of_le (lt_trans one_pos (lt_min hz hz₁_gt1)) hx.1
    have h0_img : (0 : ℝ) ∈ L '' Icc (min z z₁) (max z z₁) := by
      rcases le_total z z₁ with hzz₁ | hz₁z
      · rw [min_eq_left hzz₁, max_eq_right hzz₁] at hcontI ⊢
        exact intermediate_value_Icc' hzz₁ hcontI ⟨hz₁_neg.le, hpos.le⟩
      · rw [min_eq_right hz₁z, max_eq_left hz₁z] at hcontI ⊢
        exact intermediate_value_Icc hz₁z hcontI ⟨hz₁_neg.le, hpos.le⟩
    obtain ⟨y, hy, hy0⟩ := h0_img
    have hy1 : 1 < y := lt_of_lt_of_le (lt_min hz hz₁_gt1) hy.1
    exact hL_no_other y (lt_trans one_pos hy1) (fun i => by
      have : r i ≤ 1 := by rw [← hr0]; exact hr_anti.antitone (Nat.zero_le _)
      linarith) hy0
  -- Hence L'(1) < 0 (since L(1) = 0, L(z) < 0 for z > 1, and L'(1) ≠ 0)
  have hL'_one_neg : deriv L 1 < 0 := by
    have hle0 : deriv L 1 ≤ 0 := by
      have hhd := (differentiableAt_contactLaplace (r := r) ha lam one_pos).hasDerivAt
      have hslope := (hasDerivAt_iff_tendsto_slope.mp hhd).mono_left
        (nhdsWithin_mono 1 (s := Ioi (1 : ℝ)) fun _ hx => ne_of_gt hx)
      refine le_of_tendsto hslope ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : 1 < z := hz
      rw [slope_def_field, show contactLaplace a r lam 1 = 0 by rw [← hr0]; exact hL_zero _, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (hL_neg_gt1 z hz').le (sub_pos.mpr hz').le
    exact lt_of_le_of_ne hle0 hL'_one_ne
  -- Since L(1) = 0 and L'(1) < 0, L(z) > 0 just below 1; and every interior zero r_i (i ≥ 1)
  -- is an exact double zero (L(r_i) = 0, L'(r_i) = 0, L''(r_i) ≠ 0), so L cannot change sign
  -- across any r_i! Thus L > 0 on (0, 1) \ {r_i} and L''(r_i) > 0 for all i ≥ 1!
  have hL_just_below_1 : ∀ᶠ z in 𝓝[<] (1 : ℝ), 0 < L z := by
    have hhd := (differentiableAt_contactLaplace (r := r) ha lam one_pos).hasDerivAt
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hhd).mono_left
      (nhdsWithin_mono 1 (s := Iio (1 : ℝ)) fun _ hx => ne_of_lt hx)
    filter_upwards [self_mem_nhdsWithin, hslope.eventually (gt_mem_nhds hL'_one_neg)] with z hz hlt
    have hz' : z < 1 := hz
    rw [slope_def_field, show contactLaplace a r lam 1 = 0 by rw [← hr0]; exact hL_zero _, sub_zero] at hlt
    have hsub_neg : z - 1 < 0 := sub_neg.mpr hz'
    have := (div_neg_iff.mp hlt).resolve_right (fun h => not_lt_of_gt hsub_neg h.2)
    exact this.1
  -- Show that near any interior root r_i (i ≥ 1), L has the same sign as L''(r_i) on a punctured
  -- neighborhood (by Taylor / L'Hôpital / second-derivative test)!
  have hL_near_double : ∀ i : Fin m, 0 < i.1 →
      ∀ᶠ z in 𝓝[≠] (r i), 0 < iteratedDeriv 2 L (r i) * L z := by
    intro i hi
    -- L(r_i) = 0, L'(r_i) = 0, L''(r_i) = deriv (deriv L) (r_i) ≠ 0!
    -- For z near r_i (z ≠ r_i), by MVT on L between r_i and z, ∃ c between r_i and z with
    -- L(z) / (z - r_i) = L'(c), and L'(c) / (c - r_i) → L''(r_i) as c → r_i!
    have hd2_eq : deriv (deriv L) (r i) = iteratedDeriv 2 L (r i) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hL'_diff : DifferentiableAt ℝ (deriv L) (r i) := by
      -- Since iteratedDeriv 2 L (r i) ≠ 0, deriv L must be differentiable at r i (otherwise deriv = 0)!
      by_contra hnd
      have h0 : deriv (deriv L) (r i) = 0 := deriv_zero_of_not_differentiableAt hnd
      rw [hd2_eq] at h0
      exact hL''_ne i hi h0
    have hslope' : Tendsto (fun c => (deriv L c) / (c - r i)) (𝓝[≠] (r i))
        (𝓝 (iteratedDeriv 2 L (r i))) := by
      rw [← hd2_eq]
      have hhd := hasDerivAt_iff_tendsto_slope.mp hL'_diff.hasDerivAt
      refine hhd.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with c _
      rw [slope_def_field, show deriv L (r i) = 0 from hL'_zero i hi, sub_zero]
    have hev_c : ∀ᶠ c in 𝓝[≠] (r i), 0 < iteratedDeriv 2 L (r i) * (deriv L c / (c - r i)) :=
      (hslope'.const_mul (iteratedDeriv 2 L (r i))).eventually
        (lt_mem_nhds (mul_self_pos.mpr (hL''_ne i hi)))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_c ⊢
    obtain ⟨ε, hε, hε_prop⟩ := hev_c
    refine ⟨min ε (r i / 2), by have := hr_pos i; positivity, fun z hz hzne => ?_⟩
    have hz_pos : 0 < z := by
      rw [Real.dist_eq, abs_lt] at hz
      have : min ε (r i / 2) ≤ r i / 2 := min_le_right _ _; linarith
    -- MVT between min z (r i) and max z (r i)
    rcases lt_or_gt_of_ne hzne with hlt | hgt
    · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope L hlt
        (hL_cont.mono fun x hx => lt_of_lt_of_le hz_pos hx.1)
        (fun x hx => (differentiableAt_contactLaplace ha lam (lt_trans hz_pos hx.1)).differentiableWithinAt)
      rw [show L (r i) = 0 from hL_zero i, zero_sub] at hce
      have hc_ball : dist c (r i) < ε := by
        rw [Real.dist_eq, abs_lt] at hz ⊢
        have : min ε (r i / 2) ≤ ε := min_le_left _ _
        constructor <;> linarith [hc.1, hc.2]
      have hc_ne : c ≠ r i := hc.2.ne
      have hpos_c := hε_prop hc_ball hc_ne
      have hcr_neg : c - r i < 0 := sub_neg.mpr hc.2
      have hzr_pos : 0 < r i - z := sub_pos.mpr hlt
      -- L(z) = -(r i - z) * deriv L c = (r i - z) * (r i - c) * (deriv L c / (c - r i))
      have hLz_eq : L z = (r i - z) * (r i - c) * (deriv L c / (c - r i)) := by
        have h1 : deriv L c = -L z / (r i - z) := hce
        have h2 : L z = -(r i - z) * deriv L c := by
          have := congrArg (· * (r i - z)) h1
          rw [div_mul_cancel₀ _ hzr_pos.ne'] at this; linarith
        rw [h2]; field_simp [hcr_neg.ne]; ring
      rw [hLz_eq]
      have hfac : 0 < (r i - z) * (r i - c) := mul_pos hzr_pos (sub_pos.mpr hc.2)
      nlinarith
    · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope L hgt
        (hL_cont.mono fun x hx => lt_of_lt_of_le (hr_pos i) hx.1)
        (fun x hx => (differentiableAt_contactLaplace ha lam (lt_trans (hr_pos i) hx.1)).differentiableWithinAt)
      rw [show L (r i) = 0 from hL_zero i, sub_zero] at hce
      have hc_ball : dist c (r i) < ε := by
        rw [Real.dist_eq, abs_lt] at hz ⊢
        have : min ε (r i / 2) ≤ ε := min_le_left _ _
        constructor <;> linarith [hc.1, hc.2]
      have hc_ne : c ≠ r i := hc.1.ne'
      have hpos_c := hε_prop hc_ball hc_ne
      have hcr_pos : 0 < c - r i := sub_pos.mpr hc.1
      have hzr_pos : 0 < z - r i := sub_pos.mpr hgt
      have hLz_eq : L z = (z - r i) * (c - r i) * (deriv L c / (c - r i)) := by
        have h1 : L z = (z - r i) * deriv L c := by
          have := congrArg (· * (z - r i)) hce
          rw [div_mul_cancel₀ _ hzr_pos.ne'] at this; linarith
        rw [h1]; field_simp [hcr_pos.ne']
      rw [hLz_eq]
      have hfac : 0 < (z - r i) * (c - r i) := mul_pos hzr_pos hcr_pos
      nlinarith
  -- Induction downward from r_0 = 1 across the intervals (r_1, r_0), (r_2, r_1), ..., (0, r_{m-1}):
  -- L > 0 on every open interval and L''(r_i) > 0 at every interior root r_i!
  have hinterval_pos : ∀ (k : ℕ) (hk : k < m),
      (∀ z, (if h : k + 1 < m then r ⟨k + 1, h⟩ else 0) < z → z < r ⟨k, hk⟩ → 0 < L z) ∧
      (∀ hk1 : k + 1 < m, 0 < iteratedDeriv 2 L (r ⟨k + 1, hk1⟩)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      -- On (r_1, 1), L > 0 just below 1 and has no zeros in (r_1, 1), so L > 0 on (r_1, 1)!
      have hlt_r1 : r ⟨1, by omega⟩ < 1 := by rw [← hr0]; exact hr_anti (by simp [Fin.lt_def])
      have hI0 : ∀ z, r ⟨1, by omega⟩ < z → z < 1 → 0 < L z := by
        -- Pick z₀ ∈ (r_1, 1) with L z₀ > 0 from hL_just_below_1
        have hnear : ∀ᶠ z in 𝓝[<] (1 : ℝ), r ⟨1, by omega⟩ < z ∧ z < 1 ∧ 0 < L z :=
          ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hlt_r1)).and
            (Filter.Eventually.and self_mem_nhdsWithin hL_just_below_1)
        obtain ⟨z₀, hz₀_gt, hz₀_lt, hz₀_pos⟩ := hnear.exists
        intro z hz_gt hz_lt
        by_contra hle; push Not at hle
        have hne : L z ≠ 0 := hL_no_other z (lt_trans (hr_pos _) hz_gt) fun i => by
          rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
          · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this, hr0]; linarith
          · have : r i ≤ r ⟨1, by omega⟩ := hr_anti.antitone (by simp [Fin.le_def]; omega)
            linarith
        have hneg : L z < 0 := lt_of_le_of_ne hle hne
        have hcontI : ContinuousOn L (Icc (min z z₀) (max z z₀)) :=
          hL_cont.mono fun x hx => lt_of_lt_of_le (lt_trans (hr_pos _) (lt_min hz_gt hz₀_gt)) hx.1
        have h0_img : (0 : ℝ) ∈ L '' Icc (min z z₀) (max z z₀) := by
          rcases le_total z z₀ with hzz₀ | hz₀z
          · rw [min_eq_left hzz₀, max_eq_right hzz₀] at hcontI ⊢
            exact intermediate_value_Icc hzz₀ hcontI ⟨hneg.le, hz₀_pos.le⟩
          · rw [min_eq_right hz₀z, max_eq_left hz₀z] at hcontI ⊢
            exact intermediate_value_Icc' hz₀z hcontI ⟨hneg.le, hz₀_pos.le⟩
        obtain ⟨y, hy, hy0⟩ := h0_img
        have hy_gt : r ⟨1, by omega⟩ < y := lt_of_lt_of_le (lt_min hz_gt hz₀_gt) hy.1
        have hy_lt : y < 1 := lt_of_le_of_lt hy.2 (max_lt hz_lt hz₀_lt)
        exact hL_no_other y (lt_trans (hr_pos _) hy_gt) (fun i => by
          rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
          · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this, hr0]; linarith
          · have : r i ≤ r ⟨1, by omega⟩ := hr_anti.antitone (by simp [Fin.le_def]; omega)
            linarith) hy0
      refine ⟨fun z hz1 hz2 => ?_, fun hk1 => ?_⟩
      · simp only [show (0 : ℕ) + 1 < m by omega, ↓reduceDIte] at hz1
        rw [hr0] at hz2; exact hI0 z hz1 hz2
      · -- Since L > 0 on (r_1, 1) and L''(r_1) * L(z) > 0 near r_1, L''(r_1) > 0!
        have hnear : ∀ᶠ z in 𝓝[>] (r ⟨1, hk1⟩), 0 < iteratedDeriv 2 L (r ⟨1, hk1⟩) * L z :=
          (hL_near_double ⟨1, hk1⟩ one_pos).filter_mono
            (nhdsWithin_mono _ fun _ hx => ne_of_gt hx)
        have hnear' := hnear.and ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hlt_r1))
        obtain ⟨z, ⟨hprod, hz_lt1⟩, hz_gt⟩ := (hnear'.and self_mem_nhdsWithin).exists
        have hLz_pos := hI0 z hz_gt hz_lt1
        exact (mul_pos_iff.mp hprod).resolve_right (fun h => not_lt_of_gt hLz_pos h.2) |>.1
    | succ k ih =>
      intro hk
      obtain ⟨_, hd2_k⟩ := ih (by omega)
      have hd2_pos : 0 < iteratedDeriv 2 L (r ⟨k + 1, hk⟩) := hd2_k hk
      -- Near r_{k+1} on the left, L(z) > 0!
      have hbelow : (if h : k + 2 < m then r ⟨k + 2, h⟩ else 0) < r ⟨k + 1, hk⟩ := by
        split_ifs with h
        · exact hr_anti (by simp [Fin.lt_def])
        · exact hr_pos _
      have hI : ∀ z, (if h : k + 2 < m then r ⟨k + 2, h⟩ else 0) < z → z < r ⟨k + 1, hk⟩ → 0 < L z := by
        have hnear_prod : ∀ᶠ z in 𝓝[<] (r ⟨k + 1, hk⟩), 0 < iteratedDeriv 2 L (r ⟨k + 1, hk⟩) * L z :=
          (hL_near_double ⟨k + 1, hk⟩ (Nat.succ_pos k)).filter_mono
            (nhdsWithin_mono _ fun _ hx => ne_of_lt hx)
        have hnear := (hnear_prod.and self_mem_nhdsWithin).and
          ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hbelow))
        obtain ⟨z₀, ⟨hprod, hz₀_lt⟩, hz₀_gt⟩ := hnear.exists
        have hz₀_pos : 0 < L z₀ :=
          (mul_pos_iff.mp hprod).resolve_right (fun h => not_lt_of_gt hd2_pos h.1) |>.2
        intro z hz_gt hz_lt
        have hlo_nn : 0 ≤ if h : k + 2 < m then r ⟨k + 2, h⟩ else 0 := by
          split_ifs with h
          · exact (hr_pos _).le
          · exact le_rfl
        have hno_r : ∀ y, (if h : k + 2 < m then r ⟨k + 2, h⟩ else 0) < y → y < r ⟨k + 1, hk⟩ →
            ∀ i, y ≠ r i := by
          intro y hy1 hy2 i
          by_cases hik : i.1 ≤ k + 1
          · have : r ⟨k + 1, hk⟩ ≤ r i := hr_anti.antitone (by simp [Fin.le_def]; exact hik)
            linarith
          · have hlt2 : k + 2 < m := by have := i.2; omega
            simp only [hlt2, ↓reduceDIte] at hy1
            have : r i ≤ r ⟨k + 2, hlt2⟩ := hr_anti.antitone (by simp [Fin.le_def]; omega)
            linarith
        by_contra hle; push Not at hle
        have hne : L z ≠ 0 := hL_no_other z (lt_of_le_of_lt hlo_nn hz_gt) (hno_r z hz_gt hz_lt)
        have hneg : L z < 0 := lt_of_le_of_ne hle hne
        have hcontI : ContinuousOn L (Icc (min z z₀) (max z z₀)) :=
          hL_cont.mono fun x hx => lt_of_le_of_lt hlo_nn (lt_of_lt_of_le (lt_min hz_gt hz₀_gt) hx.1)
        have h0_img : (0 : ℝ) ∈ L '' Icc (min z z₀) (max z z₀) := by
          rcases le_total z z₀ with hzz₀ | hz₀z
          · rw [min_eq_left hzz₀, max_eq_right hzz₀] at hcontI ⊢
            exact intermediate_value_Icc hzz₀ hcontI ⟨hneg.le, hz₀_pos.le⟩
          · rw [min_eq_right hz₀z, max_eq_left hz₀z] at hcontI ⊢
            exact intermediate_value_Icc' hz₀z hcontI ⟨hneg.le, hz₀_pos.le⟩
        obtain ⟨y, hy, hy0⟩ := h0_img
        have hy1 : (if h : k + 2 < m then r ⟨k + 2, h⟩ else 0) < y :=
          lt_of_lt_of_le (lt_min hz_gt hz₀_gt) hy.1
        have hy2 : y < r ⟨k + 1, hk⟩ := lt_of_le_of_lt hy.2 (max_lt hz_lt hz₀_lt)
        exact hL_no_other y (lt_of_le_of_lt hlo_nn hy1) (hno_r y hy1 hy2) hy0
      refine ⟨hI, fun hk1 => ?_⟩
      have hnear : ∀ᶠ z in 𝓝[>] (r ⟨k + 2, hk1⟩), 0 < iteratedDeriv 2 L (r ⟨k + 2, hk1⟩) * L z :=
        (hL_near_double ⟨k + 2, hk1⟩ (Nat.succ_pos _)).filter_mono
          (nhdsWithin_mono _ fun _ hx => ne_of_gt hx)
      have hlt_adj : r ⟨k + 2, hk1⟩ < r ⟨k + 1, hk⟩ := hr_anti (by simp [Fin.lt_def])
      have hnear' := (hnear.and self_mem_nhdsWithin).and
        ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hlt_adj))
      obtain ⟨z, ⟨hprod, hz_gt⟩, hz_lt⟩ := hnear'.exists
      have hLz_pos := hI z (by simpa [hk1] using hz_gt) hz_lt
      exact (mul_pos_iff.mp hprod).resolve_right (fun h => not_lt_of_gt hLz_pos h.2) |>.1
  -- Assemble all 6 conclusions!
  refine ⟨hrm2_gt, hL_zeros, hL'_one_neg, ?_, ?_, hL_neg_gt1⟩
  · intro i hi
    have hprev := (hinterval_pos (i.1 - 1) (by omega)).2 (by have := i.2; omega)
    convert hprev using 2
    congr 1; exact Fin.ext (by dsimp; omega)
  · intro z hz hne
    -- Find the unique k < m such that r_{k+1} < z < r_k (with r_m = 0)
    -- Specifically, let k = #{i | z < r i} - 1! Since z < 1 = r 0, this set is nonempty.
    let S := Finset.univ.filter fun i : Fin m => z < r i
    have h0S : (⟨0, by omega⟩ : Fin m) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hr0]; exact hz.2
    obtain ⟨imax, himaxS, himax_ge⟩ := S.exists_max_image id ⟨_, h0S⟩
    have hz_lt : z < r imax := (Finset.mem_filter.mp himaxS).2
    have hz_gt : (if h : imax.1 + 1 < m then r ⟨imax.1 + 1, h⟩ else 0) < z := by
      split_ifs with h
      · have hnot : (⟨imax.1 + 1, h⟩ : Fin m) ∉ S := fun hmem => by
          have := himax_ge _ hmem; simp only [id_eq, Fin.le_def] at this; omega
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact lt_of_le_of_ne hnot (hne _).symm
      · exact hz.1
    exact (hinterval_pos imax.1 imax.2).1 z hz_gt hz_lt

/-- **Theorem 1 (Global Optimality Sufficiency):**
If `ContactTest hm a r lam` holds, then recovering `M = ∑ a_i / r_i`, `p_i = a_i / (M r_i)`,
`B = ∑ p_i / r_i`, `J = log M - h` yields a valid `FiniteRateInput m` achieving the global
Lagrangian maximum `I(ν) - λ 𝔼_ν[1/r] ≤ J` over all finite discrete input laws `ν`, with
equality at `μ`. -/
theorem contact_sufficiency_global_opt {m : ℕ} (hm : 2 ≤ m) {a r : Fin m → ℝ} {lam : ℝ}
    (ha : ∀ i, 0 < a i) (hr_anti : StrictAnti r) (hr0 : r ⟨0, by omega⟩ = 1)
    (hr_pos : ∀ i, 0 < r i)
    (hct : ContactTest hm a r lam) :
    let M := ∑ i, a i / r i
    let J := Real.log M - rayleighH
    ∃ μ : FiniteRateInput m,
      (∀ i, μ.r i = r i) ∧
      (∀ i, μ.p i = a i / (M * r i)) ∧
      finiteMutualInfo μ - lam * finiteMeanPower μ = J ∧
      (∀ (n : ℕ) [NeZero n] (ν : FiniteRateInput n),
        finiteMutualInfo ν - lam * finiteMeanPower ν ≤ J) := by
  haveI : NeZero m := ⟨by omega⟩
  intro M J
  have hM_pos : 0 < M := Finset.sum_pos (fun i _ => div_pos (ha i) (hr_pos i)) Finset.univ_nonempty
  have hr_le1 : ∀ i, r i ≤ 1 := fun i => by rw [← hr0]; exact hr_anti.antitone (Nat.zero_le _)
  let μ : FiniteRateInput m :=
    { p := fun i => a i / (M * r i)
      r := r
      hp_pos := fun i => div_pos (ha i) (mul_pos hM_pos (hr_pos i))
      hp_sum := by
        have : ∑ i, a i / (M * r i) = (∑ i, a i / r i) / M := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by field_simp [hM_pos.ne', (hr_pos i).ne']
        rw [this, div_self hM_pos.ne']
      hr_pos := hr_pos
      hr_le_one := hr_le1 }
  have hsat := contact_saturation hm ha hr_anti hr0 hr_pos hct
  -- Note: exp(h + J) = M, and M * (μ.p i * μ.r i) = a i
  have hexp_M : Real.exp (rayleighH + J) = M := by
    dsimp [J]; rw [add_sub_cancel, Real.exp_log hM_pos]
  have ha_eq : (fun i => Real.exp (rayleighH + J) * (μ.p i * μ.r i)) = a := by
    ext i; rw [hexp_M]; dsimp [μ]; field_simp [hM_pos.ne', (hr_pos i).ne']
  -- By Proposition 1 Part 3 (kkt_laplace_identity), for every z ∈ (0, 1], D(p_z ‖ f_μ) ≤ J + λ/z,
  -- with equality at every r_i!
  have hkkt_le : ∀ z ∈ Ioc (0 : ℝ) 1, klExpToPdf z (finiteOutputPdf μ) ≤ J + lam / z := by
    intro z hz
    have hid := (kkt_laplace_identity μ J lam hz.1).1
    rw [ha_eq] at hid
    have hL_nn : 0 ≤ contactLaplace a r lam z := by
      by_cases hmem : ∃ i, z = r i
      · obtain ⟨i, rfl⟩ := hmem; rw [hct.1 i]
      · push Not at hmem
        have hz_lt1 : z < 1 := lt_of_le_of_ne hz.2 (by rw [← hr0]; exact hmem _)
        exact (hsat.2.2.2.2.1 z ⟨hz.1, hz_lt1⟩ hmem).le
    have hmul_nn : 0 ≤ z * contactLaplace a r lam z := mul_nonneg hz.1.le hL_nn
    linarith
  have hkkt_eq : ∀ i : Fin m, klExpToPdf (r i) (finiteOutputPdf μ) = J + lam / r i := by
    intro i
    have hid := (kkt_laplace_identity μ J lam (hr_pos i)).1
    rw [ha_eq, hct.1 i, mul_zero] at hid
    linarith
  refine ⟨μ, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · -- Equality at μ
    unfold finiteMutualInfo finiteMeanPower
    simp only [μ]
    calc (∑ i, a i / (M * r i) * klExpToPdf (r i) (finiteOutputPdf μ)) -
          lam * ∑ i, a i / (M * r i) / r i
        = ∑ i, a i / (M * r i) * (J + lam / r i) - ∑ i, lam * (a i / (M * r i) / r i) := by
          rw [Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun i _ => by rw [hkkt_eq i]
      _ = ∑ i, a i / (M * r i) * J := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = J := by rw [← Finset.sum_mul, μ.hp_sum, one_mul]
  · -- Upper bound for every competitor ν : FiniteRateInput n:
    -- I(ν) - λ E_ν[1/r] = ∑ ν.p j * D(p_{ν.r j} ‖ f_μ) - D(f_ν ‖ f_μ) - λ E_ν[1/r] ≤ J!
    intro n _ ν
    -- Directly prove: I(ν) ≤ ∑ j, ν.p j * klExpToPdf (ν.r j) (finiteOutputPdf μ)
    -- (since difference is -D(f_ν ‖ f_μ) = ∫ f_ν log(f_μ / f_ν) ≤ ∫ (f_μ - f_ν) = 0!)
    have hmi_le : finiteMutualInfo ν ≤ ∑ j, ν.p j * klExpToPdf (ν.r j) (finiteOutputPdf μ) := by
      have hgibbs : ∫ t in Ioi (0 : ℝ), finiteOutputPdf ν t *
          Real.log (finiteOutputPdf μ t / finiteOutputPdf ν t) ≤ 0 := by
        have hle : ∀ t ∈ Ioi (0 : ℝ),
            finiteOutputPdf ν t * Real.log (finiteOutputPdf μ t / finiteOutputPdf ν t) ≤
              finiteOutputPdf μ t - finiteOutputPdf ν t := fun t _ => by
          have h1 := Real.log_le_sub_one_of_pos (div_pos (finiteOutputPdf_pos μ t) (finiteOutputPdf_pos ν t))
          have h2 := mul_le_mul_of_nonneg_left h1 (finiteOutputPdf_pos ν t).le
          calc finiteOutputPdf ν t * Real.log (finiteOutputPdf μ t / finiteOutputPdf ν t)
              ≤ finiteOutputPdf ν t * (finiteOutputPdf μ t / finiteOutputPdf ν t - 1) := h2
            _ = finiteOutputPdf μ t - finiteOutputPdf ν t := by field_simp [(finiteOutputPdf_pos ν t).ne']
        have hf_int : ∀ (k : ℕ) (η : FiniteRateInput k), IntegrableOn (finiteOutputPdf η) (Ioi (0 : ℝ)) :=
          fun _ η => by
            unfold finiteOutputPdf
            exact integrable_finsetSum _ fun i _ => by
              have : (fun t => η.p i * expChannelPdf (η.r i) t) =
                  fun t => (η.p i * η.r i) * Real.exp (-η.r i * t) := by ext t; unfold expChannelPdf; ring
              rw [this]; exact (integrable_exp_rate (η.hr_pos i)).const_mul _
        have hf_one : ∀ (k : ℕ) (η : FiniteRateInput k), ∫ t in Ioi (0 : ℝ), finiteOutputPdf η t = 1 :=
          fun _ η => by
            unfold finiteOutputPdf
            rw [integral_finsetSum _ fun i _ => by
              have : (fun t => η.p i * expChannelPdf (η.r i) t) =
                  fun t => (η.p i * η.r i) * Real.exp (-η.r i * t) := by ext t; unfold expChannelPdf; ring
              rw [this]; exact (integrable_exp_rate (η.hr_pos i)).const_mul _]
            calc ∑ i, ∫ t in Ioi (0 : ℝ), η.p i * expChannelPdf (η.r i) t
                = ∑ i, η.p i * 1 := Finset.sum_congr rfl fun i _ => by
                    rw [integral_const_mul, integral_expChannelPdf (η.hr_pos i)]
              _ = 1 := by simp [η.hp_sum]
        have hlog_int : IntegrableOn (fun t => finiteOutputPdf ν t *
            Real.log (finiteOutputPdf μ t / finiteOutputPdf ν t)) (Ioi (0 : ℝ)) := by
          have heq : (fun t => finiteOutputPdf ν t * Real.log (finiteOutputPdf μ t / finiteOutputPdf ν t)) =
              fun t => ∑ j, ν.p j * (expChannelPdf (ν.r j) t * Real.log (finiteOutputPdf μ t) -
                expChannelPdf (ν.r j) t * Real.log (finiteOutputPdf ν t)) := by
            ext t
            rw [Real.log_div (finiteOutputPdf_pos μ t).ne' (finiteOutputPdf_pos ν t).ne']
            conv_lhs => arg 1; unfold finiteOutputPdf
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [heq]
          exact integrable_finsetSum _ fun j _ =>
            ((integrable_expChannelPdf_mul_log_finiteOutputPdf μ (ν.hr_pos j)).sub
              (integrable_expChannelPdf_mul_log_finiteOutputPdf ν (ν.hr_pos j))).const_mul _
        have hint := setIntegral_mono_on hlog_int ((hf_int m μ).sub (hf_int n ν)) measurableSet_Ioi hle
        have hsub : ∫ t in Ioi (0 : ℝ), (finiteOutputPdf μ - finiteOutputPdf ν) t = 0 := by
          change ∫ t in Ioi (0 : ℝ), (finiteOutputPdf μ t - finiteOutputPdf ν t) = 0
          rw [integral_sub (hf_int m μ) (hf_int n ν), hf_one m μ, hf_one n ν, sub_self]
        exact hint.trans_eq hsub
      -- Expand hgibbs = finiteMutualInfo ν - ∑ j, ν.p j * klExpToPdf (ν.r j) (finiteOutputPdf μ)
      have hexp_diff : ∫ t in Ioi (0 : ℝ), finiteOutputPdf ν t *
          Real.log (finiteOutputPdf μ t / finiteOutputPdf ν t) =
          finiteMutualInfo ν - ∑ j, ν.p j * klExpToPdf (ν.r j) (finiteOutputPdf μ) := by
        have hterm : ∀ j, klExpToPdf (ν.r j) (finiteOutputPdf ν) - klExpToPdf (ν.r j) (finiteOutputPdf μ) =
            ∫ t in Ioi (0 : ℝ), expChannelPdf (ν.r j) t *
              Real.log (finiteOutputPdf μ t / finiteOutputPdf ν t) := by
          intro j
          have hkl_int : ∀ (k : ℕ) [NeZero k] (η : FiniteRateInput k),
              IntegrableOn (fun t => expChannelPdf (ν.r j) t *
                Real.log (expChannelPdf (ν.r j) t / finiteOutputPdf η t)) (Ioi (0 : ℝ)) := by
            intro k _ η
            have heq : (fun t => expChannelPdf (ν.r j) t *
                  Real.log (expChannelPdf (ν.r j) t / finiteOutputPdf η t)) =
                fun t => (Real.log (ν.r j) * expChannelPdf (ν.r j) t -
                  ν.r j * (expChannelPdf (ν.r j) t * t)) -
                  expChannelPdf (ν.r j) t * Real.log (finiteOutputPdf η t) := by
              ext t
              have hp : 0 < expChannelPdf (ν.r j) t := mul_pos (ν.hr_pos j) (Real.exp_pos _)
              rw [Real.log_div hp.ne' (finiteOutputPdf_pos η t).ne']
              conv_lhs => arg 2; arg 1; unfold expChannelPdf
              rw [Real.log_mul (ν.hr_pos j).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
            rw [heq]
            have h1 : IntegrableOn (fun t => Real.log (ν.r j) * expChannelPdf (ν.r j) t) (Ioi (0 : ℝ)) := by
              have : (fun t => Real.log (ν.r j) * expChannelPdf (ν.r j) t) =
                  fun t => (Real.log (ν.r j) * ν.r j) * Real.exp (-ν.r j * t) := by ext t; unfold expChannelPdf; ring
              rw [this]; exact (integrable_exp_rate (ν.hr_pos j)).const_mul _
            have h2 : IntegrableOn (fun t => ν.r j * (expChannelPdf (ν.r j) t * t)) (Ioi (0 : ℝ)) := by
              have : (fun t => ν.r j * (expChannelPdf (ν.r j) t * t)) =
                  fun t => (ν.r j * ν.r j) * (Real.exp (-ν.r j * t) * t) := by ext t; unfold expChannelPdf; ring
              rw [this]; exact (integrable_time_exp_rate (ν.hr_pos j)).const_mul _
            exact (h1.sub h2).sub (integrable_expChannelPdf_mul_log_finiteOutputPdf η (ν.hr_pos j))
          unfold klExpToPdf
          rw [← integral_sub (hkl_int n ν) (hkl_int m μ)]
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
          have hp : 0 < expChannelPdf (ν.r j) t := mul_pos (ν.hr_pos j) (Real.exp_pos (-ν.r j * t))
          have hfν := finiteOutputPdf_pos ν t
          have hfμ := finiteOutputPdf_pos μ t
          rw [Real.log_div hp.ne' hfν.ne', Real.log_div hp.ne' hfμ.ne', Real.log_div hfμ.ne' hfν.ne']
          ring
        have heq_f : (fun t => finiteOutputPdf ν t * Real.log (finiteOutputPdf μ t / finiteOutputPdf ν t)) =
            fun t => ∑ j, ν.p j * (expChannelPdf (ν.r j) t *
              Real.log (finiteOutputPdf μ t / finiteOutputPdf ν t)) := by
          ext t; conv_lhs => arg 1; unfold finiteOutputPdf
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
        have hterm_int : ∀ j, IntegrableOn (fun t => ν.p j * (expChannelPdf (ν.r j) t *
            Real.log (finiteOutputPdf μ t / finiteOutputPdf ν t))) (Ioi (0 : ℝ)) := fun j => by
          have : (fun t => ν.p j * (expChannelPdf (ν.r j) t *
                Real.log (finiteOutputPdf μ t / finiteOutputPdf ν t))) =
              fun t => ν.p j * (expChannelPdf (ν.r j) t * Real.log (finiteOutputPdf μ t) -
                expChannelPdf (ν.r j) t * Real.log (finiteOutputPdf ν t)) := by
            ext t; rw [Real.log_div (finiteOutputPdf_pos μ t).ne' (finiteOutputPdf_pos ν t).ne']; ring
          rw [this]
          exact ((integrable_expChannelPdf_mul_log_finiteOutputPdf μ (ν.hr_pos j)).sub
            (integrable_expChannelPdf_mul_log_finiteOutputPdf ν (ν.hr_pos j))).const_mul _
        rw [heq_f, integral_finsetSum _ fun j _ => hterm_int j]
        unfold finiteMutualInfo
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul, ← hterm j]; ring
      linarith
    have hsum_le : ∑ j, ν.p j * klExpToPdf (ν.r j) (finiteOutputPdf μ) ≤
        J + lam * finiteMeanPower ν := by
      calc ∑ j, ν.p j * klExpToPdf (ν.r j) (finiteOutputPdf μ)
          ≤ ∑ j, ν.p j * (J + lam / ν.r j) := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hkkt_le (ν.r j) ⟨ν.hr_pos j, ν.hr_le_one j⟩) (ν.hp_pos j).le
        _ = (∑ j, ν.p j) * J + lam * ∑ j, ν.p j / ν.r j := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun j _ => by ring
        _ = J + lam * finiteMeanPower ν := by rw [ν.hp_sum, one_mul]; rfl
    linarith

end InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity

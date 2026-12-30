import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.ContactSaturation
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Lemma 2 and Theorem 2: Invertibility of the Contact Jacobian and Crossing-Direction Inequality

Formalizes:
- Lemma 2 (`contact_jacobian_injective`, `contact_jacobian_bijective`):
  At any ordered positive exponential mixture satisfying `ContactTest`, the $(2m-1)\times(2m-1)$
  contact Jacobian with respect to $(a_1, \dots, a_m, r_2, \dots, r_m)$ is injective and hence
  invertible (bijective).
- Theorem 2 (`crossing_direction_lt_one`):
  At any boundary point $r_m = \lambda$ of a smooth local continuation $(a^{\mathrm{cont}}(\lambda),
  r^{\mathrm{cont}}(\lambda))$ of the $2m-1$ contact equalities, the slowest rate crosses with
  strictly sub-unit slope $v_m = dr_m^{\mathrm{cont}}/d\lambda < 1$.
-/

open Filter MeasureTheory Set Polynomial
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity

/-! ### Lemma 2: Invertibility of the Contact Jacobian -/

/-- The tangent exponential polynomial `N₀(t) = ∑ i, (ȧ_i - a_i ṙ_i t) e^{-r_i t}` in Lemma 2. -/
noncomputable def contactTangentExpPoly {m : ℕ} (a r adot rdot : Fin m → ℝ) (t : ℝ) : ℝ :=
  expPoly (fun i => Polynomial.C (adot i) - Polynomial.C (a i * rdot i) * Polynomial.X) r t

/-- The tangent Laplace transform `Z₀(z) = ∫₀^∞ e^{-z t} (N₀(t) / F(t)) dt` in Lemma 2. -/
noncomputable def contactTangentLaplace {m : ℕ} (a r adot rdot : Fin m → ℝ) (z : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-z * t) * (contactTangentExpPoly a r adot rdot t / exponentialMixture a r t)

lemma contactTangent_ratio_bound {m : ℕ} [NeZero m] {a r : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (adot rdot : Fin m → ℝ) :
    ∃ C > 0, ∀ t ≥ 0,
      |contactTangentExpPoly a r adot rdot t / exponentialMixture a r t| ≤ C * (1 + t) := by
  refine ⟨(∑ i : Fin m, (|adot i| / a i + |rdot i|)) + 1, ?_, fun t ht => ?_⟩
  · have hnn : 0 ≤ ∑ i : Fin m, (|adot i| / a i + |rdot i|) :=
      Finset.sum_nonneg fun i _ => add_nonneg (div_nonneg (abs_nonneg _) (ha i).le) (abs_nonneg _)
    linarith
  · have hF_pos : 0 < exponentialMixture a r t := exponentialMixture_pos ha t
    rw [abs_div, abs_of_pos hF_pos, div_le_iff₀ hF_pos]
    have hN_eq : contactTangentExpPoly a r adot rdot t =
        ∑ i : Fin m, (adot i - a i * rdot i * t) * Real.exp (-r i * t) := by
      unfold contactTangentExpPoly expPoly
      refine Finset.sum_congr rfl fun i _ => by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [hN_eq]
    have hstep1 : |∑ i : Fin m, (adot i - a i * rdot i * t) * Real.exp (-r i * t)| ≤
        ∑ i : Fin m, |(adot i - a i * rdot i * t) * Real.exp (-r i * t)| :=
      Finset.abs_sum_le_sum_abs _ _
    have hstep2 : ∑ i : Fin m, |(adot i - a i * rdot i * t) * Real.exp (-r i * t)| ≤
        ∑ i : Fin m, ((∑ k : Fin m, (|adot k| / a k + |rdot k|)) + 1) * (1 + t) *
          (a i * Real.exp (-r i * t)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |adot i - a i * rdot i * t| ≤ |adot i| + a i * |rdot i| * t := by
        have hsub := abs_sub (adot i) (a i * rdot i * t)
        rw [abs_mul, abs_mul, abs_of_pos (ha i), abs_of_nonneg ht] at hsub
        exact hsub
      have h2 : |adot i| + a i * |rdot i| * t ≤ (|adot i| / a i + |rdot i|) * (1 + t) * a i := by
        have ha_ne : a i ≠ 0 := (ha i).ne'
        have heq : (|adot i| / a i + |rdot i|) * (1 + t) * a i =
            |adot i| * (1 + t) + a i * |rdot i| * (1 + t) := by
          rw [add_mul, add_mul, mul_right_comm (|adot i| / a i) (1 + t) (a i),
            div_mul_cancel₀ _ ha_ne]
          ring
        rw [heq]
        have hnn1 : 0 ≤ |adot i| * t := mul_nonneg (abs_nonneg _) ht
        have hnn2 : 0 ≤ a i * |rdot i| := mul_nonneg (ha i).le (abs_nonneg _)
        linarith
      have hle : |adot i| / a i + |rdot i| ≤ (∑ k : Fin m, (|adot k| / a k + |rdot k|)) + 1 := by
        have hsingle : |adot i| / a i + |rdot i| ≤ ∑ k : Fin m, (|adot k| / a k + |rdot k|) :=
          Finset.single_le_sum (f := fun k => |adot k| / a k + |rdot k|)
            (fun k _ => add_nonneg (div_nonneg (abs_nonneg _) (ha k).le) (abs_nonneg _)) (Finset.mem_univ i)
        linarith
      have h3 : (|adot i| / a i + |rdot i|) * (1 + t) * a i ≤
          ((∑ k : Fin m, (|adot k| / a k + |rdot k|)) + 1) * (1 + t) * a i := by
        have hnn : 0 ≤ (1 + t) * a i := mul_nonneg (by linarith) (ha i).le
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right hle hnn
      have h4 := mul_le_mul_of_nonneg_right (h1.trans (h2.trans h3)) (Real.exp_nonneg (-r i * t))
      simpa only [mul_assoc] using h4
    have hstep3 : ∑ i : Fin m, ((∑ k : Fin m, (|adot k| / a k + |rdot k|)) + 1) * (1 + t) *
        (a i * Real.exp (-r i * t)) =
        ((∑ k : Fin m, (|adot k| / a k + |rdot k|)) + 1) * (1 + t) * exponentialMixture a r t := by
      unfold exponentialMixture
      rw [Finset.mul_sum]
    exact (hstep1.trans hstep2).trans_eq hstep3

lemma integrable_contactTangent {m : ℕ} [NeZero m] {a r : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (adot rdot : Fin m → ℝ) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t => Real.exp (-z * t) *
      (contactTangentExpPoly a r adot rdot t / exponentialMixture a r t)) (Ioi (0 : ℝ)) := by
  obtain ⟨C, _, hC⟩ := contactTangent_ratio_bound (r := r) ha adot rdot
  have hmeas : Measurable (fun t => Real.exp (-z * t) *
      (contactTangentExpPoly a r adot rdot t / exponentialMixture a r t)) := by
    have h1 : Continuous (fun t => Real.exp (-z * t)) := Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have h2 : Continuous (contactTangentExpPoly a r adot rdot) := (contDiff_expPoly _ _).continuous
    have h3 : Continuous (exponentialMixture a r) := by unfold exponentialMixture; fun_prop
    exact (h1.mul (h2.div h3 fun t => (exponentialMixture_pos ha t).ne')).measurable
  have hdom : IntegrableOn (fun t => C * Real.exp (-z * t) + C * (Real.exp (-z * t) * t)) (Ioi (0 : ℝ)) :=
    ((integrable_exp_rate hz).const_mul C).add ((integrable_time_exp_rate hz).const_mul C)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
  calc Real.exp (-z * t) * |contactTangentExpPoly a r adot rdot t / exponentialMixture a r t|
      ≤ Real.exp (-z * t) * (C * (1 + t)) := mul_le_mul_of_nonneg_left (hC t ht.le) (Real.exp_nonneg _)
    _ = C * Real.exp (-z * t) + C * (Real.exp (-z * t) * t) := by ring

/-- **Lemma 2 (Invertibility of the Contact Jacobian):**
At any ordered positive exponential mixture satisfying `ContactTest hm a r lam`,
any tangent vector `(adot, rdot)` with `rdot 0 = 0` in the kernel of the contact Jacobian
(`Z₀(r_i) = 0` for all `i` and `Z₀'(r_i) + L''(r_i) * rdot_i = 0` for `i ≥ 1`) must be zero:
`adot = 0` and `rdot = 0`. -/
theorem contact_jacobian_injective {m : ℕ} (hm : 2 ≤ m) {a r : Fin m → ℝ} {lam : ℝ}
    (ha : ∀ i, 0 < a i) (hr_anti : StrictAnti r) (hr0 : r ⟨0, by omega⟩ = 1)
    (hr_pos : ∀ i, 0 < r i)
    (hct : ContactTest hm a r lam)
    (adot rdot : Fin m → ℝ)
    (hrdot0 : rdot ⟨0, by omega⟩ = 0)
    (hker_val : ∀ i : Fin m, contactTangentLaplace a r adot rdot (r i) = 0)
    (hker_der : ∀ i : Fin m, 0 < i.1 →
      deriv (contactTangentLaplace a r adot rdot) (r i) +
        iteratedDeriv 2 (contactLaplace a r lam) (r i) * rdot i = 0) :
    (∀ i, adot i = 0) ∧ (∀ i, rdot i = 0) := by
  haveI : NeZero m := ⟨by omega⟩
  have hsat := contact_saturation hm ha hr_anti hr0 hr_pos hct
  have hL''_pos : ∀ i : Fin m, 0 < i.1 → 0 < iteratedDeriv 2 (contactLaplace a r lam) (r i) :=
    hsat.2.2.2.1
  let N₀ := contactTangentExpPoly a r adot rdot
  let F := exponentialMixture a r
  let Z₀ := contactTangentLaplace a r adot rdot
  -- Z₀'(z) = -∫₀^∞ t e^{-z t} N₀(t)/F(t) dt by iteratedDeriv_laplace
  have hZ₀_deriv : ∀ z > 0, deriv Z₀ z =
      -(∫ t in Ioi (0 : ℝ), t * Real.exp (-z * t) * (N₀ t / F t)) := by
    intro z hz
    have h := iteratedDeriv_laplace (V := fun t => N₀ t / F t)
      (fun w hw => integrable_contactTangent ha adot rdot hw) 1 hz
    simp only [iteratedDeriv_one, pow_one, neg_one_mul] at h
    exact h
  -- Energy identity: ∫₀^∞ N₀(t)² / F(t) dt = ∑ i, (adot i * Z₀(r i) + a i * rdot i * Z₀'(r i))
  -- = -∑_{i ≥ 1} a i * L''(r i) * rdot i ^ 2 ≤ 0
  have hpiece_int : ∀ i : Fin m,
      IntegrableOn (fun t => (adot i - a i * rdot i * t) * Real.exp (-r i * t) * (N₀ t / F t))
        (Ioi (0 : ℝ)) := by
    intro i
    have h1 := (integrable_contactTangent (r := r) ha adot rdot (hr_pos i)).const_mul (adot i)
    -- t e^{-r_i t} N₀(t)/F(t) is integrable since |N₀/F| ≤ C(1 + t)
    have h2 : IntegrableOn (fun t => (a i * rdot i) * (t * Real.exp (-r i * t) * (N₀ t / F t))) (Ioi (0 : ℝ)) := by
      obtain ⟨C, _, hC⟩ := contactTangent_ratio_bound (r := r) ha adot rdot
      have hmeas : Measurable (fun t => t * Real.exp (-r i * t) * (N₀ t / F t)) := by
        have h1 : Continuous (fun t => t * Real.exp (-r i * t)) :=
          continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
        have h2 : Continuous N₀ := (contDiff_expPoly _ _).continuous
        have h3 : Continuous F := by unfold F exponentialMixture; fun_prop
        exact (h1.mul (h2.div h3 fun t => (exponentialMixture_pos ha t).ne')).measurable
      have hdom : IntegrableOn (fun t => C * (Real.exp (-r i * t) * t) +
          C * (t ^ 2 * Real.exp (-r i * t))) (Ioi (0 : ℝ)) :=
        ((integrable_time_exp_rate (hr_pos i)).const_mul C).add
          ((integrable_pow_mul_exp_rate 2 (hr_pos i)).const_mul C)
      have ht_int : IntegrableOn (fun t => t * Real.exp (-r i * t) * (N₀ t / F t)) (Ioi (0 : ℝ)) := by
        refine hdom.mono' hmeas.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht' : 0 < t := ht
        rw [norm_mul, norm_mul, Real.norm_of_nonneg ht'.le,
          Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
        calc t * Real.exp (-r i * t) * |N₀ t / F t|
            ≤ t * Real.exp (-r i * t) * (C * (1 + t)) :=
              mul_le_mul_of_nonneg_left (hC t ht'.le) (mul_nonneg ht'.le (Real.exp_nonneg _))
          _ = C * (Real.exp (-r i * t) * t) + C * (t ^ 2 * Real.exp (-r i * t)) := by ring
      exact ht_int.const_mul _
    have heq : (fun t => (adot i - a i * rdot i * t) * Real.exp (-r i * t) * (N₀ t / F t)) =
        fun t => adot i * (Real.exp (-r i * t) * (N₀ t / F t)) -
          (a i * rdot i) * (t * Real.exp (-r i * t) * (N₀ t / F t)) := by ext t; ring
    rw [heq]; exact h1.sub h2
  have hN2_eq : (fun t => N₀ t ^ 2 / F t) =
      fun t => ∑ i, (adot i - a i * rdot i * t) * Real.exp (-r i * t) * (N₀ t / F t) := by
    ext t
    have hN₀ : N₀ t = ∑ i, (adot i - a i * rdot i * t) * Real.exp (-r i * t) := by
      unfold N₀ contactTangentExpPoly expPoly
      refine Finset.sum_congr rfl fun i _ => by simp
    rw [sq, mul_div_assoc, hN₀, Finset.sum_mul]
  have henergy : ∫ t in Ioi (0 : ℝ), N₀ t ^ 2 / F t =
      -(∑ i : Fin m, if 0 < i.1 then a i * iteratedDeriv 2 (contactLaplace a r lam) (r i) * rdot i ^ 2 else 0) := by
    rw [hN2_eq, integral_finsetSum _ fun i _ => hpiece_int i]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have heq : (fun t => (adot i - a i * rdot i * t) * Real.exp (-r i * t) * (N₀ t / F t)) =
        fun t => adot i * (Real.exp (-r i * t) * (N₀ t / F t)) -
          (a i * rdot i) * (t * Real.exp (-r i * t) * (N₀ t / F t)) := by ext t; ring
    have h1 := (integrable_contactTangent (r := r) ha adot rdot (hr_pos i)).const_mul (adot i)
    have h2 : IntegrableOn (fun t => (a i * rdot i) * (t * Real.exp (-r i * t) * (N₀ t / F t))) (Ioi (0 : ℝ)) := by
      have : (fun t => (a i * rdot i) * (t * Real.exp (-r i * t) * (N₀ t / F t))) =
          fun t => adot i * (Real.exp (-r i * t) * (N₀ t / F t)) -
            (adot i - a i * rdot i * t) * Real.exp (-r i * t) * (N₀ t / F t) := by ext t; ring
      rw [this]; exact h1.sub (hpiece_int i)
    rw [heq, integral_sub h1 h2, integral_const_mul, integral_const_mul]
    have hval : ∫ t in Ioi (0 : ℝ), Real.exp (-r i * t) * (N₀ t / F t) = 0 := hker_val i
    have hder : ∫ t in Ioi (0 : ℝ), t * Real.exp (-r i * t) * (N₀ t / F t) = -deriv Z₀ (r i) := by
      linarith [hZ₀_deriv (r i) (hr_pos i)]
    rw [hval, hder, mul_zero, zero_sub]
    split_ifs with hi
    · have hk := hker_der i hi
      have : deriv Z₀ (r i) = -(iteratedDeriv 2 (contactLaplace a r lam) (r i) * rdot i) := by linarith
      rw [this]; ring
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi0, hrdot0]; ring
  have henergy_le : ∫ t in Ioi (0 : ℝ), N₀ t ^ 2 / F t ≤ 0 := by
    rw [henergy]
    have hnn : 0 ≤ ∑ i : Fin m, if 0 < i.1 then a i * iteratedDeriv 2 (contactLaplace a r lam) (r i) * rdot i ^ 2 else 0 :=
      Finset.sum_nonneg fun i _ => by
        split_ifs with hi
        · exact mul_nonneg (mul_nonneg (ha i).le (hL''_pos i hi).le) (sq_nonneg _)
        · exact le_rfl
    linarith
  -- Since N₀² / F ≥ 0 and continuous on (0, ∞) with ∫ ≤ 0, N₀(t) = 0 for all t > 0!
  have hN₀_zero : ∀ t > 0, N₀ t = 0 := by
    intro t ht
    by_contra hne
    have hpos : 0 < N₀ t ^ 2 / F t := div_pos (sq_pos_of_ne_zero hne) (exponentialMixture_pos ha t)
    have hcont : Continuous (fun s => N₀ s ^ 2 / F s) := by
      have hNc : Continuous N₀ := (contDiff_expPoly _ _).continuous
      have hFc : Continuous F := by unfold F exponentialMixture; fun_prop
      exact (hNc.pow 2).div hFc (fun s => (exponentialMixture_pos ha s).ne')
    have hev := ((eventually_gt_nhds ht).and
      (hcont.continuousAt.eventually (lt_mem_nhds (half_lt_self hpos))))
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_prop⟩ := hev
    have hsub : Icc (t - δ / 2) (t + δ / 2) ⊆ Ioi (0 : ℝ) := fun x hx =>
      (hδ_prop (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])).1
    have hN2_int : IntegrableOn (fun s => N₀ s ^ 2 / F s) (Ioi (0 : ℝ)) := by
      rw [hN2_eq]; exact integrable_finsetSum _ fun i _ => hpiece_int i
    have h1 : ∫ s in Icc (t - δ / 2) (t + δ / 2), N₀ s ^ 2 / F s ≤
        ∫ s in Ioi (0 : ℝ), N₀ s ^ 2 / F s :=
      setIntegral_mono_set hN2_int
        (Eventually.of_forall fun s => div_nonneg (sq_nonneg _) (exponentialMixture_pos ha s).le)
        (Eventually.of_forall hsub)
    have h2 : (N₀ t ^ 2 / F t / 2) * δ ≤ ∫ s in Icc (t - δ / 2) (t + δ / 2), N₀ s ^ 2 / F s := by
      have hconst : ∫ _s in Icc (t - δ / 2) (t + δ / 2), (N₀ t ^ 2 / F t / 2) = (N₀ t ^ 2 / F t / 2) * δ := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc]))
        (hN2_int.mono_set hsub) measurableSet_Icc fun s hs =>
          (hδ_prop (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])).2.le
    linarith [mul_pos (half_pos hpos) hδ]
  -- By Lemma 1(1) (expPoly_linIndep), every polynomial C (adot i) - C (a i * rdot i) * X = 0!
  have hP0 := expPoly_linIndep
    (fun i => Polynomial.C (adot i) - Polynomial.C (a i * rdot i) * Polynomial.X) r
    hr_anti.injective hN₀_zero
  constructor
  · intro i
    have h0 := congrArg (fun P => P.coeff 0) (hP0 i)
    simpa using h0
  · intro i
    have h1 := congrArg (fun P => P.coeff 1) (hP0 i)
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_C_succ,
      Polynomial.coeff_C_mul_X, zero_sub, neg_eq_zero, Polynomial.coeff_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (ha i).ne'

/-- **Theorem 2 (Crossing-Direction Inequality `v_m < 1`):**
At a boundary point `r_{m-1} = lam` of a smooth local continuation with rate velocities `v_i`
(`v 0 = 0`) and coefficient velocities `u_i`, differentiating the dilated contact equations
gives `Z(1) = -A_0 L'(1) < 0`, `Z(r_i) = 0`, `Z'(r_i) = -A_i L''(r_i) > 0` for `i ≥ 1`
(where `A_i = -v_i - c r_i`, `B_i = 1 - v_i - c (r_i - lam)`, `b_i = -u_i - c a_i`),
which forces `v_{m-1} < 1`. -/
theorem crossing_direction_lt_one {m : ℕ} (hm : 2 ≤ m) {a r : Fin m → ℝ} {lam : ℝ}
    (ha : ∀ i, 0 < a i) (hr_anti : StrictAnti r) (hr0 : r ⟨0, by omega⟩ = 1)
    (hr_pos : ∀ i, 0 < r i) (hlam_pos : 0 < lam)
    (hrm_eq : r ⟨m - 1, by omega⟩ = lam)
    (hct : ContactTest hm a r lam)
    -- Rate velocities v_i = dr_i/dλ (with v_0 = 0) and coefficient velocities u_i = da_i/dλ
    -- satisfying the differentiated contact equations at λ:
    -- For every c > 0, with A_i = -v_i - c r_i, B_i = 1 - v_i - c (r_i - lam), b_i = -u_i - c a_i,
    -- the Laplace transform Z_c(z) = ∫₀^∞ e^{-zt} (N_c(t)/F(t)) dt (where N_c(t) = ∑ (b_i - a_i B_i t) e^{-r_i t})
    -- satisfies Z_c(1) = -A_0 L'(1), Z_c(r_i) = 0, and Z_c'(r_i) = -A_i L''(r_i) for i ≥ 1.
    (u v : Fin m → ℝ) (hv0 : v ⟨0, by omega⟩ = 0)
    (hdiff_contacts : ∀ c : ℝ,
      let A := fun i => -v i - c * r i
      let B := fun i => 1 - v i - c * (r i - lam)
      let b := fun i => -u i - c * a i
      let Z := contactTangentLaplace a r b B
      Z 1 = -A ⟨0, by omega⟩ * deriv (contactLaplace a r lam) 1 ∧
      (∀ i : Fin m, 0 < i.1 → Z (r i) = 0 ∧
        deriv Z (r i) = -A i * iteratedDeriv 2 (contactLaplace a r lam) (r i))) :
    v ⟨m - 1, by omega⟩ < 1 := by
  haveI : NeZero m := ⟨by omega⟩
  have hsat := contact_saturation hm ha hr_anti hr0 hr_pos hct
  have hL'_one_neg : deriv (contactLaplace a r lam) 1 < 0 := hsat.2.2.1
  have hL''_pos : ∀ i : Fin m, 0 < i.1 → 0 < iteratedDeriv 2 (contactLaplace a r lam) (r i) :=
    hsat.2.2.2.1
  by_contra hge; push Not at hge
  -- Choose c₀ = max_i (-v_i / r_i) ≥ 0, attained at j
  obtain ⟨j, _, hj_max⟩ := Finset.exists_max_image Finset.univ (fun i => -v i / r i) Finset.univ_nonempty
  let c₀ := -v j / r j
  have hc₀_nn : 0 ≤ c₀ := by
    have h0 := hj_max ⟨0, by omega⟩ (Finset.mem_univ _)
    rw [hv0, hr0] at h0; simpa using h0
  -- At c₀, B_j(c₀) = 1 + c₀ * lam ≥ 1 > 0
  have hBj_c0 : 1 ≤ 1 - v j - c₀ * (r j - lam) := by
    have hvj : -v j = c₀ * r j := by dsimp [c₀]; field_simp [(hr_pos j).ne']
    nlinarith [mul_nonneg hc₀_nn hlam_pos.le]
  -- Pick c > c₀ close enough that B_j(c) > 0 and A_i(c) < 0 for all i!
  let δc := 1 / (2 * (|r j - lam| + 1))
  have hδc_pos : 0 < δc := by positivity
  let c := c₀ + δc
  let A : Fin m → ℝ := fun i => -v i - c * r i
  let B : Fin m → ℝ := fun i => 1 - v i - c * (r i - lam)
  let b : Fin m → ℝ := fun i => -u i - c * a i
  have hA_neg : ∀ i : Fin m, A i < 0 := by
    intro i
    have hle : -v i / r i ≤ c₀ := hj_max i (Finset.mem_univ _)
    have h1 : -v i ≤ c₀ * r i := (div_le_iff₀ (hr_pos i)).mp hle
    dsimp [A, c]
    nlinarith [mul_pos hδc_pos (hr_pos i)]
  have hBj_pos : 0 < B j := by
    dsimp [B, c]
    have h1 : δc * |r j - lam| ≤ 1 / 2 := by
      dsimp [δc]
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_nonneg (r j - lam)]
    have h2 : δc * (r j - lam) ≤ δc * |r j - lam| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hδc_pos.le
    linarith
  have hBm_le : B ⟨m - 1, by omega⟩ ≤ 0 := by
    dsimp [B]; rw [hrm_eq, sub_self, mul_zero, sub_zero]; linarith
  have hj_lt : j.1 < m - 1 := by
    have hne : j ≠ ⟨m - 1, by omega⟩ := fun h => by rw [h] at hBj_pos; linarith
    have := j.2
    have : j.1 ≠ m - 1 := fun h => hne (Fin.ext h)
    omega
  -- Now study Z = contactTangentLaplace a r b B and N = contactTangentExpPoly a r b B!
  let Z := contactTangentLaplace a r b B
  let N := contactTangentExpPoly a r b B
  let F := exponentialMixture a r
  obtain ⟨hZ1_eq, hZ_int⟩ := hdiff_contacts c
  have hZ1_neg : Z 1 < 0 := by
    dsimp only [Z]; rw [hZ1_eq]
    exact mul_neg_of_pos_of_neg (neg_pos.mpr (hA_neg _)) hL'_one_neg
  have hZ_zero : ∀ i : Fin m, 0 < i.1 → Z (r i) = 0 := fun i hi => (hZ_int i hi).1
  have hZ'_pos : ∀ i : Fin m, 0 < i.1 → 0 < deriv Z (r i) := fun i hi => by
    rw [(hZ_int i hi).2]
    exact mul_pos (neg_pos.mpr (hA_neg i)) (hL''_pos i hi)
  have hZ_diff : ∀ z > 0, DifferentiableAt ℝ Z z := by
    intro z hz
    -- Z is Laplace transform of N/F, differentiable on (0, ∞) via iteratedDeriv_laplace / dominated convergence
    have hV_int : ∀ w > 0, IntegrableOn (fun t => Real.exp (-w * t) * (N t / F t)) (Ioi (0 : ℝ)) :=
      fun w hw => integrable_contactTangent ha b B hw
    have hpow_int : ∀ (k : ℕ) {w : ℝ}, 0 < w →
        IntegrableOn (fun t => t ^ k * Real.exp (-w * t) * (N t / F t)) (Ioi (0 : ℝ)) := by
      intro k w hw
      obtain ⟨C, _, hC⟩ := contactTangent_ratio_bound (r := r) ha b B
      have hmeas : Measurable (fun t => t ^ k * Real.exp (-w * t) * (N t / F t)) := by
        have h1 : Continuous (fun t => t ^ k * Real.exp (-w * t)) :=
          (continuous_pow k).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
        have h2 : Continuous N := (contDiff_expPoly _ _).continuous
        have h3 : Continuous F := by dsimp only [F]; unfold exponentialMixture; fun_prop
        exact (h1.mul (h2.div h3 fun t => (exponentialMixture_pos ha t).ne')).measurable
      have hdom : IntegrableOn (fun t => C * (t ^ k * Real.exp (-w * t)) +
          C * (t ^ (k + 1) * Real.exp (-w * t))) (Ioi (0 : ℝ)) :=
        ((integrable_pow_mul_exp_rate k hw).const_mul C).add
          ((integrable_pow_mul_exp_rate (k + 1) hw).const_mul C)
      refine hdom.mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg ht'.le k),
        Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
      calc t ^ k * Real.exp (-w * t) * |N t / F t|
          ≤ t ^ k * Real.exp (-w * t) * (C * (1 + t)) :=
            mul_le_mul_of_nonneg_left (hC t ht'.le) (mul_nonneg (pow_nonneg ht'.le k) (Real.exp_nonneg _))
        _ = C * (t ^ k * Real.exp (-w * t)) + C * (t ^ (k + 1) * Real.exp (-w * t)) := by
            rw [pow_succ]; ring
    have hdom := (hpow_int 1 (half_pos hz)).norm
    have hmeas : ∀ᶠ u in 𝓝 z, AEStronglyMeasurable
        (fun t => Real.exp (-u * t) * (N t / F t)) (volume.restrict (Ioi (0 : ℝ))) := by
      filter_upwards [eventually_gt_nhds hz] with u hu; exact (hV_int u hu).aestronglyMeasurable
    have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ u ∈ Metric.ball z (z / 2),
        ‖-(t ^ 1 * Real.exp (-u * t) * (N t / F t))‖ ≤ ‖t ^ 1 * Real.exp (-(z / 2) * t) * (N t / F t)‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u hu
      have ht' : 0 < t := ht
      have hu_ge : z / 2 ≤ u := by
        have := Metric.mem_ball.mp hu; rw [Real.dist_eq, abs_lt] at this; linarith
      rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_mul,
        Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _)]
      gcongr
    have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ u ∈ Metric.ball z (z / 2),
        HasDerivAt (fun u => Real.exp (-u * t) * (N t / F t))
          (-(t ^ 1 * Real.exp (-u * t) * (N t / F t))) u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ u _
      have h1 : HasDerivAt (fun u => Real.exp (-u * t)) (-t * Real.exp (-u * t)) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).neg.mul_const t).exp
      convert h1.mul_const (N t / F t) using 1; ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z (half_pos hz))
      hmeas (hV_int z hz) (hpow_int 1 hz).neg.aestronglyMeasurable hbound hdom hdiff).2.differentiableAt
  have hZ_cont : ContinuousOn Z (Ioi (0 : ℝ)) :=
    fun z hz => (hZ_diff z hz).continuousAt.continuousWithinAt
  -- Step 1: Construct 2*m - 2 distinct positive zeros of Z in [r_{m-1}, 1)!
  -- Specifically: r_{m-1} < w_{m-2} < r_{m-2} < ... < r_1 < w_0 < 1
  have hroot_between : ∀ k : Fin (m - 1),
      ∃ w ∈ Ioo (r ⟨k.1 + 1, by omega⟩) (r ⟨k.1, by omega⟩), Z w = 0 := by
    intro k
    have hlo_pos : 0 < r ⟨k.1 + 1, by omega⟩ := hr_pos _
    have hlt : r ⟨k.1 + 1, by omega⟩ < r ⟨k.1, by omega⟩ := hr_anti (by simp [Fin.lt_def])
    -- Just above r_{k+1}, Z > 0 since Z(r_{k+1}) = 0 and Z'(r_{k+1}) > 0
    have hpos_right : ∀ᶠ z in 𝓝[>] (r ⟨k.1 + 1, by omega⟩), 0 < Z z := by
      have hhd := (hZ_diff _ hlo_pos).hasDerivAt
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hhd).mono_left
        (nhdsWithin_mono (r ⟨k.1 + 1, by omega⟩) (s := Ioi _) fun _ hx => ne_of_gt hx)
      filter_upwards [self_mem_nhdsWithin, hsl.eventually (lt_mem_nhds (hZ'_pos _ (Nat.succ_pos _)))] with z hz hgt
      have hz' : r ⟨k.1 + 1, by omega⟩ < z := hz
      rw [slope_def_field, hZ_zero _ (Nat.succ_pos _), sub_zero] at hgt
      exact (div_pos_iff_of_pos_right (sub_pos.mpr hz')).mp hgt
    -- Pick z₁ ∈ (r_{k+1}, r_k) with Z z₁ > 0
    have hgt_ev : ∀ᶠ z in 𝓝[>] (r ⟨k.1 + 1, by omega⟩), r ⟨k.1 + 1, by omega⟩ < z := self_mem_nhdsWithin
    obtain ⟨z₁, ⟨hz₁_gt, hz₁_pos⟩, hz₁_lt⟩ := ((hgt_ev.and hpos_right).and
      ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hlt))).exists
    dsimp only [id_eq] at hz₁_lt
    -- Just below r_k (or at 1 if k = 0), Z < 0!
    have hex_neg : ∃ z₂ ∈ Ioc z₁ (r ⟨k.1, by omega⟩), Z z₂ < 0 := by
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
      · have hk_eq : r ⟨k.1, by omega⟩ = 1 := by rw [← hr0]; congr 1; exact Fin.ext hk0
        refine ⟨1, ⟨by rw [← hk_eq]; exact hz₁_lt, hk_eq.symm.le⟩, hZ1_neg⟩
      · have hneg_left : ∀ᶠ z in 𝓝[<] (r ⟨k.1, by omega⟩), Z z < 0 := by
          have hhd := (hZ_diff (r ⟨k.1, by omega⟩) (hr_pos _)).hasDerivAt
          have hsl := (hasDerivAt_iff_tendsto_slope.mp hhd).mono_left
            (nhdsWithin_mono (r ⟨k.1, by omega⟩) (s := Iio _) fun _ hx => ne_of_lt hx)
          filter_upwards [self_mem_nhdsWithin, hsl.eventually (lt_mem_nhds (hZ'_pos _ hkpos))] with z hz hgt
          have hz' : z < r ⟨k.1, by omega⟩ := hz
          rw [slope_def_field, hZ_zero _ hkpos, sub_zero] at hgt
          have hsub_neg : z - r ⟨k.1, by omega⟩ < 0 := sub_neg.mpr hz'
          exact (div_pos_iff.mp hgt).resolve_left (fun h => not_lt_of_gt hsub_neg h.2) |>.1
        have hlt_ev : ∀ᶠ z in 𝓝[<] (r ⟨k.1, by omega⟩), z < r ⟨k.1, by omega⟩ := self_mem_nhdsWithin
        obtain ⟨z₂, ⟨hz₂_lt, hz₂_neg⟩, hz₂_gt⟩ := ((hlt_ev.and hneg_left).and
          ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hz₁_lt))).exists
        dsimp only [id_eq] at hz₂_gt
        exact ⟨z₂, ⟨hz₂_gt, hz₂_lt.le⟩, hz₂_neg⟩
    obtain ⟨z₂, hz₂_mem, hz₂_neg⟩ := hex_neg
    have hcontI : ContinuousOn Z (Icc z₁ z₂) :=
      hZ_cont.mono fun x hx => lt_trans hlo_pos (lt_of_lt_of_le hz₁_gt hx.1)
    obtain ⟨w, hw_mem, hw_zero⟩ := intermediate_value_Icc' hz₂_mem.1.le hcontI ⟨hz₂_neg.le, hz₁_pos.le⟩
    refine ⟨w, ⟨lt_of_lt_of_le hz₁_gt hw_mem.1, ?_⟩, hw_zero⟩
    exact lt_of_le_of_ne (hw_mem.2.trans hz₂_mem.2) fun h => by
      subst h
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
      · have : r ⟨k.1, by omega⟩ = 1 := by rw [← hr0]; congr 1; exact Fin.ext hk0
        rw [this] at hw_zero; linarith
      · linarith [hw_mem.2, hz₂_mem.2, show z₂ < r ⟨k.1, by omega⟩ from by
          by_contra hge2; push Not at hge2
          have : z₂ = r ⟨k.1, by omega⟩ := le_antisymm hz₂_mem.2 hge2
          rw [this, hZ_zero _ hkpos] at hz₂_neg; linarith]
  choose w hw_mem hw_zero using hroot_between
  -- Z has ≥ 2*m - 2 distinct positive zeros in [r_{m-1}, 1):
  have hZ_ge_2m2 : ¬ HasAtMostPosZerosWithMult Z (2 * m - 3) := by
    intro hle
    -- Build strictly increasing z : Fin (2*m - 2) → ℝ interleaving r_{m-1}, w_{m-2}, r_{m-2}, ..., r_1, w_0
    let pts : Fin (2 * m - 2) → ℝ := fun q =>
      if hpar : q.1 % 2 = 0 then r ⟨m - 1 - q.1 / 2, by omega⟩
      else w ⟨m - 2 - q.1 / 2, by omega⟩
    have hpts_sm : StrictMono pts := by
      have hadj : ∀ (k : ℕ) (hk : k + 1 < 2 * m - 2), pts ⟨k, by omega⟩ < pts ⟨k + 1, hk⟩ := by
        intro k hk; dsimp [pts]
        by_cases hp : k % 2 = 0
        · have hp1 : ¬ (k + 1) % 2 = 0 := by omega
          simp only [hp, hp1, ↓reduceDIte]
          have h1 := (hw_mem ⟨m - 2 - (k + 1) / 2, by omega⟩).1
          convert h1 using 2; exact Fin.ext (by dsimp; omega)
        · have hp1 : (k + 1) % 2 = 0 := by omega
          simp only [hp, hp1, ↓reduceDIte]
          have h2 := (hw_mem ⟨m - 2 - k / 2, by omega⟩).2
          convert h2 using 2; exact Fin.ext (by dsimp; omega)
      have hnat : ∀ q (hq : q < 2 * m - 2) p (hp : p < q), pts ⟨p, by omega⟩ < pts ⟨q, hq⟩ := by
        intro q; induction q with
        | zero => intro _ p hp; omega
        | succ q ih =>
          intro hq p hp
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hp) with hlt | rfl
          · exact lt_trans (ih (by omega) p hlt) (hadj q hq)
          · exact hadj p hq
      intro p q hpq; exact hnat q.1 q.2 p.1 hpq
    have hpts_pos : ∀ q, 0 < pts q := fun q => by
      dsimp [pts]; split_ifs
      · exact hr_pos _
      · exact lt_trans (hr_pos _) (hw_mem _).1
    have hpts_zero : ∀ q, Z (pts q) = 0 := fun q => by
      dsimp [pts]; split_ifs with hp
      · exact hZ_zero _ (by dsimp; have := q.2; omega)
      · exact hw_zero _
    have hbound := hle (2 * m - 2) pts (fun _ => 1) hpts_sm hpts_pos (fun _ => le_rfl)
      (fun q s hs => by obtain rfl : s = 0 := Nat.lt_one_iff.mp hs; rw [iteratedDeriv_zero]; exact hpts_zero q)
    simp at hbound; omega
  -- Helper: if N(t)/F(t) ≥ c_pos > 0 eventually, then Z(z) → +∞ as z ↓ 0, giving an extra zero
  -- in (0, r_{m-1}) and hence ¬ HasAtMostPosZerosWithMult Z (2 * m - 2)!
  have hZ_ge_2m1_of_pos_tail : ∀ c_pos > 0, (∀ᶠ t in atTop, c_pos ≤ N t / F t) →
      ¬ HasAtMostPosZerosWithMult Z (2 * m - 2) := by
    intro c_pos hc_pos htail hle
    -- Choose T₀ > 0 such that N t / F t ≥ c_pos for all t ≥ T₀
    obtain ⟨T₀, hT₀_pos, hT₀⟩ : ∃ T₀ > 0, ∀ t ≥ T₀, c_pos ≤ N t / F t := by
      obtain ⟨T, hT⟩ := htail.exists_forall_of_atTop
      exact ⟨max T 1, by positivity, fun t ht => hT t (le_trans (le_max_left T 1) ht)⟩
    -- Then Z(z) ≥ ∫₀^{T₀} e^{-zt} (N/F) dt + c_pos * e^{-z T₀} / z → +∞ as z ↓ 0!
    obtain ⟨C_bd, hC_bd_pos, hC_bd⟩ := contactTangent_ratio_bound (r := r) ha b B
    have hZ_large : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < Z z := by
      -- For 0 < z ≤ 1/T₀: ∫₀^{T₀} e^{-zt} |N/F| ≤ C_bd * T₀ * (1 + T₀), while
      -- ∫_{T₀}^∞ e^{-zt} c_pos = c_pos * e^{-z T₀} / z ≥ c_pos * e^{-1} / z!
      let M₀ := C_bd * T₀ * (1 + T₀)
      have hz_small : ∀ᶠ z in 𝓝[>] (0 : ℝ), z < min (1 / T₀) (c_pos * Real.exp (-1) / (M₀ + 1)) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).eventually
          (gt_mem_nhds (lt_min (div_pos one_pos hT₀_pos) (div_pos (mul_pos hc_pos (Real.exp_pos _)) (by positivity))))
      filter_upwards [self_mem_nhdsWithin, hz_small] with z hz hz_lt
      have hz' : 0 < z := hz
      have hsplit : Z z = (∫ t in Ioc 0 T₀, Real.exp (-z * t) * (N t / F t)) +
          (∫ t in Ioi T₀, Real.exp (-z * t) * (N t / F t)) := by
        unfold Z contactTangentLaplace
        rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          ((integrable_contactTangent ha b B hz').mono_set Ioc_subset_Ioi_self)
          ((integrable_contactTangent ha b B hz').mono_set (Ioi_subset_Ioi hT₀_pos.le)),
          Ioc_union_Ioi_eq_Ioi hT₀_pos.le]
      have hpart1 : -M₀ ≤ ∫ t in Ioc 0 T₀, Real.exp (-z * t) * (N t / F t) := by
        have hconst : ∫ _t in Ioc 0 T₀, (-C_bd * (1 + T₀)) = -M₀ := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hT₀_pos.le]; dsimp [M₀]; ring
        rw [← hconst]
        refine setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioc]))
          ((integrable_contactTangent ha b B hz').mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht => ?_
        have habs := hC_bd t ht.1.le
        have hexp : Real.exp (-z * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
        have hneg : -(C_bd * (1 + T₀)) ≤ N t / F t := by
          have h1 := (abs_le.mp habs).1
          have h2 : C_bd * (1 + t) ≤ C_bd * (1 + T₀) :=
            mul_le_mul_of_nonneg_left (by linarith [ht.2]) hC_bd_pos.le
          linarith
        have hnn_C : 0 ≤ C_bd * (1 + T₀) := mul_nonneg hC_bd_pos.le (by linarith)
        have hstep1 : -(C_bd * (1 + T₀)) ≤ Real.exp (-z * t) * -(C_bd * (1 + T₀)) := by nlinarith
        have hstep2 : Real.exp (-z * t) * -(C_bd * (1 + T₀)) ≤ Real.exp (-z * t) * (N t / F t) :=
          mul_le_mul_of_nonneg_left hneg (Real.exp_nonneg _)
        linarith
      have hpart2 : c_pos * Real.exp (-1) / z ≤ ∫ t in Ioi T₀, Real.exp (-z * t) * (N t / F t) := by
        have hdom : IntegrableOn (fun t => c_pos * Real.exp (-z * t)) (Ioi T₀) :=
          (integrableOn_exp_mul_Ioi (neg_neg_of_pos hz') T₀).const_mul c_pos
        have hge : ∫ t in Ioi T₀, c_pos * Real.exp (-z * t) ≤
            ∫ t in Ioi T₀, Real.exp (-z * t) * (N t / F t) :=
          setIntegral_mono_on hdom ((integrable_contactTangent ha b B hz').mono_set (Ioi_subset_Ioi hT₀_pos.le))
            measurableSet_Ioi fun t ht => by
              rw [mul_comm c_pos]; exact mul_le_mul_of_nonneg_left (hT₀ t ht.le) (Real.exp_nonneg _)
        rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hz')] at hge
        have hexp_ge : Real.exp (-1) ≤ Real.exp (-z * T₀) := by
          apply Real.exp_le_exp.mpr
          have : z < 1 / T₀ := lt_of_lt_of_le hz_lt (min_le_left _ _)
          have : z * T₀ < 1 := (lt_div_iff₀ hT₀_pos).mp this
          linarith
        have hval : c_pos * (-Real.exp (-z * T₀) / -z) = c_pos * Real.exp (-z * T₀) / z := by ring
        rw [hval] at hge
        have hge2 : c_pos * Real.exp (-1) / z ≤ c_pos * Real.exp (-z * T₀) / z := by gcongr
        exact hge2.trans hge
      have hgt_M0 : M₀ < c_pos * Real.exp (-1) / z := by
        have h1 : z < c_pos * Real.exp (-1) / (M₀ + 1) := lt_of_lt_of_le hz_lt (min_le_right _ _)
        have h2 : M₀ + 1 < c_pos * Real.exp (-1) / z := by
          rw [lt_div_iff₀ hz']; rw [lt_div_iff₀ (by positivity)] at h1; linarith
        linarith
      linarith
    -- Also Z(z) < 0 just below r_{m-1} (since Z(r_{m-1}) = 0 and Z'(r_{m-1}) > 0)!
    have hZ_below_rm : ∀ᶠ z in 𝓝[<] (r ⟨m - 1, by omega⟩), Z z < 0 := by
      have hhd := (hZ_diff (r ⟨m - 1, by omega⟩) (hr_pos _)).hasDerivAt
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hhd).mono_left
        (nhdsWithin_mono (r ⟨m - 1, by omega⟩) (s := Iio _) fun _ hx => ne_of_lt hx)
      filter_upwards [self_mem_nhdsWithin, hsl.eventually (lt_mem_nhds (hZ'_pos ⟨m - 1, by omega⟩ (by dsimp; omega)))] with z hz hgt
      have hz' : z < r ⟨m - 1, by omega⟩ := hz
      rw [slope_def_field, hZ_zero ⟨m - 1, by omega⟩ (by dsimp; omega), sub_zero] at hgt
      have hsub_neg : z - r ⟨m - 1, by omega⟩ < 0 := sub_neg.mpr hz'
      exact (div_pos_iff.mp hgt).resolve_left (fun h => not_lt_of_gt hsub_neg h.2) |>.1
    have hlt_ev1 : ∀ᶠ z in 𝓝[<] (r ⟨m - 1, by omega⟩), z < r ⟨m - 1, by omega⟩ := self_mem_nhdsWithin
    obtain ⟨z_hi, ⟨hz_hi_lt, hz_hi_neg⟩, hz_hi_pos⟩ := ((hlt_ev1.and hZ_below_rm).and
      ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (hr_pos _)))).exists
    have hgt_ev2 : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < z := self_mem_nhdsWithin
    obtain ⟨z_lo, ⟨hz_lo_pos, hz_lo_posZ⟩, hz_lo_lt⟩ := ((hgt_ev2.and hZ_large).and
      ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hz_hi_pos))).exists
    obtain ⟨w₀, hw₀_mem, hw₀_zero⟩ := intermediate_value_Icc' hz_lo_lt.le
      (hZ_cont.mono fun x hx => lt_of_lt_of_le hz_lo_pos hx.1) ⟨hz_hi_neg.le, hz_lo_posZ.le⟩
    have hw₀_pos : 0 < w₀ := lt_of_lt_of_le hz_lo_pos hw₀_mem.1
    have hw₀_lt_rm : w₀ < r ⟨m - 1, by omega⟩ := lt_of_le_of_lt hw₀_mem.2 hz_hi_lt
    -- Now prepend w₀ to the 2*m - 2 roots in [r_{m-1}, 1) to get 2*m - 1 distinct positive roots!
    let pts' : Fin (2 * m - 1) → ℝ := fun q =>
      if hq0 : q.1 = 0 then w₀
      else if hpar : (q.1 - 1) % 2 = 0 then r ⟨m - 1 - (q.1 - 1) / 2, by omega⟩
      else w ⟨m - 2 - (q.1 - 1) / 2, by omega⟩
    have hpts'_sm : StrictMono pts' := by
      have hadj : ∀ (k : ℕ) (hk : k + 1 < 2 * m - 1), pts' ⟨k, by omega⟩ < pts' ⟨k + 1, hk⟩ := by
        intro k hk; dsimp [pts']
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp [hw₀_lt_rm]
        · have hk1 : k + 1 ≠ 0 := by omega
          have hk0 : k ≠ 0 := by omega
          simp only [hk0, hk1, ↓reduceDIte, Nat.add_sub_cancel]
          by_cases hp : (k - 1) % 2 = 0
          · have hp1 : ¬ k % 2 = 0 := by omega
            simp only [hp, hp1, ↓reduceDIte]
            have h1 := (hw_mem ⟨m - 2 - k / 2, by omega⟩).1
            convert h1 using 2; exact Fin.ext (by dsimp; omega)
          · have hp1 : k % 2 = 0 := by omega
            simp only [hp, hp1, ↓reduceDIte]
            have h2 := (hw_mem ⟨m - 2 - (k - 1) / 2, by omega⟩).2
            convert h2 using 2; exact Fin.ext (by dsimp; omega)
      have hnat : ∀ q (hq : q < 2 * m - 1) p (hp : p < q), pts' ⟨p, by omega⟩ < pts' ⟨q, hq⟩ := by
        intro q; induction q with
        | zero => intro _ p hp; omega
        | succ q ih =>
          intro hq p hp
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hp) with hlt | rfl
          · exact lt_trans (ih (by omega) p hlt) (hadj q hq)
          · exact hadj p hq
      intro p q hpq; exact hnat q.1 q.2 p.1 hpq
    have hbound := hle (2 * m - 1) pts' (fun _ => 1) hpts'_sm
      (fun q => by
        dsimp [pts']; split_ifs
        · exact hw₀_pos
        · exact hr_pos _
        · exact lt_trans (hr_pos _) (hw_mem _).1)
      (fun _ => le_rfl)
      (fun q s hs => by
        obtain rfl : s = 0 := Nat.lt_one_iff.mp hs
        rw [iteratedDeriv_zero]
        dsimp [pts']; split_ifs
        · exact hw₀_zero
        · exact hZ_zero _ (by dsimp; have := q.2; omega)
        · exact hw_zero _)
    simp at hbound; omega
  -- Helper: if N has at most K zeros on (0, ∞), then Z has at most K zeros on (0, ∞) (by Lemma 1(2))
  have hF_sm : ContDiff ℝ (⊤ : ℕ∞) F := by
    dsimp only [F]; unfold exponentialMixture
    exact ContDiff.sum fun i _ => contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hZ_from_N : ∀ K, HasAtMostPosZerosWithMult N K → HasAtMostPosZerosWithMult Z K := by
    intro K hNK
    have hV_cont : ContinuousOn (fun t => N t / F t) (Ioi (0 : ℝ)) :=
      ((contDiff_expPoly _ _).continuous.div hF_sm.continuous
        (fun t => (exponentialMixture_pos ha t).ne')).continuousOn
    have hV_ne : ∃ t₀ > 0, N t₀ / F t₀ ≠ 0 := by
      -- Since β_j = -a_j B_j < 0, N is not identically zero on (0, ∞)!
      by_contra hall; push Not at hall
      have hN0 : ∀ t > 0, N t = 0 := fun t ht =>
        (div_eq_zero_iff.mp (hall t ht)).resolve_right (exponentialMixture_pos ha t).ne'
      have hP0 := expPoly_linIndep _ r hr_anti.injective hN0 j
      have hc1 := congrArg (fun P => P.coeff 1) hP0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul_X,
        zero_sub, neg_eq_zero, Polynomial.coeff_zero] at hc1
      exact mul_ne_zero (ha j).ne' hBj_pos.ne' hc1
    have hV_zeros : HasAtMostPosZerosWithMult (fun t => N t / F t) K := by
      have h := hasAtMostPosZerosWithMult_mul_of_ne_zero
        (fun x _ => hF_sm.contDiffAt.inv (exponentialMixture_pos ha x).ne')
        (fun x _ => (contDiff_expPoly (fun i => Polynomial.C (b i) - Polynomial.C (a i * B i) * Polynomial.X) r).contDiffAt)
        (fun x _ => inv_ne_zero (exponentialMixture_pos ha x).ne') hNK
      intro s z mult hsm hpos hm_p hv
      refine h s z mult hsm hpos hm_p fun i => ?_
      refine vanishesToOrder_congr_nhds ?_ (hv i)
      exact Eventually.of_forall fun t => div_eq_inv_mul (N t) (F t)
    exact laplace_zero_count_le hV_cont hV_ne
      (fun z hz => integrable_contactTangent ha b B hz)
      (hasAtMostSignChanges_of_hasAtMostPosZeros hV_cont hV_zeros)
  -- Helper: if Z fails HasAtMostPosZerosWithMult K, then N has at least K + 1 sign changes!
  have hsign_of_not_bound : ∀ K, ¬ HasAtMostPosZerosWithMult Z K → HasAtLeastSignChanges N (K + 1) := by
    intro K hnot
    -- Contrapositive of Lemma 1(2): ¬ HasAtMostSignChanges N K!
    have hnot_sc : ¬ HasAtMostSignChanges N K := by
      intro hsc
      apply hnot
      have hV_cont : ContinuousOn (fun t => N t / F t) (Ioi (0 : ℝ)) :=
        ((contDiff_expPoly _ _).continuous.div hF_sm.continuous
          (fun t => (exponentialMixture_pos ha t).ne')).continuousOn
      have hV_ne : ∃ t₀ > 0, N t₀ / F t₀ ≠ 0 := by
        by_contra hall; push Not at hall
        have hN0 : ∀ t > 0, N t = 0 := fun t ht =>
          (div_eq_zero_iff.mp (hall t ht)).resolve_right (exponentialMixture_pos ha t).ne'
        have hP0 := expPoly_linIndep _ r hr_anti.injective hN0 j
        have hc1 := congrArg (fun P => P.coeff 1) hP0
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul_X,
          zero_sub, neg_eq_zero, Polynomial.coeff_zero] at hc1
        exact mul_ne_zero (ha j).ne' hBj_pos.ne' hc1
      have hV_sc : HasAtMostSignChanges (fun t => N t / F t) K := by
        obtain ⟨s, t, σ, hsk, htsm, htpos, hσ, hNsgn⟩ := hsc
        refine ⟨s, t, σ, hsk, htsm, htpos, hσ, fun x hx hne => ?_⟩
        rw [← mul_div_assoc]
        exact div_nonneg (hNsgn x hx hne) (exponentialMixture_pos ha x).le
      exact laplace_zero_count_le hV_cont hV_ne (fun z hz => integrable_contactTangent ha b B hz) hV_sc
    -- Since N is a nonzero expPoly, N has finitely many positive zeros; the sign-flip partition
    -- from hasAtMostSignChanges_of_hasAtMostPosZeros has s > K flips, hence s + 1 ≥ K + 2 sample
    -- points alternating sign, giving HasAtLeastSignChanges N (K + 1)!
    have hN_fin_zeros : HasAtMostPosZerosWithMult N (2 * m - 1) := by
      have hPj_ne : Polynomial.C (b j) - Polynomial.C (a j * B j) * Polynomial.X ≠ 0 := by
        intro h0; have hc1 := congrArg (fun P => P.coeff 1) h0
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul_X,
          zero_sub, neg_eq_zero, Polynomial.coeff_zero] at hc1
        exact mul_ne_zero (ha j).ne' hBj_pos.ne' hc1
      have hb := expPoly_zero_count_le
        (fun i => Polynomial.C (b i) - Polynomial.C (a i * B i) * Polynomial.X) r (fun _ => 1)
        hr_anti.injective (fun i => (Polynomial.natDegree_sub_le _ _).trans
          (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))) ⟨j, hPj_ne⟩
      have hsum : (∑ _i : Fin m, (1 + 1 : ℕ)) - 1 = 2 * m - 1 := by
        rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]; ring_nf
      rw [hsum] at hb
      exact hb
    -- By hasAtMostSignChanges_of_hasAtMostPosZeros, N has SOME minimal sign-change representation
    -- of size s; since ¬ HasAtMostSignChanges N K, the minimal size s ≥ K + 1!
    -- Even better: pick the minimal s such that HasAtMostSignChanges N s!
    have hex_s : ∃ s, HasAtMostSignChanges N s :=
      ⟨2 * m - 1, hasAtMostSignChanges_of_hasAtMostPosZeros (contDiff_expPoly _ _).continuous.continuousOn hN_fin_zeros⟩
    classical
    let s := Nat.find hex_s
    have hs_sc : HasAtMostSignChanges N s := Nat.find_spec hex_s
    have hs_gt : K < s := by
      by_contra hle; push Not at hle
      obtain ⟨s', t, σ, hs'le, htsm, htpos, hσ, hsign⟩ := hs_sc
      exact hnot_sc ⟨s', t, σ, hs'le.trans hle, htsm, htpos, hσ, hsign⟩
    obtain ⟨s', t, σ, hs'le, htsm, htpos, hσ, hsign⟩ := hs_sc
    have hs'_eq : s' = s := by
      by_contra hne
      have hlt : s' < s := lt_of_le_of_ne hs'le hne
      exact Nat.find_min hex_s hlt ⟨s', t, σ, le_rfl, htsm, htpos, hσ, hsign⟩
    subst hs'_eq
    -- By minimality of s, on EVERY open interval I_ℓ (ℓ = 0, ..., s) between 0, t_0, ..., t_{s-1}, ∞,
    -- there MUST exist a point x_ℓ with ((-1)^ℓ * σ) * N(x_ℓ) > 0!
    -- (Otherwise we could delete t_ℓ or t_{ℓ-1} and reduce s!)
    have hex_pt : ∀ ℓ : Fin (s + 1),
        ∃ x > 0, (∀ i, x ≠ t i) ∧
          (Finset.univ.filter fun i : Fin s => t i < x).card = ℓ.1 ∧
          0 < ((-1 : ℝ) ^ ℓ.1 * σ) * N x := by
      intro ℓ
      -- Suppose N = 0 identically on interval ℓ: impossible since N has at most 2*m-1 zeros!
      -- Pick any nonempty open interval (a_ℓ, b_ℓ) inside interval ℓ: it's infinite, so N ≠ 0 at some x!
      let a_ℓ : ℝ := if h0 : ℓ.1 = 0 then 0 else t ⟨ℓ.1 - 1, by omega⟩
      let b_ℓ : ℝ := if hs : ℓ.1 = s then (if h0 : s = 0 then 1 else t ⟨s - 1, by omega⟩ + 1)
                     else t ⟨ℓ.1, by omega⟩
      have hab : a_ℓ < b_ℓ := by
        dsimp [a_ℓ, b_ℓ]
        split_ifs with h1 h2 h3
        · norm_num
        · linarith [htpos ⟨s - 1, by omega⟩]
        · exact htpos _
        · omega
        · have heq : (⟨ℓ.1 - 1, by omega⟩ : Fin s) = ⟨s - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq]; linarith
        · exact htsm (Fin.mk_lt_mk.mpr (by omega))
      have ha_nn : 0 ≤ a_ℓ := by
        dsimp [a_ℓ]; split_ifs
        · exact le_rfl
        · exact (htpos _).le
      -- (a_ℓ, b_ℓ) is infinite, while {x > 0 | N x = 0} is finite (≤ 2*m-1 elements)!
      have hfin : Set.Finite {x : ℝ | 0 < x ∧ N x = 0} := by
        by_contra hinf
        obtain ⟨S, hSsub, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf (2 * m)
        let eS : Fin (2 * m) ≃o S := S.orderIsoOfFin hScard
        have hle := hN_fin_zeros (2 * m) (fun i => (eS i).1) (fun _ => 1)
          (fun a b hab => eS.strictMono hab) (fun i => (hSsub (eS i).2).1) (fun _ => le_rfl)
          (fun i r hr => by obtain rfl : r = 0 := Nat.lt_one_iff.mp hr; rw [iteratedDeriv_zero]; exact (hSsub (eS i).2).2)
        simp at hle; omega
      obtain ⟨x, hx_mem, hx_not⟩ := ((Set.Ioo_infinite hab).diff hfin).nonempty
      have hx_pos : 0 < x := lt_of_le_of_lt ha_nn hx_mem.1
      have hx_Nne : N x ≠ 0 := fun h0 => hx_not ⟨hx_pos, h0⟩
      have hx_iff : ∀ i : Fin s, t i < x ↔ i.1 < ℓ.1 := by
        intro i
        constructor
        · intro hlt
          by_contra hge; push Not at hge
          have hℓ_lt : ℓ.1 < s := by have := i.2; omega
          have hle_t : t ⟨ℓ.1, hℓ_lt⟩ ≤ t i := htsm.monotone (by simp [Fin.le_def]; exact hge)
          have hb_eq : b_ℓ = t ⟨ℓ.1, hℓ_lt⟩ := by dsimp [b_ℓ]; simp [show ℓ.1 ≠ s by omega]
          linarith [hx_mem.2]
        · intro hi
          have hℓ_ne0 : ℓ.1 ≠ 0 := by omega
          have ha_eq : a_ℓ = t ⟨ℓ.1 - 1, by omega⟩ := by dsimp [a_ℓ]; simp [hℓ_ne0]
          have hle_t : t i ≤ t ⟨ℓ.1 - 1, by omega⟩ := htsm.monotone (by simp [Fin.le_def]; omega)
          linarith [hx_mem.1]
      have hx_ne : ∀ i, x ≠ t i := by
        intro i heq
        by_cases hi : i.1 < ℓ.1
        · linarith [(hx_iff i).mpr hi]
        · have hℓ_lt : ℓ.1 < s := by have := i.2; omega
          have hb_eq : b_ℓ = t ⟨ℓ.1, hℓ_lt⟩ := by dsimp [b_ℓ]; simp [show ℓ.1 ≠ s by omega]
          have hle_t : t ⟨ℓ.1, hℓ_lt⟩ ≤ t i := htsm.monotone (by simp [Fin.le_def]; omega)
          linarith [hx_mem.2]
      have hx_card : (Finset.univ.filter fun i : Fin s => t i < x).card = ℓ.1 := by
        rw [← Finset.card_fin ℓ.1]
        refine Finset.card_bij (fun i hi => (⟨i.1, (hx_iff i).mp (Finset.mem_filter.mp hi).2⟩ : Fin ℓ.1))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin ℓ.1 → ℕ) h))
          (fun j _ => ⟨⟨j.1, by have := ℓ.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hx_iff _).mpr j.2⟩, rfl⟩)
      have hge0 := hsign x hx_pos hx_ne
      rw [hx_card] at hge0
      have hne0 : ((-1 : ℝ) ^ ℓ.1 * σ) * N x ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
          (by rcases hσ with h | h <;> rw [h] <;> norm_num)) hx_Nne
      exact ⟨x, hx_pos, hx_ne, hx_card, lt_of_le_of_ne hge0 hne0.symm⟩
    choose x hx_pos hx_ne hx_card hx_sign using hex_pt
    have hx_sm : StrictMono x := by
      intro p q hpq
      -- Since #{i | t i < x p} = p < q = #{i | t i < x q}, t p < x q while x p < t p!
      let ip : Fin s := ⟨p.1, by have := q.2; omega⟩
      have h1 : x p < t ip := by
        by_contra hge; push Not at hge
        have hlt : t ip < x p := lt_of_le_of_ne hge (hx_ne p ip).symm
        have hsub : Finset.univ.filter (fun i : Fin s => i.1 ≤ p.1) ⊆
            Finset.univ.filter (fun i : Fin s => t i < x p) := fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact lt_of_le_of_lt (htsm.monotone (show i ≤ ip from hi)) hlt
        have hc1 : (Finset.univ.filter fun i : Fin s => i.1 ≤ p.1).card = p.1 + 1 := by
          rw [← Finset.card_fin (p.1 + 1)]
          refine Finset.card_bij (fun i hi => (⟨i.1, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (p.1 + 1)))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin (p.1 + 1) → ℕ) h))
            (fun j _ => ⟨⟨j.1, by have := q.2; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := j.2; dsimp; omega⟩, rfl⟩)
        have := Finset.card_le_card hsub; rw [hc1, hx_card p] at this; omega
      have h2 : t ip < x q := by
        by_contra hnot
        have hsub : Finset.univ.filter (fun i : Fin s => t i < x q) ⊆
            Finset.univ.filter (fun i : Fin s => i.1 < p.1) := fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          by_contra hge; push Not at hge
          exact hnot (lt_of_le_of_lt (htsm.monotone (show ip ≤ i from hge)) hi)
        have hc1 : (Finset.univ.filter fun i : Fin s => i.1 < p.1).card = p.1 := by
          conv_rhs => rw [← Finset.card_fin p.1]
          refine Finset.card_bij (fun i hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin p.1))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin p.1 → ℕ) h))
            (fun j _ => ⟨⟨j.1, by have := q.2; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
        have := Finset.card_le_card hsub; rw [hc1, hx_card q] at this; omega
      exact lt_trans h1 h2
    -- Take the first K + 2 points x 0, ..., x (K + 1)
    refine ⟨fun i => x ⟨i.1, by omega⟩, fun p q hpq => hx_sm hpq, fun i => hx_pos _, fun i => ?_⟩
    simp only [Fin.val_castSucc, Fin.val_succ]
    have h1 := hx_sign ⟨i.1, by omega⟩
    have h2 := hx_sign ⟨i.1 + 1, by omega⟩
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    have hpow : (-1 : ℝ) ^ i.1 * (-1 : ℝ) ^ (i.1 + 1) = -1 := by
      rw [← pow_add, show i.1 + (i.1 + 1) = 2 * i.1 + 1 by omega, pow_succ, pow_mul]; norm_num
    have hprod := mul_pos h1 h2
    have heq : (((-1 : ℝ) ^ i.1 * σ) * N (x ⟨i.1, by omega⟩)) *
        (((-1 : ℝ) ^ (i.1 + 1) * σ) * N (x ⟨i.1 + 1, by omega⟩)) =
        ((-1 : ℝ) ^ i.1 * (-1 : ℝ) ^ (i.1 + 1)) * σ ^ 2 *
          (N (x ⟨i.1, by omega⟩) * N (x ⟨i.1 + 1, by omega⟩)) := by ring
    rw [heq, hpow, hσ2] at hprod
    linarith
  have hsum_tend_zero : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ),
      (∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) → Tendsto (fun t => ∑ i ∈ s, f i t) atTop (𝓝 0) := by
    intro ι _ s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have h3 := h1.add h2
      rw [add_zero] at h3
      exact h3.congr fun t => (Finset.sum_insert ha).symm
  -- Now test the two cases for B_{m-1} ≤ 0!
  let P_N : Fin m → Polynomial ℝ := fun i => Polynomial.C (b i) - Polynomial.C (a i * B i) * Polynomial.X
  have hβj : (P_N j).coeff 1 = -(a j * B j) := by simp [P_N]
  have hβj_neg : (P_N j).coeff 1 < 0 := by rw [hβj]; linarith [mul_pos (ha j) hBj_pos]
  rcases lt_or_eq_of_le hBm_le with hBm_neg | hBm_zero
  · -- Case 1: B_{m-1} < 0 ⇒ -a_{m-1} B_{m-1} > 0 ⇒ N(t)/F(t) → +∞!
    have htail : ∀ᶠ t in atTop, 1 ≤ N t / F t := by
      -- Factor out e^{-r_{m-1} t}: N(t)/F(t) = ((-a_{m-1} B_{m-1}) t + b_{m-1} + o(1)) / (a_{m-1} + o(1)) → +∞
      let last : Fin m := ⟨m - 1, by omega⟩
      have hfast : ∀ i ∈ Finset.univ.erase last, 0 < r i - r last := fun i hi =>
        sub_pos.mpr (hr_anti (by
          have hne : i ≠ last := (Finset.mem_erase.mp hi).1
          have := i.2; have : i.1 ≠ m - 1 := fun h => hne (Fin.ext h)
          simp [Fin.lt_def, last]; omega))
      have hnum_tend : Tendsto (fun t => N t / (a last * Real.exp (-r last * t))) atTop atTop := by
        have hsplit : ∀ t, N t / (a last * Real.exp (-r last * t)) =
            (-B last * t + b last / a last) +
              ∑ i ∈ Finset.univ.erase last, ((b i - a i * B i * t) / a last) * Real.exp (-(r i - r last) * t) := by
          intro t
          unfold N contactTangentExpPoly expPoly
          rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ last), add_div, add_comm]
          congr 1
          · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            field_simp [(ha last).ne', (Real.exp_pos (-r last * t)).ne']; ring
          · rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            have hexp : Real.exp (-r i * t) / Real.exp (-r last * t) = Real.exp (-(r i - r last) * t) := by
              rw [← Real.exp_sub]; congr 1; ring
            rw [← hexp]; field_simp [(ha last).ne', (Real.exp_pos (-r last * t)).ne']
        have hmain : Tendsto (fun t => -B last * t + b last / a last) atTop atTop :=
          (tendsto_id.const_mul_atTop (neg_pos.mpr hBm_neg)).atTop_add tendsto_const_nhds
        have hrem : Tendsto (fun t => ∑ i ∈ Finset.univ.erase last,
            ((b i - a i * B i * t) / a last) * Real.exp (-(r i - r last) * t)) atTop (𝓝 0) :=
          hsum_tend_zero (Finset.univ.erase last) _ fun i hi => by
            have h1 : Tendsto (fun t => (b i / a last) * Real.exp (-(r i - r last) * t)) atTop (𝓝 0) := by
              have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
                (tendsto_id.const_mul_atTop (hfast i hi))).const_mul (b i / a last)
              rw [mul_zero] at h
              exact h.congr fun t => by dsimp only [Function.comp_apply, id_eq]; rw [neg_mul]
            have h2 : Tendsto (fun t => (a i * B i / a last) * (t * Real.exp (-(r i - r last) * t))) atTop (𝓝 0) := by
              have hb := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
                (tendsto_id.const_mul_atTop (hfast i hi))).const_mul (r i - r last)⁻¹
              rw [mul_zero] at hb
              have hb' : Tendsto (fun t => t * Real.exp (-(r i - r last) * t)) atTop (𝓝 0) :=
                hb.congr fun t => by dsimp; rw [pow_one, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hfast i hi).ne', one_mul, neg_mul]
              simpa using hb'.const_mul (a i * B i / a last)
            have hsub := h1.sub h2
            rw [sub_zero] at hsub
            exact hsub.congr fun t => by ring
        exact (hmain.atTop_add hrem).congr fun t => (hsplit t).symm
      have hden_tend : Tendsto (fun t => F t / (a last * Real.exp (-r last * t))) atTop (𝓝 1) := by
        have hsplit : ∀ t, F t / (a last * Real.exp (-r last * t)) =
            1 + ∑ i ∈ Finset.univ.erase last, (a i / a last) * Real.exp (-(r i - r last) * t) := by
          intro t; dsimp [F]; rw [exponentialMixture_factor last (ha last)]
          unfold mixtureRatio; field_simp [(ha last).ne', (Real.exp_pos (-r last * t)).ne']
        have hrem : Tendsto (fun t => ∑ i ∈ Finset.univ.erase last,
            (a i / a last) * Real.exp (-(r i - r last) * t)) atTop (𝓝 0) :=
          hsum_tend_zero (Finset.univ.erase last) _ fun i hi => by
            have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
              (tendsto_id.const_mul_atTop (hfast i hi))).const_mul (a i / a last)
            rw [mul_zero] at h
            exact h.congr fun t => by dsimp only [Function.comp_apply, id_eq]; rw [neg_mul]
        simpa [add_zero] using (tendsto_const_nhds.add hrem).congr fun t => (hsplit t).symm
      have hquot : Tendsto (fun t => N t / F t) atTop atTop := by
        have hinv : Tendsto (fun t => (F t / (a last * Real.exp (-r last * t)))⁻¹) atTop (𝓝 (1 : ℝ)⁻¹) :=
          hden_tend.inv₀ one_ne_zero
        have h1 := hnum_tend.atTop_mul_pos (inv_pos.mpr one_pos) hinv
        refine h1.congr fun t => ?_
        have hne : a last * Real.exp (-r last * t) ≠ 0 := (mul_pos (ha last) (Real.exp_pos _)).ne'
        rw [← div_eq_mul_inv]
        exact div_div_div_cancel_right₀ hne (N t) (F t)
      exact hquot.eventually (Ici_mem_atTop 1)
    have hnot2m2 := hZ_ge_2m1_of_pos_tail 1 one_pos htail
    have hsc := hsign_of_not_bound (2 * m - 2) hnot2m2
    -- Apply Lemma 3 with d_last = 1 (M_max = 2*m - 1): eventual sign of N is sgn(β_j) = -1,
    -- contradicting N(t)/F(t) ≥ 1 eventually!
    have hevent := saturated_eventual_sign hm P_N r 1 hr_anti (Or.inr rfl)
      (fun i _ => (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
      ((Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
      j hj_lt hβj_neg.ne hsc
    simp only [↓reduceIte] at hevent
    obtain ⟨t, ht1, ht2⟩ := (hevent.and htail).exists
    have hNt_pos : 0 < N t := by
      have hF : 0 < F t := exponentialMixture_pos (r := r) ha t
      exact (le_div_iff₀ hF).mp ht2 |> fun h => lt_of_lt_of_le hF (by linarith)
    have hprod_neg : (P_N j).coeff 1 * N t < 0 := mul_neg_of_neg_of_pos hβj_neg hNt_pos
    change 0 < (P_N j).coeff 1 * N t at ht1
    linarith
  · -- Case 2: B_{m-1} = 0 ⇒ block m-1 of N has degree 0 (P_N (m-1) = C (b_{m-1}))!
    let last : Fin m := ⟨m - 1, by omega⟩
    have hPlast : P_N last = Polynomial.C (b last) := by simp [P_N, last, hBm_zero]
    rcases lt_trichotomy (b last) 0 with hbm_neg | hbm_zero | hbm_pos
    · -- Subcase 2c: b_{m-1} < 0 ⇒ N has eventual sign -1, contradicting Lemma 3 with d_last = 0!
      have hsc := hsign_of_not_bound (2 * m - 3) hZ_ge_2m2
      have hsc' : HasAtLeastSignChanges N (2 * m - 2 + 0) := by
        simpa [show 2 * m - 3 + 1 = 2 * m - 2 + 0 by omega] using hsc
      have hevent := saturated_eventual_sign hm P_N r 0 hr_anti (Or.inl rfl)
        (fun i _ => (Polynomial.natDegree_sub_le _ _).trans
          (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
        (by rw [hPlast]; simp)
        j hj_lt hβj_neg.ne hsc'
      simp only [zero_ne_one, ↓reduceIte] at hevent
      -- On the other hand, N(t) / e^{-r_{m-1} t} → b_{m-1} < 0, so N(t) < 0 eventually!
      have hfast : ∀ i ∈ Finset.univ.erase last, 0 < r i - r last := fun i hi =>
        sub_pos.mpr (hr_anti (by
          have hne : i ≠ last := (Finset.mem_erase.mp hi).1
          have := i.2; have : i.1 ≠ m - 1 := fun h => hne (Fin.ext h)
          simp [Fin.lt_def, last]; omega))
      have hN_neg : ∀ᶠ t in atTop, N t < 0 := by
        have hlim : Tendsto (fun t => N t / Real.exp (-r last * t)) atTop (𝓝 (b last)) := by
          have hsplit : ∀ t, N t / Real.exp (-r last * t) =
              b last + ∑ i ∈ Finset.univ.erase last, (b i - a i * B i * t) * Real.exp (-(r i - r last) * t) := by
            intro t; unfold N contactTangentExpPoly expPoly
            rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ last), add_div, add_comm]
            congr 1
            · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
                last, hBm_zero, mul_zero, zero_mul, sub_zero]
              exact mul_div_cancel_right₀ _ (Real.exp_pos _).ne'
            · rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
              have hexp : Real.exp (-r i * t) / Real.exp (-r last * t) = Real.exp (-(r i - r last) * t) := by
                rw [← Real.exp_sub]; congr 1; ring
              rw [mul_div_assoc, hexp]
          have hrem : Tendsto (fun t => ∑ i ∈ Finset.univ.erase last,
              (b i - a i * B i * t) * Real.exp (-(r i - r last) * t)) atTop (𝓝 0) :=
            hsum_tend_zero (Finset.univ.erase last) _ fun i hi => by
              have h1 : Tendsto (fun t => b i * Real.exp (-(r i - r last) * t)) atTop (𝓝 0) := by
                have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
                  (tendsto_id.const_mul_atTop (hfast i hi))).const_mul (b i)
                rw [mul_zero] at h
                exact h.congr fun t => by dsimp only [Function.comp_apply, id_eq]; rw [neg_mul]
              have h2 : Tendsto (fun t => (a i * B i) * (t * Real.exp (-(r i - r last) * t))) atTop (𝓝 0) := by
                have hb := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
                  (tendsto_id.const_mul_atTop (hfast i hi))).const_mul (r i - r last)⁻¹
                rw [mul_zero] at hb
                have hb' : Tendsto (fun t => t * Real.exp (-(r i - r last) * t)) atTop (𝓝 0) :=
                  hb.congr fun t => by dsimp; rw [pow_one, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hfast i hi).ne', one_mul, neg_mul]
                simpa using hb'.const_mul (a i * B i)
              have hsub := h1.sub h2; rw [sub_zero] at hsub
              exact hsub.congr fun t => by ring
          simpa [add_zero] using (tendsto_const_nhds.add hrem).congr fun t => (hsplit t).symm
        filter_upwards [hlim.eventually (gt_mem_nhds hbm_neg)] with t ht
        exact (div_neg_iff.mp ht).resolve_left (fun h => not_lt_of_gt (Real.exp_pos _) h.2) |>.1
      obtain ⟨t, ht1, ht2⟩ := (hevent.and hN_neg).exists
      have hpos_coeff : 0 < -(P_N j).coeff 1 := neg_pos.mpr hβj_neg
      have hprod_neg : -(P_N j).coeff 1 * N t < 0 := mul_neg_of_pos_of_neg hpos_coeff ht2
      change 0 < -(P_N j).coeff 1 * N t at ht1
      linarith
    · -- Subcase 2a: b_{m-1} = 0 ⇒ last block vanishes, so N has ≤ 2*(m-1) - 1 = 2*m - 3 zeros!
      have hN_2m3 : HasAtMostPosZerosWithMult N (2 * m - 3) := by
        let P' : Fin (m - 1) → Polynomial ℝ := fun i => P_N ⟨i.1, by omega⟩
        let r' : Fin (m - 1) → ℝ := fun i => r ⟨i.1, by omega⟩
        have hEq : N = expPoly P' r' := by
          ext t; unfold N contactTangentExpPoly expPoly
          rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ last)]
          have hlast0 : (P_N last).eval t * Real.exp (-r last * t) = 0 := by rw [hPlast, hbm_zero]; simp
          rw [hlast0, add_zero]
          refine Finset.sum_bij (fun i _ => (⟨i.1, by
            have hne : i ≠ last := (Finset.mem_erase.mp (by assumption)).1
            have := i.2; have : i.1 ≠ m - 1 := fun h => hne (Fin.ext h); omega⟩ : Fin (m - 1)))
            (by simp) (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin (m - 1) → ℕ) h))
            (fun k _ => ⟨⟨k.1, by omega⟩, Finset.mem_erase.mpr
              ⟨fun h => by have := congrArg Fin.val h; dsimp [last] at this; omega, Finset.mem_univ _⟩, rfl⟩)
            (fun _ _ => rfl)
        rw [hEq]
        have hP'j : P' ⟨j.1, hj_lt⟩ ≠ 0 := by
          intro h0; have hc1 := congrArg (fun P => P.coeff 1) h0
          change (P_N j).coeff 1 = 0 at hc1; exact hβj_neg.ne hc1
        have hb := expPoly_zero_count_le P' r' (fun _ => 1)
          (fun _ _ h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) (hr_anti.injective h)))
          (fun i => (Polynomial.natDegree_sub_le _ _).trans
            (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
          ⟨⟨j.1, hj_lt⟩, hP'j⟩
        simpa [Finset.sum_const, Finset.card_fin, show (m - 1) * 2 - 1 = 2 * m - 3 by omega] using hb
      exact hZ_ge_2m2 (hZ_from_N (2 * m - 3) hN_2m3)
    · -- Subcase 2b: b_{m-1} > 0 ⇒ N(t)/F(t) → b_{m-1}/a_{m-1} > 0 ⇒ Z has ≥ 2*m - 1 zeros,
      -- contradicting Lemma 1(1) with d_last = 0 (at most 2*m - 2 zeros)!
      have hfast : ∀ i ∈ Finset.univ.erase last, 0 < r i - r last := fun i hi =>
        sub_pos.mpr (hr_anti (by
          have hne : i ≠ last := (Finset.mem_erase.mp hi).1
          have := i.2; have : i.1 ≠ m - 1 := fun h => hne (Fin.ext h)
          simp [Fin.lt_def, last]; omega))
      have htail : ∀ᶠ t in atTop, (b last / a last) / 2 ≤ N t / F t := by
        have hlim : Tendsto (fun t => N t / F t) atTop (𝓝 (b last / a last)) := by
          have hnum : Tendsto (fun t => N t / Real.exp (-r last * t)) atTop (𝓝 (b last)) := by
            have hsplit : ∀ t, N t / Real.exp (-r last * t) =
                b last + ∑ i ∈ Finset.univ.erase last, (b i - a i * B i * t) * Real.exp (-(r i - r last) * t) := by
              intro t; unfold N contactTangentExpPoly expPoly
              rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ last), add_div, add_comm]
              congr 1
              · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
                  last, hBm_zero, mul_zero, zero_mul, sub_zero]
                exact mul_div_cancel_right₀ _ (Real.exp_pos _).ne'
              · rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun i _ => ?_
                simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
                have hexp : Real.exp (-r i * t) / Real.exp (-r last * t) = Real.exp (-(r i - r last) * t) := by
                  rw [← Real.exp_sub]; congr 1; ring
                rw [mul_div_assoc, hexp]
            have hrem : Tendsto (fun t => ∑ i ∈ Finset.univ.erase last,
                (b i - a i * B i * t) * Real.exp (-(r i - r last) * t)) atTop (𝓝 0) :=
              hsum_tend_zero (Finset.univ.erase last) _ fun i hi => by
                have h1 : Tendsto (fun t => b i * Real.exp (-(r i - r last) * t)) atTop (𝓝 0) := by
                  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
                    (tendsto_id.const_mul_atTop (hfast i hi))).const_mul (b i)
                  rw [mul_zero] at h
                  exact h.congr fun t => by dsimp only [Function.comp_apply, id_eq]; rw [neg_mul]
                have h2 : Tendsto (fun t => (a i * B i) * (t * Real.exp (-(r i - r last) * t))) atTop (𝓝 0) := by
                  have hb := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
                    (tendsto_id.const_mul_atTop (hfast i hi))).const_mul (r i - r last)⁻¹
                  rw [mul_zero] at hb
                  have hb' : Tendsto (fun t => t * Real.exp (-(r i - r last) * t)) atTop (𝓝 0) :=
                    hb.congr fun t => by dsimp; rw [pow_one, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hfast i hi).ne', one_mul, neg_mul]
                  simpa using hb'.const_mul (a i * B i)
                have hsub := h1.sub h2; rw [sub_zero] at hsub
                exact hsub.congr fun t => by ring
            simpa [add_zero] using (tendsto_const_nhds.add hrem).congr fun t => (hsplit t).symm
          have hden : Tendsto (fun t => F t / Real.exp (-r last * t)) atTop (𝓝 (a last)) := by
            have hsplit : ∀ t, F t / Real.exp (-r last * t) =
                a last + ∑ i ∈ Finset.univ.erase last, a i * Real.exp (-(r i - r last) * t) := by
              intro t; dsimp [F]; rw [exponentialMixture_factor last (ha last)]
              field_simp [(Real.exp_pos (-r last * t)).ne']; unfold mixtureRatio; rw [mul_add, mul_one, Finset.mul_sum]
              refine congrArg (a last + ·) (Finset.sum_congr rfl fun i _ => ?_)
              rw [show -(t * (r i - r last)) = -(r i - r last) * t by ring]
              field_simp [(ha last).ne']
            have hrem : Tendsto (fun t => ∑ i ∈ Finset.univ.erase last,
                a i * Real.exp (-(r i - r last) * t)) atTop (𝓝 0) :=
              hsum_tend_zero (Finset.univ.erase last) _ fun i hi => by
                have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
                  (tendsto_id.const_mul_atTop (hfast i hi))).const_mul (a i)
                rw [mul_zero] at h
                exact h.congr fun t => by dsimp only [Function.comp_apply, id_eq]; rw [neg_mul]
            simpa [add_zero] using (tendsto_const_nhds.add hrem).congr fun t => (hsplit t).symm
          exact (hnum.div hden (ha last).ne').congr fun t => div_div_div_cancel_right₀ (Real.exp_pos (-r last * t)).ne' (N t) (F t)
        exact (hlim.eventually (lt_mem_nhds (half_lt_self (div_pos hbm_pos (ha last))))).mono fun _ h => h.le
      have hnot2m2 := hZ_ge_2m1_of_pos_tail ((b last / a last) / 2) (half_pos (div_pos hbm_pos (ha last))) htail
      -- Yet N has d_last = 0, so at most 2*m - 2 zeros!
      have hN_2m2 : HasAtMostPosZerosWithMult N (2 * m - 2) := by
        let d : Fin m → ℕ := fun i => if i = last then 0 else 1
        have hsum_d : (∑ i : Fin m, (d i + 1)) - 1 = 2 * m - 2 := by
          rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ last)]
          have hrest : ∑ i ∈ Finset.univ.erase last, (d i + 1) = 2 * (m - 1) := by
            calc ∑ i ∈ Finset.univ.erase last, (d i + 1)
                = ∑ _i ∈ Finset.univ.erase last, 2 := Finset.sum_congr rfl fun i hi => by
                    simp [d, (Finset.mem_erase.mp hi).1]
              _ = 2 * (m - 1) := by
                    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
                    simp [mul_comm]
          rw [hrest]; simp [d]; omega
        rw [← hsum_d]
        refine expPoly_zero_count_le P_N r d hr_anti.injective (fun i => ?_) ⟨j, fun h0 => by
          have hc1 := congrArg (fun P => P.coeff 1) h0; simp at hc1; exact hβj_neg.ne hc1⟩
        dsimp [d]; split_ifs with hi
        · subst hi; rw [hPlast]; simp
        · exact (Polynomial.natDegree_sub_le _ _).trans
            (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
      exact hnot2m2 (hZ_from_N (2 * m - 2) hN_2m2)

end InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity

import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Mixture
import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Tower

/-! Score moments, degradation, and information versus estimation error for finite mixtures. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.TwoWayRelayStrictConverse

variable {M : Type*} [Fintype M] {n : ℕ} {p : M → ℝ} {a : M → V n}

/-! ### Moments of the score -/

lemma exp_nsq_gd {θ : ℝ} (hθ : θ < 1 / 2) (z : V n) :
    Real.exp (θ * nsq z) * gd 1 z =
      Real.exp (-(n / 2 * Real.log (1 - 2 * θ))) * gd (1 - 2 * θ)⁻¹ z := by
  have h1 : 0 < 1 - 2 * θ := by linarith
  have hv : 0 < (1 - 2 * θ)⁻¹ := inv_pos.mpr h1
  refine Real.log_injOn_pos (Set.mem_Ioi.mpr (mul_pos (Real.exp_pos _) (gd_pos one_pos _)))
    (Set.mem_Ioi.mpr (mul_pos (Real.exp_pos _) (gd_pos hv _))) ?_
  change Real.log (Real.exp (θ * nsq z) * gd 1 z) =
    Real.log (Real.exp (-(n / 2 * Real.log (1 - 2 * θ))) * gd (1 - 2 * θ)⁻¹ z)
  rw [Real.log_mul (Real.exp_pos _).ne' (gd_pos one_pos _).ne',
    Real.log_mul (Real.exp_pos _).ne' (gd_pos hv _).ne', Real.log_exp, Real.log_exp,
    log_gd one_pos, log_gd hv]
  unfold lz
  rw [mul_one, Real.log_mul (by positivity) hv.ne', Real.log_inv]
  field_simp
  ring

/-- Exponential moment of `|Z|²`. -/
lemma lintegral_exp_nsq {θ : ℝ} (hθ : θ < 1 / 2) :
    ∫⁻ z : V n, ENNReal.ofReal (Real.exp (θ * nsq z)) ∂(gam n 1) =
      ENNReal.ofReal (Real.exp (-(n / 2 * Real.log (1 - 2 * θ)))) := by
  have h1 : 0 < 1 - 2 * θ := by linarith
  have hv : 0 < (1 - 2 * θ)⁻¹ := inv_pos.mpr h1
  rw [lintegral_gam one_pos (by fun_prop)]
  have h2 : ∀ z : V n, ENNReal.ofReal (Real.exp (θ * nsq z)) * ENNReal.ofReal (gd 1 z) =
      ENNReal.ofReal (Real.exp (-(n / 2 * Real.log (1 - 2 * θ)))) *
        ENNReal.ofReal (gd (1 - 2 * θ)⁻¹ (z - 0)) := fun z => by
    rw [sub_zero, ← ENNReal.ofReal_mul (Real.exp_pos _).le, exp_nsq_gd hθ,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp only [h2]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_gd_shift hv, mul_one]

/-- Averages over the mixture of posterior averages of functions of `u - a_m`. -/
lemma lintegral_post_avg (hp : Wts p) {g : V n → ℝ} (hg : Measurable g) (h0 : ∀ z, 0 ≤ g z) :
    ∑ m, ENNReal.ofReal (p m) *
        ∫⁻ z, ENNReal.ofReal (∑ k, rw' p a k (a m + z) * g (a m + z - a k)) ∂(gam n 1) =
      ∫⁻ z, ENNReal.ofReal (g z) ∂(gam n 1) := by
  have hm : Measurable fun u => ENNReal.ofReal (∑ k, rw' p a k u * g (u - a k)) := by
    fun_prop
  have h1 := lintegral_mix (a := a) hp hm
  rw [← h1]
  have h2 : ∀ u, ENNReal.ofReal (∑ k, rw' p a k u * g (u - a k)) * ENNReal.ofReal (mix p a u) =
      ∑ k, ENNReal.ofReal (p k) * (ENNReal.ofReal (g (u - a k)) * ENNReal.ofReal (gd 1 (u - a k))) := by
    intro u
    rw [← ENNReal.ofReal_mul (Finset.sum_nonneg fun k _ => mul_nonneg (hp.rw_pos k u).le (h0 _)),
      Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (hp.rw_pos k u).le (h0 _)) (hp.mix_pos u).le]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← ENNReal.ofReal_mul (h0 _), ← ENNReal.ofReal_mul (hp.pos k).le]
    congr 1
    have := hp.mix_mul_rw (a := a) k u
    linear_combination g (u - a k) * this
  simp only [h2]
  rw [lintegral_finsetSum _ fun k _ => by fun_prop]
  have h3 : ∀ k, ∫⁻ u, ENNReal.ofReal (p k) *
      (ENNReal.ofReal (g (u - a k)) * ENNReal.ofReal (gd 1 (u - a k))) =
      ENNReal.ofReal (p k) * ∫⁻ z, ENNReal.ofReal (g z) ∂(gam n 1) := by
    intro k
    rw [lintegral_const_mul _ (by fun_prop)]
    have hgk : Measurable fun u => ENNReal.ofReal (g (u - a k)) := by fun_prop
    have h4 := lintegral_gam_shift one_pos hgk (a k)
    simp only [add_sub_cancel_left] at h4
    rw [h4]
  simp only [h3, ← Finset.sum_mul, sum_ofReal_wts hp, one_mul]

/-- Mean squared score. -/
lemma lintegral_nsq_score (hp : Wts p) :
    ∑ m, ENNReal.ofReal (p m) * ∫⁻ z, ENNReal.ofReal (nsq (score p a (a m + z))) ∂(gam n 1) ≤
      ENNReal.ofReal n := by
  have h := lintegral_post_avg (a := a) hp (g := nsq) measurable_nsq nsq_nonneg
  rw [lintegral_nsq_gam zero_le_one, mul_one] at h
  rw [← h]
  gcongr with m _ z
  exact hp.nsq_score_le _

/-- Exponential moment of the squared score. -/
lemma lintegral_exp_score (hp : Wts p) {θ : ℝ} (h0 : 0 ≤ θ) (hθ : θ < 1 / 2) :
    ∑ m, ENNReal.ofReal (p m) *
        ∫⁻ z, ENNReal.ofReal (Real.exp (θ * nsq (score p a (a m + z)))) ∂(gam n 1) ≤
      ENNReal.ofReal (Real.exp (-(n / 2 * Real.log (1 - 2 * θ)))) := by
  have h := lintegral_post_avg (a := a) hp (g := fun z => Real.exp (θ * nsq z)) (by fun_prop)
    fun z => (Real.exp_pos _).le
  rw [lintegral_exp_nsq hθ] at h
  rw [← h]
  gcongr with m _ z
  exact hp.exp_score_le h0 _

lemma integrable_nsq_score (hp : Wts p) (m : M) :
    Integrable (fun z => nsq (score p a (a m + z))) (gam n 1) := by
  have hm : Measurable fun z => nsq (score p a (a m + z)) := by fun_prop
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => nsq_nonneg _)]
  have h := lintegral_nsq_score (a := a) hp
  have h1 := (Finset.single_le_sum (f := fun m => ENNReal.ofReal (p m) *
    ∫⁻ z, ENNReal.ofReal (nsq (score p a (a m + z))) ∂(gam n 1)) (fun _ _ => zero_le)
    (Finset.mem_univ m)).trans h
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  simp only [hc] at h1
  rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hp.pos m)).ne'] at h1
  exact absurd h1 (by simp)

lemma sum_nsq_score_le (hp : Wts p) :
    ∑ m, p m * ∫ z, nsq (score p a (a m + z)) ∂(gam n 1) ≤ n := by
  have h := lintegral_nsq_score (a := a) hp
  have h1 : ∑ m, ENNReal.ofReal (p m) *
      ∫⁻ z, ENNReal.ofReal (nsq (score p a (a m + z))) ∂(gam n 1) =
      ENNReal.ofReal (∑ m, p m * ∫ z, nsq (score p a (a m + z)) ∂(gam n 1)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun m _ =>
      mul_nonneg (hp.pos m).le (integral_nonneg fun z => nsq_nonneg _)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ENNReal.ofReal_mul (hp.pos m).le, ofReal_integral_eq_lintegral_ofReal
      (integrable_nsq_score hp m) (ae_of_all _ fun z => nsq_nonneg _)]
  rw [h1] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg n)).mp h

/-! ### Degradation -/

/-- `Σ p_m E log X_m ≤ 0` as soon as `Σ p_m E X_m ≤ 1`. -/
lemma sum_log_nonpos (hp : Wts p) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : M → Ω → ℝ} (hX : ∀ m, Measurable (X m)) (h0 : ∀ m ω, 0 < X m ω)
    (hi : ∀ m, Integrable (fun ω => Real.log (X m ω)) μ)
    (h1 : ∑ m, ENNReal.ofReal (p m) * ∫⁻ ω, ENNReal.ofReal (X m ω) ∂μ ≤ 1) :
    ∑ m, p m * ∫ ω, Real.log (X m ω) ∂μ ≤ 0 := by
  have hXi : ∀ m, Integrable (X m) μ := fun m => by
    refine ⟨(hX m).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => (h0 m ω).le)]
    have h2 := (Finset.single_le_sum (f := fun m => ENNReal.ofReal (p m) *
      ∫⁻ ω, ENNReal.ofReal (X m ω) ∂μ) (fun _ _ => zero_le) (Finset.mem_univ m)).trans h1
    by_contra hc
    rw [not_lt, top_le_iff] at hc
    simp only [hc] at h2
    rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hp.pos m)).ne'] at h2
    exact absurd h2 (by simp)
  have h3 : ∑ m, p m * ∫ ω, X m ω ∂μ ≤ 1 := by
    have e : ∑ m, ENNReal.ofReal (p m) * ∫⁻ ω, ENNReal.ofReal (X m ω) ∂μ =
        ENNReal.ofReal (∑ m, p m * ∫ ω, X m ω ∂μ) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun m _ =>
        mul_nonneg (hp.pos m).le (integral_nonneg fun ω => (h0 m ω).le)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [ENNReal.ofReal_mul (hp.pos m).le, ofReal_integral_eq_lintegral_ofReal (hXi m)
        (ae_of_all _ fun ω => (h0 m ω).le)]
    rw [e] at h1
    exact ENNReal.ofReal_le_one.mp h1
  calc ∑ m, p m * ∫ ω, Real.log (X m ω) ∂μ ≤ ∑ m, p m * (∫ ω, X m ω ∂μ - 1) := by
        refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (hp.pos m).le
        have h4 : ∫ ω, (X m ω - 1) ∂μ = ∫ ω, X m ω ∂μ - 1 := by
          rw [integral_sub (hXi m) (integrable_const _)]; simp
        rw [← h4]
        exact integral_mono (hi m) ((hXi m).fun_sub (integrable_const _)) fun ω =>
          Real.log_le_sub_one_of_pos (h0 m ω)
    _ = ∑ m, p m * ∫ ω, X m ω ∂μ - 1 := by
        simp only [mul_sub, Finset.sum_sub_distrib, mul_one, hp.sum]
    _ ≤ 0 := by linarith

/-- **Degradation**: shrinking the centres loses information. -/
theorem info_smul_le (hp : Wts p) (s : M → V n) {c : ℝ} (h0 : 0 < c) (h1 : c ≤ 1) :
    info p (fun m => c • s m) ≤ info p s := by
  set l := √(1 - c ^ 2) / c with hl
  have hc2 : 0 ≤ 1 - c ^ 2 := by nlinarith
  have hl2 : (√(1 + l ^ 2))⁻¹ = c := by
    have : 1 + l ^ 2 = (c⁻¹) ^ 2 := by
      rw [hl, div_pow, Real.sq_sqrt hc2]; field_simp; ring
    rw [this, Real.sqrt_sq (inv_pos.mpr h0).le, inv_inv]
  have hrot := mp_rot (n := n) l
  rw [hl2] at hrot
  set τ : V n × V n → V n := fun q => c • (q.1 + l • q.2) with hτ
  have hτm : Measurable τ := by fun_prop
  let X : M → V n × V n → ℝ := fun m q =>
    mix p s (s m + q.1) * gd 1 (τ q) / (gd 1 q.1 * mix p (fun m => c • s m) (c • s m + τ q))
  have hXm : ∀ m, Measurable (X m) := fun m => by fun_prop
  have hXp : ∀ m q, 0 < X m q := fun m q => div_pos (mul_pos (hp.mix_pos _) (gd_pos one_pos _))
    (mul_pos (gd_pos one_pos _) (hp.mix_pos _))
  have i1 : ∀ m, Integrable (fun q : V n × V n => Real.log (mix p s (s m + q.1)))
      ((gam n 1).prod (gam n 1)) := fun m =>
    measurePreserving_fst.integrable_comp_of_integrable (integrable_log_mix hp s (s m))
  have i2 : Integrable (fun q : V n × V n => Real.log (gd 1 q.1)) ((gam n 1).prod (gam n 1)) :=
    measurePreserving_fst.integrable_comp_of_integrable integrable_log_gd
  have i3 : Integrable (fun q => Real.log (gd 1 (τ q))) ((gam n 1).prod (gam n 1)) :=
    hrot.integrable_comp_of_integrable integrable_log_gd
  have i4 : ∀ m, Integrable (fun q => Real.log (mix p (fun m => c • s m) (c • s m + τ q)))
      ((gam n 1).prod (gam n 1)) := fun m =>
    hrot.integrable_comp_of_integrable (integrable_log_mix hp (fun m => c • s m) (c • s m))
  have hlog : ∀ m q, Real.log (X m q) = (Real.log (mix p s (s m + q.1)) + Real.log (gd 1 (τ q))) -
      (Real.log (gd 1 q.1) + Real.log (mix p (fun m => c • s m) (c • s m + τ q))) := fun m q => by
    simp only [X]
    rw [Real.log_div (mul_pos (hp.mix_pos _) (gd_pos one_pos _)).ne'
      (mul_pos (gd_pos one_pos _) (hp.mix_pos _)).ne',
      Real.log_mul (hp.mix_pos _).ne' (gd_pos one_pos _).ne',
      Real.log_mul (gd_pos one_pos _).ne' (hp.mix_pos _).ne']
  have hE : ∑ m, ENNReal.ofReal (p m) *
      ∫⁻ q, ENNReal.ofReal (X m q) ∂((gam n 1).prod (gam n 1)) ≤ 1 := by
    have h2 : ∀ m, ENNReal.ofReal (p m) *
        ∫⁻ q, ENNReal.ofReal (X m q) ∂((gam n 1).prod (gam n 1)) =
        ∫⁻ w, ∫⁻ y, ENNReal.ofReal (mix p s y) *
          ENNReal.ofReal (rw' p (fun m => c • s m) m (c • (y + l • w))) ∂volume ∂(gam n 1) := by
      intro m
      rw [lintegral_prod_symm _ (hXm m).ennreal_ofReal.aemeasurable,
        ← lintegral_const_mul _ (hXm m).ennreal_ofReal.lintegral_prod_left']
      refine lintegral_congr fun w => ?_
      have hY : Measurable fun y => ENNReal.ofReal (X m (y - s m, w)) := by fun_prop
      have h3 := lintegral_gam_shift one_pos hY (s m)
      simp only [add_sub_cancel_left] at h3
      rw [h3, ← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr fun y => ?_
      rw [← ENNReal.ofReal_mul (hXp _ _).le, ← ENNReal.ofReal_mul (hp.pos m).le,
        ← ENNReal.ofReal_mul (hp.mix_pos _).le]
      congr 1
      have e1 : c • s m + τ (y - s m, w) = c • (y + l • w) := by
        simp only [hτ, ← smul_add]; congr 1; abel
      have e2 : τ (y - s m, w) = c • (y + l • w) - c • s m := by rw [← e1]; abel
      simp only [X, rw', e1, e2, add_sub_cancel]
      have g1 := (gd_pos one_pos (y - s m)).ne'
      have g2 := (hp.mix_pos (a := fun m => c • s m) (c • (y + l • w))).ne'
      field_simp
    simp only [h2]
    rw [← lintegral_finsetSum _ fun m _ => by
      have : Measurable fun q : V n × V n => ENNReal.ofReal (mix p s q.2) *
          ENNReal.ofReal (rw' p (fun m => c • s m) m (c • (q.2 + l • q.1))) := by fun_prop
      exact this.lintegral_prod_right']
    have h4 : ∀ w : V n, ∑ m, ∫⁻ y, ENNReal.ofReal (mix p s y) *
          ENNReal.ofReal (rw' p (fun m => c • s m) m (c • (y + l • w))) = 1 := by
      intro w
      rw [← lintegral_finsetSum _ fun m _ => by fun_prop]
      have h5 : ∀ y, ∑ m, ENNReal.ofReal (mix p s y) *
          ENNReal.ofReal (rw' p (fun m => c • s m) m (c • (y + l • w))) =
          1 * ENNReal.ofReal (mix p s y) := fun y => by
        rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun m _ => (hp.rw_pos _ _).le,
          hp.rw_sum, ENNReal.ofReal_one, mul_comm]
      simp only [h5]
      rw [lintegral_mix hp measurable_const]
      simp [sum_ofReal_wts hp]
    simp only [h4]; simp
  have key := sum_log_nonpos hp hXm hXp (fun m => by
    simp only [hlog]; exact ((i1 m).fun_add i3).fun_sub (i2.fun_add (i4 m))) hE
  have hval : ∀ m, ∫ q, Real.log (X m q) ∂((gam n 1).prod (gam n 1)) =
      ∫ z, (Real.log (gd 1 z) - Real.log (mix p (fun m => c • s m) (c • s m + z))) ∂(gam n 1) -
      ∫ z, (Real.log (gd 1 z) - Real.log (mix p s (s m + z))) ∂(gam n 1) := by
    intro m
    simp only [hlog]
    rw [integral_sub ((i1 m).fun_add i3) (i2.fun_add (i4 m)), integral_add (i1 m) i3,
      integral_add i2 (i4 m),
      mp_integral measurePreserving_fst (g := fun z => Real.log (mix p s (s m + z))) (by fun_prop),
      mp_integral measurePreserving_fst (g := fun z : V n => Real.log (gd 1 z)) (by fun_prop),
      mp_integral hrot (g := fun z : V n => Real.log (gd 1 z)) (by fun_prop),
      mp_integral hrot (g := fun z => Real.log (mix p (fun m => c • s m) (c • s m + z)))
        (by fun_prop),
      integral_sub integrable_log_gd (integrable_log_mix hp _ _),
      integral_sub integrable_log_gd (integrable_log_mix hp _ _)]
    ring
  simp only [hval, mul_sub, Finset.sum_sub_distrib] at key
  unfold info
  linarith

/-! ### Information and estimation error -/

/-- Posterior variance of the centre at the point `u`. -/
noncomputable def pvar (p : M → ℝ) (a : M → V n) (u : V n) : ℝ :=
  ∑ k, rw' p a k u * nsq (a k - mbar p a u)

lemma pvar_nonneg (hp : Wts p) (u : V n) : 0 ≤ pvar p a u :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hp.rw_pos k u).le (nsq_nonneg _)

lemma pvar_add (hp : Wts p) (u : V n) :
    pvar p a u + nsq (mbar p a u) = ∑ k, rw' p a k u * nsq (a k) := by
  have h := Wts.var_le (fun m => (hp.rw_pos (a := a) m u).le) (hp.rw_sum u) a 0
  simp only [sub_zero] at h
  exact h

@[fun_prop] lemma measurable_pvar : Measurable (pvar p a) := by unfold pvar; fun_prop

/-- Relative density of the mixture with respect to the standard Gaussian law. -/
noncomputable def rden (p : M → ℝ) (a : M → V n) (u : V n) : ℝ :=
  ∑ m, p m * Real.exp (dot (a m) u - nsq (a m) / 2)

lemma exp_mul_gd (c u : V n) : Real.exp (dot c u - nsq c / 2) * gd 1 u = gd 1 (u - c) := by
  have e : Real.exp (-nsq (u - c) / (2 * 1)) = Real.exp (dot c u - nsq c / 2) *
      Real.exp (-nsq u / (2 * 1)) := by
    rw [← Real.exp_add]; congr 1; rw [nsq_sub, dot_comm]; ring
  unfold gd
  rw [e]; ring

lemma rden_mul_gd (u : V n) : rden p a u * gd 1 u = mix p a u := by
  unfold rden mix
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_assoc]
  congr 1
  exact exp_mul_gd (a m) u

lemma hasFDerivAt_dot (c u : V n) : HasFDerivAt (fun x : V n => dot c x)
    (∑ i, c i • (ContinuousLinearMap.proj i : V n →L[ℝ] ℝ)) u := by
  unfold dot
  refine HasFDerivAt.fun_sum fun i _ => ?_
  exact ((ContinuousLinearMap.proj i : V n →L[ℝ] ℝ).hasFDerivAt).const_mul (c i)

lemma contDiff_rden : ContDiff ℝ (⊤ : ℕ∞) (rden p a) := by
  unfold rden dot
  fun_prop

lemma fderiv_rden (hp : Wts p) (u : V n) (i : Fin n) :
    fderiv ℝ (rden p a) u (Pi.single i 1) = rden p a u * mbar p a u i := by
  have h1 : HasFDerivAt (rden p a) (∑ m, p m • (Real.exp (dot (a m) u - nsq (a m) / 2) •
      ∑ i, a m i • (ContinuousLinearMap.proj i : V n →L[ℝ] ℝ))) u := by
    unfold rden
    exact HasFDerivAt.fun_sum fun m _ =>
      (((hasFDerivAt_dot (a m) u).sub_const _).exp).const_mul _
  have hr : ∀ m, rden p a u * rw' p a m u = p m * Real.exp (dot (a m) u - nsq (a m) / 2) := by
    intro m
    have hg := gd_pos one_pos u
    have h2 := hp.mix_mul_rw (a := a) m u
    rw [← rden_mul_gd] at h2
    have h3 : gd 1 (u - a m) = Real.exp (dot (a m) u - nsq (a m) / 2) * gd 1 u :=
      (exp_mul_gd (a m) u).symm
    rw [h3] at h2
    apply mul_right_cancel₀ hg.ne'
    linear_combination h2
  rw [h1.fderiv]
  have h4 : ∀ m, (∑ j, a m j • (ContinuousLinearMap.proj j : V n →L[ℝ] ℝ)) (Pi.single i 1) =
      a m i := fun m => by
    simp [ContinuousLinearMap.sum_apply, Pi.single_apply]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at h4
  simp only [h4, mbar, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [← mul_assoc, ← hr m, mul_assoc]

/-- Integration against the relative density. -/
lemma integral_rden (hp : Wts p) {g : V n → ℝ} (hg : Measurable g)
    (hi : ∀ m, Integrable (fun z => g (a m + z)) (gam n 1)) :
    Integrable (fun u => rden p a u * g u) (gam n 1) ∧
      ∫ u, rden p a u * g u ∂(gam n 1) = ∑ m, p m * ∫ z, g (a m + z) ∂(gam n 1) := by
  have hrm : Measurable (rden p a) := contDiff_rden.continuous.measurable
  have hr0 : ∀ u, 0 ≤ rden p a u := fun u => Finset.sum_nonneg fun m _ =>
    mul_nonneg (hp.pos m).le (Real.exp_pos _).le
  have hM : mixM p a = (gam n 1).withDensity fun u => ((rden p a u).toNNReal : ℝ≥0∞) := by
    rw [gam_eq_withDensity one_pos, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
    unfold mixM
    congr 1
    funext u
    try simp only [Pi.mul_apply]
    change _ = _ * ENNReal.ofReal (rden p a u)
    rw [← ENNReal.ofReal_mul (gd_nonneg one_pos _), mul_comm, rden_mul_gd]
  have h1 := integral_mixM hp hg hi
  have h2 := integrable_mixM hp hg hi
  rw [hM] at h1 h2
  rw [integral_withDensity_eq_integral_smul (by fun_prop)] at h1
  rw [integrable_withDensity_iff_integrable_smul (by fun_prop)] at h2
  have e : ∀ u, (rden p a u).toNNReal • g u = rden p a u * g u := fun u => by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hr0 u), smul_eq_mul]
  simp only [e] at h1 h2
  exact ⟨h2, h1⟩

lemma integral_dot_gam (c : V n) :
    Integrable (fun z => dot c z) (gam n 1) ∧ ∫ z, dot c z ∂(gam n 1) = 0 := by
  have hi : Integrable (fun z => dot c z) (gam n 1) := by
    refine (((integrable_const (nsq c)).fun_add integrable_nsq_gam).div_const 2).mono'
      (Measurable.aestronglyMeasurable (by unfold dot; fun_prop)) (ae_of_all _ fun z => ?_)
    exact abs_dot_le _ _
  refine ⟨hi, ?_⟩
  have hneg : MeasurePreserving (fun z : V n => -z) (gam n 1) (gam n 1) := by
    have h : ∀ _ : Fin n, MeasurePreserving (fun t : ℝ => -t)
        (gaussianReal 0 (1 : ℝ).toNNReal) (gaussianReal 0 (1 : ℝ).toNNReal) := fun _ =>
      ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := (1 : ℝ).toNNReal)⟩
    exact measurePreserving_pi _ _ h
  have h := mp_integral hneg (g := fun z => dot c z) (by unfold dot; fun_prop)
  simp only [dot_neg_right, integral_neg] at h
  linarith

/-- **Information dominates half the estimation error** (from the logarithmic Sobolev
inequality). -/
theorem pvar_le_info (hL : GaussianLogSobolev) (hp : Wts p) (a : M → V n) :
    (∀ m, Integrable (fun z => pvar p a (a m + z)) (gam n 1)) ∧
      ∑ m, p m * ∫ z, pvar p a (a m + z) ∂(gam n 1) ≤ 2 * info p a := by
  -- uniform bounds
  set C := ∑ k, nsq (a k) with hC
  have hrle : ∀ k u, rw' p a k u ≤ 1 := fun k u => by
    rw [← hp.rw_sum (a := a) u]
    exact Finset.single_le_sum (f := fun k => rw' p a k u) (fun k _ => (hp.rw_pos k u).le)
      (Finset.mem_univ k)
  have hB : ∀ u, ∑ k, rw' p a k u * nsq (a k) ≤ C := fun u =>
    Finset.sum_le_sum fun k _ => by
      have := mul_le_mul_of_nonneg_right (hrle k u) (nsq_nonneg (a k)); linarith
  have hmb : ∀ u, nsq (mbar p a u) ≤ C := fun u => by
    have := pvar_add (a := a) hp u; have := pvar_nonneg (a := a) hp u; have := hB u; linarith
  have hpv : ∀ u, pvar p a u ≤ C := fun u => by
    have := pvar_add (a := a) hp u; have := nsq_nonneg (mbar p a u); have := hB u; linarith
  have ibd : ∀ {g : V n → ℝ} (_ : Measurable g) (_ : ∀ u, 0 ≤ g u) (_ : ∀ u, g u ≤ C) (m : M),
      Integrable (fun z => g (a m + z)) (gam n 1) := fun {g} hg h0 h1 m => by
    have hm : Measurable fun z => g (a m + z) := by fun_prop
    refine (integrable_const C).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]; exact h1 _
  have ipv := ibd (measurable_pvar (p := p) (a := a)) (pvar_nonneg hp) hpv
  have imb := ibd (g := fun u => nsq (mbar p a u)) (by fun_prop) (fun u => nsq_nonneg _) hmb
  refine ⟨ipv, ?_⟩
  have hrpos : ∀ u, 0 < rden p a u := fun u => by
    have h1 := hp.mix_pos (a := a) u
    rw [← rden_mul_gd] at h1
    exact pos_of_mul_pos_left h1 (gd_nonneg one_pos _)
  -- the logarithmic Sobolev inequality
  have hgrad : ∀ u, (∑ i, (fderiv ℝ (rden p a) u (Pi.single i 1)) ^ 2) / rden p a u =
      rden p a u * nsq (mbar p a u) := fun u => by
    simp only [fderiv_rden hp, mul_pow, ← Finset.mul_sum]
    rw [show ∑ i, mbar p a u i ^ 2 = nsq (mbar p a u) from rfl]
    have := (hrpos u).ne'
    field_simp
  obtain ⟨j0, e0⟩ := integral_rden (a := a) hp (g := fun _ => (1 : ℝ)) measurable_const
    fun m => integrable_const _
  simp only [mul_one, integral_const, probReal_univ, one_smul, smul_eq_mul, hp.sum] at j0 e0
  obtain ⟨j1, e1⟩ := integral_rden (a := a) hp (g := fun u => nsq (mbar p a u)) (by fun_prop) imb
  have hls := hL n (rden p a) contDiff_rden hrpos j0 e0 (by simp only [hgrad]; exact j1)
  simp only [hgrad] at hls
  rw [e1] at hls
  -- the entropy side
  have hlogr : ∀ u, Real.log (rden p a u) = Real.log (mix p a u) - Real.log (gd 1 u) := fun u => by
    rw [← rden_mul_gd, Real.log_mul (hrpos u).ne' (gd_pos one_pos _).ne']; ring
  have hshift : ∀ m, Integrable (fun z => Real.log (gd 1 (a m + z))) (gam n 1) ∧
      ∫ z, Real.log (gd 1 (a m + z)) ∂(gam n 1) =
        ∫ z : V n, Real.log (gd 1 z) ∂(gam n 1) - nsq (a m) / 2 := fun m => by
    obtain ⟨k1, k2⟩ := integral_dot_gam (a m)
    have e : ∀ z : V n, Real.log (gd 1 (a m + z)) =
        Real.log (gd 1 z) - (nsq (a m) / 2 + dot (a m) z) := fun z => by
      rw [log_gd one_pos, log_gd one_pos, nsq_add]; ring
    simp only [e]
    refine ⟨integrable_log_gd.fun_sub ((integrable_const _).fun_add k1), ?_⟩
    rw [integral_sub integrable_log_gd ((integrable_const _).fun_add k1),
      integral_add (integrable_const _) k1, k2]
    simp
  have hrm : Measurable (rden p a) := contDiff_rden.continuous.measurable
  obtain ⟨-, e2⟩ := integral_rden (a := a) hp (g := fun u => Real.log (rden p a u))
    hrm.log (fun m => by
      simp only [hlogr]; exact (integrable_log_mix hp a (a m)).fun_sub (hshift m).1)
  have e3 : ∀ m, ∫ z, Real.log (rden p a (a m + z)) ∂(gam n 1) =
      nsq (a m) / 2 - ∫ z, (Real.log (gd 1 z) - Real.log (mix p a (a m + z))) ∂(gam n 1) :=
    fun m => by
    simp only [hlogr]
    rw [integral_sub (integrable_log_mix hp a (a m)) (hshift m).1, (hshift m).2,
      integral_sub integrable_log_gd (integrable_log_mix hp a (a m))]
    ring
  rw [e2] at hls
  simp only [e3, mul_sub, Finset.sum_sub_distrib] at hls
  -- total second moment
  have hsec : ∑ m, p m * ∫ z, (∑ k, rw' p a k (a m + z) * nsq (a k)) ∂(gam n 1) =
      ∑ k, p k * nsq (a k) := by
    have ik : ∀ k m, Integrable (fun z => rw' p a k (a m + z)) (gam n 1) := fun k m => by
      have hm : Measurable fun z => rw' p a k (a m + z) := by fun_prop
      refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (hp.rw_pos _ _)]; exact hrle _ _
    have hk : ∀ k, ∑ m, p m * ∫ z, rw' p a k (a m + z) ∂(gam n 1) = p k := by
      intro k
      have hpr := isProb_mixM (a := a) hp
      rw [← integral_mixM (f := rw' p a k) hp (by fun_prop) (ik k),
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u => (hp.rw_pos k u).le)
          (measurable_rw k).aestronglyMeasurable]
      unfold mixM
      rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
      have h5 : ∀ u, ((fun u => ENNReal.ofReal (mix p a u)) * fun u =>
          ENNReal.ofReal (rw' p a k u)) u = ENNReal.ofReal (p k) * ENNReal.ofReal (gd 1 (u - a k)) :=
        fun u => by
          try simp only [Pi.mul_apply]
          rw [← ENNReal.ofReal_mul (hp.mix_pos u).le, hp.mix_mul_rw, ENNReal.ofReal_mul (hp.pos k).le]
      simp only [h5]
      rw [lintegral_const_mul _ (by fun_prop), lintegral_gd_shift one_pos, mul_one,
        ENNReal.toReal_ofReal (hp.pos k).le]
    have h6 : ∀ m, ∫ z, (∑ k, rw' p a k (a m + z) * nsq (a k)) ∂(gam n 1) =
        ∑ k, (∫ z, rw' p a k (a m + z) ∂(gam n 1)) * nsq (a k) := fun m => by
      rw [integral_finsetSum _ fun k _ => (ik k m).mul_const _]
      exact Finset.sum_congr rfl fun k _ => integral_mul_const _ _
    simp only [h6, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hk k, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hadd : ∀ m, ∫ z, (∑ k, rw' p a k (a m + z) * nsq (a k)) ∂(gam n 1) =
      ∫ z, pvar p a (a m + z) ∂(gam n 1) + ∫ z, nsq (mbar p a (a m + z)) ∂(gam n 1) := fun m => by
    rw [← integral_add (ipv m) (imb m)]
    exact integral_congr_ae (ae_of_all _ fun z => (pvar_add hp _).symm)
  simp only [hadd, mul_add, Finset.sum_add_distrib] at hsec
  have h7 : ∑ m, p m * (nsq (a m) / 2) = (∑ m, p m * nsq (a m)) / 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun m _ => by ring
  rw [h7] at hls
  unfold info
  linarith

end InfoTheory.PaperProofs.TwoWayRelayStrictConverse

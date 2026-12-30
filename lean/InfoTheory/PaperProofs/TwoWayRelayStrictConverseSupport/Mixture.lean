import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Gaussian

/-! Finite Gaussian mixtures: tangent inequality, scores and the information of a finite input. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.TwoWayRelayStrictConverse

variable {M : Type*} [Fintype M] {n : ℕ}

/-- Density of the Gaussian mixture with weights `p` and centres `a`. -/
noncomputable def mix (p : M → ℝ) (a : M → V n) (u : V n) : ℝ := ∑ m, p m * gd 1 (u - a m)

/-- Posterior weight of the component `m` at the point `u`. -/
noncomputable def rw' (p : M → ℝ) (a : M → V n) (m : M) (u : V n) : ℝ :=
  p m * gd 1 (u - a m) / mix p a u

/-- Posterior mean of the centre. -/
noncomputable def mbar (p : M → ℝ) (a : M → V n) (u : V n) : V n := ∑ m, rw' p a m u • a m

/-- Score of the mixture density. -/
noncomputable def score (p : M → ℝ) (a : M → V n) (u : V n) : V n := mbar p a u - u

/-- Strictly positive probability weights. -/
structure Wts (p : M → ℝ) : Prop where
  pos : ∀ m, 0 < p m
  sum : ∑ m, p m = 1

variable {p : M → ℝ} {a : M → V n}

@[fun_prop] lemma measurable_mix : Measurable (mix p a) := by unfold mix; fun_prop
@[fun_prop] lemma measurable_rw (m : M) : Measurable (rw' p a m) := by unfold rw'; fun_prop
@[fun_prop] lemma measurable_mbar : Measurable (mbar p a) := by unfold mbar; fun_prop
@[fun_prop] lemma measurable_score : Measurable (score p a) := by unfold score; fun_prop

namespace Wts

variable (hp : Wts p)
include hp

lemma nonempty : Nonempty M := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := hp.sum
  simp at this

lemma term_pos (m : M) (u : V n) : 0 < p m * gd 1 (u - a m) :=
  mul_pos (hp.pos m) (gd_pos one_pos _)

lemma term_le (m : M) (u : V n) : p m * gd 1 (u - a m) ≤ mix p a u :=
  Finset.single_le_sum (f := fun m => p m * gd 1 (u - a m))
    (fun m _ => (hp.term_pos m u).le) (Finset.mem_univ m)

lemma mix_pos (u : V n) : 0 < mix p a u := by
  obtain ⟨m⟩ := hp.nonempty
  exact (hp.term_pos m u).trans_le (hp.term_le m u)

lemma mix_le (u : V n) : mix p a u ≤ Real.exp (-lz n 1) := by
  calc mix p a u ≤ ∑ m, p m * Real.exp (-lz n 1) :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (gd_le one_pos _) (hp.pos m).le
    _ = _ := by rw [← Finset.sum_mul, hp.sum, one_mul]

lemma log_mix_le (u : V n) : Real.log (mix p a u) ≤ -lz n 1 := by
  have := Real.log_le_log (hp.mix_pos (a := a) u) (hp.mix_le u)
  rwa [Real.log_exp] at this

lemma le_log_mix (m : M) (u : V n) :
    Real.log (p m) - lz n 1 - nsq (u - a m) / 2 ≤ Real.log (mix p a u) := by
  have := Real.log_le_log (hp.term_pos (a := a) m u) (hp.term_le m u)
  rw [Real.log_mul (hp.pos m).ne' (gd_pos one_pos _).ne', log_gd one_pos] at this
  linarith

lemma rw_pos (m : M) (u : V n) : 0 < rw' p a m u := div_pos (hp.term_pos m u) (hp.mix_pos u)

lemma rw_sum (u : V n) : ∑ m, rw' p a m u = 1 := by
  unfold rw'; rw [← Finset.sum_div]; exact div_self (hp.mix_pos u).ne'

lemma mix_mul_rw (m : M) (u : V n) : mix p a u * rw' p a m u = p m * gd 1 (u - a m) := by
  unfold rw'; rw [mul_div_cancel₀ _ (hp.mix_pos u).ne']

omit hp in
/-- Variance decomposition around an arbitrary point. -/
lemma var_le {r : M → ℝ} (hr0 : ∀ m, 0 ≤ r m) (hr1 : ∑ m, r m = 1) (b : M → V n) (c : V n) :
    ∑ m, r m * nsq (b m - ∑ k, r k • b k) + nsq (∑ k, r k • b k - c) =
      ∑ m, r m * nsq (b m - c) := by
  set e := ∑ k, r k • b k with he
  have h1 : ∀ m, nsq (b m - c) = nsq (b m - e) + 2 * dot (b m - e) (e - c) + nsq (e - c) := by
    intro m; rw [← nsq_add]; congr 1; abel
  have h2 : ∑ m, r m * dot (b m - e) (e - c) = 0 := by
    have h3 : dot (∑ m, r m • (b m - e)) (e - c) = 0 := by
      have : ∑ m, r m • (b m - e) = 0 := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hr1, one_smul]
        rw [← he, sub_self]
      rw [this]; simp [dot]
    rw [← h3]
    unfold dot
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring
  simp only [h1, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hr1, one_mul]
  have h4 : ∑ m, r m * (2 * dot (b m - e) (e - c)) = 0 := by
    rw [← mul_zero (2 : ℝ), ← h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [h4]; ring

lemma nsq_score_le (u : V n) : nsq (score p a u) ≤ ∑ m, rw' p a m u * nsq (u - a m) := by
  have h := var_le (fun m => (hp.rw_pos (a := a) m u).le) (hp.rw_sum u) a u
  have h1 : 0 ≤ ∑ m, rw' p a m u * nsq (a m - ∑ k, rw' p a k u • a k) :=
    Finset.sum_nonneg fun m _ => mul_nonneg (hp.rw_pos m u).le (nsq_nonneg _)
  have h2 : ∀ m, nsq (a m - u) = nsq (u - a m) := fun m => by
    rw [← nsq_neg]; congr 1; abel
  simp only [h2] at h
  unfold score mbar
  linarith

lemma exp_score_le {θ : ℝ} (hθ : 0 ≤ θ) (u : V n) :
    Real.exp (θ * nsq (score p a u)) ≤ ∑ m, rw' p a m u * Real.exp (θ * nsq (u - a m)) := by
  have h1 := hp.nsq_score_le (a := a) u
  have h2 := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun m => rw' p a m u)
    (p := fun m => θ * nsq (u - a m)) (fun m _ => (hp.rw_pos m u).le) (hp.rw_sum u)
    (fun m _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h2
  refine le_trans (Real.exp_le_exp.mpr ?_) h2
  calc θ * nsq (score p a u) ≤ θ * ∑ m, rw' p a m u * nsq (u - a m) :=
        mul_le_mul_of_nonneg_left h1 hθ
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring

/-- **Tangent inequality**: `log mix + |·|²/2` is convex. -/
theorem tangent (w w' : V n) :
    Real.log (mix p a w) + dot (score p a w) (w' - w) - nsq (w' - w) / 2 ≤
      Real.log (mix p a w') := by
  have hq : mix p a w' = mix p a w * ∑ m, rw' p a m w *
      Real.exp (nsq (w - a m) / 2 - nsq (w' - a m) / 2) := by
    rw [Finset.mul_sum]
    unfold mix
    refine Finset.sum_congr rfl fun m _ => ?_
    change _ = mix p a w * _
    rw [← mul_assoc, hp.mix_mul_rw, mul_assoc]
    congr 1
    have e : Real.exp (-nsq (w' - a m) / (2 * 1)) = Real.exp (-nsq (w - a m) / (2 * 1)) *
        Real.exp (nsq (w - a m) / 2 - nsq (w' - a m) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    unfold gd
    rw [e]; ring
  have hsum : 0 < ∑ m, rw' p a m w * Real.exp (nsq (w - a m) / 2 - nsq (w' - a m) / 2) := by
    obtain ⟨m⟩ := hp.nonempty
    exact Finset.sum_pos (fun m _ => mul_pos (hp.rw_pos m w) (Real.exp_pos _)) ⟨m, Finset.mem_univ m⟩
  have h2 := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun m => rw' p a m w)
    (p := fun m => nsq (w - a m) / 2 - nsq (w' - a m) / 2) (fun m _ => (hp.rw_pos m w).le)
    (hp.rw_sum w) (fun m _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h2
  have h3 : ∑ m, rw' p a m w * (nsq (w - a m) / 2 - nsq (w' - a m) / 2) =
      dot (score p a w) (w' - w) - nsq (w' - w) / 2 := by
    have h4 : ∀ m, nsq (w - a m) / 2 - nsq (w' - a m) / 2 =
        dot (a m - w) (w' - w) - nsq (w' - w) / 2 := by
      intro m
      have : w' - a m = (w - a m) + (w' - w) := by abel
      rw [this, nsq_add]
      have h5 : dot (a m - w) (w' - w) = -dot (w - a m) (w' - w) := by
        rw [← neg_sub w (a m), dot_comm, dot_neg_right, dot_comm]
      rw [h5]; ring
    simp only [h4, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.rw_sum, one_mul]
    congr 1
    have h6 : score p a w = ∑ m, rw' p a m w • (a m - w) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp.rw_sum, one_smul]; rfl
    rw [h6]
    unfold dot
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring
  rw [hq, Real.log_mul (hp.mix_pos w).ne' hsum.ne']
  have h5 := Real.log_le_log (Real.exp_pos _) h2
  rw [Real.log_exp, h3] at h5
  linarith

/-- Two-point form with a free parameter, used in the dual transport inequality. -/
lemma tangent_eps {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (w w' : V n) :
    ε * Real.log (mix p a w) ≤ ε * Real.log (mix p a w') +
      ε ^ 2 / (2 * (1 - ε)) * nsq (score p a w) + nsq (w - w') / 2 := by
  have h := hp.tangent (a := a) w w'
  have h2 : 0 < 1 - ε := by linarith
  have h3 := nsq_nonneg (ε • score p a w + (1 - ε) • (w' - w))
  rw [nsq_add, nsq_smul, nsq_smul, dot_smul_left, dot_smul_right] at h3
  have h4 : nsq (w - w') = nsq (w' - w) := by rw [← nsq_neg]; congr 1; abel
  rw [h4]
  have h5 : -(ε * dot (score p a w) (w' - w)) ≤
      ε ^ 2 / (2 * (1 - ε)) * nsq (score p a w) + (1 - ε) / 2 * nsq (w' - w) := by
    have : ε ^ 2 / (2 * (1 - ε)) * nsq (score p a w) + (1 - ε) / 2 * nsq (w' - w) +
        ε * dot (score p a w) (w' - w) = (ε ^ 2 * nsq (score p a w) +
        2 * (ε * ((1 - ε) * dot (score p a w) (w' - w))) + (1 - ε) ^ 2 * nsq (w' - w)) /
        (2 * (1 - ε)) := by field_simp; ring
    have h6 := div_nonneg h3 (by positivity : (0 : ℝ) ≤ 2 * (1 - ε))
    linarith
  have h7 := mul_le_mul_of_nonneg_left h h0.le
  linarith

end Wts

/-! ### The law `∑ p_m N(a_m, I)` -/

/-- Expectation under the mixture, component by component. -/
lemma lintegral_mix (hp : Wts p) {h : V n → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ u, h u * ENNReal.ofReal (mix p a u) =
      ∑ m, ENNReal.ofReal (p m) * ∫⁻ z, h (a m + z) ∂(gam n 1) := by
  have h1 : ∀ u, h u * ENNReal.ofReal (mix p a u) =
      ∑ m, ENNReal.ofReal (p m) * (h u * ENNReal.ofReal (gd 1 (u - a m))) := by
    intro u
    unfold mix
    rw [ENNReal.ofReal_sum_of_nonneg fun m _ => (hp.term_pos m u).le, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ENNReal.ofReal_mul (hp.pos m).le]; ring
  simp only [h1]
  rw [lintegral_finsetSum _ fun m _ => by fun_prop]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [lintegral_const_mul _ (by fun_prop), lintegral_gam_shift one_pos hh]

lemma sum_ofReal_wts (hp : Wts p) : ∑ m, ENNReal.ofReal (p m) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun m _ => (hp.pos m).le, hp.sum, ENNReal.ofReal_one]

/-- The mixture law. -/
noncomputable def mixM (p : M → ℝ) (a : M → V n) : Measure (V n) :=
  volume.withDensity fun u => ENNReal.ofReal (mix p a u)

lemma lintegral_mixM (hp : Wts p) {h : V n → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ u, h u ∂(mixM p a) = ∑ m, ENNReal.ofReal (p m) * ∫⁻ z, h (a m + z) ∂(gam n 1) := by
  unfold mixM
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hh, ← lintegral_mix hp hh]
  exact lintegral_congr fun u => mul_comm _ _

lemma lintegral_mixM' (p : M → ℝ) (a : M → V n) {h : V n → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ u, h u ∂(mixM p a) = ∫⁻ u, h u * ENNReal.ofReal (mix p a u) := by
  unfold mixM
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hh]
  exact lintegral_congr fun u => mul_comm _ _

lemma isProb_mixM (hp : Wts p) : IsProbabilityMeasure (mixM p a) := ⟨by
  rw [← lintegral_one, lintegral_mixM hp measurable_const]
  simp [sum_ofReal_wts hp]⟩

lemma integrable_mixM (hp : Wts p) {f : V n → ℝ} (hf : Measurable f)
    (hi : ∀ m, Integrable (fun z => f (a m + z)) (gam n 1)) : Integrable f (mixM p a) := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [lintegral_mixM hp hf.enorm]
  exact ENNReal.sum_lt_top.mpr fun m _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hi m).2

lemma integral_mixM (hp : Wts p) {f : V n → ℝ} (hf : Measurable f)
    (hi : ∀ m, Integrable (fun z => f (a m + z)) (gam n 1)) :
    ∫ u, f u ∂(mixM p a) = ∑ m, p m * ∫ z, f (a m + z) ∂(gam n 1) := by
  have hI := integrable_mixM hp hf hi
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hI, lintegral_mixM hp (by fun_prop),
    lintegral_mixM hp (by fun_prop)]
  have hfin : ∀ (g : V n → ℝ), Measurable g → (∀ m, Integrable (fun z => g (a m + z)) (gam n 1)) →
      ∀ m ∈ Finset.univ, ENNReal.ofReal (p m) *
        ∫⁻ z, ENNReal.ofReal (g (a m + z)) ∂(gam n 1) ≠ ⊤ := fun g _ hg m _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hg m).lintegral_lt_top.ne
  rw [ENNReal.toReal_sum (hfin f hf hi),
    ENNReal.toReal_sum (hfin (fun u => -f u) hf.fun_neg fun m => (hi m).fun_neg), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hi m), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp.pos m).le]
  ring

lemma integrable_log_mix (hp : Wts p) (b : M → V n) (c : V n) :
    Integrable (fun z => Real.log (mix p b (c + z))) (gam n 1) := by
  obtain ⟨m⟩ := hp.nonempty
  have hl : Integrable (fun z : V n => Real.log (p m) - lz n 1 -
      (2 * nsq (c - b m) + 2 * nsq z) / 2) (gam n 1) :=
    (integrable_const _).fun_sub (((integrable_const _).fun_add (integrable_nsq_gam.const_mul 2)).div_const 2)
  have hm : Measurable fun z => Real.log (mix p b (c + z)) := by fun_prop
  refine integrable_of_between hm.aestronglyMeasurable hl (integrable_const (-lz n 1))
    (ae_of_all _ fun z => ?_) (ae_of_all _ fun z => hp.log_mix_le _)
  have h1 := hp.le_log_mix (a := b) m (c + z)
  have h2 : c + z - b m = (c - b m) + z := by abel
  rw [h2] at h1
  have h3 := nsq_add_le (c - b m) z
  linarith

/-- Information (in nats) that `a_m + Q`, `Q` standard Gaussian, carries about `m ∼ p`. -/
noncomputable def info (p : M → ℝ) (a : M → V n) : ℝ :=
  ∑ m, p m * ∫ z, (Real.log (gd 1 z) - Real.log (mix p a (a m + z))) ∂(gam n 1)

lemma integrable_log_gd : Integrable (fun z : V n => Real.log (gd 1 z)) (gam n 1) := by
  simp only [log_gd one_pos]
  exact (integrable_const _).fun_sub (integrable_nsq_gam.div_const _)

lemma info_eq (hp : Wts p) (a : M → V n) : info p a = ∫ z, Real.log (gd 1 z) ∂(gam n 1) -
    ∑ m, p m * ∫ z, Real.log (mix p a (a m + z)) ∂(gam n 1) := by
  unfold info
  simp only [fun m => integral_sub integrable_log_gd (integrable_log_mix hp a (a m)), mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hp.sum, one_mul]

lemma lintegral_ratio (hp : Wts p) (a b : M → V n) :
    ∫⁻ u, ENNReal.ofReal (mix p b u / mix p a u) ∂(mixM p a) ≤ 1 := by
  have hXm : Measurable fun u : V n => mix p b u / mix p a u := measurable_mix.fun_div measurable_mix
  rw [lintegral_mixM' p a hXm.ennreal_ofReal]
  have h1 : ∀ u : V n, ENNReal.ofReal (mix p b u / mix p a u) * ENNReal.ofReal (mix p a u) =
      (fun _ : V n => (1 : ℝ≥0∞)) u * ENNReal.ofReal (mix p b u) := fun u => by
    rw [← ENNReal.ofReal_mul (div_pos (hp.mix_pos u) (hp.mix_pos u)).le,
      div_mul_cancel₀ _ (hp.mix_pos u).ne', one_mul]
  rw [lintegral_congr h1, lintegral_mix hp measurable_const]
  simp [sum_ofReal_wts hp]

/-- Gibbs' inequality for two mixtures with the same weights. -/
lemma cross_le (hp : Wts p) (a b : M → V n) :
    ∑ m, p m * ∫ z, Real.log (mix p b (a m + z)) ∂(gam n 1) ≤
      ∑ m, p m * ∫ z, Real.log (mix p a (a m + z)) ∂(gam n 1) := by
  have hprob : IsProbabilityMeasure (mixM p a) := isProb_mixM hp
  have mb : Measurable fun u : V n => Real.log (mix p b u) := measurable_mix.log
  have ma : Measurable fun u : V n => Real.log (mix p a u) := measurable_mix.log
  have ib := fun m => integrable_log_mix hp b (a m)
  have ia := fun m => integrable_log_mix hp a (a m)
  have eb := integral_mixM hp mb ib
  have ea := integral_mixM hp ma ia
  have hXm : Measurable fun u : V n => mix p b u / mix p a u := measurable_mix.fun_div measurable_mix
  have h := integral_log_nonpos (μ := mixM p a) hXm.aestronglyMeasurable
    (ae_of_all _ fun u => div_pos (hp.mix_pos (a := b) u) (hp.mix_pos (a := a) u))
    (lintegral_ratio hp a b)
  have h2 : ∫ u, Real.log (mix p b u / mix p a u) ∂(mixM p a) =
      ∫ u, Real.log (mix p b u) ∂(mixM p a) - ∫ u, Real.log (mix p a u) ∂(mixM p a) := by
    rw [← integral_sub (integrable_mixM hp mb ib) (integrable_mixM hp ma ia)]
    exact integral_congr_ae (ae_of_all _ fun u =>
      Real.log_div (hp.mix_pos (a := b) u).ne' (hp.mix_pos (a := a) u).ne')
  rw [h2, eb, ea] at h
  exact sub_nonpos.mp h

/-- **Midpoint inequality** for mirrored perturbations of the centres. -/
theorem info_midpoint (hp : Wts p) (c δ : M → V n) :
    info p (fun m => c m + δ m) + info p (fun m => c m - δ m) ≤
      2 * info p c + ∑ m, p m * nsq (δ m) := by
  have h1 := cross_le hp (fun m => c m + δ m) c
  have h2 := cross_le hp (fun m => c m - δ m) c
  rw [info_eq hp, info_eq hp, info_eq hp]
  have h3 : ∀ m, 2 * (∫ z, Real.log (mix p c (c m + z)) ∂(gam n 1)) - nsq (δ m) ≤
      ∫ z, Real.log (mix p c (c m + δ m + z)) ∂(gam n 1) +
      ∫ z, Real.log (mix p c (c m - δ m + z)) ∂(gam n 1) := by
    intro m
    have e : 2 * (∫ z, Real.log (mix p c (c m + z)) ∂(gam n 1)) - nsq (δ m) =
        ∫ z, (2 * Real.log (mix p c (c m + z)) - nsq (δ m)) ∂(gam n 1) := by
      rw [integral_sub ((integrable_log_mix hp c (c m)).const_mul 2) (integrable_const _),
        integral_const_mul]; simp
    rw [e, ← integral_add (integrable_log_mix hp c _) (integrable_log_mix hp c _)]
    refine integral_mono (((integrable_log_mix hp c _).const_mul 2).fun_sub (integrable_const _))
      ((integrable_log_mix hp c _).fun_add (integrable_log_mix hp c _)) fun z => ?_
    have t1 := hp.tangent (a := c) (c m + z) (c m + δ m + z)
    have t2 := hp.tangent (a := c) (c m + z) (c m - δ m + z)
    have e1 : c m + δ m + z - (c m + z) = δ m := by abel
    have e2 : c m - δ m + z - (c m + z) = -δ m := by abel
    rw [e1] at t1
    rw [e2, dot_neg_right, nsq_neg] at t2
    simp only
    linarith
  have h4 : ∑ m, p m * (2 * (∫ z, Real.log (mix p c (c m + z)) ∂(gam n 1)) - nsq (δ m)) ≤
      ∑ m, p m * (∫ z, Real.log (mix p c (c m + δ m + z)) ∂(gam n 1) +
        ∫ z, Real.log (mix p c (c m - δ m + z)) ∂(gam n 1)) :=
    Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (h3 m) (hp.pos m).le
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h4
  have h5 : ∑ m, p m * (2 * (∫ z, Real.log (mix p c (c m + z)) ∂(gam n 1))) =
      2 * ∑ m, p m * (∫ z, Real.log (mix p c (c m + z)) ∂(gam n 1)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
  rw [h5] at h4
  linarith

end InfoTheory.PaperProofs.TwoWayRelayStrictConverse

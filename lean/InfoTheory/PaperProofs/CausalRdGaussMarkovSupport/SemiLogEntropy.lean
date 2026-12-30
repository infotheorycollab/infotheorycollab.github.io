import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.SemiLogConvex

/-!
# Theorem 2: the extremal entropy of semi-log-convex densities
-/

open MeasureTheory Filter Real
open scoped Topology

namespace InfoTheory.PaperProofs.CausalRdGaussMarkov
namespace TG

lemma vol_zero_of_ae_eq {S : Set ℝ} (hSm : MeasurableSet S) {m : ℝ}
    (h : ∀ᵐ x ∂volume.restrict S, x = m) : volume S = 0 := by
  rw [ae_restrict_iff' hSm] at h
  rw [ae_iff] at h
  refine measure_mono_null (t := {x | ¬(x ∈ S → x = m)} ∪ {m}) (fun x hx => ?_)
    (measure_union_null h (measure_singleton _))
  by_cases hxm : x = m
  · exact Or.inr hxm
  · exact Or.inl fun h' => hxm (h' hx)

lemma convexOn_exp_comp {S : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ S f) :
    ConvexOn ℝ S fun x => exp (f x) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab => ?_⟩
  exact (exp_le_exp.2 (hf.2 hx hy ha hb hab)).trans
    (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)

section Core
variable {S : Set ℝ} {g : ℝ → ℝ}

/-- Core form of Theorem 2, for the weight `r = e^g w` on a convex set `S`. -/
theorem semilog_core (hS : Convex ℝ S) (hSm : MeasurableSet S) (hg : ConvexOn ℝ S g)
    (i0 : IntegrableOn (fun x => exp (g x) * w x) S)
    (i2 : IntegrableOn (fun x => x ^ 2 * (exp (g x) * w x)) S)
    (ig : IntegrableOn (fun x => exp (g x) * w x * g x) S)
    (h1 : ∫ x in S, exp (g x) * w x = 1) {m v : ℝ}
    (hm : ∫ x in S, x * (exp (g x) * w x) = m)
    (hv : ∫ x in S, x ^ 2 * (exp (g x) * w x) = v + m ^ 2) :
    0 < v ∧ (v + m ^ 2) / 2 - ∫ x in S, exp (g x) * w x * g x ≤ Hmax v := by
  set r : ℝ → ℝ := fun x => exp (g x) * w x with hr
  have hr0 : ∀ x, 0 < r x := fun x => mul_pos (exp_pos _) (w_pos x)
  have i1 : IntegrableOn (fun x => x * r x) S := by
    refine (i0.add i2).mono' (aestronglyMeasurable_id.mul i0.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (hr0 x)]
    simp only [Pi.add_apply]
    have h2 : |x| ≤ 1 + x ^ 2 := by rw [← sq_abs]; nlinarith [sq_nonneg (|x| - 1)]
    have := mul_le_mul_of_nonneg_right h2 (hr0 x).le
    linarith
  have hS0 : volume S ≠ 0 := by
    intro h
    rw [Measure.restrict_eq_zero.2 h] at h1; simp at h1
  -- centred moments
  have c1 : ∀ a : ℝ, ∫ x in S, (x - a) * r x = m - a := by
    intro a
    rw [(lin2 (F := fun x => (x - a) * r x) (a := 1) (b := -a) i1 i0 fun x => by ring).2, hm, h1]
    ring
  have ic1 : ∀ a : ℝ, IntegrableOn (fun x => (x - a) * r x) S := by
    intro a
    exact (lin2 (F := fun x => (x - a) * r x) (a := 1) (b := -a) i1 i0 fun x => by ring).1
  have ic2 : IntegrableOn (fun x => (x - m) ^ 2 * r x) S := by
    exact (lin3 (F := fun x => (x - m) ^ 2 * r x) (a := 1) (b := -2 * m) (c := m ^ 2) i2 i1 i0
      fun x => by ring).1
  have c2 : ∫ x in S, (x - m) ^ 2 * r x = v := by
    rw [(lin3 (F := fun x => (x - m) ^ 2 * r x) (a := 1) (b := -2 * m) (c := m ^ 2) i2 i1 i0
      fun x => by ring).2, hm, h1, hv]; ring
  have hv0 : 0 < v := by
    rcases eq_or_lt_of_le (show 0 ≤ v from c2 ▸ integral_nonneg fun x =>
      mul_nonneg (sq_nonneg _) (hr0 x).le) with h | h
    · exfalso
      rw [← h] at c2
      have h3 := (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (hr0 x).le) ic2).1 c2
      refine hS0 (vol_zero_of_ae_eq hSm (m := m) (h3.mono fun x hx => ?_))
      have := (mul_eq_zero.1 hx).resolve_right (hr0 x).ne'
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    · exact h
  refine ⟨hv0, ?_⟩
  by_cases hv1 : v < 1
  swap
  · -- Gaussian maximum-entropy bound
    have hE : Hmax v = log (2 * π * exp 1 * v) / 2 := by unfold Hmax; rw [if_neg hv1]
    rw [hE, two_pi_e_log hv0]
    set K := log (2 * π * v) / 2 with hK
    have ig2 : Integrable fun x : ℝ => exp (-(1 / (2 * v)) * (x - m) ^ 2) :=
      (integrable_exp_neg_mul_sq (b := 1 / (2 * v)) (by positivity)).comp_sub_right m
    have hgi : ∫ x, exp (-(1 / (2 * v)) * (x - m) ^ 2) = exp K := by
      rw [integral_sub_right_eq_self (fun x => exp (-(1 / (2 * v)) * x ^ 2)) m, integral_gaussian,
        show π / (1 / (2 * v)) = 2 * π * v by field_simp, hK, sqrt_eq_rpow,
        rpow_def_of_pos (by positivity)]
      congr 1; ring
    have hpt : ∀ x, r x * (-(1 / (2 * v)) * (x - m) ^ 2 - K) + r x
        - exp (-K) * exp (-(1 / (2 * v)) * (x - m) ^ 2) ≤ r x * g x - x ^ 2 * r x / 2 := by
      intro x
      have h3 := add_one_le_exp (-(1 / (2 * v)) * (x - m) ^ 2 - K - (g x - x ^ 2 / 2))
      have h4 := mul_le_mul_of_nonneg_left h3 (hr0 x).le
      have h5 : r x * exp (-(1 / (2 * v)) * (x - m) ^ 2 - K - (g x - x ^ 2 / 2))
          = exp (-K) * exp (-(1 / (2 * v)) * (x - m) ^ 2) := by
        rw [hr]; simp only; unfold w; rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring
      rw [h5] at h4; nlinarith
    obtain ⟨iA, eA⟩ := lin2 (F := fun x => r x * (-(1 / (2 * v)) * (x - m) ^ 2 - K) + r x)
      (a := -(1 / (2 * v))) (b := 1 - K) ic2 i0 fun x => by ring
    obtain ⟨iL, eL⟩ := lin2 (F := fun x => r x * (-(1 / (2 * v)) * (x - m) ^ 2 - K) + r x
        - exp (-K) * exp (-(1 / (2 * v)) * (x - m) ^ 2)) (a := 1) (b := -exp (-K)) iA
      ig2.integrableOn fun x => by ring
    obtain ⟨iR, eR⟩ := lin2 (F := fun x => r x * g x - x ^ 2 * r x / 2) (a := 1) (b := -(1 / 2)) ig i2
      fun x => by ring
    have h6 := integral_mono iL iR hpt
    rw [eR, hv] at h6
    have h7 : ∫ x in S, (r x * (-(1 / (2 * v)) * (x - m) ^ 2 - K) + r x
        - exp (-K) * exp (-(1 / (2 * v)) * (x - m) ^ 2))
        = -(1 / (2 * v)) * v - K + 1 - exp (-K) * ∫ x in S, exp (-(1 / (2 * v)) * (x - m) ^ 2) := by
      rw [eL, eA, c2, h1]; ring
    have h8 : ∫ x in S, exp (-(1 / (2 * v)) * (x - m) ^ 2) ≤ exp K := by
      rw [← hgi]; exact setIntegral_le_integral ig2 (Eventually.of_forall fun x => (exp_pos _).le)
    have h9 : exp (-K) * ∫ x in S, exp (-(1 / (2 * v)) * (x - m) ^ 2) ≤ 1 := by
      calc _ ≤ exp (-K) * exp K := mul_le_mul_of_nonneg_left h8 (exp_pos _).le
        _ = 1 := by rw [← exp_add]; simp
    have h10 : -(1 / (2 * v)) * v = -(1 / 2) := by field_simp
    rw [h7, h10] at h6
    have h11 : K = log (2 * π) / 2 + log v / 2 := by
      rw [hK, log_mul (by positivity) hv0.ne']; ring
    linarith
  -- positive mass on both sides of the mean
  have hside : ∀ s : ℝ, s ≠ 0 → volume (S ∩ {x | 0 < s * (x - m)}) ≠ 0 := by
    intro s hs h
    have hae : ∀ᵐ x ∂volume.restrict S, s * (x - m) ≤ 0 := by
      rw [ae_restrict_iff' hSm, ae_iff]
      refine measure_mono_null (fun x hx => ?_) h
      simp only [Set.mem_setOf_eq, Classical.not_imp, not_le] at hx
      exact hx
    have hz : ∫ x in S, -s * ((x - m) * r x) = 0 := by rw [integral_const_mul, c1 m]; ring
    have h3 := (integral_eq_zero_iff_of_nonneg_ae (hae.mono fun x hx => by
      show 0 ≤ -s * ((x - m) * r x)
      nlinarith [hr0 x]) ((ic1 m).const_mul (-s))).1 hz
    refine hS0 (vol_zero_of_ae_eq hSm (m := m) (h3.mono fun x hx => ?_))
    have h4 := (mul_eq_zero.1 hx).resolve_left (neg_ne_zero.2 hs)
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right (hr0 x).ne')
  obtain ⟨θ, hθ⟩ := exists_tilt hSm (S := S) (m := m)
    (by have := hside 1 one_ne_zero; simpa [Set.Ioi] using this)
    (by have := hside (-1) (by norm_num); simpa [Set.Iio] using this)
  -- the translated set and its truncated Gaussian
  set T : Set ℝ := (fun y => y + θ) ⁻¹' S with hT
  have hTm : MeasurableSet T := (measurable_id.add_const θ) hSm
  have hTc : Convex ℝ T := by
    intro x hx y hy a b ha hb hab
    show a • x + b • y + θ ∈ S
    have := hS hx hy ha hb hab
    simp only [smul_eq_mul] at this ⊢
    convert this using 1
    linear_combination (-θ) * hab
  have trans : ∀ f : ℝ → ℝ, ∫ x in T, f (x + θ) = ∫ y in S, f y := fun f =>
    (measurePreserving_add_right volume θ).setIntegral_preimage_emb
      (measurableEmbedding_addRight θ) f S
  have hT0 : volume T ≠ 0 := by
    rw [hT, (measurePreserving_add_right volume θ).measure_preimage hSm.nullMeasurableSet]; exact hS0
  have hZT := ZS_pos hT0
  set κ := exp (θ ^ 2 / 2 - θ * m) with hκ
  have hκ0 : 0 < κ := exp_pos _
  have hw : ∀ y, exp (θ * (y + θ - m)) * w (y + θ) = κ * w y := by
    intro y; unfold w; rw [hκ, ← exp_add, ← exp_add]; congr 1; ring
  set c := log (κ * ZS T) with hc
  have hexpc : exp (-c) = 1 / (κ * ZS T) := by
    rw [exp_neg, hc, exp_log (by positivity)]; ring
  set r0 : ℝ → ℝ := fun x => exp (θ * (x - m) - c) * w x with hr0def
  have hr0' : ∀ y, r0 (y + θ) = w y / ZS T := by
    intro y
    simp only [hr0def]
    rw [sub_eq_add_neg, exp_add, mul_assoc, mul_comm (exp (-c)), ← mul_assoc, hw, hexpc]
    field_simp
  have r0pos : ∀ x, 0 < r0 x := fun x => mul_pos (exp_pos _) (w_pos x)
  have r0cont : Continuous r0 := by have := continuous_w; rw [hr0def]; fun_prop
  have j : ∀ k : ℕ, k ≤ 2 → IntegrableOn (fun x => x ^ k * r0 x) S := by
    intro k hk
    have h2 : IntegrableOn (fun y => (y + θ) ^ k * r0 (y + θ)) T := by
      simp_rw [hr0']
      interval_cases k
      · refine (integrable_w.div_const (ZS T)).integrableOn.congr (Eventually.of_forall fun x => ?_)
        simp
      · exact (lin2 (F := fun x => (x + θ) ^ 1 * (w x / ZS T)) (a := 1 / ZS T) (b := θ / ZS T)
          integrable_x_w integrable_w fun x => by ring).1.integrableOn
      · exact (lin3 (F := fun x => (x + θ) ^ 2 * (w x / ZS T)) (a := 1 / ZS T) (b := 2 * θ / ZS T)
          (c := θ ^ 2 / ZS T) integrable_sq_w integrable_x_w integrable_w fun x => by ring).1.integrableOn
    exact ((measurePreserving_add_right volume θ).integrableOn_comp_preimage
      (measurableEmbedding_addRight θ) (f := fun x => x ^ k * r0 x) (s := S)).1 h2
  have j0 : IntegrableOn r0 S := by simpa using j 0 (by norm_num)
  have j1 : IntegrableOn (fun x => x * r0 x) S := by simpa using j 1 (by norm_num)
  have j2 := j 2 le_rfl
  have m0 : ∫ x in S, r0 x = 1 := by
    rw [← trans]; simp_rw [hr0']; rw [integral_div]; exact div_self hZT.ne'
  have m1c : ∫ x in S, (x - m) * r0 x = 0 := by
    have e : (fun x => (x - m) * r0 x)
        = fun x => exp (-c) * ((x - m) * exp (θ * (x - m)) * w x) := by
      funext x; simp only [hr0def]; rw [sub_eq_add_neg _ c, exp_add]; ring
    rw [e, integral_const_mul]
    change exp (-c) * tiltG S m θ = 0
    rw [hθ, mul_zero]
  have m1 : ∫ x in S, x * r0 x = m := by
    rw [(lin2 (F := fun x => (x - m) * r0 x) (a := 1) (b := -m) j1 j0 fun x => by ring).2, m0] at m1c
    linarith
  have hmT : mS T = m - θ := by
    have h3 : ∫ x in T, (x + θ) * r0 (x + θ) = m := (trans fun x => x * r0 x).trans m1
    simp_rw [hr0'] at h3
    rw [(lin2 (F := fun x => (x + θ) * (w x / ZS T)) (a := 1 / ZS T) (b := θ / ZS T)
      integrable_x_w.integrableOn integrable_w.integrableOn fun x => by ring).2] at h3
    change 1 / ZS T * (∫ x in T, x * w x) + θ / ZS T * ZS T = m at h3
    unfold mS
    rw [← h3]; field_simp; ring
  set v0 := vS T with hv0def
  have m2 : ∫ x in S, x ^ 2 * r0 x = v0 + m ^ 2 := by
    rw [← trans]; simp_rw [hr0']
    rw [(lin3 (F := fun x => (x + θ) ^ 2 * (w x / ZS T)) (a := 1 / ZS T) (b := 2 * θ / ZS T)
      (c := θ ^ 2 / ZS T) integrable_sq_w.integrableOn integrable_x_w.integrableOn
      integrable_w.integrableOn fun x => by ring).2]
    change _ + _ + θ ^ 2 / ZS T * ZS T = _
    have h4 : (∫ x in T, x * w x) = mS T * ZS T := by unfold mS; field_simp
    have h5 : (∫ x in T, x ^ 2 * w x) = (v0 + mS T ^ 2) * ZS T := by
      rw [hv0def]; unfold vS; field_simp; ring
    rw [h4, h5, hmT]; field_simp; ring
  -- variance comparison
  set ψ : ℝ → ℝ := fun x => g x - θ * (x - m) + c with hψ
  have hrψ : ∀ x, r x = r0 x * exp (ψ x) := by
    intro x; simp only [hr, hr0def, hψ]
    rw [mul_right_comm, ← exp_add]; congr 2; ring
  have hψc : ConvexOn ℝ S ψ := by
    refine ⟨hS, fun x hx y hy a b ha hb hab => ?_⟩
    have := hg.2 hx hy ha hb hab
    simp only [hψ, smul_eq_mul] at this ⊢
    have e : a * (g x - θ * (x - m) + c) + b * (g y - θ * (y - m) + c)
        = a * g x + b * g y - θ * (a * x + b * y) + (θ * m + c) * (a + b) := by ring
    rw [e, hab]; linarith
  have hφc : ConvexOn ℝ S fun x => exp (ψ x) - 1 := by
    have := (convexOn_exp_comp hψc).add_const (-1)
    have e : ((fun x => exp (ψ x)) + fun _ => (-1 : ℝ)) = fun x => exp (ψ x) - 1 := by
      funext x; simp only [Pi.add_apply]; ring
    rw [e] at this; exact this
  have hvv : v0 ≤ v := by
    set D : ℝ → ENNReal := fun x => ENNReal.ofReal (r0 x) with hD
    have hDm : Measurable D := r0cont.measurable.ennreal_ofReal
    have hDt : ∀ᵐ x ∂volume.restrict S, D x < ⊤ := Eventually.of_forall fun x => ENNReal.ofReal_lt_top
    have hto : ∀ x, (D x).toReal = r0 x := fun x => ENNReal.toReal_ofReal (r0pos x).le
    set ν := (volume.restrict S).withDensity D with hνdef
    have I : ∀ f : ℝ → ℝ, ∫ x, f x ∂ν = ∫ x in S, r0 x * f x := by
      intro f
      rw [hνdef, integral_withDensity_eq_integral_toReal_smul hDm hDt]
      simp_rw [hto, smul_eq_mul]
    have J : ∀ f : ℝ → ℝ, IntegrableOn (fun x => r0 x * f x) S → Integrable f ν := by
      intro f hf
      rw [hνdef, integrable_withDensity_iff_integrable_smul' hDm hDt]
      simp_rw [hto, smul_eq_mul]; exact hf
    have E : ∀ k x, r0 x * (x ^ k * (exp (ψ x) - 1)) = 1 * (x ^ k * r x) + -1 * (x ^ k * r0 x) := by
      intro k x; rw [hrψ]; ring
    have hmem : ∀ᵐ x ∂ν, x ∈ S :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hSm)
    obtain ⟨q0, e0⟩ := lin2 (F := fun x => r0 x * (exp (ψ x) - 1)) (a := 1) (b := -1) i0 j0
      fun x => by rw [hrψ]; ring
    obtain ⟨q1, e1⟩ := lin2 (F := fun x => r0 x * (x * (exp (ψ x) - 1))) (a := 1) (b := -1) i1 j1
      fun x => by rw [hrψ]; ring
    obtain ⟨q2, e2⟩ := lin2 (F := fun x => r0 x * (x ^ 2 * (exp (ψ x) - 1))) (a := 1) (b := -1) i2 j2 (E 2)
    have t0 : ∫ x, (exp (ψ x) - 1) ∂ν = 0 := by rw [I, e0, h1, m0]; ring
    have t1 : ∫ x, x * (exp (ψ x) - 1) ∂ν = 0 := by rw [I, e1, hm, m1]; ring
    have h3 := ortho_cov (ν := ν) (S := S) hmem hφc (J _ q0) (J _ q1) (J _ q2) t0 t1
    rw [I, e2, hv, m2] at h3
    linarith
  have hv00 : 0 < v0 := by
    have h3 : 0 < ∫ x in T, (x - mS T) ^ 2 * w x := by
      have i : IntegrableOn (fun x => (x - mS T) ^ 2 * w x) T :=
        (lin3 (F := fun x => (x - mS T) ^ 2 * w x) (a := 1) (b := -2 * mS T) (c := mS T ^ 2)
          integrable_sq_w integrable_x_w integrable_w fun x => by ring).1.integrableOn
      refine lt_of_le_of_ne (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (w_pos x).le) ?_
      intro h
      have h3 := (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (w_pos x).le) i).1 h.symm
      refine hT0 (vol_zero_of_ae_eq hTm (m := mS T) (h3.mono fun x hx => ?_))
      have := (mul_eq_zero.1 hx).resolve_right (w_pos x).ne'
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    rw [(lin3 (F := fun x => (x - mS T) ^ 2 * w x) (a := 1) (b := -2 * mS T) (c := mS T ^ 2)
      integrable_sq_w.integrableOn integrable_x_w.integrableOn integrable_w.integrableOn
      fun x => by ring).2] at h3
    change 0 < _ + _ + mS T ^ 2 * ZS T at h3
    have h4 : (∫ x in T, x * w x) = mS T * ZS T := by unfold mS; field_simp
    have h5 : (∫ x in T, x ^ 2 * w x) = (v0 + mS T ^ 2) * ZS T := by
      rw [hv0def]; unfold vS; field_simp; ring
    rw [h4, h5] at h3
    have : 0 < v0 * ZS T := by nlinarith
    exact (mul_pos_iff_of_pos_right hZT).1 this
  -- divergence
  have hkl : -c ≤ ∫ x in S, r x * g x := by
    have hpt : ∀ x, r x - r0 x ≤ r x * g x - θ * ((x - m) * r x) + c * r x := by
      intro x
      have h3 := add_one_le_exp (-ψ x)
      have h4 := mul_le_mul_of_nonneg_left h3 (hr0 x).le
      have h5 : r x * exp (-ψ x) = r0 x := by
        rw [hrψ, mul_assoc, ← exp_add]; simp
      rw [h5] at h4
      have h6 : r x * g x - θ * ((x - m) * r x) + c * r x = r x * ψ x := by simp only [hψ]; ring
      rw [h6]; linarith
    obtain ⟨iA, eA⟩ := lin2 (F := fun x => r x - r0 x) (a := 1) (b := -1) i0 j0 fun x => by ring
    obtain ⟨iB, eB⟩ := lin3 (F := fun x => r x * g x - θ * ((x - m) * r x) + c * r x)
      (a := 1) (b := -θ) (c := c) ig (ic1 m) i0 fun x => by ring
    have h3 := integral_mono iA iB hpt
    rw [eA, eB, c1 m, h1, m0] at h3
    linarith
  -- conclusion
  have hv01 : v0 < 1 := hvv.trans_lt hv1
  obtain ⟨hLp, eL⟩ := Lof_spec hv00 hv01
  have hgap := sub_pos.2 (vL_lt_sq hLp)
  rw [eL] at hgap
  have hF := FS_le_symm hLp (γ := 1 / (Lof v0 ^ 2 - v0)) (by rw [eL]; field_simp) hTc hTm hT0
  rw [eL] at hF
  have hH : Hmax v0 = log (ZL (Lof v0)) + v0 / 2 := by unfold Hmax hL; rw [if_pos hv01, eL]
  have hmono := Hmax_sub_half_mono hv00 hvv hv1
  have hcval : c = θ ^ 2 / 2 - θ * m + log (ZS T) := by
    rw [hc, log_mul hκ0.ne' hZT.ne', hκ, log_exp]
  rw [hmT, ← hv0def] at hF
  nlinarith

end Core

/-- **Theorem 2 (unit scale).** Let `S ⊆ ℝ` be convex, `g` convex on `S`, and let
`p = e^{g - x²/2} 1_S` be a probability density with finite second moment and integrable `p log p`.
Then its variance `v` is positive and its differential entropy is at most `H_max(v)`. -/
theorem semilog_entropy {S : Set ℝ} (hS : Convex ℝ S) (hSm : MeasurableSet S) {g p : ℝ → ℝ}
    (hg : ConvexOn ℝ S g) (hp : p = S.indicator fun x => exp (g x - x ^ 2 / 2))
    (i0 : Integrable p) (i2 : Integrable fun x => x ^ 2 * p x)
    (ih : Integrable fun x => negMulLog (p x)) (h1 : ∫ x, p x = 1) :
    0 < (∫ x, x ^ 2 * p x) - (∫ x, x * p x) ^ 2 ∧
    ∫ x, negMulLog (p x) ≤ Hmax ((∫ x, x ^ 2 * p x) - (∫ x, x * p x) ^ 2) := by
  have hr : ∀ x, exp (g x - x ^ 2 / 2) = exp (g x) * w x := by
    intro x; unfold w; rw [← exp_add]; congr 1; ring
  have e0 : p = S.indicator fun x => exp (g x) * w x := by rw [hp]; simp_rw [hr]
  have e1 : (fun x => x * p x) = S.indicator fun x => x * (exp (g x) * w x) := by
    funext x; rw [e0]; by_cases hx : x ∈ S <;> simp [hx]
  have e2 : (fun x => x ^ 2 * p x) = S.indicator fun x => x ^ 2 * (exp (g x) * w x) := by
    funext x; rw [e0]; by_cases hx : x ∈ S <;> simp [hx]
  have e3 : (fun x => negMulLog (p x))
      = S.indicator fun x => x ^ 2 * (exp (g x) * w x) / 2 - exp (g x) * w x * g x := by
    funext x
    by_cases hx : x ∈ S
    · rw [hp, Set.indicator_of_mem hx, Set.indicator_of_mem hx, negMulLog, log_exp, hr]; ring
    · rw [hp, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, negMulLog_zero]
  rw [e0, integrable_indicator_iff hSm] at i0
  rw [e2, integrable_indicator_iff hSm] at i2
  rw [e3, integrable_indicator_iff hSm] at ih
  rw [e0, integral_indicator hSm] at h1
  have ig : IntegrableOn (fun x => exp (g x) * w x * g x) S := by
    exact (lin2 (F := fun x => exp (g x) * w x * g x) (a := 1 / 2) (b := -1) i2 ih fun x => by ring).1
  have key := semilog_core hS hSm hg i0 i2 ig h1 (m := ∫ x, x * p x)
    (v := (∫ x, x ^ 2 * p x) - (∫ x, x * p x) ^ 2)
    (by rw [e1, integral_indicator hSm]) (by rw [e2, integral_indicator hSm]; ring)
  refine ⟨key.1, le_trans (le_of_eq ?_) key.2⟩
  rw [e3, integral_indicator hSm, (lin2 (F := fun x => x ^ 2 * (exp (g x) * w x) / 2
    - exp (g x) * w x * g x) (a := 1 / 2) (b := -1) i2 ig fun x => by ring).2, e2,
    integral_indicator hSm]
  ring

end TG
end InfoTheory.PaperProofs.CausalRdGaussMarkov

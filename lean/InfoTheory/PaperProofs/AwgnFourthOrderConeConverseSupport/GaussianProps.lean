import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.Defs
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Standard Normal Distribution Properties (`phi`, `Phi`, `Q_tail`, `z_eps`)

Self-contained Mathlib proofs of the standard normal facts used across
Theorem 1, Lemma 3, Proposition 3, and Appendix D:

- `integrable_phi`, `integral_phi_eq_one`
- `Phi_nonneg`, `Phi_le_one`, `Phi_strictMono`, `Phi_continuous`, `hasDerivAt_Phi`
- `Phi_tendsto_zero_atBot`, `Phi_tendsto_one_atTop`, `Phi_z_eps`
- `Q_tail_eq_integral_Ioi`, `Q_tail_pos`, `Q_tail_le_one`, `Q_tail_antitone`,
  `Q_tail_continuous`, `Q_tail_lt_half_of_pos`, `Q_tail_tendsto_zero_atTop`,
  `Q_tail_le_exp_neg_sq_div_two`
- `twoexp_identity`: `λ ∫_ℝ e^{-λ u} Q((c a² / 2 - u) / (a √(1 - c²))) du = 1`
  (eq. (9) of `main.tex`).
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.AwgnFourthOrderConeConverse

lemma integrable_phi : Integrable phi volume := by
  unfold phi
  have h : Integrable (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have h1 : (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)) =
      (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    ext x; congr 2; ring
  rw [h1]
  exact h.const_mul _

lemma integral_phi_eq_one : ∫ x : ℝ, phi x = 1 := by
  unfold phi
  have h1 : (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)) =
      (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    ext x; congr 2; ring
  rw [h1, integral_const_mul, integral_gaussian (1 / 2 : ℝ)]
  have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hdiv, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

lemma phi_neg (x : ℝ) : phi (-x) = phi x := by
  unfold phi; ring_nf

lemma Phi_nonneg (x : ℝ) : 0 ≤ Phi x :=
  setIntegral_nonneg measurableSet_Iic (fun t _ => le_of_lt (phi_pos t))

lemma Q_tail_eq_integral_Ioi (x : ℝ) : Q_tail x = ∫ t in Ioi x, phi t := by
  unfold Q_tail Phi
  have h := integral_add_compl (s := Iic x) measurableSet_Iic integrable_phi
  rw [compl_Iic, integral_phi_eq_one] at h
  linarith

lemma Q_tail_nonneg (x : ℝ) : 0 ≤ Q_tail x := by
  rw [Q_tail_eq_integral_Ioi]
  exact setIntegral_nonneg measurableSet_Ioi (fun t _ => le_of_lt (phi_pos t))

lemma Q_tail_pos (x : ℝ) : 0 < Q_tail x := by
  rw [Q_tail_eq_integral_Ioi]
  refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun t => le_of_lt (phi_pos t))
    integrable_phi.integrableOn).mpr ?_
  have hsupp : Function.support phi = Set.univ :=
    Set.eq_univ_of_forall fun t => (phi_pos t).ne'
  rw [hsupp, Set.univ_inter]
  simp

lemma Phi_pos (x : ℝ) : 0 < Phi x := by
  unfold Phi
  refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun t => le_of_lt (phi_pos t))
    integrable_phi.integrableOn).mpr ?_
  have hsupp : Function.support phi = Set.univ :=
    Set.eq_univ_of_forall fun t => (phi_pos t).ne'
  rw [hsupp, Set.univ_inter]
  simp

lemma Phi_lt_one (x : ℝ) : Phi x < 1 := by
  have := Q_tail_pos x
  unfold Q_tail at this
  linarith

lemma Phi_le_one (x : ℝ) : Phi x ≤ 1 := le_of_lt (Phi_lt_one x)

lemma Q_tail_le_one (x : ℝ) : Q_tail x ≤ 1 := by
  unfold Q_tail; linarith [Phi_nonneg x]

lemma Phi_sub_Phi (a b : ℝ) : Phi b - Phi a = ∫ t in a..b, phi t := by
  unfold Phi
  by_cases hab : a ≤ b
  · rw [intervalIntegral.integral_of_le hab]
    have h_split : Iic b = Iic a ∪ Ioc a b := (Iic_union_Ioc_eq_Iic hab).symm
    have h_disj : Disjoint (Iic a) (Ioc a b) := Iic_disjoint_Ioc le_rfl
    rw [h_split, setIntegral_union h_disj measurableSet_Ioc
      integrable_phi.integrableOn integrable_phi.integrableOn]
    ring
  · push Not at hab
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le (le_of_lt hab)]
    have h_split : Iic a = Iic b ∪ Ioc b a := (Iic_union_Ioc_eq_Iic (le_of_lt hab)).symm
    have h_disj : Disjoint (Iic b) (Ioc b a) := Iic_disjoint_Ioc le_rfl
    rw [h_split, setIntegral_union h_disj measurableSet_Ioc
      integrable_phi.integrableOn integrable_phi.integrableOn]
    ring

lemma hasDerivAt_Phi (x : ℝ) : HasDerivAt Phi (phi x) x := by
  have h1 : HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..y, phi t) (phi x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (phi_continuous.intervalIntegrable 0 x)
      (phi_continuous.stronglyMeasurableAtFilter volume (𝓝 x))
      phi_continuous.continuousAt
  have h2 : Phi = (fun y : ℝ => Phi 0 + ∫ t in (0 : ℝ)..y, phi t) := by
    ext y; linarith [Phi_sub_Phi 0 y]
  rw [h2]
  simpa using h1.const_add (Phi 0)

lemma Phi_continuous : Continuous Phi :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Phi x).continuousAt

lemma Q_tail_continuous : Continuous Q_tail :=
  continuous_const.sub Phi_continuous

lemma hasDerivAt_Q_tail (x : ℝ) : HasDerivAt Q_tail (-phi x) x := by
  unfold Q_tail
  simpa using (hasDerivAt_Phi x).const_sub 1

lemma Phi_strictMono : StrictMono Phi :=
  strictMono_of_deriv_pos fun x => by rw [(hasDerivAt_Phi x).deriv]; exact phi_pos x

lemma Q_tail_strictAnti : StrictAnti Q_tail :=
  fun _ _ h => sub_lt_sub_left (Phi_strictMono h) 1

lemma Q_tail_antitone : Antitone Q_tail := Q_tail_strictAnti.antitone

lemma integral_Iic_neg_phi (x : ℝ) : ∫ t in Iic (-x), phi t = ∫ t in Ioi x, phi t := by
  rw [← MeasureTheory.setIntegral_congr_set Iio_ae_eq_Iic,
    ← MeasureTheory.integral_indicator measurableSet_Iio,
    ← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_neg_eq_self (fun t => (Ioi x).indicator phi t)]
  congr 1; ext t
  by_cases ht : t < -x
  · have htx : x < -t := by linarith
    simp [Set.indicator, ht, htx, phi_neg]
  · have htx : ¬ x < -t := by linarith
    simp [Set.indicator, ht, htx]

lemma Phi_neg (x : ℝ) : Phi (-x) = Q_tail x := by
  rw [Q_tail_eq_integral_Ioi]
  exact integral_Iic_neg_phi x

lemma Phi_zero : Phi 0 = 1 / 2 := by
  have h1 : Phi (-0) = Q_tail 0 := Phi_neg 0
  simp only [neg_zero] at h1
  unfold Q_tail at h1
  linarith

lemma Q_tail_zero : Q_tail 0 = 1 / 2 := by
  unfold Q_tail; rw [Phi_zero]; norm_num

lemma Q_tail_lt_half_of_pos {x : ℝ} (hx : 0 < x) : Q_tail x < 1 / 2 := by
  rw [← Q_tail_zero]
  exact Q_tail_strictAnti hx

lemma Q_tail_le_exp_neg_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    Q_tail x ≤ Real.exp (-(x ^ 2) / 2) := by
  rw [Q_tail_eq_integral_Ioi]
  have h_le : ∀ t ∈ Ioi x, phi t ≤ Real.exp (-(x ^ 2) / 2) * phi (t - x) := by
    intro t ht
    unfold phi
    have hsq : -(t ^ 2) / 2 ≤ -(x ^ 2) / 2 + -((t - x) ^ 2) / 2 := by
      have : x < t := ht
      nlinarith
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2 + -((t - x) ^ 2) / 2) := by
            gcongr
      _ = Real.exp (-(x ^ 2) / 2) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((t - x) ^ 2) / 2)) := by
            rw [Real.exp_add]; ring
  have hint_rhs : IntegrableOn (fun t : ℝ => Real.exp (-(x ^ 2) / 2) * phi (t - x)) (Ioi x) volume :=
    (integrable_phi.comp_sub_right x).const_mul _ |>.integrableOn
  have hmono : ∫ t in Ioi x, phi t ≤ ∫ t in Ioi x, Real.exp (-(x ^ 2) / 2) * phi (t - x) :=
    setIntegral_mono_on integrable_phi.integrableOn hint_rhs measurableSet_Ioi h_le
  have hshift : ∫ t in Ioi x, phi (t - x) = Q_tail 0 := by
    rw [Q_tail_eq_integral_Ioi]
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_sub_right_eq_self (fun u => (Ioi (0 : ℝ)).indicator phi u) x]
    congr 1; ext t
    by_cases ht : x < t
    · have h0 : (0 : ℝ) < t - x := by linarith
      simp [Set.indicator, ht, h0]
    · have h0 : ¬ (0 : ℝ) < t - x := by linarith
      simp [Set.indicator, ht, h0]
  rw [integral_const_mul, hshift, Q_tail_zero] at hmono
  linarith [Real.exp_pos (-(x ^ 2) / 2)]

lemma Q_tail_tendsto_zero_atTop : Tendsto Q_tail atTop (𝓝 0) := by
  have hexp : Tendsto (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
      (tendsto_id.atTop_mul_atTop₀ tendsto_id).congr (fun x => (sq x).symm)
    have hdiv : Tendsto (fun x : ℝ => -(1 / 2 : ℝ) * x ^ 2) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) hsq
    exact hdiv.congr fun x => by ring
  refine squeeze_zero' (Filter.Eventually.of_forall Q_tail_nonneg) ?_ hexp
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact Q_tail_le_exp_neg_sq_div_two hx

lemma Phi_tendsto_one_atTop : Tendsto Phi atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub Q_tail_tendsto_zero_atTop
  rw [sub_zero] at h
  exact h.congr fun x => by unfold Q_tail; ring

lemma Phi_tendsto_zero_atBot : Tendsto Phi atBot (𝓝 0) := by
  have h := Q_tail_tendsto_zero_atTop.comp tendsto_neg_atBot_atTop
  exact h.congr fun x => by
    simp only [Function.comp_apply]
    have h1 := Phi_neg (-x)
    simpa using h1.symm

lemma Phi_z_eps {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : Phi (z_eps ε) = ε := by
  have hne : {x : ℝ | ε ≤ Phi x}.Nonempty := by
    have h := Phi_tendsto_one_atTop.eventually (Ioi_mem_nhds hε1)
    rcases h.exists with ⟨x, hx⟩
    exact ⟨x, le_of_lt hx⟩
  have hbdd : BddBelow {x : ℝ | ε ≤ Phi x} := by
    have h := Phi_tendsto_zero_atBot.eventually (Iio_mem_nhds hε0)
    rw [Filter.eventually_atBot] at h
    rcases h with ⟨M, hM⟩
    refine ⟨M, fun x hx => ?_⟩
    by_contra hlt
    push Not at hlt
    have := hM x (le_of_lt hlt)
    linarith [hx.out]
  have h_closed : IsClosed {x : ℝ | ε ≤ Phi x} :=
    isClosed_le continuous_const Phi_continuous
  have hmem : z_eps ε ∈ {x : ℝ | ε ≤ Phi x} :=
    h_closed.csInf_mem hne hbdd
  have hge : ε ≤ Phi (z_eps ε) := hmem
  by_contra hne_eq
  have hgt : ε < Phi (z_eps ε) := lt_of_le_of_ne hge (Ne.symm hne_eq)
  have hnhds : ∀ᶠ x in 𝓝 (z_eps ε), ε < Phi x :=
    (Phi_continuous.continuousAt).eventually (Ioi_mem_nhds hgt)
  rw [Metric.eventually_nhds_iff] at hnhds
  rcases hnhds with ⟨δ, hδ, hball⟩
  have hmem' : z_eps ε - δ / 2 ∈ {x : ℝ | ε ≤ Phi x} := by
    have hdist : dist (z_eps ε - δ / 2) (z_eps ε) < δ := by
      rw [Real.dist_eq, show z_eps ε - δ / 2 - z_eps ε = -(δ / 2) by ring, abs_neg,
        abs_of_pos (by linarith)]
      linarith
    exact le_of_lt (hball hdist)
  have hle : z_eps ε ≤ z_eps ε - δ / 2 := csInf_le hbdd hmem'
  linarith

/-! ### Key Gaussian identity (eq. (9) of `main.tex`) -/

/-- Exact Gaussian identity (eq. (9) of `main.tex`):
for `c ∈ (0, 1)` and `a > 0`, with `λ = c / (1 - c²)`,
`λ ∫_ℝ e^{-λ u} Q((c a² / 2 - u) / (a √(1 - c²))) du = 1`. -/
theorem twoexp_identity {c a : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (ha : 0 < a) :
    lam c * ∫ u : ℝ,
      Real.exp (-lam c * u) * Q_tail ((c * a ^ 2 / 2 - u) / (a * Real.sqrt (1 - c ^ 2))) = 1 := by
  have h1c : 0 < 1 - c ^ 2 := by nlinarith
  have hlam : 0 < lam c := div_pos hc0 h1c
  set σ : ℝ := a * Real.sqrt (1 - c ^ 2) with hσ_def
  set m : ℝ := c * a ^ 2 / 2 with hm_def
  have hσ : 0 < σ := mul_pos ha (Real.sqrt_pos.mpr h1c)
  -- Key algebraic identity: -λ m + λ² σ² / 2 = 0
  have halg : -lam c * m + (lam c) ^ 2 * σ ^ 2 / 2 = 0 := by
    rw [hσ_def, hm_def, mul_pow, Real.sq_sqrt (le_of_lt h1c)]
    unfold lam
    field_simp [h1c.ne']
    ring
  -- Step 1: Compute (1/σ) ∫_ℝ exp(-λ u) * phi ((m - u) / σ) du = 1
  have hint_phi_shift : Integrable (fun u : ℝ => Real.exp (-lam c * u) * phi ((m - u) / σ)) volume := by
    have h_eq : (fun u : ℝ => Real.exp (-lam c * u) * phi ((m - u) / σ)) =
        (fun u : ℝ => phi ((m - u) / σ - lam c * σ)) := by
      ext u
      unfold phi
      rw [← mul_assoc, mul_comm (Real.exp (-lam c * u)), mul_assoc, ← Real.exp_add]
      congr 2
      have hsub : -lam c * u + -(((m - u) / σ) ^ 2) / 2 =
          -(((m - u) / σ - lam c * σ) ^ 2) / 2 + (-lam c * m + (lam c) ^ 2 * σ ^ 2 / 2) := by
        field_simp [hσ.ne']
        ring
      rw [hsub, halg, add_zero]
    rw [h_eq]
    -- u ↦ phi ((m - u)/σ - λ σ) = phi ((-1/σ) * u + (m/σ - λ σ))
    have hlin : (fun u : ℝ => phi ((m - u) / σ - lam c * σ)) =
        (fun u : ℝ => phi ((-σ⁻¹) * u + (m / σ - lam c * σ))) := by
      ext u; congr 1; field_simp [hσ.ne']; ring
    rw [hlin]
    exact (integrable_phi.comp_add_right _).comp_mul_left' (neg_ne_zero.mpr (inv_ne_zero hσ.ne'))
  have hval_phi : (1 / σ) * ∫ u : ℝ, Real.exp (-lam c * u) * phi ((m - u) / σ) = 1 := by
    have h_eq : (fun u : ℝ => Real.exp (-lam c * u) * phi ((m - u) / σ)) =
        (fun u : ℝ => phi ((-σ⁻¹) * u + (m / σ - lam c * σ))) := by
      ext u
      unfold phi
      rw [← mul_assoc, mul_comm (Real.exp (-lam c * u)), mul_assoc, ← Real.exp_add]
      congr 2
      have hsub : -lam c * u + -(((m - u) / σ) ^ 2) / 2 =
          -((-σ⁻¹ * u + (m / σ - lam c * σ)) ^ 2) / 2 + (-lam c * m + (lam c) ^ 2 * σ ^ 2 / 2) := by
        field_simp [hσ.ne']
        ring
      rw [hsub, halg, add_zero]
    rw [h_eq, MeasureTheory.Measure.integral_comp_mul_left (fun y => phi (y + (m / σ - lam c * σ))) (-σ⁻¹),
      MeasureTheory.integral_add_right_eq_self phi (m / σ - lam c * σ),
      inv_neg, inv_inv, abs_neg, abs_of_pos hσ, smul_eq_mul, integral_phi_eq_one]
    field_simp [hσ.ne']
  -- Step 2: Integrability of exp(-λ u) * Q_tail ((m - u) / σ) on ℝ
  have hint_Q : Integrable (fun u : ℝ => Real.exp (-lam c * u) * Q_tail ((m - u) / σ)) volume := by
    have h_meas : AEStronglyMeasurable
        (fun u : ℝ => Real.exp (-lam c * u) * Q_tail ((m - u) / σ)) volume :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (Q_tail_continuous.comp ((continuous_const.sub continuous_id).div_const σ))).aestronglyMeasurable
    have h_right : IntegrableOn (fun u : ℝ => Real.exp (-lam c * u) * Q_tail ((m - u) / σ))
        (Ioi m) volume := by
      refine Integrable.mono' (integrableOn_exp_mul_Ioi (by linarith : -lam c < 0) m)
        h_meas.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (Q_tail_nonneg _))]
      exact mul_le_of_le_one_right (le_of_lt (Real.exp_pos _)) (Q_tail_le_one _)
    have h_left : IntegrableOn (fun u : ℝ => Real.exp (-lam c * u) * Q_tail ((m - u) / σ))
        (Iic m) volume := by
      have hdom : IntegrableOn
          (fun u : ℝ => Real.sqrt (2 * Real.pi) * (Real.exp (-lam c * u) * phi ((m - u) / σ)))
          (Iic m) volume :=
        (hint_phi_shift.const_mul _).integrableOn
      refine Integrable.mono' hdom h_meas.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
      have harg : 0 ≤ (m - u) / σ := div_nonneg (by linarith [hu.out]) (le_of_lt hσ)
      rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (Q_tail_nonneg _))]
      have hq := Q_tail_le_exp_neg_sq_div_two harg
      have hphi_eq : Real.sqrt (2 * Real.pi) * phi ((m - u) / σ) =
          Real.exp (-(((m - u) / σ) ^ 2) / 2) := by
        unfold phi
        rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]
      calc
        Real.exp (-lam c * u) * Q_tail ((m - u) / σ)
          ≤ Real.exp (-lam c * u) * Real.exp (-(((m - u) / σ) ^ 2) / 2) :=
              mul_le_mul_of_nonneg_left hq (le_of_lt (Real.exp_pos _))
        _ = Real.sqrt (2 * Real.pi) * (Real.exp (-lam c * u) * phi ((m - u) / σ)) := by
              rw [← hphi_eq]; ring
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := m)]
    exact h_left.union h_right
  -- Step 3: Integration by parts on ℝ with F(u) = -(1/λ) exp(-λ u) Q_tail ((m - u) / σ)
  let F : ℝ → ℝ := fun u => -(lam c)⁻¹ * Real.exp (-lam c * u) * Q_tail ((m - u) / σ)
  have hderiv : ∀ u : ℝ, HasDerivAt F
      (Real.exp (-lam c * u) * Q_tail ((m - u) / σ) -
        (lam c * σ)⁻¹ * (Real.exp (-lam c * u) * phi ((m - u) / σ))) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => -(lam c)⁻¹ * Real.exp (-lam c * x))
        (Real.exp (-lam c * u)) u := by
      have h := (((hasDerivAt_id' u).const_mul (-lam c)).exp).const_mul (-(lam c)⁻¹)
      convert h using 1
      field_simp [hlam.ne']
    have h2 : HasDerivAt (fun x : ℝ => Q_tail ((m - x) / σ))
        (σ⁻¹ * phi ((m - u) / σ)) u := by
      have hlin : HasDerivAt (fun x : ℝ => (m - x) / σ) (-σ⁻¹) u := by
        have h := ((hasDerivAt_id' u).const_sub m).div_const σ
        convert h using 1
        ring
      have hcomp := (hasDerivAt_Q_tail ((m - u) / σ)).comp u hlin
      have hderiv_val : -phi ((m - u) / σ) * -σ⁻¹ = σ⁻¹ * phi ((m - u) / σ) := by ring
      rw [hderiv_val] at hcomp
      exact hcomp
    have hmul := h1.mul h2
    convert hmul using 1
    field_simp [hlam.ne', hσ.ne']
    ring
  have hF_top : Tendsto F atTop (𝓝 0) := by
    have hdom : Tendsto (fun u : ℝ => (lam c)⁻¹ * Real.exp (-lam c * u)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -lam c < 0) tendsto_id)).const_mul _
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards with u
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hlam),
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (Q_tail_nonneg _)]
    exact mul_le_of_le_one_right (by positivity) (Q_tail_le_one _)
  have hF_bot : Tendsto F atBot (𝓝 0) := by
    have hdom : Tendsto (fun u : ℝ => (lam c)⁻¹ * Real.exp (-(((m - u) / σ - lam c * σ) ^ 2) / 2))
        atBot (𝓝 0) := by
      have h_lin : Tendsto (fun u : ℝ => (m - u) / σ - lam c * σ) atBot atTop := by
        have h1 : Tendsto (fun u : ℝ => m - u) atBot atTop :=
          ((tendsto_const_nhds (x := m)).add_atTop tendsto_neg_atBot_atTop).congr fun u => by
            simp only [sub_eq_add_neg]
        exact (h1.atTop_div_const hσ).atTop_add tendsto_const_nhds
      have h_sq : Tendsto (fun u : ℝ => ((m - u) / σ - lam c * σ) ^ 2) atBot atTop :=
        (h_lin.atTop_mul_atTop₀ h_lin).congr fun u => (sq _).symm
      have h_exp : Tendsto (fun u : ℝ => Real.exp (-(((m - u) / σ - lam c * σ) ^ 2) / 2))
          atBot (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        exact (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0) h_sq).congr
          fun u => by ring
      simpa using h_exp.const_mul (lam c)⁻¹
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_le_atBot m] with u hu
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hlam),
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (Q_tail_nonneg _)]
    have harg : 0 ≤ (m - u) / σ := div_nonneg (by linarith) (le_of_lt hσ)
    have hq := Q_tail_le_exp_neg_sq_div_two harg
    have hsub : -lam c * u + -(((m - u) / σ) ^ 2) / 2 =
        -(((m - u) / σ - lam c * σ) ^ 2) / 2 := by
      have h1 : -lam c * u + -(((m - u) / σ) ^ 2) / 2 =
          -(((m - u) / σ - lam c * σ) ^ 2) / 2 + (-lam c * m + (lam c) ^ 2 * σ ^ 2 / 2) := by
        field_simp [hσ.ne']
        ring
      rw [h1, halg, add_zero]
    calc
      (lam c)⁻¹ * Real.exp (-lam c * u) * Q_tail ((m - u) / σ)
        ≤ (lam c)⁻¹ * Real.exp (-lam c * u) * Real.exp (-(((m - u) / σ) ^ 2) / 2) := by
            gcongr
      _ = (lam c)⁻¹ * Real.exp (-lam c * u + -(((m - u) / σ) ^ 2) / 2) := by
            rw [mul_assoc, ← Real.exp_add]
      _ = (lam c)⁻¹ * Real.exp (-(((m - u) / σ - lam c * σ) ^ 2) / 2) := by rw [hsub]
  have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv
    (hint_Q.sub (hint_phi_shift.const_mul _)) hF_bot hF_top
  rw [sub_self, integral_sub hint_Q (hint_phi_shift.const_mul _), integral_const_mul] at hftc
  have heq : ∫ u : ℝ, Real.exp (-lam c * u) * Q_tail ((m - u) / σ) =
      (lam c * σ)⁻¹ * ∫ u : ℝ, Real.exp (-lam c * u) * phi ((m - u) / σ) := by linarith
  rw [heq]
  calc
    lam c * ((lam c * σ)⁻¹ * ∫ u : ℝ, Real.exp (-lam c * u) * phi ((m - u) / σ))
      = (1 / σ) * ∫ u : ℝ, Real.exp (-lam c * u) * phi ((m - u) / σ) := by
          field_simp [hlam.ne', hσ.ne']
    _ = 1 := hval_phi

end InfoTheory.PaperProofs.AwgnFourthOrderConeConverse

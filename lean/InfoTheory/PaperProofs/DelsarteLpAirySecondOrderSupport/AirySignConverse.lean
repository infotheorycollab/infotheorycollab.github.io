import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.AiryHeatKernel
import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.FourierLaplace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Theorem 1, Part I: Sharp 1-D Airy Sign-Uncertainty Converse

This module proves the converse direction of Theorem 1 (`thm:airy`): if a finite signed
Borel measure `μ = μ₁ - μ₂` on `ℝ` satisfies `μ ≤ 0` on `(-∞, 0]`, `∫ dμ ≥ 0`, and its
bilateral Laplace transform `F(w) = ∫ e^{w τ} dμ(τ)` obeys
`‖F(w)‖ ≤ C exp(h̃ Re w + Re(w³)/12)` on `{Re w > 0}` with `h̃ < |a₁| = -airyZero 0`,
then `μ₁ = μ₂`.
-/

open MeasureTheory Set Filter Topology Complex
open scoped ContDiff

namespace InfoTheory.PaperProofs.DelsarteLpAirySecondOrder

/-! ### Part 1: Elementary Beta integral and Abel fractional representation -/

/-- Elementary Beta(1/2, 1/2) integral: for `s < z`,
`∫ t in Ioo s z, (√((z - t) * (t - s)))⁻¹ = π`. -/
lemma beta_half_integral {s z : ℝ} (hsz : s < z) :
    ∫ t in Ioo s z, (Real.sqrt ((z - t) * (t - s)))⁻¹ = Real.pi := by
  let f : ℝ → ℝ := fun t => Real.arcsin ((2 * t - (z + s)) / (z - s))
  have hdz : 0 < z - s := sub_pos.mpr hsz
  have hderiv : ∀ t ∈ Ioo s z,
      HasDerivAt f (Real.sqrt ((z - t) * (t - s)))⁻¹ t := by
    intro t ht
    have h1 : 0 < z - t := sub_pos.mpr ht.2
    have h2 : 0 < t - s := sub_pos.mpr ht.1
    have hu : HasDerivAt (fun x : ℝ => (2 * x - (z + s)) / (z - s)) (2 / (z - s)) t := by
      have := (((hasDerivAt_id t).const_mul 2).sub_const (z + s)).div_const (z - s)
      exact this.congr_deriv (by ring)
    have hne1 : (2 * t - (z + s)) / (z - s) ≠ -1 := by
      intro heq; rw [div_eq_iff hdz.ne'] at heq; linarith
    have hne2 : (2 * t - (z + s)) / (z - s) ≠ 1 := by
      intro heq; rw [div_eq_iff hdz.ne'] at heq; linarith
    have hcomp := (Real.hasDerivAt_arcsin hne1 hne2).comp t hu
    refine hcomp.congr_deriv ?_
    have hsq : 1 - ((2 * t - (z + s)) / (z - s)) ^ 2 =
        (4 * ((z - t) * (t - s))) / (z - s) ^ 2 := by
      field_simp [hdz.ne']; ring
    rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
      Real.sqrt_sq hdz.le]
    have hsr : Real.sqrt ((z - t) * (t - s)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos h1 h2)).ne'
    field_simp [hdz.ne', hsr]
  have hcont_f : Continuous f :=
    Real.continuous_arcsin.comp (((continuous_const.mul continuous_id).sub continuous_const).div_const _)
  have hint_ioc : IntegrableOn (fun t : ℝ => (Real.sqrt ((z - t) * (t - s)))⁻¹) (Ioc s z) volume :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont_f.continuousOn
      (fun t ht => hderiv t ht) (fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hint_ivl : IntervalIntegrable (fun t : ℝ => (Real.sqrt ((z - t) * (t - s)))⁻¹) volume s z :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hsz.le).mpr hint_ioc
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsz.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsz.le hcont_f.continuousOn
      (fun t ht => hderiv t ht) hint_ivl]
  dsimp only [f]
  have hz_val : (2 * z - (z + s)) / (z - s) = 1 := by field_simp [hdz.ne']; ring
  have hs_val : (2 * s - (z + s)) / (z - s) = -1 := by field_simp [hdz.ne']; ring
  rw [hz_val, hs_val, Real.arcsin_one, Real.arcsin_neg, Real.arcsin_one]; ring

/-- Abel fractional representation for `C¹` functions vanishing on `(-∞, δ₀]` with
bounded derivative: `q(z) = π⁻¹ ∫_{δ₀}^z q̃(t) / √(z - t) dt` where
`q̃(t) = ∫_{δ₀}^t q'(s) / √(t - s) ds` satisfies `‖q̃(t)‖ ≤ 2 M' √(t - δ₀)`. -/
lemma abel_representation_of_C1 {q q' : ℝ → ℂ} {δ₀ M' : ℝ} (hM' : 0 ≤ M')
    (hq_zero : ∀ x ≤ δ₀, q x = 0)
    (hq_deriv : ∀ x : ℝ, HasDerivAt q (q' x) x)
    (hq'_cont : Continuous q')
    (hq'_bdd : ∀ x : ℝ, ‖q' x‖ ≤ M') :
    let qtilde : ℝ → ℂ := fun t => ∫ s in Ioo δ₀ t, q' s * ((Real.sqrt (t - s) : ℝ) : ℂ)⁻¹
    (∀ t ≥ δ₀, ‖qtilde t‖ ≤ 2 * M' * Real.sqrt (t - δ₀)) ∧
    (∀ z > δ₀, q z = (Real.pi : ℂ)⁻¹ *
      ∫ t in Ioo δ₀ z, qtilde t * ((Real.sqrt (z - t) : ℝ) : ℂ)⁻¹) := by
  intro qtilde
  -- Helper: `∫ s in Ioo a b, (√(b - s))⁻¹ = 2 * √(b - a)` for `a < b`:
  have hsqrt_int : ∀ a b : ℝ, a < b →
      IntegrableOn (fun s : ℝ => (Real.sqrt (b - s))⁻¹) (Ioo a b) volume ∧
      ∫ s in Ioo a b, (Real.sqrt (b - s))⁻¹ = 2 * Real.sqrt (b - a) := by
    intro a b hab
    let F : ℝ → ℝ := fun s => -2 * Real.sqrt (b - s)
    have hF_deriv : ∀ s ∈ Ioo a b, HasDerivAt F (Real.sqrt (b - s))⁻¹ s := by
      intro s hs
      have hpos : 0 < b - s := sub_pos.mpr hs.2
      have h1 := ((hasDerivAt_const s b).sub (hasDerivAt_id s)).sqrt hpos.ne'
      refine (h1.const_mul (-2)).congr_deriv ?_
      have hsr : Real.sqrt (b - s) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      dsimp only [Pi.sub_apply, id]; field_simp [hsr]; ring
    have hF_cont : Continuous F :=
      continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))
    have hint_ioc : IntegrableOn (fun s : ℝ => (Real.sqrt (b - s))⁻¹) (Ioc a b) volume :=
      intervalIntegral.integrableOn_deriv_of_nonneg hF_cont.continuousOn
        hF_deriv (fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hint : IntegrableOn (fun s : ℝ => (Real.sqrt (b - s))⁻¹) (Ioo a b) volume :=
      hint_ioc.mono_set Ioo_subset_Ioc_self
    refine ⟨hint, ?_⟩
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hF_cont.continuousOn
        hF_deriv ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr hint_ioc)]
    simp [F]
  -- 1. Norm bound on `qtilde`:
  have hqt_bdd : ∀ t ≥ δ₀, ‖qtilde t‖ ≤ 2 * M' * Real.sqrt (t - δ₀) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [qtilde]
    · obtain ⟨hint_sr, hval_sr⟩ := hsqrt_int δ₀ t hlt
      have hint_qt : IntegrableOn (fun s : ℝ => q' s * ((Real.sqrt (t - s) : ℝ) : ℂ)⁻¹) (Ioo δ₀ t) volume := by
        refine (hint_sr.const_mul M').mono' ?_ ?_
        · exact (hq'_cont.measurable.mul ((Complex.continuous_ofReal.measurable.comp
            (Real.continuous_sqrt.measurable.comp (measurable_const.sub measurable_id))).inv)).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_mul_of_nonneg_right (hq'_bdd s) (inv_nonneg.mpr (Real.sqrt_nonneg _))
      calc ‖qtilde t‖
          ≤ ∫ s in Ioo δ₀ t, ‖q' s * ((Real.sqrt (t - s) : ℝ) : ℂ)⁻¹‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s in Ioo δ₀ t, M' * (Real.sqrt (t - s))⁻¹ := by
            refine setIntegral_mono_on hint_qt.norm (hint_sr.const_mul M') measurableSet_Ioo fun s _ => ?_
            rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
            exact mul_le_mul_of_nonneg_right (hq'_bdd s) (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ = M' * (2 * Real.sqrt (t - δ₀)) := by rw [integral_const_mul, hval_sr]
        _ = 2 * M' * Real.sqrt (t - δ₀) := by ring
  refine ⟨hqt_bdd, fun z hz => ?_⟩
  -- 2. Fubini on `{(t, s) : δ₀ < s < t < z}`:
  let K : ℝ × ℝ → ℂ := fun p =>
    if p.2 < p.1 then q' p.2 * ((Real.sqrt ((z - p.1) * (p.1 - p.2)) : ℝ) : ℂ)⁻¹ else 0
  have hK_int : Integrable K ((volume.restrict (Ioo δ₀ z)).prod (volume.restrict (Ioo δ₀ z))) := by
    have hdom_inner : ∀ s ∈ Ioo δ₀ z,
        IntegrableOn (fun t : ℝ => if s < t then M' * (Real.sqrt ((z - t) * (t - s)))⁻¹ else 0) (Ioo δ₀ z) volume ∧
        ∫ t in Ioo δ₀ z, (if s < t then M' * (Real.sqrt ((z - t) * (t - s)))⁻¹ else 0) = M' * Real.pi := by
      intro s hs
      have hbeta := beta_half_integral hs.2
      have hint_b : IntegrableOn (fun t : ℝ => (Real.sqrt ((z - t) * (t - s)))⁻¹) (Ioo s z) volume := by
        let f : ℝ → ℝ := fun t => Real.arcsin ((2 * t - (z + s)) / (z - s))
        have hdz : 0 < z - s := sub_pos.mpr hs.2
        have hcont_f : Continuous f :=
          Real.continuous_arcsin.comp (((continuous_const.mul continuous_id).sub continuous_const).div_const _)
        exact (intervalIntegral.integrableOn_deriv_of_nonneg hcont_f.continuousOn
            (fun t ht => by
              have h1 : 0 < z - t := sub_pos.mpr ht.2
              have h2 : 0 < t - s := sub_pos.mpr ht.1
              have hu : HasDerivAt (fun x : ℝ => (2 * x - (z + s)) / (z - s)) (2 / (z - s)) t :=
                ((((hasDerivAt_id t).const_mul 2).sub_const (z + s)).div_const (z - s)).congr_deriv (by ring)
              have hne1 : (2 * t - (z + s)) / (z - s) ≠ -1 := fun heq => by rw [div_eq_iff hdz.ne'] at heq; linarith
              have hne2 : (2 * t - (z + s)) / (z - s) ≠ 1 := fun heq => by rw [div_eq_iff hdz.ne'] at heq; linarith
              refine ((Real.hasDerivAt_arcsin hne1 hne2).comp t hu).congr_deriv ?_
              have hsq : 1 - ((2 * t - (z + s)) / (z - s)) ^ 2 = (4 * ((z - t) * (t - s))) / (z - s) ^ 2 := by
                field_simp [hdz.ne']; ring
              rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
                show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
                Real.sqrt_sq hdz.le]
              have hsr : Real.sqrt ((z - t) * (t - s)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos h1 h2)).ne'
              field_simp [hdz.ne', hsr])
            (fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _))).mono_set Ioo_subset_Ioc_self
      have heq_ind : Set.EqOn (fun t : ℝ => if s < t then M' * (Real.sqrt ((z - t) * (t - s)))⁻¹ else 0)
          ((Ioo s z).indicator fun t : ℝ => M' * (Real.sqrt ((z - t) * (t - s)))⁻¹) (Ioo δ₀ z) := by
        intro t ht
        by_cases hst : s < t
        · simp [hst, Set.mem_Ioo, ht.2]
        · simp [hst, Set.mem_Ioo]
      have hint_ind : IntegrableOn ((Ioo s z).indicator fun t : ℝ => M' * (Real.sqrt ((z - t) * (t - s)))⁻¹) (Ioo δ₀ z) volume := by
        rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict measurableSet_Ioo,
          Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo hs.1.le (le_refl z))]
        exact hint_b.const_mul M'
      refine ⟨hint_ind.congr_fun heq_ind.symm measurableSet_Ioo, ?_⟩
      rw [setIntegral_congr_fun measurableSet_Ioo heq_ind,
        setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo hs.1.le (le_refl z)),
        integral_const_mul, hbeta]
    -- Use Tonelli (`integrable_prod_iff` via `lintegral_prod_symm`):
    have hK_meas : AEStronglyMeasurable K ((volume.restrict (Ioo δ₀ z)).prod (volume.restrict (Ioo δ₀ z))) := by
      have hopen : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} := isOpen_lt continuous_snd continuous_fst |>.measurableSet
      refine Measurable.aestronglyMeasurable ?_
      refine Measurable.ite hopen ?_ measurable_const
      exact (hq'_cont.measurable.comp measurable_snd).mul
        ((Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp
          ((measurable_const.sub measurable_fst).mul (measurable_fst.sub measurable_snd)))).inv)
    have hK_fin : ∫⁻ p : ℝ × ℝ, ‖K p‖ₑ ∂((volume.restrict (Ioo δ₀ z)).prod (volume.restrict (Ioo δ₀ z))) < ⊤ := by
      rw [lintegral_prod_symm _ hK_meas.enorm]
      have hle : ∫⁻ s in Ioo δ₀ z, ∫⁻ t in Ioo δ₀ z, ‖K (t, s)‖ₑ ≤
          ∫⁻ s in Ioo δ₀ z, ENNReal.ofReal (M' * Real.pi) := by
        refine setLIntegral_mono_ae (by fun_prop) (Filter.Eventually.of_forall fun s hs => ?_)
        obtain ⟨hint_s, hval_s⟩ := hdom_inner s hs
        have hinner_le : ∫⁻ t in Ioo δ₀ z, ‖K (t, s)‖ₑ ≤
            ∫⁻ t in Ioo δ₀ z, ENNReal.ofReal (if s < t then M' * (Real.sqrt ((z - t) * (t - s)))⁻¹ else 0) := by
          have hm_rhs : AEMeasurable (fun t : ℝ => ENNReal.ofReal (if s < t then M' * (Real.sqrt ((z - t) * (t - s)))⁻¹ else 0))
              (volume.restrict (Ioo δ₀ z)) :=
            (Measurable.ennreal_ofReal (Measurable.ite (isOpen_lt continuous_const continuous_id).measurableSet
              (measurable_const.mul ((Real.continuous_sqrt.measurable.comp
                ((measurable_const.sub measurable_id).mul (measurable_id.sub measurable_const))).inv))
              measurable_const)).aemeasurable
          refine setLIntegral_mono_ae hm_rhs (Filter.Eventually.of_forall fun t _ => ?_)
          dsimp only [K]
          by_cases hst : s < t
          · rw [if_pos hst, if_pos hst, ← ofReal_norm_eq_enorm, norm_mul, norm_inv, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hq'_bdd s) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
          · simp [hst]
        refine le_trans hinner_le ?_
        rw [← ofReal_integral_eq_lintegral_ofReal hint_s (Filter.Eventually.of_forall fun t => by dsimp only; split_ifs <;> positivity), hval_s]
      refine lt_of_le_of_lt hle ?_
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
    exact ⟨hK_meas, hK_fin⟩
  -- Apply `integral_integral_swap` to `K`:
  have hswap := integral_integral_swap (f := fun t s => K (t, s)) hK_int
  -- Left-hand side of `hswap` equals `∫ t in Ioo δ₀ z, qtilde t * (√(z - t))⁻¹`:
  have hlhs : ∫ t in Ioo δ₀ z, ∫ s in Ioo δ₀ z, K (t, s) =
      ∫ t in Ioo δ₀ z, qtilde t * ((Real.sqrt (z - t) : ℝ) : ℂ)⁻¹ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have heq_s : Set.EqOn (fun s => K (t, s))
        ((Ioo δ₀ t).indicator fun s => q' s * ((Real.sqrt (t - s) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (z - t) : ℝ) : ℂ)⁻¹)
        (Ioo δ₀ z) := by
      intro s hs
      dsimp only [K]
      by_cases hst : s < t
      · rw [if_pos hst, Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hs.1, hst⟩), mul_assoc, ← mul_inv,
          ← Complex.ofReal_mul, ← Real.sqrt_mul (sub_nonneg.mpr hst.le), mul_comm (t - s)]
      · rw [if_neg hst, Set.indicator_of_notMem (fun h => hst (Set.mem_Ioo.mp h).2)]
    rw [setIntegral_congr_fun measurableSet_Ioo heq_s, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo (le_refl δ₀) ht.2.le), integral_mul_const]
  -- Right-hand side of `hswap` equals `(π : ℂ) * q z`:
  have hrhs : ∫ s in Ioo δ₀ z, ∫ t in Ioo δ₀ z, K (t, s) = (Real.pi : ℂ) * q z := by
    have hinner : ∀ s ∈ Ioo δ₀ z, ∫ t in Ioo δ₀ z, K (t, s) = q' s * (Real.pi : ℂ) := by
      intro s hs
      have heq_t : Set.EqOn (fun t => K (t, s))
          ((Ioo s z).indicator fun t => q' s * ((Real.sqrt ((z - t) * (t - s)) : ℝ) : ℂ)⁻¹) (Ioo δ₀ z) := by
        intro t ht
        dsimp only [K]
        by_cases hst : s < t
        · rw [if_pos hst, Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hst, ht.2⟩)]
        · rw [if_neg hst, Set.indicator_of_notMem (fun h => hst (Set.mem_Ioo.mp h).1)]
      rw [setIntegral_congr_fun measurableSet_Ioo heq_t, setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo hs.1.le (le_refl z)), integral_const_mul]
      have hcast : ∫ t in Ioo s z, ((Real.sqrt ((z - t) * (t - s)) : ℝ) : ℂ)⁻¹ =
          ((∫ t in Ioo s z, (Real.sqrt ((z - t) * (t - s)))⁻¹ : ℝ) : ℂ) := by
        have h1 : (fun t : ℝ => ((Real.sqrt ((z - t) * (t - s)) : ℝ) : ℂ)⁻¹) =
            fun t : ℝ => (((Real.sqrt ((z - t) * (t - s)))⁻¹ : ℝ) : ℂ) := by ext t; push_cast; rfl
        rw [h1]; exact integral_ofReal
      rw [hcast, beta_half_integral hs.2]
    rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_mul_const, mul_comm]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hq_deriv x) (hq'_cont.intervalIntegrable δ₀ z),
      hq_zero δ₀ (le_refl δ₀), sub_zero]
  rw [← hlhs, hswap, hrhs, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Real.pi_pos.ne'), one_mul]

/-! ### Part 2: Airy-zero sum `S_airy`, difference `D_airy`, and Abel identity `eq:abel-D` -/

/-- Shifted Airy-zero sum `S(ε, -z) = 4^{1/3} ∑_k (e^{ε a_k} / Ai'(a_k)²) Ai(4^{1/3}(a_k + z))`. -/
noncomputable def S_airy (ε z : ℝ) : ℝ :=
  (4 : ℝ) ^ (1 / 3 : ℝ) *
    ∑' k : ℕ, (Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) *
      Ai ((4 : ℝ) ^ (1 / 3 : ℝ) * (airyZero k + z))

/-- Difference `D(ε, z) = S(ε, -z) - exp(-ε z + ε³/12)`. -/
noncomputable def D_airy (ε z : ℝ) : ℝ :=
  S_airy ε z - Real.exp (-ε * z + ε ^ 3 / 12)

/-- Summability of the Airy-zero weights `e^{ε a_k} / Ai'(a_k)²` for any `ε > 0`. -/
lemma summable_airy_weights {ε : ℝ} (hε : 0 < ε) :
    Summable (fun k : ℕ => Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) := by
  obtain ⟨c₁, hc₁, hgrowth⟩ := airyZero_growth
  have hAi'0 : 0 < Ai' 0 ^ 2 := by
    have hne : Ai' 0 ≠ 0 := by
      have := Ai'_airyZero_ne_zero 0
      -- Actually `Ai' 0 ^ 2 > 0` follows from `0 < Ai' 0 ^ 2`? Wait: we only know `Ai' 0 ^ 2 ≤ Ai'(a_k)²`,
      -- let's check `Ai' 0 ≠ 0` directly via `Ai 0 > 0` and `Ai_strictAnti`? Even easier: `c := ε * c₁ > 0`!
      -- Wait: `Ai' 0 ≠ 0` is already proved in `AiryZeros.lean`? Let's check: if `Ai' 0 = 0`, `Ai'' = x Ai ≥ 0` on `[0, ∞)` so `Ai'` is increasing on `[0, ∞)` so `Ai(x) ≥ Ai(0) > 0` contradicting `Ai(x) → 0`!
      intro h0
      have hAi0 : 0 < Ai 0 := Ai_pos_of_nonneg (le_refl 0)
      have hAi'_nonneg : ∀ x ≥ (0 : ℝ), 0 ≤ Ai' x := by
        intro x hx
        have hmono : MonotoneOn Ai' (Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun t _ => (hasDerivAt_Ai' t).continuousAt.continuousWithinAt)
            (fun t _ => (hasDerivAt_Ai' t).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              rw [(hasDerivAt_Ai' t).deriv]
              have ht0 : 0 ≤ t := (Set.mem_Ioi.mp (by simpa [interior_Ici] using ht)).le
              exact mul_nonneg ht0 (Ai_pos_of_nonneg ht0).le)
        rw [← h0]; exact hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hx) hx
      have hAi_mono : MonotoneOn Ai (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (hasDerivAt_Ai t).continuousAt.continuousWithinAt)
          (fun t _ => (hasDerivAt_Ai t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hasDerivAt_Ai t).deriv]
            have ht0 : 0 ≤ t := (Set.mem_Ioi.mp (by simpa [interior_Ici] using ht)).le
            exact hAi'_nonneg t ht0)
      have hlim : Tendsto (fun x : ℝ => Real.exp (-(1 / 3 : ℝ) * x)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
      obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hAi0))
      let x := max X 1
      have hx1 : 1 ≤ x := le_max_right _ _
      have hx0 : 0 ≤ x := by linarith
      have h1 : Ai 0 ≤ Ai x := hAi_mono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hx0) hx0
      have h2' := abs_Ai_le_exp_of_one_le hx1
      have h2 : Ai x ≤ Real.exp (-(1 / 3 : ℝ) * x) := by
        have hsr1 : 1 ≤ Real.sqrt x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx1
        have hle := le_trans (le_abs_self (Ai x)) h2'
        exact le_trans hle (Real.exp_le_exp.mpr (by nlinarith))
      have h3 : Real.exp (-(1 / 3 : ℝ) * x) < Ai 0 := hX x (le_max_left _ _)
      linarith
    exact sq_pos_of_ne_zero hne
  -- Compare with `C / (k + 1)²`:
  have hsum_inv_sq : Summable (fun k : ℕ => ((k + 1 : ℝ) ^ 2)⁻¹) := by
    have := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
    have hshift := (summable_nat_add_iff 1).mpr this
    refine hshift.congr fun k => ?_; push_cast; norm_cast
  let c := ε * c₁
  have hc : 0 < c := mul_pos hε hc₁
  refine (hsum_inv_sq.mul_left ((6 / c ^ 3) / Ai' 0 ^ 2)).of_nonneg_of_le
    (fun k => div_nonneg (Real.exp_pos _).le (sq_nonneg _)) (fun k => ?_)
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hu : 0 < c * (k + 1 : ℝ) ^ (2 / 3 : ℝ) := by positivity
  have hexp_le : Real.exp (ε * airyZero k) ≤ Real.exp (-(c * (k + 1 : ℝ) ^ (2 / 3 : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have := hgrowth k
    dsimp only [c]; nlinarith
  have hcub : Real.exp (-(c * (k + 1 : ℝ) ^ (2 / 3 : ℝ))) ≤ 6 / (c ^ 3 * (k + 1 : ℝ) ^ 2) := by
    have h1 : (c * (k + 1 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 / 6 ≤ Real.exp (c * (k + 1 : ℝ) ^ (2 / 3 : ℝ)) := by
      have hsum := Real.sum_le_exp_of_nonneg hu.le 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, pow_zero, pow_one, div_one] at hsum
      norm_num at hsum
      nlinarith [sq_nonneg (c * (k + 1 : ℝ) ^ (2 / 3 : ℝ))]
    have hpow : (c * (k + 1 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = c ^ 3 * (k + 1 : ℝ) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((k + 1 : ℝ) ^ (2 / 3 : ℝ)), ← Real.rpow_mul hk1.le]; norm_num
    rw [hpow] at h1
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    nlinarith
  calc Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2
      ≤ Real.exp (-(c * (k + 1 : ℝ) ^ (2 / 3 : ℝ))) / Ai' 0 ^ 2 :=
        div_le_div₀ (Real.exp_pos _).le hexp_le hAi'0 (Ai'_airyZero_sq_ge k)
    _ ≤ (6 / (c ^ 3 * (k + 1 : ℝ) ^ 2)) / Ai' 0 ^ 2 :=
        div_le_div_of_nonneg_right hcub hAi'0.le
    _ = (6 / c ^ 3) / Ai' 0 ^ 2 * ((k + 1 : ℝ) ^ 2)⁻¹ := by
        field_simp [hc.ne', hk1.ne', hAi'0.ne']

/-- Exponential decay of `D_airy ε z` in `z ≥ 0` (for fixed `ε > 0`):
`∃ C_ε > 0, ∀ z ≥ 0, |D_airy ε z| ≤ C_ε * Real.exp (-ε * z / 4)`. -/
lemma abs_D_airy_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C_ε > 0, ∀ z ≥ (0 : ℝ), |D_airy ε z| ≤ C_ε * Real.exp (-ε * z / 4) := by
  obtain ⟨M, hM, hAi⟩ := exists_bound_abs_Ai
  let α : ℝ := (4 : ℝ) ^ (1 / 3 : ℝ)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (by norm_num) _
  have hα_gt1 : 1 < α := Real.one_lt_rpow (by norm_num) (by norm_num)
  -- `∑' k, e^{(ε/2) a_k} / Ai'(a_k)² < ∞`!
  have hsum_half := summable_airy_weights (ε := ε / 2) (by positivity)
  let W : ℝ := ∑' k : ℕ, Real.exp ((ε / 2) * airyZero k) / Ai' (airyZero k) ^ 2
  have hW_nn : 0 ≤ W := tsum_nonneg fun k => div_nonneg (Real.exp_pos _).le (sq_nonneg _)
  -- Also `∑' k, e^{ε a_k} / Ai'(a_k)² < ∞`:
  have hsum_full := summable_airy_weights hε
  let W₁ : ℝ := ∑' k : ℕ, Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2
  have hW₁_nn : 0 ≤ W₁ := tsum_nonneg fun k => div_nonneg (Real.exp_pos _).le (sq_nonneg _)
  -- Bound `|Ai(α(a_k + z))|` when `a_k + z ≥ z / 2`:
  -- For `z ≥ 2`, `α(a_k + z) ≥ z/2 ≥ 1`, and for `x ≥ 1`, `|Ai x| ≤ exp(-(2/3) x^{3/2})`.
  -- Better: `∀ u ≥ 0, |Ai(α u)| ≤ C₀ * exp(-ε u)` where `C₀ = max M (exp((3/2) ε³))`!
  -- Because for `u ≥ 0`: if `u ≤ 1`, `|Ai(α u)| ≤ M ≤ M e^ε e^{-ε u}`;
  -- if `u ≥ 1`, `α u ≥ 1`, so `|Ai(α u)| ≤ exp(-(2/3) (α u)^{3/2}) ≤ exp(-(2/3) u^{3/2})`.
  -- And `-(2/3) u^{3/2} ≤ -ε u + ε³` for all `u ≥ 0` (since `(2/3) u^{3/2} + ε³ ≥ ε u` by AM-GM / Young:
  -- if `u ≤ (3ε/2)²`, `ε u ≤ (9/4) ε³`; if `u ≥ (3ε/2)²`, `(2/3) u^{3/2} ≥ ε u`)!
  let C₀ : ℝ := max (M * Real.exp ε) (Real.exp (3 * ε ^ 3))
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hAi_exp : ∀ u ≥ (0 : ℝ), |Ai (α * u)| ≤ C₀ * Real.exp (-ε * u) := by
    intro u hu
    by_cases hu1 : u ≤ 1
    · calc |Ai (α * u)| ≤ M := hAi _
        _ = (M * Real.exp ε) * Real.exp (-ε) := by rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ C₀ * Real.exp (-ε * u) := by
            refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le hC₀_pos.le
    · push_neg at hu1
      have hαu : 0 < α * u := mul_pos hα_pos (by linarith)
      have h1 := abs_Ai_le_superexp hαu
      have h2 : u ^ (3 / 2 : ℝ) ≤ (α * u) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by linarith) (by nlinarith) (by norm_num)
      have h3 : -(2 / 3 : ℝ) * u ^ (3 / 2 : ℝ) ≤ 3 * ε ^ 3 - ε * u := by
        by_cases hbig : (3 * ε / 2) ^ 2 ≤ u
        · have hsr : 3 * ε / 2 ≤ Real.sqrt u := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * ε / 2)]
            exact Real.sqrt_le_sqrt hbig
          have hpow : u ^ (3 / 2 : ℝ) = u * Real.sqrt u := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by linarith) (by norm_num)]; norm_num
          rw [hpow]; nlinarith [pow_nonneg hε.le 3]
        · push_neg at hbig
          have : 0 ≤ u ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
          nlinarith [sq_nonneg ε]
      have h1' : |Ai (α * u)| ≤ Real.exp (-(2 / 3 : ℝ) * (α * u) ^ (3 / 2 : ℝ)) := by
        have hpref1 : (2 * Real.sqrt Real.pi)⁻¹ ≤ 1 := by
          have : 1 ≤ 2 * Real.sqrt Real.pi := by
            have hpi : 1 ≤ Real.sqrt Real.pi := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
            linarith
          exact inv_le_one_of_one_le₀ this
        have hpref2 : (Real.sqrt (α * u))⁻¹ ^ (1 / 2 : ℝ) ≤ 1 := by
          have hge1 : 1 ≤ Real.sqrt (α * u) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
          exact Real.rpow_le_one (by positivity) (inv_le_one_of_one_le₀ hge1) (by norm_num)
        have hpow_eq : (α * u) * Real.sqrt (α * u) = (α * u) ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hαu.le (by norm_num)]; norm_num
        calc |Ai (α * u)|
            ≤ (2 * Real.sqrt Real.pi)⁻¹ * (Real.sqrt (α * u))⁻¹ ^ (1 / 2 : ℝ) *
                Real.exp (-(2 / 3 : ℝ) * (α * u) * Real.sqrt (α * u)) := h1
          _ ≤ 1 * 1 * Real.exp (-(2 / 3 : ℝ) * (α * u) * Real.sqrt (α * u)) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              exact mul_le_mul hpref1 hpref2 (by positivity) zero_le_one
          _ = Real.exp (-(2 / 3 : ℝ) * (α * u) ^ (3 / 2 : ℝ)) := by
              rw [one_mul, one_mul, mul_assoc, hpow_eq]
      calc |Ai (α * u)| ≤ Real.exp (-(2 / 3 : ℝ) * (α * u) ^ (3 / 2 : ℝ)) := h1'
        _ ≤ Real.exp (-(2 / 3 : ℝ) * u ^ (3 / 2 : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
        _ ≤ Real.exp (3 * ε ^ 3 - ε * u) := Real.exp_le_exp.mpr h3
        _ = Real.exp (3 * ε ^ 3) * Real.exp (-ε * u) := by rw [sub_eq_add_neg, Real.exp_add, neg_mul]
        _ ≤ C₀ * Real.exp (-ε * u) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  refine ⟨α * (C₀ * W₁ + M * W) + Real.exp (ε ^ 3 / 12) + 1, by positivity, fun z hz => ?_⟩
  -- Bound each term of `S_airy ε z` by `(C₀ e^{ε a_k} / Ai'(a_k)² + M e^{(ε/2) a_k} / Ai'(a_k)²) * e^{-ε z / 4}`!
  have hterm_le : ∀ k : ℕ,
      |(Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) * Ai (α * (airyZero k + z))| ≤
        (C₀ * (Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) +
         M * (Real.exp ((ε / 2) * airyZero k) / Ai' (airyZero k) ^ 2)) * Real.exp (-ε * z / 4) := by
    intro k
    rw [abs_mul, abs_of_pos (div_pos (Real.exp_pos _) (sq_pos_of_ne_zero (Ai'_airyZero_ne_zero k)))]
    by_cases hcase : airyZero k + z ≥ z / 2
    · have h1 := hAi_exp (airyZero k + z) (by linarith)
      have h2 : Real.exp (-ε * (airyZero k + z)) ≤ Real.exp (-ε * z / 4) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h3 : |Ai (α * (airyZero k + z))| ≤ C₀ * Real.exp (-ε * z / 4) :=
        le_trans h1 (mul_le_mul_of_nonneg_left h2 hC₀_pos.le)
      have h4 := mul_le_mul_of_nonneg_left h3
        (div_nonneg (Real.exp_pos (ε * airyZero k)).le (sq_nonneg (Ai' (airyZero k))))
      have h5 : 0 ≤ M * (Real.exp ((ε / 2) * airyZero k) / Ai' (airyZero k) ^ 2) * Real.exp (-ε * z / 4) := by positivity
      linarith
    · push_neg at hcase
      -- Here `airyZero k < -z / 2`, so `e^{ε a_k} = e^{(ε/2) a_k} * e^{(ε/2) a_k} ≤ e^{(ε/2) a_k} * e^{-ε z / 4}`!
      have hexp_split : Real.exp (ε * airyZero k) ≤ Real.exp ((ε / 2) * airyZero k) * Real.exp (-ε * z / 4) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      have h4 : (Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) * |Ai (α * (airyZero k + z))| ≤
          M * (Real.exp ((ε / 2) * airyZero k) / Ai' (airyZero k) ^ 2) * Real.exp (-ε * z / 4) := by
        have hpos_den : 0 < Ai' (airyZero k) ^ 2 := sq_pos_of_ne_zero (Ai'_airyZero_ne_zero k)
        calc (Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) * |Ai (α * (airyZero k + z))|
            ≤ (Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) * M :=
              mul_le_mul_of_nonneg_left (hAi _) (by positivity)
          _ ≤ ((Real.exp ((ε / 2) * airyZero k) * Real.exp (-ε * z / 4)) / Ai' (airyZero k) ^ 2) * M :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hexp_split hpos_den.le) hM.le
          _ = M * (Real.exp ((ε / 2) * airyZero k) / Ai' (airyZero k) ^ 2) * Real.exp (-ε * z / 4) := by ring
      have h5 : 0 ≤ C₀ * (Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) * Real.exp (-ε * z / 4) := by positivity
      linarith
  have hsum_dom : Summable (fun k : ℕ =>
      (C₀ * (Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) +
       M * (Real.exp ((ε / 2) * airyZero k) / Ai' (airyZero k) ^ 2)) * Real.exp (-ε * z / 4)) :=
    ((hsum_full.mul_left C₀).add (hsum_half.mul_left M)).mul_right _
  have hsum_S : Summable (fun k : ℕ =>
      (Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) * Ai (α * (airyZero k + z))) :=
    Summable.of_norm_bounded hsum_dom (fun k => by rw [Real.norm_eq_abs]; exact hterm_le k)
  have hS_le : |S_airy ε z| ≤ α * (C₀ * W₁ + M * W) * Real.exp (-ε * z / 4) := by
    unfold S_airy
    rw [abs_mul, abs_of_pos hα_pos]
    have h1 : |∑' k, (Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) * Ai (α * (airyZero k + z))| ≤
        ∑' k, |(Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) * Ai (α * (airyZero k + z))| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_S.norm
    have h2 : ∑' k, |(Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) * Ai (α * (airyZero k + z))| ≤
        (C₀ * W₁ + M * W) * Real.exp (-ε * z / 4) := by
      calc _ ≤ ∑' k, (C₀ * (Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) +
                M * (Real.exp ((ε / 2) * airyZero k) / Ai' (airyZero k) ^ 2)) * Real.exp (-ε * z / 4) :=
              hsum_S.abs.tsum_le_tsum hterm_le hsum_dom
        _ = (∑' k, (C₀ * (Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) +
                M * (Real.exp ((ε / 2) * airyZero k) / Ai' (airyZero k) ^ 2))) * Real.exp (-ε * z / 4) := tsum_mul_right
        _ = (C₀ * W₁ + M * W) * Real.exp (-ε * z / 4) := by
            rw [(hsum_full.mul_left C₀).tsum_add (hsum_half.mul_left M), tsum_mul_left, tsum_mul_left]
    calc α * |∑' k, _| ≤ α * ((C₀ * W₁ + M * W) * Real.exp (-ε * z / 4)) :=
          mul_le_mul_of_nonneg_left (le_trans h1 h2) hα_pos.le
      _ = α * (C₀ * W₁ + M * W) * Real.exp (-ε * z / 4) := by ring
  have hexp_le : Real.exp (-ε * z + ε ^ 3 / 12) ≤ Real.exp (ε ^ 3 / 12) * Real.exp (-ε * z / 4) := by
    rw [Real.exp_add, mul_comm]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
  calc |D_airy ε z|
      ≤ |S_airy ε z| + |Real.exp (-ε * z + ε ^ 3 / 12)| := abs_sub _ _
    _ ≤ α * (C₀ * W₁ + M * W) * Real.exp (-ε * z / 4) + Real.exp (ε ^ 3 / 12) * Real.exp (-ε * z / 4) := by
        rw [abs_of_pos (Real.exp_pos _)]; linarith
    _ ≤ (α * (C₀ * W₁ + M * W) + Real.exp (ε ^ 3 / 12) + 1) * Real.exp (-ε * z / 4) := by
        nlinarith [Real.exp_pos (-ε * z / 4)]

set_option maxHeartbeats 600000 in
/-- **Abel identity (`eq:abel-D`):** For `ε > 0` and `t > 0`,
`(2π)⁻¹ ∫_{z > t} D(ε, z) / √(z - t) dz = -R(ε, t)`. -/
lemma abel_D_airy {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    (2 * Real.pi)⁻¹ * ∫ z in Ioi t, D_airy ε z / Real.sqrt (z - t) = -airyHeatRem ε t := by
  let α : ℝ := (4 : ℝ) ^ (1 / 3 : ℝ)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨M, hM, hAi⟩ := exists_bound_abs_Ai
  -- Helper for shifting `∫ z in Ioi t, f z = ∫ s in Ioi 0, f (s + t)`:
  have hshift_Ioi : ∀ f : ℝ → ℝ, ∫ z in Ioi t, f z = ∫ s in Ioi (0 : ℝ), f (s + t) := fun f => by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self (fun s : ℝ => (Ioi t).indicator f s) t]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    dsimp only
    by_cases hs : 0 < s
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith : t < s + t)),
        Set.indicator_of_mem (Set.mem_Ioi.mpr hs)]
    · rw [Set.indicator_of_notMem (fun h => hs (by linarith [Set.mem_Ioi.mp h])),
        Set.indicator_of_notMem (fun h => hs (Set.mem_Ioi.mp h))]
  -- Step 1: `(2π)⁻¹ ∫_{z > t} exp(-ε z + ε³/12) / √(z - t) dz = K_free ε t t`:
  have hfree : (2 * Real.pi)⁻¹ * ∫ z in Ioi t, Real.exp (-ε * z + ε ^ 3 / 12) / Real.sqrt (z - t) =
      K_free ε t t := by
    have hshift : ∫ z in Ioi t, Real.exp (-ε * z + ε ^ 3 / 12) / Real.sqrt (z - t) =
        Real.exp (-ε * t + ε ^ 3 / 12) * ∫ s in Ioi (0 : ℝ), Real.exp (-ε * s) / Real.sqrt s := by
      rw [hshift_Ioi, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      have he : Real.exp (-ε * (s + t) + ε ^ 3 / 12) = Real.exp (-ε * t + ε ^ 3 / 12) * Real.exp (-ε * s) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [add_sub_cancel_right, he, mul_div_assoc]
    -- `∫_{s > 0} exp(-ε s) / √s ds = √(π / ε)` via `s = u²`:
    have hgamma : ∫ s in Ioi (0 : ℝ), Real.exp (-ε * s) / Real.sqrt s = Real.sqrt (Real.pi / ε) := by
      have hcov : ∫ s in Ioi (0 : ℝ), Real.exp (-ε * s) / Real.sqrt s =
          ∫ u in Ioi (0 : ℝ), 2 * Real.exp (-ε * u ^ 2) := by
        have himg : (fun u : ℝ => u ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
          ext s; simp only [Set.mem_image, Set.mem_Ioi]
          exact ⟨fun ⟨u, hu, h⟩ => h ▸ sq_pos_of_pos hu,
            fun hs => ⟨Real.sqrt s, Real.sqrt_pos.mpr hs, Real.sq_sqrt hs.le⟩⟩
        conv_lhs => rw [← himg]
        rw [integral_image_eq_integral_abs_deriv_smul (f' := fun u : ℝ => 2 * u) measurableSet_Ioi
          (fun u _ => ((hasDerivAt_pow 2 u).congr_deriv (by ring)).hasDerivWithinAt)
          (fun u hu v hv huv => by
            have h1 := congrArg Real.sqrt huv
            rwa [Real.sqrt_sq (Set.mem_Ioi.mp hu).le, Real.sqrt_sq (Set.mem_Ioi.mp hv).le] at h1)]
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        have hu' : 0 < u := Set.mem_Ioi.mp hu
        rw [smul_eq_mul, abs_of_pos (by linarith : 0 < 2 * u), Real.sqrt_sq hu'.le]
        field_simp [hu'.ne']
      rw [hcov, integral_const_mul]
      have heven : ∫ u in Ioi (0 : ℝ), Real.exp (-ε * u ^ 2) =
          (1 / 2) * ∫ u : ℝ, Real.exp (-ε * u ^ 2) := by
        have hfull := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi (integrable_exp_neg_mul_sq hε)
        have hcompl : ∫ u in (Ioi (0 : ℝ))ᶜ, Real.exp (-ε * u ^ 2) =
            ∫ u in Ioi (0 : ℝ), Real.exp (-ε * u ^ 2) := by
          rw [Set.compl_Ioi, integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
            ← integral_indicator measurableSet_Ioi, ← integral_neg_eq_self]
          refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
          dsimp only
          by_cases hu : 0 < u
          · rw [Set.indicator_of_mem (Set.mem_Iio.mpr (neg_lt_zero.mpr hu)),
              Set.indicator_of_mem (Set.mem_Ioi.mpr hu), neg_sq]
          · rw [Set.indicator_of_notMem (fun h => hu (neg_lt_zero.mp (Set.mem_Iio.mp h))),
              Set.indicator_of_notMem (fun h => hu (Set.mem_Ioi.mp h))]
        linarith
      rw [heven, integral_gaussian ε]
      ring
    rw [hshift, hgamma]
    unfold K_free
    have hsqrt : (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / ε) = (2 * Real.sqrt (Real.pi * ε))⁻¹ := by
      rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
      have hpi2 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
      field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hε).ne']
      nlinarith [hpi2]
    have harg : -(t - t) ^ 2 / (4 * ε) - ε / 2 * (t + t) + ε ^ 3 / 12 = -ε * t + ε ^ 3 / 12 := by ring
    rw [harg, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹, mul_assoc, hsqrt]; ring
  -- Step 2: `(2π)⁻¹ ∫_{z > t} S_airy ε z / √(z - t) dz = K_Dir ε t t` by `airy_sq_abel` + Fubini!
  have hdir : (2 * Real.pi)⁻¹ * ∫ z in Ioi t, S_airy ε z / Real.sqrt (z - t) = K_Dir ε t t := by
    have hshift : ∫ z in Ioi t, S_airy ε z / Real.sqrt (z - t) =
        α * ∫ s in Ioi (0 : ℝ),
          ∑' k : ℕ, (Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) *
            (Ai (α * (airyZero k + t + s)) / Real.sqrt s) := by
      rw [hshift_Ioi, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      dsimp only [S_airy]
      rw [add_sub_cancel_right, div_eq_mul_inv, mul_assoc, ← tsum_mul_right]
      refine congrArg (α * ·) (tsum_congr fun k => ?_)
      rw [mul_assoc, ← div_eq_mul_inv]
      exact congrArg (fun x => (Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) * (Ai (α * x) / Real.sqrt s)) (by ring)
    rw [hshift]
    have hsr_int : ∀ B > (0 : ℝ), IntegrableOn (fun s : ℝ => (Real.sqrt s)⁻¹) (Ioc 0 B) volume ∧
        ∫ s in Ioc (0 : ℝ) B, (Real.sqrt s)⁻¹ = 2 * Real.sqrt B := by
      intro B hB
      have hderiv : ∀ s ∈ Ioo (0 : ℝ) B, HasDerivAt (fun x => 2 * Real.sqrt x) (Real.sqrt s)⁻¹ s := fun s hs =>
        (((hasDerivAt_id s).sqrt hs.1.ne').const_mul 2).congr_deriv
          (by dsimp only [id]; field_simp [(Real.sqrt_pos.mpr hs.1).ne'])
      have hcont : Continuous (fun x : ℝ => 2 * Real.sqrt x) := continuous_const.mul Real.continuous_sqrt
      have hint_ioc : IntegrableOn (fun s : ℝ => (Real.sqrt s)⁻¹) (Ioc 0 B) volume :=
        intervalIntegral.integrableOn_deriv_of_nonneg hcont.continuousOn hderiv
          (fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
      refine ⟨hint_ioc, ?_⟩
      rw [← intervalIntegral.integral_of_le hB.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hB.le hcont.continuousOn hderiv
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le).mpr hint_ioc)]
      simp
    have hint_k : ∀ k : ℕ,
        IntegrableOn (fun s : ℝ => Ai (α * (airyZero k + t + s)) / Real.sqrt s) (Ioi 0) volume ∧
        ∫ s in Ioi (0 : ℝ), |Ai (α * (airyZero k + t + s)) / Real.sqrt s| ≤
          2 * M * Real.sqrt (-airyZero k + 1) + 3 := by
      intro k
      let B : ℝ := -airyZero k + 1
      have hB : 0 < B := by linarith [airyZero_neg k]
      have hcont_Ai : Continuous (fun s : ℝ => Ai (α * (airyZero k + t + s))) :=
        (Complex.continuous_re.comp (differentiable_AiC.continuous.comp Complex.continuous_ofReal)).comp
          (continuous_const.mul (continuous_const.add continuous_id))
      have h1 : IntegrableOn (fun s : ℝ => M / Real.sqrt s) (Ioc 0 B) volume :=
        IntegrableOn.congr_fun ((hsr_int B hB).1.const_mul M)
          (fun s _ => (div_eq_mul_inv M (Real.sqrt s)).symm) measurableSet_Ioc
      have h2 : IntegrableOn (fun s : ℝ => Real.exp (-(1 / 3 : ℝ) * (1 + (s - B)))) (Ioi B) volume := by
        have hbase := integrableOn_exp_mul_Ioi (a := -(1 / 3 : ℝ)) (by norm_num) B
        exact IntegrableOn.congr_fun (hbase.const_mul (Real.exp (-(1 / 3 : ℝ) * (1 - B))))
          (fun s _ => by rw [← Real.exp_add]; congr 1; ring) measurableSet_Ioi
      have hdom_int : IntegrableOn (fun s : ℝ =>
          if s ≤ B then M / Real.sqrt s else Real.exp (-(1 / 3 : ℝ) * (1 + (s - B)))) (Ioi 0) volume := by
        have hunion : Ioi (0 : ℝ) = Ioc 0 B ∪ Ioi B := (Set.Ioc_union_Ioi_eq_Ioi hB.le).symm
        rw [hunion, integrableOn_union]
        exact ⟨IntegrableOn.congr_fun h1 (fun s hs => by simp [hs.2]) measurableSet_Ioc,
          IntegrableOn.congr_fun h2 (fun s hs => by simp [not_le.mpr (Set.mem_Ioi.mp hs)]) measurableSet_Ioi⟩
      have hα1 : 1 ≤ α := le_of_lt (Real.one_lt_rpow (by norm_num) (by norm_num))
      have hint_main : IntegrableOn (fun s : ℝ => Ai (α * (airyZero k + t + s)) / Real.sqrt s) (Ioi 0) volume := by
        refine hdom_int.mono'
          ((hcont_Ai.measurable.div Real.continuous_sqrt.measurable).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr hs)]
        by_cases hsB : s ≤ B
        · rw [if_pos hsB]; exact div_le_div_of_nonneg_right (hAi _) (Real.sqrt_nonneg _)
        · rw [if_neg hsB]; push_neg at hsB
          have hsum_ge : 1 + (s - B) ≤ airyZero k + t + s := by dsimp only [B]; linarith
          have hsum_ge1 : 1 ≤ airyZero k + t + s := by linarith
          have harg_ge : 1 + (s - B) ≤ α * (airyZero k + t + s) := by nlinarith
          have hs_ge1 : 1 ≤ Real.sqrt s := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by dsimp only [B] at hsB; linarith [airyZero_neg k])
          have harg1 : 1 ≤ α * (airyZero k + t + s) := by linarith
          have hsr_arg : 1 ≤ Real.sqrt (α * (airyZero k + t + s)) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt harg1
          calc |Ai (α * (airyZero k + t + s))| / Real.sqrt s
              ≤ |Ai (α * (airyZero k + t + s))| := div_le_self (abs_nonneg _) hs_ge1
            _ ≤ Real.exp (-(2 / 3 : ℝ) * (α * (airyZero k + t + s)) * Real.sqrt (α * (airyZero k + t + s))) :=
                abs_Ai_le_exp_of_one_le harg1
            _ ≤ Real.exp (-(1 / 3 : ℝ) * (1 + (s - B))) := Real.exp_le_exp.mpr (by nlinarith)
      refine ⟨hint_main, ?_⟩
      have h1_val : ∫ s in Ioc (0 : ℝ) B, M / Real.sqrt s = 2 * M * Real.sqrt B := by
        have hrew : Set.EqOn (fun s : ℝ => M / Real.sqrt s) (fun s : ℝ => M * (Real.sqrt s)⁻¹) (Ioc 0 B) :=
          fun s _ => div_eq_mul_inv _ _
        rw [setIntegral_congr_fun measurableSet_Ioc hrew, integral_const_mul, (hsr_int B hB).2]; ring
      have h2_val : ∫ s in Ioi B, Real.exp (-(1 / 3 : ℝ) * (1 + (s - B))) = 3 * Real.exp (-(1 / 3 : ℝ)) := by
        have hrew : Set.EqOn (fun s : ℝ => Real.exp (-(1 / 3 : ℝ) * (1 + (s - B))))
            (fun s : ℝ => Real.exp (-(1 / 3 : ℝ) * (1 - B)) * Real.exp (-(1 / 3 : ℝ) * s)) (Ioi B) := fun s _ => by
          dsimp only; rw [← Real.exp_add]; congr 1; ring
        rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul,
          integral_exp_mul_Ioi (by norm_num : -(1 / 3 : ℝ) < 0) B]
        have he : Real.exp (-(1 / 3 : ℝ) * (1 - B)) * Real.exp (-(1 / 3 : ℝ) * B) = Real.exp (-(1 / 3 : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (-(1 / 3 : ℝ) * (1 - B)) * (-Real.exp (-(1 / 3 : ℝ) * B) / -(1 / 3 : ℝ))
            = 3 * (Real.exp (-(1 / 3 : ℝ) * (1 - B)) * Real.exp (-(1 / 3 : ℝ) * B)) := by ring
          _ = 3 * Real.exp (-(1 / 3 : ℝ)) := by rw [he]
      have hle_dom : ∫ s in Ioi (0 : ℝ), |Ai (α * (airyZero k + t + s)) / Real.sqrt s| ≤
          ∫ s in Ioi (0 : ℝ), (if s ≤ B then M / Real.sqrt s else Real.exp (-(1 / 3 : ℝ) * (1 + (s - B)))) := by
        refine setIntegral_mono_on hint_main.abs hdom_int measurableSet_Ioi fun s hs => ?_
        rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hs)]
        by_cases hsB : s ≤ B
        · rw [if_pos hsB]; exact div_le_div_of_nonneg_right (hAi _) (Real.sqrt_nonneg _)
        · rw [if_neg hsB]; push_neg at hsB
          have hsum_ge : 1 + (s - B) ≤ airyZero k + t + s := by dsimp only [B]; linarith
          have hsum_ge1 : 1 ≤ airyZero k + t + s := by linarith
          have harg_ge : 1 + (s - B) ≤ α * (airyZero k + t + s) := by nlinarith
          have hs_ge1 : 1 ≤ Real.sqrt s := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by dsimp only [B] at hsB; linarith [airyZero_neg k])
          have harg1 : 1 ≤ α * (airyZero k + t + s) := by linarith
          have hsr_arg : 1 ≤ Real.sqrt (α * (airyZero k + t + s)) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt harg1
          calc |Ai (α * (airyZero k + t + s))| / Real.sqrt s
              ≤ |Ai (α * (airyZero k + t + s))| := div_le_self (abs_nonneg _) hs_ge1
            _ ≤ Real.exp (-(2 / 3 : ℝ) * (α * (airyZero k + t + s)) * Real.sqrt (α * (airyZero k + t + s))) :=
                abs_Ai_le_exp_of_one_le harg1
            _ ≤ Real.exp (-(1 / 3 : ℝ) * (1 + (s - B))) := Real.exp_le_exp.mpr (by nlinarith)
      have hdom_eq : ∫ s in Ioi (0 : ℝ), (if s ≤ B then M / Real.sqrt s else Real.exp (-(1 / 3 : ℝ) * (1 + (s - B)))) =
          2 * M * Real.sqrt B + 3 * Real.exp (-(1 / 3 : ℝ)) := by
        have hunion : Ioi (0 : ℝ) = Ioc 0 B ∪ Ioi B := (Set.Ioc_union_Ioi_eq_Ioi hB.le).symm
        have hdisj : Disjoint (Ioc (0 : ℝ) B) (Ioi B) := Set.Ioc_disjoint_Ioi_same
        rw [hunion, setIntegral_union hdisj measurableSet_Ioi
          (hdom_int.mono_set (Set.Ioc_subset_Ioi_self)) (hdom_int.mono_set (Set.Ioi_subset_Ioi hB.le))]
        have heq1 : ∫ s in Ioc (0 : ℝ) B, (if s ≤ B then M / Real.sqrt s else Real.exp (-(1 / 3 : ℝ) * (1 + (s - B)))) =
            ∫ s in Ioc (0 : ℝ) B, M / Real.sqrt s :=
          setIntegral_congr_fun measurableSet_Ioc fun s hs => by rw [if_pos hs.2]
        have heq2 : ∫ s in Ioi B, (if s ≤ B then M / Real.sqrt s else Real.exp (-(1 / 3 : ℝ) * (1 + (s - B)))) =
            ∫ s in Ioi B, Real.exp (-(1 / 3 : ℝ) * (1 + (s - B))) :=
          setIntegral_congr_fun measurableSet_Ioi fun s hs => by rw [if_neg (not_le.mpr (Set.mem_Ioi.mp hs))]
        rw [heq1, heq2, h1_val, h2_val]
      have hexp_le1 : Real.exp (-(1 / 3 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    -- Now interchange `∫_{s > 0}` and `∑'_k` via `integral_tsum_of_summable_integral_norm`!
    have hsum_norm : Summable (fun k : ℕ =>
        ∫ s in Ioi (0 : ℝ), ‖(Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) *
          (Ai (α * (airyZero k + t + s)) / Real.sqrt s)‖) := by
      have hsum_half := summable_airy_weights (ε := ε / 2) (by positivity)
      -- Since `e^{(ε/2) a_k} * √(-a_k + 1) ≤ C_1` for all `k` (because `e^{-x} √(x + 1)` is bounded on `[0, ∞)`):
      have hbound_sr : ∀ k : ℕ, Real.exp ((ε / 2) * airyZero k) * (2 * M * Real.sqrt (-airyZero k + 1) + 3) ≤
          2 * M * (2 / ε + 1) + 3 := by
        intro k
        have ha : 0 < -airyZero k := neg_pos.mpr (airyZero_neg k)
        have h1 : Real.sqrt (-airyZero k + 1) ≤ (-airyZero k + 1) := by
          have : 1 ≤ -airyZero k + 1 := by linarith
          calc Real.sqrt (-airyZero k + 1) ≤ Real.sqrt ((-airyZero k + 1) ^ 2) :=
                Real.sqrt_le_sqrt (by nlinarith)
            _ = -airyZero k + 1 := Real.sqrt_sq (by linarith)
        have h2 : Real.exp ((ε / 2) * airyZero k) * (-airyZero k) ≤ 2 / ε := by
          have hpos : 0 < (ε / 2) * (-airyZero k) := by positivity
          have hex := Real.add_one_le_exp ((ε / 2) * (-airyZero k))
          have hneg : Real.exp ((ε / 2) * airyZero k) = (Real.exp ((ε / 2) * (-airyZero k)))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; ring
          rw [hneg, inv_mul_le_iff₀ (Real.exp_pos _)]
          have : (ε / 2) * (-airyZero k) ≤ Real.exp ((ε / 2) * (-airyZero k)) := by linarith
          have h2' := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 / ε)
          have hcancel : (2 / ε) * ((ε / 2) * (-airyZero k)) = -airyZero k := by field_simp [hε.ne']
          linarith
        have h3 : Real.exp ((ε / 2) * airyZero k) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have h4 : Real.exp ((ε / 2) * airyZero k) * Real.sqrt (-airyZero k + 1) ≤ 2 / ε + 1 := by
          calc Real.exp ((ε / 2) * airyZero k) * Real.sqrt (-airyZero k + 1)
              ≤ Real.exp ((ε / 2) * airyZero k) * (-airyZero k + 1) :=
                mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
            _ = Real.exp ((ε / 2) * airyZero k) * (-airyZero k) + Real.exp ((ε / 2) * airyZero k) := by ring
            _ ≤ 2 / ε + 1 := by linarith
        nlinarith [Real.exp_pos ((ε / 2) * airyZero k)]
      refine (hsum_half.mul_right (2 * M * (2 / ε + 1) + 3)).of_nonneg_of_le
        (fun k => integral_nonneg fun s => norm_nonneg _) (fun k => ?_)
      have hrew : ∫ s in Ioi (0 : ℝ), ‖(Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) *
            (Ai (α * (airyZero k + t + s)) / Real.sqrt s)‖ =
          (Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) *
            ∫ s in Ioi (0 : ℝ), |Ai (α * (airyZero k + t + s)) / Real.sqrt s| := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (Real.exp_pos _) (sq_pos_of_ne_zero (Ai'_airyZero_ne_zero k)))]
      rw [hrew]
      have hsplit : Real.exp (ε * airyZero k) = Real.exp ((ε / 2) * airyZero k) * Real.exp ((ε / 2) * airyZero k) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) *
              ∫ s in Ioi (0 : ℝ), |Ai (α * (airyZero k + t + s)) / Real.sqrt s|
          ≤ (Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) * (2 * M * Real.sqrt (-airyZero k + 1) + 3) :=
            mul_le_mul_of_nonneg_left (hint_k k).2 (by positivity)
        _ = (Real.exp ((ε / 2) * airyZero k) / Ai' (airyZero k) ^ 2) *
              (Real.exp ((ε / 2) * airyZero k) * (2 * M * Real.sqrt (-airyZero k + 1) + 3)) := by rw [hsplit]; ring
        _ ≤ (Real.exp ((ε / 2) * airyZero k) / Ai' (airyZero k) ^ 2) * (2 * M * (2 / ε + 1) + 3) :=
            mul_le_mul_of_nonneg_left (hbound_sr k) (by positivity)
    have hswap := integral_tsum_of_summable_integral_norm
      (fun k => (hint_k k).1.const_mul (Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2)) hsum_norm
    rw [← hswap, ← mul_assoc, ← tsum_mul_left]
    unfold K_Dir
    refine tsum_congr fun k => ?_
    rw [integral_const_mul]
    have habel := airy_sq_abel (t + airyZero k)
    have harg : (fun s : ℝ => Ai (α * (airyZero k + t + s)) / Real.sqrt s) =
        fun s : ℝ => Ai ((4 : ℝ) ^ (1 / 3 : ℝ) * (t + airyZero k + s)) / Real.sqrt s := by
      ext s; congr 2; ring
    rw [harg]
    have hmul : (2 * Real.pi)⁻¹ * α * ((Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) *
        ∫ s in Ioi (0 : ℝ), Ai ((4 : ℝ) ^ (1 / 3 : ℝ) * (t + airyZero k + s)) / Real.sqrt s) =
        (Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) *
          (((4 : ℝ) ^ (1 / 3 : ℝ) / (2 * Real.pi)) *
            ∫ s in Ioi (0 : ℝ), Ai ((4 : ℝ) ^ (1 / 3 : ℝ) * (t + airyZero k + s)) / Real.sqrt s) := by ring
    rw [hmul, ← habel, sq]; ring
  -- Combine `hdir` and `hfree`:
  have hsr_int1 : IntegrableOn (fun s : ℝ => (Real.sqrt s)⁻¹) (Ioc 0 1) volume :=
    intervalIntegral.integrableOn_deriv_of_nonneg (continuous_const.mul Real.continuous_sqrt).continuousOn
      (fun s hs => (((hasDerivAt_id s).sqrt hs.1.ne').const_mul 2).congr_deriv
        (by dsimp only [id]; field_simp [(Real.sqrt_pos.mpr hs.1).ne']))
      (fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hshift_int_Ioi : ∀ (f : ℝ → ℝ), IntegrableOn f (Ioi 0) volume → IntegrableOn (fun z => f (z - t)) (Ioi t) volume := fun f hf => by
    rw [← integrable_indicator_iff measurableSet_Ioi] at hf ⊢
    refine (hf.comp_sub_right t).congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [Function.comp_def]
    by_cases hz : t < z
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith : 0 < z - t)), Set.indicator_of_mem (Set.mem_Ioi.mpr hz)]
    · rw [Set.indicator_of_notMem (fun h => hz (by linarith [Set.mem_Ioi.mp h])), Set.indicator_of_notMem (fun h => hz (Set.mem_Ioi.mp h))]
  have hint_free : IntegrableOn (fun z : ℝ => Real.exp (-ε * z + ε ^ 3 / 12) / Real.sqrt (z - t)) (Ioi t) volume := by
    have h1 : IntegrableOn (fun s : ℝ => Real.exp (-ε * s) / Real.sqrt s) (Ioi 0) volume := by
      have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      rw [hunion, integrableOn_union]
      constructor
      · refine hsr_int1.mono' (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.div
          Real.continuous_sqrt.measurable).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.sqrt_pos.mpr hs.1), div_eq_mul_inv]
        have : Real.exp (-ε * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
        nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg s)]
      · refine (integrableOn_exp_mul_Ioi (a := -ε) (neg_lt_zero.mpr hε) 1).mono'
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.div
            Real.continuous_sqrt.measurable).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hs1 : 1 ≤ Real.sqrt s := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Set.mem_Ioi.mp hs).le
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.sqrt_pos.mpr (by linarith [Set.mem_Ioi.mp hs]))]
        exact div_le_self (Real.exp_pos _).le hs1
    have hshift_int := hshift_int_Ioi _ h1
    exact IntegrableOn.congr_fun (hshift_int.const_mul (Real.exp (-ε * t + ε ^ 3 / 12)))
      (fun z _ => by rw [← mul_div_assoc, ← Real.exp_add]; congr 2; ring) measurableSet_Ioi
  have hint_D : IntegrableOn (fun z : ℝ => D_airy ε z / Real.sqrt (z - t)) (Ioi t) volume := by
    obtain ⟨C_ε, hC_ε, hD_le⟩ := abs_D_airy_le hε
    have h1 : IntegrableOn (fun z : ℝ => Real.exp (-(ε / 4) * (z - t)) / Real.sqrt (z - t)) (Ioi t) volume := by
      have h0 : IntegrableOn (fun s : ℝ => Real.exp (-(ε / 4) * s) / Real.sqrt s) (Ioi 0) volume := by
        have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
        rw [hunion, integrableOn_union]
        constructor
        · refine hsr_int1.mono' (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.div
            Real.continuous_sqrt.measurable).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.sqrt_pos.mpr hs.1), div_eq_mul_inv]
          have : Real.exp (-(ε / 4) * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
          nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg s)]
        · refine (integrableOn_exp_mul_Ioi (a := -(ε / 4)) (by linarith) 1).mono'
            (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.div
              Real.continuous_sqrt.measurable).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          have hs1 : 1 ≤ Real.sqrt s := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Set.mem_Ioi.mp hs).le
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.sqrt_pos.mpr (by linarith [Set.mem_Ioi.mp hs]))]
          exact div_le_self (Real.exp_pos _).le hs1
      exact hshift_int_Ioi _ h0
    have hD_meas : Measurable (D_airy ε) := by
      unfold D_airy S_airy
      refine (measurable_const.mul ?_).sub (Real.continuous_exp.measurable.comp (by fun_prop))
      refine Measurable.tsum fun k => measurable_const.mul ?_
      exact (Complex.continuous_re.comp (differentiable_AiC.continuous.comp Complex.continuous_ofReal)).measurable.comp (by fun_prop)
    refine (h1.const_mul (C_ε * Real.exp (-(ε / 4) * t))).mono'
      ((hD_meas.div (Real.continuous_sqrt.measurable.comp (measurable_id.sub measurable_const))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz0 : 0 ≤ z := le_trans ht.le (Set.mem_Ioi.mp hz).le
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr (sub_pos.mpr (Set.mem_Ioi.mp hz)))]
    have he : C_ε * Real.exp (-(ε / 4) * t) * (Real.exp (-(ε / 4) * (z - t)) / Real.sqrt (z - t)) =
        C_ε * Real.exp (-ε * z / 4) / Real.sqrt (z - t) := by
      rw [← mul_div_assoc, mul_assoc, ← Real.exp_add]; congr 3; ring
    rw [he]
    exact div_le_div_of_nonneg_right (hD_le z hz0) (Real.sqrt_nonneg _)
  have hint_S : IntegrableOn (fun z : ℝ => S_airy ε z / Real.sqrt (z - t)) (Ioi t) volume := by
    refine IntegrableOn.congr_fun (hint_D.add hint_free) (fun z _ => ?_) measurableSet_Ioi
    dsimp only [Pi.add_apply, D_airy]; ring
  have hsub : ∫ z in Ioi t, D_airy ε z / Real.sqrt (z - t) =
      (∫ z in Ioi t, S_airy ε z / Real.sqrt (z - t)) -
      ∫ z in Ioi t, Real.exp (-ε * z + ε ^ 3 / 12) / Real.sqrt (z - t) := by
    rw [← integral_sub hint_S hint_free]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
    unfold D_airy; rw [sub_div]
  rw [hsub, mul_sub, hdir, hfree]
  unfold airyHeatRem; ring

/-! ### Part 3: Causal bump mollifier and 4-step IBP decay -/

set_option maxHeartbeats 600000 in
/-- For any `η > 0`, there exists a smooth nonnegative bump `φ : ℝ → ℝ` supported in `(-η, 0)`
with `∫ φ = 1`, whose bilateral Laplace transform `Φ(w) = ∫ e^{-wt} φ(t) dt` is entire,
satisfies `Φ(0) = 1`, and obeys `‖Φ(u + iv)‖ ≤ C₄ e^{η u} / (1 + |v|)⁴` for all `u ≥ 0, v ∈ ℝ`. -/
lemma causal_mollifier_exists {η : ℝ} (hη : 0 < η) :
    ∃ (φ : ℝ → ℝ) (C₄ : ℝ),
      ContDiff ℝ ∞ φ ∧
      (∀ t : ℝ, 0 ≤ φ t) ∧
      (∀ t : ℝ, t ∉ Ioo (-η) 0 → φ t = 0) ∧
      (∫ t : ℝ, φ t = 1) ∧
      0 ≤ C₄ ∧
      Differentiable ℂ (fun w : ℂ => ∫ t : ℝ, Complex.exp (-w * (t : ℂ)) * (φ t : ℂ)) ∧
      (∀ (u v : ℝ), 0 ≤ u →
        ‖∫ t : ℝ, Complex.exp (-((u : ℂ) + Complex.I * (v : ℂ)) * (t : ℂ)) * (φ t : ℂ)‖ ≤
          C₄ * Real.exp (η * u) / (1 + |v|) ^ 4) := by
  let b : ContDiffBump (-(η / 2)) := ⟨η / 8, η / 4, by positivity, by linarith⟩
  have hb_supp : ∀ t : ℝ, t ∉ Ioo (-η) 0 → b t = 0 := by
    intro t ht
    apply b.zero_of_le_dist
    rw [Real.dist_eq]
    by_contra hlt; push_neg at hlt
    have h1 := abs_lt.mp hlt
    dsimp only [b] at h1
    exact ht ⟨by linarith, by linarith⟩
  have hb_int_pos : 0 < ∫ t : ℝ, b t := b.integral_pos
  let φ : ℝ → ℝ := fun t => (∫ s : ℝ, b s)⁻¹ * b t
  have hφ_cd : ContDiff ℝ ∞ φ := contDiff_const.mul b.contDiff
  have hφ_nn : ∀ t : ℝ, 0 ≤ φ t := fun t => mul_nonneg (inv_nonneg.mpr hb_int_pos.le) (b.nonneg' t)
  have hφ_supp : ∀ t : ℝ, t ∉ Ioo (-η) 0 → φ t = 0 := fun t ht => by
    dsimp only [φ]; rw [hb_supp t ht, mul_zero]
  have hφ_int1 : ∫ t : ℝ, φ t = 1 := by
    dsimp only [φ]; rw [integral_const_mul, inv_mul_cancel₀ hb_int_pos.ne']
  -- Derivatives of `φ` up to order 4 are continuous and supported in `(-η, 0)`:
  have hφ_csupp : HasCompactSupport φ := HasCompactSupport.mul_left b.hasCompactSupport
  have hderiv_cd : ∀ n : ℕ, ContDiff ℝ ∞ (iteratedDeriv n φ) := fun n => by
    induction n with
    | zero => simpa using hφ_cd
    | succ m ih =>
      rw [iteratedDeriv_succ]
      exact (contDiff_infty_iff_deriv.mp ih).2
  have hderiv_supp : ∀ (n : ℕ) (t : ℝ), t ∉ Ioo (-η) 0 → iteratedDeriv n φ t = 0 := by
    intro n
    induction n with
    | zero => simpa using hφ_supp
    | succ m ih =>
      intro t ht
      rw [iteratedDeriv_succ]
      -- If `t ≤ -η` or `t ≥ 0`, `iteratedDeriv m φ` vanishes on `(-∞, -η]` and `[0, ∞)` and is `C¹`:
      -- Wait: `t ∈ (-η, 0)ᶜ` — if `t < -η` or `t > 0`, it vanishes on a neighborhood of `t`, so deriv is `0`.
      -- By continuity of `deriv (iteratedDeriv m φ)`, it also vanishes at `-η` and `0`!
      have hcont_d : Continuous (deriv (iteratedDeriv m φ)) :=
        (contDiff_infty_iff_deriv.mp (hderiv_cd m)).2.continuous
      have hzero_out : ∀ x : ℝ, x < -η ∨ 0 < x → deriv (iteratedDeriv m φ) x = 0 := by
        intro x hx
        have hev : iteratedDeriv m φ =ᶠ[nhds x] fun _ => (0 : ℝ) := by
          rcases hx with hlt | hgt
          · filter_upwards [gt_mem_nhds hlt] with y hy
            exact ih y (fun h => by linarith [h.1])
          · filter_upwards [lt_mem_nhds hgt] with y hy
            exact ih y (fun h => by linarith [h.2])
        rw [hev.deriv_eq, deriv_const]
      by_cases hlt : t < -η
      · exact hzero_out t (Or.inl hlt)
      · by_cases hgt : 0 < t
        · exact hzero_out t (Or.inr hgt)
        · -- `t = -η` or `t = 0`: take limit from outside!
          have heq : t = -η ∨ t = 0 := by
            push_neg at hlt hgt
            by_contra hne; push_neg at hne
            exact ht ⟨lt_of_le_of_ne hlt hne.1.symm, lt_of_le_of_ne hgt hne.2⟩
          rcases heq with rfl | rfl
          · have hlim1 : Tendsto (fun k : ℕ => deriv (iteratedDeriv m φ) (-η - 1 / ((k : ℝ) + 1)))
                atTop (nhds (deriv (iteratedDeriv m φ) (-η))) :=
              (hcont_d.tendsto (-η)).comp (by
                simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
            have hlim0 : Tendsto (fun k : ℕ => deriv (iteratedDeriv m φ) (-η - 1 / ((k : ℝ) + 1)))
                atTop (nhds 0) :=
              tendsto_const_nhds.congr fun k => (hzero_out _ (Or.inl (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]))).symm
            exact tendsto_nhds_unique hlim1 hlim0
          · have hlim1 : Tendsto (fun k : ℕ => deriv (iteratedDeriv m φ) (1 / ((k : ℝ) + 1)))
                atTop (nhds (deriv (iteratedDeriv m φ) 0)) :=
              (hcont_d.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
            have hlim0 : Tendsto (fun k : ℕ => deriv (iteratedDeriv m φ) (1 / ((k : ℝ) + 1)))
                atTop (nhds 0) :=
              tendsto_const_nhds.congr fun k => (hzero_out _ (Or.inr (by positivity))).symm
            exact tendsto_nhds_unique hlim1 hlim0
  -- 1-step IBP: for `w ≠ 0` and any `f` with `C^∞` and supported in `(-η, 0)`:
  have hibp : ∀ (w : ℂ) (n : ℕ), w ≠ 0 →
      ∫ t : ℝ, Complex.exp (-w * (t : ℂ)) * ((iteratedDeriv n φ t : ℝ) : ℂ) =
        w⁻¹ * ∫ t : ℝ, Complex.exp (-w * (t : ℂ)) * ((iteratedDeriv (n + 1) φ t : ℝ) : ℂ) := by
    intro w n hw
    have heq_Icc : ∀ m : ℕ, ∫ t : ℝ, Complex.exp (-w * (t : ℂ)) * ((iteratedDeriv m φ t : ℝ) : ℂ) =
        ∫ t in (-η)..0, Complex.exp (-w * (t : ℂ)) * ((iteratedDeriv m φ t : ℝ) : ℂ) := by
      intro m
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      by_cases ht : t ∈ Ioc (-η) 0
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]
        have hnot : t ∉ Ioo (-η) 0 := fun h => ht ⟨h.1, h.2.le⟩
        rw [hderiv_supp m t hnot, Complex.ofReal_zero, mul_zero]
    rw [heq_Icc n, heq_Icc (n + 1)]
    let u : ℝ → ℂ := fun t => -w⁻¹ * Complex.exp (-w * (t : ℂ))
    let v : ℝ → ℂ := fun t => ((iteratedDeriv n φ t : ℝ) : ℂ)
    have hu' : ∀ t ∈ uIcc (-η) 0, HasDerivAt u (Complex.exp (-w * (t : ℂ))) t := fun t _ => by
      have h1 := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-w)).cexp.const_mul (-w⁻¹)
      exact h1.congr_deriv (by simp [Complex.ofRealCLM_apply]; field_simp [hw])
    have hv' : ∀ t ∈ uIcc (-η) 0, HasDerivAt v ((iteratedDeriv (n + 1) φ t : ℝ) : ℂ) t := fun t _ => by
      have h1 : HasDerivAt (iteratedDeriv n φ) (iteratedDeriv (n + 1) φ t) t := by
        rw [iteratedDeriv_succ]
        exact ((contDiff_infty_iff_deriv.mp (hderiv_cd n)).1 t).hasDerivAt
      simpa [v] using h1.ofReal_comp
    have hint_u' : IntervalIntegrable (fun t : ℝ => Complex.exp (-w * (t : ℂ))) volume (-η) 0 :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    have hint_v' : IntervalIntegrable (fun t : ℝ => ((iteratedDeriv (n + 1) φ t : ℝ) : ℂ)) volume (-η) 0 :=
      (Complex.continuous_ofReal.comp (hderiv_cd (n + 1)).continuous).intervalIntegrable _ _
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu' hv' hint_u' hint_v'
    have hv0 : v 0 = 0 := by dsimp only [v]; rw [hderiv_supp n 0 (by simp), Complex.ofReal_zero]
    have hvη : v (-η) = 0 := by dsimp only [v]; rw [hderiv_supp n (-η) (by simp), Complex.ofReal_zero]
    rw [hv0, hvη, mul_zero, mul_zero, sub_self, zero_sub] at hparts
    have hparts' : ∫ t in (-η)..0, Complex.exp (-w * (t : ℂ)) * v t =
        -(∫ t in (-η)..0, u t * ((iteratedDeriv (n + 1) φ t : ℝ) : ℂ)) := by
      linear_combination hparts
    change ∫ t in (-η)..0, Complex.exp (-w * (t : ℂ)) * v t = _
    rw [hparts']
    dsimp only [u]
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_; ring
  -- Entireness of `Φ(w) = ∫ t, exp(-w t) φ(t) dt`:
  have hΦ_diff : Differentiable ℂ (fun w : ℂ => ∫ t : ℝ, Complex.exp (-w * (t : ℂ)) * (φ t : ℂ)) := by
    intro w₀
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := volume)
      (F := fun w t => Complex.exp (-w * (t : ℂ)) * (φ t : ℂ))
      (F' := fun w t => -(t : ℂ) * Complex.exp (-w * (t : ℂ)) * (φ t : ℂ))
      (x₀ := w₀) (s := Metric.ball w₀ 1) (Metric.ball_mem_nhds w₀ zero_lt_one)
      (bound := fun t => η * Real.exp ((‖w₀‖ + 1) * η) * φ t) ?_ ?_ ?_ ?_ ?_ ?_).2.differentiableAt
    · filter_upwards with w
      exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp hφ_cd.continuous)).aestronglyMeasurable
    · refine ((hφ_cd.continuous.integrable_of_hasCompactSupport hφ_csupp).const_mul (Real.exp (‖w₀‖ * η))).mono'
        (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          (Complex.continuous_ofReal.comp hφ_cd.continuous)).aestronglyMeasurable) ?_
      filter_upwards with t
      by_cases ht : t ∈ Ioo (-η) 0
      · rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφ_nn t)]
        have hre : (-w₀ * (t : ℂ)).re ≤ ‖w₀‖ * η := by
          have h1 : (-w₀ * (t : ℂ)).re = -w₀.re * t := by simp
          rw [h1]
          calc -w₀.re * t ≤ |-w₀.re * t| := le_abs_self _
            _ = |w₀.re| * |t| := by rw [abs_mul, abs_neg]
            _ ≤ ‖w₀‖ * η := mul_le_mul (Complex.abs_re_le_norm w₀) (abs_le.mpr ⟨ht.1.le, by linarith [ht.2, hη]⟩) (abs_nonneg t) (norm_nonneg w₀)
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre) (hφ_nn t)
      · rw [hφ_supp t ht, Complex.ofReal_zero, mul_zero, norm_zero]; positivity
    · exact (((Complex.continuous_ofReal.neg).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).mul
        (Complex.continuous_ofReal.comp hφ_cd.continuous)).aestronglyMeasurable
    · filter_upwards with t w hw
      by_cases ht : t ∈ Ioo (-η) 0
      · rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (hφ_nn t), Complex.norm_exp]
        have hwn : ‖w‖ ≤ ‖w₀‖ + 1 := by
          have := Metric.mem_ball.mp hw
          have h1 : ‖w‖ - ‖w₀‖ ≤ ‖w - w₀‖ := norm_sub_norm_le w w₀
          rw [dist_eq_norm] at this; linarith
        have ht_le : |t| ≤ η := abs_le.mpr ⟨ht.1.le, by linarith [ht.2, hη]⟩
        have hre : (-w * (t : ℂ)).re ≤ (‖w₀‖ + 1) * η := by
          have h1 : (-w * (t : ℂ)).re = -w.re * t := by simp
          rw [h1]
          calc -w.re * t ≤ |-w.re * t| := le_abs_self _
            _ = |w.re| * |t| := by rw [abs_mul, abs_neg]
            _ ≤ (‖w₀‖ + 1) * η := mul_le_mul (le_trans (Complex.abs_re_le_norm w) hwn) ht_le (abs_nonneg t) (by positivity)
        have hmul1 : |t| * Real.exp (-w * (t : ℂ)).re ≤ η * Real.exp ((‖w₀‖ + 1) * η) :=
          mul_le_mul ht_le (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le hη.le
        exact mul_le_mul_of_nonneg_right hmul1 (hφ_nn t)
      · rw [hφ_supp t ht, Complex.ofReal_zero, mul_zero, norm_zero]; positivity
    · exact (hφ_cd.continuous.integrable_of_hasCompactSupport hφ_csupp).const_mul _
    · filter_upwards with t w _
      have h1 := ((hasDerivAt_id' w).neg.mul_const (t : ℂ)).cexp.mul_const (φ t : ℂ)
      exact h1.congr_deriv (by dsimp only [Pi.neg_apply]; ring)
  -- Uniform `C₄ e^{η u} / (1 + |v|)⁴` bound via 4-step IBP:
  have hcsupp4 : HasCompactSupport (iteratedDeriv 4 φ) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun t ht => by
      by_contra hnot
      exact ht (hderiv_supp 4 t fun h => hnot ⟨h.1.le, h.2.le⟩)
  have hint_d4 : Integrable (fun t : ℝ => |iteratedDeriv 4 φ t|) volume :=
    ((hderiv_cd 4).continuous.abs).integrable_of_hasCompactSupport (hcsupp4.comp_left abs_zero)
  let M₄ : ℝ := ∫ t : ℝ, |iteratedDeriv 4 φ t|
  have hM₄_nn : 0 ≤ M₄ := integral_nonneg fun _ => abs_nonneg _
  let C₄ : ℝ := 16 * max 1 M₄
  refine ⟨φ, C₄, hφ_cd, hφ_nn, hφ_supp, hφ_int1, by positivity, hΦ_diff, fun u v hu => ?_⟩
  have hbase : ‖∫ t : ℝ, Complex.exp (-((u : ℂ) + Complex.I * (v : ℂ)) * (t : ℂ)) * (φ t : ℂ)‖ ≤ Real.exp (η * u) := by
    calc ‖∫ t : ℝ, Complex.exp (-((u : ℂ) + Complex.I * (v : ℂ)) * (t : ℂ)) * (φ t : ℂ)‖
        ≤ ∫ t : ℝ, ‖Complex.exp (-((u : ℂ) + Complex.I * (v : ℂ)) * (t : ℂ)) * (φ t : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, Real.exp (η * u) * φ t := by
          refine integral_mono ?_ ((hφ_cd.continuous.integrable_of_hasCompactSupport hφ_csupp).const_mul _) fun t => ?_
          · exact (((hφ_cd.continuous.integrable_of_hasCompactSupport hφ_csupp).const_mul (Real.exp (η * u))).mono'
              (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
                (Complex.continuous_ofReal.comp hφ_cd.continuous)).aestronglyMeasurable)
              (Filter.Eventually.of_forall fun t => by
                dsimp only [Pi.mul_apply, Function.comp_apply]
                by_cases ht : t ∈ Ioo (-η) 0
                · rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφ_nn t)]
                  have hre : (-((u : ℂ) + Complex.I * (v : ℂ)) * (t : ℂ)).re = -u * t := by simp
                  rw [hre]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [ht.1, hu])) (hφ_nn t)
                · rw [hφ_supp t ht, Complex.ofReal_zero, mul_zero, norm_zero]; positivity)).norm
          · by_cases ht : t ∈ Ioo (-η) 0
            · rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφ_nn t)]
              have hre : (-((u : ℂ) + Complex.I * (v : ℂ)) * (t : ℂ)).re = -u * t := by simp
              rw [hre]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [ht.1, hu])) (hφ_nn t)
            · rw [hφ_supp t ht, Complex.ofReal_zero, mul_zero, norm_zero]; positivity
      _ = Real.exp (η * u) := by rw [integral_const_mul, hφ_int1, mul_one]
  by_cases hv1 : |v| ≤ 1
  · have hden : (1 + |v|) ^ 4 ≤ 16 := by
      calc (1 + |v|) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
        _ = 16 := by norm_num
    calc ‖∫ t : ℝ, Complex.exp (-((u : ℂ) + Complex.I * (v : ℂ)) * (t : ℂ)) * (φ t : ℂ)‖
        ≤ Real.exp (η * u) := hbase
      _ ≤ 16 * Real.exp (η * u) / (1 + |v|) ^ 4 := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [Real.exp_pos (η * u)]
      _ ≤ C₄ * Real.exp (η * u) / (1 + |v|) ^ 4 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (by dsimp only [C₄]; linarith [le_max_left 1 M₄]) (Real.exp_pos _).le
  · push_neg at hv1
    let w : ℂ := (u : ℂ) + Complex.I * (v : ℂ)
    have hw_ne : w ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp [w] at this; rw [this, abs_zero] at hv1; linarith
    have hw_norm : |v| ≤ ‖w‖ := by
      have h1 := Complex.abs_im_le_norm w; simpa [w] using h1
    have h4step : ∫ t : ℝ, Complex.exp (-w * (t : ℂ)) * (φ t : ℂ) =
        (w⁻¹) ^ 4 * ∫ t : ℝ, Complex.exp (-w * (t : ℂ)) * ((iteratedDeriv 4 φ t : ℝ) : ℂ) := by
      have h0 := hibp w 0 hw_ne
      have h1 := hibp w 1 hw_ne
      have h2 := hibp w 2 hw_ne
      have h3 := hibp w 3 hw_ne
      simp only [iteratedDeriv_zero] at h0
      rw [h0, h1, h2, h3]; ring
    rw [h4step, norm_mul, norm_pow, norm_inv]
    have hinv_le : (‖w‖⁻¹) ^ 4 ≤ 16 / (1 + |v|) ^ 4 := by
      have h1 : (1 + |v|) / 2 ≤ ‖w‖ := by linarith
      have h2 : ‖w‖⁻¹ ≤ 2 / (1 + |v|) := by
        rw [inv_le_comm₀ (lt_of_lt_of_le (by linarith) hw_norm) (by positivity)]
        simpa [div_eq_mul_inv] using h1
      calc (‖w‖⁻¹) ^ 4 ≤ (2 / (1 + |v|)) ^ 4 := pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) h2 4
        _ = 16 / (1 + |v|) ^ 4 := by rw [div_pow]; norm_num
    have hint_le : ‖∫ t : ℝ, Complex.exp (-w * (t : ℂ)) * ((iteratedDeriv 4 φ t : ℝ) : ℂ)‖ ≤ Real.exp (η * u) * M₄ := by
      calc ‖∫ t : ℝ, Complex.exp (-w * (t : ℂ)) * ((iteratedDeriv 4 φ t : ℝ) : ℂ)‖
          ≤ ∫ t : ℝ, ‖Complex.exp (-w * (t : ℂ)) * ((iteratedDeriv 4 φ t : ℝ) : ℂ)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ, Real.exp (η * u) * |iteratedDeriv 4 φ t| := by
            refine integral_mono ?_ (hint_d4.const_mul _) fun t => ?_
            · exact ((hint_d4.const_mul (Real.exp (η * u))).mono'
                (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
                  (Complex.continuous_ofReal.comp (hderiv_cd 4).continuous)).aestronglyMeasurable)
                (Filter.Eventually.of_forall fun t => by
                  dsimp only [Pi.mul_apply, Function.comp_apply]
                  by_cases ht : t ∈ Ioo (-η) 0
                  · rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
                    have hre : (-w * (t : ℂ)).re = -u * t := by simp [w]
                    rw [hre]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [ht.1, hu])) (abs_nonneg _)
                  · rw [hderiv_supp 4 t ht, Complex.ofReal_zero, mul_zero, norm_zero]; positivity)).norm
            · by_cases ht : t ∈ Ioo (-η) 0
              · rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
                have hre : (-w * (t : ℂ)).re = -u * t := by simp [w]
                rw [hre]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [ht.1, hu])) (abs_nonneg _)
              · rw [hderiv_supp 4 t ht, Complex.ofReal_zero, mul_zero, norm_zero]; positivity
        _ = Real.exp (η * u) * M₄ := integral_const_mul _ _
    calc (‖w‖⁻¹) ^ 4 * ‖∫ t : ℝ, Complex.exp (-w * (t : ℂ)) * ((iteratedDeriv 4 φ t : ℝ) : ℂ)‖
        ≤ (16 / (1 + |v|) ^ 4) * (Real.exp (η * u) * M₄) :=
          mul_le_mul hinv_le hint_le (norm_nonneg _) (by positivity)
      _ = (16 * M₄) * Real.exp (η * u) / (1 + |v|) ^ 4 := by ring
      _ ≤ C₄ * Real.exp (η * u) / (1 + |v|) ^ 4 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (by dsimp only [C₄]; linarith [le_max_right 1 M₄]) (Real.exp_pos _).le

end InfoTheory.PaperProofs.DelsarteLpAirySecondOrder


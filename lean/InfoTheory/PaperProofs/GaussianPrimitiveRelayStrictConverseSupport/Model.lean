import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.Params
import InfoTheory.Bridge.GaussianConverse
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Channel Model, Gaussian Vectors, Conditional Entropy, and Fano's Inequality

Defines:
- Real block space `V n := Fin n → ℝ`, inner product `dot`, squared norm `nsq`, isotropic Gaussian
  density `gd` and measure `gam n v = N(0, v I_n)`.
- Conditional entropy `condEnt` and (conditional) mutual information `mi`, `cmi` for finite
  random variables given arbitrary measurable observations, with Gibbs' inequality, data
  processing, chain rules, and Fano's inequality.
- The Gaussian primitive relay channel code (`RelayCode`), channel law, error probability,
  achievable rates (`Achievable`), operational capacity (`Capacity`), and the Fano reduction
  from per-code mutual information bounds to capacity upper bounds.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-! ### Real block space and isotropic Gaussian laws -/

/-- Real blocks of length `n`. -/
abbrev V (n : ℕ) := Fin n → ℝ

/-- Squared Euclidean norm `|x|²`. -/
def nsq {n : ℕ} (x : V n) : ℝ := ∑ i, x i ^ 2

/-- Euclidean inner product `xᵀ y`. -/
def dot {n : ℕ} (x y : V n) : ℝ := ∑ i, x i * y i

/-- Density of `N(0, v I_n)`. -/
noncomputable def gd {n : ℕ} (v : ℝ) (x : V n) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * v)) ^ n * Real.exp (-(nsq x) / (2 * v))

/-- Isotropic Gaussian law `N(0, v I_n)`. -/
noncomputable def gam (n : ℕ) (v : ℝ) : Measure (V n) :=
  Measure.pi fun _ : Fin n => gaussianReal 0 v.toNNReal

instance (n : ℕ) (v : ℝ) : IsProbabilityMeasure (gam n v) := by unfold gam; infer_instance

/-- Uniform probability measure on a nonempty finite type. -/
noncomputable def unif (ι : Type*) [Fintype ι] [Nonempty ι] [MeasurableSpace ι] : Measure ι :=
  ((Fintype.card ι : ℝ≥0∞)⁻¹) • Measure.count

instance (ι : Type*) [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] :
    IsProbabilityMeasure (unif ι) := by
  refine ⟨?_⟩
  unfold unif
  simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]

section VecBasic

variable {n : ℕ}

lemma nsq_nonneg (x : V n) : 0 ≤ nsq x := Finset.sum_nonneg fun _ _ => sq_nonneg _

@[fun_prop] lemma measurable_nsq : Measurable (nsq : V n → ℝ) := by unfold nsq; fun_prop
@[fun_prop] lemma measurable_dot : Measurable (fun p : V n × V n => dot p.1 p.2) := by
  unfold dot; fun_prop
@[fun_prop] lemma measurable_gd (v : ℝ) : Measurable (gd v : V n → ℝ) := by unfold gd; fun_prop

lemma nsq_add (x y : V n) : nsq (x + y) = nsq x + 2 * dot x y + nsq y := by
  simp only [nsq, dot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma nsq_smul (c : ℝ) (x : V n) : nsq (c • x) = c ^ 2 * nsq x := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_pow]

lemma nsq_neg (x : V n) : nsq (-x) = nsq x := by simp [nsq]
lemma nsq_zero : nsq (0 : V n) = 0 := by simp [nsq]
lemma dot_comm (x y : V n) : dot x y = dot y x := by simp [dot, mul_comm]
lemma dot_add_left (x y z : V n) : dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]
lemma dot_add_right (x y z : V n) : dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]
lemma dot_smul_left (c : ℝ) (x y : V n) : dot (c • x) y = c * dot x y := by
  simp [dot, Finset.mul_sum, mul_assoc]
lemma dot_smul_right (c : ℝ) (x y : V n) : dot x (c • y) = c * dot x y := by
  rw [dot_comm, dot_smul_left, dot_comm]
lemma dot_neg_right (x y : V n) : dot x (-y) = -dot x y := by simp [dot]
lemma dot_self (x : V n) : dot x x = nsq x := by simp [dot, nsq, sq]
lemma nsq_sub (x y : V n) : nsq (x - y) = nsq x - 2 * dot x y + nsq y := by
  rw [sub_eq_add_neg, nsq_add, dot_neg_right, nsq_neg]; ring

lemma dot_sq_le (x y : V n) : dot x y ^ 2 ≤ nsq x * nsq y := by
  simpa [dot, nsq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) x y

lemma abs_dot_le (x y : V n) : |dot x y| ≤ (nsq x + nsq y) / 2 := by
  have h1 := nsq_nonneg (x - y)
  have h2 := nsq_nonneg (x + y)
  rw [nsq_sub] at h1; rw [nsq_add] at h2
  rw [abs_le]; constructor <;> linarith

lemma gd_pos {v : ℝ} (hv : 0 < v) (x : V n) : 0 < gd v x := by unfold gd; positivity

lemma gd_eq_prod (v : ℝ) (x : V n) : gd v x = ∏ i, InfoTheory.gaussianPdf1D v (x i) := by
  unfold gd InfoTheory.gaussianPdf1D nsq
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 2
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma gam_eq_withDensity {v : ℝ} (hv : 0 < v) :
    gam n v = volume.withDensity fun x => ENNReal.ofReal (gd v x) := by
  change InfoTheory.awgnNoise n v = _
  rw [InfoTheory.Bridge.awgnNoise_eq_withDensity_gaussianPdf1D hv]
  congr 1; funext x; rw [gd_eq_prod]

end VecBasic

/-! ### Gibbs' inequality and conditional entropy for finite variables -/

section CondEnt

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma integrable_of_lintegral_ofReal_le_one {X : Ω → ℝ} (hm : AEStronglyMeasurable X μ)
    (h0 : ∀ᵐ ω ∂μ, 0 ≤ X ω) (h1 : ∫⁻ ω, ENNReal.ofReal (X ω) ∂μ ≤ 1) : Integrable X μ := by
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal h0]
  exact lt_of_le_of_lt h1 ENNReal.one_lt_top

lemma integral_log_nonpos [IsProbabilityMeasure μ] {X : Ω → ℝ} (hm : AEStronglyMeasurable X μ)
    (h0 : ∀ᵐ ω ∂μ, 0 < X ω) (h1 : ∫⁻ ω, ENNReal.ofReal (X ω) ∂μ ≤ 1) :
    ∫ ω, Real.log (X ω) ∂μ ≤ 0 := by
  have h0' : ∀ᵐ ω ∂μ, 0 ≤ X ω := h0.mono fun _ h => h.le
  have hX := integrable_of_lintegral_ofReal_le_one hm h0' h1
  have hX1 : ∫ ω, X ω ∂μ ≤ 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae h0' hm]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
  by_cases hint : Integrable (fun ω => Real.log (X ω)) μ
  · have hsub : Integrable (fun ω => X ω - (1 : ℝ)) μ := hX.sub (integrable_const (1 : ℝ))
    have h : ∫ ω, Real.log (X ω) ∂μ ≤ ∫ ω, (X ω - (1 : ℝ)) ∂μ :=
      integral_mono_ae hint hsub (h0.mono fun ω h => Real.log_le_sub_one_of_pos h)
    have h2 : ∫ ω, (X ω - (1 : ℝ)) ∂μ = ∫ ω, X ω ∂μ - 1 := by
      rw [integral_sub hX (integrable_const _), integral_const, probReal_univ, one_smul]
    linarith
  · rw [integral_undef hint]

variable {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
variable {𝒪 : Type*} [MeasurableSpace 𝒪]

/-- `Q` is a version of the posterior of the finite variable `U` given `O`. -/
structure IsPost (μ : Measure Ω) (U : Ω → ι) (O : Ω → 𝒪) (Q : ι → 𝒪 → ℝ) : Prop where
  meas : ∀ u, Measurable (Q u)
  nonneg : ∀ u o, 0 ≤ Q u o
  sum_one : ∀ o, ∑ u, Q u o = 1
  disint : ∀ h : ι → 𝒪 → ℝ≥0∞, (∀ u, Measurable (h u)) →
    ∫⁻ ω, h (U ω) (O ω) ∂μ = ∫⁻ ω, ∑ u, ENNReal.ofReal (Q u (O ω)) * h u (O ω) ∂μ

/-- Posterior probability `P(U = u | O = o)`. -/
noncomputable def post (μ : Measure Ω) [IsFiniteMeasure μ] (U : Ω → ι) (O : Ω → 𝒪)
    (u : ι) (o : 𝒪) : ℝ :=
  (condDistrib U O μ o).real {u}

/-- Conditional entropy `H(U | O) = -E log P(U | O)` in nats. -/
noncomputable def condEnt (μ : Measure Ω) [IsFiniteMeasure μ] (U : Ω → ι) (O : Ω → 𝒪) : ℝ :=
  -∫ ω, Real.log (post μ U O (U ω) (O ω)) ∂μ

/-- Mutual information `I(U; O) = H(U) - H(U | O)` in nats for a finite variable `U`. -/
noncomputable def mi (μ : Measure Ω) [IsFiniteMeasure μ] (U : Ω → ι) (O : Ω → 𝒪) : ℝ :=
  condEnt μ U (fun _ => ()) - condEnt μ U O

/-- Conditional mutual information `I(U; O1 | O2) = H(U | O2) - H(U | O1, O2)` in nats. -/
noncomputable def cmi {𝒪₂ : Type*} [MeasurableSpace 𝒪₂]
    (μ : Measure Ω) [IsFiniteMeasure μ] (U : Ω → ι) (O1 : Ω → 𝒪) (O2 : Ω → 𝒪₂) : ℝ :=
  condEnt μ U O2 - condEnt μ U (fun ω => (O1 ω, O2 ω))

lemma measurable_eval_finite {F : ι → 𝒪 → ℝ} (hF : ∀ u, Measurable (F u)) {U : Ω → ι} {O : Ω → 𝒪}
    (hU : Measurable U) (hO : Measurable O) : Measurable (fun ω => F (U ω) (O ω)) := by
  have hm : Measurable (fun p : ι × 𝒪 => F p.1 p.2) :=
    measurable_from_prod_countable_right fun u => hF u
  exact hm.comp (hU.prodMk hO)

theorem isPost_post [IsFiniteMeasure μ] {U : Ω → ι} {O : Ω → 𝒪} (hU : Measurable U)
    (hO : Measurable O) : IsPost μ U O (post μ U O) where
  meas u := by
    unfold post Measure.real
    exact (Kernel.measurable_coe _ (measurableSet_singleton u)).ennreal_toReal
  nonneg _ _ := measureReal_nonneg
  sum_one o := by
    unfold post
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  disint h hh := by
    have hh' : Measurable (fun p : 𝒪 × ι => h p.2 p.1) :=
      measurable_from_prod_countable_left fun u => hh u
    have h1 : ∫⁻ ω, h (U ω) (O ω) ∂μ = ∫⁻ p, h p.2 p.1 ∂(μ.map fun ω => (O ω, U ω)) :=
      (lintegral_map hh' (hO.prodMk hU)).symm
    rw [h1, ← compProd_map_condDistrib hO.aemeasurable hU.aemeasurable,
      Measure.lintegral_compProd hh', lintegral_map hh'.lintegral_kernel_prod_right' hO]
    refine lintegral_congr fun ω => ?_
    rw [lintegral_fintype]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_comm, post, ofReal_measureReal]

lemma IsPost.pos_ae {U : Ω → ι} {O : Ω → 𝒪} {Q : ι → 𝒪 → ℝ}
    (hQ : IsPost μ U O Q) (hU : Measurable U) (hO : Measurable O) :
    ∀ᵐ ω ∂μ, 0 < Q (U ω) (O ω) := by
  have hms : ∀ u, MeasurableSet {o | Q u o = 0} := fun u =>
    (hQ.meas u) (measurableSet_singleton 0)
  have h := hQ.disint (fun u o => Set.indicator {o | Q u o = 0} (fun _ => 1) o)
    (fun u => measurable_const.indicator (hms u))
  have hz : ∀ ω, ∑ u, ENNReal.ofReal (Q u (O ω)) *
      Set.indicator {o | Q u o = 0} (fun _ => (1 : ℝ≥0∞)) (O ω) = 0 := by
    intro ω
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : Q u (O ω) = 0 <;> simp [hu]
  simp only [hz, lintegral_zero] at h
  have hm : Measurable fun ω => Set.indicator {o | Q (U ω) o = 0} (fun _ => (1 : ℝ≥0∞)) (O ω) := by
    have hF' : Measurable (fun p : 𝒪 × ι =>
        Set.indicator {o | Q p.2 o = 0} (fun _ => (1 : ℝ≥0∞)) p.1) :=
      measurable_from_prod_countable_left fun u => measurable_const.indicator (hms u)
    exact hF'.comp (hO.prodMk hU)
  rw [lintegral_eq_zero_iff hm] at h
  filter_upwards [h] with ω hω
  refine lt_of_le_of_ne (hQ.nonneg _ _) fun h0 => ?_
  simp [Set.indicator, h0.symm] at hω

lemma IsPost.le_one {U : Ω → ι} {O : Ω → 𝒪} {Q : ι → 𝒪 → ℝ}
    (hQ : IsPost μ U O Q) (u : ι) (o : 𝒪) : Q u o ≤ 1 := by
  calc Q u o ≤ ∑ v, Q v o := Finset.single_le_sum (fun v _ => hQ.nonneg v o) (Finset.mem_univ u)
    _ = 1 := hQ.sum_one o

lemma IsPost.integrable_log [IsProbabilityMeasure μ] {U : Ω → ι} {O : Ω → 𝒪} {Q : ι → 𝒪 → ℝ}
    (hQ : IsPost μ U O Q) (hU : Measurable U) (hO : Measurable O) :
    Integrable (fun ω => Real.log (Q (U ω) (O ω))) μ := by
  have hm : Measurable (fun ω => Real.log (Q (U ω) (O ω))) :=
    (measurable_eval_finite hQ.meas hU hO).log
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have hle : ∀ᵐ ω ∂μ, ‖Real.log (Q (U ω) (O ω))‖ₑ ≤
      ENNReal.ofReal (1 / Q (U ω) (O ω)) := by
    filter_upwards [hQ.pos_ae hU hO] with ω hpos
    have hle1 : Q (U ω) (O ω) ≤ 1 := hQ.le_one _ _
    have hlog : Real.log (Q (U ω) (O ω)) ≤ 0 := Real.log_nonpos hpos.le hle1
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonpos hlog]
    apply ENNReal.ofReal_le_ofReal
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h1
    rw [one_div]; linarith
  refine lt_of_le_of_lt (lintegral_mono_ae hle) ?_
  have hmeas : ∀ u, Measurable (fun o => ENNReal.ofReal (1 / Q u o)) := fun u =>
    (measurable_const.div (hQ.meas u)).ennreal_ofReal
  rw [hQ.disint _ hmeas]
  have hbd : ∀ ω, ∑ u : ι, ENNReal.ofReal (Q u (O ω)) * ENNReal.ofReal (1 / Q u (O ω)) ≤
      (Fintype.card ι : ℝ≥0∞) := by
    intro ω
    calc ∑ u : ι, ENNReal.ofReal (Q u (O ω)) * ENNReal.ofReal (1 / Q u (O ω))
        ≤ ∑ _u : ι, (1 : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun u _ => ?_
          by_cases h0 : Q u (O ω) = 0
          · simp [h0]
          · have hpos : 0 < Q u (O ω) := lt_of_le_of_ne (hQ.nonneg u (O ω)) (Ne.symm h0)
            rw [← ENNReal.ofReal_mul hpos.le, mul_one_div_cancel h0, ENNReal.ofReal_one]
      _ = (Fintype.card ι : ℝ≥0∞) := by simp
  calc ∫⁻ ω, ∑ u, ENNReal.ofReal (Q u (O ω)) * ENNReal.ofReal (1 / Q u (O ω)) ∂μ
      ≤ ∫⁻ _ω, (Fintype.card ι : ℝ≥0∞) ∂μ := lintegral_mono hbd
    _ = (Fintype.card ι : ℝ≥0∞) := by simp
    _ < ⊤ := ENNReal.natCast_lt_top _

/-- Gibbs' inequality for a finite posterior, allowing zero test mass away from the
realized event. -/
theorem IsPost.gibbs_on_support [IsProbabilityMeasure μ] {U : Ω → ι} {O : Ω → 𝒪} {Q R : ι → 𝒪 → ℝ}
    (hQ : IsPost μ U O Q) (hU : Measurable U) (hO : Measurable O)
    (hRm : ∀ u, Measurable (R u)) (hR0 : ∀ u o, 0 ≤ R u o) (hR1 : ∀ o, ∑ u, R u o ≤ 1)
    (hRpos : ∀ᵐ ω ∂μ, 0 < R (U ω) (O ω))
    (hRint : Integrable (fun ω => Real.log (R (U ω) (O ω))) μ) :
    -∫ ω, Real.log (Q (U ω) (O ω)) ∂μ ≤ -∫ ω, Real.log (R (U ω) (O ω)) ∂μ := by
  have hQint := hQ.integrable_log hU hO
  have hratio_meas : Measurable (fun ω => R (U ω) (O ω) / Q (U ω) (O ω)) :=
    (measurable_eval_finite hRm hU hO).div (measurable_eval_finite hQ.meas hU hO)
  have hratio_pos : ∀ᵐ ω ∂μ, 0 < R (U ω) (O ω) / Q (U ω) (O ω) :=
    (hQ.pos_ae hU hO).mp <| hRpos.mono fun _ hRpos hQpos => div_pos hRpos hQpos
  have hratio_le1 : ∫⁻ ω, ENNReal.ofReal (R (U ω) (O ω) / Q (U ω) (O ω)) ∂μ ≤ 1 := by
    have hmeas : ∀ u, Measurable (fun o => ENNReal.ofReal (R u o / Q u o)) := fun u =>
      ((hRm u).div (hQ.meas u)).ennreal_ofReal
    rw [hQ.disint _ hmeas]
    have hpt : ∀ ω, ∑ u, ENNReal.ofReal (Q u (O ω)) * ENNReal.ofReal (R u (O ω) / Q u (O ω)) ≤ 1 := by
      intro ω
      calc ∑ u, ENNReal.ofReal (Q u (O ω)) * ENNReal.ofReal (R u (O ω) / Q u (O ω))
          ≤ ∑ u, ENNReal.ofReal (R u (O ω)) := by
            refine Finset.sum_le_sum fun u _ => ?_
            by_cases h0 : Q u (O ω) = 0
            · simp [h0]
            · have hpos : 0 < Q u (O ω) := lt_of_le_of_ne (hQ.nonneg u (O ω)) (Ne.symm h0)
              rw [← ENNReal.ofReal_mul hpos.le, mul_div_cancel₀ _ h0]
        _ = ENNReal.ofReal (∑ u, R u (O ω)) :=
            (ENNReal.ofReal_sum_of_nonneg fun u _ => hR0 u _).symm
        _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (hR1 (O ω))
        _ = 1 := ENNReal.ofReal_one
    calc ∫⁻ ω, ∑ u, ENNReal.ofReal (Q u (O ω)) * ENNReal.ofReal (R u (O ω) / Q u (O ω)) ∂μ
        ≤ ∫⁻ _ω, (1 : ℝ≥0∞) ∂μ := lintegral_mono hpt
      _ = 1 := by simp
  have hlog_le : ∫ ω, Real.log (R (U ω) (O ω) / Q (U ω) (O ω)) ∂μ ≤ 0 :=
    integral_log_nonpos hratio_meas.aestronglyMeasurable hratio_pos hratio_le1
  have heq : (fun ω => Real.log (R (U ω) (O ω) / Q (U ω) (O ω))) =ᵐ[μ]
      fun ω => Real.log (R (U ω) (O ω)) - Real.log (Q (U ω) (O ω)) := by
    filter_upwards [hQ.pos_ae hU hO, hRpos] with ω hQpos hRpos
    exact Real.log_div hRpos.ne' hQpos.ne'
  rw [integral_congr_ae heq, integral_sub hRint hQint] at hlog_le
  linarith

/-- Gibbs' inequality with a positive test distribution. -/
theorem IsPost.gibbs [IsProbabilityMeasure μ] {U : Ω → ι} {O : Ω → 𝒪} {Q R : ι → 𝒪 → ℝ}
    (hQ : IsPost μ U O Q) (hU : Measurable U) (hO : Measurable O)
    (hRm : ∀ u, Measurable (R u)) (hR0 : ∀ u o, 0 < R u o) (hR1 : ∀ o, ∑ u, R u o ≤ 1)
    (hRint : Integrable (fun ω => Real.log (R (U ω) (O ω))) μ) :
    -∫ ω, Real.log (Q (U ω) (O ω)) ∂μ ≤ -∫ ω, Real.log (R (U ω) (O ω)) ∂μ :=
  hQ.gibbs_on_support hU hO hRm (fun u o => (hR0 u o).le) hR1
    (ae_of_all _ fun ω => hR0 (U ω) (O ω)) hRint

theorem condEnt_nonneg [IsProbabilityMeasure μ] {U : Ω → ι} {O : Ω → 𝒪}
    (hU : Measurable U) (hO : Measurable O) : 0 ≤ condEnt μ U O := by
  unfold condEnt
  have hQ := isPost_post (μ := μ) hU hO
  have hle : ∫ ω, Real.log (post μ U O (U ω) (O ω)) ∂μ ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [hQ.pos_ae hU hO] with ω hpos
    exact Real.log_nonpos hpos.le (hQ.le_one _ _)
  linarith

theorem condEnt_le_of_test [IsProbabilityMeasure μ] {U : Ω → ι} {O : Ω → 𝒪}
    (hU : Measurable U) (hO : Measurable O) {R : ι → 𝒪 → ℝ}
    (hRm : ∀ u, Measurable (R u)) (hR0 : ∀ u o, 0 < R u o) (hR1 : ∀ o, ∑ u, R u o ≤ 1)
    (hRint : Integrable (fun ω => Real.log (R (U ω) (O ω))) μ) :
    condEnt μ U O ≤ -∫ ω, Real.log (R (U ω) (O ω)) ∂μ :=
  (isPost_post hU hO).gibbs hU hO hRm hR0 hR1 hRint

theorem condEnt_le_log_card [IsProbabilityMeasure μ] {U : Ω → ι} {O : Ω → 𝒪}
    (hU : Measurable U) (hO : Measurable O) :
    condEnt μ U O ≤ Real.log (Fintype.card ι) := by
  let R : ι → 𝒪 → ℝ := fun _ _ => (Fintype.card ι : ℝ)⁻¹
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have h := condEnt_le_of_test (μ := μ) hU hO (R := R) (fun _ => measurable_const)
    (fun _ _ => inv_pos.mpr hcard)
    (fun _ => by simp [R, mul_inv_cancel₀ hcard.ne'])
    (integrable_const (Real.log (Fintype.card ι : ℝ)⁻¹))
  simpa [R, Real.log_inv] using h

theorem condEnt_le_comp [IsProbabilityMeasure μ] {𝒪' : Type*} [MeasurableSpace 𝒪']
    {U : Ω → ι} {O : Ω → 𝒪} {g : 𝒪 → 𝒪'} (hU : Measurable U) (hO : Measurable O)
    (hg : Measurable g) :
    condEnt μ U O ≤ condEnt μ U (g ∘ O) := by
  have hQ1 := isPost_post (μ := μ) hU hO
  have hQ2 := isPost_post (μ := μ) hU (hg.comp hO)
  -- Perturb Q2 by ε > 0 to make it strictly positive, then let ε → 0
  have hstep : ∀ ε : ℝ, 0 < ε →
      condEnt μ U O ≤ -∫ ω, Real.log ((post μ U (g ∘ O) (U ω) (g (O ω)) + ε) /
        (1 + (Fintype.card ι : ℝ) * ε)) ∂μ := by
    intro ε hε
    have hden : 0 < 1 + (Fintype.card ι : ℝ) * ε := by positivity
    let R : ι → 𝒪 → ℝ := fun u o =>
      (post μ U (g ∘ O) u (g o) + ε) / (1 + (Fintype.card ι : ℝ) * ε)
    have hRm : ∀ u, Measurable (R u) := fun u =>
      (((hQ2.meas u).comp hg).add measurable_const).div_const _
    have hR0 : ∀ u o, 0 < R u o := fun u o =>
      div_pos (by linarith [hQ2.nonneg u (g o)]) hden
    have hR1 : ∀ o, ∑ u, R u o ≤ 1 := fun o => by
      simp only [R, ← Finset.sum_div, Finset.sum_add_distrib, hQ2.sum_one, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, div_self hden.ne', le_refl]
    have hRint : Integrable (fun ω => Real.log (R (U ω) (O ω))) μ := by
      refine Integrable.mono' (integrable_const (max |Real.log (ε / (1 + (Fintype.card ι : ℝ) * ε))|
        |Real.log ((1 + ε) / (1 + (Fintype.card ι : ℝ) * ε))|))
        ((measurable_eval_finite hRm hU hO).log.aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs]
      have hlo : ε / (1 + (Fintype.card ι : ℝ) * ε) ≤ R (U ω) (O ω) :=
        div_le_div_of_nonneg_right (by linarith [hQ2.nonneg (U ω) (g (O ω))]) hden.le
      have hhi : R (U ω) (O ω) ≤ (1 + ε) / (1 + (Fintype.card ι : ℝ) * ε) :=
        div_le_div_of_nonneg_right (by linarith [hQ2.le_one (U ω) (g (O ω))]) hden.le
      have hloglo := Real.log_le_log (div_pos hε hden) hlo
      have hloghi := Real.log_le_log (hR0 (U ω) (O ω)) hhi
      rw [abs_le]
      exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le _) hloglo),
        le_trans hloghi (le_trans (le_abs_self _) (le_max_right _ _))⟩
    exact condEnt_le_of_test hU hO hRm hR0 hR1 hRint
  -- Notice for every ε > 0: log((q + ε)/(1 + M ε)) ≥ log(q) - log(1 + M ε)
  have hbound : ∀ ε : ℝ, 0 < ε →
      condEnt μ U O ≤ condEnt μ U (g ∘ O) + Real.log (1 + (Fintype.card ι : ℝ) * ε) := by
    intro ε hε
    have h1 := hstep ε hε
    have hden : 0 < 1 + (Fintype.card ι : ℝ) * ε := by positivity
    have hQ2int := hQ2.integrable_log hU (hg.comp hO)
    have hRint : Integrable (fun ω => Real.log ((post μ U (g ∘ O) (U ω) (g (O ω)) + ε) /
        (1 + (Fintype.card ι : ℝ) * ε))) μ := by
      have hm : Measurable (fun ω => Real.log ((post μ U (g ∘ O) (U ω) (g (O ω)) + ε) /
          (1 + (Fintype.card ι : ℝ) * ε))) :=
        (((measurable_eval_finite hQ2.meas hU (hg.comp hO)).add measurable_const).div_const _).log
      refine Integrable.mono' (integrable_const (max |Real.log (ε / (1 + (Fintype.card ι : ℝ) * ε))|
        |Real.log ((1 + ε) / (1 + (Fintype.card ι : ℝ) * ε))|)) hm.aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs]
      have hlo : ε / (1 + (Fintype.card ι : ℝ) * ε) ≤
          (post μ U (g ∘ O) (U ω) (g (O ω)) + ε) / (1 + (Fintype.card ι : ℝ) * ε) :=
        div_le_div_of_nonneg_right (by linarith [hQ2.nonneg (U ω) (g (O ω))]) hden.le
      have hhi : (post μ U (g ∘ O) (U ω) (g (O ω)) + ε) / (1 + (Fintype.card ι : ℝ) * ε) ≤
          (1 + ε) / (1 + (Fintype.card ι : ℝ) * ε) :=
        div_le_div_of_nonneg_right (by linarith [hQ2.le_one (U ω) (g (O ω))]) hden.le
      have hloglo := Real.log_le_log (div_pos hε hden) hlo
      have hloghi := Real.log_le_log (div_pos (by linarith [hQ2.nonneg (U ω) (g (O ω))]) hden) hhi
      rw [abs_le]
      exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le _) hloglo),
        le_trans hloghi (le_trans (le_abs_self _) (le_max_right _ _))⟩
    have hae : ∀ᵐ ω ∂μ, Real.log (post μ U (g ∘ O) (U ω) (g (O ω))) -
        Real.log (1 + (Fintype.card ι : ℝ) * ε) ≤
        Real.log ((post μ U (g ∘ O) (U ω) (g (O ω)) + ε) / (1 + (Fintype.card ι : ℝ) * ε)) := by
      filter_upwards [hQ2.pos_ae hU (hg.comp hO)] with ω hpos
      have hpos' : 0 < post μ U (g ∘ O) (U ω) (g (O ω)) := hpos
      have hsum_pos : 0 < post μ U (g ∘ O) (U ω) (g (O ω)) + ε := by linarith
      rw [Real.log_div hsum_pos.ne' hden.ne']
      have := Real.log_le_log hpos' (by linarith : post μ U (g ∘ O) (U ω) (g (O ω)) ≤
        post μ U (g ∘ O) (U ω) (g (O ω)) + ε)
      linarith
    have hsub : Integrable (fun ω => Real.log (post μ U (g ∘ O) (U ω) (g (O ω))) -
        Real.log (1 + (Fintype.card ι : ℝ) * ε)) μ :=
      Integrable.sub hQ2int (integrable_const (Real.log (1 + (Fintype.card ι : ℝ) * ε)))
    have hint : ∫ ω, (Real.log (post μ U (g ∘ O) (U ω) (g (O ω))) -
        Real.log (1 + (Fintype.card ι : ℝ) * ε)) ∂μ ≤
        ∫ ω, Real.log ((post μ U (g ∘ O) (U ω) (g (O ω)) + ε) /
          (1 + (Fintype.card ι : ℝ) * ε)) ∂μ :=
      integral_mono_ae hsub hRint hae
    have hsplit : ∫ ω, (Real.log (post μ U (g ∘ O) (U ω) (g (O ω))) -
        Real.log (1 + (Fintype.card ι : ℝ) * ε)) ∂μ =
        ∫ ω, Real.log (post μ U (g ∘ O) (U ω) (g (O ω))) ∂μ -
          Real.log (1 + (Fintype.card ι : ℝ) * ε) := by
      have h1 := integral_sub hQ2int (integrable_const (Real.log (1 + (Fintype.card ι : ℝ) * ε)))
      rw [integral_const, probReal_univ, one_smul] at h1
      exact h1
    rw [hsplit] at hint
    unfold condEnt at *
    change -∫ ω, Real.log (post μ U O (U ω) (O ω)) ∂μ ≤
      -∫ ω, Real.log (post μ U (g ∘ O) (U ω) (g (O ω))) ∂μ +
        Real.log (1 + (Fintype.card ι : ℝ) * ε)
    linarith
  -- Let ε → 0+
  have hlim : Tendsto (fun ε : ℝ => condEnt μ U (g ∘ O) + Real.log (1 + (Fintype.card ι : ℝ) * ε))
      (𝓝[>] 0) (𝓝 (condEnt μ U (g ∘ O))) := by
    have h0 : (1 : ℝ) + (Fintype.card ι : ℝ) * 0 ≠ 0 := by simp
    have hc : ContinuousAt (fun ε : ℝ => condEnt μ U (g ∘ O) + Real.log (1 + (Fintype.card ι : ℝ) * ε)) 0 :=
      continuousAt_const.add ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).log h0)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact hbound ε hε)

lemma mi_nonneg [IsProbabilityMeasure μ] {U : Ω → ι} {O : Ω → 𝒪}
    (hU : Measurable U) (hO : Measurable O) : 0 ≤ mi μ U O := by
  unfold mi
  have h := condEnt_le_comp (μ := μ) (g := fun _ : 𝒪 => ()) hU hO measurable_const
  change condEnt μ U O ≤ condEnt μ U (fun _ => ()) at h
  linarith

lemma cmi_nonneg [IsProbabilityMeasure μ] {𝒪₂ : Type*} [MeasurableSpace 𝒪₂]
    {U : Ω → ι} {O1 : Ω → 𝒪} {O2 : Ω → 𝒪₂}
    (hU : Measurable U) (hO1 : Measurable O1) (hO2 : Measurable O2) :
    0 ≤ cmi μ U O1 O2 := by
  unfold cmi
  have h := condEnt_le_comp (μ := μ) (g := Prod.snd) hU (hO1.prodMk hO2) measurable_snd
  change condEnt μ U (fun ω => (O1 ω, O2 ω)) ≤ condEnt μ U O2 at h
  linarith

lemma mi_chain_rule [IsFiniteMeasure μ] {𝒪₂ : Type*} [MeasurableSpace 𝒪₂]
    (U : Ω → ι) (O1 : Ω → 𝒪) (O2 : Ω → 𝒪₂) :
    mi μ U (fun ω => (O1 ω, O2 ω)) = mi μ U O2 + cmi μ U O1 O2 := by
  unfold mi cmi; ring

lemma cmi_le_of_comp [IsProbabilityMeasure μ] {𝒪₁' 𝒪₂ : Type*}
    [MeasurableSpace 𝒪₁'] [MeasurableSpace 𝒪₂]
    {U : Ω → ι} {O1 : Ω → 𝒪} {O2 : Ω → 𝒪₂} {g : 𝒪 × 𝒪₂ → 𝒪₁'}
    (hU : Measurable U) (hO1 : Measurable O1) (hO2 : Measurable O2) (hg : Measurable g) :
    cmi μ U (fun ω => g (O1 ω, O2 ω)) O2 ≤ cmi μ U O1 O2 := by
  unfold cmi
  have hle := condEnt_le_comp (μ := μ) (g := fun p : 𝒪 × 𝒪₂ => (g p, p.2))
    hU (hO1.prodMk hO2) (hg.prodMk measurable_snd)
  change condEnt μ U (fun ω => (O1 ω, O2 ω)) ≤ condEnt μ U (fun ω => (g (O1 ω, O2 ω), O2 ω)) at hle
  linarith

/-! ### Fano's inequality -/

/-- Binary entropy `h₂(p) = -p log p - (1-p) log(1-p) ≤ log 2`. -/
lemma binary_entropy_le_log_two {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    -(p * Real.log p + (1 - p) * Real.log (1 - p)) ≤ Real.log 2 := by
  have hq0 : 0 < 1 - p := by linarith
  have h1 : Real.log (1 / (2 * p)) ≤ 1 / (2 * p) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (1 / (2 * (1 - p))) ≤ 1 / (2 * (1 - p)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hp_mul := mul_le_mul_of_nonneg_left h1 hp0.le
  have hq_mul := mul_le_mul_of_nonneg_left h2 hq0.le
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
    Real.log_mul (by norm_num) hp0.ne'] at hp_mul
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
    Real.log_mul (by norm_num) hq0.ne'] at hq_mul
  have hsimp1 : p * (1 / (2 * p) - 1) = 1 / 2 - p := by field_simp [hp0.ne']
  have hsimp2 : (1 - p) * (1 / (2 * (1 - p)) - 1) = 1 / 2 - (1 - p) := by
    field_simp [hq0.ne']
  linarith

/-- **Fano's inequality** for a finite variable `U` and decoder `dec : 𝒪 → ι`:
`H(U | O) ≤ P_e * ln |ι| + ln 2`, where `P_e = μ {ω | dec (O ω) ≠ U ω}`. -/
theorem fano_inequality [IsProbabilityMeasure μ] {U : Ω → ι} {O : Ω → 𝒪} {dec : 𝒪 → ι}
    (hU : Measurable U) (hO : Measurable O) (hdec : Measurable dec) :
    condEnt μ U O ≤ μ.real {ω | dec (O ω) ≠ U ω} * Real.log (Fintype.card ι) + Real.log 2 := by
  classical
  set pe := μ.real {ω | dec (O ω) ≠ U ω}
  have hpe0 : 0 ≤ pe := measureReal_nonneg
  have hpe1 : pe ≤ 1 := by
    unfold pe Measure.real
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one, ← measure_univ (μ := μ)]; exact measure_mono (Set.subset_univ _))
  have hM : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
  have hlogM : 0 ≤ Real.log (Fintype.card ι) := Real.log_nonneg hM
  -- Handle degenerate cases M = 1 or pe = 0 or pe = 1
  by_cases hM1 : Fintype.card ι = 1
  · have hle := condEnt_le_log_card (μ := μ) hU hO
    rw [hM1, Nat.cast_one, Real.log_one] at hle ⊢
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos
  have hM2 : 2 ≤ Fintype.card ι := by omega
  have hM1pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := Nat.ofNat_le_cast.mpr hM2
    linarith
  -- For any q ∈ (0, 1), define test distribution R_q(u | o) = (1-q) if u = dec o else q / (M - 1)
  have htest : ∀ q : ℝ, 0 < q → q < 1 →
      condEnt μ U O ≤
        -(1 - pe) * Real.log (1 - q) - pe * Real.log (q / ((Fintype.card ι : ℝ) - 1)) := by
    intro q hq0 hq1
    let R : ι → 𝒪 → ℝ := fun u o =>
      if u = dec o then 1 - q else q / ((Fintype.card ι : ℝ) - 1)
    have hRm : ∀ u, Measurable (R u) := fun u => by
      have hset : {o : 𝒪 | u = dec o} = dec ⁻¹' {u} := by ext o; simp [eq_comm]
      exact Measurable.ite (by rw [hset]; exact hdec (measurableSet_singleton u))
        measurable_const measurable_const
    have hR0 : ∀ u o, 0 < R u o := fun u o => by
      dsimp [R]; split_ifs
      · linarith
      · exact div_pos hq0 hM1pos
    have hR1 : ∀ o, ∑ u, R u o ≤ 1 := fun o => by
      have hsum : ∑ u : ι, R u o = 1 := by
        dsimp [R]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (dec o))]
        simp only [↓reduceIte]
        have hother : ∑ x ∈ Finset.univ.erase (dec o),
            (if x = dec o then 1 - q else q / ((Fintype.card ι : ℝ) - 1)) = q := by
          rw [Finset.sum_congr rfl fun x hx => if_neg (Finset.ne_of_mem_erase hx)]
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one,
            mul_div_cancel₀ _ hM1pos.ne']
        rw [hother]; ring
      exact hsum.le
    have hE : MeasurableSet {ω | dec (O ω) ≠ U ω} :=
      (measurableSet_eq_fun (hdec.comp hO) hU).compl
    have hlogeq : (fun ω => Real.log (R (U ω) (O ω))) =
        fun ω => {ω | dec (O ω) ≠ U ω}.indicator (fun _ => Real.log (q / ((Fintype.card ι : ℝ) - 1))) ω +
        {ω | dec (O ω) ≠ U ω}ᶜ.indicator (fun _ => Real.log (1 - q)) ω := by
      funext ω
      by_cases h : ω ∈ {ω | dec (O ω) ≠ U ω}
      · have hne : U ω ≠ dec (O ω) := fun h' => h h'.symm
        simp [R, Set.indicator_of_mem h, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h), hne]
      · have heq : U ω = dec (O ω) := by simpa [eq_comm] using h
        simp [R, h, heq]
    have hI1 : Integrable (fun ω => {ω | dec (O ω) ≠ U ω}.indicator
        (fun _ => Real.log (q / ((Fintype.card ι : ℝ) - 1))) ω) μ :=
      (integrable_const (Real.log (q / ((Fintype.card ι : ℝ) - 1)))).indicator hE
    have hI2 : Integrable (fun ω => {ω | dec (O ω) ≠ U ω}ᶜ.indicator
        (fun _ => Real.log (1 - q)) ω) μ :=
      (integrable_const (Real.log (1 - q))).indicator hE.compl
    have hRint : Integrable (fun ω => Real.log (R (U ω) (O ω))) μ := by
      rw [hlogeq]; exact hI1.add hI2
    have hint_eq : ∫ ω, Real.log (R (U ω) (O ω)) ∂μ =
        pe * Real.log (q / ((Fintype.card ι : ℝ) - 1)) + (1 - pe) * Real.log (1 - q) := by
      rw [hlogeq, integral_add hI1 hI2,
        integral_indicator_const _ hE, integral_indicator_const _ hE.compl,
        smul_eq_mul, smul_eq_mul, probReal_compl_eq_one_sub hE]
    have hgibbs := condEnt_le_of_test hU hO hRm hR0 hR1 hRint
    rw [hint_eq] at hgibbs
    linarith
  -- Choose q = pe if pe ∈ (0, 1), or let q → 0+ / q → 1-
  by_cases hpe_pos : 0 < pe
  · by_cases hpe_lt : pe < 1
    · have h1 := htest pe hpe_pos hpe_lt
      rw [Real.log_div hpe_pos.ne' hM1pos.ne'] at h1
      have hbin := binary_entropy_le_log_two hpe_pos hpe_lt
      have hlogle : Real.log ((Fintype.card ι : ℝ) - 1) ≤ Real.log (Fintype.card ι) :=
        Real.log_le_log hM1pos (by linarith)
      nlinarith
    · -- pe = 1
      have hpe_eq : pe = 1 := le_antisymm hpe1 (not_lt.mp hpe_lt)
      have hle := condEnt_le_log_card (μ := μ) hU hO
      rw [hpe_eq, one_mul]
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  · -- pe = 0
    have hpe_eq : pe = 0 := le_antisymm (not_lt.mp hpe_pos) hpe0
    have h0 : ∀ q : ℝ, 0 < q → q < 1 → condEnt μ U O ≤ -Real.log (1 - q) := by
      intro q hq0 hq1
      have := htest q hq0 hq1
      rw [hpe_eq] at this; linarith
    have hlim : Tendsto (fun q : ℝ => -Real.log (1 - q)) (𝓝[>] 0) (𝓝 0) := by
      have h10 : (1 : ℝ) - 0 ≠ 0 := by norm_num
      have hc : ContinuousAt (fun q : ℝ => -Real.log (1 - q)) 0 :=
        ((continuousAt_const.sub continuousAt_id).log h10).neg
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hle0 : condEnt μ U O ≤ 0 := ge_of_tendsto hlim (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
      exact h0 q hq.1 hq.2)
    rw [hpe_eq, zero_mul, zero_add]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- Entropy of a uniform variable on `Fin M` equals `ln M`. -/
lemma condEnt_unif_prod {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] (M : ℕ) [NeZero M] :
    condEnt ((unif (Fin M)).prod ν) (Prod.fst : Fin M × Ω' → Fin M) (fun _ => ()) =
      Real.log (M : ℝ) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  -- Show the constant 1/M is a version of the posterior
  let Q : Fin M → Unit → ℝ := fun _ _ => (M : ℝ)⁻¹
  have hQ : IsPost ((unif (Fin M)).prod ν) Prod.fst (fun _ => ()) Q := by
    refine ⟨fun _ => measurable_const, fun _ _ => inv_nonneg.mpr hMpos.le,
      fun _ => by simp [Q, mul_inv_cancel₀ hMpos.ne'], fun h hh => ?_⟩
    have hm1 : Measurable (fun p : Fin M × Ω' => h p.1 ()) :=
      (measurable_of_finite (fun u : Fin M => h u ())).comp measurable_fst
    rw [lintegral_prod (fun p : Fin M × Ω' => h p.1 ()) hm1.aemeasurable,
      lintegral_const, measure_univ, mul_one]
    simp only [unif, lintegral_smul_measure, lintegral_count, lintegral_const, measure_univ, mul_one,
      Fintype.card_fin, Q]
    rw [tsum_fintype, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [ENNReal.ofReal_inv_of_pos hMpos, ENNReal.ofReal_natCast]
  -- Compare with condEnt via Gibbs in both directions
  have hle1 : condEnt ((unif (Fin M)).prod ν) Prod.fst (fun _ => ()) ≤ Real.log (M : ℝ) := by
    simpa [Fintype.card_fin] using
      condEnt_le_log_card (μ := (unif (Fin M)).prod ν) measurable_fst measurable_const
  have hle2 : Real.log (M : ℝ) ≤ condEnt ((unif (Fin M)).prod ν) Prod.fst (fun _ => ()) := by
    have hP := isPost_post (μ := (unif (Fin M)).prod ν) (U := Prod.fst) (O := fun _ => ())
      measurable_fst measurable_const
    have hstep : ∀ ε : ℝ, 0 < ε →
        Real.log (M : ℝ) ≤ condEnt ((unif (Fin M)).prod ν) Prod.fst (fun _ => ()) +
          Real.log (1 + (M : ℝ) * ε) := by
      intro ε hε
      have hden : 0 < 1 + (M : ℝ) * ε := by positivity
      let R : Fin M → Unit → ℝ := fun u o =>
        (post ((unif (Fin M)).prod ν) Prod.fst (fun _ => ()) u o + ε) / (1 + (M : ℝ) * ε)
      have hRm : ∀ u, Measurable (R u) := fun u =>
        ((hP.meas u).add measurable_const).div_const _
      have hR0 : ∀ u o, 0 < R u o := fun u o =>
        div_pos (by linarith [hP.nonneg u o]) hden
      have hR1 : ∀ o, ∑ u, R u o ≤ 1 := fun o => by
        simp only [R, ← Finset.sum_div, Finset.sum_add_distrib, hP.sum_one, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_self hden.ne', le_refl]
      have hRint : Integrable (fun ω : Fin M × Ω' => Real.log (R ω.1 ())) ((unif (Fin M)).prod ν) := by
        refine Integrable.mono' (integrable_const (max |Real.log (ε / (1 + (M : ℝ) * ε))|
          |Real.log ((1 + ε) / (1 + (M : ℝ) * ε))|))
          ((measurable_eval_finite hRm measurable_fst measurable_const).log.aestronglyMeasurable)
          (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs]
        have hlo : ε / (1 + (M : ℝ) * ε) ≤ R ω.1 () :=
          div_le_div_of_nonneg_right (by linarith [hP.nonneg ω.1 ()]) hden.le
        have hhi : R ω.1 () ≤ (1 + ε) / (1 + (M : ℝ) * ε) :=
          div_le_div_of_nonneg_right (by linarith [hP.le_one ω.1 ()]) hden.le
        have hloglo := Real.log_le_log (div_pos hε hden) hlo
        have hloghi := Real.log_le_log (hR0 _ _) hhi
        rw [abs_le]
        exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le _) hloglo),
          le_trans hloghi (le_trans (le_abs_self _) (le_max_right _ _))⟩
      have hg := hQ.gibbs measurable_fst measurable_const hRm hR0 hR1 hRint
      have hQval : -∫ _ω : Fin M × Ω', Real.log (Q _ω.1 ()) ∂((unif (Fin M)).prod ν) =
          Real.log (M : ℝ) := by
        simp [Q, Real.log_inv]
      rw [hQval] at hg
      have hPint := hP.integrable_log measurable_fst measurable_const
      have hae : ∀ᵐ ω ∂((unif (Fin M)).prod ν),
          Real.log (post ((unif (Fin M)).prod ν) Prod.fst (fun _ => ()) ω.1 ()) -
            Real.log (1 + (M : ℝ) * ε) ≤ Real.log (R ω.1 ()) := by
        filter_upwards [hP.pos_ae measurable_fst measurable_const] with ω hpos
        dsimp [R]
        rw [Real.log_div (by linarith) hden.ne']
        have := Real.log_le_log hpos (by linarith : post ((unif (Fin M)).prod ν) Prod.fst
          (fun _ => ()) ω.1 () ≤ post ((unif (Fin M)).prod ν) Prod.fst (fun _ => ()) ω.1 () + ε)
        linarith
      have hsub : Integrable (fun ω : Fin M × Ω' =>
          Real.log (post ((unif (Fin M)).prod ν) Prod.fst (fun _ => ()) ω.1 ()) -
            Real.log (1 + (M : ℝ) * ε)) ((unif (Fin M)).prod ν) :=
        hPint.sub (integrable_const _)
      have hint : ∫ ω : Fin M × Ω',
          (Real.log (post ((unif (Fin M)).prod ν) Prod.fst (fun _ => ()) ω.1 ()) -
            Real.log (1 + (M : ℝ) * ε)) ∂((unif (Fin M)).prod ν) ≤
          ∫ ω : Fin M × Ω', Real.log (R ω.1 ()) ∂((unif (Fin M)).prod ν) :=
        integral_mono_ae hsub hRint hae
      rw [integral_sub hPint (integrable_const _), integral_const, probReal_univ, one_smul] at hint
      unfold condEnt
      linarith
    have hlim : Tendsto (fun ε : ℝ => condEnt ((unif (Fin M)).prod ν) Prod.fst (fun _ => ()) +
        Real.log (1 + (M : ℝ) * ε)) (𝓝[>] 0)
        (𝓝 (condEnt ((unif (Fin M)).prod ν) Prod.fst (fun _ => ()))) := by
      have h10 : (1 : ℝ) + (M : ℝ) * 0 ≠ 0 := by simp
      have hc : ContinuousAt (fun ε : ℝ => condEnt ((unif (Fin M)).prod ν) Prod.fst (fun _ => ()) +
          Real.log (1 + (M : ℝ) * ε)) 0 :=
        continuousAt_const.add ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).log h10)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact hstep ε hε)
  exact le_antisymm hle1 hle2

end CondEnt

/-! ### Gaussian Primitive Relay Channel Model -/

/-- A block code of length `n` with `M` messages and relay alphabet size `K` under the
per-codeword unit power constraint `|x(w)|² ≤ n`. -/
structure RelayCode (n M K : ℕ) where
  /-- Codebook `x(1), ..., x(M) ∈ ℝⁿ`. -/
  x : Fin M → V n
  /-- Per-codeword power constraint `|x(w)|² ≤ n`. -/
  hpow : ∀ w, nsq (x w) ≤ (n : ℝ)
  /-- Measurable relay map `f : ℝⁿ → Fin K`. -/
  f : V n → Fin K
  hf : Measurable f
  /-- Measurable destination decoder `dec : ℝⁿ × Fin K → Fin M`. -/
  dec : V n × Fin K → Fin M
  hdec : Measurable dec

/-- Product probability space `Fin M × V n × V n` for `(W, N, N')`. -/
noncomputable def codeLaw (n M : ℕ) [NeZero M] : Measure (Fin M × V n × V n) :=
  (unif (Fin M)).prod ((gam n 1).prod (gam n 1))

instance (n M : ℕ) [NeZero M] : IsProbabilityMeasure (codeLaw n M) := by
  unfold codeLaw; infer_instance

namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- Relay observation `Z = √S12 • X + N`. -/
noncomputable def Z (S12 : ℝ) (ω : Fin M × V n × V n) : V n :=
  Real.sqrt S12 • c.x ω.1 + ω.2.1

/-- Destination observation `Y = √S13 • X + N'`. -/
noncomputable def Y (S13 : ℝ) (ω : Fin M × V n × V n) : V n :=
  Real.sqrt S13 • c.x ω.1 + ω.2.2

/-- Relay index `J = f(Z)`. -/
noncomputable def J (S12 : ℝ) (ω : Fin M × V n × V n) : Fin K :=
  c.f (c.Z S12 ω)

@[fun_prop] lemma measurable_Z (S12 : ℝ) : Measurable (c.Z S12) := by
  unfold Z
  exact ((measurable_const (a := Real.sqrt S12)).smul
    ((measurable_of_finite c.x).comp measurable_fst)).add (measurable_fst.comp measurable_snd)

@[fun_prop] lemma measurable_Y (S13 : ℝ) : Measurable (c.Y S13) := by
  unfold Y
  exact ((measurable_const (a := Real.sqrt S13)).smul
    ((measurable_of_finite c.x).comp measurable_fst)).add (measurable_snd.comp measurable_snd)

@[fun_prop] lemma measurable_J (S12 : ℝ) : Measurable (c.J S12) :=
  c.hf.comp (c.measurable_Z S12)

/-- Average error probability `P_e^{(n)}` of the code. -/
noncomputable def perr [NeZero M] (S12 S13 : ℝ) : ℝ :=
  (codeLaw n M).real {ω | c.dec (c.Y S13 ω, c.J S12 ω) ≠ ω.1}

/-- Per-letter mutual information `i(X; Y, J) := (1/n) I(W; Y, J)` in nats. -/
noncomputable def rateMI [NeZero M] (S12 S13 : ℝ) : ℝ :=
  (1 / (n : ℝ)) * mi (codeLaw n M) Prod.fst (fun ω => (c.Y S13 ω, c.J S12 ω))

/-- Fano's inequality for a relay code:
`(1 - P_e) * (ln M / n) ≤ i(X; Y, J) + ln 2 / n`. -/
theorem fano_bound [NeZero M] (S12 S13 : ℝ) (hn : 0 < n) :
    (1 - c.perr S12 S13) * (Real.log (M : ℝ) / (n : ℝ)) ≤
      c.rateMI S12 S13 + Real.log 2 / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hFano := fano_inequality (μ := codeLaw n M) (U := Prod.fst)
    (O := fun ω => (c.Y S13 ω, c.J S12 ω)) (dec := c.dec)
    measurable_fst ((c.measurable_Y S13).prodMk (c.measurable_J S12)) c.hdec
  have hH : condEnt (codeLaw n M) Prod.fst (fun _ => ()) = Real.log (M : ℝ) :=
    condEnt_unif_prod M
  have hmi : mi (codeLaw n M) Prod.fst (fun ω => (c.Y S13 ω, c.J S12 ω)) =
      Real.log (M : ℝ) - condEnt (codeLaw n M) Prod.fst (fun ω => (c.Y S13 ω, c.J S12 ω)) := by
    unfold mi; rw [hH]
  simp only [Fintype.card_fin] at hFano
  unfold rateMI perr
  rw [hmi]
  have hmul : (1 - (codeLaw n M).real {ω | c.dec (c.Y S13 ω, c.J S12 ω) ≠ ω.1}) *
      Real.log (M : ℝ) ≤
      (Real.log (M : ℝ) - condEnt (codeLaw n M) Prod.fst (fun ω => (c.Y S13 ω, c.J S12 ω))) +
        Real.log 2 := by linarith
  have hdiv := div_le_div_of_nonneg_right hmul hn'.le
  calc (1 - (codeLaw n M).real {ω | c.dec (c.Y S13 ω, c.J S12 ω) ≠ ω.1}) *
        (Real.log (M : ℝ) / (n : ℝ))
      = (1 - (codeLaw n M).real {ω | c.dec (c.Y S13 ω, c.J S12 ω) ≠ ω.1}) *
        Real.log (M : ℝ) / (n : ℝ) := by ring
    _ ≤ ((Real.log (M : ℝ) - condEnt (codeLaw n M) Prod.fst (fun ω => (c.Y S13 ω, c.J S12 ω))) +
        Real.log 2) / (n : ℝ) := hdiv
    _ = 1 / (n : ℝ) * (Real.log (M : ℝ) -
        condEnt (codeLaw n M) Prod.fst (fun ω => (c.Y S13 ω, c.J S12 ω))) +
        Real.log 2 / (n : ℝ) := by ring

end RelayCode

/-- A rate `R` (in bits per channel use) is achievable on the Gaussian primitive relay channel
`(S12, S13, C0)` if for every `δ > 0` and all sufficiently large `n`, there is a code of length `n`
with `M ≥ 2^{nR}`, `K ≤ 2^{n C0}`, and error probability at most `δ`. -/
def Achievable (S12 S13 C0 R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    ∃ (M K : ℕ) (_ : NeZero M) (_ : NeZero K) (c : RelayCode n M K),
      (2 : ℝ) ^ ((n : ℝ) * R) ≤ (M : ℝ) ∧
      (K : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * C0) ∧
      c.perr S12 S13 ≤ δ

/-- Operational capacity `C(S12, S13, C0)` in bits per channel use. -/
noncomputable def Capacity (S12 S13 C0 : ℝ) : ℝ :=
  sSup {R : ℝ | Achievable S12 S13 C0 R}

lemma achievable_zero (S12 S13 C0 : ℝ) (hC0 : 0 ≤ C0) : Achievable S12 S13 C0 0 := by
  refine ⟨le_rfl, fun δ hδ => Filter.Eventually.of_forall fun n => ?_⟩
  refine ⟨1, 1, inferInstance, inferInstance,
    ⟨fun _ => 0, fun _ => by simp [nsq], fun _ => 0, measurable_const, fun _ => 0, measurable_const⟩,
    by simp, ?_, ?_⟩
  · have : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * C0) := Real.one_le_rpow (by norm_num) (by positivity)
    simpa using this
  · unfold RelayCode.perr
    have hempty : {ω : Fin 1 × V n × V n | (0 : Fin 1) ≠ ω.1} = ∅ := by
      ext ω; simp [Subsingleton.elim (0 : Fin 1) ω.1]
    rw [hempty, measureReal_empty]
    exact hδ.le

/-- **Fano converse reduction**: if every code with `K ≤ 2^{n C0}` satisfies
`i(X; Y, J) ≤ B` (in nats), then every achievable rate satisfies `R ≤ B / ln 2` and
`Capacity S12 S13 C0 ≤ B / ln 2`. -/
theorem capacity_le_of_rateMI_le {S12 S13 C0 B : ℝ} (hC0 : 0 ≤ C0)
    (hB : ∀ (n M K : ℕ) [NeZero M] [NeZero K] (c : RelayCode n M K),
      0 < n → (K : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * C0) → c.rateMI S12 S13 ≤ B) :
    Capacity S12 S13 C0 ≤ B / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hach : ∀ R, Achievable S12 S13 C0 R → R ≤ B / Real.log 2 := by
    intro R ⟨hR0, hR⟩
    -- For every δ ∈ (0, 1), (1 - δ) * R * ln 2 ≤ B
    have hstep : ∀ δ : ℝ, 0 < δ → δ < 1 → (1 - δ) * (R * Real.log 2) ≤ B := by
      intro δ hδ0 hδ1
      have hev : ∀ᶠ n : ℕ in atTop,
          (1 - δ) * (R * Real.log 2) ≤ B + Real.log 2 / (n : ℝ) := by
        filter_upwards [hR δ hδ0, eventually_gt_atTop 0] with n hn hn0
        obtain ⟨M, K, hM, hK, c, hMR, hKC, hpe⟩ := hn
        have hFano := c.fano_bound S12 S13 hn0
        have hrate := hB n M K c hn0 hKC
        have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
        have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
        have hlogM : (n : ℝ) * R * Real.log 2 ≤ Real.log (M : ℝ) := by
          have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hMR
          rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h1
        have hRdiv : R * Real.log 2 ≤ Real.log (M : ℝ) / (n : ℝ) := by
          rw [le_div_iff₀ hn']; linarith
        have h1 : (1 - δ) * (R * Real.log 2) ≤
            (1 - c.perr S12 S13) * (Real.log (M : ℝ) / (n : ℝ)) :=
          mul_le_mul (by linarith) hRdiv (by positivity) (by linarith [hpe])
        linarith
      have hlim : Tendsto (fun n : ℕ => B + Real.log 2 / (n : ℝ)) atTop (𝓝 B) := by
        have h0 : Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa using tendsto_const_nhds.add h0
      exact ge_of_tendsto hlim hev
    have hlim2 : Tendsto (fun δ : ℝ => (1 - δ) * (R * Real.log 2)) (𝓝[>] 0)
        (𝓝 (R * Real.log 2)) := by
      have hc : ContinuousAt (fun δ : ℝ => (1 - δ) * (R * Real.log 2)) 0 :=
        (continuousAt_const.sub continuousAt_id).mul continuousAt_const
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hmul : R * Real.log 2 ≤ B := le_of_tendsto hlim2 (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
      exact hstep δ hδ.1 hδ.2)
    rwa [le_div_iff₀ hlog2]
  exact csSup_le ⟨0, achievable_zero S12 S13 C0 hC0⟩ hach

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse


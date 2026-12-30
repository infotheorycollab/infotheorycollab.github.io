import InfoTheory.PaperProofs.StandardSimplexDecoupledSecantSupport.GeometricPolar
import InfoTheory.PaperProofs.StandardSimplexDecoupledSecantSupport.ProjectedGershgorinConcrete

/-!
# End-to-End Proofs of Proposition 2, Theorem 2, and Theorem 3

Combines the 2D polar coordinate reduction (`GeometricPolar.lean`), Theorem 1
(`decoupled_secant_angular_XY`), the radial quadratic and diagonal symmetry identities
(`IntegrabilityAndTail.lean`), the analytic `(0, 1/5]` bound
(`analytic_radial_quadratic_le_one_fifth_of_bounded`), Lemma 6(a)
(`radialDiagKernel_ge_asymptotic`), and concrete Lemma 7
(`lemma7_radial_quadratic_from_gershgorin`) to establish full end-to-end Lean 4 statements of:
1. **Proposition 2** (`proposition2_radial_quadratic_reduction`),
2. **Theorem 2** (`theorem2_analytic_le_one_fifth`),
3. **Theorem 3** (`theorem3_ssc_up_to_29_50`).
-/

namespace InfoTheory.PaperProofs.StandardSimplexDecoupledSecant

open Real Set MeasureTheory Filter
open scoped BigOperators Matrix

set_option maxHeartbeats 600000 in
/-- **Proposition 2 (`prop:radial`) — Full End-to-End Geometric Reduction:**
Combining Proposition 1 (`HeilmanTarterPlanarReduction ρ`), circular Riesz rearrangement
(`BaernsteinTaylorCircularRearrangement`), 2D polar coordinates, Theorem 1 (`decoupled_secant_angular_XY`),
and the radial quadratic + diagonal symmetry identities (`radial_quadratic_2d_le_zero`):
if `(eq:radial-goal)` holds for every balanced measurable `f : ℝ → ℝ` taking values in `[-1/3, 2/3]`,
then the balanced 3-cell Standard Simplex Conjecture holds at correlation `ρ` in every dimension `n ≥ 2`. -/
theorem proposition2_radial_quadratic_reduction
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hHT : HeilmanTarterPlanarReduction ρ)
    (hBT : BaernsteinTaylorCircularRearrangement)
    (hradial : ∀ (f : ℝ → ℝ),
      AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))) →
      (∀ x ∈ Ioi (0 : ℝ), -(1 / 3 : ℝ) ≤ f x ∧ f x ≤ 2 / 3) →
      (∫ x in Ioi (0 : ℝ), f x * exp (ρ ^ 2 * x ^ 2) * (2 * x * exp (-x ^ 2)) = 0) →
      Summable (fun k : ℕ =>
        max (tauCoeff k) 0 * ((2 * ρ) ^ k / (k.factorial : ℝ)) *
          (∫ x in Ioi (0 : ℝ), x ^ k * f x * (2 * x * exp (-x ^ 2))) ^ 2) ∧
      ∑' k : ℕ, max (tauCoeff k) 0 * ((2 * ρ) ^ k / (k.factorial : ℝ)) *
          (∫ x in Ioi (0 : ℝ), x ^ k * f x * (2 * x * exp (-x ^ 2))) ^ 2 ≤
        ∫ x in Ioi (0 : ℝ), radialDiagWeight ρ x * (f x) ^ 2 * (2 * x * exp (-x ^ 2))) :
    ∀ (n : ℕ) (hn : 2 ≤ n) (A : Fin 3 → Set (Fin n → ℝ)), IsBalancedPartition n A →
      stabRho n ρ A ≤ stabRho n ρ (standardSimplexPartition n hn) := by
  apply hHT
  intro A hA
  set d : ℝ := 1 - ρ ^ 2
  have hd : 0 < d := by dsimp only [d]; nlinarith
  set dμ : ℝ → ℝ := fun x => 2 * x * exp (-x ^ 2)
  let p : Fin 3 → ℝ → ℝ := fun i x => angularFraction ρ (A i) x
  let f : Fin 3 → ℝ → ℝ := fun i x => p i x - 1 / 3
  have h1mρ : 0 < 1 - ρ := by linarith
  have hdom_1d : IntegrableOn (fun x : ℝ => exp (ρ * x ^ 2) * dμ x) (Ioi 0) volume := by
    have heq : (fun x : ℝ => exp (ρ * x ^ 2) * dμ x) = fun x => 2 * (x * exp (-(1 - ρ) * x ^ 2)) := by
      ext x; dsimp only [dμ]
      have : exp (ρ * x ^ 2) * exp (-x ^ 2) = exp (-(1 - ρ) * x ^ 2) := by rw [← exp_add]; congr 1; ring
      linear_combination 2 * x * this
    rw [heq]; exact ((integrable_mul_exp_neg_mul_sq h1mρ).const_mul 2).integrableOn
  have harc_le : ∀ a p_val q_val : ℝ, 0 ≤ a → 0 ≤ p_val → p_val ≤ 1 → 0 ≤ q_val → q_val ≤ 1 →
      0 ≤ arcIntegral (exponentialKernel a) p_val q_val ∧
      arcIntegral (exponentialKernel a) p_val q_val ≤ exp a := by
    intro a pv qv ha hp0 hp1 hq0 hq1
    unfold arcIntegral
    have hexp_le : ∀ u v : ℝ, exponentialKernel a (u - v) ≤ exp a := fun u v => by
      unfold exponentialKernel cosineKernel
      apply exp_le_exp.mpr; nlinarith [cos_le_one (π * (u - v))]
    constructor
    · apply mul_nonneg (by norm_num)
      apply intervalIntegral.integral_nonneg (by linarith) fun u _ =>
        intervalIntegral.integral_nonneg (by linarith) fun v _ => (exp_pos _).le
    · have hinner : ∀ u : ℝ, ∫ v in (-qv)..qv, exponentialKernel a (u - v) ≤ 2 * qv * exp a := fun u => by
        have hc : Continuous (fun v : ℝ => exponentialKernel a (u - v)) := by
          unfold exponentialKernel cosineKernel; fun_prop
        calc ∫ v in (-qv)..qv, exponentialKernel a (u - v)
            ≤ ∫ _v in (-qv)..qv, exp a :=
              intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
                intervalIntegrable_const fun v _ => hexp_le u v
          _ = 2 * qv * exp a := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have houter : ∫ u in (-pv)..pv, ∫ v in (-qv)..qv, exponentialKernel a (u - v) ≤
          ∫ _u in (-pv)..pv, 2 * qv * exp a := by
        have hc_out : Continuous (fun u : ℝ => ∫ v in (-qv)..qv, exponentialKernel a (u - v)) := by
          have hcont_joint : Continuous (fun p : ℝ × ℝ => exponentialKernel a (p.1 - p.2)) := by
            unfold exponentialKernel cosineKernel; fun_prop
          exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_joint (-qv) qv
        exact intervalIntegral.integral_mono_on (by linarith) (hc_out.intervalIntegrable _ _)
          intervalIntegrable_const fun u _ => hinner u
      have heval : ∫ _u in (-pv)..pv, 2 * qv * exp a = 4 * pv * qv * exp a := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hpq1 : pv * qv ≤ 1 := by nlinarith
      nlinarith [exp_pos a]
  rw [stabRho_two_polar hρ0 hρ1 hA.meas, stabRho_two_standardSimplex hρ0 hρ1]
  apply mul_le_mul_of_nonneg_left _ hd.le
  have hBT_cell : ∀ i : Fin 3, ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ),
      ((1 / (2 * π)) * (1 / (2 * π)) *
        ∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
          (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ) *
          (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ y φ) *
          exp (2 * ρ * x * y * cos (θ - φ))) ≤
      arcIntegral (exponentialKernel (2 * ρ * x * y)) (p i x) (p i y) := by
    intro i x hx y hy
    have hx' : 0 < x := hx; have hy' : 0 < y := hy
    have hbt := hBT (2 * ρ * x * y) (by positivity)
      (angularSlice ρ (A i) x) (angularSlice ρ (A i) y)
      (angularSlice_measurable (hA.meas i) x) (angularSlice_measurable (hA.meas i) y)
      (fun _ h => h.1) (fun _ h => h.1)
    have hpx : (∫ θ in Ioo (-π) π, (angularSlice ρ (A i) x).indicator (fun _ => (1 : ℝ)) θ) / (2 * π) = p i x := by
      dsimp only [p, angularFraction]
      rw [one_div, inv_mul_eq_div]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioo fun θ hθ => angularSlice_indicator_eq ρ (A i) x θ hθ
    have hpy : (∫ φ in Ioo (-π) π, (angularSlice ρ (A i) y).indicator (fun _ => (1 : ℝ)) φ) / (2 * π) = p i y := by
      dsimp only [p, angularFraction]
      rw [one_div, inv_mul_eq_div]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioo fun φ hφ => angularSlice_indicator_eq ρ (A i) y φ hφ
    have hint_eq : ∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
          (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ) *
          (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ y φ) *
          exp (2 * ρ * x * y * cos (θ - φ)) =
        ∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
          (angularSlice ρ (A i) x).indicator (fun _ => (1 : ℝ)) θ *
          (angularSlice ρ (A i) y).indicator (fun _ => (1 : ℝ)) φ *
          exp (2 * ρ * x * y * cos (θ - φ)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
      refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
      rw [angularSlice_indicator_eq ρ (A i) x θ hθ, angularSlice_indicator_eq ρ (A i) y φ hφ]
    rw [hint_eq, ← hpx, ← hpy]; exact hbt
  have hsecant_pt : ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ),
      (∑ i : Fin 3,
        ((1 / (2 * π)) * (1 / (2 * π)) *
          ∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
            (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ) *
            (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ y φ) *
            exp (2 * ρ * x * y * cos (θ - φ)))) -
      3 * arcIntegral (exponentialKernel (2 * ρ * x * y)) (1 / 3) (1 / 3) ≤
      ∑ i : Fin 3, (crossCoefficient (2 * ρ * x * y) * f i x * f i y -
        diagCoefficient (2 * ρ * x * y) * ((f i x) ^ 2 + (f i y) ^ 2)) := by
    intro x hx y hy
    have hx' : 0 < x := hx; have hy' : 0 < y := hy
    have h1 : ∑ i : Fin 3,
        ((1 / (2 * π)) * (1 / (2 * π)) *
          ∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
            (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ) *
            (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ y φ) *
            exp (2 * ρ * x * y * cos (θ - φ))) ≤
        ∑ i : Fin 3, arcIntegral (exponentialKernel (2 * ρ * x * y)) (p i x) (p i y) :=
      Finset.sum_le_sum fun i _ => hBT_cell i x hx y hy
    have h2 := decoupled_secant_angular_XY (a := 2 * ρ * x * y) (by positivity)
      (angularFraction_mem_stdSimplex (ρ := ρ) hA x) (angularFraction_mem_stdSimplex (ρ := ρ) hA y)
    unfold arcExcess dot normSq centered at h2
    have hrew : crossCoefficient (2 * ρ * x * y) * (∑ i : Fin 3, f i x * f i y) -
        diagCoefficient (2 * ρ * x * y) * ((∑ i : Fin 3, (f i x) ^ 2) + ∑ i : Fin 3, (f i y) ^ 2) =
        ∑ i : Fin 3, (crossCoefficient (2 * ρ * x * y) * f i x * f i y -
          diagCoefficient (2 * ρ * x * y) * ((f i x) ^ 2 + (f i y) ^ 2)) := by
      simp only [Fin.sum_univ_three]; ring
    linarith
  have hf_meas : ∀ i : Fin 3, AEStronglyMeasurable (f i) (volume.restrict (Ioi (0 : ℝ))) := fun i =>
    (angularFraction_aestronglyMeasurable (hA.meas i)).sub aestronglyMeasurable_const
  have hf_range : ∀ i : Fin 3, ∀ x ∈ Ioi (0 : ℝ), -(1 / 3 : ℝ) ≤ f i x ∧ f i x ≤ 2 / 3 := fun i x _ => by
    have hp := angularFraction_mem_Icc ρ (A i) x
    dsimp only [f]; constructor <;> linarith
  have hf_bdd : ∀ i : Fin 3, ∀ x ∈ Ioi (0 : ℝ), |f i x| ≤ 1 := fun i x hx => by
    have hr := hf_range i x hx
    rw [abs_le]; constructor <;> linarith
  have hquad_i : ∀ i : Fin 3,
      (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        crossCoefficient (2 * ρ * x * y) * f i x * f i y * dμ x * dμ y) -
      (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        diagCoefficient (2 * ρ * x * y) * ((f i x) ^ 2 + (f i y) ^ 2) * dμ x * dμ y) ≤ 0 := fun i =>
    radial_quadratic_2d_le_zero hρ0 hρ1 (hf_meas i) (hf_bdd i)
      (hradial (f i) (hf_meas i) (hf_range i) (angularFraction_balance_orth hρ0 hρ1 hA i))
  set μ0 : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hdom_2d : Integrable (fun pq : ℝ × ℝ => (exp (ρ * pq.1 ^ 2) * dμ pq.1) * (exp (ρ * pq.2 ^ 2) * dμ pq.2))
      (μ0.prod μ0) := hdom_1d.mul_prod hdom_1d
  have hint_A : ∀ i : Fin 3, Integrable (fun pq : ℝ × ℝ =>
      ((1 / (2 * π)) * (1 / (2 * π)) *
        ∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
          (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.1 θ) *
          (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.2 φ) *
          exp (2 * ρ * pq.1 * pq.2 * cos (θ - φ))) * dμ pq.1 * dμ pq.2) (μ0.prod μ0) := by
    intro i
    refine hdom_2d.mono' ?_ ?_
    · have hint_θφ : StronglyMeasurable (fun pq : ℝ × ℝ =>
          ∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
            (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.1 θ) *
            (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.2 φ) *
            exp (2 * ρ * pq.1 * pq.2 * cos (θ - φ))) := by
        have h1 : StronglyMeasurable (fun pqθ : (ℝ × ℝ) × ℝ =>
            ∫ φ in Ioo (-π) π,
              (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pqθ.1.1 pqθ.2) *
              (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pqθ.1.2 φ) *
              exp (2 * ρ * pqθ.1.1 * pqθ.1.2 * cos (pqθ.2 - φ))) := by
          have hm' : Measurable (fun z : ((ℝ × ℝ) × ℝ) × ℝ =>
              (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ z.1.1.1 z.1.2) *
              (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ z.1.1.2 z.2) *
              exp (2 * ρ * z.1.1.1 * z.1.1.2 * cos (z.1.2 - z.2))) := by
            have hm1 : Measurable (fun z : ((ℝ × ℝ) × ℝ) × ℝ => rescaledPolar ρ z.1.1.1 z.1.2) := by
              refine Measurable.of_eval fun j => ?_
              unfold rescaledPolar; fin_cases j <;> fun_prop
            have hm2 : Measurable (fun z : ((ℝ × ℝ) × ℝ) × ℝ => rescaledPolar ρ z.1.1.2 z.2) := by
              refine Measurable.of_eval fun j => ?_
              unfold rescaledPolar; fin_cases j <;> fun_prop
            have hmc : Continuous (fun z : ((ℝ × ℝ) × ℝ) × ℝ =>
                exp (2 * ρ * z.1.1.1 * z.1.1.2 * cos (z.1.2 - z.2))) := by fun_prop
            have h1 : Measurable (fun x : Fin 2 → ℝ => (A i).indicator (fun _ => (1 : ℝ)) x) :=
              measurable_const.indicator (hA.meas i)
            exact ((h1.comp hm1).mul (h1.comp hm2)).mul hmc.measurable
          exact hm'.stronglyMeasurable.integral_prod_right'
        exact h1.integral_prod_right'
      have hmc : Continuous (fun pq : ℝ × ℝ => dμ pq.1 * dμ pq.2) := by dsimp only [dμ]; fun_prop
      have heq : (fun pq : ℝ × ℝ =>
          ((1 / (2 * π)) * (1 / (2 * π)) *
            ∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
              (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.1 θ) *
              (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.2 φ) *
              exp (2 * ρ * pq.1 * pq.2 * cos (θ - φ))) * dμ pq.1 * dμ pq.2) =
          fun pq => ((1 / (2 * π)) * (1 / (2 * π))) *
            ((∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
              (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.1 θ) *
              (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.2 φ) *
              exp (2 * ρ * pq.1 * pq.2 * cos (θ - φ))) * (dμ pq.1 * dμ pq.2)) := by ext pq; ring
      rw [heq]; exact ((hint_θφ.mul hmc.stronglyMeasurable).const_mul _).aestronglyMeasurable
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with pq hpq
      have hx : 0 < pq.1 := hpq.1; have hy : 0 < pq.2 := hpq.2
      have hd1 : 0 ≤ dμ pq.1 := by dsimp only [dμ]; positivity
      have hd2 : 0 ≤ dμ pq.2 := by dsimp only [dμ]; positivity
      have hnn : 0 ≤ (1 / (2 * π)) * (1 / (2 * π)) *
          ∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
            (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.1 θ) *
            (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.2 φ) *
            exp (2 * ρ * pq.1 * pq.2 * cos (θ - φ)) :=
        mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun _ _ =>
          setIntegral_nonneg measurableSet_Ioo fun _ _ =>
            mul_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
              (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) (exp_pos _).le)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hnn hd1) hd2)]
      have hle_arc := hBT_cell i pq.1 hpq.1 pq.2 hpq.2
      have hp1 := angularFraction_mem_Icc ρ (A i) pq.1
      have hp2 := angularFraction_mem_Icc ρ (A i) pq.2
      have harc := (harc_le (2 * ρ * pq.1 * pq.2) (p i pq.1) (p i pq.2) (by positivity) hp1.1 hp1.2 hp2.1 hp2.2).2
      have hexp : exp (2 * ρ * pq.1 * pq.2) ≤ exp (ρ * pq.1 ^ 2) * exp (ρ * pq.2 ^ 2) := by
        rw [← exp_add]; apply exp_le_exp.mpr; nlinarith [sq_nonneg (pq.1 - pq.2)]
      linarith [mul_le_mul_of_nonneg_right ((hle_arc.trans harc).trans hexp) (mul_nonneg hd1 hd2)]
  have hint_S : Integrable (fun pq : ℝ × ℝ =>
      (3 * arcIntegral (exponentialKernel (2 * ρ * pq.1 * pq.2)) (1 / 3) (1 / 3)) * dμ pq.1 * dμ pq.2) (μ0.prod μ0) := by
    refine (hdom_2d.const_mul 3).mono' ?_ ?_
    · have hcont : Continuous (fun pq : ℝ × ℝ =>
          3 * arcIntegral (exponentialKernel (2 * ρ * pq.1 * pq.2)) (1 / 3) (1 / 3) * dμ pq.1 * dμ pq.2) := by
        have h1 : Continuous (fun a : ℝ => arcIntegral (exponentialKernel a) (1 / 3) (1 / 3)) := by
          unfold arcIntegral
          apply continuous_const.mul
          have h2 : Continuous (fun p : ℝ × ℝ => ∫ v in (-(1 / 3 : ℝ))..(1 / 3), exponentialKernel p.1 (p.2 - v)) := by
            have h3 : Continuous (fun z : (ℝ × ℝ) × ℝ => exponentialKernel z.1.1 (z.1.2 - z.2)) := by
              unfold exponentialKernel cosineKernel; fun_prop
            exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h3 (-(1 / 3 : ℝ)) (1 / 3)
          exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 (-(1 / 3 : ℝ)) (1 / 3)
        exact ((continuous_const.mul (h1.comp (by fun_prop))).mul (by dsimp only [dμ]; fun_prop)).mul
          (by dsimp only [dμ]; fun_prop)
      exact hcont.aestronglyMeasurable
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with pq hpq
      have hx : 0 < pq.1 := hpq.1; have hy : 0 < pq.2 := hpq.2
      have hd1 : 0 ≤ dμ pq.1 := by dsimp only [dμ]; positivity
      have hd2 : 0 ≤ dμ pq.2 := by dsimp only [dμ]; positivity
      have harc := harc_le (2 * ρ * pq.1 * pq.2) (1 / 3) (1 / 3) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith [harc.1]) hd1) hd2)]
      have hexp : exp (2 * ρ * pq.1 * pq.2) ≤ exp (ρ * pq.1 ^ 2) * exp (ρ * pq.2 ^ 2) := by
        rw [← exp_add]; apply exp_le_exp.mpr; nlinarith [sq_nonneg (pq.1 - pq.2)]
      linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (harc.2.trans hexp) (by norm_num : (0 : ℝ) ≤ 3)) (mul_nonneg hd1 hd2)]
  have hint_cross : ∀ i : Fin 3, Integrable (fun pq : ℝ × ℝ =>
      crossCoefficient (2 * ρ * pq.1 * pq.2) * f i pq.1 * f i pq.2 * dμ pq.1 * dμ pq.2) (μ0.prod μ0) := by
    intro i
    refine hdom_2d.mono' ?_ ?_
    · have hcont_T : Continuous (fun a : ℝ => crossCoefficient a) := by
        unfold crossCoefficient secantCoefficient differenceCoefficient
        have h1 : Continuous (fun a : ℝ => ∫ w in (0 : ℝ)..(2 / 3), w * exponentialKernel a w) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (by unfold exponentialKernel cosineKernel; fun_prop) 0 (2 / 3)
        have h2 : Continuous (fun a : ℝ => ∫ w in (0 : ℝ)..(1 : ℝ), (1 - w) * exponentialKernel a w) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (by unfold exponentialKernel cosineKernel; fun_prop) 0 1
        fun_prop
      have hc : Continuous (fun pq : ℝ × ℝ => crossCoefficient (2 * ρ * pq.1 * pq.2) * dμ pq.1 * dμ pq.2) :=
        ((hcont_T.comp (by fun_prop)).mul (by dsimp only [dμ]; fun_prop)).mul (by dsimp only [dμ]; fun_prop)
      have heq : (fun pq : ℝ × ℝ => crossCoefficient (2 * ρ * pq.1 * pq.2) * f i pq.1 * f i pq.2 * dμ pq.1 * dμ pq.2) =
          fun pq => (crossCoefficient (2 * ρ * pq.1 * pq.2) * dμ pq.1 * dμ pq.2) * (f i pq.1 * f i pq.2) := by ext pq; ring
      rw [heq]; exact hc.aestronglyMeasurable.mul ((hf_meas i).comp_fst.mul (hf_meas i).comp_snd)
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with pq hpq
      have hx : 0 < pq.1 := hpq.1; have hy : 0 < pq.2 := hpq.2
      have hd1 : 0 ≤ dμ pq.1 := by dsimp only [dμ]; positivity
      have hd2 : 0 ≤ dμ pq.2 := by dsimp only [dμ]; positivity
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hd1, abs_of_nonneg hd2]
      have hT_le : |crossCoefficient (2 * ρ * pq.1 * pq.2)| ≤ exp (2 * ρ * pq.1 * pq.2) := by
        have hsum_c := hasSum_crossCoefficient (2 * ρ * pq.1 * pq.2)
        have hsum_e : HasSum (fun k : ℕ => (2 * ρ * pq.1 * pq.2) ^ k / (k.factorial : ℝ)) (exp (2 * ρ * pq.1 * pq.2)) := by
          rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (2 * ρ * pq.1 * pq.2)
        have hnorm_sum : Summable (fun k : ℕ => ‖tauCoeff k * ((2 * ρ * pq.1 * pq.2) ^ k / (k.factorial : ℝ))‖) := by
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum_e.summable
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * ρ * pq.1 * pq.2) ^ k / (k.factorial : ℝ))]
          have := mul_le_mul_of_nonneg_right (abs_tauCoeff_le_one k) (by positivity : 0 ≤ (2 * ρ * pq.1 * pq.2) ^ k / (k.factorial : ℝ))
          linarith
        calc |crossCoefficient (2 * ρ * pq.1 * pq.2)|
            = ‖∑' k : ℕ, tauCoeff k * ((2 * ρ * pq.1 * pq.2) ^ k / (k.factorial : ℝ))‖ := by
                rw [hsum_c.tsum_eq, Real.norm_eq_abs]
          _ ≤ ∑' k : ℕ, ‖tauCoeff k * ((2 * ρ * pq.1 * pq.2) ^ k / (k.factorial : ℝ))‖ :=
                norm_tsum_le_tsum_norm hnorm_sum
          _ ≤ ∑' k : ℕ, (2 * ρ * pq.1 * pq.2) ^ k / (k.factorial : ℝ) := by
                apply Summable.tsum_le_tsum _ hnorm_sum hsum_e.summable
                intro k
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * ρ * pq.1 * pq.2) ^ k / (k.factorial : ℝ))]
                have := mul_le_mul_of_nonneg_right (abs_tauCoeff_le_one k) (by positivity : 0 ≤ (2 * ρ * pq.1 * pq.2) ^ k / (k.factorial : ℝ))
                linarith
          _ = exp (2 * ρ * pq.1 * pq.2) := hsum_e.tsum_eq
      have hexp : exp (2 * ρ * pq.1 * pq.2) ≤ exp (ρ * pq.1 ^ 2) * exp (ρ * pq.2 ^ 2) := by
        rw [← exp_add]; apply exp_le_exp.mpr; nlinarith [sq_nonneg (pq.1 - pq.2)]
      have hff : |f i pq.1| * |f i pq.2| ≤ 1 := by
        have := mul_le_mul (hf_bdd i pq.1 hpq.1) (hf_bdd i pq.2 hpq.2) (abs_nonneg _) zero_le_one; linarith
      have h1 := mul_le_mul (hT_le.trans hexp) hff (by positivity) (by positivity)
      linarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg hd1 hd2)]
  have hint_diag : ∀ i : Fin 3, Integrable (fun pq : ℝ × ℝ =>
      diagCoefficient (2 * ρ * pq.1 * pq.2) * ((f i pq.1) ^ 2 + (f i pq.2) ^ 2) * dμ pq.1 * dμ pq.2) (μ0.prod μ0) := by
    intro i
    refine (hdom_2d.const_mul 2).mono' ?_ ?_
    · have hcont_W : Continuous (fun pq : ℝ × ℝ => diagCoefficient (2 * ρ * pq.1 * pq.2) * dμ pq.1 * dμ pq.2) := by
        have h1 : Continuous diagCoefficient :=
          continuous_iff_continuousAt.mpr fun a => (hasDerivAt_diagCoefficient a).continuousAt
        exact ((h1.comp (by fun_prop)).mul (by dsimp only [dμ]; fun_prop)).mul (by dsimp only [dμ]; fun_prop)
      have heq : (fun pq : ℝ × ℝ => diagCoefficient (2 * ρ * pq.1 * pq.2) * ((f i pq.1) ^ 2 + (f i pq.2) ^ 2) * dμ pq.1 * dμ pq.2) =
          fun pq => (diagCoefficient (2 * ρ * pq.1 * pq.2) * dμ pq.1 * dμ pq.2) * ((f i pq.1) ^ 2 + (f i pq.2) ^ 2) := by ext pq; ring
      rw [heq]; exact hcont_W.aestronglyMeasurable.mul (((hf_meas i).comp_fst.pow 2).add ((hf_meas i).comp_snd.pow 2))
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with pq hpq
      have hx : 0 < pq.1 := hpq.1; have hy : 0 < pq.2 := hpq.2
      have hd1 : 0 ≤ dμ pq.1 := by dsimp only [dμ]; positivity
      have hd2 : 0 ≤ dμ pq.2 := by dsimp only [dμ]; positivity
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (f i pq.1) ^ 2 + (f i pq.2) ^ 2),
        abs_of_nonneg hd1, abs_of_nonneg hd2]
      have hW := abs_diagCoefficient_le (2 * ρ * pq.1 * pq.2)
      rw [abs_of_nonneg (show 0 ≤ 2 * ρ * pq.1 * pq.2 by positivity)] at hW
      have hexp : exp (2 * ρ * pq.1 * pq.2) ≤ exp (ρ * pq.1 ^ 2) * exp (ρ * pq.2 ^ 2) := by
        rw [← exp_add]; apply exp_le_exp.mpr; nlinarith [sq_nonneg (pq.1 - pq.2)]
      have hsq1 : (f i pq.1) ^ 2 ≤ 1 := by
        rw [← sq_abs (f i pq.1)]; exact (pow_le_pow_left₀ (abs_nonneg _) (hf_bdd i pq.1 hpq.1) 2).trans (by norm_num)
      have hsq2 : (f i pq.2) ^ 2 ≤ 1 := by
        rw [← sq_abs (f i pq.2)]; exact (pow_le_pow_left₀ (abs_nonneg _) (hf_bdd i pq.2 hpq.2) 2).trans (by norm_num)
      have h1 := mul_le_mul (hW.trans hexp) (by linarith : (f i pq.1) ^ 2 + (f i pq.2) ^ 2 ≤ 2) (by positivity) (by positivity)
      linarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg hd1 hd2)]
  have hLHS_eq : (∑ i : Fin 3, ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        ((1 / (2 * π)) * (1 / (2 * π)) *
          ∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
            (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ) *
            (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ y φ) *
            exp (2 * ρ * x * y * cos (θ - φ))) * dμ x * dμ y) -
      (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        (3 * arcIntegral (exponentialKernel (2 * ρ * x * y)) (1 / 3) (1 / 3)) * dμ x * dμ y) =
      ∫ pq, ((∑ i : Fin 3,
        ((1 / (2 * π)) * (1 / (2 * π)) *
          ∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
            (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.1 θ) *
            (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.2 φ) *
            exp (2 * ρ * pq.1 * pq.2 * cos (θ - φ)))) -
        3 * arcIntegral (exponentialKernel (2 * ρ * pq.1 * pq.2)) (1 / 3) (1 / 3)) * dμ pq.1 * dμ pq.2 ∂(μ0.prod μ0) := by
    have hA_prod : ∀ i : Fin 3,
        ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
          ((1 / (2 * π)) * (1 / (2 * π)) *
            ∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
              (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ) *
              (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ y φ) *
              exp (2 * ρ * x * y * cos (θ - φ))) * dμ x * dμ y =
        ∫ pq, ((1 / (2 * π)) * (1 / (2 * π)) *
            ∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
              (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.1 θ) *
              (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.2 φ) *
              exp (2 * ρ * pq.1 * pq.2 * cos (θ - φ))) * dμ pq.1 * dμ pq.2 ∂(μ0.prod μ0) := fun i =>
      (MeasureTheory.integral_prod _ (hint_A i)).symm
    have hS_prod : ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
          (3 * arcIntegral (exponentialKernel (2 * ρ * x * y)) (1 / 3) (1 / 3)) * dμ x * dμ y =
        ∫ pq, (3 * arcIntegral (exponentialKernel (2 * ρ * pq.1 * pq.2)) (1 / 3) (1 / 3)) * dμ pq.1 * dμ pq.2 ∂(μ0.prod μ0) :=
      (MeasureTheory.integral_prod _ hint_S).symm
    simp_rw [hA_prod, hS_prod, Fin.sum_univ_three]
    have hA01 : Integrable (fun pq : ℝ × ℝ =>
        ((1 / (2 * π)) * (1 / (2 * π)) *
          ∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
            (A 0).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.1 θ) *
            (A 0).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.2 φ) *
            exp (2 * ρ * pq.1 * pq.2 * cos (θ - φ))) * dμ pq.1 * dμ pq.2 +
        ((1 / (2 * π)) * (1 / (2 * π)) *
          ∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
            (A 1).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.1 θ) *
            (A 1).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.2 φ) *
            exp (2 * ρ * pq.1 * pq.2 * cos (θ - φ))) * dμ pq.1 * dμ pq.2) (μ0.prod μ0) :=
      (hint_A 0).add (hint_A 1)
    have hA012 : Integrable (fun pq : ℝ × ℝ =>
        (((1 / (2 * π)) * (1 / (2 * π)) *
          ∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
            (A 0).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.1 θ) *
            (A 0).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.2 φ) *
            exp (2 * ρ * pq.1 * pq.2 * cos (θ - φ))) * dμ pq.1 * dμ pq.2 +
        ((1 / (2 * π)) * (1 / (2 * π)) *
          ∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
            (A 1).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.1 θ) *
            (A 1).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.2 φ) *
            exp (2 * ρ * pq.1 * pq.2 * cos (θ - φ))) * dμ pq.1 * dμ pq.2) +
        ((1 / (2 * π)) * (1 / (2 * π)) *
          ∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
            (A 2).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.1 θ) *
            (A 2).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.2 φ) *
            exp (2 * ρ * pq.1 * pq.2 * cos (θ - φ))) * dμ pq.1 * dμ pq.2) (μ0.prod μ0) :=
      hA01.add (hint_A 2)
    rw [← integral_add (hint_A 0) (hint_A 1), ← integral_add hA01 (hint_A 2), ← integral_sub hA012 hint_S]
    congr 1; ext pq; ring
  have hRHS_eq : ∑ i : Fin 3,
      ((∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
          crossCoefficient (2 * ρ * x * y) * f i x * f i y * dμ x * dμ y) -
       (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
          diagCoefficient (2 * ρ * x * y) * ((f i x) ^ 2 + (f i y) ^ 2) * dμ x * dμ y)) =
      ∫ pq, (∑ i : Fin 3, (crossCoefficient (2 * ρ * pq.1 * pq.2) * f i pq.1 * f i pq.2 -
        diagCoefficient (2 * ρ * pq.1 * pq.2) * ((f i pq.1) ^ 2 + (f i pq.2) ^ 2))) * dμ pq.1 * dμ pq.2 ∂(μ0.prod μ0) := by
    have hdiff_i : ∀ i : Fin 3,
        (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
            crossCoefficient (2 * ρ * x * y) * f i x * f i y * dμ x * dμ y) -
        (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
            diagCoefficient (2 * ρ * x * y) * ((f i x) ^ 2 + (f i y) ^ 2) * dμ x * dμ y) =
        ∫ pq, (crossCoefficient (2 * ρ * pq.1 * pq.2) * f i pq.1 * f i pq.2 -
          diagCoefficient (2 * ρ * pq.1 * pq.2) * ((f i pq.1) ^ 2 + (f i pq.2) ^ 2)) * dμ pq.1 * dμ pq.2 ∂(μ0.prod μ0) := by
      intro i
      rw [← MeasureTheory.integral_prod _ (hint_cross i), ← MeasureTheory.integral_prod _ (hint_diag i),
        ← integral_sub (hint_cross i) (hint_diag i)]
      congr 1; ext pq; ring
    simp_rw [hdiff_i, Fin.sum_univ_three]
    have hsub_i : ∀ i : Fin 3, Integrable (fun pq : ℝ × ℝ =>
        (crossCoefficient (2 * ρ * pq.1 * pq.2) * f i pq.1 * f i pq.2 -
          diagCoefficient (2 * ρ * pq.1 * pq.2) * ((f i pq.1) ^ 2 + (f i pq.2) ^ 2)) * dμ pq.1 * dμ pq.2) (μ0.prod μ0) := fun i => by
      have heq : (fun pq : ℝ × ℝ =>
          (crossCoefficient (2 * ρ * pq.1 * pq.2) * f i pq.1 * f i pq.2 -
            diagCoefficient (2 * ρ * pq.1 * pq.2) * ((f i pq.1) ^ 2 + (f i pq.2) ^ 2)) * dμ pq.1 * dμ pq.2) =
          fun pq => crossCoefficient (2 * ρ * pq.1 * pq.2) * f i pq.1 * f i pq.2 * dμ pq.1 * dμ pq.2 -
            diagCoefficient (2 * ρ * pq.1 * pq.2) * ((f i pq.1) ^ 2 + (f i pq.2) ^ 2) * dμ pq.1 * dμ pq.2 := by ext pq; ring
      rw [heq]; exact (hint_cross i).sub (hint_diag i)
    have hsub01 : Integrable (fun pq : ℝ × ℝ =>
        (crossCoefficient (2 * ρ * pq.1 * pq.2) * f 0 pq.1 * f 0 pq.2 -
          diagCoefficient (2 * ρ * pq.1 * pq.2) * ((f 0 pq.1) ^ 2 + (f 0 pq.2) ^ 2)) * dμ pq.1 * dμ pq.2 +
        (crossCoefficient (2 * ρ * pq.1 * pq.2) * f 1 pq.1 * f 1 pq.2 -
          diagCoefficient (2 * ρ * pq.1 * pq.2) * ((f 1 pq.1) ^ 2 + (f 1 pq.2) ^ 2)) * dμ pq.1 * dμ pq.2) (μ0.prod μ0) :=
      (hsub_i 0).add (hsub_i 1)
    rw [← integral_add (hsub_i 0) (hsub_i 1), ← integral_add hsub01 (hsub_i 2)]
    congr 1; ext pq; ring
  have hmono_2d : (∑ i : Fin 3, ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        ((1 / (2 * π)) * (1 / (2 * π)) *
          ∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
            (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ) *
            (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ y φ) *
            exp (2 * ρ * x * y * cos (θ - φ))) * dμ x * dμ y) -
      (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        (3 * arcIntegral (exponentialKernel (2 * ρ * x * y)) (1 / 3) (1 / 3)) * dμ x * dμ y) ≤
      ∑ i : Fin 3,
        ((∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
            crossCoefficient (2 * ρ * x * y) * f i x * f i y * dμ x * dμ y) -
         (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
            diagCoefficient (2 * ρ * x * y) * ((f i x) ^ 2 + (f i y) ^ 2) * dμ x * dμ y)) := by
    rw [hLHS_eq, hRHS_eq]
    have hL_int : Integrable (fun pq : ℝ × ℝ =>
        ((∑ i : Fin 3,
          ((1 / (2 * π)) * (1 / (2 * π)) *
            ∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
              (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.1 θ) *
              (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.2 φ) *
              exp (2 * ρ * pq.1 * pq.2 * cos (θ - φ)))) -
          3 * arcIntegral (exponentialKernel (2 * ρ * pq.1 * pq.2)) (1 / 3) (1 / 3)) * dμ pq.1 * dμ pq.2) (μ0.prod μ0) := by
      have heq : (fun pq : ℝ × ℝ =>
          ((∑ i : Fin 3,
            ((1 / (2 * π)) * (1 / (2 * π)) *
              ∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
                (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.1 θ) *
                (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.2 φ) *
                exp (2 * ρ * pq.1 * pq.2 * cos (θ - φ)))) -
            3 * arcIntegral (exponentialKernel (2 * ρ * pq.1 * pq.2)) (1 / 3) (1 / 3)) * dμ pq.1 * dμ pq.2) =
          fun pq => (((((1 / (2 * π)) * (1 / (2 * π)) *
            ∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
              (A 0).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.1 θ) *
              (A 0).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.2 φ) *
              exp (2 * ρ * pq.1 * pq.2 * cos (θ - φ))) * dμ pq.1 * dμ pq.2) +
            (((1 / (2 * π)) * (1 / (2 * π)) *
            ∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
              (A 1).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.1 θ) *
              (A 1).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.2 φ) *
              exp (2 * ρ * pq.1 * pq.2 * cos (θ - φ))) * dμ pq.1 * dμ pq.2)) +
            (((1 / (2 * π)) * (1 / (2 * π)) *
            ∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
              (A 2).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.1 θ) *
              (A 2).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.2 φ) *
              exp (2 * ρ * pq.1 * pq.2 * cos (θ - φ))) * dμ pq.1 * dμ pq.2)) -
            (3 * arcIntegral (exponentialKernel (2 * ρ * pq.1 * pq.2)) (1 / 3) (1 / 3)) * dμ pq.1 * dμ pq.2 := by
        ext pq; simp only [Fin.sum_univ_three]; ring
      rw [heq]; exact (((hint_A 0).add (hint_A 1)).add (hint_A 2)).sub hint_S
    have hR_int : Integrable (fun pq : ℝ × ℝ =>
        (∑ i : Fin 3, (crossCoefficient (2 * ρ * pq.1 * pq.2) * f i pq.1 * f i pq.2 -
          diagCoefficient (2 * ρ * pq.1 * pq.2) * ((f i pq.1) ^ 2 + (f i pq.2) ^ 2))) * dμ pq.1 * dμ pq.2) (μ0.prod μ0) := by
      have heq : (fun pq : ℝ × ℝ =>
          (∑ i : Fin 3, (crossCoefficient (2 * ρ * pq.1 * pq.2) * f i pq.1 * f i pq.2 -
            diagCoefficient (2 * ρ * pq.1 * pq.2) * ((f i pq.1) ^ 2 + (f i pq.2) ^ 2))) * dμ pq.1 * dμ pq.2) =
          fun pq =>
            ((crossCoefficient (2 * ρ * pq.1 * pq.2) * f 0 pq.1 * f 0 pq.2 * dμ pq.1 * dμ pq.2 -
              diagCoefficient (2 * ρ * pq.1 * pq.2) * ((f 0 pq.1) ^ 2 + (f 0 pq.2) ^ 2) * dμ pq.1 * dμ pq.2) +
             (crossCoefficient (2 * ρ * pq.1 * pq.2) * f 1 pq.1 * f 1 pq.2 * dμ pq.1 * dμ pq.2 -
              diagCoefficient (2 * ρ * pq.1 * pq.2) * ((f 1 pq.1) ^ 2 + (f 1 pq.2) ^ 2) * dμ pq.1 * dμ pq.2)) +
             (crossCoefficient (2 * ρ * pq.1 * pq.2) * f 2 pq.1 * f 2 pq.2 * dμ pq.1 * dμ pq.2 -
              diagCoefficient (2 * ρ * pq.1 * pq.2) * ((f 2 pq.1) ^ 2 + (f 2 pq.2) ^ 2) * dμ pq.1 * dμ pq.2) := by
        ext pq; simp only [Fin.sum_univ_three]; ring
      rw [heq]; exact (((hint_cross 0).sub (hint_diag 0)).add ((hint_cross 1).sub (hint_diag 1))).add
        ((hint_cross 2).sub (hint_diag 2))
    apply integral_mono_ae hL_int hR_int
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with pq hpq
    have hx : 0 < pq.1 := hpq.1; have hy : 0 < pq.2 := hpq.2
    have hd1 : 0 ≤ dμ pq.1 := by dsimp only [dμ]; positivity
    have hd2 : 0 ≤ dμ pq.2 := by dsimp only [dμ]; positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hsecant_pt pq.1 hpq.1 pq.2 hpq.2) hd1) hd2
  have hsum_nonpos : ∑ i : Fin 3,
      ((∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
          crossCoefficient (2 * ρ * x * y) * f i x * f i y * dμ x * dμ y) -
       (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
          diagCoefficient (2 * ρ * x * y) * ((f i x) ^ 2 + (f i y) ^ 2) * dμ x * dμ y)) ≤ 0 :=
    Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hquad_i i
  linarith

/-- **Theorem 2 (`thm:hand`) — Purely Analytic Proof on `(0, 1/5]` (Full End-to-End Statement):**
For `q = 3`, every dimension `n ≥ 2`, and every `ρ ∈ (0, 1/5]`, every balanced measurable
3-partition of `(ℝ^n, γ_n)` satisfies `Stab_ρ(A_1, A_2, A_3) ≤ Stab_ρ(S_1, S_2, S_3)`
(purely analytic, zero numerical certificate, conditional only on the cited Proposition 1 and
Baernstein–Taylor circular rearrangement). -/
theorem theorem2_analytic_le_one_fifth
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 5)
    (hHT : HeilmanTarterPlanarReduction ρ)
    (hBT : BaernsteinTaylorCircularRearrangement) :
    ∀ (n : ℕ) (hn : 2 ≤ n) (A : Fin 3 → Set (Fin n → ℝ)), IsBalancedPartition n A →
      stabRho n ρ A ≤ stabRho n ρ (standardSimplexPartition n hn) :=
  proposition2_radial_quadratic_reduction hρ0 (by linarith) hHT hBT fun f hf_meas hf_range hf_orth =>
    analytic_radial_quadratic_le_one_fifth_of_bounded hρ0 hρ1 hf_meas
      (M := 1) (fun x hx => by rw [abs_le]; constructor <;> linarith [hf_range x hx]) hf_orth

/-- Finite Lemma 7 exact-integer congruence Gershgorin certificate data on an interval `[ρ_l, ρ_u] ⊆ [ρ_L, ρ_U]`
for a correlation `ρ ∈ [ρ_l, ρ_u]` (matching the exact outputs verified by `certify_simplex_058.py`). -/
structure CertifiedSubinterval058 (ρ : ℝ) where
  ρ_L : ℝ
  ρ_l : ℝ
  ρ_u : ℝ
  ρ_U : ℝ
  hρL0 : 0 < ρ_L
  hρLl : ρ_L ≤ ρ_l
  hρl : ρ_l ≤ ρ
  hρu : ρ ≤ ρ_u
  hρuU : ρ_u ≤ ρ_U
  hρU1 : ρ_U < 1
  N : ℕ
  m : ℕ
  tau_N_hi : ℝ
  hN_even : Even N
  hN2 : 2 ≤ N
  hratio : 2 / (ρ_L * (N + 1 : ℝ)) < 1
  htau_hi : tauCoeff N ≤ tau_N_hi
  idx : Fin m → Fin N
  hidx_inj : Function.Injective idx
  hidx_cover : ∀ k : Fin N, 0 < tauCoeff k.1 → ∃ a : Fin m, idx a = k
  S : Fin m → ℝ
  hS_bound : ∀ a : Fin m,
    max (tauCoeff (idx a).1) 0 * ((2 * ρ_u) ^ (idx a).1 / ((idx a).1.factorial : ℝ)) ≤ (S a) ^ 2
  ν : Measure ℝ
  hB_pos : 0 < ∫ x, (exp (ρ ^ 2 * x ^ 2)) ^ 2 ∂ν
  hφφ_int : ∀ a b : Fin m, Integrable (fun x => x ^ (idx a).1 * x ^ (idx b).1) ν
  hφh_int : ∀ a : Fin m, Integrable (fun x => x ^ (idx a).1 * exp (ρ ^ 2 * x ^ 2)) ν
  hhh_int : Integrable (fun x => (exp (ρ ^ 2 * x ^ 2)) ^ 2) ν
  hdom : ∀ (c : Fin m → ℝ) (γ : ℝ),
    let g : ℝ → ℝ := fun x => (∑ a : Fin m, c a * S a * x ^ (idx a).1) - γ * exp (ρ ^ 2 * x ^ 2)
    IntegrableOn (fun x => (g x) ^ 2 / radialDiagWeight ρ x * (2 * x * exp (-x ^ 2))) (Ioi 0) volume ∧
    ∫ x in Ioi (0 : ℝ), (g x) ^ 2 / radialDiagWeight ρ x * (2 * x * exp (-x ^ 2)) ≤
      ∫ x, (g x) ^ 2 ∂ν
  G_mid : Matrix (Fin m) (Fin m) ℝ
  G_rad : Matrix (Fin m) (Fin m) ℝ
  hEnc :
    let B := ∫ x, (exp (ρ ^ 2 * x ^ 2)) ^ 2 ∂ν
    let A : Fin m → ℝ := fun a => ∫ x, x ^ (idx a).1 * exp (ρ ^ 2 * x ^ 2) ∂ν
    let G : Matrix (Fin m) (Fin m) ℝ := fun a b =>
      (∫ x, x ^ (idx a).1 * x ^ (idx b).1 ∂ν) - A a * A b / B
    let SGS : Matrix (Fin m) (Fin m) ℝ := fun a b => S a * G a b * S b
    ∀ a b : Fin m, |SGS a b - G_mid a b| ≤ G_rad a b
  hlam_pos : 0 < 1 - epsTail ρ_L ρ_U N tau_N_hi - (1 / 100000 : ℝ)
  P : Matrix (Fin m) (Fin m) ℤ
  hGersh :
    let lam : ℝ := 1 - epsTail ρ_L ρ_U N tau_N_hi - (1 / 100000 : ℝ)
    let P_R : Matrix (Fin m) (Fin m) ℝ := P.map Int.cast
    let W : Matrix (Fin m) (Fin m) ℝ := P_Rᵀ * (lam • (1 : Matrix (Fin m) (Fin m) ℝ) - G_mid) * P_R
    ∀ r : Fin m,
      0 < W r r - ∑ c ∈ Finset.univ.erase r, |W r c| -
        ∑ c : Fin m, ((matAbs P_R)ᵀ * G_rad * matAbs P_R) r c

/-- Exact-integer numerical certificate input verified by `certify_simplex_058.py`:
1. Lemma 6(b): `(1/2) e^{z²} ≤ D_tilde(z)` on `[1, 3]` (400 subintervals; `z ≥ 3` is proved
   analytically in Lean by `radialDiagKernel_ge_asymptotic`),
2. Lemma 7 exact-integer Gershgorin certificate covering every `ρ ∈ [1/5, 29/50]` (89 subintervals). -/
structure NumericCertificate058 where
  hD_mid : ∀ z : ℝ, 1 ≤ z → z ≤ 3 → (1 / 2 : ℝ) * exp (z ^ 2) ≤ radialDiagKernel z
  hcover : ∀ ρ : ℝ, 1 / 5 < ρ → ρ ≤ 29 / 50 → Nonempty (CertifiedSubinterval058 ρ)

/-- **Theorem 3 (`thm:main058`) — Balanced Three-Cell Standard Simplex Conjecture up to `29/50`:**
For `q = 3`, every dimension `n ≥ 2`, and every correlation `ρ ∈ (0, 29/50]`, every balanced
measurable 3-partition of `(ℝ^n, γ_n)` satisfies `Stab_ρ(A_1, A_2, A_3) ≤ Stab_ρ(S_1, S_2, S_3)`.
Combines the purely analytic Theorem 2 on `(0, 1/5]` with Lemma 6(a) (`radialDiagKernel_ge_asymptotic`),
concrete Lemma 7 (`lemma7_radial_quadratic_from_gershgorin`), and Proposition 2
(`proposition2_radial_quadratic_reduction`) on `[1/5, 29/50]`. -/
theorem theorem3_ssc_up_to_29_50
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ58 : ρ ≤ 29 / 50)
    (hHT : HeilmanTarterPlanarReduction ρ)
    (hBT : BaernsteinTaylorCircularRearrangement)
    (hCert : NumericCertificate058) :
    ∀ (n : ℕ) (hn : 2 ≤ n) (A : Fin 3 → Set (Fin n → ℝ)), IsBalancedPartition n A →
      stabRho n ρ A ≤ stabRho n ρ (standardSimplexPartition n hn) := by
  rcases le_or_gt ρ (1 / 5) with hle | hgt
  · exact theorem2_analytic_le_one_fifth hρ0 hle hHT hBT
  · have hD_exp : ∀ z : ℝ, 1 ≤ z → (1 / 2 : ℝ) * exp (z ^ 2) ≤ radialDiagKernel z := by
      intro z hz
      rcases le_or_gt z 3 with hz3 | hz3
      · exact hCert.hD_mid z hz hz3
      · exact (mul_le_mul_of_nonneg_right (by norm_num : (1 / 2 : ℝ) ≤ 4 / 5) (exp_pos _).le).trans
          (radialDiagKernel_ge_asymptotic hz3.le)
    obtain ⟨cert⟩ := hCert.hcover ρ hgt hρ58
    refine proposition2_radial_quadratic_reduction hρ0 (by linarith) hHT hBT
      fun f hf_meas hf_range hf_orth => ?_
    have hf_bdd : ∀ x ∈ Ioi (0 : ℝ), |f x| ≤ 1 := fun x hx => by
      rw [abs_le]; constructor <;> linarith [hf_range x hx]
    have hDf2_int := integrableOn_radialDiagWeight_mul_sq hρ0 (by linarith) hf_meas hf_bdd
    have hhf_int : IntegrableOn (fun x => f x * exp (ρ ^ 2 * x ^ 2) * (2 * x * exp (-x ^ 2))) (Ioi 0) volume := by
      have h1mr : 0 < 1 - ρ ^ 2 := by nlinarith
      have hdom : IntegrableOn (fun x : ℝ => 2 * (x * exp (-(1 - ρ ^ 2) * x ^ 2))) (Ioi 0) volume :=
        ((integrable_mul_exp_neg_mul_sq h1mr).const_mul 2).integrableOn
      refine hdom.mono' ?_ ?_
      · exact ((hf_meas.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).aestronglyMeasurable).mul
          ((continuous_const.mul continuous_id).mul
            (Real.continuous_exp.comp (continuous_id.pow 2).neg)).aestronglyMeasurable)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx' : 0 < x := hx
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg (by positivity : 0 ≤ 2 * x * exp (-x ^ 2))]
        have hexp : exp (ρ ^ 2 * x ^ 2) * exp (-x ^ 2) = exp (-(1 - ρ ^ 2) * x ^ 2) := by
          rw [← exp_add]; congr 1; ring
        calc |f x| * exp (ρ ^ 2 * x ^ 2) * (2 * x * exp (-x ^ 2))
            = |f x| * (2 * (x * (exp (ρ ^ 2 * x ^ 2) * exp (-x ^ 2)))) := by ring
          _ = |f x| * (2 * (x * exp (-(1 - ρ ^ 2) * x ^ 2))) := by rw [hexp]
          _ ≤ 1 * (2 * (x * exp (-(1 - ρ ^ 2) * x ^ 2))) :=
              mul_le_mul_of_nonneg_right (hf_bdd x hx) (by positivity)
          _ = 2 * (x * exp (-(1 - ρ ^ 2) * x ^ 2)) := one_mul _
    exact lemma7_radial_quadratic_from_gershgorin
      cert.hρL0 cert.hρLl cert.hρl cert.hρu cert.hρuU cert.hρU1
      cert.hN_even cert.hN2 cert.hratio cert.htau_hi hD_exp
      cert.idx cert.hidx_inj cert.hidx_cover cert.S cert.hS_bound
      cert.ν cert.hB_pos cert.hφφ_int cert.hφh_int cert.hhh_int cert.hdom
      cert.G_mid cert.G_rad cert.hEnc cert.hlam_pos cert.P cert.hGersh
      hf_meas hDf2_int hhf_int hf_orth

end InfoTheory.PaperProofs.StandardSimplexDecoupledSecant

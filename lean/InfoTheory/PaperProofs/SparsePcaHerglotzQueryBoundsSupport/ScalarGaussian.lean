import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.PolynomialOrbit
import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.GaussianRotation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.MvPolynomial

/-! Theorem 1(1): the scalar Herglotz relative-derivative inequality for Gaussian inputs. -/

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Interval

namespace InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

noncomputable section

/-- The directional derivative `∇f(z) · y` of a real polynomial. -/
def dirDeriv {d : ℕ} (f : MvPolynomial (Fin d) ℝ) (z y : Fin d → ℝ) : ℝ :=
  ∑ i, MvPolynomial.eval z (MvPolynomial.pderiv i f) * y i

theorem continuous_eval_poly {d : ℕ} (f : MvPolynomial (Fin d) ℝ) :
    Continuous fun z : Fin d → ℝ => MvPolynomial.eval z f :=
  MvPolynomial.continuous_eval f

/-- Chain rule along the circular orbit `θ ↦ x cos θ + y sin θ`. -/
theorem hasDerivAt_polynomialOrbit {d : ℕ} (f : MvPolynomial (Fin d) ℝ) (x y : Fin d → ℝ)
    (θ : ℝ) :
    HasDerivAt (polynomialOrbit f x y)
      (dirDeriv f (fun i => x i * Real.cos θ + y i * Real.sin θ)
        (fun i => -(x i * Real.sin θ) + y i * Real.cos θ)) θ := by
  classical
  unfold polynomialOrbit dirDeriv
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, zero_mul,
      Finset.sum_const_zero]
    exact hasDerivAt_const θ a
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p n hp =>
    have hc : HasDerivAt (fun t => x n * Real.cos t + y n * Real.sin t)
        (-(x n * Real.sin θ) + y n * Real.cos θ) θ := by
      have := ((Real.hasDerivAt_cos θ).const_mul (x n)).add ((Real.hasDerivAt_sin θ).const_mul (y n))
      convert this using 1; ring
    have hm := hp.mul hc
    set γ : Fin d → ℝ := fun i => x i * Real.cos θ + y i * Real.sin θ with hγ
    set γ' : Fin d → ℝ := fun i => -(x i * Real.sin θ) + y i * Real.cos θ with hγ'
    have hterm : ∀ i, MvPolynomial.eval γ (MvPolynomial.pderiv i (p * MvPolynomial.X n)) * γ' i =
        MvPolynomial.eval γ p * (if n = i then γ' i else 0) +
          (MvPolynomial.eval γ (MvPolynomial.pderiv i p) * γ' i) * γ n := by
      intro i
      rw [Derivation.leibniz, MvPolynomial.pderiv_X]
      by_cases h : n = i
      · subst h; simp; ring
      · simp [Pi.single_apply, h]; ring
    have key : ∑ i, MvPolynomial.eval γ (MvPolynomial.pderiv i (p * MvPolynomial.X n)) * γ' i =
        (∑ i, MvPolynomial.eval γ (MvPolynomial.pderiv i p) * γ' i) * γ n +
          MvPolynomial.eval γ p * γ' n := by
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, Finset.sum_mul, add_comm]
      congr 1
      rw [← Finset.mul_sum, Finset.sum_ite_eq]
      simp
    rw [key]
    simp only [map_mul, MvPolynomial.eval_X]
    exact hm

theorem deriv_polynomialOrbit {d : ℕ} (f : MvPolynomial (Fin d) ℝ) (x y : Fin d → ℝ) (θ : ℝ) :
    deriv (polynomialOrbit f x y) θ =
      dirDeriv f (fun i => x i * Real.cos θ + y i * Real.sin θ)
        (fun i => -(x i * Real.sin θ) + y i * Real.cos θ) :=
  (hasDerivAt_polynomialOrbit f x y θ).deriv

/-- The event `|∇f(Z)·Y| > u |f(Z)|` of Theorem 1(1). -/
def scalarTailEvent {d : ℕ} (f : MvPolynomial (Fin d) ℝ) (u : ℝ) :
    Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
  {p | |dirDeriv f p.1 p.2| > u * |MvPolynomial.eval p.1 f|}

theorem measurableSet_scalarTailEvent {d : ℕ} (f : MvPolynomial (Fin d) ℝ) (u : ℝ) :
    MeasurableSet (scalarTailEvent f u) := by
  have hc1 : Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) => u * |MvPolynomial.eval p.1 f| :=
    continuous_const.mul (continuous_abs.comp ((continuous_eval_poly f).comp continuous_fst))
  have hc2 : Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) => |dirDeriv f p.1 p.2| := by
    unfold dirDeriv
    exact continuous_abs.comp (continuous_finsetSum _ fun i _ =>
      ((continuous_eval_poly _).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd))
  exact measurableSet_lt hc1.measurable hc2.measurable

/-- **Theorem 1(1).** For independent standard Gaussian vectors `Z, Y` in `ℝ^d`, every real
polynomial `f` of total degree at most `D ≥ 1` (the zero polynomial included) and every `u > 0`,
`P(|∇f(Z)·Y| > u|f(Z)|) ≤ 2D/(u+D)`. -/
theorem herglotz_scalar_gaussian {d D : ℕ} (f : MvPolynomial (Fin d) ℝ) (hD : 1 ≤ D)
    (hdeg : f.totalDegree ≤ D) {u : ℝ} (hu : 0 < u) :
    ((gaussVec d).prod (gaussVec d)).real (scalarTailEvent f u) ≤ 2 * (D : ℝ) / (u + D) := by
  set ν := (gaussVec d).prod (gaussVec d) with hν
  set E := scalarTailEvent f u
  have hE : MeasurableSet E := measurableSet_scalarTailEvent f u
  have hπ : (0 : ℝ) < 2 * π := by positivity
  -- the integrand on `angle × pair`
  set F : ℝ × ((Fin d → ℝ) × (Fin d → ℝ)) → ℝ :=
    fun q => E.indicator (fun _ => (1 : ℝ)) (rotatePair d q.1 q.2) with hF
  have hFm : Measurable F := by
    apply (measurable_const.indicator hE).comp
    have : Continuous fun q : ℝ × ((Fin d → ℝ) × (Fin d → ℝ)) => rotatePair d q.1 q.2 := by
      have h := fun q : ℝ × ((Fin d → ℝ) × (Fin d → ℝ)) => rotatePair_apply d q.1 q.2
      simp_rw [h]
      fun_prop
    exact this.measurable
  have hFb : ∀ q, ‖F q‖ ≤ 1 := by
    intro q
    simp only [hF]
    by_cases h : rotatePair d q.1 q.2 ∈ E
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  -- (1) each rotation preserves the probability of `E`
  have hrot : ∀ θ, ∫ p, F (θ, p) ∂ν = ν.real E := by
    intro θ
    have hm : AEMeasurable (rotatePair d θ) ν := (rotatePair d θ).continuous.measurable.aemeasurable
    have h1 : ∫ p, F (θ, p) ∂ν = ∫ p, E.indicator (fun _ => (1 : ℝ)) p ∂(ν.map (rotatePair d θ)) := by
      rw [integral_map hm (measurable_const.indicator hE).aestronglyMeasurable]
    rw [h1, hν, gaussPair_map_rotatePair, ← hν]
    exact integral_indicator_one hE
  -- (2) average over the angle and swap the integrals
  set μθ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * π)) with hμθ
  have : IsFiniteMeasure μθ := ⟨by
    rw [hμθ, Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hint : Integrable F (μθ.prod ν) :=
    Integrable.of_bound hFm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hFb)
  have hswap : ∫ θ, ∫ p, F (θ, p) ∂ν ∂μθ = ∫ p, ∫ θ, F (θ, p) ∂μθ ∂ν :=
    integral_integral_swap (f := fun θ p => F (θ, p)) hint
  have hleft : ∫ θ, ∫ p, F (θ, p) ∂ν ∂μθ = 2 * π * ν.real E := by
    simp_rw [hrot]
    rw [integral_const]
    simp [hμθ, Measure.real, Real.pi_pos.le, smul_eq_mul]
  -- (3) the deterministic angular inequality for every realization
  set B : ℝ := 2 * (D : ℝ) / (u + D)
  have hpt : ∀ p : (Fin d → ℝ) × (Fin d → ℝ), ∫ θ, F (θ, p) ∂μθ ≤ 2 * π * B := by
    intro p
    have heq : (fun θ => F (θ, p)) = {θ : ℝ | |deriv (polynomialOrbit f p.1 p.2) θ| >
        u * |polynomialOrbit f p.1 p.2 θ|}.indicator 1 := by
      funext θ
      simp only [hF]
      have hmem : rotatePair d θ p ∈ E ↔ θ ∈ {θ : ℝ | |deriv (polynomialOrbit f p.1 p.2) θ| >
          u * |polynomialOrbit f p.1 p.2 θ|} := by
        rw [rotatePair_apply]
        simp only [E, scalarTailEvent, Set.mem_ofPred_eq, deriv_polynomialOrbit, polynomialOrbit]
      by_cases h : rotatePair d θ p ∈ E
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.1 h)]; rfl
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hmem.2 h'))]
    have htail := polynomialOrbit_tail f p.1 p.2 hD hdeg hu
    rw [intervalIntegral.integral_of_le hπ.le] at htail
    rw [heq]
    have := (div_le_iff₀ hπ).1 htail
    linarith
  have hnn : ∀ p : (Fin d → ℝ) × (Fin d → ℝ), 0 ≤ ∫ θ, F (θ, p) ∂μθ := by
    intro p
    apply integral_nonneg
    intro θ
    simp only [hF]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hright : ∫ p, ∫ θ, F (θ, p) ∂μθ ∂ν ≤ 2 * π * B := by
    calc ∫ p, ∫ θ, F (θ, p) ∂μθ ∂ν ≤ ∫ _p, 2 * π * B ∂ν :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall hnn) (integrable_const _)
            (Filter.Eventually.of_forall hpt)
      _ = 2 * π * B := by simp
  have : 2 * π * ν.real E ≤ 2 * π * B := by rw [← hleft, hswap]; exact hright
  exact le_of_mul_le_mul_left this hπ

end

end InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

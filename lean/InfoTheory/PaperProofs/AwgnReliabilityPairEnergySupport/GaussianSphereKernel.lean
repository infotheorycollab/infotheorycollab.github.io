import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianSphericalEnsemble
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Positive-definiteness of the spherical exponential energy kernel. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

private theorem sphere_abs_innerProd_le_one {n : ℕ} {x y : Fin n → ℝ}
    (hx : OnUnitSphere x) (hy : OnUnitSphere y) : |innerProd x y| ≤ 1 := by
  have h : innerProd x y ^ 2 ≤ sqNorm x * sqNorm y :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  rw [show sqNorm x = 1 from hx, show sqNorm y = 1 from hy, mul_one] at h
  rw [abs_le]
  constructor <;> nlinarith

private def sphereMonomial {n k : ℕ} (j : Fin k → Fin n) (x : Fin n → ℝ) : ℝ :=
  ∏ l, x (j l)

private theorem innerProd_pow_eq_sum_monomial {n : ℕ} (k : ℕ) (x y : Fin n → ℝ) :
    innerProd x y ^ k = ∑ j : Fin k → Fin n, sphereMonomial j x * sphereMonomial j y := by
  unfold innerProd sphereMonomial
  rw [Finset.sum_pow']
  simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]

private theorem sphereMonomial_bound {n k : ℕ} (j : Fin k → Fin n) {x : Fin n → ℝ}
    (hx : OnUnitSphere x) : ‖sphereMonomial j x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, sphereMonomial, Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun l _ => ?_)
  have h : x (j l) ^ 2 ≤ sqNorm x := Finset.single_le_sum
    (fun (i : Fin n) _ => sq_nonneg (x i)) (Finset.mem_univ (j l))
  rw [show sqNorm x = 1 from hx] at h
  rw [abs_le]
  constructor <;> nlinarith

/-- A finite moment comparison obtained by summing squared differences of
monomial means. The sphere law only needs probability and unit support. -/
private theorem sphere_kernel_power_comparison {n M : ℕ} (v : Fin M → Fin n → ℝ)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hUnit : ∀ᵐ w ∂μ, OnUnitSphere w) (k : ℕ) :
    2 * ((M : ℝ)⁻¹ * ∑ i, ∫ w, (innerProd (v i) w) ^ k ∂μ) ≤
      ((M : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, (innerProd (v i) (v j)) ^ k) +
      ∫ u, ∫ w, (innerProd u w) ^ k ∂μ ∂μ := by
  let A (s : Fin k → Fin n) := (M : ℝ)⁻¹ * ∑ i, sphereMonomial s (v i)
  let B (s : Fin k → Fin n) := ∫ w, sphereMonomial s w ∂μ
  have hInt (s : Fin k → Fin n) : Integrable (sphereMonomial s) μ := by
    have hCont : Continuous (sphereMonomial s) := by unfold sphereMonomial; fun_prop
    exact Integrable.of_bound hCont.aestronglyMeasurable 1
      (hUnit.mono fun _ hw => sphereMonomial_bound s hw)
  have hMean (u : Fin n → ℝ) :
      (∫ w, (innerProd u w) ^ k ∂μ) = ∑ s : Fin k → Fin n, sphereMonomial s u * B s := by
    simp_rw [innerProd_pow_eq_sum_monomial]
    rw [integral_finsetSum _ (fun s _ => (hInt s).const_mul _)]
    exact Finset.sum_congr rfl (fun s _ => integral_const_mul _ _)
  have hCross :
      (M : ℝ)⁻¹ * (∑ i, ∫ w, (innerProd (v i) w) ^ k ∂μ) = ∑ s, A s * B s := by
    simp_rw [hMean]
    rw [Finset.sum_comm, Finset.mul_sum]
    simp only [A, ← Finset.sum_mul, mul_assoc]
  have hSphere :
      (∫ u, ∫ w, (innerProd u w) ^ k ∂μ ∂μ) = ∑ s, (B s) ^ 2 := by
    simp_rw [hMean]
    rw [integral_finsetSum _ (fun s _ => (hInt s).mul_const _)]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [integral_mul_const, pow_two]
  have hPair :
      (M : ℝ)⁻¹ ^ 2 * (∑ i, ∑ j, (innerProd (v i) (v j)) ^ k) = ∑ s, (A s) ^ 2 := by
    simp_rw [innerProd_pow_eq_sum_monomial, Finset.sum_comm (s := Finset.univ (α := Fin M))
      (t := Finset.univ (α := Fin k → Fin n))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, A]
    ring
  rw [hCross, hPair, hSphere, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun s _ => ?_)
  nlinarith [sq_nonneg (A s - B s)]

private def sphereExpPartial (c : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, c ^ k / (Nat.factorial k : ℝ) * t ^ k

private theorem sphereExpPartial_tendsto (c t : ℝ) :
    Tendsto (fun N => sphereExpPartial c N t) atTop (𝓝 (Real.exp (c * t))) := by
  have h : Tendsto (fun N => ∑ k ∈ Finset.range N, (c * t) ^ k / (Nat.factorial k : ℝ))
      atTop (𝓝 (Real.exp (c * t))) := by
    simpa only [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (c * t)).tendsto_sum_nat
  refine h.congr (fun N => Finset.sum_congr rfl (fun k _ => ?_))
  rw [mul_pow, div_mul_eq_mul_div]

private theorem sphereExpPartial_continuous (c : ℝ) (N : ℕ) :
    Continuous (sphereExpPartial c N) := by
  unfold sphereExpPartial
  fun_prop

private theorem sphereExpPartial_bound {c t : ℝ} (hc : 0 ≤ c) (ht : |t| ≤ 1) (N : ℕ) :
    ‖sphereExpPartial c N t‖ ≤ Real.exp c := by
  rw [Real.norm_eq_abs, sphereExpPartial]
  calc
    _ ≤ ∑ k ∈ Finset.range N, |c ^ k / (Nat.factorial k : ℝ) * t ^ k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range N, c ^ k / (Nat.factorial k : ℝ) := by
      refine Finset.sum_le_sum (fun k _ => ?_)
      have hNonneg : 0 ≤ c ^ k / (Nat.factorial k : ℝ) := by positivity
      rw [abs_mul, abs_of_nonneg hNonneg, abs_pow]
      exact mul_le_of_le_one_right hNonneg (pow_le_one₀ (abs_nonneg t) ht)
    _ ≤ Real.exp c := Real.sum_le_exp_of_nonneg hc N

private theorem sphere_exp_factor {n : ℕ} (c : ℝ) (u w : Fin n → ℝ) :
    Real.exp (c * innerProd u w) = Real.exp c * Real.exp (-c * (1 - innerProd u w)) := by
  rw [← Real.exp_add]
  congr 1
  ring

private theorem sphere_exp_integral {n : ℕ} (marginal : UniformSphereMarginal n)
    (c : ℝ) (u : Fin n → ℝ) (hu : OnUnitSphere u) :
    (∫ w, Real.exp (c * innerProd u w) ∂marginal.law) = Real.exp c * sphereExpTilt n c := by
  simp_rw [sphere_exp_factor, integral_const_mul, marginal.moment u hu c]

set_option maxHeartbeats 1500000 in
/-- The unit-sphere exponential moment is a lower bound on the complete
empirical pair average in every dimension where the marginal formula holds. -/
theorem sphere_kernel_le_empirical {n M : ℕ} (hM : 1 ≤ M) {c : ℝ} (hc : 0 ≤ c)
    (v : Fin M → Fin n → ℝ) (hv : ∀ i, OnUnitSphere (v i))
    (marginal : UniformSphereMarginal n) :
    sphereExpTilt n c ≤ (M : ℝ)⁻¹ ^ 2 *
      ∑ i, ∑ j, Real.exp (-c * (1 - innerProd (v i) (v j))) := by
  let μ := marginal.law
  letI : IsProbabilityMeasure μ := marginal.probability
  have hUnit : ∀ᵐ w ∂μ, OnUnitSphere w := marginal.unit
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  let K (N : ℕ) (u w : Fin n → ℝ) := sphereExpPartial c N (innerProd u w)
  let L (u w : Fin n → ℝ) := Real.exp (c * innerProd u w)
  have hKcont (N : ℕ) : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => K N p.1 p.2) := by
    apply (sphereExpPartial_continuous c N).comp
    unfold innerProd
    fun_prop
  have hPowInt (u : Fin n → ℝ) (k : ℕ) : Integrable (fun w => (innerProd u w) ^ k) μ := by
    have hMean (s : Fin k → Fin n) : Integrable (sphereMonomial s) μ := by
      have hCont : Continuous (sphereMonomial s) := by unfold sphereMonomial; fun_prop
      exact Integrable.of_bound hCont.aestronglyMeasurable 1
        (hUnit.mono fun _ hw => sphereMonomial_bound s hw)
    simp_rw [innerProd_pow_eq_sum_monomial]
    exact integrable_finsetSum _ (fun s _ => (hMean s).const_mul _)
  have hPowMeanInt (k : ℕ) : Integrable (fun u => ∫ w, (innerProd u w) ^ k ∂μ) μ := by
    have hCont (s : Fin k → Fin n) : Continuous (sphereMonomial s) := by unfold sphereMonomial; fun_prop
    have hMean (s : Fin k → Fin n) : Integrable (sphereMonomial s) μ :=
      Integrable.of_bound (hCont s).aestronglyMeasurable 1
        (hUnit.mono fun _ hw => sphereMonomial_bound s hw)
    have hRew (u : Fin n → ℝ) :
        (∫ w, (innerProd u w) ^ k ∂μ) =
          ∑ s : Fin k → Fin n, sphereMonomial s u * (∫ w, sphereMonomial s w ∂μ) := by
      simp_rw [innerProd_pow_eq_sum_monomial]
      rw [integral_finsetSum _ (fun s _ => (hMean s).const_mul _)]
      exact Finset.sum_congr rfl (fun s _ => integral_const_mul _ _)
    simp_rw [hRew]
    exact integrable_finsetSum _ (fun s _ => (hMean s).mul_const _)
  have hLin (N : ℕ) (u : Fin n → ℝ) :
      (∫ w, K N u w ∂μ) = ∑ k ∈ Finset.range N,
        c ^ k / (Nat.factorial k : ℝ) * (∫ w, (innerProd u w) ^ k ∂μ) := by
    unfold K sphereExpPartial
    rw [integral_finsetSum _ (fun k _ => (hPowInt u k).const_mul _)]
    exact Finset.sum_congr rfl (fun k _ => integral_const_mul _ _)
  have hPartial (N : ℕ) :
      2 * ((M : ℝ)⁻¹ * ∑ i, ∫ w, K N (v i) w ∂μ) ≤
        ((M : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, K N (v i) (v j)) + ∫ u, ∫ w, K N u w ∂μ ∂μ := by
    simp_rw [hLin, K, sphereExpPartial]
    rw [integral_finsetSum _ (fun k _ => (hPowMeanInt k).const_mul _)]
    simp_rw [integral_const_mul,
      Finset.sum_comm (s := Finset.univ (α := Fin M)) (t := Finset.range N)]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun k _ => ?_)
    simp_rw [← Finset.mul_sum]
    have h := mul_le_mul_of_nonneg_left (sphere_kernel_power_comparison v μ hUnit k)
      (show 0 ≤ c ^ k / (Nat.factorial k : ℝ) by positivity)
    nlinarith only [h]
  have hCrossLimit (u : Fin n → ℝ) (hu : OnUnitSphere u) :
      Tendsto (fun N => ∫ w, K N u w ∂μ) atTop (𝓝 (∫ w, L u w ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp c) ?_
      (integrable_const _) ?_ ?_
    · intro N
      exact ((hKcont N).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro N
      filter_upwards [hUnit] with w hw
      exact sphereExpPartial_bound hc (sphere_abs_innerProd_le_one hu hw) N
    · exact Filter.Eventually.of_forall (fun w => sphereExpPartial_tendsto c (innerProd u w))
  have hSphereLimit :
      Tendsto (fun N => ∫ u, ∫ w, K N u w ∂μ ∂μ) atTop (𝓝 (∫ u, ∫ w, L u w ∂μ ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp c) ?_
      (integrable_const _) ?_ ?_
    · intro N
      simp_rw [hLin]
      exact (integrable_finsetSum _ (fun k _ => (hPowMeanInt k).const_mul _)).aestronglyMeasurable
    · intro N
      filter_upwards [hUnit] with u hu
      calc
        _ ≤ ∫ w, ‖K N u w‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : Fin n → ℝ, Real.exp c ∂μ := by
          refine integral_mono_ae ?_ (integrable_const (Real.exp c)) ?_
          · exact (Integrable.of_bound
              ((hKcont N).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable _
              (hUnit.mono fun w hw => sphereExpPartial_bound hc (sphere_abs_innerProd_le_one hu hw) N)).norm
          · exact hUnit.mono fun w hw => sphereExpPartial_bound hc (sphere_abs_innerProd_le_one hu hw) N
        _ = Real.exp c := by rw [integral_const, probReal_univ, one_smul]
    · exact hUnit.mono fun u hu => hCrossLimit u hu
  have hLeftLimit : Tendsto (fun N => 2 * ((M : ℝ)⁻¹ * ∑ i, ∫ w, K N (v i) w ∂μ))
      atTop (𝓝 (2 * ((M : ℝ)⁻¹ * ∑ i, ∫ w, L (v i) w ∂μ))) :=
    (((tendsto_finsetSum _ (fun i _ => hCrossLimit (v i) (hv i))).const_mul
      ((M : ℝ)⁻¹)).const_mul 2)
  have hRightLimit : Tendsto (fun N => ((M : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, K N (v i) (v j)) +
      ∫ u, ∫ w, K N u w ∂μ ∂μ) atTop (𝓝 (((M : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, L (v i) (v j)) +
      ∫ u, ∫ w, L u w ∂μ ∂μ)) :=
    (((tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ =>
      sphereExpPartial_tendsto c (innerProd (v i) (v j))))).const_mul ((M : ℝ)⁻¹ ^ 2)).add
        hSphereLimit)
  have hCompare := le_of_tendsto_of_tendsto hLeftLimit hRightLimit
    (Filter.Eventually.of_forall hPartial)
  have hMoment (u : Fin n → ℝ) (hu : OnUnitSphere u) :
      (∫ w, L u w ∂μ) = Real.exp c * sphereExpTilt n c :=
    sphere_exp_integral marginal c u hu
  have hSurface : (∫ u, ∫ w, L u w ∂μ ∂μ) = Real.exp c * sphereExpTilt n c := by
    rw [integral_congr_ae (hUnit.mono hMoment), integral_const, probReal_univ, one_smul]
  have hDiscrete :
      (M : ℝ)⁻¹ * (∑ i, ∫ w, L (v i) w ∂μ) = Real.exp c * sphereExpTilt n c := by
    simp only [hMoment _ (hv _), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [hDiscrete, hSurface] at hCompare
  have hEq (i j : Fin M) :
      L (v i) (v j) = Real.exp c * Real.exp (-c * (1 - innerProd (v i) (v j))) :=
    sphere_exp_factor c (v i) (v j)
  have hFactored : (M : ℝ)⁻¹ ^ 2 * (∑ i, ∑ j, L (v i) (v j)) =
      Real.exp c * ((M : ℝ)⁻¹ ^ 2 * (∑ i, ∑ j,
        Real.exp (-c * (1 - innerProd (v i) (v j))))) := by
    simp_rw [hEq, ← Finset.mul_sum]
    ring
  rw [hFactored] at hCompare
  apply le_of_mul_le_mul_left _ (Real.exp_pos c)
  apply (add_le_add_iff_right (Real.exp c * sphereExpTilt n c)).mp
  simpa only [two_mul] using hCompare

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

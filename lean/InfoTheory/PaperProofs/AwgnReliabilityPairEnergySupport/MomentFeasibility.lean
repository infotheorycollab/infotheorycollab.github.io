import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic

/-! Compact moment feasibility by finite-dimensional separation. -/

open Finset MeasureTheory Set

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

/-- A strict separator of the compact moment range from the coordinate lower bounds
would give a nonnegative polynomial certificate of cost less than `m`. -/
theorem exists_probabilityMeasure_with_moments
    {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {k : ℕ} (q : Fin k → C(K, ℝ)) {m : ℝ} (hm : 0 < m)
    (hdual : ∀ b : Fin k → ℝ, (∀ j, 0 ≤ b j) →
      (∀ x, 1 + ∑ j, b j * q j x ≤ 0) → m ≤ ∑ j, b j) :
    ∃ μ : ProbabilityMeasure K, ∀ j, -1 ≤ m * ∫ x, q j x ∂μ := by
  classical
  let moment (μ : ProbabilityMeasure K) (j : Fin k) : ℝ := m * ∫ x, q j x ∂μ
  let C := Set.range moment
  let O : Set (Fin k → ℝ) := {z | ∀ j, -1 ≤ z j}
  have hCcompact : IsCompact C := isCompact_range <| continuous_pi fun j =>
    continuous_const.mul (ProbabilityMeasure.continuous_integral_continuousMap (q j))
  have hCconvex : Convex ℝ C := by
    rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ a b ha hb hab
    let μa : Measure K := ENNReal.ofReal a • (μ : Measure K)
    let νb : Measure K := ENNReal.ofReal b • (ν : Measure K)
    have hprob : IsProbabilityMeasure (μa + νb) := ⟨by
      simp [μa, νb, ← ENNReal.ofReal_add ha hb, hab]⟩
    refine ⟨⟨μa + νb, hprob⟩, ?_⟩
    funext j
    have hi (ρ : ProbabilityMeasure K) : Integrable (q j) (ρ : Measure K) :=
      (q j).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change m * (∫ x, q j x ∂(μa + νb)) = a * moment μ j + b * moment ν j
    rw [integral_add_measure ((hi μ).smul_measure ENNReal.ofReal_ne_top)
      ((hi ν).smul_measure ENNReal.ofReal_ne_top)]
    simp only [integral_smul_measure, ENNReal.toReal_ofReal ha,
      ENNReal.toReal_ofReal hb, smul_eq_mul, moment]
    ring
  have hOclosed : IsClosed O := by
    have hO : O = ⋂ j : Fin k, {z : Fin k → ℝ | -1 ≤ z j} := by
      ext z; simp [O]
    rw [hO]
    exact isClosed_iInter (fun j => isClosed_le continuous_const (continuous_apply j))
  have hOconvex : Convex ℝ O := by
    intro x hx y hy a b ha hb hab j
    change -1 ≤ a * x j + b * y j
    have hxj : -1 ≤ x j := hx j
    have hyj : -1 ≤ y j := hy j
    linarith [mul_le_mul_of_nonneg_left hxj ha, mul_le_mul_of_nonneg_left hyj hb]
  by_contra hnone
  have hdisj : Disjoint C O := Set.disjoint_left.mpr (by
    rintro _ ⟨μ, rfl⟩ hmom
    exact hnone ⟨μ, hmom⟩)
  obtain ⟨f, u, v, hu, huv, hv⟩ :=
    geometric_hahn_banach_compact_closed hCconvex hCcompact hOconvex hOclosed hdisj
  let c (j : Fin k) := f (Pi.single j 1)
  let z : Fin k → ℝ := fun _ => -1
  have hz : z ∈ O := fun _ => le_rfl
  have hcz (j : Fin k) : 0 ≤ c j := by
    by_contra! hj
    let t := (f z - v + 1) / (-c j)
    have ht : 0 ≤ t := div_nonneg (by linarith [hv z hz]) (by linarith)
    have hzt : z + t • Pi.single j (1 : ℝ) ∈ O := by
      intro i
      change -1 ≤ -1 + t * Pi.single (M := fun _ : Fin k => ℝ) j 1 i
      have hi : 0 ≤ Pi.single (M := fun _ : Fin k => ℝ) j 1 i := by
        by_cases h : i = j <;> simp [h]
      linarith [mul_nonneg ht hi]
    have hbad := hv _ hzt
    rw [map_add, f.map_smul] at hbad
    change v < f z + t * c j at hbad
    have htc : t * c j = -(f z - v + 1) := by
      dsimp [t]
      field_simp [hj.ne]
    rw [htc] at hbad
    linarith
  have hf (y : Fin k → ℝ) : f y = ∑ j, c j * y j := by
    calc
      f y = f (∑ j, y j • Pi.single j 1) := congrArg f (pi_eq_sum_univ' y)
      _ = _ := by simp [c, mul_comm]
  have hneg : ∑ j, c j < -u := by
    have hz' := hv z hz
    rw [hf] at hz'
    simp only [z, mul_neg, mul_one, sum_neg_distrib] at hz'
    linarith
  have hu0 : 0 < -u := lt_of_le_of_lt (sum_nonneg fun j _ => hcz j) hneg
  let b (j : Fin k) := (m / (-u)) * c j
  have hb (j : Fin k) : 0 ≤ b j := mul_nonneg (div_nonneg hm.le hu0.le) (hcz j)
  have hbsmall : ∑ j, b j < m := by
    calc
      (∑ j, b j) = (m / (-u)) * ∑ j, c j := by rw [mul_sum]
      _ = (m * ∑ j, c j) / (-u) := by rw [div_mul_eq_mul_div]
      _ < m := (div_lt_iff₀ hu0).2 (mul_lt_mul_of_pos_left hneg hm)
  have hconstraint (x : K) : 1 + ∑ j, b j * q j x ≤ 0 := by
    let μx : ProbabilityMeasure K := ⟨Measure.dirac x, inferInstance⟩
    have hμx := hu (moment μx) ⟨μx, rfl⟩
    rw [hf] at hμx
    simp only [moment, μx, ProbabilityMeasure.coe_mk, integral_dirac] at hμx
    have hq : m * (∑ j, c j * q j x) < u := by
      rw [mul_sum]
      convert hμx using 1
      exact sum_congr rfl (fun j _ => by ring)
    have heq : (∑ j, b j * q j x) = m * (∑ j, c j * q j x) / (-u) := by
      calc
        (∑ j, b j * q j x) = (m / (-u)) * ∑ j, c j * q j x := by
          rw [mul_sum]
          simp only [b, mul_assoc]
        _ = _ := by rw [div_mul_eq_mul_div]
    rw [heq]
    have hdiv : m * (∑ j, c j * q j x) / (-u) < -1 := by
      apply (div_lt_iff₀ hu0).2
      linarith
    linarith
  exact (not_lt_of_ge (hdual b hb hconstraint)) hbsmall

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Order.LiminfLimsup

open Filter Finset
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

/-- Saturation of the Fejér bounds isolates every fixed coefficient.
Indices start at zero and represent field extension degrees starting at one. -/
theorem fejerCoefficientLimit
    {weight coeff baseline : ℕ → ℕ → ℝ} {genus : ℕ → ℝ} {γ : ℝ}
    (hweight : ∀ r j, 0 ≤ weight r j)
    (hcoeff : ∀ k j, baseline k j ≤ coeff k j)
    (hbase : ∀ j, Tendsto (fun k => baseline k j) atTop (𝓝 1))
    (hgenus : Tendsto genus atTop (𝓝 γ))
    (hbudget : ∀ k r, ∑ j ∈ range r, weight r j * coeff k j ≤ genus k)
    (hweights : Tendsto (fun r => ∑ j ∈ range r, weight r j) atTop (𝓝 γ))
    (hpositive : ∀ j, ∃ w > 0, Tendsto (fun r => weight r j) atTop (𝓝 w)) (j : ℕ) :
    Tendsto (fun k => coeff k j) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨w, hw, hj⟩ := hpositive j
  have hlimit : Tendsto (fun r => (∑ i ∈ range r, weight r i) + weight r j * (ε / 2))
      atTop (𝓝 (γ + w * (ε / 2))) :=
    hweights.add (hj.mul_const (ε / 2))
  have hlt : γ < γ + w * (ε / 2) := by linarith [mul_pos hw (half_pos hε)]
  obtain ⟨r, hconstraints, hmargin⟩ :=
    (((eventually_gt_atTop j).and (hj.eventually_const_lt hw)).and
      (hlimit.eventually_const_lt hlt)).exists
  obtain ⟨hr, hpos⟩ := hconstraints
  have hrj : j ∈ range r := mem_range.mpr hr
  have hsum : Tendsto (fun k => ∑ i ∈ range r, weight r i * baseline k i)
      atTop (𝓝 (∑ i ∈ range r, weight r i)) := by
    simpa using (tendsto_finsetSum (range r) fun i _ => (hbase i).const_mul (weight r i))
  have hslack : Tendsto (fun k => genus k - ∑ i ∈ range r, weight r i * baseline k i)
      atTop (𝓝 (γ - ∑ i ∈ range r, weight r i)) := hgenus.sub hsum
  have hmargin' : γ - ∑ i ∈ range r, weight r i < weight r j * (ε / 2) := by
    linarith
  filter_upwards [hslack.eventually_lt_const hmargin', (hbase j).eventually_lt_const
      (show 1 < 1 + ε / 2 by linarith), (hbase j).eventually_const_lt
      (show 1 - ε < 1 by linarith)] with k hgap hupper hlower
  have hterm : weight r j * (coeff k j - baseline k j) ≤
      ∑ i ∈ range r, weight r i * (coeff k i - baseline k i) :=
    single_le_sum (fun i _ => mul_nonneg (hweight r i) (sub_nonneg.mpr (hcoeff k i))) hrj
  simp_rw [mul_sub, sum_sub_distrib] at hterm
  have huppergap : coeff k j - baseline k j < ε / 2 := by
    apply (mul_lt_mul_iff_of_pos_left hpos).mp
    linarith [hbudget k r]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hcoeff k j], by linarith⟩

/-- Clipped triangular Fejér weights converge in sum to their geometric weights. -/
noncomputable def fejerWeight (x : ℝ) (r j : ℕ) :=
  max 0 (1 - (j + 1 : ℝ) / (r + 1 : ℝ)) * x ^ (j + 1)

theorem fejerWeight_pos (x : ℝ) (hx : 0 < x) (r j : ℕ) (hj : j < r) :
    0 < fejerWeight x r j := by
  unfold fejerWeight
  apply mul_pos _ (pow_pos hx _)
  have hj' : (j : ℝ) < r := by exact_mod_cast hj
  have hratio : (j + 1 : ℝ) / (r + 1 : ℝ) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  exact (sub_pos.mpr hratio).trans_le (le_max_right _ _)

theorem fejerWeight_tendsto (x : ℝ) (j : ℕ) :
    Tendsto (fun r => fejerWeight x r j) atTop (𝓝 (x ^ (j + 1))) := by
  have hr : Tendsto (fun r : ℕ => (r : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have he : Tendsto (fun r : ℕ => (j + 1 : ℝ) / (r + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hr
  have hsub : Tendsto (fun r : ℕ => 1 - (j + 1 : ℝ) / (r + 1 : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub he
  simpa [fejerWeight] using
    ((tendsto_const_nhds (x := (0 : ℝ))).max hsub).mul_const (x ^ (j + 1))

theorem fejerWeight_sum_tendsto {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    Tendsto (fun r => ∑ j ∈ range r, fejerWeight x r j) atTop (𝓝 (x / (1 - x))) := by
  have hgeo := hasSum_geometric_of_lt_one hx hx1
  have hs : HasSum (fun j : ℕ => x ^ (j + 1)) (x / (1 - x)) := by
    convert hgeo.mul_left x using 1
    · ext j
      rw [pow_succ, mul_comm]
    · rw [div_eq_mul_inv]
  have hsum := tendsto_tsum_of_dominated_convergence hs.summable
    (fejerWeight_tendsto x) (Filter.Eventually.of_forall fun r j => by
      unfold fejerWeight
      rw [Real.norm_of_nonneg (mul_nonneg (le_max_left _ _) (pow_nonneg hx _))]
      exact mul_le_of_le_one_left (pow_nonneg hx _) (max_le (show (0 : ℝ) ≤ 1 by norm_num)
        (sub_le_self _ (by positivity))))
  rw [hs.tsum_eq] at hsum
  convert hsum using 2 with r
  rw [tsum_eq_sum (s := range r)]
  intro j hj
  unfold fejerWeight
  rw [mem_range, not_lt] at hj
  have hj' : (r : ℝ) ≤ j := by exact_mod_cast hj
  have hratio : 1 ≤ (j + 1 : ℝ) / (r + 1 : ℝ) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  rw [max_eq_left (sub_nonpos.mpr hratio), zero_mul]

/-- Dominated convergence step for the normalized logarithm of the zeta numerator,
including the value at the zeta pole. -/
theorem logNumerator_tendsto {Q z γ : ℝ} {g : ℕ → ℝ} {c : ℕ → ℕ → ℝ}
    (hQ : 1 < Q) (hz : 0 ≤ z) (hzQ : z * Real.sqrt Q < 1)
    (hg : Tendsto g atTop (𝓝 γ)) (hc : ∀ j, Tendsto (fun k => c k j) atTop (𝓝 1))
    (hbound : ∀ k j, |c k j| ≤ 2 * g k * (Real.sqrt Q) ^ (j + 1)) :
    Tendsto (fun k => ∑' j : ℕ, c k j * (z ^ (j + 1) / (j + 1))) atTop
      (𝓝 (-Real.log (1 - z))) := by
  have hQ0 : 0 ≤ Q := by linarith
  have hs1 : 1 < Real.sqrt Q := by
    nlinarith [Real.sq_sqrt hQ0, Real.sqrt_nonneg Q]
  have hz1 : |z| < 1 := by
    rw [abs_of_nonneg hz]
    exact (le_mul_of_one_le_right hz hs1.le).trans_lt hzQ
  let b := z * Real.sqrt Q
  have hgeo := hasSum_geometric_of_lt_one (by positivity : 0 ≤ b) hzQ
  have hsum : Summable (fun j : ℕ => (2 * (γ + 1)) * b ^ (j + 1)) := by
    simpa only [pow_succ'] using ((hgeo.summable.mul_left b).mul_left (2 * (γ + 1)))
  have hdom : ∀ᶠ k in atTop, ∀ j : ℕ,
      ‖c k j * (z ^ (j + 1) / (j + 1))‖ ≤ (2 * (γ + 1)) * b ^ (j + 1) := by
    filter_upwards [hg.eventually_lt_const (show γ < γ + 1 by linarith)] with k hk j
    have hp : 0 ≤ z ^ (j + 1) := pow_nonneg hz _
    have hdiv : z ^ (j + 1) / (j + 1 : ℝ) ≤ z ^ (j + 1) :=
      div_le_self hp (by linarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j])
    have hnorm : |c k j| ≤ 2 * (γ + 1) * (Real.sqrt Q) ^ (j + 1) :=
      (hbound k j).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (show 0 ≤ z ^ (j + 1) / (j + 1 : ℝ) by positivity)]
    calc
      _ ≤ |c k j| * z ^ (j + 1) := mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)
      _ ≤ (2 * (γ + 1) * (Real.sqrt Q) ^ (j + 1)) * z ^ (j + 1) :=
        mul_le_mul_of_nonneg_right hnorm hp
      _ = (2 * (γ + 1)) * b ^ (j + 1) := by
        dsimp [b]
        rw [mul_pow]
        ring
  have h := tendsto_tsum_of_dominated_convergence hsum (fun j =>
    (hc j).mul_const (z ^ (j + 1) / (j + 1))) hdom
  simpa only [one_mul, (Real.hasSum_pow_div_log_of_abs_lt_one hz1).tsum_eq] using h

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41

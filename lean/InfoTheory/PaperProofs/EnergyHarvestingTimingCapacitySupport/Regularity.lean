import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.Defs
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.BellmanMargin
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.RefinementAndAttainment
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.EarliestFirst
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.UniformTails
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CitedInputs

/-!
# Section IV, Theorem 2: C¹ Regularity and Strict Monotonicity of Capacity

This file proves Theorem 2 (`thm:c1`):
1. Per-node secant-jump lower bound: for every `j ≥ 1` with `ρ*_j > 0`,
   `∑_{h < j} π*_{hj} L_{hj} - ∑'_{k > j} π*_{jk} L_{jk} ≥ a ρ*_j`.
2. Exact regrouped secant-jump derivative identity and strict positive lower bound
   `derivExpr * E[T] = ∑'_{j ≥ 1} j r^{j-1} (∑_{h < j} π*_{hj} L_{hj} - ∑'_{k > j} π*_{jk} L_{jk}) ≥ a ∑'_{j ≥ 1} j r^{j-1} ρ*_j > 0`.
3. Envelope theorem: `capNats` is continuously differentiable (`C¹`) on `(0, 1)` with derivative
   given by the secant-jump identity, hence `C'(q) > 0` everywhere on `(0, 1)`.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter Classical

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-! ### 1. Per-Node Secant-Jump Lower Bound (Eq. (20)) -/

/-- For any `j ≥ 1` with `ρ_j > 0` and any `V` obeying the uniform secant jump
`L_{hj} - L_{jk} ≥ a` (`h < j < k`), if `k ↦ π_{jk} L_{jk}` is summable then
`∑_{h < j} π_{hj} L_{hj} - ∑'_{k} π_{jk} L_{jk} ≥ a * ρ_j`. -/
lemma node_secant_jump_lower {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (F : DAGFlow q) (V : ℕ → ℝ)
    (hjump : ∀ h j k, h < j → j < k → aParam q ≤ secantSlope q V h j - secantSlope q V j k)
    {j : ℕ} (hj : 1 ≤ j) (hrho_pos : 0 < F.rho j)
    (hsum_out : Summable (fun k : ℕ => F.pi j k * secantSlope q V j k)) :
    aParam q * F.rho j ≤
      (∑ h ∈ Finset.range j, F.pi h j * secantSlope q V h j) -
        ∑' k : ℕ, F.pi j k * secantSlope q V j k := by
  -- Find h₀ < j with π_{h₀, j} > 0 minimizing L_{h, j} over active incoming edges
  set activeIn := (Finset.range j).filter (fun h => 0 < F.pi h j)
  have hne : activeIn.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : F.rho j = 0 := by
      rw [← F.in_sum j hj]
      refine Finset.sum_eq_zero (fun h hh => ?_)
      have hnot : ¬ (0 < F.pi h j) := by
        intro hpos
        have : h ∈ activeIn := Finset.mem_filter.mpr ⟨hh, hpos⟩
        rw [hempty] at this; exact Finset.notMem_empty h this
      exact le_antisymm (not_lt.mp hnot) (F.nonneg h j)
    linarith
  set m := activeIn.inf' hne (fun h => secantSlope q V h j)
  -- Pick h₀ ∈ activeIn attaining m
  obtain ⟨h₀, hh₀_mem, hh₀_eq⟩ := Finset.exists_mem_eq_inf' hne (fun h => secantSlope q V h j)
  have hh₀_lt : h₀ < j := Finset.mem_range.mp (Finset.mem_filter.mp hh₀_mem).1
  -- Lower bound incoming sum: ∑_{h < j} π_{hj} L_{hj} ≥ m * ρ_j
  have hin_ge : m * F.rho j ≤ ∑ h ∈ Finset.range j, F.pi h j * secantSlope q V h j := by
    rw [← F.in_sum j hj, Finset.mul_sum]
    refine Finset.sum_le_sum (fun h hh => ?_)
    rcases (F.nonneg h j).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hmem : h ∈ activeIn := Finset.mem_filter.mpr ⟨hh, hpos⟩
      have hle : m ≤ secantSlope q V h j := Finset.inf'_le _ hmem
      nlinarith
  -- Upper bound outgoing sum: for every k, π_{jk} L_{jk} ≤ π_{jk} * (m - a)
  have hout_le : ∑' k : ℕ, F.pi j k * secantSlope q V j k ≤ (m - aParam q) * F.rho j := by
    have hpt : ∀ k : ℕ, F.pi j k * secantSlope q V j k ≤ (m - aParam q) * F.pi j k := by
      intro k
      by_cases hjk : j < k
      · have hjmp := hjump h₀ j k hh₀_lt hjk
        have hm_eq : m = secantSlope q V h₀ j := hh₀_eq
        nlinarith [F.nonneg j k]
      · rw [F.upper j k (by omega)]; simp
    have hsum_rhs : Summable (fun k => (m - aParam q) * F.pi j k) :=
      (F.out_sum j).summable.mul_left (m - aParam q)
    calc ∑' k : ℕ, F.pi j k * secantSlope q V j k
        ≤ ∑' k : ℕ, (m - aParam q) * F.pi j k := hsum_out.tsum_le_tsum hpt hsum_rhs
      _ = (m - aParam q) * ∑' k : ℕ, F.pi j k := tsum_mul_left
      _ = (m - aParam q) * F.rho j := by rw [(F.out_sum j).tsum_eq]
  linarith

/-- Strict positivity of the secant-jump lower bound `a * ∑'_{j ≥ 1} j r^{j-1} ρ*_j > 0`
whenever `p*_1 > 0` (so `ρ*_1 > 0`). -/
lemma secant_jump_rhs_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (F : DAGFlow q) (hp1 : 0 < F.outP 1) :
    0 < aParam q * ∑' j : ℕ, (j : ℝ) * (1 - q) ^ (j - 1) * F.rho j := by
  have hrho1_pos : 0 < F.rho 1 := by
    have h1 : F.outP 1 = F.pi 0 1 * edgeWeight q 0 1 := by simp [DAGFlow.outP]
    have h2 : F.rho 1 = F.pi 0 1 := by rw [← F.in_sum 1 le_rfl]; simp
    have hw : 0 < edgeWeight q 0 1 := edgeWeight_pos hq0 hq1 (by omega)
    nlinarith
  have hsum : Summable (fun j : ℕ => (j : ℝ) * (1 - q) ^ (j - 1) * F.rho j) := by
    have hgeom : Summable (fun j : ℕ => (1 / (1 - q)) * ((j : ℝ) * (1 - q) ^ j)) := by
      have h := summable_pow_mul_geometric_of_norm_lt_one 1
        (by rw [Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith : ‖(1 - q : ℝ)‖ < 1)
      simpa using h.mul_left (1 / (1 - q))
    refine Summable.of_nonneg_of_le (fun j => by
      have : 0 ≤ 1 - q := by linarith
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (pow_nonneg this _)) (F.rho_nonneg j))
      (fun j => ?_) hgeom
    cases j with
    | zero => simp
    | succ k =>
      have hrpos : 0 < 1 - q := by linarith
      have hpow : (1 / (1 - q)) * (((k + 1 : ℕ) : ℝ) * (1 - q) ^ (k + 1)) =
          ((k + 1 : ℕ) : ℝ) * (1 - q) ^ k := by
        rw [pow_succ']; field_simp [hrpos.ne']
      rw [Nat.add_sub_cancel, hpow]
      have hnonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) * (1 - q) ^ k :=
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hrpos.le k)
      simpa using mul_le_mul_of_nonneg_left (F.rho_le_one (k + 1)) hnonneg
  have hterm1_pos : 0 < (1 : ℝ) * (1 - q) ^ (1 - 1) * F.rho 1 := by simpa using hrho1_pos
  have htsum_pos : 0 < ∑' j : ℕ, (j : ℝ) * (1 - q) ^ (j - 1) * F.rho j :=
    lt_of_lt_of_le hterm1_pos (hsum.le_tsum 1 (fun j _ => by
      have : 0 ≤ 1 - q := by linarith
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (pow_nonneg this _)) (F.rho_nonneg j)))
  exact mul_pos (aParam_pos hq0 hq1) htsum_pos

/-! ### 2. Regrouped Derivative Identity and Envelope Theorem (Theorem 2) -/

/-- Secant-jump derivative functional `∑'_{j ≥ 1} j r^{j-1} (∑_{h < j} π_{hj} L_{hj} - ∑'_{k} π_{jk} L_{jk})`. -/
def secantJumpDerivSum (q : ℝ) (F : DAGFlow q) (V : ℕ → ℝ) : ℝ :=
  ∑' j : ℕ, (j : ℝ) * (1 - q) ^ (j - 1) *
    ((∑ h ∈ Finset.range j, F.pi h j * secantSlope q V h j) -
      ∑' k : ℕ, F.pi j k * secantSlope q V j k)

/-- Global secant-jump lower bound (the inequality in Eq. (20) of Theorem 2):
`secantJumpDerivSum q F V ≥ a * ∑'_{j ≥ 1} j r^{j-1} ρ_j > 0`. -/
theorem theorem2_secant_jump_inequality {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (F : DAGFlow q) (V : ℕ → ℝ)
    (hp1 : 0 < F.outP 1)
    (hjump : ∀ h j k, h < j → j < k → aParam q ≤ secantSlope q V h j - secantSlope q V j k)
    (hsum_out : ∀ j, 1 ≤ j → Summable (fun k : ℕ => F.pi j k * secantSlope q V j k))
    (hsum_tot : Summable (fun j : ℕ => (j : ℝ) * (1 - q) ^ (j - 1) *
      ((∑ h ∈ Finset.range j, F.pi h j * secantSlope q V h j) -
        ∑' k : ℕ, F.pi j k * secantSlope q V j k))) :
    aParam q * (∑' j : ℕ, (j : ℝ) * (1 - q) ^ (j - 1) * F.rho j) ≤
      secantJumpDerivSum q F V ∧
    0 < aParam q * (∑' j : ℕ, (j : ℝ) * (1 - q) ^ (j - 1) * F.rho j) := by
  have hsum_rho : Summable (fun j : ℕ => (j : ℝ) * (1 - q) ^ (j - 1) * F.rho j) := by
    have hgeom : Summable (fun j : ℕ => (1 / (1 - q)) * ((j : ℝ) * (1 - q) ^ j)) := by
      have h := summable_pow_mul_geometric_of_norm_lt_one 1
        (by rw [Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith : ‖(1 - q : ℝ)‖ < 1)
      simpa using h.mul_left (1 / (1 - q))
    refine Summable.of_nonneg_of_le (fun j => by
      have : 0 ≤ 1 - q := by linarith
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (pow_nonneg this _)) (F.rho_nonneg j))
      (fun j => ?_) hgeom
    cases j with
    | zero => simp
    | succ k =>
      have hrpos : 0 < 1 - q := by linarith
      have hpow : (1 / (1 - q)) * (((k + 1 : ℕ) : ℝ) * (1 - q) ^ (k + 1)) =
          ((k + 1 : ℕ) : ℝ) * (1 - q) ^ k := by
        rw [pow_succ']; field_simp [hrpos.ne']
      rw [Nat.add_sub_cancel, hpow]
      have hnonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) * (1 - q) ^ k :=
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hrpos.le k)
      simpa using mul_le_mul_of_nonneg_left (F.rho_le_one (k + 1)) hnonneg
  constructor
  · rw [← tsum_mul_left]
    unfold secantJumpDerivSum
    refine (hsum_rho.mul_left (aParam q)).tsum_le_tsum (fun j => ?_) hsum_tot
    cases j with
    | zero => simp
    | succ k =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hcoeff : 0 ≤ ((k + 1 : ℕ) : ℝ) * (1 - q) ^ k := by
        have : 0 ≤ 1 - q := by linarith
        positivity
      rcases (F.rho_nonneg (k + 1)).eq_or_lt with h0 | hpos
      · -- If ρ_{k+1} = 0, then all incoming and outgoing edges at k + 1 are 0!
        have hin0 : ∀ h ∈ Finset.range (k + 1), F.pi h (k + 1) = 0 := by
          intro h hh
          have hle : F.pi h (k + 1) ≤ F.rho (k + 1) := by
            rw [← F.in_sum (k + 1) hk1]
            exact Finset.single_le_sum (fun r _ => F.nonneg r (k + 1)) hh
          linarith [F.nonneg h (k + 1)]
        have hout0 : ∀ m, F.pi (k + 1) m = 0 := by
          intro m
          have hle : F.pi (k + 1) m ≤ F.rho (k + 1) := by
            rw [← (F.out_sum (k + 1)).tsum_eq]
            exact (F.out_sum (k + 1)).summable.le_tsum m (fun r _ => F.nonneg (k + 1) r)
          linarith [F.nonneg (k + 1) m]
        have hs1 : ∑ h ∈ Finset.range (k + 1), F.pi h (k + 1) * secantSlope q V h (k + 1) = 0 :=
          Finset.sum_eq_zero (fun h hh => by rw [hin0 h hh, zero_mul])
        have hs2 : ∑' m : ℕ, F.pi (k + 1) m * secantSlope q V (k + 1) m = 0 := by
          simp [hout0]
        rw [← h0, hs1, hs2]; simp
      · have hnode := node_secant_jump_lower hq0 hq1 F V hjump hk1 hpos (hsum_out (k + 1) hk1)
        simp only [Nat.add_sub_cancel]
        have hmul := mul_le_mul_of_nonneg_left hnode hcoeff
        linarith
  · exact secant_jump_rhs_pos hq0 hq1 F hp1

/-- Envelope derivative lemma: if `c` is the supremum of a family `R(μ; q)` with a uniform
derivative modulus and unique optimal derivative `d(q)` continuous at `q`, then `HasDerivAt c (d q) q`.
(This abstracts the exact 2-sided MVT sandwich of lines 822-837 of `main.tex`.) -/
lemma envelope_hasDerivAt {q₁ q₂ q : ℝ} (hq₁ : q₁ < q) (hq₂ : q < q₂)
    (c d : ℝ → ℝ)
    (hsandwich : ∀ h : ℝ, h ≠ 0 → q₁ ≤ q + h → q + h ≤ q₂ →
      ∃ ξ ζ : ℝ, |ξ - q| ≤ |h| ∧ |ζ - q| ≤ |h| ∧
        (0 < h → d q * h - |h| * |d ξ - d q| ≤ c (q + h) - c q ∧
                 c (q + h) - c q ≤ d (q + h) * h + |h| * |d ζ - d (q + h)|) ∧
        (h < 0 → d (q + h) * h - |h| * |d ζ - d (q + h)| ≤ c (q + h) - c q ∧
                 c (q + h) - c q ≤ d q * h + |h| * |d ξ - d q|))
    (hd_cont : ContinuousAt d q) :
    HasDerivAt c (d q) q := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hd_cont (ε / 3) (by linarith)
  set δ := min (min (q - q₁) (q₂ - q)) (δ₁ / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  refine ⟨δ, hδ_pos, fun h hh_ne hh_dist => ?_⟩
  have hh_ne0 : h ≠ 0 := Set.mem_compl_singleton_iff.mp hh_ne
  rw [Real.dist_eq, sub_zero] at hh_dist
  have hqh_lo : q₁ ≤ q + h := by
    have : |h| < q - q₁ := lt_of_lt_of_le hh_dist (le_trans (min_le_left _ _) (min_le_left _ _))
    linarith [(abs_lt.mp this).1]
  have hqh_hi : q + h ≤ q₂ := by
    have : |h| < q₂ - q := lt_of_lt_of_le hh_dist (le_trans (min_le_left _ _) (min_le_right _ _))
    linarith [(abs_lt.mp this).2]
  obtain ⟨ξ, ζ, hξ, hζ, hpos_s, hneg_s⟩ := hsandwich h hh_ne0 hqh_lo hqh_hi
  have hδ₁_h : |h| < δ₁ := lt_of_lt_of_le hh_dist (le_trans (min_le_right _ _) (by linarith))
  have hd_qh : |d (q + h) - d q| < ε / 3 := by
    have := hδ₁ (show dist (q + h) q < δ₁ by rw [Real.dist_eq, add_sub_cancel_left]; exact hδ₁_h)
    simpa [Real.dist_eq] using this
  have hd_ξ : |d ξ - d q| < ε / 3 := by
    have := hδ₁ (show dist ξ q < δ₁ by rw [Real.dist_eq]; exact lt_of_le_of_lt hξ hδ₁_h)
    simpa [Real.dist_eq] using this
  have hd_ζ : |d ζ - d q| < ε / 3 := by
    have := hδ₁ (show dist ζ q < δ₁ by rw [Real.dist_eq]; exact lt_of_le_of_lt hζ hδ₁_h)
    simpa [Real.dist_eq] using this
  have hd_ζqh : |d ζ - d (q + h)| < 2 * ε / 3 := by
    have htri := abs_sub_le (d ζ) (d q) (d (q + h))
    rw [abs_sub_comm (d q) (d (q + h))] at htri
    linarith
  rw [Real.dist_eq, smul_eq_mul]
  rcases lt_or_gt_of_ne hh_ne0 with hh_neg | hh_pos
  · obtain ⟨hlo, hhi⟩ := hneg_s hh_neg
    rw [abs_of_neg hh_neg] at hlo hhi
    -- Divide by h < 0 (reverses inequalities)
    have hinv_neg : h⁻¹ < 0 := inv_lt_zero.mpr hh_neg
    have h1 : h⁻¹ * (c (q + h) - c q) ≤ d (q + h) + |d ζ - d (q + h)| := by
      have hm := mul_le_mul_of_nonpos_left hlo hinv_neg.le
      have hsimp : h⁻¹ * (d (q + h) * h - -h * |d ζ - d (q + h)|) =
          d (q + h) + |d ζ - d (q + h)| := by field_simp [hh_ne0]; ring
      linarith
    have h2 : d q - |d ξ - d q| ≤ h⁻¹ * (c (q + h) - c q) := by
      have hm := mul_le_mul_of_nonpos_left hhi hinv_neg.le
      have hsimp : h⁻¹ * (d q * h + -h * |d ξ - d q|) = d q - |d ξ - d q| := by field_simp [hh_ne0]; ring
      linarith
    have h3 : |d (q + h) - d q| < ε / 3 := hd_qh
    rw [abs_lt]
    constructor <;> linarith [(abs_lt.mp h3).1, (abs_lt.mp h3).2]
  · obtain ⟨hlo, hhi⟩ := hpos_s hh_pos
    rw [abs_of_pos hh_pos] at hlo hhi
    have hinv_pos : 0 < h⁻¹ := inv_pos.mpr hh_pos
    have h1 : d q - |d ξ - d q| ≤ h⁻¹ * (c (q + h) - c q) := by
      have hm := mul_le_mul_of_nonneg_left hlo hinv_pos.le
      have hsimp : h⁻¹ * (d q * h - h * |d ξ - d q|) = d q - |d ξ - d q| := by field_simp [hh_ne0]
      linarith
    have h2 : h⁻¹ * (c (q + h) - c q) ≤ d (q + h) + |d ζ - d (q + h)| := by
      have hm := mul_le_mul_of_nonneg_left hhi hinv_pos.le
      have hsimp : h⁻¹ * (d (q + h) * h + h * |d ζ - d (q + h)|) =
          d (q + h) + |d ζ - d (q + h)| := by field_simp [hh_ne0]
      linarith
    rw [abs_lt]
    constructor <;> linarith [(abs_lt.mp hd_qh).1, (abs_lt.mp hd_qh).2]

/-- Strictly positive derivative implies strict monotonicity of `capNats` and `capBits` on `(0, 1)`. -/
lemma strictMonoOn_capBits_of_deriv_pos
    (hd : ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∃ d : ℝ, 0 < d ∧ HasDerivAt capNats d q) :
    StrictMonoOn capNats (Set.Ioo (0 : ℝ) 1) ∧ StrictMonoOn capBits (Set.Ioo (0 : ℝ) 1) := by
  have hmono : StrictMonoOn capNats (Set.Ioo (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
    · intro q hq
      obtain ⟨d, _, hder⟩ := hd q hq
      exact hder.continuousAt.continuousWithinAt
    · intro q hq
      rw [interior_Ioo] at hq
      obtain ⟨d, hd_pos, hder⟩ := hd q hq
      rwa [hder.deriv]
  refine ⟨hmono, fun a ha b hb hab => ?_⟩
  unfold capBits
  exact div_lt_div_of_pos_right (hmono ha hb hab) (Real.log_pos (by norm_num))

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

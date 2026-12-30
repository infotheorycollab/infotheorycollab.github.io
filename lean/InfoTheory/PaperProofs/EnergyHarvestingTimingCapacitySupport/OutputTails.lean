import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.Defs
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.BellmanMargin
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.RefinementAndAttainment
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.UniformTails

/-!
# Section V-A, Theorem 3: Three-Regime Optimal Output Tails

This file proves Theorem 3 (`thm:tails`):
For every `q ∈ (0, 1)` with unique optimal output law `p*`:
1. If `c < a` (which holds for every `q ≥ 1/2`), there exist `A ≥ 1` and `C > 0` such that
   `A e^{-c t} (1 - C t e^{-(a - c) t}) ≤ p*_t < A e^{-c t}` for all sufficiently large `t`
   (and `p*_t = A e^{-c t} (1 - O(t e^{-(a - c) t}))`).
2. If `c = a`, there exist `0 < b₀ ≤ B₀` such that `b₀ r^t ≤ p*_t ≤ B₀ t ln(t + 1) r^t` for `t ≥ 2`.
3. If `c > a`, there exist `0 < b₀ ≤ B₀` such that `b₀ r^t ≤ p*_t ≤ B₀ r^t` for `t ≥ 1`.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-! ### 1. Elementary Helper: `binEnt v ≤ v * (ln(1/v) + 1)` on `(0, 1)` -/

lemma binEnt_le_mul_log_inv_add_one {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    binEnt v ≤ v * (Real.log (1 / v) + 1) := by
  have h1v : 0 < 1 - v := by linarith
  -- -(1 - v) ln(1 - v) ≤ v from ln(1/(1 - v)) ≤ 1/(1 - v) - 1 = v / (1 - v)
  have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos h1v)
  rw [one_div, Real.log_inv] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog h1v.le
  have hsimp : (1 - v) * ((1 - v)⁻¹ - 1) = v := by field_simp [h1v.ne']; ring
  rw [hsimp] at hmul
  unfold binEnt negMulLog
  rw [one_div, Real.log_inv]
  linarith

/-- `v ↦ v * (ln(1/v) + 1)` is monotone increasing on `(0, 1]`. -/
lemma mul_log_inv_add_one_mono {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1) :
    u * (Real.log (1 / u) + 1) ≤ v * (Real.log (1 / v) + 1) := by
  rcases huv.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn (fun x => x * (Real.log (1 / x) + 1)) (Set.Icc u v) := by
      refine ContinuousOn.mul continuousOn_id ?_
      refine ContinuousOn.add ?_ continuousOn_const
      exact Real.continuousOn_log.comp (continuousOn_const.div continuousOn_id
        (fun x hx => (lt_of_lt_of_le hu hx.1).ne'))
        (fun x hx => (div_pos one_pos (lt_of_lt_of_le hu hx.1)).ne')
    have hderiv : ∀ x ∈ Set.Ioo u v,
        HasDerivAt (fun t => t * (Real.log (1 / t) + 1)) (Real.log (1 / x)) x := by
      intro x hx
      have hxpos : 0 < x := lt_trans hu hx.1
      have h1 : HasDerivAt (fun t => -Real.log t + 1) (-(x⁻¹)) x :=
        (Real.hasDerivAt_log hxpos.ne').neg.add_const 1
      have h2 := (hasDerivAt_id x).mul h1
      have heq : (fun t => t * (Real.log (1 / t) + 1)) = id * (fun t => -Real.log t + 1) := by
        ext t; simp [one_div, Real.log_inv]
      rw [heq]
      convert h2 using 1
      simp only [id_eq, one_div, Real.log_inv]
      field_simp [hxpos.ne']
      ring
    have hnonneg : ∀ x ∈ Set.Ioo u v, 0 ≤ Real.log (1 / x) := by
      intro x hx
      have hxpos : 0 < x := lt_trans hu hx.1
      have hxle1 : x ≤ 1 := le_trans hx.2.le hv
      exact Real.log_nonneg ((one_le_div hxpos).mpr hxle1)
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u v) hcont
      (fun x hx => (hderiv x (by simpa [interior_Icc] using hx)).hasDerivWithinAt)
      (fun x hx => hnonneg x (by simpa [interior_Icc] using hx))
      (Set.left_mem_Icc.mpr huv) (Set.right_mem_Icc.mpr huv) huv

/-! ### 2. Universal Lower Bound `p*_t ≥ b₀ r^t` (All Three Regimes) -/

/-- Universal lower bound across all three regimes: `p*_t ≥ b₀ r^t` for all `t ≥ 1`. -/
lemma optimal_tail_universal_lower {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (Fstar : DAGFlow q) (V : ℕ → ℝ)
    (hfull : ∀ t, 1 ≤ t → 0 < Fstar.outP t)
    (hslack : ∀ i j, i < j → 0 ≤ edgeSlack q V (zPotential (capNats q) Fstar.outP) i j)
    (htight : ∀ i j, i < j → 0 < Fstar.pi i j →
      edgeSlack q V (zPotential (capNats q) Fstar.outP) i j = 0) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ t : ℕ, 1 ≤ t → b₀ * xGrid q t ≤ Fstar.outP t := by
  have hc_pos : 0 < capNats q := by
    have hlb := (capNats_bounds hq0 hq1).1
    exact lt_of_lt_of_le (div_pos (Real.log_pos (by norm_num)) (by positivity)) hlb
  have hrpos : 0 < 1 - q := by linarith
  have hec_gt1 : 1 < Real.exp (capNats q) := Real.one_lt_exp_iff.mpr hc_pos
  set b₀ := min ((1 / 2 : ℝ) * q / (1 - q))
    (((1 / 2 : ℝ) * (1 - (1 - q) ^ 2) / (1 - q)) * (Real.exp (capNats q) - 1) /
      Real.exp (Real.log 2 / q))
  have hb₀_pos : 0 < b₀ := by
    have h1 : 0 < 1 - (1 - q) ^ 2 := by nlinarith
    have h2 : 0 < Real.exp (capNats q) - 1 := by linarith
    exact lt_min (by positivity) (by positivity)
  refine ⟨b₀, hb₀_pos, fun t ht => ?_⟩
  by_cases hbig : (1 / 2 : ℝ) * q * xGrid q (t - 1) ≤ Fstar.outP t
  · have hxt : xGrid q t = (1 - q) * xGrid q (t - 1) := by
      unfold xGrid
      conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
    have h1 : b₀ * xGrid q t ≤ ((1 / 2 : ℝ) * q / (1 - q)) * ((1 - q) * xGrid q (t - 1)) := by
      rw [← hxt]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) (xGrid_pos hq1 t).le
    have h2 : ((1 / 2 : ℝ) * q / (1 - q)) * ((1 - q) * xGrid q (t - 1)) =
        (1 / 2 : ℝ) * q * xGrid q (t - 1) := by field_simp [hrpos.ne']
    linarith
  · push_neg at hbig
    -- Since p*_t = ∑_{i < t} π*_{it} w_{it} ≥ q r^{t-1} ρ*_t, we have ρ*_t < 1/2
    have hrho_lt : Fstar.rho t < 1 / 2 := by
      have hge : q * xGrid q (t - 1) * Fstar.rho t ≤ Fstar.outP t := by
        rw [← Fstar.in_sum t ht, Finset.mul_sum]
        unfold DAGFlow.outP
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hit : i < t := Finset.mem_range.mp hi
        have hxi : xGrid q (t - 1) ≤ xGrid q i := by
          rcases (show i ≤ t - 1 by omega).eq_or_lt with rfl | hlt
          · exact le_rfl
          · exact (xGrid_strictAnti hq0 hq1 hlt).le
        have hstep : xGrid q (t - 1) - xGrid q t = q * xGrid q (t - 1) := by
          unfold xGrid
          have htpow : (1 - q) ^ t = (1 - q) * (1 - q) ^ (t - 1) := by
            conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
          rw [htpow]; ring
        have hw : q * xGrid q (t - 1) ≤ edgeWeight q i t := by unfold edgeWeight; linarith
        nlinarith [Fstar.nonneg i t]
      nlinarith [mul_pos hq0 (xGrid_pos hq1 (t - 1))]
    -- Cut identity at t: ∑_{i < t} (ρ_i - ∑_{j ≤ t} π_{ij}) = 1 - ρ_t > 1/2
    have hcut_gt : (1 / 2 : ℝ) < ∑ i ∈ Finset.range t, (Fstar.rho i - ∑ j ∈ Finset.range (t + 1), Fstar.pi i j) := by
      -- Prove ∑_{i ≤ t} (ρ_i - ∑_{j ≤ t} π_{ij}) = 1, and the i = t term is ρ_t!
      have hcut_all : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1),
          (Fstar.rho i - ∑ j ∈ Finset.range (n + 1), Fstar.pi i j) = 1 := by
        intro n
        induction n with
        | zero => simp [Fstar.rho_zero, Fstar.upper 0 0 le_rfl]
        | succ m ih =>
          rw [Finset.sum_range_succ]
          have h1 : ∑ i ∈ Finset.range (m + 1),
              (Fstar.rho i - ∑ j ∈ Finset.range (m + 2), Fstar.pi i j) =
              (∑ i ∈ Finset.range (m + 1), (Fstar.rho i - ∑ j ∈ Finset.range (m + 1), Fstar.pi i j)) -
              ∑ i ∈ Finset.range (m + 1), Fstar.pi i (m + 1) := by
            have hsub : ∀ i ∈ Finset.range (m + 1),
                Fstar.rho i - ∑ j ∈ Finset.range (m + 2), Fstar.pi i j =
                (Fstar.rho i - ∑ j ∈ Finset.range (m + 1), Fstar.pi i j) - Fstar.pi i (m + 1) := by
              intro i _; rw [Finset.sum_range_succ]; ring
            rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib]
          rw [h1, ih, Fstar.in_sum (m + 1) (by omega)]
          have hz : ∑ j ∈ Finset.range (m + 2), Fstar.pi (m + 1) j = 0 :=
            Finset.sum_eq_zero (fun j hj => Fstar.upper (m + 1) j (by have := Finset.mem_range.mp hj; omega))
          linarith
      have hct := hcut_all t
      rw [Finset.sum_range_succ] at hct
      have hzt : ∑ j ∈ Finset.range (t + 1), Fstar.pi t j = 0 :=
        Finset.sum_eq_zero (fun j hj => Fstar.upper t j (by have := Finset.mem_range.mp hj; omega))
      linarith
    -- For every j > t that has an active edge (i, j) with i < t, local insertion gives:
    -- p*_j ≤ p*_t * exp((ln 2)/q - c (j - t))!
    have hstraddle : ∀ j : ℕ, t < j →
        ∑ i ∈ Finset.range t, Fstar.pi i j * edgeWeight q i j ≤
          Fstar.outP t * Real.exp (Real.log 2 / q - capNats q * ((j - t : ℕ) : ℝ)) := by
      intro j htj
      by_cases hex : ∃ i ∈ Finset.range t, 0 < Fstar.pi i j
      · obtain ⟨i₀, hi₀_mem, hi₀_pos⟩ := hex
        have hi₀t : i₀ < t := Finset.mem_range.mp hi₀_mem
        have hins := local_insertion_bound hq0 hq1 V (zPotential (capNats q) Fstar.outP) hi₀t htj
          (htight i₀ j (lt_trans hi₀t htj) hi₀_pos)
          (hslack i₀ t hi₀t) (hslack t j htj)
        obtain ⟨hu_ge, hu_lt1, hz_diff⟩ := hins
        set u := edgeWeight q i₀ t / edgeWeight q i₀ j
        have hu_pos : 0 < u := lt_of_lt_of_le hq0 hu_ge
        have hz_le : zPotential (capNats q) Fstar.outP t - zPotential (capNats q) Fstar.outP j ≤
            Real.log 2 / q := by
          calc zPotential (capNats q) Fstar.outP t - zPotential (capNats q) Fstar.outP j
              ≤ binEnt u / u := hz_diff
            _ ≤ Real.log 2 / u := div_le_div_of_nonneg_right (binEnt_le_log2 hu_pos.le hu_lt1.le) hu_pos.le
            _ ≤ Real.log 2 / q := div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le hq0 hu_ge
        have hcast_sub : ((j - t : ℕ) : ℝ) = (j : ℝ) - (t : ℝ) := by
          rw [Nat.cast_sub htj.le]
        have hpj_le : Fstar.outP j ≤
            Fstar.outP t * Real.exp (Real.log 2 / q - capNats q * ((j - t : ℕ) : ℝ)) := by
          have hlog : Real.log (Fstar.outP j) ≤
              Real.log (Fstar.outP t) + (Real.log 2 / q - capNats q * ((j - t : ℕ) : ℝ)) := by
            unfold zPotential at hz_le; rw [hcast_sub]; linarith
          have hexp := Real.exp_le_exp.mpr hlog
          rw [Real.exp_log (hfull j (by omega)), Real.exp_add, Real.exp_log (hfull t ht)] at hexp
          exact hexp
        have hsub_sum : ∑ i ∈ Finset.range t, Fstar.pi i j * edgeWeight q i j ≤ Fstar.outP j := by
          unfold DAGFlow.outP
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono htj.le) (fun i hi _ =>
            mul_nonneg (Fstar.nonneg i j) (edgeWeight_pos hq0 hq1 (Finset.mem_range.mp hi)).le)
        linarith
      · push_neg at hex
        have h0 : ∑ i ∈ Finset.range t, Fstar.pi i j * edgeWeight q i j = 0 := by
          refine Finset.sum_eq_zero (fun i hi => ?_)
          have := le_antisymm (hex i hi) (Fstar.nonneg i j)
          simp [this]
        rw [h0]
        exact mul_nonneg (hfull t ht).le (Real.exp_pos _).le
    -- For every M, ∑_{i < t} ∑_{j ∈ Ico (t+1) (t+1+M)} π_{ij} (1 - r^2) r^{t-1}
    -- ≤ ∑_{j ∈ Ico (t+1) (t+1+M)} ∑_{i < t} π_{ij} w_{ij}
    -- ≤ p*_t * exp((ln 2)/q) / (e^c - 1)
    have hgeom_c : HasSum (fun k : ℕ => Real.exp (-capNats q * ((k + 1 : ℕ) : ℝ)))
        (1 / (Real.exp (capNats q) - 1)) := by
      have hr_c : 0 ≤ Real.exp (-capNats q) := (Real.exp_pos _).le
      have hr_lt1 : Real.exp (-capNats q) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hg := (hasSum_geometric_of_lt_one hr_c hr_lt1).mul_left (Real.exp (-capNats q))
      have heq : (fun k : ℕ => Real.exp (-capNats q * ((k + 1 : ℕ) : ℝ))) =
          fun k => Real.exp (-capNats q) * (Real.exp (-capNats q)) ^ k := by
        ext k
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; push_cast; ring
      rw [heq]
      convert hg using 1
      rw [Real.exp_neg]
      field_simp [(Real.exp_pos (capNats q)).ne', (show Real.exp (capNats q) - 1 ≠ 0 by linarith)]
    have hfin_le : ∀ M : ℕ,
        (1 - (1 - q) ^ 2) * xGrid q (t - 1) *
          (∑ i ∈ Finset.range t, ∑ j ∈ Finset.Ico (t + 1) (t + 1 + M), Fstar.pi i j) ≤
        Fstar.outP t * Real.exp (Real.log 2 / q) / (Real.exp (capNats q) - 1) := by
      intro M
      have hcomm : (1 - (1 - q) ^ 2) * xGrid q (t - 1) *
            (∑ i ∈ Finset.range t, ∑ j ∈ Finset.Ico (t + 1) (t + 1 + M), Fstar.pi i j) =
          ∑ j ∈ Finset.Ico (t + 1) (t + 1 + M),
            (1 - (1 - q) ^ 2) * xGrid q (t - 1) * (∑ i ∈ Finset.range t, Fstar.pi i j) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      rw [hcomm]
      have h1 : ∑ j ∈ Finset.Ico (t + 1) (t + 1 + M),
            (1 - (1 - q) ^ 2) * xGrid q (t - 1) * (∑ i ∈ Finset.range t, Fstar.pi i j) ≤
          ∑ j ∈ Finset.Ico (t + 1) (t + 1 + M),
            ∑ i ∈ Finset.range t, Fstar.pi i j * edgeWeight q i j := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        have htj : t < j := (Finset.mem_Ico.mp hj).1
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hit : i < t := Finset.mem_range.mp hi
        have hxi : xGrid q (t - 1) ≤ xGrid q i := by
          rcases (show i ≤ t - 1 by omega).eq_or_lt with rfl | hlt
          · exact le_rfl
          · exact (xGrid_strictAnti hq0 hq1 hlt).le
        have hxj : xGrid q j ≤ xGrid q (t + 1) := by
          rcases (show t + 1 ≤ j by omega).eq_or_lt with rfl | hlt
          · exact le_rfl
          · exact (xGrid_strictAnti hq0 hq1 hlt).le
        have hgap : (1 - (1 - q) ^ 2) * xGrid q (t - 1) = xGrid q (t - 1) - xGrid q (t + 1) := by
          unfold xGrid
          conv_rhs => rw [show t + 1 = (t - 1) + 2 by omega, pow_add]
          ring
        have hw : (1 - (1 - q) ^ 2) * xGrid q (t - 1) ≤ edgeWeight q i j := by
          unfold edgeWeight; linarith
        nlinarith [Fstar.nonneg i j]
      have h2 : ∑ j ∈ Finset.Ico (t + 1) (t + 1 + M),
            ∑ i ∈ Finset.range t, Fstar.pi i j * edgeWeight q i j ≤
          ∑ j ∈ Finset.Ico (t + 1) (t + 1 + M),
            Fstar.outP t * Real.exp (Real.log 2 / q - capNats q * ((j - t : ℕ) : ℝ)) :=
        Finset.sum_le_sum (fun j hj => hstraddle j (Finset.mem_Ico.mp hj).1)
      have h3 : ∑ j ∈ Finset.Ico (t + 1) (t + 1 + M),
            Fstar.outP t * Real.exp (Real.log 2 / q - capNats q * ((j - t : ℕ) : ℝ)) =
          Fstar.outP t * Real.exp (Real.log 2 / q) *
            ∑ k ∈ Finset.range M, Real.exp (-capNats q * ((k + 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
        have hsub : t + 1 + M - (t + 1) = M := by omega
        rw [hsub]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        have hk : t + 1 + k - t = k + 1 := by omega
        rw [hk, sub_eq_add_neg, Real.exp_add]; ring
      have h4 : ∑ k ∈ Finset.range M, Real.exp (-capNats q * ((k + 1 : ℕ) : ℝ)) ≤
          1 / (Real.exp (capNats q) - 1) := by
        rw [← hgeom_c.tsum_eq]
        exact hgeom_c.summable.sum_le_tsum _ (fun k _ => (Real.exp_pos _).le)
      have h5 : Fstar.outP t * Real.exp (Real.log 2 / q) *
            (∑ k ∈ Finset.range M, Real.exp (-capNats q * ((k + 1 : ℕ) : ℝ))) ≤
          Fstar.outP t * Real.exp (Real.log 2 / q) / (Real.exp (capNats q) - 1) := by
        have hmul := mul_le_mul_of_nonneg_left h4 (mul_nonneg (hfull t ht).le (Real.exp_pos (Real.log 2 / q)).le)
        rwa [mul_one_div] at hmul
      linarith
    -- Let M → ∞: ∑_{j ∈ Ico (t+1) (t+1+M)} π_{ij} → ρ_i - ∑_{j ≤ t} π_{ij}
    have htend : Tendsto
        (fun M => (1 - (1 - q) ^ 2) * xGrid q (t - 1) *
          (∑ i ∈ Finset.range t, ∑ j ∈ Finset.Ico (t + 1) (t + 1 + M), Fstar.pi i j))
        atTop (𝓝 ((1 - (1 - q) ^ 2) * xGrid q (t - 1) *
          (∑ i ∈ Finset.range t, (Fstar.rho i - ∑ j ∈ Finset.range (t + 1), Fstar.pi i j)))) := by
      refine tendsto_const_nhds.mul (tendsto_finset_sum _ (fun i _ => ?_))
      have ht1 := (Fstar.out_sum i).tendsto_sum_nat.comp (tendsto_add_atTop_nat (t + 1))
      have ht2 := ht1.sub (tendsto_const_nhds (x := ∑ j ∈ Finset.range (t + 1), Fstar.pi i j))
      refine ht2.congr (fun M => ?_)
      have hcomm : M + (t + 1) = t + 1 + M := by omega
      dsimp only [Function.comp_apply]
      rw [hcomm]
      have hsplit := Finset.sum_range_add_sum_Ico (Fstar.pi i) (show t + 1 ≤ t + 1 + M by omega)
      linarith
    have hlim := le_of_tendsto htend (Eventually.of_forall hfin_le)
    have hcoeff_pos : 0 < (1 - (1 - q) ^ 2) * xGrid q (t - 1) :=
      mul_pos (by nlinarith) (xGrid_pos hq1 (t - 1))
    have hcomb : (1 / 2 : ℝ) * (1 - (1 - q) ^ 2) * xGrid q (t - 1) ≤
        Fstar.outP t * Real.exp (Real.log 2 / q) / (Real.exp (capNats q) - 1) := by
      have h1 : (1 - (1 - q) ^ 2) * xGrid q (t - 1) * (1 / 2 : ℝ) <
          (1 - (1 - q) ^ 2) * xGrid q (t - 1) *
            ∑ i ∈ Finset.range t, (Fstar.rho i - ∑ j ∈ Finset.range (t + 1), Fstar.pi i j) :=
        mul_lt_mul_of_pos_left hcut_gt hcoeff_pos
      linarith
    have hxt : xGrid q t = (1 - q) * xGrid q (t - 1) := by
      unfold xGrid; conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
    have htarget : (((1 / 2 : ℝ) * (1 - (1 - q) ^ 2) / (1 - q)) * (Real.exp (capNats q) - 1) /
        Real.exp (Real.log 2 / q)) * xGrid q t ≤ Fstar.outP t := by
      rw [hxt]
      have h1 : (((1 / 2 : ℝ) * (1 - (1 - q) ^ 2) / (1 - q)) * (Real.exp (capNats q) - 1) /
          Real.exp (Real.log 2 / q)) * ((1 - q) * xGrid q (t - 1)) =
          ((1 / 2 : ℝ) * (1 - (1 - q) ^ 2) * xGrid q (t - 1)) * (Real.exp (capNats q) - 1) /
            Real.exp (Real.log 2 / q) := by field_simp [hrpos.ne', (Real.exp_pos _).ne']
      rw [h1, div_le_iff₀ (Real.exp_pos _)]
      have h2 := (le_div_iff₀ (show 0 < Real.exp (capNats q) - 1 by linarith)).mp hcomb
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (xGrid_pos hq1 t).le) htarget

/-! ### 3. Recurrence for `y_t = p*_t / r^t` and Three-Regime Output Tails (Theorem 3) -/

/-- Step recurrence for `z_{t-1} - z_t` when `y_t = p*_t / r^t > e / r` (Eq. (23)-(24)). -/
lemma z_step_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (Fstar : DAGFlow q) (V : ℕ → ℝ)
    (hfull : ∀ t, 1 ≤ t → 0 < Fstar.outP t)
    (hslack : ∀ i j, i < j → 0 ≤ edgeSlack q V (zPotential (capNats q) Fstar.outP) i j)
    (htight : ∀ i j, i < j → 0 < Fstar.pi i j →
      edgeSlack q V (zPotential (capNats q) Fstar.outP) i j = 0) :
    let Y₀ := Real.exp 1 / (1 - q)
    let K₁ := 4 / (1 - q)
    ∀ t : ℕ, 2 ≤ t → Y₀ < Fstar.outP t / xGrid q t →
      zPotential (capNats q) Fstar.outP (t - 1) - zPotential (capNats q) Fstar.outP t ≤
        K₁ * Real.log (Fstar.outP t / xGrid q t) / (Fstar.outP t / xGrid q t) := by
  intro Y₀ K₁ t ht hy_gt
  have hrpos : 0 < 1 - q := by linarith
  set y := Fstar.outP t / xGrid q t
  have hy_pos : 0 < y := div_pos (hfull t (by omega)) (xGrid_pos hq1 t)
  -- Find active edge (i, t) with r^i ≥ p*_t
  have hex_i : ∃ i < t, 0 < Fstar.pi i t ∧ Fstar.outP t ≤ xGrid q i := by
    by_contra hall; push_neg at hall
    have hex_pos : ∃ i ∈ Finset.range t, 0 < Fstar.pi i t := by
      by_contra hnone; push_neg at hnone
      have h0 : Fstar.outP t = 0 := by
        unfold DAGFlow.outP
        exact Finset.sum_eq_zero (fun i hi => by
          rw [le_antisymm (hnone i hi) (Fstar.nonneg i t), zero_mul])
      linarith [hfull t (by omega)]
    obtain ⟨i₀, hi₀_mem, hi₀_pos⟩ := hex_pos
    have hstrict : Fstar.outP t < ∑ i ∈ Finset.range t, Fstar.pi i t * Fstar.outP t := by
      unfold DAGFlow.outP
      refine Finset.sum_lt_sum (fun i hi => ?_) ⟨i₀, hi₀_mem, ?_⟩
      · rcases (Fstar.nonneg i t).eq_or_lt with h0 | hpos
        · rw [← h0]; simp
        · have hlt := lt_of_le_of_lt (edgeWeight_le_xGrid hq1 i t) (hall i (Finset.mem_range.mp hi) hpos)
          exact (mul_lt_mul_of_pos_left hlt hpos).le
      · have hlt := lt_of_le_of_lt (edgeWeight_le_xGrid hq1 i₀ t) (hall i₀ (Finset.mem_range.mp hi₀_mem) hi₀_pos)
        exact mul_lt_mul_of_pos_left hlt hi₀_pos
    rw [← Finset.sum_mul, Fstar.in_sum t (by omega)] at hstrict
    nlinarith [Fstar.rho_le_one t, hfull t (by omega)]
  obtain ⟨i, hit, hpi_pos, hp_le_xi⟩ := hex_i
  -- Since y = p*_t / r^t > e / r, r^{t - i} ≤ 1/y < r / e < r, so i < t - 1!
  have hrti_le : xGrid q (t - i) ≤ 1 / y := by
    have h1 : xGrid q t = xGrid q i * xGrid q (t - i) := by
      unfold xGrid; rw [← pow_add, show i + (t - i) = t by omega]
    have h2 : xGrid q t / xGrid q i = xGrid q (t - i) := by
      rw [h1, mul_div_cancel_left₀ _ (xGrid_pos hq1 i).ne']
    rw [← h2]; unfold y
    rw [one_div, inv_div]
    exact div_le_div_of_nonneg_left (xGrid_pos hq1 t).le (hfull t (by omega)) hp_le_xi
  have hi_lt_tm1 : i < t - 1 := by
    by_contra hge; push_neg at hge
    have heq : t - i = 1 := by omega
    rw [heq] at hrti_le
    simp only [xGrid, pow_one] at hrti_le
    have he1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1y : 1 / y < (1 - q) / Real.exp 1 := by
      have h1 : Real.exp 1 / (1 - q) < y := hy_gt
      have h2 := one_div_lt_one_div_of_lt (div_pos (Real.exp_pos 1) hrpos) h1
      simpa [one_div_div] using h2
    have h3 : (1 - q) / Real.exp 1 < 1 - q := (div_lt_iff₀ (Real.exp_pos 1)).mpr (by nlinarith)
    linarith
  -- Insert t - 1 into (i, t)
  have hins := local_insertion_bound hq0 hq1 V (zPotential (capNats q) Fstar.outP)
    hi_lt_tm1 (show t - 1 < t by omega)
    (htight i t hit hpi_pos) (hslack i (t - 1) hi_lt_tm1) (hslack (t - 1) t (by omega))
  set u := edgeWeight q i (t - 1) / edgeWeight q i t
  have hu_lt1 : u < 1 := hins.2.1
  have h1u_pos : 0 < 1 - u := by linarith
  -- Bound 1 - u ≤ 1 / ((1 - q) * y) < 1 / e
  have h1u_le : 1 - u ≤ 1 / ((1 - q) * y) := by
    have h1u_eq : 1 - u = edgeWeight q (t - 1) t / edgeWeight q i t := by
      unfold u; field_simp [(edgeWeight_pos hq0 hq1 hit).ne']; unfold edgeWeight; ring
    rw [h1u_eq]
    have hnum : edgeWeight q (t - 1) t = q * xGrid q (t - 1) := by
      unfold edgeWeight xGrid
      have htpow : (1 - q) ^ t = (1 - q) * (1 - q) ^ (t - 1) := by
        conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
      rw [htpow]; ring
    have hden : (1 - (1 - q) ^ 2) * xGrid q i ≤ edgeWeight q i t := by
      have h1 : xGrid q t ≤ xGrid q (i + 2) := by
        rcases (show i + 2 ≤ t by omega).eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact (xGrid_strictAnti hq0 hq1 hlt).le
      have h2 : xGrid q i - xGrid q (i + 2) = (1 - (1 - q) ^ 2) * xGrid q i := by
        unfold xGrid; rw [pow_add]; ring
      unfold edgeWeight; linarith
    have hxtm1 : xGrid q (t - 1) = xGrid q t / (1 - q) := by
      unfold xGrid
      have htpow : (1 - q) ^ t = (1 - q) * (1 - q) ^ (t - 1) := by
        conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
      rw [htpow]; field_simp [hrpos.ne']
    have hfac : q / (1 - (1 - q) ^ 2) = 1 / (2 - q) := by
      have hne : 1 - (1 - q) ^ 2 = q * (2 - q) := by ring
      rw [hne]; field_simp [hq0.ne', (show 2 - q ≠ 0 by linarith)]
    have h2q : (1 : ℝ) ≤ 2 - q := by linarith
    calc edgeWeight q (t - 1) t / edgeWeight q i t
        ≤ (q * xGrid q (t - 1)) / ((1 - (1 - q) ^ 2) * xGrid q i) := by
          rw [hnum]
          exact div_le_div_of_nonneg_left (mul_nonneg hq0.le (xGrid_pos hq1 _).le)
            (mul_pos (by nlinarith) (xGrid_pos hq1 i)) hden
      _ = (q / (1 - (1 - q) ^ 2)) * (xGrid q (t - 1) / xGrid q i) := by
          rw [mul_div_mul_comm]
      _ ≤ 1 * (xGrid q (t - 1) / xGrid q i) := by
          rw [hfac]
          exact mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr h2q)
            (div_nonneg (xGrid_pos hq1 _).le (xGrid_pos hq1 i).le)
      _ = xGrid q t / ((1 - q) * xGrid q i) := by
          rw [one_mul, hxtm1, div_div]
      _ ≤ xGrid q t / ((1 - q) * Fstar.outP t) :=
          div_le_div_of_nonneg_left (xGrid_pos hq1 t).le (mul_pos hrpos (hfull t (by omega)))
            (mul_le_mul_of_nonneg_left hp_le_xi hrpos.le)
      _ = 1 / ((1 - q) * y) := by
          unfold y; field_simp [hrpos.ne', (hfull t (by omega)).ne', (xGrid_pos hq1 t).ne']
  have h1ry_lt : 1 / ((1 - q) * y) < 1 / Real.exp 1 := by
    have h1 : Real.exp 1 < (1 - q) * y := by
      have := (div_lt_iff₀ hrpos).mp hy_gt; linarith
    exact one_div_lt_one_div_of_lt (Real.exp_pos 1) h1
  have hu_gt_half : (1 / 2 : ℝ) < u := by
    have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1e : 1 / Real.exp 1 < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) he2
    linarith
  have hbin_sym : binEnt u = binEnt (1 - u) := (binEnt_symm u).symm
  have hbin_le1 : binEnt (1 - u) ≤ (1 - u) * (Real.log (1 / (1 - u)) + 1) :=
    binEnt_le_mul_log_inv_add_one h1u_pos (by linarith)
  have hbin_le2 : (1 - u) * (Real.log (1 / (1 - u)) + 1) ≤
      (1 / ((1 - q) * y)) * (Real.log ((1 - q) * y) + 1) := by
    have hle1 : 1 / ((1 - q) * y) ≤ 1 := by
      have : 1 / Real.exp 1 < 1 := by
        rw [div_lt_one (Real.exp_pos 1)]; linarith [Real.add_one_le_exp (1 : ℝ)]
      linarith
    have hm := mul_log_inv_add_one_mono h1u_pos h1u_le hle1
    simpa [one_div_one_div] using hm
  -- Since (1 - q) * y > e, log((1 - q) * y) + 1 ≤ 2 * log((1 - q) * y) ≤ 2 * log y!
  have hlog_ry_gt1 : 1 < Real.log ((1 - q) * y) := by
    have h1 : Real.exp 1 < (1 - q) * y := by
      have := (div_lt_iff₀ hrpos).mp hy_gt; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log ((1 - q) * y) := Real.log_lt_log (Real.exp_pos 1) h1
  have hlog_ry_le : Real.log ((1 - q) * y) ≤ Real.log y :=
    Real.log_le_log (mul_pos hrpos hy_pos) (by nlinarith)
  have hfinal : binEnt u / u ≤ K₁ * Real.log y / y := by
    rw [hbin_sym]
    calc binEnt (1 - u) / u
        ≤ binEnt (1 - u) / (1 / 2 : ℝ) :=
          div_le_div_of_nonneg_left (binEnt_nonneg h1u_pos.le (by linarith)) (by norm_num) hu_gt_half.le
      _ = 2 * binEnt (1 - u) := by ring
      _ ≤ 2 * ((1 / ((1 - q) * y)) * (Real.log ((1 - q) * y) + 1)) := by linarith
      _ ≤ 2 * ((1 / ((1 - q) * y)) * (2 * Real.log y)) := by
          have hpos : 0 ≤ 1 / ((1 - q) * y) := by positivity
          nlinarith
      _ = K₁ * Real.log y / y := by
          unfold K₁
          field_simp [hrpos.ne', hy_pos.ne']
          ring
  exact le_trans hins.2.2 hfinal

set_option maxHeartbeats 800000 in
/-- **Theorem 3 (`thm:tails`): Three-Regime Optimal Output Tails.** -/
theorem theorem3_three_regime_output_tails {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (Fstar : DAGFlow q) (V : ℕ → ℝ)
    (hfull : ∀ t, 1 ≤ t → 0 < Fstar.outP t)
    (hzt : ∀ t, 1 ≤ t → (1 - xGrid q t) * zPotential (capNats q) Fstar.outP t ≤
      binEnt (xGrid q t) + xGrid q t * geomEnt q + capNats q * xGrid q t * ((t : ℝ) + 1 / q))
    (hlimsup : Filter.limsup (fun t => zPotential (capNats q) Fstar.outP t) atTop ≤ 0)
    (hslack : ∀ i j, i < j → 0 ≤ edgeSlack q V (zPotential (capNats q) Fstar.outP) i j)
    (htight : ∀ i j, i < j → 0 < Fstar.pi i j →
      edgeSlack q V (zPotential (capNats q) Fstar.outP) i j = 0)
    (htight_out : ∀ i, 1 ≤ i → ∃ l, i < l ∧ 0 < Fstar.pi i l)
    (hcap_lt_log2 : capNats q < Real.log 2) :
    -- q ≥ 1/2 implies c < a
    (1 / 2 ≤ q → capNats q < aParam q) ∧
    -- Regime 1: c < a
    (capNats q < aParam q →
      ∃ (A C : ℝ) (t₀ : ℕ), 1 ≤ A ∧ 0 < C ∧
        ∀ t : ℕ, t₀ ≤ t →
          A * Real.exp (-capNats q * (t : ℝ)) * (1 - C * (t : ℝ) * Real.exp (-(aParam q - capNats q) * (t : ℝ))) ≤
            Fstar.outP t ∧
          Fstar.outP t < A * Real.exp (-capNats q * (t : ℝ))) ∧
    -- Regime 2: c = a
    (capNats q = aParam q →
      ∃ b₀ B₀ : ℝ, 0 < b₀ ∧ b₀ ≤ B₀ ∧
        ∀ t : ℕ, 2 ≤ t →
          b₀ * xGrid q t ≤ Fstar.outP t ∧
          Fstar.outP t ≤ B₀ * (t : ℝ) * Real.log ((t : ℝ) + 1) * xGrid q t) ∧
    -- Regime 3: c > a
    (aParam q < capNats q →
      ∃ b₀ B₀ : ℝ, 0 < b₀ ∧ b₀ ≤ B₀ ∧
        ∀ t : ℕ, 1 ≤ t → b₀ * xGrid q t ≤ Fstar.outP t ∧ Fstar.outP t ≤ B₀ * xGrid q t) := by
  have hrpos : 0 < 1 - q := by linarith
  have hapos : 0 < aParam q := aParam_pos hq0 hq1
  obtain ⟨b₀, hb₀_pos, hb₀⟩ := optimal_tail_universal_lower hq0 hq1 Fstar V hfull hslack htight
  set Y₀ := Real.exp 1 / (1 - q)
  set K₁ := 4 / (1 - q)
  have hY₀_pos : 0 < Y₀ := div_pos (Real.exp_pos 1) hrpos
  have hK₁_pos : 0 < K₁ := div_pos (by norm_num) hrpos
  set y : ℕ → ℝ := fun t => Fstar.outP t / xGrid q t
  have hy_pos : ∀ t, 1 ≤ t → 0 < y t := fun t ht => div_pos (hfull t ht) (xGrid_pos hq1 t)
  have hy_rec : ∀ t : ℕ, 2 ≤ t → Y₀ < y t →
      Real.log (y t / y (t - 1)) ≤ (aParam q - capNats q) + K₁ * Real.log (y t) / y t := by
    intro t ht hgt
    have hz := z_step_bound hq0 hq1 Fstar V hfull hslack htight t ht hgt
    have hlog_y : Real.log (y t / y (t - 1)) =
        (zPotential (capNats q) Fstar.outP (t - 1) - zPotential (capNats q) Fstar.outP t) +
          (aParam q - capNats q) := by
      unfold y zPotential
      rw [Real.log_div (hy_pos t (by omega)).ne' (hy_pos (t - 1) (by omega)).ne',
        Real.log_div (hfull t (by omega)).ne' (xGrid_pos hq1 t).ne',
        Real.log_div (hfull (t - 1) (by omega)).ne' (xGrid_pos hq1 (t - 1)).ne']
      have hxt : Real.log (xGrid q t) = Real.log (xGrid q (t - 1)) - aParam q := by
        unfold xGrid aParam
        have htpow : (1 - q) ^ t = (1 - q) * (1 - q) ^ (t - 1) := by
          conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
        rw [htpow, Real.log_mul hrpos.ne' (pow_pos hrpos (t - 1)).ne']
        ring
      have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ t)]; simp
      rw [hxt, hcast]; ring
    dsimp only [y] at hlog_y ⊢
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- q ≥ 1/2 → c < a
    intro hqhalf
    have hlog2_le : Real.log 2 ≤ aParam q := by
      unfold aParam
      have h1 : 1 - q ≤ (2 : ℝ)⁻¹ := by linarith
      have h2 := Real.log_le_log hrpos h1
      rw [Real.log_inv] at h2
      linarith
    linarith
  · -- Regime 1: c < a
    intro hca
    set δ := aParam q - capNats q
    have hδ_pos : 0 < δ := by linarith
    -- From hzt, z_t ≤ 1 eventually (in fact ∀ ε > 0, eventually z_t ≤ ε)
    have hz_ev_le1 : ∀ᶠ t in atTop, zPotential (capNats q) Fstar.outP t ≤ 1 := by
      -- Directly from hzt: RHS/(1 - r^t) → 0, so eventually ≤ 1!
      have hU_tend : Tendsto (fun t : ℕ =>
          (binEnt (xGrid q t) + xGrid q t * geomEnt q +
            capNats q * xGrid q t * ((t : ℝ) + 1 / q)) / (1 - xGrid q t)) atTop (𝓝 0) := by
        have hx_tend : Tendsto (fun t : ℕ => xGrid q t) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one hrpos.le (by linarith)
        have hbin_tend : Tendsto (fun t : ℕ => binEnt (xGrid q t)) atTop (𝓝 0) := by
          have hc : Continuous binEnt := by
            unfold binEnt negMulLog
            exact (Real.continuous_mul_log.neg).add
              ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).neg)
          have h0 : binEnt 0 = 0 := by unfold binEnt; simp [negMulLog_zero, negMulLog_one]
          have hcomp : Tendsto (fun t : ℕ => binEnt (xGrid q t)) atTop (𝓝 (binEnt 0)) :=
            (hc.tendsto 0).comp hx_tend
          rwa [h0] at hcomp
        have htx_tend : Tendsto (fun t : ℕ => (t : ℝ) * xGrid q t) atTop (𝓝 0) := by
          simpa [xGrid] using tendsto_pow_const_mul_const_pow_of_lt_one 1 hrpos.le (by linarith)
        have hnum : Tendsto (fun t : ℕ => binEnt (xGrid q t) + xGrid q t * geomEnt q +
            capNats q * xGrid q t * ((t : ℝ) + 1 / q)) atTop (𝓝 0) := by
          have heq : (fun t : ℕ => binEnt (xGrid q t) + xGrid q t * geomEnt q +
              capNats q * xGrid q t * ((t : ℝ) + 1 / q)) =
              fun t => binEnt (xGrid q t) + xGrid q t * geomEnt q +
                capNats q * ((t : ℝ) * xGrid q t) + (capNats q / q) * xGrid q t := by ext t; ring
          rw [heq]
          simpa using ((hbin_tend.add (hx_tend.mul_const (geomEnt q))).add
            (htx_tend.const_mul (capNats q))).add (hx_tend.const_mul (capNats q / q))
        have hdiv : Tendsto (fun t : ℕ =>
            (binEnt (xGrid q t) + xGrid q t * geomEnt q +
              capNats q * xGrid q t * ((t : ℝ) + 1 / q)) / (1 - xGrid q t)) atTop (𝓝 (0 / (1 - 0))) :=
          hnum.div (tendsto_const_nhds.sub hx_tend) (by norm_num : (1 : ℝ) - 0 ≠ 0)
        simpa only [sub_zero, zero_div] using hdiv
      filter_upwards [eventually_ge_atTop 1, hU_tend.eventually (gt_mem_nhds one_pos)] with t ht hlt
      have h1pos : 0 < 1 - xGrid q t := by
        have := xGrid_strictAnti hq0 hq1 (show 0 < t by omega); simpa [xGrid] using this
      exact le_trans ((le_div_iff₀' h1pos).mpr (hzt t ht)) hlt.le
    obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp hz_ev_le1
    -- For t ≥ t₀ large enough, y_t = exp(δ t - z_t) ≥ exp(δ t - 1) > max(Y₀, e)
    set t₀ := max (max t₁ 2) (Nat.ceil ((Real.log (max Y₀ (Real.exp 1)) + 2) / δ) + 1)
    have hy_ge_exp : ∀ t, t₀ ≤ t → Real.exp (δ * (t : ℝ) - 1) ≤ y t := by
      intro t ht
      have hzt1 : zPotential (capNats q) Fstar.outP t ≤ 1 := ht₁ t (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht)
      have hy_eq : y t = Real.exp (δ * (t : ℝ) - zPotential (capNats q) Fstar.outP t) := by
        unfold y zPotential δ aParam xGrid
        have h1 : (-(Real.log (1 - q)) - capNats q) * (t : ℝ) - (-Real.log (Fstar.outP t) - capNats q * (t : ℝ)) =
            Real.log (Fstar.outP t) - Real.log (1 - q) * (t : ℝ) := by ring
        rw [h1, Real.exp_sub, Real.exp_log (hfull t (by omega)), ← Real.rpow_def_of_pos hrpos,
          Real.rpow_natCast]
      rw [hy_eq]
      exact Real.exp_le_exp.mpr (by linarith)
    have hy_gt_Y₀ : ∀ t, t₀ ≤ t → Y₀ < y t ∧ Real.exp 1 ≤ y t := by
      intro t ht
      have hge := hy_ge_exp t ht
      have ht_big : (Real.log (max Y₀ (Real.exp 1)) + 2) / δ < (t : ℝ) := by
        have h1 : (Nat.ceil ((Real.log (max Y₀ (Real.exp 1)) + 2) / δ) : ℝ) + 1 ≤ (t : ℝ) := by
          exact_mod_cast le_trans (le_max_right _ _) ht
        linarith [Nat.le_ceil ((Real.log (max Y₀ (Real.exp 1)) + 2) / δ)]
      have hdt : Real.log (max Y₀ (Real.exp 1)) + 1 < δ * (t : ℝ) - 1 := by
        have := (div_lt_iff₀ hδ_pos).mp ht_big; linarith
      have hexp := Real.exp_lt_exp.mpr hdt
      have hmax_pos : 0 < max Y₀ (Real.exp 1) := lt_of_lt_of_le (Real.exp_pos 1) (le_max_right _ _)
      rw [Real.exp_add, Real.exp_log hmax_pos] at hexp
      have he1 : 1 < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hmax_lt : max Y₀ (Real.exp 1) < Real.exp (δ * (t : ℝ) - 1) := by nlinarith
      exact ⟨lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hmax_lt hge),
        le_trans (le_max_right _ _) (le_trans hmax_lt.le hge)⟩
    -- For t ≥ t₀, z_{t-1} - z_t ≤ ε_t := K₁ * δ * e * t * exp(-δ t)
    set C_eps := K₁ * δ * Real.exp 1
    have hC_eps_pos : 0 < C_eps := by positivity
    set eps : ℕ → ℝ := fun t => C_eps * (t : ℝ) * Real.exp (-δ * (t : ℝ))
    have hz_step_eps : ∀ t, t₀ ≤ t →
        zPotential (capNats q) Fstar.outP (t - 1) - zPotential (capNats q) Fstar.outP t ≤ eps t := by
      intro t ht
      have hstep := z_step_bound hq0 hq1 Fstar V hfull hslack htight t
        (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht) (hy_gt_Y₀ t ht).1
      -- Since log x / x is antitone on [e, ∞) and e ≤ exp(δ t - 1) ≤ y t:
      have hge := hy_ge_exp t ht
      have he_le_exp : Real.exp 1 ≤ Real.exp (δ * (t : ℝ) - 1) := by
        have ht_big : (Real.log (max Y₀ (Real.exp 1)) + 2) / δ < (t : ℝ) := by
          have h1 : (Nat.ceil ((Real.log (max Y₀ (Real.exp 1)) + 2) / δ) : ℝ) + 1 ≤ (t : ℝ) := by
            exact_mod_cast le_trans (le_max_right _ _) ht
          linarith [Nat.le_ceil ((Real.log (max Y₀ (Real.exp 1)) + 2) / δ)]
        have hdt : Real.log (max Y₀ (Real.exp 1)) + 1 < δ * (t : ℝ) - 1 := by
          have := (div_lt_iff₀ hδ_pos).mp ht_big; linarith
        have h1 : 1 ≤ Real.log (max Y₀ (Real.exp 1)) := by
          calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ ≤ Real.log (max Y₀ (Real.exp 1)) := Real.log_le_log (Real.exp_pos 1) (le_max_right _ _)
        exact Real.exp_le_exp.mpr (by linarith)
      have hanti : Real.log (y t) / y t ≤ Real.log (Real.exp (δ * (t : ℝ) - 1)) / Real.exp (δ * (t : ℝ) - 1) :=
        log_div_self_antiOn he_le_exp (le_trans he_le_exp hge) hge
      rw [Real.log_exp] at hanti
      have hnum_le : (δ * (t : ℝ) - 1) / Real.exp (δ * (t : ℝ) - 1) ≤
          δ * (t : ℝ) * Real.exp 1 * Real.exp (-δ * (t : ℝ)) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, neg_mul, Real.exp_neg]
        have hpos1 := Real.exp_pos (δ * (t : ℝ))
        have hpos2 := Real.exp_pos (1 : ℝ)
        rw [div_le_iff₀ (mul_pos hpos1 (inv_pos.mpr hpos2))]
        have hsimp : δ * (t : ℝ) * Real.exp 1 * (Real.exp (δ * (t : ℝ)))⁻¹ *
            (Real.exp (δ * (t : ℝ)) * (Real.exp 1)⁻¹) = δ * (t : ℝ) := by
          field_simp [hpos1.ne', hpos2.ne']
        linarith
      calc zPotential (capNats q) Fstar.outP (t - 1) - zPotential (capNats q) Fstar.outP t
          ≤ K₁ * (Real.log (y t) / y t) := by simpa [mul_div_assoc] using hstep
        _ ≤ K₁ * ((δ * (t : ℝ) - 1) / Real.exp (δ * (t : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hanti hK₁_pos.le
        _ ≤ K₁ * (δ * (t : ℝ) * Real.exp 1 * Real.exp (-δ * (t : ℝ))) :=
            mul_le_mul_of_nonneg_left hnum_le hK₁_pos.le
        _ = eps t := by unfold eps C_eps; ring
    -- eps is summable
    have heps_sum : Summable eps := by
      have h := summable_pow_mul_geometric_of_norm_lt_one 1
        (by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-δ))]
            exact Real.exp_lt_one_iff.mpr (by linarith) : ‖Real.exp (-δ)‖ < 1)
      have heq : eps = fun t : ℕ => C_eps * ((t : ℝ) ^ 1 * (Real.exp (-δ)) ^ t) := by
        ext t; unfold eps; rw [pow_one, ← Real.exp_nat_mul]; ring_nf
      rw [heq]; exact h.mul_left C_eps
    -- Monotone sequence w_t := z_t + ∑_{k < t+1} (if t₀ ≤ k then eps k else 0) is nondecreasing for t ≥ t₀
    -- and bounded above by 1 + ∑' k, eps k, hence converges to some W_lim!
    set S_eps : ℕ → ℝ := fun t => ∑ k ∈ Finset.range (t + 1), if t₀ ≤ k then eps k else 0
    have hw_mono : ∀ n m : ℕ, t₀ ≤ n → n ≤ m →
        zPotential (capNats q) Fstar.outP n + S_eps n ≤
        zPotential (capNats q) Fstar.outP m + S_eps m := by
      intro n m hn hnm
      induction m with
      | zero =>
        have : n = 0 := by omega
        subst this; exact le_rfl
      | succ k ih =>
        rcases hnm.eq_or_lt with rfl | hlt
        · exact le_rfl
        · have hnk : n ≤ k := by omega
          have hk1 : t₀ ≤ k + 1 := by omega
          have hstep := hz_step_eps (k + 1) hk1
          simp only [Nat.add_sub_cancel] at hstep
          have hS : S_eps (k + 1) = S_eps k + eps (k + 1) := by
            unfold S_eps; rw [Finset.sum_range_succ]; simp [hk1]
          linarith [ih hnk]
    have hw_bdd : ∀ n : ℕ, t₀ ≤ n →
        zPotential (capNats q) Fstar.outP n + S_eps n ≤ 1 + ∑' k, eps k := by
      intro n hn
      have hz1 := ht₁ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
      have hS_le : S_eps n ≤ ∑' k, eps k := by
        unfold S_eps
        have h1 : ∑ k ∈ Finset.range (n + 1), (if t₀ ≤ k then eps k else 0) ≤
            ∑ k ∈ Finset.range (n + 1), eps k :=
          Finset.sum_le_sum (fun k _ => by split_ifs; exacts [le_rfl, by unfold eps; positivity])
        exact le_trans h1 (heps_sum.sum_le_tsum _ (fun k _ => by unfold eps; positivity))
      linarith
    -- Convergent sequence w_{t₀ + m}
    have hw_tend : ∃ W : ℝ, Tendsto (fun m => zPotential (capNats q) Fstar.outP (t₀ + m) + S_eps (t₀ + m))
        atTop (𝓝 W) := by
      have hmono : Monotone (fun m => zPotential (capNats q) Fstar.outP (t₀ + m) + S_eps (t₀ + m)) :=
        fun a b hab => hw_mono (t₀ + a) (t₀ + b) (by omega) (by omega)
      have hbdd : BddAbove (Set.range (fun m => zPotential (capNats q) Fstar.outP (t₀ + m) + S_eps (t₀ + m))) :=
        ⟨1 + ∑' k, eps k, by rintro _ ⟨m, rfl⟩; exact hw_bdd (t₀ + m) (by omega)⟩
      exact ⟨_, tendsto_atTop_ciSup hmono hbdd⟩
    obtain ⟨W, hW⟩ := hw_tend
    -- S_eps (t₀ + m) → S_tot := ∑' k, if t₀ ≤ k then eps k else 0
    have hS_sum : Summable (fun k => if t₀ ≤ k then eps k else 0) :=
      heps_sum.of_nonneg_of_le (fun k => by split_ifs; exacts [by unfold eps; positivity, le_rfl])
        (fun k => by split_ifs; exacts [le_rfl, by unfold eps; positivity])
    set S_tot := ∑' k, if t₀ ≤ k then eps k else 0
    have hS_tend : Tendsto (fun m => S_eps (t₀ + m)) atTop (𝓝 S_tot) := by
      have ht := hS_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat (t₀ + 1))
      refine ht.congr (fun m => ?_)
      dsimp only [Function.comp_apply]
      unfold S_eps
      congr 2
      omega
    set L := W - S_tot
    have hz_tend : Tendsto (fun t => zPotential (capNats q) Fstar.outP t) atTop (𝓝 L) := by
      have h1 := hW.sub hS_tend
      have h2 : Tendsto (fun m => zPotential (capNats q) Fstar.outP (t₀ + m)) atTop (𝓝 L) := by
        simpa [add_sub_cancel_right] using h1
      have h3 : Tendsto (fun m => zPotential (capNats q) Fstar.outP (m + t₀)) atTop (𝓝 L) := by
        simpa [Nat.add_comm] using h2
      exact (tendsto_add_atTop_iff_nat t₀).mp h3
    -- Since limsup z_t ≤ 0 and z_t → L, we have L ≤ 0!
    have hL_le0 : L ≤ 0 := by
      rw [← hz_tend.limsup_eq]; exact hlimsup
    -- Strict inequality z_t > L for every t ≥ 1 (via local_deletion_bound along a tight chain)
    have hz_gt_L : ∀ t : ℕ, 1 ≤ t → L < zPotential (capNats q) Fstar.outP t := by
      intro t ht
      -- Every node k ≥ 1 has a tight outgoing edge to some l > k;
      -- and every node t ≥ 1 has an incoming tight edge (i, t) since p*_t > 0!
      -- Wait: along any tight chain s_0 = i < s_1 = t < s_2 < ..., local_deletion_bound gives
      -- z_{s_1} > z_{s_2} > z_{s_3} > ..., and since s_n → ∞, z_{s_n} → L, so z_t > z_{s_2} ≥ L!
      have hex_in : ∃ i < t, 0 < Fstar.pi i t := by
        by_contra hnone; push Not at hnone
        have h0 : Fstar.outP t = 0 := by
          unfold DAGFlow.outP
          exact Finset.sum_eq_zero (fun i hi => by
            rw [le_antisymm (hnone i (Finset.mem_range.mp hi)) (Fstar.nonneg i t), zero_mul])
        linarith [hfull t ht]
      obtain ⟨i₀, hi₀t, hi₀_pos⟩ := hex_in
      -- Build strictly increasing tight sequence s : ℕ → ℕ with s 0 = i₀, s 1 = t, and 0 < π(s k, s (k+1))
      have hnext : ∀ k : ℕ, 1 ≤ k → ∃ l, k < l ∧ 0 < Fstar.pi k l := htight_out
      let nextNode : ℕ → ℕ := fun k => if h : 1 ≤ k then Classical.choose (hnext k h) else k + 1
      let chain : ℕ → ℕ := Nat.rec i₀ (fun n prev => if n = 0 then t else nextNode prev)
      have hchain_0 : chain 0 = i₀ := rfl
      have hchain_1 : chain 1 = t := rfl
      have hchain_succ : ∀ m, chain (m + 2) = nextNode (chain (m + 1)) := fun _ => rfl
      have hchain_ge1 : ∀ n, 1 ≤ n → 1 ≤ chain n := by
        intro n hn
        induction n with
        | zero => omega
        | succ m ih =>
          cases m with
          | zero => exact ht
          | succ m' =>
            have h1 := ih (by omega)
            rw [hchain_succ]
            unfold nextNode; rw [dif_pos h1]
            have hlt := (Classical.choose_spec (hnext (chain (m' + 1)) h1)).1
            omega
      have hchain_step : ∀ n, chain n < chain (n + 1) ∧ 0 < Fstar.pi (chain n) (chain (n + 1)) := by
        intro n
        cases n with
        | zero => exact ⟨hi₀t, hi₀_pos⟩
        | succ m =>
          have h1 := hchain_ge1 (m + 1) (by omega)
          rw [hchain_succ]
          unfold nextNode; rw [dif_pos h1]
          exact Classical.choose_spec (hnext (chain (m + 1)) h1)
      have hchain_strict : StrictMono chain := strictMono_nat_of_lt_succ (fun n => (hchain_step n).1)
      have hz_dec : ∀ n, 1 ≤ n → zPotential (capNats q) Fstar.outP (chain (n + 1)) <
          zPotential (capNats q) Fstar.outP (chain n) := by
        intro n hn
        have hs1 := hchain_step (n - 1)
        have hs2 := hchain_step n
        have hnm : n - 1 + 1 = n := by omega
        rw [hnm] at hs1
        have hdel := local_deletion_bound hq0 hq1 V (zPotential (capNats q) Fstar.outP)
          hs1.1 hs2.1 (htight _ _ hs1.1 hs1.2) (htight _ _ hs2.1 hs2.2)
          (hslack _ _ (lt_trans hs1.1 hs2.1))
        linarith [hdel.2.2.1, hdel.2.2.2]
      have hz_le_c2 : ∀ n, 2 ≤ n → zPotential (capNats q) Fstar.outP (chain n) ≤
          zPotential (capNats q) Fstar.outP (chain 2) := by
        intro n hn
        induction n with
        | zero => omega
        | succ m ih =>
          rcases (show 2 ≤ m + 1 by omega).eq_or_lt with heq | hlt
          · have : m + 1 = 2 := by omega
            rw [this]
          · exact le_trans (hz_dec m (by omega)).le (ih (by omega))
      have htend_chain : Tendsto (fun n => zPotential (capNats q) Fstar.outP (chain n)) atTop (𝓝 L) :=
        hz_tend.comp hchain_strict.tendsto_atTop
      have hL_le_c2 : L ≤ zPotential (capNats q) Fstar.outP (chain 2) :=
        le_of_tendsto htend_chain (eventually_atTop.mpr ⟨2, hz_le_c2⟩)
      have hlt_c1 : zPotential (capNats q) Fstar.outP (chain 2) < zPotential (capNats q) Fstar.outP (chain 1) :=
        hz_dec 1 le_rfl
      have hc1 : chain 1 = t := rfl
      rw [hc1] at hlt_c1
      linarith
    -- Tail bound: for t ≥ t₀, z_t - L ≤ ∑_{k > t} eps k ≤ C * t * exp(-δ t)
    set C := C_eps * (2 / (1 - Real.exp (-δ)) ^ 2)
    have hC_pos : 0 < C := by
      have : 0 < 1 - Real.exp (-δ) := by linarith [Real.exp_lt_one_iff.mpr (show -δ < 0 by linarith)]
      positivity
    refine ⟨Real.exp (-L), C, t₀, Real.one_le_exp (by linarith), hC_pos, fun t ht => ?_⟩
    have hzt_gt := hz_gt_L t (by omega)
    have hp_eq : Fstar.outP t =
        Real.exp (-L) * Real.exp (-capNats q * (t : ℝ)) *
          Real.exp (-(zPotential (capNats q) Fstar.outP t - L)) := by
      unfold zPotential
      rw [← Real.exp_add, ← Real.exp_add]
      have harg : -L + -capNats q * (t : ℝ) + -(-Real.log (Fstar.outP t) - capNats q * (t : ℝ) - L) =
          Real.log (Fstar.outP t) := by ring
      rw [harg, Real.exp_log (hfull t (by omega))]
    constructor
    · -- Lower bound: z_t - L ≤ S_tot - S_eps t ≤ C * t * exp(-δ t)
      have hdiff_le : zPotential (capNats q) Fstar.outP t - L ≤ S_tot - S_eps t := by
        have hle_W : zPotential (capNats q) Fstar.outP t + S_eps t ≤ W := by
          have ht1 : ∀ m, zPotential (capNats q) Fstar.outP t + S_eps t ≤
              zPotential (capNats q) Fstar.outP (t₀ + (m + (t - t₀))) + S_eps (t₀ + (m + (t - t₀))) :=
            fun m => hw_mono t (t₀ + (m + (t - t₀))) ht (by omega)
          have hsub_tend := hW.comp (tendsto_add_atTop_nat (t - t₀))
          exact ge_of_tendsto hsub_tend (Eventually.of_forall ht1)
        unfold L; linarith
      have hrem : S_tot - S_eps t = ∑' k : ℕ, eps (k + (t + 1)) := by
        unfold S_tot S_eps
        have hsplit := hS_sum.sum_add_tsum_nat_add (t + 1)
        have h1 : ∑' k : ℕ, (if t₀ ≤ k + (t + 1) then eps (k + (t + 1)) else 0) =
            ∑' k : ℕ, eps (k + (t + 1)) := by
          congr 1; ext k; simp [show t₀ ≤ k + (t + 1) by omega]
        linarith
      have htail_le : S_tot - S_eps t ≤ C * (t : ℝ) * Real.exp (-δ * (t : ℝ)) := by
        rw [hrem]
        -- Note k + t + 1 ≤ t * (k + 2) for t ≥ 1, so
        -- ∑_{k ≥ 0} (k + t + 1) exp(-δ (k + t + 1)) ≤ t * exp(-δ t) * ∑_{k ≥ 0} (k + 2) exp(-δ (k + 1))
        -- and ∑_{k ≥ 0} (k + 2) r^{k + 1} ≤ 2 / (1 - r)^2!
        set rho := Real.exp (-δ)
        have hrho0 : 0 < rho := Real.exp_pos (-δ)
        have hrho1 : rho < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have hg0 : HasSum (fun k : ℕ => rho ^ k) (1 / (1 - rho)) := by
          have := hasSum_geometric_of_lt_one hrho0.le hrho1
          simpa [one_div] using this
        have hg1 : HasSum (fun k : ℕ => (k : ℝ) * rho ^ k) (rho / (1 - rho) ^ 2) := by
          have := hasSum_coe_mul_geometric_of_norm_lt_one
            (by rw [Real.norm_eq_abs, abs_of_pos hrho0]; exact hrho1 : ‖rho‖ < 1)
          exact this
        have hterm : ∀ k : ℕ, eps (k + (t + 1)) ≤
            C_eps * (t : ℝ) * Real.exp (-δ * (t : ℝ)) * (((k : ℝ) + 2) * rho ^ k) := by
          intro k
          unfold eps
          have hkt : ((k + (t + 1) : ℕ) : ℝ) ≤ (t : ℝ) * ((k : ℝ) + 2) := by
            have ht1 : 1 ≤ t := by omega
            have h1 : k + (t + 1) ≤ t * (k + 2) := by nlinarith
            exact_mod_cast h1
          have hexp_eq : Real.exp (-δ * ((k + (t + 1) : ℕ) : ℝ)) =
              Real.exp (-δ * (t : ℝ)) * rho ^ (k + 1) := by
            unfold rho; rw [← Real.exp_nat_mul, ← Real.exp_add]
            congr 1; push_cast; ring
          have hrho_le : rho ^ (k + 1) ≤ rho ^ k := by
            rw [pow_succ]; nlinarith [pow_nonneg hrho0.le k]
          rw [hexp_eq]
          have h1 : (C_eps * ((k + (t + 1) : ℕ) : ℝ)) * (Real.exp (-δ * (t : ℝ)) * rho ^ (k + 1)) ≤
              (C_eps * ((t : ℝ) * ((k : ℝ) + 2))) * (Real.exp (-δ * (t : ℝ)) * rho ^ k) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hkt hC_eps_pos.le)
              (mul_le_mul_of_nonneg_left hrho_le (Real.exp_pos _).le)
              (by positivity) (by positivity)
          linarith
        have hs_rhs : Summable (fun k : ℕ =>
            C_eps * (t : ℝ) * Real.exp (-δ * (t : ℝ)) * (((k : ℝ) + 2) * rho ^ k)) := by
          have hcomb : Summable (fun k : ℕ => ((k : ℝ) + 2) * rho ^ k) := by
            have h1 : Summable (fun k : ℕ => (k : ℝ) * rho ^ k + 2 * rho ^ k) :=
              hg1.summable.add (hg0.summable.mul_left 2)
            have heq : (fun k : ℕ => ((k : ℝ) + 2) * rho ^ k) =
                fun k : ℕ => (k : ℝ) * rho ^ k + 2 * rho ^ k := by ext k; ring
            rwa [heq]
          exact hcomb.mul_left _
        have heps_shift : Summable (fun k : ℕ => eps (k + (t + 1))) :=
          heps_sum.comp_injective (add_left_injective (t + 1))
        have hle : ∑' k : ℕ, eps (k + (t + 1)) ≤
            ∑' k : ℕ, C_eps * (t : ℝ) * Real.exp (-δ * (t : ℝ)) * (((k : ℝ) + 2) * rho ^ k) :=
          heps_shift.tsum_le_tsum hterm hs_rhs
        rw [tsum_mul_left] at hle
        have hsum_val : ∑' k : ℕ, ((k : ℝ) + 2) * rho ^ k = rho / (1 - rho) ^ 2 + 2 * (1 / (1 - rho)) := by
          have heq : (fun k : ℕ => ((k : ℝ) + 2) * rho ^ k) =
              fun k : ℕ => (k : ℝ) * rho ^ k + 2 * rho ^ k := by ext k; ring
          rw [heq, hg1.summable.tsum_add (hg0.summable.mul_left 2), tsum_mul_left,
            hg1.tsum_eq, hg0.tsum_eq]
        rw [hsum_val] at hle
        have hval_le : rho / (1 - rho) ^ 2 + 2 * (1 / (1 - rho)) ≤ 2 / (1 - rho) ^ 2 := by
          have h1 : rho / (1 - rho) ^ 2 + 2 * (1 / (1 - rho)) = (2 - rho) / (1 - rho) ^ 2 := by
            field_simp [(show 1 - rho ≠ 0 by linarith)]; ring
          rw [h1]
          exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
        have hfin : C_eps * (t : ℝ) * Real.exp (-δ * (t : ℝ)) *
              (rho / (1 - rho) ^ 2 + 2 * (1 / (1 - rho))) ≤
            C * (t : ℝ) * Real.exp (-δ * (t : ℝ)) := by
          unfold C
          have := mul_le_mul_of_nonneg_left hval_le (show 0 ≤ C_eps * (t : ℝ) * Real.exp (-δ * (t : ℝ)) by positivity)
          linarith
        exact le_trans hle hfin
      -- Finally exp(-(z_t - L)) ≥ 1 - (z_t - L) ≥ 1 - C t exp(-δ t)
      have hexp_lb : 1 - C * (t : ℝ) * Real.exp (-δ * (t : ℝ)) ≤
          Real.exp (-(zPotential (capNats q) Fstar.outP t - L)) := by
        have h1 := Real.add_one_le_exp (-(zPotential (capNats q) Fstar.outP t - L))
        linarith
      rw [hp_eq]
      exact mul_le_mul_of_nonneg_left hexp_lb (mul_nonneg (Real.exp_pos (-L)).le (Real.exp_pos _).le)
    · -- Upper bound: exp(-(z_t - L)) < 1 since z_t > L
      rw [hp_eq]
      have hlt1 : Real.exp (-(zPotential (capNats q) Fstar.outP t - L)) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith)
      have hpos : 0 < Real.exp (-L) * Real.exp (-capNats q * (t : ℝ)) := by positivity
      nlinarith
  · -- Regime 2: c = a
    intro hca
    -- For every k ≥ 2, y k - y (k - 1) ≤ Y₀ + K₁ * max 0 (log (y k))
    have hinc : ∀ k : ℕ, 2 ≤ k → y k - y (k - 1) ≤ Y₀ + K₁ * max 0 (Real.log (y k)) := by
      intro k hk
      by_cases hgt : Y₀ < y k
      · have hrec := hy_rec k hk hgt
        rw [hca, sub_self, zero_add] at hrec
        -- 1 - y(k-1)/y(k) ≤ log(y(k)/y(k-1)) ≤ K₁ log(y k) / y k
        have hlog1 := Real.log_le_sub_one_of_pos (div_pos (hy_pos (k - 1) (by omega)) (hy_pos k (by omega)))
        have hlog_inv : Real.log (y (k - 1) / y k) = -Real.log (y k / y (k - 1)) := by
          rw [Real.log_div (hy_pos (k - 1) (by omega)).ne' (hy_pos k (by omega)).ne',
            Real.log_div (hy_pos k (by omega)).ne' (hy_pos (k - 1) (by omega)).ne']; ring
        rw [hlog_inv] at hlog1
        have hmul := mul_le_mul_of_nonneg_left (show 1 - y (k - 1) / y k ≤ K₁ * Real.log (y k) / y k by linarith)
          (hy_pos k (by omega)).le
        have hlhs : y k * (1 - y (k - 1) / y k) = y k - y (k - 1) := by
          field_simp [(hy_pos k (by omega)).ne']
        have hrhs : y k * (K₁ * Real.log (y k) / y k) = K₁ * Real.log (y k) := by
          field_simp [(hy_pos k (by omega)).ne']
        rw [hlhs, hrhs] at hmul
        have hmax := le_max_right (0 : ℝ) (Real.log (y k))
        nlinarith
      · push_neg at hgt
        have hpos1 := hy_pos (k - 1) (by omega)
        have hmax := le_max_left (0 : ℝ) (Real.log (y k))
        nlinarith
    -- First pass: y k ≤ r^{-k} = exp(a k) so max 0 (log (y k)) ≤ a * k, giving y t ≤ y 1 + (Y₀ + K₁ a) t^2
    have hlog_yk_le : ∀ k : ℕ, 1 ≤ k → max 0 (Real.log (y k)) ≤ aParam q * (k : ℝ) := by
      intro k hk
      have hy_le : y k ≤ (1 - q)⁻¹ ^ k := by
        unfold y xGrid
        rw [inv_pow, div_eq_mul_inv]
        have hp1 : Fstar.outP k ≤ 1 := (Fstar.toDistN hq0 hq1).le_one k
        nlinarith [inv_pos.mpr (pow_pos hrpos k)]
      have hlog : Real.log (y k) ≤ aParam q * (k : ℝ) := by
        calc Real.log (y k) ≤ Real.log ((1 - q)⁻¹ ^ k) := Real.log_le_log (hy_pos k hk) hy_le
          _ = (k : ℝ) * Real.log ((1 - q)⁻¹) := Real.log_pow _ _
          _ = aParam q * (k : ℝ) := by rw [Real.log_inv]; unfold aParam; ring
      exact max_le (by positivity) hlog
    have hy_poly : ∀ t : ℕ, 1 ≤ t → y t ≤ y 1 + (Y₀ + K₁ * aParam q) * ((t : ℝ) ^ 2) := by
      intro t ht
      induction t with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero =>
          simp only [Nat.cast_one, one_pow, mul_one, le_add_iff_nonneg_right]
          positivity
        | succ m' =>
          have hm1 : 1 ≤ m' + 1 := by omega
          have h1 := ih hm1
          have h2 := hinc (m' + 2) (by omega)
          have hsub : m' + 2 - 1 = m' + 1 := by omega
          rw [hsub] at h2
          have h3 := hlog_yk_le (m' + 2) (by omega)
          have h4 : ((m' + 1 : ℕ) : ℝ) ^ 2 + ((m' + 2 : ℕ) : ℝ) ≤ ((m' + 2 : ℕ) : ℝ) ^ 2 := by
            push_cast; nlinarith
          have h5 : (1 : ℝ) ≤ ((m' + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m' + 2)
          have h6 : 0 ≤ Y₀ + K₁ * aParam q := by positivity
          nlinarith
    -- Second pass: log (y k) ≤ C_log * log (k + 1) for k ≥ 2, so summing gives y t ≤ B₀ t log (t + 1)
    set M_poly := max 1 (y 1 + (Y₀ + K₁ * aParam q))
    have hM_poly_ge1 : 1 ≤ M_poly := le_max_left _ _
    have hy_le_M : ∀ k : ℕ, 1 ≤ k → y k ≤ M_poly * ((k : ℝ) + 1) ^ 2 := by
      intro k hk
      have h1 := hy_poly k hk
      have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hk2 : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hM1 : y 1 + (Y₀ + K₁ * aParam q) ≤ M_poly := le_max_right _ _
      have hy1_pos := hy_pos 1 le_rfl
      have hY_nonneg : 0 ≤ Y₀ + K₁ * aParam q := by positivity
      nlinarith
    have hlog_yk_log : ∀ k : ℕ, 2 ≤ k →
        max 0 (Real.log (y k)) ≤ (Real.log M_poly / Real.log 3 + 2) * Real.log ((k : ℝ) + 1) := by
      intro k hk
      have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have hlogk1 : Real.log 3 ≤ Real.log ((k : ℝ) + 1) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (show 3 ≤ k + 1 by omega))
      have hlog_le : Real.log (y k) ≤ Real.log M_poly + 2 * Real.log ((k : ℝ) + 1) := by
        have hM_pos : 0 < M_poly := lt_of_lt_of_le one_pos hM_poly_ge1
        have hk1_pos : 0 < ((k : ℝ) + 1) ^ 2 := by positivity
        calc Real.log (y k)
            ≤ Real.log (M_poly * ((k : ℝ) + 1) ^ 2) := Real.log_le_log (hy_pos k (by omega)) (hy_le_M k (by omega))
          _ = Real.log M_poly + 2 * Real.log ((k : ℝ) + 1) := by
              rw [Real.log_mul hM_pos.ne' hk1_pos.ne', Real.log_pow]; ring
      have hM_log : Real.log M_poly ≤ (Real.log M_poly / Real.log 3) * Real.log ((k : ℝ) + 1) := by
        have h1 : 0 ≤ Real.log M_poly := Real.log_nonneg hM_poly_ge1
        have h2 := mul_le_mul_of_nonneg_left hlogk1 (div_nonneg h1 hlog3.le)
        rw [div_mul_cancel₀ _ hlog3.ne'] at h2; exact h2
      have hlogk1_pos : 0 < Real.log ((k : ℝ) + 1) := lt_of_lt_of_le hlog3 hlogk1
      exact max_le (mul_nonneg (add_nonneg (div_nonneg (Real.log_nonneg hM_poly_ge1) hlog3.le) (by norm_num)) hlogk1_pos.le) (by linarith)
    set C_step := Y₀ / Real.log 3 + K₁ * (Real.log M_poly / Real.log 3 + 2)
    set B₀ := max b₀ (y 1 / Real.log 3 + C_step)
    refine ⟨b₀, B₀, hb₀_pos, le_max_left _ _, fun t ht => ⟨hb₀ t (by omega), ?_⟩⟩
    -- Prove y t ≤ B₀ * t * log (t + 1)
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hyt_le : y t ≤ B₀ * (t : ℝ) * Real.log ((t : ℝ) + 1) := by
      have htele : y t = y 1 + ∑ k ∈ Finset.Icc 2 t, (y k - y (k - 1)) := by
        clear hlog_yk_log hinc
        induction t with
        | zero => omega
        | succ m ih =>
          rcases (show 2 ≤ m + 1 by omega).eq_or_lt with heq | hlt
          · have : m + 1 = 2 := by omega
            rw [this]; simp
          · have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
              ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), Nat.add_sub_cancel]
            linarith [ih (by omega)]
      rw [htele]
      have hsum_le : ∑ k ∈ Finset.Icc 2 t, (y k - y (k - 1)) ≤
          ((t : ℝ) - 1) * (C_step * Real.log ((t : ℝ) + 1)) := by
        have h1 : ∑ k ∈ Finset.Icc 2 t, (y k - y (k - 1)) ≤
            ∑ k ∈ Finset.Icc 2 t, (C_step * Real.log ((t : ℝ) + 1)) := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hk2 := (Finset.mem_Icc.mp hk).1
          have hkt := (Finset.mem_Icc.mp hk).2
          have hlog_mono : Real.log ((k : ℝ) + 1) ≤ Real.log ((t : ℝ) + 1) :=
            Real.log_le_log (by positivity) (by exact_mod_cast (show k + 1 ≤ t + 1 by omega))
          have hlog3_le : Real.log 3 ≤ Real.log ((t : ℝ) + 1) :=
            Real.log_le_log (by norm_num) (by exact_mod_cast (show 3 ≤ t + 1 by omega))
          have hY0_le : Y₀ ≤ (Y₀ / Real.log 3) * Real.log ((t : ℝ) + 1) := by
            have := mul_le_mul_of_nonneg_left hlog3_le (div_nonneg hY₀_pos.le hlog3.le)
            rwa [div_mul_cancel₀ _ hlog3.ne'] at this
          have h2 := hinc k hk2
          have h3 := hlog_yk_log k hk2
          have h4 : 0 ≤ Real.log M_poly / Real.log 3 + 2 := by
            have := Real.log_nonneg hM_poly_ge1; positivity
          have h5 : max 0 (Real.log (y k)) ≤ (Real.log M_poly / Real.log 3 + 2) * Real.log ((t : ℝ) + 1) :=
            le_trans h3 (mul_le_mul_of_nonneg_left hlog_mono h4)
          unfold C_step
          nlinarith
        rw [Finset.sum_const, Nat.card_Icc] at h1
        have hcard : ((t + 1 - 2 : ℕ) : ℝ) = (t : ℝ) - 1 := by
          rw [show t + 1 - 2 = t - 1 by omega, Nat.cast_sub (by omega : 1 ≤ t)]; simp
        rw [nsmul_eq_mul, hcard] at h1
        exact h1
      have hlog3_le : Real.log 3 ≤ Real.log ((t : ℝ) + 1) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (show 3 ≤ t + 1 by omega))
      have hy1_le : y 1 ≤ (y 1 / Real.log 3) * Real.log ((t : ℝ) + 1) := by
        have := mul_le_mul_of_nonneg_left hlog3_le (div_nonneg (hy_pos 1 le_rfl).le hlog3.le)
        rwa [div_mul_cancel₀ _ hlog3.ne'] at this
      have hC_pos : 0 ≤ C_step := by
        unfold C_step; have := Real.log_nonneg hM_poly_ge1; positivity
      have hB_ge : y 1 / Real.log 3 + C_step ≤ B₀ := le_max_right _ _
      have ht_ge2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have hlog_pos : 0 < Real.log ((t : ℝ) + 1) := lt_of_lt_of_le hlog3 hlog3_le
      have hcomb : y 1 + ((t : ℝ) - 1) * (C_step * Real.log ((t : ℝ) + 1)) ≤
          (y 1 / Real.log 3 + C_step) * (t : ℝ) * Real.log ((t : ℝ) + 1) := by
        have hy1_nonneg : 0 ≤ y 1 / Real.log 3 := div_nonneg (hy_pos 1 le_rfl).le hlog3.le
        nlinarith [mul_nonneg hy1_nonneg hlog_pos.le, mul_nonneg hC_pos hlog_pos.le]
      have hcomb2 : (y 1 / Real.log 3 + C_step) * (t : ℝ) * Real.log ((t : ℝ) + 1) ≤
          B₀ * (t : ℝ) * Real.log ((t : ℝ) + 1) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB_ge (by linarith)) hlog_pos.le
      linarith
    have hmul := mul_le_mul_of_nonneg_right hyt_le (xGrid_pos hq1 t).le
    unfold y at hmul
    rwa [div_mul_cancel₀ _ (xGrid_pos hq1 t).ne'] at hmul
  · -- Regime 3: c > a
    intro hac
    set gap := capNats q - aParam q
    have hgap_pos : 0 < gap := by linarith
    -- Choose Y₁ ≥ max Y₀ 1 such that K₁ * log y / y < gap for all y > Y₁
    have hlog_tend : Tendsto (fun x : ℝ => K₁ * (Real.log x / x)) atTop (𝓝 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simpa [Real.rpow_one] using h.const_mul K₁
    obtain ⟨Y_lim, hY_lim⟩ := eventually_atTop.mp (hlog_tend.eventually (gt_mem_nhds hgap_pos))
    set Y₁ := max (max Y₀ 1) Y_lim
    set B₀ := max b₀ (max (y 1) Y₁)
    refine ⟨b₀, B₀, hb₀_pos, le_max_left _ _, fun t ht => ⟨hb₀ t ht, ?_⟩⟩
    have hy_le_B : y t ≤ B₀ := by
      induction t with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => exact le_trans (le_max_left _ _) (le_max_right _ _)
        | succ m' =>
          by_cases hgt : Y₁ < y (m' + 2)
          · have hgtY0 : Y₀ < y (m' + 2) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hgt
            have hrec := hy_rec (m' + 2) (by omega) hgtY0
            have hsub : m' + 2 - 1 = m' + 1 := by omega
            rw [hsub] at hrec
            have hkl : K₁ * (Real.log (y (m' + 2)) / y (m' + 2)) < gap :=
              hY_lim (y (m' + 2)) (le_trans (le_max_right _ _) hgt.le)
            have hlog_neg : Real.log (y (m' + 2) / y (m' + 1)) < 0 := by
              unfold gap at hkl; linarith [mul_div_assoc K₁ (Real.log (y (m' + 2))) (y (m' + 2))]
            have hdiv_lt1 : y (m' + 2) / y (m' + 1) < 1 := by
              by_contra hge
              push Not at hge
              linarith [Real.log_nonneg hge]
            have hlt_prev : y (m' + 2) < y (m' + 1) :=
              (div_lt_one (hy_pos (m' + 1) (by omega))).mp hdiv_lt1
            exact le_trans hlt_prev.le (ih (by omega))
          · push Not at hgt
            exact le_trans hgt (le_trans (le_max_right _ _) (le_max_right _ _))
    have hmul := mul_le_mul_of_nonneg_right hy_le_B (xGrid_pos hq1 t).le
    unfold y at hmul
    rwa [div_mul_cancel₀ _ (xGrid_pos hq1 t).ne'] at hmul

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

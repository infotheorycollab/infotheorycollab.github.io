import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.Defs
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.TailEntropy
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CitedInputs

/-!
# Section II: Propositions 1 and 2 (Schedule Refinement, Attainment, Uniqueness, Variational Bound)

This file formalizes:
- **Proposition 1 (`prop:refinement`)**:
  - Unconditional proof of the product-measure refinement parameters `θ_t = w_t / (S_{t-1} - r^t) ∈ [0, 1]`,
    inductive survival match `P(T̃ = t) = w_t`, `P(T̃ > t) = S_t`, and `Q_w(Ω_∞) = 1`.
  - Part 1: general measurable causal timing strategy refinement `I(π) ≥ I(U; T)`.
  - Part 2: countable auxiliary refinement preserving `I - γ E[T] ≥ 0`, `|supp| ≤ |U|`, and
    `sup_u P(U = u) ≤ sup_S ν({S})`.
- **Proposition 2 (`prop:attainment`)**:
  - Parity lower bound `c(q) ≥ (ln 2) / (1/q + 1) > 0` and strict upper bound `c(q) < ln 2`.
  - Attainment of `F(μ*) = 0`, uniqueness and full support `p*_t > 0` (`t ≥ 1`).
  - Variational KL inequality `-F(ν) ≥ D(v ‖ p*)` via nonnegative Bregman summands.
  - Upper bound `(1 - r^t) z_t ≤ h(r^t) + r^t H(G) + c r^t (t + 1/q)` and `limsup z_t ≤ 0`.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-! ### 1. Proposition 1: Product-Measure Schedule Refinement -/

/-- Product-measure inclusion probability `θ_t = w_t / (S_{t-1} - r^t)` (Eq. (7) of the paper). -/
def thetaRefine (q : ℝ) (w : DistN) (t : ℕ) : ℝ :=
  if t = 0 then 0
  else if 0 < w.surv (t - 1) - xGrid q t then
    w.p t / (w.surv (t - 1) - xGrid q t)
  else 0

/-- For any feasible distribution `w` on `ℕ≥1`, `θ_t ∈ [0, 1]` and
`θ_t * (S_{t-1} - r^t) = w_t` for every `t ≥ 1`. -/
lemma thetaRefine_mem_Icc_and_eq {q : ℝ} (w : DistN) (hw : w.Feasible q) {t : ℕ} (ht : 1 ≤ t) :
    0 ≤ thetaRefine q w t ∧ thetaRefine q w t ≤ 1 ∧
      thetaRefine q w t * (w.surv (t - 1) - xGrid q t) = w.p t := by
  have ht0 : t ≠ 0 := by omega
  have hsub : w.surv (t - 1) - w.surv t = w.p t := by
    have h := w.surv_sub_succ (t - 1)
    have h1 : t - 1 + 1 = t := by omega
    rwa [h1] at h
  have hfeas : xGrid q t ≤ w.surv t := hw t
  have hle : w.p t ≤ w.surv (t - 1) - xGrid q t := by linarith
  have hnonneg : 0 ≤ w.surv (t - 1) - xGrid q t := le_trans (w.nonneg t) hle
  unfold thetaRefine
  simp only [ht0, ↓reduceIte]
  split_ifs with hpos
  · refine ⟨div_nonneg (w.nonneg t) hpos.le, (div_le_one hpos).mpr hle, ?_⟩
    field_simp [hpos.ne']
  · push_neg at hpos
    have hzero : w.surv (t - 1) - xGrid q t = 0 := le_antisymm hpos hnonneg
    have hwp0 : w.p t = 0 := le_antisymm (by linarith) (w.nonneg t)
    simp [hzero, hwp0]

/-- Inductive survival sequence `S̃_t` of `T̃ = inf{s ∈ S : s ≥ G}` under `S ~ Q_w`:
`S̃_0 = 1`, `S̃_{t+1} = S̃_t - θ_{t+1} (S̃_t - r^{t+1})`. -/
def refineSurv (q : ℝ) (w : DistN) : ℕ → ℝ
  | 0 => 1
  | t + 1 => refineSurv q w t - thetaRefine q w (t + 1) * (refineSurv q w t - xGrid q (t + 1))

/-- Exact inductive match `P(T̃ > t) = S_t`, `P(T̃ = t) = w_t`, and `P(T̃ = ∞) = lim S̃_t = 0`. -/
lemma refineSurv_eq_and_tendsto {q : ℝ} (w : DistN) (hw : w.Feasible q) :
    (∀ t, refineSurv q w t = w.surv t) ∧
    (∀ t, 1 ≤ t → thetaRefine q w t * (refineSurv q w (t - 1) - xGrid q t) = w.p t) ∧
    Tendsto (refineSurv q w) atTop (𝓝 0) := by
  have hsurv : ∀ t, refineSurv q w t = w.surv t := by
    intro t
    induction t with
    | zero => exact w.surv_zero.symm
    | succ k ih =>
      unfold refineSurv
      rw [ih]
      have hth := (thetaRefine_mem_Icc_and_eq w hw (show 1 ≤ k + 1 by omega)).2.2
      simp only [Nat.add_sub_cancel] at hth
      rw [hth]
      have hsub := w.surv_sub_succ k
      linarith
  refine ⟨hsurv, ?_, ?_⟩
  · intro t ht
    rw [hsurv (t - 1)]
    exact (thetaRefine_mem_Icc_and_eq w hw ht).2.2
  · exact (w.surv_tendsto_zero).congr (fun t => (hsurv t).symm)

/-- **Proposition 1 (`prop:refinement`): Schedule Refinement.** -/
theorem proposition1_schedule_refinement
    (std : StandardAnalysisInput) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ S : GeneralTimingStrategy q,
      ∃ F : DAGFlow q, F.FiniteMean ∧
        (∀ t, F.outP t = S.outDist.p t) ∧
        F.mean = S.outDist.mean ∧
        S.mutualInfo ≤ F.mutualInfo) ∧
    (∀ (D : DiscreteStrategy q) (γ : ℝ),
      0 ≤ D.mutualInfo - γ * D.meanT →
      ∃ M : DiscreteScheduleMix q,
        0 ≤ M.flow.mutualInfo - γ * M.flow.mean ∧
        (∀ m, D.SupportLe m → M.SupportLe m) ∧
        D.maxAtom ≤ M.maxAtom) := by
  constructor
  · intro S
    obtain ⟨F, hfm, hout, hmi⟩ := std.kernel_refinement hq0 hq1 S
    refine ⟨F, hfm, hout, ?_, hmi⟩
    unfold DAGFlow.mean DistN.mean
    simp_rw [hout]
  · intro D γ hγ
    exact std.countable_table_refinement hq0 hq1 D γ hγ

/-! ### 2. Basic DAG Flow Identities (Output Normalization, Mean, Convex Combinations) -/

/-- Every DAG flow has `ρ_i ≤ 1` for all `i` (by induction / telescoping). -/
lemma DAGFlow.rho_le_one {q : ℝ} (F : DAGFlow q) (i : ℕ) : F.rho i ≤ 1 := by
  -- Prove by strong induction that ∑_{k ≤ i} (unspent flow leaving k to > i) = 1.
  -- Actually even simpler: for each n, ∑_{a ≤ n} ∑_{b > n} π_{a, b} = 1!
  have hcut : ∀ n : ℕ, ∑ a ∈ Finset.range (n + 1), (F.rho a - ∑ b ∈ Finset.range (n + 1), F.pi a b) = 1 := by
    intro n
    induction n with
    | zero =>
      simp [F.rho_zero, F.upper 0 0 le_rfl]
    | succ m ih =>
      have hsplit : ∑ a ∈ Finset.range (m + 2),
            (F.rho a - ∑ b ∈ Finset.range (m + 2), F.pi a b) =
          (∑ a ∈ Finset.range (m + 1), (F.rho a - ∑ b ∈ Finset.range (m + 1), F.pi a b)) +
          (F.rho (m + 1) - ∑ a ∈ Finset.range (m + 1), F.pi a (m + 1)) -
          ∑ b ∈ Finset.range (m + 2), F.pi (m + 1) b := by
        rw [Finset.sum_range_succ]
        have h1 : ∀ a ∈ Finset.range (m + 1),
            F.rho a - ∑ b ∈ Finset.range (m + 2), F.pi a b =
            (F.rho a - ∑ b ∈ Finset.range (m + 1), F.pi a b) - F.pi a (m + 1) := by
          intro a _
          rw [Finset.sum_range_succ]; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
        ring
      rw [hsplit, ih]
      have hin : ∑ a ∈ Finset.range (m + 1), F.pi a (m + 1) = F.rho (m + 1) :=
        F.in_sum (m + 1) (by omega)
      have hzero : ∑ b ∈ Finset.range (m + 2), F.pi (m + 1) b = 0 := by
        refine Finset.sum_eq_zero (fun b hb => ?_)
        exact F.upper (m + 1) b (by have := Finset.mem_range.mp hb; omega)
      linarith
  have hle_sum : F.rho i ≤ ∑ a ∈ Finset.range (i + 1), (F.rho a - ∑ b ∈ Finset.range (i + 1), F.pi a b) := by
    have hmem : i ∈ Finset.range (i + 1) := Finset.mem_range.mpr (Nat.lt_succ_self i)
    have hnonneg : ∀ a ∈ Finset.range (i + 1), 0 ≤ F.rho a - ∑ b ∈ Finset.range (i + 1), F.pi a b := by
      intro a _
      have hle : ∑ b ∈ Finset.range (i + 1), F.pi a b ≤ F.rho a := by
        rw [← (F.out_sum a).tsum_eq]
        exact (F.out_sum a).summable.sum_le_tsum _ (fun b _ => F.nonneg a b)
      linarith
    have hi_term : F.rho i - ∑ b ∈ Finset.range (i + 1), F.pi i b = F.rho i := by
      have hz : ∑ b ∈ Finset.range (i + 1), F.pi i b = 0 :=
        Finset.sum_eq_zero (fun b hb => F.upper i b (by have := Finset.mem_range.mp hb; omega))
      linarith
    rw [← hi_term]
    exact Finset.single_le_sum hnonneg hmem
  linarith [hcut i]

/-- Output distribution of any `DAGFlow q` sums to `1` (`HasSum F.outP 1`). -/
lemma DAGFlow.outP_hasSum_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (F : DAGFlow q) :
    HasSum F.outP 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (F.outP_nonneg hq0 hq1)]
  -- Show ∑_{j=0}^n p_j = 1 - ∑_{i=0}^n (ρ_i - ∑_{j=0}^n π_{ij}) x_i
  have hpart : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), F.outP j =
      1 - ∑ i ∈ Finset.range (n + 1), (F.rho i - ∑ j ∈ Finset.range (n + 1), F.pi i j) * xGrid q i := by
    intro n
    induction n with
    | zero =>
      simp [F.outP_zero, F.rho_zero, F.upper 0 0 le_rfl, xGrid]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      -- Expand outP (m + 1) = ∑_{i ≤ m} π_{i, m+1} (x_i - x_{m+1}) = ∑_{i ≤ m} π_{i, m+1} x_i - ρ_{m+1} x_{m+1}
      have hout : F.outP (m + 1) =
          (∑ i ∈ Finset.range (m + 1), F.pi i (m + 1) * xGrid q i) - F.rho (m + 1) * xGrid q (m + 1) := by
        unfold DAGFlow.outP edgeWeight
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, F.in_sum (m + 1) (by omega)]
      rw [hout]
      have hrange : ∑ i ∈ Finset.range (m + 1 + 1),
          (F.rho i - ∑ j ∈ Finset.range (m + 1 + 1), F.pi i j) * xGrid q i =
          (∑ i ∈ Finset.range (m + 1), (F.rho i - ∑ j ∈ Finset.range (m + 2), F.pi i j) * xGrid q i) +
          (F.rho (m + 1) - ∑ j ∈ Finset.range (m + 2), F.pi (m + 1) j) * xGrid q (m + 1) := by
        rw [Finset.sum_range_succ]
      rw [hrange]
      have hzero : ∑ j ∈ Finset.range (m + 2), F.pi (m + 1) j = 0 :=
        Finset.sum_eq_zero (fun j hj => F.upper (m + 1) j (by have := Finset.mem_range.mp hj; omega))
      rw [hzero, sub_zero]
      have h1 : ∀ i ∈ Finset.range (m + 1),
          (F.rho i - ∑ j ∈ Finset.range (m + 2), F.pi i j) * xGrid q i =
          (F.rho i - ∑ j ∈ Finset.range (m + 1), F.pi i j) * xGrid q i -
            F.pi i (m + 1) * xGrid q i := by
        intro i _
        rw [Finset.sum_range_succ]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
      ring
  -- Now show the remainder ∑_{i=0}^n (ρ_i - ∑_{j ≤ n} π_{ij}) x_i → 0 as n → ∞
  have hrem_tend : Tendsto
      (fun n => ∑ i ∈ Finset.range (n + 1),
        (F.rho i - ∑ j ∈ Finset.range (n + 1), F.pi i j) * xGrid q i)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- Choose K so that ∑_{i ≥ K} x_i = r^K / q < ε / 2
    have hpow : Tendsto (fun K : ℕ => xGrid q K / q) atTop (𝓝 0) := by
      have h1 : Tendsto (fun K : ℕ => (1 - q) ^ K) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
      simpa [xGrid] using h1.div_const q
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hpow) (ε / 2) (by linarith)
    have hK_lt : xGrid q K / q < ε / 2 := by
      have h := hK K le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (xGrid_pos hq1 K) hq0)] at h
      exact h
    -- For fixed i < K, ρ_i - ∑_{j ≤ n} π_{ij} → 0 as n → ∞
    have hpref_tend : Tendsto
        (fun n => ∑ i ∈ Finset.range K,
          (F.rho i - ∑ j ∈ Finset.range (n + 1), F.pi i j) * xGrid q i)
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ i ∈ Finset.range K, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finset_sum _ (fun i _ => ?_)
      have ht := (F.out_sum i).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      have hsub := (tendsto_const_nhds (x := F.rho i)).sub ht
      simpa using hsub.mul_const (xGrid q i)
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hpref_tend) (ε / 2) (by linarith)
    refine ⟨max N₁ K, fun n hn => ?_⟩
    have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hnK : K ≤ n + 1 := by omega
    rw [Real.dist_eq, sub_zero]
    have hnonneg_term : ∀ i, 0 ≤ (F.rho i - ∑ j ∈ Finset.range (n + 1), F.pi i j) * xGrid q i := by
      intro i
      have hle : ∑ j ∈ Finset.range (n + 1), F.pi i j ≤ F.rho i := by
        rw [← (F.out_sum i).tsum_eq]
        exact (F.out_sum i).summable.sum_le_tsum _ (fun j _ => F.nonneg i j)
      exact mul_nonneg (by linarith) (xGrid_pos hq1 i).le
    rw [abs_of_nonneg (Finset.sum_nonneg (fun i _ => hnonneg_term i))]
    rw [← Finset.sum_range_add_sum_Ico _ hnK]
    have hpart1 : ∑ i ∈ Finset.range K,
        (F.rho i - ∑ j ∈ Finset.range (n + 1), F.pi i j) * xGrid q i < ε / 2 := by
      have h := hN₁ n hnN₁
      rw [Real.dist_eq, sub_zero] at h
      exact lt_of_le_of_lt (le_abs_self _) h
    have hpart2 : ∑ i ∈ Finset.Ico K (n + 1),
        (F.rho i - ∑ j ∈ Finset.range (n + 1), F.pi i j) * xGrid q i ≤ xGrid q K / q := by
      have hle1 : ∑ i ∈ Finset.Ico K (n + 1),
          (F.rho i - ∑ j ∈ Finset.range (n + 1), F.pi i j) * xGrid q i ≤
          ∑ i ∈ Finset.Ico K (n + 1), xGrid q i := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have h1 : F.rho i - ∑ j ∈ Finset.range (n + 1), F.pi i j ≤ 1 := by
          have hs : 0 ≤ ∑ j ∈ Finset.range (n + 1), F.pi i j :=
            Finset.sum_nonneg (fun j _ => F.nonneg i j)
          linarith [F.rho_le_one i]
        nlinarith [xGrid_pos hq1 i]
      have hgeom : ∑ i ∈ Finset.Ico K (n + 1), xGrid q i ≤ xGrid q K / q := by
        have hsum_geom : HasSum (fun k : ℕ => xGrid q K * (1 - q) ^ k) (xGrid q K / q) := by
          have hg := (hasSum_geometric_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - q)
            (by linarith : 1 - q < 1)).mul_left (xGrid q K)
          convert hg using 1
          ring
        have heq : ∑ i ∈ Finset.Ico K (n + 1), xGrid q i =
            ∑ k ∈ Finset.range (n + 1 - K), xGrid q K * (1 - q) ^ k := by
          rw [Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          unfold xGrid; rw [pow_add]
        rw [heq]
        exact hsum_geom.summable.sum_le_tsum _ (fun k _ => mul_nonneg (xGrid_pos hq1 K).le
          (pow_nonneg (by linarith) k)) |> fun h => by rwa [hsum_geom.tsum_eq] at h
      linarith
    linarith
  -- Conclude via shift n ↦ n + 1
  have ht1 : Tendsto (fun n => ∑ j ∈ Finset.range (n + 1), F.outP j) atTop (𝓝 1) := by
    simp_rw [hpart]
    simpa using tendsto_const_nhds.sub hrem_tend
  exact (tendsto_add_atTop_iff_nat 1).mp ht1

/-- Package a `DAGFlow q` output as a `DistN`. -/
def DAGFlow.toDistN {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (F : DAGFlow q) : DistN where
  p := F.outP
  zero_eq := F.outP_zero
  nonneg := F.outP_nonneg hq0 hq1
  hasSum_one := F.outP_hasSum_one hq0 hq1

/-- Gibbs' inequality against `Geom(1/2)`: for any finite-mean `DistN`, `H(p) ≤ (ln 2) * E[T]`. -/
lemma DistN.entropy_le_log2_mul_mean (d : DistN) (hm : d.FiniteMean) :
    d.entropy ≤ Real.log 2 * d.mean := by
  have hs_ent := d.summable_entropy hm
  have hgeom : HasSum (fun t : ℕ => if t = 0 then (0 : ℝ) else (1 / 2 : ℝ) ^ t) 1 := by
    have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have h1 := hg.mul_left (1 / 2 : ℝ)
    have h2 : (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 := by norm_num
    rw [h2] at h1
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun t => by split_ifs; exacts [le_rfl, by positivity])]
    have hshift : Tendsto (fun n => ∑ t ∈ Finset.range (n + 1), if t = 0 then (0 : ℝ) else (1 / 2 : ℝ) ^ t)
        atTop (𝓝 1) := by
      have heq : ∀ n, ∑ t ∈ Finset.range (n + 1), (if t = 0 then (0 : ℝ) else (1 / 2 : ℝ) ^ t) =
          ∑ k ∈ Finset.range n, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
        intro n
        rw [Finset.sum_range_succ']
        simp only [↓reduceIte, add_zero, Nat.succ_ne_zero]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [pow_succ']
      simp_rw [heq]
      exact h1.tendsto_sum_nat
    exact (tendsto_add_atTop_iff_nat 1).mp hshift
  -- Pointwise: negMulLog (d.p t) ≤ (ln 2) * (t * d.p t) + (1/2)^t - d.p t
  have hpt : ∀ t : ℕ, negMulLog (d.p t) ≤
      Real.log 2 * ((t : ℝ) * d.p t) + (if t = 0 then (0 : ℝ) else (1 / 2 : ℝ) ^ t) - d.p t := by
    intro t
    cases t with
    | zero => simp [d.zero_eq, negMulLog_zero]
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hwpos : 0 < (1 / 2 : ℝ) ^ (k + 1) := by positivity
      have hb := bregman_nonneg (d.nonneg (k + 1)) hwpos
      unfold bregman at hb
      unfold negMulLog
      by_cases hp0 : d.p (k + 1) = 0
      · simp [hp0]
      · simp only [hp0, ↓reduceIte] at hb
        have hppos : 0 < d.p (k + 1) := lt_of_le_of_ne (d.nonneg (k + 1)) (Ne.symm hp0)
        rw [Real.log_div hppos.ne' hwpos.ne', Real.log_pow, one_div, Real.log_inv] at hb
        linarith
  have hs_rhs : Summable (fun t : ℕ =>
      Real.log 2 * ((t : ℝ) * d.p t) + (if t = 0 then (0 : ℝ) else (1 / 2 : ℝ) ^ t) - d.p t) :=
    ((hm.mul_left (Real.log 2)).add hgeom.summable).sub d.hasSum_one.summable
  have hle := hs_ent.tsum_le_tsum hpt hs_rhs
  rw [Summable.tsum_sub ((hm.mul_left (Real.log 2)).add hgeom.summable) d.hasSum_one.summable,
    Summable.tsum_add (hm.mul_left (Real.log 2)) hgeom.summable,
    tsum_mul_left, hgeom.tsum_eq, d.hasSum_one.tsum_eq] at hle
  unfold DistN.entropy DistN.mean
  linarith

/-- Every `DAGFlow q` has strictly positive conditional entropy `F.condEnt > 0`. -/
lemma DAGFlow.condEnt_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (F : DAGFlow q)
    (hsum : Summable (fun j => ∑ i ∈ Finset.range j, F.pi i j * negMulLog (edgeWeight q i j))) :
    0 < F.condEnt := by
  -- Since ∑_j π_{0, j} = ρ_0 = 1, there exists j ≥ 1 with π_{0, j} > 0
  have hex : ∃ j : ℕ, 0 < F.pi 0 j := by
    by_contra hall
    push_neg at hall
    have hzero : ∀ j, F.pi 0 j = 0 := fun j => le_antisymm (hall j) (F.nonneg 0 j)
    have h1 := (F.out_sum 0).tsum_eq
    simp [hzero, F.rho_zero] at h1
  obtain ⟨j, hjpos⟩ := hex
  have hj1 : 0 < j := by
    by_contra hle; push_neg at hle
    have := F.upper 0 j (by omega); linarith
  have hwpos : 0 < edgeWeight q 0 j := edgeWeight_pos hq0 hq1 hj1
  have hwlt1 : edgeWeight q 0 j < 1 := edgeWeight_lt_one hq0 hq1 hj1
  have hneg_pos : 0 < negMulLog (edgeWeight q 0 j) := by
    unfold negMulLog
    have hlog := Real.log_neg hwpos hwlt1
    nlinarith
  have hterm_pos : 0 < F.pi 0 j * negMulLog (edgeWeight q 0 j) := mul_pos hjpos hneg_pos
  have h0_mem : 0 ∈ Finset.range j := Finset.mem_range.mpr hj1
  have hnonneg_inner : ∀ i ∈ Finset.range j, 0 ≤ F.pi i j * negMulLog (edgeWeight q i j) := by
    intro i hi
    have hij := Finset.mem_range.mp hi
    exact mul_nonneg (F.nonneg i j)
      (negMulLog_nonneg (edgeWeight_pos hq0 hq1 hij).le (edgeWeight_lt_one hq0 hq1 hij).le)
  have hrow_pos : 0 < ∑ i ∈ Finset.range j, F.pi i j * negMulLog (edgeWeight q i j) :=
    lt_of_lt_of_le hterm_pos (Finset.single_le_sum hnonneg_inner h0_mem)
  have hnonneg_row : ∀ m : ℕ, 0 ≤ ∑ i ∈ Finset.range m, F.pi i m * negMulLog (edgeWeight q i m) := by
    intro m
    refine Finset.sum_nonneg (fun i hi => ?_)
    have him := Finset.mem_range.mp hi
    exact mul_nonneg (F.nonneg i m)
      (negMulLog_nonneg (edgeWeight_pos hq0 hq1 him).le (edgeWeight_lt_one hq0 hq1 him).le)
  unfold DAGFlow.condEnt
  exact lt_of_lt_of_le hrow_pos (hsum.le_tsum j (fun m _ => hnonneg_row m))

/-- Conditional entropy of any finite-mean `DAGFlow q` is summable. -/
lemma DAGFlow.condEnt_summable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (F : DAGFlow q)
    (hfm : F.FiniteMean) :
    Summable (fun j => ∑ i ∈ Finset.range j, F.pi i j * negMulLog (edgeWeight q i j)) := by
  -- For i < j, w_{ij} ≥ q * r^j, so -log w_{ij} ≤ -log q + a * j ≤ (|log q| + a) * j
  have hbound : ∀ j : ℕ,
      ∑ i ∈ Finset.range j, F.pi i j * negMulLog (edgeWeight q i j) ≤
      (|Real.log q| + aParam q) * ((j : ℝ) * F.outP j) := by
    intro j
    cases j with
    | zero => simp [F.outP_zero]
    | succ k =>
      unfold DAGFlow.outP
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hij : i < k + 1 := Finset.mem_range.mp hi
      have hwpos := edgeWeight_pos hq0 hq1 hij
      have hwlt1 := edgeWeight_lt_one hq0 hq1 hij
      have hw_ge : q * xGrid q (k + 1) ≤ edgeWeight q i (k + 1) := by
        have h1 : xGrid q (k + 1) ≤ xGrid q (i + 1) := by
          rcases (show i + 1 ≤ k + 1 by omega).eq_or_lt with heq | hlt
          · rw [heq]
          · exact (xGrid_strictAnti hq0 hq1 hlt).le
        have h2 : edgeWeight q i (i + 1) = q * xGrid q i := by
          unfold edgeWeight xGrid; rw [pow_succ]; ring
        have h3 : q * xGrid q (k + 1) ≤ q * xGrid q i :=
          mul_le_mul_of_nonneg_left (xGrid_strictAnti hq0 hq1 hij).le hq0.le
        unfold edgeWeight at *
        linarith
      have hlog : -Real.log (edgeWeight q i (k + 1)) ≤ (|Real.log q| + aParam q) * ((k + 1 : ℕ) : ℝ) := by
        have h1 : Real.log (q * xGrid q (k + 1)) ≤ Real.log (edgeWeight q i (k + 1)) :=
          Real.log_le_log (mul_pos hq0 (xGrid_pos hq1 (k + 1))) hw_ge
        rw [Real.log_mul hq0.ne' (xGrid_pos hq1 (k + 1)).ne'] at h1
        have h2 : Real.log (xGrid q (k + 1)) = -aParam q * ((k + 1 : ℕ) : ℝ) := by
          unfold xGrid aParam; rw [Real.log_pow]; ring
        rw [h2] at h1
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have h3 : -Real.log q ≤ |Real.log q| := neg_le_abs _
        nlinarith [abs_nonneg (Real.log q)]
      have hneg : negMulLog (edgeWeight q i (k + 1)) ≤
          (|Real.log q| + aParam q) * ((k + 1 : ℕ) : ℝ) * edgeWeight q i (k + 1) := by
        unfold negMulLog
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hneg (F.nonneg i (k + 1))
      linarith
  have hnonneg : ∀ j : ℕ, 0 ≤ ∑ i ∈ Finset.range j, F.pi i j * negMulLog (edgeWeight q i j) := by
    intro j
    refine Finset.sum_nonneg (fun i hi => ?_)
    have hij := Finset.mem_range.mp hi
    exact mul_nonneg (F.nonneg i j)
      (negMulLog_nonneg (edgeWeight_pos hq0 hq1 hij).le (edgeWeight_lt_one hq0 hq1 hij).le)
  exact Summable.of_nonneg_of_le hnonneg hbound (hfm.mul_left _)

/-- Every finite-mean `DAGFlow q` satisfies `I(F) < (ln 2) * E[T]` and hence `R(F) < ln 2`. -/
lemma DAGFlow.rate_lt_log2 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (F : DAGFlow q) (hfm : F.FiniteMean) :
    F.mutualInfo < Real.log 2 * F.mean ∧ F.rate < Real.log 2 := by
  set d := F.toDistN hq0 hq1
  have hmean_ge1 : 1 ≤ F.mean := d.mean_ge_one hfm
  have hmean_pos : 0 < F.mean := lt_of_lt_of_le one_pos hmean_ge1
  have hent := d.entropy_le_log2_mul_mean hfm
  have hcond_pos := F.condEnt_pos hq0 hq1 (F.condEnt_summable hq0 hq1 hfm)
  have hmi : F.mutualInfo < Real.log 2 * F.mean := by
    unfold DAGFlow.mutualInfo
    have h1 : F.margEnt = d.entropy := rfl
    have h2 : F.mean = d.mean := rfl
    rw [h1, h2]
    linarith
  refine ⟨hmi, ?_⟩
  unfold DAGFlow.rate
  exact (div_lt_iff₀ hmean_pos).mpr hmi

/-! ### 3. Explicit Parity Flow: Lower Bound `c(q) ≥ (ln 2) / (1/q + 1) > 0` -/

/-- Parity flow mixing `S_0 = {2, 4, ...}` and `S_1 = {1, 3, ...}` with equal weight `1/2`. -/
def parityFlow (q : ℝ) : DAGFlow q where
  pi i j :=
    if i = 0 ∧ (j = 1 ∨ j = 2) then 1 / 2
    else if 1 ≤ i ∧ j = i + 2 then 1 / 2
    else 0
  rho i := if i = 0 then 1 else 1 / 2
  nonneg := fun i j => by split_ifs <;> norm_num
  upper := fun i j hij => by split_ifs <;> first | omega | rfl
  rho_zero := by simp
  out_sum := fun i => by
    cases i with
    | zero =>
      have heq : (fun j => if (0 : ℕ) = 0 ∧ (j = 1 ∨ j = 2) then (1 / 2 : ℝ)
          else if 1 ≤ (0 : ℕ) ∧ j = 0 + 2 then 1 / 2 else 0) =
          (fun j => (if j = 1 then (1 / 2 : ℝ) else 0) + (if j = 2 then (1 / 2 : ℝ) else 0)) := by
        ext j; by_cases h1 : j = 1 <;> by_cases h2 : j = 2 <;> simp [h1, h2]
      rw [heq]
      have hs1 : HasSum (fun j : ℕ => if j = 1 then (1 / 2 : ℝ) else 0) (1 / 2) := hasSum_ite_eq 1 _
      have hs2 : HasSum (fun j : ℕ => if j = 2 then (1 / 2 : ℝ) else 0) (1 / 2) := hasSum_ite_eq 2 _
      have hadd := hs1.add hs2
      norm_num at hadd
      simpa using hadd
    | succ k =>
      have heq : (fun j => if k + 1 = 0 ∧ (j = 1 ∨ j = 2) then (1 / 2 : ℝ)
          else if 1 ≤ k + 1 ∧ j = k + 1 + 2 then 1 / 2 else 0) =
          (fun j => if j = k + 3 then (1 / 2 : ℝ) else 0) := by
        ext j; by_cases h : j = k + 3 <;> simp [h] <;> omega
      rw [heq]
      simpa using hasSum_ite_eq (k + 3) (1 / 2 : ℝ)
  in_sum := fun j hj => by
    match j with
    | 0 => omega
    | 1 => simp
    | 2 => simp [Finset.sum_range_succ]
    | k + 3 =>
      have hmem : k + 1 ∈ Finset.range (k + 3) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (k + 1)]
      · simp
      · intro i hi hne
        split_ifs with h1 h2
        · omega
        · omega
        · rfl
      · intro h; exact absurd hmem h

/-- The parity flow has finite mean `≤ 1/q + 1` and exact mutual information `ln 2`. -/
lemma parityFlow_props {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (parityFlow q).FiniteMean ∧
    (parityFlow q).mean ≤ 1 / q + 1 ∧
    (parityFlow q).mutualInfo = Real.log 2 := by
  have hout : ∀ j : ℕ, (parityFlow q).outP j =
      if j = 0 then 0
      else if j = 1 then (1 / 2 : ℝ) * edgeWeight q 0 1
      else if j = 2 then (1 / 2 : ℝ) * edgeWeight q 0 2
      else (1 / 2 : ℝ) * edgeWeight q (j - 2) j := by
    intro j
    match j with
    | 0 => simp [DAGFlow.outP]
    | 1 => simp [DAGFlow.outP, parityFlow]
    | 2 => simp [DAGFlow.outP, parityFlow, Finset.sum_range_succ]
    | k + 3 =>
      unfold DAGFlow.outP
      have hmem : k + 1 ∈ Finset.range (k + 3) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (k + 1)]
      · simp [parityFlow]
      · intro i _ hne
        simp only [parityFlow]
        split_ifs <;> try omega
        simp
      · intro h; exact absurd hmem h
  -- Mean bound: for j ≥ 1, p_j ≤ (1/2) * r^(j - 2) (and j * r^(j-2) is summable)
  -- More precisely: mean = ∑_{k ≥ 1} (2k - 1) (1/2) w_{2k-3, 2k-1} + ∑_{k ≥ 1} (2k) (1/2) w_{2k-2, 2k}
  -- Even simpler: ∑_{j ≥ 1} j p_j = ∑_{j ≥ 0} S_j where S_j = surv(j) ≤ r^(j - 1) for j ≥ 1!
  -- Let's bound j * p_j directly for summability, and compute the exact sum!
  have hgeom_lin : Summable (fun j : ℕ => (j : ℝ) * (1 - q) ^ j) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 1
      (by rw [Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith : ‖(1 - q : ℝ)‖ < 1)
    simpa using h
  have hfm : (parityFlow q).FiniteMean := by
    unfold DAGFlow.FiniteMean
    have hle : ∀ j : ℕ, (j : ℝ) * (parityFlow q).outP j ≤
        (1 / (1 - q) ^ 2) * ((j : ℝ) * (1 - q) ^ j) := by
      intro j
      rw [hout j]
      have hrpos : 0 < 1 - q := by linarith
      have hrle1 : 1 - q ≤ 1 := by linarith
      split_ifs with h0 h1 h2
      · subst h0; simp
      · subst h1
        have hw : edgeWeight q 0 1 ≤ 1 := by linarith [edgeWeight_lt_one hq0 hq1 (show 0 < 1 by omega)]
        have h1' : (1 : ℝ) ≤ 1 / (1 - q) := by rw [one_le_div hrpos]; linarith
        have h2' : (1 / 2 : ℝ) * edgeWeight q 0 1 ≤ 1 / (1 - q) := by linarith
        calc (1 : ℝ) * ((1 / 2 : ℝ) * edgeWeight q 0 1)
            ≤ 1 / (1 - q) := by linarith
          _ = 1 / (1 - q) ^ 2 * ((1 : ℝ) * (1 - q) ^ 1) := by field_simp [hrpos.ne']
      · subst h2
        have hw : edgeWeight q 0 2 ≤ 1 := by linarith [edgeWeight_lt_one hq0 hq1 (show 0 < 2 by omega)]
        calc (2 : ℝ) * ((1 / 2 : ℝ) * edgeWeight q 0 2)
            ≤ 1 := by linarith
          _ ≤ 2 := by norm_num
          _ = 1 / (1 - q) ^ 2 * ((2 : ℝ) * (1 - q) ^ 2) := by field_simp [hrpos.ne']
      · have hj3 : 3 ≤ j := by omega
        have hw : edgeWeight q (j - 2) j ≤ xGrid q (j - 2) := edgeWeight_le_xGrid hq1 _ _
        have hpow : xGrid q (j - 2) = (1 / (1 - q) ^ 2) * (1 - q) ^ j := by
          unfold xGrid
          have hj_eq : j = (j - 2) + 2 := by omega
          conv_rhs => rw [hj_eq, pow_add]
          field_simp [hrpos.ne']
        nlinarith [Nat.cast_nonneg (α := ℝ) j, xGrid_pos hq1 (j - 2)]
    exact Summable.of_nonneg_of_le
      (fun j => mul_nonneg (Nat.cast_nonneg j) ((parityFlow q).outP_nonneg hq0 hq1 j))
      hle (hgeom_lin.mul_left _)
  -- Exact partial sum formula for n ≥ 2:
  -- ∑_{j=0}^n j p_j = 1/2 + ∑_{k=0}^{n-2} r^k - (1/2)(n-1) r^{n-1} - (1/2) n r^n
  have hmean_le : (parityFlow q).mean ≤ 1 / q + 1 := by
    have hpart_eq : ∀ n : ℕ, 2 ≤ n →
        ∑ j ∈ Finset.range (n + 1), (j : ℝ) * (parityFlow q).outP j =
          1 / 2 + (∑ k ∈ Finset.range (n - 1), (1 - q) ^ k) -
          (1 / 2 : ℝ) * ((n - 1 : ℕ) : ℝ) * (1 - q) ^ (n - 1) -
          (1 / 2 : ℝ) * (n : ℝ) * (1 - q) ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        by_cases hm2 : m = 1
        · subst hm2
          simp [Finset.sum_range_succ, hout, edgeWeight, xGrid]
          ring
        · have hm_ge2 : 2 ≤ m := by omega
          rw [Finset.sum_range_succ, ih hm_ge2]
          have hout_m1 : (parityFlow q).outP (m + 1) =
              (1 / 2 : ℝ) * ((1 - q) ^ (m - 1) - (1 - q) ^ (m + 1)) := by
            rw [hout (m + 1)]
            have h1 : m + 1 ≠ 0 := by omega
            have h2 : m + 1 ≠ 1 := by omega
            have h3 : m + 1 ≠ 2 := by omega
            simp only [h1, h2, h3, ↓reduceIte, edgeWeight, xGrid]
            have hsub : m + 1 - 2 = m - 1 := by omega
            rw [hsub]
          rw [hout_m1]
          have hsub_eq : (m + 1 - 1 : ℕ) = m := by omega
          rw [hsub_eq]
          have hsum_split : ∑ k ∈ Finset.range m, (1 - q) ^ k =
              (∑ k ∈ Finset.range (m - 1), (1 - q) ^ k) + (1 - q) ^ (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ]
          rw [hsum_split]
          have hcast1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
          rw [hcast1]
          push_cast
          ring
    have hgeom_sum : HasSum (fun k : ℕ => (1 - q) ^ k) (1 / q) := by
      have hg := hasSum_geometric_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - q)
        (by linarith : 1 - q < 1)
      convert hg using 1
      ring
    have hpart_le : ∀ n : ℕ, 2 ≤ n →
        ∑ j ∈ Finset.range (n + 1), (j : ℝ) * (parityFlow q).outP j ≤ 1 / q + 1 := by
      intro n hn
      rw [hpart_eq n hn]
      have h1 : ∑ k ∈ Finset.range (n - 1), (1 - q) ^ k ≤ 1 / q := by
        rw [← hgeom_sum.tsum_eq]
        exact hgeom_sum.summable.sum_le_tsum _ (fun k _ => pow_nonneg (by linarith) k)
      have h2 : 0 ≤ (1 / 2 : ℝ) * ((n - 1 : ℕ) : ℝ) * (1 - q) ^ (n - 1) := by
        have : 0 ≤ 1 - q := by linarith
        positivity
      have h3 : 0 ≤ (1 / 2 : ℝ) * (n : ℝ) * (1 - q) ^ n := by
        have : 0 ≤ 1 - q := by linarith
        positivity
      linarith
    have htend := hfm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact le_of_tendsto htend (eventually_atTop.mpr ⟨2, hpart_le⟩)
  -- Exact mutual information: I(parityFlow) = ln 2
  have hmi : (parityFlow q).mutualInfo = Real.log 2 := by
    have hrow_diff : ∀ j : ℕ,
        negMulLog ((parityFlow q).outP j) -
          ∑ i ∈ Finset.range j, (parityFlow q).pi i j * negMulLog (edgeWeight q i j) =
        Real.log 2 * (parityFlow q).outP j := by
      intro j
      have hhelper : ∀ w : ℝ, 0 < w →
          negMulLog ((1 / 2 : ℝ) * w) - (1 / 2 : ℝ) * negMulLog w =
            Real.log 2 * ((1 / 2 : ℝ) * w) := by
        intro w hw
        unfold negMulLog
        rw [Real.log_mul (by norm_num) hw.ne', one_div, Real.log_inv]
        ring
      match j with
      | 0 => simp [DAGFlow.outP, negMulLog_zero]
      | 1 =>
        rw [hout 1]; simp only [one_ne_zero, ↓reduceIte]
        have hsum1 : ∑ i ∈ Finset.range 1, (parityFlow q).pi i 1 * negMulLog (edgeWeight q i 1) =
            (1 / 2 : ℝ) * negMulLog (edgeWeight q 0 1) := by simp [parityFlow]
        rw [hsum1]
        exact hhelper _ (edgeWeight_pos hq0 hq1 (by omega))
      | 2 =>
        rw [hout 2]; simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
        have hsum2 : ∑ i ∈ Finset.range 2, (parityFlow q).pi i 2 * negMulLog (edgeWeight q i 2) =
            (1 / 2 : ℝ) * negMulLog (edgeWeight q 0 2) := by
          simp [Finset.sum_range_succ, parityFlow]
        rw [hsum2]
        exact hhelper _ (edgeWeight_pos hq0 hq1 (by omega))
      | k + 3 =>
        rw [hout (k + 3)]
        have h1 : k + 3 ≠ 0 := by omega
        have h2 : k + 3 ≠ 1 := by omega
        have h3 : k + 3 ≠ 2 := by omega
        simp only [h1, h2, h3, ↓reduceIte]
        have hsub : k + 3 - 2 = k + 1 := by omega
        rw [hsub]
        have hmem : k + 1 ∈ Finset.range (k + 3) := Finset.mem_range.mpr (by omega)
        have hsumk : ∑ i ∈ Finset.range (k + 3),
            (parityFlow q).pi i (k + 3) * negMulLog (edgeWeight q i (k + 3)) =
            (1 / 2 : ℝ) * negMulLog (edgeWeight q (k + 1) (k + 3)) := by
          rw [Finset.sum_eq_single (k + 1)]
          · simp [parityFlow]
          · intro i _ hne
            simp only [parityFlow]
            split_ifs <;> try omega
            simp
          · intro h; exact absurd hmem h
        rw [hsumk]
        exact hhelper _ (edgeWeight_pos hq0 hq1 (by omega))
    have hs_marg : Summable (fun j => negMulLog ((parityFlow q).outP j)) :=
      ((parityFlow q).toDistN hq0 hq1).summable_entropy hfm
    have hs_cond : Summable (fun j => ∑ i ∈ Finset.range j,
        (parityFlow q).pi i j * negMulLog (edgeWeight q i j)) :=
      (parityFlow q).condEnt_summable hq0 hq1 hfm
    unfold DAGFlow.mutualInfo DAGFlow.margEnt DAGFlow.condEnt
    rw [← hs_marg.tsum_sub hs_cond]
    simp_rw [hrow_diff]
    rw [tsum_mul_left, ((parityFlow q).outP_hasSum_one hq0 hq1).tsum_eq, mul_one]
  exact ⟨hfm, hmean_le, hmi⟩

/-- Capacity bounds: `(ln 2)/(1/q + 1) ≤ capNats q` and `capNats q ≤ ln 2` (strict `< ln 2`
follows once an optimizer exists). -/
lemma capNats_bounds {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Real.log 2 / (1 / q + 1) ≤ capNats q ∧ capNats q ≤ Real.log 2 := by
  have hbdd : BddAbove { v : ℝ | ∃ F : DAGFlow q, F.FiniteMean ∧ v = F.rate } := by
    refine ⟨Real.log 2, ?_⟩
    rintro v ⟨F, hfm, rfl⟩
    exact (F.rate_lt_log2 hq0 hq1 hfm).2.le
  obtain ⟨hfm, hmean_le, hmi⟩ := parityFlow_props hq0 hq1
  have hmean_pos : 0 < (parityFlow q).mean :=
    lt_of_lt_of_le one_pos (((parityFlow q).toDistN hq0 hq1).mean_ge_one hfm)
  have hrate_ge : Real.log 2 / (1 / q + 1) ≤ (parityFlow q).rate := by
    unfold DAGFlow.rate
    rw [hmi]
    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le hmean_pos hmean_le
  have hle : (parityFlow q).rate ≤ capNats q :=
    le_csSup hbdd ⟨parityFlow q, hfm, rfl⟩
  have hne : { v : ℝ | ∃ F : DAGFlow q, F.FiniteMean ∧ v = F.rate }.Nonempty :=
    ⟨(parityFlow q).rate, parityFlow q, hfm, rfl⟩
  have hupper : capNats q ≤ Real.log 2 := by
    refine csSup_le hne ?_
    rintro v ⟨F, hfmF, rfl⟩
    exact (F.rate_lt_log2 hq0 hq1 hfmF).2.le
  exact ⟨le_trans hrate_ge hle, hupper⟩

/-- Every finite-mean `DAGFlow q` satisfies `lagrangian q F ≤ 0`. -/
lemma lagrangian_nonpos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (F : DAGFlow q) (hfm : F.FiniteMean) :
    lagrangian q F ≤ 0 := by
  have hbdd : BddAbove { v : ℝ | ∃ F : DAGFlow q, F.FiniteMean ∧ v = F.rate } := by
    refine ⟨Real.log 2, ?_⟩
    rintro v ⟨G, hfmG, rfl⟩
    exact (G.rate_lt_log2 hq0 hq1 hfmG).2.le
  have hrate_le : F.rate ≤ capNats q := le_csSup hbdd ⟨F, hfm, rfl⟩
  have hmean_pos : 0 < F.mean :=
    lt_of_lt_of_le one_pos ((F.toDistN hq0 hq1).mean_ge_one hfm)
  have h1 := (div_le_iff₀ hmean_pos).mp hrate_le
  unfold lagrangian
  linarith

/-! ### 4. Convex Combinations of DAG Flows and Variational KL Bound (Prop. 2(3)) -/

/-- Convex combination `(1 - δ) F₁ + δ F₂` of two `DAGFlow q`s for `δ ∈ [0, 1]`. -/
def DAGFlow.mix {q : ℝ} (F₁ F₂ : DAGFlow q) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : DAGFlow q where
  pi i j := (1 - δ) * F₁.pi i j + δ * F₂.pi i j
  rho i := (1 - δ) * F₁.rho i + δ * F₂.rho i
  nonneg := fun i j => add_nonneg (mul_nonneg (by linarith) (F₁.nonneg i j))
    (mul_nonneg hδ0 (F₂.nonneg i j))
  upper := fun i j hij => by rw [F₁.upper i j hij, F₂.upper i j hij]; ring
  rho_zero := by rw [F₁.rho_zero, F₂.rho_zero]; ring
  out_sum := fun i => ((F₁.out_sum i).mul_left (1 - δ)).add ((F₂.out_sum i).mul_left δ)
  in_sum := fun j hj => by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      F₁.in_sum j hj, F₂.in_sum j hj]

lemma DAGFlow.mix_outP {q : ℝ} (F₁ F₂ : DAGFlow q) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (j : ℕ) :
    (F₁.mix F₂ hδ0 hδ1).outP j = (1 - δ) * F₁.outP j + δ * F₂.outP j := by
  unfold DAGFlow.outP DAGFlow.mix
  simp_rw [add_mul, mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

lemma DAGFlow.mix_finiteMean {q : ℝ} (F₁ F₂ : DAGFlow q) (h1 : F₁.FiniteMean) (h2 : F₂.FiniteMean)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (F₁.mix F₂ hδ0 hδ1).FiniteMean := by
  unfold DAGFlow.FiniteMean
  have heq : (fun j : ℕ => (j : ℝ) * (F₁.mix F₂ hδ0 hδ1).outP j) =
      fun j : ℕ => (1 - δ) * ((j : ℝ) * F₁.outP j) + δ * ((j : ℝ) * F₂.outP j) := by
    ext j; rw [F₁.mix_outP F₂ hδ0 hδ1 j]; ring
  rw [heq]
  exact (h1.mul_left (1 - δ)).add (h2.mul_left δ)

/-- Pointwise entropy convexity identity via Bregman summands:
for `p, v ≥ 0`, `δ ∈ (0, 1)`, and `p_δ = (1 - δ) p + δ v > 0`:
`negMulLog p_δ - (1 - δ) negMulLog p - δ negMulLog v = (1 - δ) bregman p p_δ + δ bregman v p_δ`. -/
lemma negMulLog_mix_eq_bregman {p v δ : ℝ} (hp : 0 ≤ p) (hv : 0 ≤ v) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let pδ := (1 - δ) * p + δ * v
    negMulLog pδ - (1 - δ) * negMulLog p - δ * negMulLog v =
      (1 - δ) * bregman p pδ + δ * bregman v pδ := by
  intro pδ
  by_cases hp0 : p = 0 <;> by_cases hv0 : v = 0
  · subst hp0; subst hv0
    have : pδ = 0 := by unfold pδ; ring
    simp [this, negMulLog, bregman]
  · subst hp0
    have hvpos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
    have hpδpos : 0 < pδ := by unfold pδ; nlinarith
    unfold negMulLog bregman
    simp only [↓reduceIte, hv0, Real.log_div hvpos.ne' hpδpos.ne']
    unfold pδ; ring
  · subst hv0
    have hppos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    have hpδpos : 0 < pδ := by unfold pδ; nlinarith
    unfold negMulLog bregman
    simp only [↓reduceIte, hp0, Real.log_div hppos.ne' hpδpos.ne']
    unfold pδ; ring
  · have hppos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    have hvpos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
    have hpδpos : 0 < pδ := by unfold pδ; nlinarith
    unfold negMulLog bregman
    simp only [hp0, hv0, ↓reduceIte, Real.log_div hppos.ne' hpδpos.ne',
      Real.log_div hvpos.ne' hpδpos.ne']
    unfold pδ; ring

/-- Variational KL inequality (Prop. 2(3)) and full-support consequence:
if `F*` attains `lagrangian q F* = 0`, then for every finite-mean `F : DAGFlow q`:
(a) `F.outP t > 0 → F*.outP t > 0` for all `t`, and
(b) if `F*.outP t > 0` for all `t ≥ 1`, then `D(v ‖ p*) ≤ -F(ν)`. -/
lemma variational_bregman_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (Fstar F : DAGFlow q) (hfm_star : Fstar.FiniteMean) (hfm : F.FiniteMean)
    (hopt : lagrangian q Fstar = 0) :
    (∀ t, 0 < F.outP t → 0 < Fstar.outP t) ∧
    (∀ K : ℕ, ∑ t ∈ Finset.range K, bregman (F.outP t) (Fstar.outP t) ≤ -lagrangian q F) := by
  -- For any δ ∈ (0, 1), F_δ = (1 - δ) F* + δ F obeys:
  -- δ * ∑_{t < K} bregman (F.outP t) (p_δ t) ≤ -δ * lagrangian q F
  have hdelta_bound : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∀ K : ℕ, ∑ t ∈ Finset.range K, bregman (F.outP t) ((1 - δ) * Fstar.outP t + δ * F.outP t) ≤
        -lagrangian q F := by
    intro δ hδ0 hδ1 K
    set Fδ := Fstar.mix F hδ0.le hδ1.le
    have hfmδ := Fstar.mix_finiteMean F hfm_star hfm hδ0.le hδ1.le
    have hlag_le : lagrangian q Fδ ≤ 0 := lagrangian_nonpos hq0 hq1 Fδ hfmδ
    -- Compute lagrangian q Fδ - (1 - δ) lagrangian q F* - δ lagrangian q F
    have hmean_mix : Fδ.mean = (1 - δ) * Fstar.mean + δ * F.mean := by
      unfold DAGFlow.mean
      have heq : (fun j : ℕ => (j : ℝ) * Fδ.outP j) =
          fun j : ℕ => (1 - δ) * ((j : ℝ) * Fstar.outP j) + δ * ((j : ℝ) * F.outP j) := by
        ext j; rw [Fstar.mix_outP F hδ0.le hδ1.le j]; ring
      rw [heq, Summable.tsum_add (hfm_star.mul_left _) (hfm.mul_left _), tsum_mul_left, tsum_mul_left]
    have hcond_mix : Fδ.condEnt = (1 - δ) * Fstar.condEnt + δ * F.condEnt := by
      unfold DAGFlow.condEnt
      have hs1 := Fstar.condEnt_summable hq0 hq1 hfm_star
      have hs2 := F.condEnt_summable hq0 hq1 hfm
      have heq : (fun j : ℕ => ∑ i ∈ Finset.range j, Fδ.pi i j * negMulLog (edgeWeight q i j)) =
          fun j => (1 - δ) * (∑ i ∈ Finset.range j, Fstar.pi i j * negMulLog (edgeWeight q i j)) +
            δ * (∑ i ∈ Finset.range j, F.pi i j * negMulLog (edgeWeight q i j)) := by
        ext j
        unfold Fδ DAGFlow.mix
        simp_rw [add_mul, mul_assoc]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [heq, Summable.tsum_add (hs1.mul_left _) (hs2.mul_left _), tsum_mul_left, tsum_mul_left]
    have hsm_δ : Summable (fun t : ℕ => negMulLog (Fδ.outP t)) :=
      (Fδ.toDistN hq0 hq1).summable_entropy hfmδ
    have hsm_star : Summable (fun t : ℕ => negMulLog (Fstar.outP t)) :=
      (Fstar.toDistN hq0 hq1).summable_entropy hfm_star
    have hsm_F : Summable (fun t : ℕ => negMulLog (F.outP t)) :=
      (F.toDistN hq0 hq1).summable_entropy hfm
    have hmarg_diff : Fδ.margEnt - (1 - δ) * Fstar.margEnt - δ * F.margEnt =
        ∑' t : ℕ, ((1 - δ) * bregman (Fstar.outP t) (Fδ.outP t) +
          δ * bregman (F.outP t) (Fδ.outP t)) := by
      unfold DAGFlow.margEnt
      rw [← tsum_mul_left, ← tsum_mul_left,
        ← hsm_δ.tsum_sub (hsm_star.mul_left (1 - δ)),
        ← (hsm_δ.sub (hsm_star.mul_left (1 - δ))).tsum_sub (hsm_F.mul_left δ)]
      congr 1; ext t
      have h1 := negMulLog_mix_eq_bregman (Fstar.outP_nonneg hq0 hq1 t)
        (F.outP_nonneg hq0 hq1 t) hδ0 hδ1
      rw [Fstar.mix_outP F hδ0.le hδ1.le t]
      exact h1
    have hsum_breg : Summable (fun t : ℕ => (1 - δ) * bregman (Fstar.outP t) (Fδ.outP t) +
        δ * bregman (F.outP t) (Fδ.outP t)) := by
      have heq : (fun t : ℕ => (1 - δ) * bregman (Fstar.outP t) (Fδ.outP t) +
          δ * bregman (F.outP t) (Fδ.outP t)) =
          fun t => negMulLog (Fδ.outP t) - (1 - δ) * negMulLog (Fstar.outP t) - δ * negMulLog (F.outP t) := by
        ext t
        rw [Fstar.mix_outP F hδ0.le hδ1.le t]
        exact (negMulLog_mix_eq_bregman (Fstar.outP_nonneg hq0 hq1 t)
          (F.outP_nonneg hq0 hq1 t) hδ0 hδ1).symm
      rw [heq]
      exact (hsm_δ.sub (hsm_star.mul_left _)).sub (hsm_F.mul_left _)
    have hnonneg_breg : ∀ t : ℕ, 0 ≤ (1 - δ) * bregman (Fstar.outP t) (Fδ.outP t) +
        δ * bregman (F.outP t) (Fδ.outP t) := by
      intro t
      by_cases hp0 : Fstar.outP t = 0 ∧ F.outP t = 0
      · have hδ0' : Fδ.outP t = 0 := by rw [Fstar.mix_outP F hδ0.le hδ1.le t, hp0.1, hp0.2]; ring
        simp [hp0.1, hp0.2, hδ0', bregman]
      · have hpδ_pos : 0 < Fδ.outP t := by
          rw [Fstar.mix_outP F hδ0.le hδ1.le t]
          have h1 := Fstar.outP_nonneg hq0 hq1 t
          have h2 := F.outP_nonneg hq0 hq1 t
          by_cases ha : Fstar.outP t = 0
          · have hb : F.outP t ≠ 0 := fun h => hp0 ⟨ha, h⟩
            have hbpos : 0 < F.outP t := lt_of_le_of_ne h2 (Ne.symm hb)
            nlinarith
          · have hapos : 0 < Fstar.outP t := lt_of_le_of_ne h1 (Ne.symm ha)
            nlinarith
        exact add_nonneg
          (mul_nonneg (by linarith) (bregman_nonneg (Fstar.outP_nonneg hq0 hq1 t) hpδ_pos))
          (mul_nonneg hδ0.le (bregman_nonneg (F.outP_nonneg hq0 hq1 t) hpδ_pos))
    have hfin_le : ∑ t ∈ Finset.range K,
        (δ * bregman (F.outP t) (Fδ.outP t)) ≤
        ∑' t : ℕ, ((1 - δ) * bregman (Fstar.outP t) (Fδ.outP t) +
          δ * bregman (F.outP t) (Fδ.outP t)) := by
      have hstep1 : ∑ t ∈ Finset.range K, (δ * bregman (F.outP t) (Fδ.outP t)) ≤
          ∑ t ∈ Finset.range K, ((1 - δ) * bregman (Fstar.outP t) (Fδ.outP t) +
            δ * bregman (F.outP t) (Fδ.outP t)) := by
        refine Finset.sum_le_sum (fun t _ => ?_)
        by_cases hp0 : Fstar.outP t = 0 ∧ F.outP t = 0
        · have hδ0' : Fδ.outP t = 0 := by rw [Fstar.mix_outP F hδ0.le hδ1.le t, hp0.1, hp0.2]; ring
          simp [hp0.1, hp0.2, hδ0', bregman]
        · have hpδ_pos : 0 < Fδ.outP t := by
            rw [Fstar.mix_outP F hδ0.le hδ1.le t]
            have h1 := Fstar.outP_nonneg hq0 hq1 t
            have h2 := F.outP_nonneg hq0 hq1 t
            by_cases ha : Fstar.outP t = 0
            · have hb : 0 < F.outP t := lt_of_le_of_ne h2 (Ne.symm (fun h => hp0 ⟨ha, h⟩))
              nlinarith
            · have ha' : 0 < Fstar.outP t := lt_of_le_of_ne h1 (Ne.symm ha)
              nlinarith
          have hb1 := bregman_nonneg (Fstar.outP_nonneg hq0 hq1 t) hpδ_pos
          nlinarith
      exact le_trans hstep1 (hsum_breg.sum_le_tsum _ (fun t _ => hnonneg_breg t))
    have hlag_ident : lagrangian q Fδ - (1 - δ) * lagrangian q Fstar - δ * lagrangian q F =
        Fδ.margEnt - (1 - δ) * Fstar.margEnt - δ * F.margEnt := by
      unfold lagrangian DAGFlow.mutualInfo
      rw [hmean_mix, hcond_mix]; ring
    rw [hopt, mul_zero, sub_zero] at hlag_ident
    rw [← Finset.mul_sum] at hfin_le
    have hcomb : δ * ∑ t ∈ Finset.range K, bregman (F.outP t) (Fδ.outP t) ≤ -δ * lagrangian q F := by
      linarith
    have hdiv : ∑ t ∈ Finset.range K, bregman (F.outP t) (Fδ.outP t) ≤ -lagrangian q F := by
      nlinarith
    simpa only [Fδ, Fstar.mix_outP F hδ0.le hδ1.le] using hdiv
  -- Part (a): F.outP t > 0 → Fstar.outP t > 0
  have hpos : ∀ t, 0 < F.outP t → 0 < Fstar.outP t := by
    intro t hFt
    by_contra hle
    push_neg at hle
    have h0 : Fstar.outP t = 0 := le_antisymm hle (Fstar.outP_nonneg hq0 hq1 t)
    -- Pick δ small enough that F.outP t * (-log δ - 1) > -lagrangian q F
    set B := max 1 (-lagrangian q F + 1)
    set δ := min (1 / 2 : ℝ) (Real.exp (-(B / F.outP t + 2)))
    have hδ0 : 0 < δ := lt_min (by norm_num) (Real.exp_pos _)
    have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hbd := hdelta_bound δ hδ0 hδ1 (t + 1)
    have ht_mem : t ∈ Finset.range (t + 1) := Finset.mem_range.mpr (Nat.lt_succ_self t)
    have hsingle : bregman (F.outP t) ((1 - δ) * Fstar.outP t + δ * F.outP t) ≤ -lagrangian q F := by
      have hnonneg : ∀ j ∈ Finset.range (t + 1),
          0 ≤ bregman (F.outP j) ((1 - δ) * Fstar.outP j + δ * F.outP j) := by
        intro j _
        by_cases hj : Fstar.outP j = 0 ∧ F.outP j = 0
        · simp [hj.1, hj.2, bregman]
        · have hpδ : 0 < (1 - δ) * Fstar.outP j + δ * F.outP j := by
            have h1 := Fstar.outP_nonneg hq0 hq1 j
            have h2 := F.outP_nonneg hq0 hq1 j
            by_cases ha : Fstar.outP j = 0
            · have hb : 0 < F.outP j := lt_of_le_of_ne h2 (Ne.symm (fun h => hj ⟨ha, h⟩))
              nlinarith
            · have ha' : 0 < Fstar.outP j := lt_of_le_of_ne h1 (Ne.symm ha)
              nlinarith
          exact bregman_nonneg (F.outP_nonneg hq0 hq1 j) hpδ
      exact le_trans (Finset.single_le_sum hnonneg ht_mem) hbd
    rw [h0, mul_zero, zero_add] at hsingle
    unfold bregman at hsingle
    simp only [hFt.ne', ↓reduceIte] at hsingle
    have hdiv : F.outP t / (δ * F.outP t) = δ⁻¹ := by field_simp [hFt.ne', hδ0.ne']
    rw [hdiv, Real.log_inv] at hsingle
    have hlogδ : Real.log δ ≤ -(B / F.outP t + 2) := by
      calc Real.log δ ≤ Real.log (Real.exp (-(B / F.outP t + 2))) :=
            Real.log_le_log hδ0 (min_le_right _ _)
        _ = -(B / F.outP t + 2) := Real.log_exp _
    have hmul : F.outP t * (B / F.outP t + 2) ≤ F.outP t * (-Real.log δ) :=
      mul_le_mul_of_nonneg_left (by linarith) hFt.le
    have hsimp : F.outP t * (B / F.outP t + 2) = B + 2 * F.outP t := by field_simp [hFt.ne']
    have hB_ge : -lagrangian q F + 1 ≤ B := le_max_right _ _
    nlinarith
  refine ⟨hpos, fun K => ?_⟩
  -- Pass δ ↓ 0 on the finite sum ∑_{t < K} bregman (F.outP t) ((1 - δ) F*.outP t + δ F.outP t)
  have htend : Tendsto
      (fun δ : ℝ => ∑ t ∈ Finset.range K, bregman (F.outP t) ((1 - δ) * Fstar.outP t + δ * F.outP t))
      (𝓝[>] 0) (𝓝 (∑ t ∈ Finset.range K, bregman (F.outP t) (Fstar.outP t))) := by
    refine tendsto_finset_sum _ (fun t _ => ?_)
    by_cases hFt0 : F.outP t = 0
    · simp only [hFt0, bregman, ↓reduceIte, sub_zero, zero_add, mul_zero, add_zero]
      have h1 : Tendsto (fun δ : ℝ => (1 - δ) * Fstar.outP t) (𝓝[>] 0) (𝓝 ((1 - 0) * Fstar.outP t)) :=
        ((continuous_const.sub continuous_id).mul continuous_const).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      simpa using h1
    · have hFt_pos : 0 < F.outP t := lt_of_le_of_ne (F.outP_nonneg hq0 hq1 t) (Ne.symm hFt0)
      have hFstar_pos : 0 < Fstar.outP t := hpos t hFt_pos
      unfold bregman
      simp only [hFt0, ↓reduceIte]
      have hden_tend : Tendsto (fun δ : ℝ => (1 - δ) * Fstar.outP t + δ * F.outP t)
          (𝓝[>] 0) (𝓝 (Fstar.outP t)) := by
        have hc : Continuous (fun δ : ℝ => (1 - δ) * Fstar.outP t + δ * F.outP t) := by fun_prop
        have ht0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa using ht0
      have hdiv_tend : Tendsto (fun δ : ℝ => F.outP t / ((1 - δ) * Fstar.outP t + δ * F.outP t))
          (𝓝[>] 0) (𝓝 (F.outP t / Fstar.outP t)) :=
        tendsto_const_nhds.div hden_tend hFstar_pos.ne'
      have hlog_tend : Tendsto
          (fun δ : ℝ => Real.log (F.outP t / ((1 - δ) * Fstar.outP t + δ * F.outP t)))
          (𝓝[>] 0) (𝓝 (Real.log (F.outP t / Fstar.outP t))) :=
        (Real.continuousAt_log (div_pos hFt_pos hFstar_pos).ne').tendsto.comp hdiv_tend
      exact (((hlog_tend.const_mul (F.outP t)).sub tendsto_const_nhds).add hden_tend)
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∑ t ∈ Finset.range K, bregman (F.outP t) ((1 - δ) * Fstar.outP t + δ * F.outP t) ≤
        -lagrangian q F := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hmem] with δ hδ
    exact hdelta_bound δ hδ.1 hδ.2 K
  exact le_of_tendsto htend hev

/-! ### 5. Tail Test Schedule `S_t = {t, t+1, t+2, ...}` and Full Support + `z_t` Upper Bound -/

/-- Deterministic schedule `S_t = {t, t+1, t+2, ...}` as a `DAGFlow q` (for `t ≥ 1`). -/
def tailTestFlow (q : ℝ) (t : ℕ) (ht : 1 ≤ t) : DAGFlow q where
  pi i j :=
    if i = 0 ∧ j = t then 1
    else if t ≤ i ∧ j = i + 1 then 1
    else 0
  rho i := if i = 0 ∨ t ≤ i then 1 else 0
  nonneg := fun i j => by split_ifs <;> norm_num
  upper := fun i j hij => by split_ifs <;> first | omega | rfl
  rho_zero := by simp
  out_sum := fun i => by
    by_cases hi0 : i = 0
    · subst hi0
      have heq : (fun j => if (0 : ℕ) = 0 ∧ j = t then (1 : ℝ)
          else if t ≤ (0 : ℕ) ∧ j = 0 + 1 then 1 else 0) =
          fun j => if j = t then (1 : ℝ) else 0 := by
        ext j; by_cases hjt : j = t <;> simp [hjt, show t ≠ 0 by omega]
      rw [heq]; simpa using hasSum_ite_eq t (1 : ℝ)
    · by_cases hit : t ≤ i
      · have heq : (fun j => if i = 0 ∧ j = t then (1 : ℝ)
            else if t ≤ i ∧ j = i + 1 then 1 else 0) =
            fun j => if j = i + 1 then (1 : ℝ) else 0 := by
          ext j; by_cases hj : j = i + 1 <;> simp [hi0, hit, hj]
        rw [heq]; simpa [hit] using hasSum_ite_eq (i + 1) (1 : ℝ)
      · have heq : (fun j => if i = 0 ∧ j = t then (1 : ℝ)
            else if t ≤ i ∧ j = i + 1 then 1 else 0) = fun _ => (0 : ℝ) := by
          ext j; simp [hi0, hit]
        rw [heq]; simp [hi0, hit]
  in_sum := fun j hj => by
    by_cases hjt : j = t
    · have h0mem : 0 ∈ Finset.range j := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 0]
      · simp [hjt]
      · intro i _ hi0
        split_ifs <;> first | omega | rfl
      · intro h; exact absurd h0mem h
    · by_cases hlt : t < j
      · have hmem : j - 1 ∈ Finset.range j := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single (j - 1)]
        · rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, if_pos (Or.inr (by omega))]
        · intro i _ hne
          split_ifs <;> first | omega | rfl
        · intro h; exact absurd hmem h
      · have hzero : ∑ i ∈ Finset.range j,
            (if i = 0 ∧ j = t then (1 : ℝ) else if t ≤ i ∧ j = i + 1 then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero (fun i hi => ?_)
          have := Finset.mem_range.mp hi
          split_ifs <;> first | omega | rfl
        rw [hzero]; simp [show j ≠ 0 by omega, show ¬ t ≤ j by omega]

lemma tailTestFlow_outP {q : ℝ} {t : ℕ} (ht : 1 ≤ t) (j : ℕ) :
    (tailTestFlow q t ht).outP j =
      if j = t then 1 - xGrid q t
      else if t < j then q * xGrid q (j - 1)
      else 0 := by
  unfold DAGFlow.outP
  by_cases hjt : j = t
  · have h0mem : 0 ∈ Finset.range j := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 0]
    · simp [tailTestFlow, hjt, edgeWeight, xGrid]
    · intro i _ hi0
      have hpi : (tailTestFlow q t ht).pi i j = 0 := by
        dsimp [tailTestFlow]; split_ifs <;> first | omega | rfl
      rw [hpi, zero_mul]
    · intro h; exact absurd h0mem h
  · by_cases hlt : t < j
    · have hmem : j - 1 ∈ Finset.range j := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (j - 1)]
      · have hpi : (tailTestFlow q t ht).pi (j - 1) j = 1 := by
          dsimp [tailTestFlow]
          rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩]
        rw [hpi, one_mul]
        simp only [hjt, hlt, ↓reduceIte]
        unfold edgeWeight xGrid
        have hjpow : (1 - q) ^ j = (1 - q) ^ (j - 1) * (1 - q) := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
        rw [hjpow]; ring
      · intro i _ hne
        have hpi : (tailTestFlow q t ht).pi i j = 0 := by
          dsimp [tailTestFlow]; split_ifs <;> first | omega | rfl
        rw [hpi, zero_mul]
      · intro h; exact absurd hmem h
    · simp only [hjt, hlt, ↓reduceIte]
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have := Finset.mem_range.mp hi
      have hpi : (tailTestFlow q t ht).pi i j = 0 := by
        dsimp [tailTestFlow]; split_ifs <;> first | omega | rfl
      rw [hpi, zero_mul]

lemma tailTestFlow_props {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {t : ℕ} (ht : 1 ≤ t) :
    (tailTestFlow q t ht).FiniteMean ∧
    (tailTestFlow q t ht).mean = (t : ℝ) + xGrid q t / q ∧
    (tailTestFlow q t ht).mutualInfo = 0 ∧
    (tailTestFlow q t ht).margEnt = binEnt (xGrid q t) + xGrid q t * geomEnt q := by
  have hrpos : 0 < 1 - q := by linarith
  have hgeom0 : HasSum (fun k : ℕ => (1 - q) ^ k) (1 / q) := by
    have hg := hasSum_geometric_of_lt_one hrpos.le (by linarith)
    convert hg using 1; ring
  have hgeom1 : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (1 - q) ^ k) (1 / q ^ 2) := by
    have h := hasSum_coe_mul_geometric_of_norm_lt_one
      (by rw [Real.norm_eq_abs, abs_of_pos hrpos]; linarith : ‖(1 - q : ℝ)‖ < 1)
    -- ∑ k * r^k = r / q^2, so ∑ (k + 1) * r^k = r / q^2 + 1 / q = 1 / q^2
    have heq : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (1 - q) ^ k) =
        fun k : ℕ => (k : ℝ) * (1 - q) ^ k + (1 - q) ^ k := by
      ext k; push_cast; ring
    rw [heq]
    have hsum := h.add hgeom0
    convert hsum using 1
    field_simp [hq0.ne']; ring
  -- Finite mean and exact mean = t + r^t / q
  have hmean_hasSum : HasSum (fun j : ℕ => (j : ℝ) * (tailTestFlow q t ht).outP j)
      ((t : ℝ) + xGrid q t / q) := by
    -- Split at t + 1 using hasSum_nat_add_iff
    rw [← hasSum_nat_add_iff' (t + 1)]
    have hpref : ∑ j ∈ Finset.range (t + 1), (j : ℝ) * (tailTestFlow q t ht).outP j =
        (t : ℝ) * (1 - xGrid q t) := by
      have htmem : t ∈ Finset.range (t + 1) := Finset.mem_range.mpr (Nat.lt_succ_self t)
      rw [Finset.sum_eq_single t]
      · rw [tailTestFlow_outP ht t]; simp
      · intro j hj hne
        have hlt : j < t := by have := Finset.mem_range.mp hj; omega
        rw [tailTestFlow_outP ht j]
        simp [hne, show ¬ t < j by omega]
      · intro h; exact absurd htmem h
    rw [hpref]
    have htail_eq : (fun k : ℕ => ((k + (t + 1) : ℕ) : ℝ) * (tailTestFlow q t ht).outP (k + (t + 1))) =
        fun k => (t : ℝ) * (q * xGrid q t * (1 - q) ^ k) +
          (q * xGrid q t) * (((k + 1 : ℕ) : ℝ) * (1 - q) ^ k) := by
      ext k
      rw [tailTestFlow_outP ht (k + (t + 1))]
      have h1 : k + (t + 1) ≠ t := by omega
      have h2 : t < k + (t + 1) := by omega
      simp only [h1, h2, ↓reduceIte]
      have hpow : xGrid q (k + (t + 1) - 1) = xGrid q t * (1 - q) ^ k := by
        unfold xGrid
        have : k + (t + 1) - 1 = t + k := by omega
        rw [this, pow_add]
      rw [hpow]
      push_cast; ring
    rw [htail_eq]
    have hs1 := (hgeom0.mul_left (q * xGrid q t)).mul_left (t : ℝ)
    have hs2 := hgeom1.mul_left (q * xGrid q t)
    convert hs1.add hs2 using 1
    field_simp [hq0.ne']; ring
  have hfm : (tailTestFlow q t ht).FiniteMean := hmean_hasSum.summable
  have hmean : (tailTestFlow q t ht).mean = (t : ℝ) + xGrid q t / q := hmean_hasSum.tsum_eq
  -- Mutual information = 0 because every j has at most one incoming edge of weight 1
  have hmi : (tailTestFlow q t ht).mutualInfo = 0 := by
    have hrow : ∀ j : ℕ,
        ∑ i ∈ Finset.range j, (tailTestFlow q t ht).pi i j * negMulLog (edgeWeight q i j) =
        negMulLog ((tailTestFlow q t ht).outP j) := by
      intro j
      rw [tailTestFlow_outP ht j]
      by_cases hjt : j = t
      · have h0mem : 0 ∈ Finset.range j := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single 0]
        · simp [tailTestFlow, hjt, edgeWeight, xGrid]
        · intro i _ hi0
          have hpi : (tailTestFlow q t ht).pi i j = 0 := by
            dsimp [tailTestFlow]; split_ifs <;> first | omega | rfl
          rw [hpi, zero_mul]
        · intro h; exact absurd h0mem h
      · by_cases hlt : t < j
        · have hmem : j - 1 ∈ Finset.range j := Finset.mem_range.mpr (by omega)
          rw [Finset.sum_eq_single (j - 1)]
          · have hpi : (tailTestFlow q t ht).pi (j - 1) j = 1 := by
              dsimp [tailTestFlow]
              rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩]
            rw [hpi, one_mul]
            simp only [hjt, hlt, ↓reduceIte]
            congr 1; unfold edgeWeight xGrid
            have hjpow : (1 - q) ^ j = (1 - q) ^ (j - 1) * (1 - q) := by
              conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
            rw [hjpow]; ring
          · intro i _ hne
            have hpi : (tailTestFlow q t ht).pi i j = 0 := by
              dsimp [tailTestFlow]; split_ifs <;> first | omega | rfl
            rw [hpi, zero_mul]
          · intro h; exact absurd hmem h
        · simp only [hjt, hlt, ↓reduceIte, negMulLog_zero]
          refine Finset.sum_eq_zero (fun i hi => ?_)
          have := Finset.mem_range.mp hi
          have hpi : (tailTestFlow q t ht).pi i j = 0 := by
            dsimp [tailTestFlow]; split_ifs <;> first | omega | rfl
          rw [hpi, zero_mul]
    unfold DAGFlow.mutualInfo DAGFlow.margEnt DAGFlow.condEnt
    simp_rw [hrow]; ring
  -- Exact marginal entropy = h(r^t) + r^t H(G)
  have hmarg : (tailTestFlow q t ht).margEnt = binEnt (xGrid q t) + xGrid q t * geomEnt q := by
    have hsum_ent := ((tailTestFlow q t ht).toDistN hq0 hq1).summable_entropy hfm
    unfold DAGFlow.margEnt
    have hsplit : ∑' j : ℕ, negMulLog ((tailTestFlow q t ht).outP j) =
        (∑ j ∈ Finset.range (t + 1), negMulLog ((tailTestFlow q t ht).outP j)) +
        ∑' k : ℕ, negMulLog ((tailTestFlow q t ht).outP (k + (t + 1))) :=
      (hsum_ent.sum_add_tsum_nat_add (t + 1)).symm
    rw [hsplit]
    have hpref : ∑ j ∈ Finset.range (t + 1), negMulLog ((tailTestFlow q t ht).outP j) =
        negMulLog (1 - xGrid q t) := by
      have htmem : t ∈ Finset.range (t + 1) := Finset.mem_range.mpr (Nat.lt_succ_self t)
      rw [Finset.sum_eq_single t]
      · rw [tailTestFlow_outP ht t]; simp
      · intro j hj hne
        have hlt : j < t := by have := Finset.mem_range.mp hj; omega
        rw [tailTestFlow_outP ht j]
        simp [hne, show ¬ t < j by omega, negMulLog_zero]
      · intro h; exact absurd htmem h
    rw [hpref]
    -- Compute tail sum: ∑_{k ≥ 0} negMulLog (q r^t r^k) = negMulLog (r^t) + r^t * H(G)
    have htail_hasSum : HasSum (fun k : ℕ => negMulLog ((tailTestFlow q t ht).outP (k + (t + 1))))
        (negMulLog (xGrid q t) + xGrid q t * geomEnt q) := by
      have hterm : ∀ k : ℕ, negMulLog ((tailTestFlow q t ht).outP (k + (t + 1))) =
          (-xGrid q t * Real.log (xGrid q t) - xGrid q t * Real.log q) * (q * (1 - q) ^ k) +
          (-xGrid q t * Real.log (1 - q) * q) * ((k : ℝ) * (1 - q) ^ k) := by
        intro k
        rw [tailTestFlow_outP ht (k + (t + 1))]
        have h1 : k + (t + 1) ≠ t := by omega
        have h2 : t < k + (t + 1) := by omega
        simp only [h1, h2, ↓reduceIte]
        have hpow : xGrid q (k + (t + 1) - 1) = xGrid q t * (1 - q) ^ k := by
          unfold xGrid
          have : k + (t + 1) - 1 = t + k := by omega
          rw [this, pow_add]
        rw [hpow]
        unfold negMulLog
        have hxt_pos := xGrid_pos hq1 t
        have hrk_pos : 0 < (1 - q) ^ k := pow_pos hrpos k
        rw [← mul_assoc, Real.log_mul (mul_pos hq0 hxt_pos).ne' hrk_pos.ne',
          Real.log_mul hq0.ne' hxt_pos.ne', Real.log_pow]
        ring
      simp_rw [hterm]
      have hs1 := (hgeom0.mul_left q).mul_left (-xGrid q t * Real.log (xGrid q t) - xGrid q t * Real.log q)
      have hs_k : HasSum (fun k : ℕ => (k : ℝ) * (1 - q) ^ k) ((1 - q) / q ^ 2) := by
        have h := hasSum_coe_mul_geometric_of_norm_lt_one
          (by rw [Real.norm_eq_abs, abs_of_pos hrpos]; linarith : ‖(1 - q : ℝ)‖ < 1)
        convert h using 1
        field_simp [hq0.ne']; ring
      have hs2 := hs_k.mul_left (-xGrid q t * Real.log (1 - q) * q)
      convert hs1.add hs2 using 1
      unfold geomEnt binEnt negMulLog
      have h1sub : 1 - (1 - q) = q := by ring
      rw [h1sub]
      field_simp [hq0.ne']
      ring
    rw [htail_hasSum.tsum_eq]
    unfold binEnt; ring
  exact ⟨hfm, hmean, hmi, hmarg⟩

/-- **Proposition 2 (`prop:attainment`): Attainment, Uniqueness of `p*`, Variational KL Bound,
and `z_t` Upper Bound.** -/
theorem proposition2_attainment_of_exists
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hattained : ∃ P : DAGFlow q, P.FiniteMean ∧ lagrangian q P = 0) :
    (0 < capNats q ∧ capNats q < Real.log 2) ∧
    (∃ Fstar : DAGFlow q, Fstar.FiniteMean ∧ lagrangian q Fstar = 0 ∧
      (∀ F : DAGFlow q, F.FiniteMean → lagrangian q F = 0 → ∀ t, F.outP t = Fstar.outP t) ∧
      (∀ t, 1 ≤ t → 0 < Fstar.outP t) ∧
      (∀ F : DAGFlow q, F.FiniteMean →
        (F.toDistN hq0 hq1).klDiv (Fstar.toDistN hq0 hq1) ≤ -lagrangian q F) ∧
      (∀ t : ℕ, 1 ≤ t →
        (1 - xGrid q t) * zPotential (capNats q) Fstar.outP t ≤
          binEnt (xGrid q t) + xGrid q t * geomEnt q +
            capNats q * xGrid q t * ((t : ℝ) + 1 / q)) ∧
      Filter.limsup (fun t => zPotential (capNats q) Fstar.outP t) atTop ≤ 0) := by
  obtain ⟨Fstar, hfm_star, hopt⟩ := hattained
  have hmean_pos : 0 < Fstar.mean :=
    lt_of_lt_of_le one_pos ((Fstar.toDistN hq0 hq1).mean_ge_one hfm_star)
  have hcap_lt : capNats q < Real.log 2 := by
    have hlt := (Fstar.rate_lt_log2 hq0 hq1 hfm_star).1
    unfold lagrangian at hopt
    nlinarith
  have hcap_pos : 0 < capNats q := by
    have hlb := (capNats_bounds hq0 hq1).1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hden : 0 < 1 / q + 1 := by positivity
    exact lt_of_lt_of_le (div_pos hlog2 hden) hlb
  -- Full support: test tailTestFlow q t ht
  have hfull : ∀ t, 1 ≤ t → 0 < Fstar.outP t := by
    intro t ht
    have hfm_t := (tailTestFlow_props hq0 hq1 ht).1
    have hvar := (variational_bregman_bound hq0 hq1 Fstar (tailTestFlow q t ht) hfm_star hfm_t hopt).1 t
    apply hvar
    rw [tailTestFlow_outP ht t]; simp
    have hlt1 : xGrid q t < 1 := by
      have h1 := xGrid_strictAnti hq0 hq1 (show 0 < t by omega)
      have h0 : xGrid q 0 = 1 := by simp [xGrid]
      linarith
    linarith
  -- Variational KL bound
  have hkl : ∀ F : DAGFlow q, F.FiniteMean →
      (F.toDistN hq0 hq1).klDiv (Fstar.toDistN hq0 hq1) ≤ -lagrangian q F := by
    intro F hfmF
    have hpart := (variational_bregman_bound hq0 hq1 Fstar F hfm_star hfmF hopt).2
    have hnonneg : ∀ t : ℕ, 0 ≤ bregman (F.outP t) (Fstar.outP t) := by
      intro t
      cases t with
      | zero => simp [F.outP_zero, Fstar.outP_zero, bregman]
      | succ k => exact bregman_nonneg (F.outP_nonneg hq0 hq1 (k + 1)) (hfull (k + 1) (by omega))
    have hsum : Summable (fun t => bregman (F.outP t) (Fstar.outP t)) :=
      summable_of_sum_range_le hnonneg hpart
    unfold DistN.klDiv
    exact le_of_tendsto hsum.hasSum.tendsto_sum_nat (Eventually.of_forall hpart)
  -- Uniqueness of p*
  have huniq : ∀ F : DAGFlow q, F.FiniteMean → lagrangian q F = 0 → ∀ t, F.outP t = Fstar.outP t := by
    intro F hfmF hoptF t
    cases t with
    | zero => rw [F.outP_zero, Fstar.outP_zero]
    | succ k =>
      have hkl0 : (F.toDistN hq0 hq1).klDiv (Fstar.toDistN hq0 hq1) ≤ 0 := by
        have := hkl F hfmF; linarith
      have hnonneg : ∀ j : ℕ, 0 ≤ bregman (F.outP j) (Fstar.outP j) := by
        intro j
        cases j with
        | zero => simp [F.outP_zero, Fstar.outP_zero, bregman]
        | succ m => exact bregman_nonneg (F.outP_nonneg hq0 hq1 (m + 1)) (hfull (m + 1) (by omega))
      have hsum : Summable (fun j => bregman (F.outP j) (Fstar.outP j)) :=
        summable_of_sum_range_le hnonneg (variational_bregman_bound hq0 hq1 Fstar F hfm_star hfmF hopt).2
      have hle : bregman (F.outP (k + 1)) (Fstar.outP (k + 1)) ≤ 0 := by
        have := hsum.le_tsum (k + 1) (fun j _ => hnonneg j)
        unfold DistN.klDiv at hkl0
        dsimp [DAGFlow.toDistN] at hkl0
        linarith
      have h0 : bregman (F.outP (k + 1)) (Fstar.outP (k + 1)) = 0 :=
        le_antisymm hle (hnonneg (k + 1))
      exact (bregman_eq_zero_iff (F.outP_nonneg hq0 hq1 (k + 1)) (hfull (k + 1) (by omega))).mp h0
  -- z_t upper bound (Eq. (10))
  have hzt : ∀ t : ℕ, 1 ≤ t →
      (1 - xGrid q t) * zPotential (capNats q) Fstar.outP t ≤
        binEnt (xGrid q t) + xGrid q t * geomEnt q +
          capNats q * xGrid q t * ((t : ℝ) + 1 / q) := by
    intro t ht
    obtain ⟨hfm_t, hmean_t, hmi_t, hmarg_t⟩ := tailTestFlow_props hq0 hq1 ht
    have hkl_t := hkl (tailTestFlow q t ht) hfm_t
    have hlag_t : -lagrangian q (tailTestFlow q t ht) = capNats q * ((t : ℝ) + xGrid q t / q) := by
      unfold lagrangian; rw [hmi_t, hmean_t]; ring
    rw [hlag_t] at hkl_t
    -- Lower bound klDiv by its cross-entropy term at t minus margEnt:
    -- Since bregman(w_j, p*_j) = -negMulLog(w_j) + w_j (-ln p*_j) - w_j + p*_j,
    -- summing over j gives klDiv(w, p*) = -H(w) + ∑ w_j (-ln p*_j) ≥ -H(w) + (1 - r^t)(-ln p*_t)
    have hsum_breg : Summable (fun j => bregman ((tailTestFlow q t ht).outP j) (Fstar.outP j)) := by
      refine summable_of_sum_range_le (fun j => ?_)
        (variational_bregman_bound hq0 hq1 Fstar (tailTestFlow q t ht) hfm_star hfm_t hopt).2
      cases j with
      | zero => simp [DAGFlow.outP_zero, bregman]
      | succ m => exact bregman_nonneg ((tailTestFlow q t ht).outP_nonneg hq0 hq1 (m + 1)) (hfull (m + 1) (by omega))
    -- Pointwise lower bound: for j = t, w_t(-ln p*_t); for j ≠ t, 0 ≤ w_j(-ln p*_j) since p*_j ≤ 1
    have hsum_ent_t : Summable (fun j : ℕ => negMulLog ((tailTestFlow q t ht).outP j)) :=
      ((tailTestFlow q t ht).toDistN hq0 hq1).summable_entropy hfm_t
    have hsum_w := (tailTestFlow q t ht).outP_hasSum_one hq0 hq1
    have hsum_pstar := Fstar.outP_hasSum_one hq0 hq1
    have hterm_ge : ∀ j : ℕ,
        (if j = t then (1 - xGrid q t) * (-Real.log (Fstar.outP t)) else 0) -
          negMulLog ((tailTestFlow q t ht).outP j) - (tailTestFlow q t ht).outP j + Fstar.outP j ≤
        bregman ((tailTestFlow q t ht).outP j) (Fstar.outP j) := by
      intro j
      by_cases hj0 : (tailTestFlow q t ht).outP j = 0
      · have hjt : j ≠ t := by
          intro heq
          rw [heq, tailTestFlow_outP ht t] at hj0; simp only [↓reduceIte] at hj0
          have hlt1 : xGrid q t < 1 := by
            have := xGrid_strictAnti hq0 hq1 (show 0 < t by omega)
            simpa [xGrid] using this
          linarith
        simp [hj0, hjt, bregman, negMulLog_zero]
      · have hwpos : 0 < (tailTestFlow q t ht).outP j :=
          lt_of_le_of_ne ((tailTestFlow q t ht).outP_nonneg hq0 hq1 j) (Ne.symm hj0)
        have hj1 : 1 ≤ j := by
          by_contra h0; push_neg at h0
          have : j = 0 := by omega
          subst this; rw [DAGFlow.outP_zero] at hj0; exact hj0 rfl
        have hppos := hfull j hj1
        have hple1 : Fstar.outP j ≤ 1 := (Fstar.toDistN hq0 hq1).le_one j
        unfold bregman negMulLog
        simp only [hj0, ↓reduceIte, Real.log_div hwpos.ne' hppos.ne']
        split_ifs with hjt
        · subst hjt
          rw [tailTestFlow_outP ht j]; simp; ring_nf; exact le_rfl
        · have hlog_nonpos : Real.log (Fstar.outP j) ≤ 0 := Real.log_nonpos hppos.le hple1
          nlinarith
    have hs_ite : Summable (fun j : ℕ => if j = t then (1 - xGrid q t) * (-Real.log (Fstar.outP t)) else 0) :=
      summable_of_ne_finset_zero (s := {t}) (fun j hj => by simp at hj; simp [hj])
    have hs_lhs : Summable (fun j : ℕ =>
        (if j = t then (1 - xGrid q t) * (-Real.log (Fstar.outP t)) else 0) -
          negMulLog ((tailTestFlow q t ht).outP j) - (tailTestFlow q t ht).outP j + Fstar.outP j) :=
      ((hs_ite.sub hsum_ent_t).sub hsum_w.summable).add hsum_pstar.summable
    have htsum_le := hs_lhs.tsum_le_tsum hterm_ge hsum_breg
    rw [Summable.tsum_add ((hs_ite.sub hsum_ent_t).sub hsum_w.summable) hsum_pstar.summable,
      Summable.tsum_sub (hs_ite.sub hsum_ent_t) hsum_w.summable,
      Summable.tsum_sub hs_ite hsum_ent_t,
      tsum_ite_eq, hsum_w.tsum_eq, hsum_pstar.tsum_eq] at htsum_le
    unfold DistN.klDiv at hkl_t
    dsimp [DAGFlow.toDistN] at hkl_t
    unfold DAGFlow.margEnt at hmarg_t
    unfold zPotential
    have hstep : (1 - xGrid q t) * (-Real.log (Fstar.outP t)) -
        (binEnt (xGrid q t) + xGrid q t * geomEnt q) ≤
        capNats q * ((t : ℝ) + xGrid q t / q) := by linarith
    have halg : (1 - xGrid q t) * (-Real.log (Fstar.outP t) - capNats q * (t : ℝ)) =
        (1 - xGrid q t) * (-Real.log (Fstar.outP t)) - capNats q * (t : ℝ) +
          capNats q * xGrid q t * (t : ℝ) := by ring
    have hrhs_eq : capNats q * ((t : ℝ) + xGrid q t / q) - capNats q * (t : ℝ) +
        capNats q * xGrid q t * (t : ℝ) = capNats q * xGrid q t * ((t : ℝ) + 1 / q) := by ring
    linarith
  -- limsup z_t ≤ 0
  have hlimsup : Filter.limsup (fun t => zPotential (capNats q) Fstar.outP t) atTop ≤ 0 := by
    set U : ℕ → ℝ := fun t =>
      (binEnt (xGrid q t) + xGrid q t * geomEnt q +
        capNats q * xGrid q t * ((t : ℝ) + 1 / q)) / (1 - xGrid q t)
    have hU_tend : Tendsto U atTop (𝓝 0) := by
      have hx_tend : Tendsto (fun t : ℕ => xGrid q t) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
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
        have h := tendsto_pow_const_mul_const_pow_of_lt_one 1 (by linarith : (0 : ℝ) ≤ 1 - q)
          (by linarith : 1 - q < 1)
        simpa [xGrid] using h
      have hnum : Tendsto (fun t : ℕ => binEnt (xGrid q t) + xGrid q t * geomEnt q +
          capNats q * xGrid q t * ((t : ℝ) + 1 / q)) atTop (𝓝 0) := by
        have heq : (fun t : ℕ => binEnt (xGrid q t) + xGrid q t * geomEnt q +
            capNats q * xGrid q t * ((t : ℝ) + 1 / q)) =
            fun t => binEnt (xGrid q t) + xGrid q t * geomEnt q +
              capNats q * ((t : ℝ) * xGrid q t) + (capNats q / q) * xGrid q t := by
          ext t; ring
        rw [heq]
        simpa using ((hbin_tend.add (hx_tend.mul_const (geomEnt q))).add
          (htx_tend.const_mul (capNats q))).add (hx_tend.const_mul (capNats q / q))
      have hden : Tendsto (fun t : ℕ => 1 - xGrid q t) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hx_tend
      have hdiv := hnum.div hden one_ne_zero
      rw [zero_div] at hdiv
      exact hdiv
    have hle_ev : ∀ᶠ t in atTop, zPotential (capNats q) Fstar.outP t ≤ U t := by
      filter_upwards [eventually_ge_atTop 1] with t ht
      have hpos1 : 0 < 1 - xGrid q t := by
        have := xGrid_strictAnti hq0 hq1 (show 0 < t by omega)
        simpa [xGrid] using this
      exact (le_div_iff₀' hpos1).mpr (hzt t ht)
    have hev_eps : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, zPotential (capNats q) Fstar.outP t ≤ ε := by
      intro ε hε
      have hU_lt : ∀ᶠ t in atTop, U t < ε := hU_tend.eventually (gt_mem_nhds hε)
      filter_upwards [hle_ev, hU_lt] with t ht1 ht2
      linarith
    rw [Filter.limsup_eq]
    by_cases hbdd : BddBelow { a : ℝ | ∀ᶠ t in atTop, zPotential (capNats q) Fstar.outP t ≤ a }
    · refine le_of_forall_pos_le_add (fun ε hε => ?_)
      rw [zero_add]
      exact csInf_le hbdd (hev_eps ε hε)
    · rw [Real.sInf_of_not_bddBelow hbdd]
  exact ⟨⟨hcap_pos, hcap_lt⟩, Fstar, hfm_star, hopt, huniq, hfull, hkl, hzt, hlimsup⟩

/-- The variational conclusions using the original analysis interface. -/
theorem proposition2_attainment
    (std : StandardAnalysisInput) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (0 < capNats q ∧ capNats q < Real.log 2) ∧
    (∃ Fstar : DAGFlow q, Fstar.FiniteMean ∧ lagrangian q Fstar = 0 ∧
      (∀ F : DAGFlow q, F.FiniteMean → lagrangian q F = 0 → ∀ t, F.outP t = Fstar.outP t) ∧
      (∀ t, 1 ≤ t → 0 < Fstar.outP t) ∧
      (∀ F : DAGFlow q, F.FiniteMean →
        (F.toDistN hq0 hq1).klDiv (Fstar.toDistN hq0 hq1) ≤ -lagrangian q F) ∧
      (∀ t : ℕ, 1 ≤ t →
        (1 - xGrid q t) * zPotential (capNats q) Fstar.outP t ≤
          binEnt (xGrid q t) + xGrid q t * geomEnt q +
            capNats q * xGrid q t * ((t : ℝ) + 1 / q)) ∧
      Filter.limsup (fun t => zPotential (capNats q) Fstar.outP t) atTop ≤ 0) :=
  proposition2_attainment_of_exists hq0 hq1 (std.weak_compactness_attainment hq0 hq1)

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity


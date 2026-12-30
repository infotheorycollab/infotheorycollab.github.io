import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.Defs
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.BellmanMargin
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.RefinementAndAttainment
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CitedInputs

/-!
# Section III-B & Appendix B: Theorem 1 (Earliest-First Flow, Uniqueness, Uniform-Phase Realization)

This file proves Theorem 1 (`thm:earliest-first`):
1. Well-definedness, flow conservation, non-crossing uniqueness, and unique fixed-output
   mutual-information optimality (via Appendix B censored LP duality) of `π^EF(p)`.
2. Uniform-phase `[0, 1)` realization (`eq:phase-rule`): `b_j → ∞`, `S(U) ∈ Ω_∞` for every
   `U ∈ [0, 1)`, exact induced edge flow `π^EF(p)`, and at most `n + 1` distinct `n`-slot
   prefix patterns.
3. Uniqueness of the capacity-achieving edge flow `π* = π^EF(p*)`, non-crossing monotonicity,
   and attainment by `U ~ Unif[0, 1)`.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter Classical

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-! ### 1. Recursive Construction of the Earliest-First Greedy Queue `π^EF(p)` -/

/-- State of the earliest-first queue immediately before slot `j = k + 1`:
unspent visit masses `a : ℕ → ℝ` supported on `0..k`, summing to `1`, with `x`-weighted sum `S_k`. -/
structure EFState (q : ℝ) (p : DistN) (k : ℕ) where
  a : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ a i
  supp : ∀ i, k < i → a i = 0
  sum_one : ∑ i ∈ Finset.range (k + 1), a i = 1
  sum_x : ∑ i ∈ Finset.range (k + 1), a i * xGrid q i = p.surv k

/-- Initial state before slot `1` (`k = 0`): `a_0 = 1`, `a_i = 0` for `i > 0`. -/
def efInit (q : ℝ) (p : DistN) : EFState q p 0 where
  a i := if i = 0 then 1 else 0
  nonneg := fun i => by split_ifs <;> norm_num
  supp := fun i hi => by simp [show i ≠ 0 by omega]
  sum_one := by simp
  sum_x := by simp [xGrid, p.surv_zero]

/-- Cumulative available output weight from indices `< i` at slot `k + 1`. -/
def efCumW (q : ℝ) (a : ℕ → ℝ) (k i : ℕ) : ℝ :=
  ∑ m ∈ Finset.range i, a m * edgeWeight q m (k + 1)

/-- Greedy earliest-first edge mass drawn from index `i` at slot `k + 1`. -/
def efDraw (q : ℝ) (p : DistN) (a : ℕ → ℝ) (k i : ℕ) : ℝ :=
  if i ≤ k then
    min (a i) (max 0 (p.p (k + 1) - efCumW q a k i) / edgeWeight q i (k + 1))
  else 0

lemma efDraw_bounds {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (p : DistN) {k : ℕ}
    (st : EFState q p k) (i : ℕ) :
    0 ≤ efDraw q p st.a k i ∧ efDraw q p st.a k i ≤ st.a i := by
  unfold efDraw
  split_ifs with hik
  · have hw : 0 < edgeWeight q i (k + 1) := edgeWeight_pos hq0 hq1 (by omega)
    exact ⟨le_min (st.nonneg i) (div_nonneg (le_max_left _ _) hw.le), min_le_left _ _⟩
  · exact ⟨le_rfl, st.nonneg i⟩

/-- Key telescoping lemma for the greedy draw: for every `m ≤ k + 1`,
`∑_{i < m} efDraw(i) * w_{i, k+1} = min (p_{k+1}) (efCumW m)`. -/
lemma efDraw_weighted_sum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (p : DistN) {k : ℕ}
    (st : EFState q p k) :
    ∀ m : ℕ, m ≤ k + 1 →
      ∑ i ∈ Finset.range m, efDraw q p st.a k i * edgeWeight q i (k + 1) =
        min (p.p (k + 1)) (efCumW q st.a k m) := by
  intro m hm
  induction m with
  | zero =>
    simp [efCumW, min_eq_right (p.nonneg (k + 1))]
  | succ r ih =>
    have hrk : r ≤ k := by omega
    rw [Finset.sum_range_succ, ih (by omega)]
    have hw : 0 < edgeWeight q r (k + 1) := edgeWeight_pos hq0 hq1 (by omega)
    have hdraw : efDraw q p st.a k r * edgeWeight q r (k + 1) =
        min (st.a r * edgeWeight q r (k + 1)) (max 0 (p.p (k + 1) - efCumW q st.a k r)) := by
      unfold efDraw
      simp only [hrk, ↓reduceIte]
      rw [min_mul_of_nonneg _ _ hw.le]
      congr 1
      field_simp [hw.ne']
    rw [hdraw]
    have hcum_succ : efCumW q st.a k (r + 1) = efCumW q st.a k r + st.a r * edgeWeight q r (k + 1) := by
      unfold efCumW; rw [Finset.sum_range_succ]
    rw [hcum_succ]
    have ha_nonneg : 0 ≤ st.a r * edgeWeight q r (k + 1) := mul_nonneg (st.nonneg r) hw.le
    rcases le_total (efCumW q st.a k r) (p.p (k + 1)) with hle | hge
    · rw [min_eq_right hle, max_eq_right (by linarith)]
      rcases le_total (efCumW q st.a k r + st.a r * edgeWeight q r (k + 1)) (p.p (k + 1)) with h2 | h2
      · rw [min_eq_left (by linarith), min_eq_right h2]
      · rw [min_eq_right (by linarith), min_eq_left h2]; ring
    · rw [min_eq_left hge, max_eq_left (by linarith), min_eq_right ha_nonneg, add_zero,
        min_eq_left (by linarith)]

/-- Total available output weight at slot `k + 1` is at least `p_{k+1}` whenever `p` is feasible. -/
lemma efCumW_ge_p {q : ℝ} (p : DistN) (hp : p.Feasible q) {k : ℕ} (st : EFState q p k) :
    p.p (k + 1) ≤ efCumW q st.a k (k + 1) := by
  have heq : efCumW q st.a k (k + 1) = p.surv k - xGrid q (k + 1) := by
    unfold efCumW edgeWeight
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, st.sum_x, st.sum_one, one_mul]
  rw [heq]
  have hsub := p.surv_sub_succ k
  have hfeas := hp (k + 1)
  linarith

/-- Greedy step advancing `EFState q p k` to `EFState q p (k + 1)`. -/
def efStep {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (p : DistN) (hp : p.Feasible q) {k : ℕ}
    (st : EFState q p k) : EFState q p (k + 1) where
  a i :=
    if i ≤ k then st.a i - efDraw q p st.a k i
    else if i = k + 1 then ∑ m ∈ Finset.range (k + 1), efDraw q p st.a k m
    else 0
  nonneg := fun i => by
    split_ifs with h1 h2
    · linarith [(efDraw_bounds hq0 hq1 p st i).2]
    · exact Finset.sum_nonneg (fun m _ => (efDraw_bounds hq0 hq1 p st m).1)
    · exact le_rfl
  supp := fun i hi => by
    have h1 : ¬ i ≤ k := by omega
    have h2 : i ≠ k + 1 := by omega
    simp [h1, h2]
  sum_one := by
    rw [Finset.sum_range_succ]
    have h1 : ∑ i ∈ Finset.range (k + 1),
        (if i ≤ k then st.a i - efDraw q p st.a k i
          else if i = k + 1 then ∑ m ∈ Finset.range (k + 1), efDraw q p st.a k m else 0) =
        ∑ i ∈ Finset.range (k + 1), (st.a i - efDraw q p st.a k i) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
      simp [hik]
    rw [h1, Finset.sum_sub_distrib, st.sum_one]
    simp [show ¬ k + 1 ≤ k by omega]
  sum_x := by
    rw [Finset.sum_range_succ]
    have h1 : ∑ i ∈ Finset.range (k + 1),
        (if i ≤ k then st.a i - efDraw q p st.a k i
          else if i = k + 1 then ∑ m ∈ Finset.range (k + 1), efDraw q p st.a k m else 0) * xGrid q i =
        ∑ i ∈ Finset.range (k + 1), (st.a i - efDraw q p st.a k i) * xGrid q i := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
      simp [hik]
    rw [h1]
    simp only [show ¬ k + 1 ≤ k by omega, ↓reduceIte]
    have hsub : ∑ i ∈ Finset.range (k + 1), (st.a i - efDraw q p st.a k i) * xGrid q i +
        (∑ m ∈ Finset.range (k + 1), efDraw q p st.a k m) * xGrid q (k + 1) =
        (∑ i ∈ Finset.range (k + 1), st.a i * xGrid q i) -
        ∑ i ∈ Finset.range (k + 1), efDraw q p st.a k i * edgeWeight q i (k + 1) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, edgeWeight, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hsub, st.sum_x, efDraw_weighted_sum hq0 hq1 p st (k + 1) le_rfl,
      min_eq_left (efCumW_ge_p p hp st)]
    linarith [p.surv_sub_succ k]

/-- Sequence of earliest-first queue states `efStateSeq q p hp k`. -/
def efStateSeq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (p : DistN) (hp : p.Feasible q) :
    (k : ℕ) → EFState q p k
  | 0 => efInit q p
  | k + 1 => efStep hq0 hq1 p hp (efStateSeq hq0 hq1 p hp k)

/-- Earliest-first edge mass `π^EF_{ij}` (`0 ≤ i < j`). -/
def efPi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (p : DistN) (hp : p.Feasible q) (i j : ℕ) : ℝ :=
  if j = 0 then 0 else efDraw q p (efStateSeq hq0 hq1 p hp (j - 1)).a (j - 1) i

/-- Earliest-first visit probability `ρ^EF_j`. -/
def efRho {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (p : DistN) (hp : p.Feasible q) (j : ℕ) : ℝ :=
  if j = 0 then 1 else ∑ i ∈ Finset.range j, efPi hq0 hq1 p hp i j

/-- Partial outgoing sum of `efPi` up to slot `n` equals `ρ_i - a_i^{(n)}`. -/
lemma efPi_partial_out_sum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (p : DistN) (hp : p.Feasible q)
    (i n : ℕ) (hin : i ≤ n) :
    ∑ j ∈ Finset.range (n + 1), efPi hq0 hq1 p hp i j =
      efRho hq0 hq1 p hp i - (efStateSeq hq0 hq1 p hp n).a i := by
  induction n with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp [efPi, efRho, efStateSeq, efInit]
  | succ m ih =>
    rcases (show i ≤ m + 1 by omega).eq_or_lt with rfl | hlt
    · -- i = m + 1: all terms in range (m + 2) have j ≤ m + 1 = i, so efPi i j = 0,
      -- and (efStateSeq (m + 1)).a (m + 1) = efRho (m + 1)
      have hzero : ∑ j ∈ Finset.range (m + 2), efPi hq0 hq1 p hp (m + 1) j = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hjm : j ≤ m + 1 := by have := Finset.mem_range.mp hj; omega
        unfold efPi efDraw
        split_ifs <;> first | omega | rfl
      rw [hzero]
      have ha_eq : (efStateSeq hq0 hq1 p hp (m + 1)).a (m + 1) = efRho hq0 hq1 p hp (m + 1) := by
        simp only [efStateSeq, efStep, efRho, show ¬ m + 1 ≤ m by omega, ↓reduceIte, Nat.succ_ne_zero]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        simp [efPi]
      linarith
    · have him : i ≤ m := by omega
      rw [Finset.sum_range_succ, ih him]
      have ha_step : (efStateSeq hq0 hq1 p hp (m + 1)).a i =
          (efStateSeq hq0 hq1 p hp m).a i - efPi hq0 hq1 p hp i (m + 1) := by
        simp [efStateSeq, efStep, him, efPi]
      linarith

/-- For every fixed `i`, `a_i^{(n)} → 0` as `n → ∞`, so `HasSum (efPi i) (efRho i)`. -/
lemma efPi_out_hasSum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (p : DistN) (hp : p.Feasible q) (i : ℕ) :
    HasSum (fun j => efPi hq0 hq1 p hp i j) (efRho hq0 hq1 p hp i) := by
  have hnonneg : ∀ j, 0 ≤ efPi hq0 hq1 p hp i j := by
    intro j; unfold efPi
    split_ifs
    · exact le_rfl
    · exact (efDraw_bounds hq0 hq1 p _ i).1
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have ha_tend : Tendsto (fun n => (efStateSeq hq0 hq1 p hp n).a i) atTop (𝓝 0) := by
    have h0 : ∀ n, i ≤ n → 0 ≤ (efStateSeq hq0 hq1 p hp n).a i :=
      fun n _ => (efStateSeq hq0 hq1 p hp n).nonneg i
    have hle : ∀ n, i ≤ n → (efStateSeq hq0 hq1 p hp n).a i ≤ p.surv n / xGrid q i := by
      intro n hin
      have hxi : 0 < xGrid q i := xGrid_pos hq1 i
      rw [le_div_iff₀ hxi]
      have hmem : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have h1 := Finset.single_le_sum
        (fun m _ => mul_nonneg ((efStateSeq hq0 hq1 p hp n).nonneg m) (xGrid_pos hq1 m).le) hmem
      linarith [(efStateSeq hq0 hq1 p hp n).sum_x]
    have htop : Tendsto (fun n => p.surv n / xGrid q i) atTop (𝓝 0) := by
      simpa using p.surv_tendsto_zero.div_const (xGrid q i)
    exact squeeze_zero' (eventually_atTop.mpr ⟨i, h0⟩) (eventually_atTop.mpr ⟨i, hle⟩) htop
  have hshift : Tendsto (fun n => ∑ j ∈ Finset.range (n + 1), efPi hq0 hq1 p hp i j)
      atTop (𝓝 (efRho hq0 hq1 p hp i)) := by
    have ht : Tendsto (fun n => efRho hq0 hq1 p hp i - (efStateSeq hq0 hq1 p hp n).a i)
        atTop (𝓝 (efRho hq0 hq1 p hp i - 0)) := tendsto_const_nhds.sub ha_tend
    rw [sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop i] with n hn
    exact (efPi_partial_out_sum hq0 hq1 p hp i n hn).symm
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- The greedy earliest-first `DAGFlow q` for any feasible `p : DistN`. -/
def efFlow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (p : DistN) (hp : p.Feasible q) : DAGFlow q where
  pi := efPi hq0 hq1 p hp
  rho := efRho hq0 hq1 p hp
  nonneg := fun i j => by
    unfold efPi
    split_ifs
    · exact le_rfl
    · exact (efDraw_bounds hq0 hq1 p _ i).1
  upper := fun i j hij => by
    unfold efPi efDraw
    split_ifs <;> first | omega | rfl
  rho_zero := by simp [efRho]
  out_sum := efPi_out_hasSum hq0 hq1 p hp
  in_sum := fun j hj => by simp [efRho, show j ≠ 0 by omega]

/-- `efFlow` produces the exact prescribed output distribution `p`. -/
lemma efFlow_outP {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (p : DistN) (hp : p.Feasible q) (j : ℕ) :
    (efFlow hq0 hq1 p hp).outP j = p.p j := by
  cases j with
  | zero => rw [DAGFlow.outP_zero, p.zero_eq]
  | succ k =>
    unfold DAGFlow.outP efFlow efPi
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hsum := efDraw_weighted_sum hq0 hq1 p (efStateSeq hq0 hq1 p hp k) (k + 1) le_rfl
    rw [min_eq_left (efCumW_ge_p p hp (efStateSeq hq0 hq1 p hp k))] at hsum
    exact hsum

/-- `efFlow` is non-crossing: `i < h < j < k → π_{ik} = 0 ∨ π_{hj} = 0`. -/
lemma efFlow_nonCrossing {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (p : DistN) (hp : p.Feasible q) :
    (efFlow hq0 hq1 p hp).NonCrossing := by
  intro i h j k hih hhj hjk
  by_contra hboth
  push_neg at hboth
  obtain ⟨hik_ne, hhj_ne⟩ := hboth
  have hik_pos : 0 < (efFlow hq0 hq1 p hp).pi i k :=
    lt_of_le_of_ne ((efFlow hq0 hq1 p hp).nonneg i k) (Ne.symm hik_ne)
  have hhj_pos : 0 < (efFlow hq0 hq1 p hp).pi h j :=
    lt_of_le_of_ne ((efFlow hq0 hq1 p hp).nonneg h j) (Ne.symm hhj_ne)
  -- Since π_{ik} > 0 and k > j, the unspent mass a_i^{(j)} = (efStateSeq j).a i > 0!
  -- Because ∑_{m ≥ j+1} π_{im} ≥ π_{ik} > 0, so a_i^{(j)} ≥ π_{ik} > 0, hence a_i^{(j-1)} - π_{ij} > 0!
  set j' := j - 1
  have hj_eq : j = j' + 1 := by omega
  have ha_rem_pos : 0 < (efStateSeq hq0 hq1 p hp j').a i - efDraw q p (efStateSeq hq0 hq1 p hp j').a j' i := by
    have hstep_a : (efStateSeq hq0 hq1 p hp j).a i =
        (efStateSeq hq0 hq1 p hp j').a i - efDraw q p (efStateSeq hq0 hq1 p hp j').a j' i := by
      conv_lhs => rw [hj_eq]
      simp [efStateSeq, efStep, show i ≤ j' by omega]
    rw [← hstep_a]
    -- (efStateSeq j).a i = ρ_i - ∑_{m ≤ j} π_{im} ≥ π_{ik} > 0
    have hsum := efPi_partial_out_sum hq0 hq1 p hp i j (by omega)
    have hle_tot : ∑ m ∈ Finset.range (j + 1), efPi hq0 hq1 p hp i m + efPi hq0 hq1 p hp i k ≤
        efRho hq0 hq1 p hp i := by
      have hk_not : k ∉ Finset.range (j + 1) := by simp; omega
      have h1 : ∑ m ∈ insert k (Finset.range (j + 1)), efPi hq0 hq1 p hp i m ≤
          efRho hq0 hq1 p hp i := by
        rw [← (efPi_out_hasSum hq0 hq1 p hp i).tsum_eq]
        exact (efPi_out_hasSum hq0 hq1 p hp i).summable.sum_le_tsum _
          (fun m _ => (efFlow hq0 hq1 p hp).nonneg i m)
      rw [Finset.sum_insert hk_not] at h1
      linarith
    have hik_eq : efPi hq0 hq1 p hp i k = (efFlow hq0 hq1 p hp).pi i k := rfl
    linarith
  -- Since efDraw(i) < a_i^{(j')}, we must have p_j - cumW(i) < a_i^{(j')} * w_{ij},
  -- so cumW(i + 1) ≥ p_j, hence cumW(h) ≥ cumW(i + 1) ≥ p_j, forcing efDraw(h) = 0!
  have hw_ij : 0 < edgeWeight q i (j' + 1) := edgeWeight_pos hq0 hq1 (by omega)
  have hdraw_lt : efDraw q p (efStateSeq hq0 hq1 p hp j').a j' i < (efStateSeq hq0 hq1 p hp j').a i := by
    linarith
  have hcum_i1 : p.p (j' + 1) ≤ efCumW q (efStateSeq hq0 hq1 p hp j').a j' (i + 1) := by
    unfold efDraw at hdraw_lt
    simp only [show i ≤ j' by omega, ↓reduceIte, min_lt_iff, lt_self_iff_false, false_or] at hdraw_lt
    have h1 : max 0 (p.p (j' + 1) - efCumW q (efStateSeq hq0 hq1 p hp j').a j' i) <
        (efStateSeq hq0 hq1 p hp j').a i * edgeWeight q i (j' + 1) :=
      (div_lt_iff₀ hw_ij).mp hdraw_lt
    have h2 : p.p (j' + 1) - efCumW q (efStateSeq hq0 hq1 p hp j').a j' i ≤
        max 0 (p.p (j' + 1) - efCumW q (efStateSeq hq0 hq1 p hp j').a j' i) := le_max_right _ _
    have hsucc : efCumW q (efStateSeq hq0 hq1 p hp j').a j' (i + 1) =
        efCumW q (efStateSeq hq0 hq1 p hp j').a j' i +
          (efStateSeq hq0 hq1 p hp j').a i * edgeWeight q i (j' + 1) := by
      unfold efCumW; rw [Finset.sum_range_succ]
    linarith
  have hcum_h : p.p (j' + 1) ≤ efCumW q (efStateSeq hq0 hq1 p hp j').a j' h := by
    have hsub : Finset.range (i + 1) ⊆ Finset.range h := Finset.range_mono (by omega)
    have hmono : efCumW q (efStateSeq hq0 hq1 p hp j').a j' (i + 1) ≤
        efCumW q (efStateSeq hq0 hq1 p hp j').a j' h :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ =>
        mul_nonneg ((efStateSeq hq0 hq1 p hp j').nonneg m)
          (edgeWeight_pos hq0 hq1 (by have := Finset.mem_range.mp hm; omega)).le)
    linarith
  have hhj_zero : (efFlow hq0 hq1 p hp).pi h j = 0 := by
    unfold efFlow efPi efDraw
    simp only [show j ≠ 0 by omega, ↓reduceIte]
    rw [show j - 1 = j' from rfl]
    simp only [show h ≤ j' by omega, ↓reduceIte]
    rw [← hj_eq, show j = j' + 1 from hj_eq]
    have hmax0 : max 0 (p.p (j' + 1) - efCumW q (efStateSeq hq0 hq1 p hp j').a j' h) = 0 :=
      max_eq_left (by linarith)
    rw [hmax0, zero_div, min_eq_right ((efStateSeq hq0 hq1 p hp j').nonneg h)]
  linarith

/-- Uniqueness of non-crossing flows with a given output law `p`:
any non-crossing `DAGFlow q` with `F.outP = p.p` equals `efFlow hq0 hq1 p hp` identically. -/
theorem nonCrossing_unique_eq_efFlow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (p : DistN) (hp : p.Feasible q) (F : DAGFlow q)
    (hout : ∀ j, F.outP j = p.p j) (hnc : F.NonCrossing) :
    ∀ i j, F.pi i j = (efFlow hq0 hq1 p hp).pi i j := by
  -- Prove by induction on j that ∀ i < j, F.pi i j = efPi i j
  suffices h : ∀ j : ℕ, ∀ i, i < j → F.pi i j = (efFlow hq0 hq1 p hp).pi i j by
    intro i j
    by_cases hij : i < j
    · exact h j i hij
    · rw [F.upper i j (by omega), (efFlow hq0 hq1 p hp).upper i j (by omega)]
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => intro i hi; omega
    | succ k =>
      -- By IH, for every i ≤ k, the unspent mass of F before slot k + 1 equals (efStateSeq k).a i!
      have ha_eq : ∀ i, i ≤ k →
          F.rho i - ∑ m ∈ Finset.range (k + 1), F.pi i m = (efStateSeq hq0 hq1 p hp k).a i := by
        intro i hik
        have hrho_eq : F.rho i = efRho hq0 hq1 p hp i := by
          cases i with
          | zero => rw [F.rho_zero]; simp [efRho]
          | succ i' =>
            have h1 : ∀ r ∈ Finset.range (i' + 1), F.pi r (i' + 1) = efPi hq0 hq1 p hp r (i' + 1) :=
              fun r hr => ih (i' + 1) (by omega) r (Finset.mem_range.mp hr)
            rw [← F.in_sum (i' + 1) (by omega)]
            unfold efRho; simp only [Nat.succ_ne_zero, ↓reduceIte]
            exact Finset.sum_congr rfl h1
        have hsum_eq : ∑ m ∈ Finset.range (k + 1), F.pi i m =
            ∑ m ∈ Finset.range (k + 1), efPi hq0 hq1 p hp i m := by
          refine Finset.sum_congr rfl (fun m hm => ?_)
          have hmk : m < k + 1 := Finset.mem_range.mp hm
          by_cases him : i < m
          · exact ih m hmk i him
          · have h1 : F.pi i m = 0 := F.upper i m (by omega)
            have h2 : efPi hq0 hq1 p hp i m = 0 := (efFlow hq0 hq1 p hp).upper i m (by omega)
            rw [h1, h2]
        rw [hrho_eq, hsum_eq, efPi_partial_out_sum hq0 hq1 p hp i k hik]
        ring
      -- Now prove F.pi i (k + 1) = efPi i (k + 1) for all i ≤ k by induction on i!
      -- Wait: if there is a smallest i ≤ k where F.pi i (k + 1) ≠ efPi i (k + 1),
      -- since ∑_{m ≤ k} F.pi m (k + 1) w_{m, k+1} = p_{k+1} = ∑_{m ≤ k} efPi m (k + 1) w_{m, k+1}:
      -- Case 1: F.pi i (k + 1) < efPi i (k + 1) ≤ a_i^{(k)}.
      --   Then F has strictly positive mass leaving i to some k' > k + 1 (since ∑_{m ≥ k+1} F.pi i m = a_i^{(k)}),
      --   AND there must be some h > i with F.pi h (k + 1) > efPi h (k + 1) ≥ 0,
      --   giving a crossing pair (i, k') and (h, k + 1) with i < h < k + 1 < k', contradicting hnc!
      -- Case 2: F.pi i (k + 1) > efPi i (k + 1).
      --   Then efPi i (k + 1) < F.pi i (k + 1) ≤ a_i^{(k)}, so efFlow has strictly positive mass
      --   leaving i to some k' > k + 1, hence efPi h (k + 1) = 0 for all h > i (non-crossing of efFlow),
      --   so ∑_{m ≤ k} F.pi m (k + 1) w_{m, k+1} > ∑_{m ≤ k} efPi m (k + 1) w_{m, k+1} = p_{k+1}, contradiction!
      by_contra hnot
      push_neg at hnot
      have hex : ∃ i, i < k + 1 ∧ F.pi i (k + 1) ≠ (efFlow hq0 hq1 p hp).pi i (k + 1) := hnot
      let i := Nat.find hex
      have hi_spec : i < k + 1 ∧ F.pi i (k + 1) ≠ (efFlow hq0 hq1 p hp).pi i (k + 1) := Nat.find_spec hex
      have hi_min : ∀ m, m < i → F.pi m (k + 1) = (efFlow hq0 hq1 p hp).pi m (k + 1) := by
        intro m hmi
        by_contra hne
        exact Nat.find_min hex hmi ⟨by omega, hne⟩
      have hF_le_a : ∀ m, m ≤ k → F.pi m (k + 1) ≤ (efStateSeq hq0 hq1 p hp k).a m := by
        intro m hmk
        rw [← ha_eq m hmk]
        have hmem : k + 1 ∉ Finset.range (k + 1) := by simp
        have hle : ∑ r ∈ insert (k + 1) (Finset.range (k + 1)), F.pi m r ≤ F.rho m := by
          rw [← (F.out_sum m).tsum_eq]
          exact (F.out_sum m).summable.sum_le_tsum _ (fun r _ => F.nonneg m r)
        rw [Finset.sum_insert hmem] at hle
        linarith
      have hsum_eq_p : ∑ m ∈ Finset.range (k + 1), F.pi m (k + 1) * edgeWeight q m (k + 1) =
          ∑ m ∈ Finset.range (k + 1), (efFlow hq0 hq1 p hp).pi m (k + 1) * edgeWeight q m (k + 1) := by
        have h1 : F.outP (k + 1) = p.p (k + 1) := hout (k + 1)
        have h2 : (efFlow hq0 hq1 p hp).outP (k + 1) = p.p (k + 1) := efFlow_outP hq0 hq1 p hp (k + 1)
        unfold DAGFlow.outP at h1 h2
        linarith
      rcases lt_or_gt_of_ne hi_spec.2 with hlt | hgt
      · -- Case 1: F.pi i (k + 1) < efPi i (k + 1) ≤ a_i^{(k)}
        have hF_lt_a : F.pi i (k + 1) < (efStateSeq hq0 hq1 p hp k).a i :=
          lt_of_lt_of_le hlt (by
            have := (efDraw_bounds hq0 hq1 p (efStateSeq hq0 hq1 p hp k) i).2
            simpa [efFlow, efPi] using this)
        -- Hence there exists k' > k + 1 with F.pi i k' > 0
        have hex_k' : ∃ k', k + 1 < k' ∧ 0 < F.pi i k' := by
          by_contra hall
          push_neg at hall
          have hzero : ∀ k', k + 1 < k' → F.pi i k' = 0 :=
            fun k' hk' => le_antisymm (hall k' hk') (F.nonneg i k')
          have htsum : ∑' r, F.pi i r = ∑ r ∈ Finset.range (k + 2), F.pi i r :=
            tsum_eq_sum (fun r hr => hzero r (by simp at hr; omega))
          rw [(F.out_sum i).tsum_eq, Finset.sum_range_succ] at htsum
          have := ha_eq i (by omega)
          linarith
        obtain ⟨k', hk', hFik'_pos⟩ := hex_k'
        -- Also there exists h ∈ (i, k] with F.pi h (k + 1) > 0 (otherwise sum of F < sum of efFlow)
        have hex_h : ∃ h, i < h ∧ h ≤ k ∧ 0 < F.pi h (k + 1) := by
          by_contra hall
          push_neg at hall
          have hzero : ∀ h, i < h → h ≤ k → F.pi h (k + 1) = 0 :=
            fun h h1 h2 => le_antisymm (hall h h1 h2) (F.nonneg h (k + 1))
          have hstrict : ∑ m ∈ Finset.range (k + 1), F.pi m (k + 1) * edgeWeight q m (k + 1) <
              ∑ m ∈ Finset.range (k + 1), (efFlow hq0 hq1 p hp).pi m (k + 1) * edgeWeight q m (k + 1) := by
            refine Finset.sum_lt_sum (fun m hm => ?_) ⟨i, Finset.mem_range.mpr hi_spec.1, ?_⟩
            · have hmk : m ≤ k := by have := Finset.mem_range.mp hm; omega
              have hwm := (edgeWeight_pos hq0 hq1 (show m < k + 1 by omega)).le
              rcases lt_trichotomy m i with hmi | rfl | him
              · rw [hi_min m hmi]
              · exact mul_le_mul_of_nonneg_right hlt.le hwm
              · rw [hzero m him hmk, zero_mul]
                exact mul_nonneg ((efFlow hq0 hq1 p hp).nonneg m (k + 1)) hwm
            · exact mul_lt_mul_of_pos_right hlt (edgeWeight_pos hq0 hq1 hi_spec.1)
          linarith
        obtain ⟨h, hih, hhk, hFh_pos⟩ := hex_h
        have hcross := hnc i h (k + 1) k' hih (by omega) hk'
        rcases hcross with h1 | h2 <;> linarith
      · -- Case 2: F.pi i (k + 1) > efPi i (k + 1)
        have hef_lt_a : (efFlow hq0 hq1 p hp).pi i (k + 1) < (efStateSeq hq0 hq1 p hp k).a i :=
          lt_of_lt_of_le hgt (hF_le_a i (by omega))
        -- Hence efFlow has positive mass leaving i to some k' > k + 1, so by efFlow_nonCrossing,
        -- efPi h (k + 1) = 0 for all h ∈ (i, k]!
        have hex_k' : ∃ k', k + 1 < k' ∧ 0 < (efFlow hq0 hq1 p hp).pi i k' := by
          by_contra hall
          push_neg at hall
          have hzero : ∀ k', k + 1 < k' → (efFlow hq0 hq1 p hp).pi i k' = 0 :=
            fun k' hk' => le_antisymm (hall k' hk') ((efFlow hq0 hq1 p hp).nonneg i k')
          have htsum : ∑' r, (efFlow hq0 hq1 p hp).pi i r =
              ∑ r ∈ Finset.range (k + 2), (efFlow hq0 hq1 p hp).pi i r :=
            tsum_eq_sum (fun r hr => hzero r (by simp at hr; omega))
          rw [((efFlow hq0 hq1 p hp).out_sum i).tsum_eq, Finset.sum_range_succ] at htsum
          have hpart := efPi_partial_out_sum hq0 hq1 p hp i k (by omega)
          have h1 : (efFlow hq0 hq1 p hp).pi i (k + 1) = efPi hq0 hq1 p hp i (k + 1) := rfl
          have h2 : (efFlow hq0 hq1 p hp).rho i = efRho hq0 hq1 p hp i := rfl
          have h3 : ∑ r ∈ Finset.range (k + 1), (efFlow hq0 hq1 p hp).pi i r =
              ∑ r ∈ Finset.range (k + 1), efPi hq0 hq1 p hp i r := rfl
          linarith
        obtain ⟨k', hk', hef_ik'_pos⟩ := hex_k'
        have hef_zero : ∀ h, i < h → h ≤ k → (efFlow hq0 hq1 p hp).pi h (k + 1) = 0 := by
          intro h hih hhk
          rcases efFlow_nonCrossing hq0 hq1 p hp i h (k + 1) k' hih (by omega) hk' with h1 | h2
          · linarith
          · exact h2
        have hstrict : ∑ m ∈ Finset.range (k + 1), (efFlow hq0 hq1 p hp).pi m (k + 1) * edgeWeight q m (k + 1) <
            ∑ m ∈ Finset.range (k + 1), F.pi m (k + 1) * edgeWeight q m (k + 1) := by
          refine Finset.sum_lt_sum (fun m hm => ?_) ⟨i, Finset.mem_range.mpr hi_spec.1, ?_⟩
          · have hmk : m ≤ k := by have := Finset.mem_range.mp hm; omega
            have hwm := (edgeWeight_pos hq0 hq1 (show m < k + 1 by omega)).le
            rcases lt_trichotomy m i with hmi | rfl | him
            · rw [hi_min m hmi]
            · exact mul_le_mul_of_nonneg_right hgt.le hwm
            · rw [hef_zero m him hmk, zero_mul]
              exact mul_nonneg (F.nonneg m (k + 1)) hwm
          · exact mul_lt_mul_of_pos_right hgt (edgeWeight_pos hq0 hq1 hi_spec.1)
        linarith

/-! ### 2. Uniform-Phase `[0, 1)` Realization (Theorem 1(2)) -/

/-- Cumulative visit probability `b_j = ∑_{l=1}^j ρ_l` (`b_0 = 0`). -/
def bCum {q : ℝ} (F : DAGFlow q) : ℕ → ℝ
  | 0 => 0
  | j + 1 => bCum F j + F.rho (j + 1)

lemma bCum_mono {q : ℝ} (F : DAGFlow q) : Monotone (bCum F) := by
  refine monotone_nat_of_le_succ (fun j => ?_)
  have h : bCum F (j + 1) = bCum F j + F.rho (j + 1) := rfl
  linarith [F.rho_nonneg (j + 1)]

/-- Uniform-phase schedule membership rule (Eq. (16) of the paper):
`j ∈ S(u) ↔ ∃ m : ℕ, u + m ∈ [b_{j-1}, b_j)`. -/
def phaseInSched {q : ℝ} (F : DAGFlow q) (u : ℝ) (j : ℕ) : Prop :=
  1 ≤ j ∧ ∃ m : ℕ, bCum F (j - 1) ≤ u + (m : ℝ) ∧ u + (m : ℝ) < bCum F j

/-- For any earliest-first flow `F = efFlow p`, `b_j → ∞` as `j → ∞`. -/
lemma efFlow_bCum_tendsto_atTop {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (p : DistN) (hp : p.Feasible q) :
    Tendsto (bCum (efFlow hq0 hq1 p hp)) atTop atTop := by
  -- Show for every K, there exists n > K with bCum n - bCum K ≥ 1/2
  -- Because ∑_{i ≤ K} a_i^{(n)} → 0 as n → ∞ while ∑_{i < n} a_i^{(n)} = 1 and a_i^{(n)} ≤ ρ_i!
  set F := efFlow hq0 hq1 p hp
  have hstep : ∀ K : ℕ, ∃ n : ℕ, K < n ∧ bCum F K + (1 / 2 : ℝ) ≤ bCum F n := by
    intro K
    -- For each i ≤ K, a_i^{(n)} → 0, so ∑_{i ≤ K} a_i^{(n)} → 0
    have hsum_tend : Tendsto (fun n => ∑ i ∈ Finset.range (K + 1), (efStateSeq hq0 hq1 p hp n).a i)
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ i ∈ Finset.range (K + 1), (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finset_sum _ (fun i _ => ?_)
      have hle : ∀ n, i ≤ n → (efStateSeq hq0 hq1 p hp n).a i ≤ p.surv n / xGrid q i := by
        intro n hin
        have hxi := xGrid_pos hq1 i
        rw [le_div_iff₀ hxi]
        have hmem : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
        have h1 := Finset.single_le_sum
          (fun m _ => mul_nonneg ((efStateSeq hq0 hq1 p hp n).nonneg m) (xGrid_pos hq1 m).le) hmem
        linarith [(efStateSeq hq0 hq1 p hp n).sum_x]
      have htop : Tendsto (fun n => p.surv n / xGrid q i) atTop (𝓝 0) := by
        simpa using p.surv_tendsto_zero.div_const (xGrid q i)
      exact squeeze_zero' (eventually_atTop.mpr ⟨i, fun n _ => (efStateSeq hq0 hq1 p hp n).nonneg i⟩)
        (eventually_atTop.mpr ⟨i, hle⟩) htop
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum_tend) (1 / 2) (by norm_num)
    set n := max N (K + 1)
    have hnN : N ≤ n := le_max_left _ _
    have hnK : K < n := by omega
    have hlt : ∑ i ∈ Finset.range (K + 1), (efStateSeq hq0 hq1 p hp n).a i < 1 / 2 := by
      have h := hN n hnN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg (fun i _ =>
        (efStateSeq hq0 hq1 p hp n).nonneg i))] at h
      exact h
    -- Now 1 = ∑_{i ≤ n} a_i^{(n)} = ∑_{i ≤ K} a_i^{(n)} + ∑_{K < i ≤ n} a_i^{(n)}
    -- and a_i^{(n)} ≤ ρ_i, so ∑_{K < i ≤ n} ρ_i ≥ 1/2!
    have hsplit : (1 : ℝ) =
        (∑ i ∈ Finset.range (K + 1), (efStateSeq hq0 hq1 p hp n).a i) +
        (∑ i ∈ Finset.Ico (K + 1) (n + 1), (efStateSeq hq0 hq1 p hp n).a i) := by
      rw [Finset.sum_range_add_sum_Ico _ (by omega : K + 1 ≤ n + 1),
        (efStateSeq hq0 hq1 p hp n).sum_one]
    have ha_le_rho : ∀ i, i ≤ n → (efStateSeq hq0 hq1 p hp n).a i ≤ F.rho i := by
      intro i hin
      have hpart := efPi_partial_out_sum hq0 hq1 p hp i n hin
      have hnonneg : 0 ≤ ∑ j ∈ Finset.range (n + 1), efPi hq0 hq1 p hp i j :=
        Finset.sum_nonneg (fun j _ => F.nonneg i j)
      have hrho : F.rho i = efRho hq0 hq1 p hp i := rfl
      linarith
    have hIco_le : ∑ i ∈ Finset.Ico (K + 1) (n + 1), (efStateSeq hq0 hq1 p hp n).a i ≤
        ∑ i ∈ Finset.Ico (K + 1) (n + 1), F.rho i :=
      Finset.sum_le_sum (fun i hi => ha_le_rho i (by have := (Finset.mem_Ico.mp hi).2; omega))
    have hb_diff_gen : ∀ m : ℕ, K ≤ m →
        bCum F m - bCum F K = ∑ i ∈ Finset.Ico (K + 1) (m + 1), F.rho i := by
      intro m hm
      induction m with
      | zero =>
        have hK0 : K = 0 := by omega
        subst hK0; simp
      | succ r ih =>
        rcases hm.eq_or_lt with rfl | hlt
        · simp
        · have hKr : K ≤ r := by omega
          have hIco : Finset.Ico (K + 1) (r + 2) = insert (r + 1) (Finset.Ico (K + 1) (r + 1)) := by
            ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp)]
          have hbc : bCum F (r + 1) = bCum F r + F.rho (r + 1) := rfl
          linarith [ih hKr]
    have hb_diff := hb_diff_gen n hnK.le
    exact ⟨n, hnK, by linarith⟩
  -- Iterating hstep shows bCum F is unbounded above, and since it is monotone, it tends to +∞!
  rw [tendsto_atTop_atTop]
  intro M
  have hiter : ∀ k : ℕ, ∃ n : ℕ, (k : ℝ) * (1 / 2 : ℝ) ≤ bCum F n := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp [bCum]⟩
    | succ m ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨n', _, hn'⟩ := hstep n
      refine ⟨n', ?_⟩
      push_cast; linarith
  obtain ⟨n, hn⟩ := hiter (Nat.ceil (max 0 (2 * M)))
  refine ⟨n, fun m hm => ?_⟩
  have h1 : (max 0 (2 * M)) * (1 / 2 : ℝ) ≤ ((Nat.ceil (max 0 (2 * M)) : ℕ) : ℝ) * (1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by norm_num)
  have h2 : M ≤ max 0 (2 * M) * (1 / 2 : ℝ) := by
    have := le_max_right (0 : ℝ) (2 * M); linarith
  exact le_trans (le_trans h2 h1) (le_trans hn (bCum_mono F hm))

/-- Every phase `u ∈ [0, 1)` visits infinitely many slots under `phaseInSched (efFlow p) u`. -/
lemma efFlow_phase_infinite {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (p : DistN) (hp : p.Feasible q) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    ∀ N : ℕ, ∃ j : ℕ, N < j ∧ phaseInSched (efFlow hq0 hq1 p hp) u j := by
  set F := efFlow hq0 hq1 p hp
  intro N
  -- Pick m : ℕ with bCum F N ≤ u + m
  set m := Nat.ceil (bCum F N) + 1
  have hm_ge : bCum F N < u + (m : ℝ) := by
    have h1 : bCum F N ≤ (Nat.ceil (bCum F N) : ℝ) := Nat.le_ceil _
    have h2 : (m : ℝ) = (Nat.ceil (bCum F N) : ℝ) + 1 := by unfold m; push_cast; ring
    linarith
  -- Since bCum F n → ∞, there exists n with u + m < bCum F n
  have hex : ∃ n : ℕ, u + (m : ℝ) < bCum F n := by
    obtain ⟨n, hn⟩ := eventually_atTop.mp ((tendsto_atTop.mp (efFlow_bCum_tendsto_atTop hq0 hq1 p hp)) (u + (m : ℝ) + 1))
    exact ⟨n, by linarith [hn n le_rfl]⟩
  let j := Nat.find hex
  have hj_gt : u + (m : ℝ) < bCum F j := Nat.find_spec hex
  have hj_pos : 1 ≤ j := by
    by_contra h0; push_neg at h0
    have hj0 : j = 0 := by omega
    rw [hj0] at hj_gt; simp [bCum] at hj_gt
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hj_prev : bCum F (j - 1) ≤ u + (m : ℝ) := by
    by_contra hlt; push_neg at hlt
    exact Nat.find_min hex (show j - 1 < j by omega) hlt
  have hNj : N < j := by
    by_contra hle; push_neg at hle
    have := bCum_mono F hle
    linarith
  exact ⟨j, hNj, hj_pos, m, hj_prev, hj_gt⟩

/-- Left endpoint of interval `I_i^{(j)}` inside `[b_{j-1}, b_{j-1} + 1)`:
`L_i^{(j)} = b_{j-1} + ∑_{m < i} a_m^{(j-1)}`. -/
def efIntervalLeft {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (p : DistN) (hp : p.Feasible q)
    (j i : ℕ) : ℝ :=
  bCum (efFlow hq0 hq1 p hp) (j - 1) +
    ∑ m ∈ Finset.range i, (efStateSeq hq0 hq1 p hp (j - 1)).a m

/-- Right endpoint of interval `I_i^{(j)}`: `L_i^{(j)} + a_i^{(j-1)}`. -/
def efIntervalRight {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (p : DistN) (hp : p.Feasible q)
    (j i : ℕ) : ℝ :=
  efIntervalLeft hq0 hq1 p hp j i + (efStateSeq hq0 hq1 p hp (j - 1)).a i

/-- Exact interval-intersection identity (Theorem 1(2)): for every `1 ≤ j` and `i < j`,
the length of `[b_{j-1}, b_j) ∩ [L_i^{(j)}, R_i^{(j)})` equals `π^EF_{ij}`! -/
lemma efInterval_intersection_eq_pi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (p : DistN) (hp : p.Feasible q) {j i : ℕ} (hj : 1 ≤ j) (hij : i < j) :
    max 0 (min (bCum (efFlow hq0 hq1 p hp) j) (efIntervalRight hq0 hq1 p hp j i) -
      max (bCum (efFlow hq0 hq1 p hp) (j - 1)) (efIntervalLeft hq0 hq1 p hp j i)) =
      (efFlow hq0 hq1 p hp).pi i j := by
  set k := j - 1
  have hj_eq : j = k + 1 := by omega
  set F := efFlow hq0 hq1 p hp
  set a := (efStateSeq hq0 hq1 p hp k).a
  have hL_ge : bCum F k ≤ efIntervalLeft hq0 hq1 p hp j i := by
    unfold efIntervalLeft
    have hnonneg : 0 ≤ ∑ m ∈ Finset.range i, a m :=
      Finset.sum_nonneg (fun m _ => (efStateSeq hq0 hq1 p hp k).nonneg m)
    linarith
  rw [max_eq_right hL_ge]
  -- Simplify bCum F j - efIntervalLeft j i = ρ_j - ∑_{m < i} a_m
  -- and efIntervalRight j i - efIntervalLeft j i = a_i
  have hb_eq : bCum F j = bCum F k + F.rho j := by
    conv_lhs => rw [hj_eq]
    simp [bCum, ← hj_eq]
  have hpi_eq : ∀ m, m ≤ k → F.pi m j = efDraw q p a k m := by
    intro m _; unfold F efFlow efPi a
    simp only [show j ≠ 0 by omega, ↓reduceIte]
    rfl
  have hrho_eq : F.rho j = ∑ m ∈ Finset.range (k + 1), efDraw q p a k m := by
    rw [← F.in_sum j hj]
    have hrange : Finset.range j = Finset.range (k + 1) := by rw [hj_eq]
    rw [hrange]
    exact Finset.sum_congr rfl (fun m hm => hpi_eq m (by have := Finset.mem_range.mp hm; omega))
  -- Check the 3 cases for p.p (k+1) vs efCumW q a k i and efCumW q a k (i+1):
  have hik : i ≤ k := by omega
  have hwi : 0 < edgeWeight q i (k + 1) := edgeWeight_pos hq0 hq1 (by omega)
  rcases le_or_gt (p.p (k + 1)) (efCumW q a k i) with hcase1 | hcase23
  · -- Case 1: demand already met before index i, so efDraw(m) = 0 for all m ≥ i,
    -- hence ρ_j = ∑_{m < i} efDraw(m) ≤ ∑_{m < i} a_m, so b_j ≤ L_i, and π_{ij} = 0!
    have hzero_ge : ∀ m, i ≤ m → m ≤ k → efDraw q p a k m = 0 := by
      intro m him hmk
      have hcum : p.p (k + 1) ≤ efCumW q a k m := by
        have hsub : Finset.range i ⊆ Finset.range m := Finset.range_mono him
        have hle : efCumW q a k i ≤ efCumW q a k m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r hr _ =>
            mul_nonneg ((efStateSeq hq0 hq1 p hp k).nonneg r)
              (edgeWeight_pos hq0 hq1 (by have := Finset.mem_range.mp hr; omega)).le)
        linarith
      unfold efDraw; simp only [hmk, ↓reduceIte]
      rw [max_eq_left (by linarith), zero_div, min_eq_right ((efStateSeq hq0 hq1 p hp k).nonneg m)]
    have hrho_le : F.rho j ≤ ∑ m ∈ Finset.range i, a m := by
      rw [hrho_eq, ← Finset.sum_range_add_sum_Ico _ (show i ≤ k + 1 by omega)]
      have hz : ∑ m ∈ Finset.Ico i (k + 1), efDraw q p a k m = 0 :=
        Finset.sum_eq_zero (fun m hm => hzero_ge m (Finset.mem_Ico.mp hm).1
          (by have := (Finset.mem_Ico.mp hm).2; omega))
      rw [hz, add_zero]
      exact Finset.sum_le_sum (fun m _ => (efDraw_bounds hq0 hq1 p _ m).2)
    have hpi0 : F.pi i j = 0 := by rw [hpi_eq i hik]; exact hzero_ge i le_rfl hik
    rw [hpi0]
    have hmin_le : min (bCum F j) (efIntervalRight hq0 hq1 p hp j i) ≤ efIntervalLeft hq0 hq1 p hp j i := by
      refine le_trans (min_le_left _ _) ?_
      rw [hb_eq]; unfold efIntervalLeft; linarith
    exact max_eq_left (by linarith)
  · -- Demand strictly exceeds efCumW i, so for every m < i, efDraw(m) = a_m!
    have hfull_lt : ∀ m, m < i → efDraw q p a k m = a m := by
      intro m hmi
      have hcum_m1 : efCumW q a k (m + 1) ≤ efCumW q a k i := by
        have hsub : Finset.range (m + 1) ⊆ Finset.range i := Finset.range_mono (by omega)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r hr _ =>
          mul_nonneg ((efStateSeq hq0 hq1 p hp k).nonneg r)
            (edgeWeight_pos hq0 hq1 (by have := Finset.mem_range.mp hr; omega)).le)
      have hwm : 0 < edgeWeight q m (k + 1) := edgeWeight_pos hq0 hq1 (by omega)
      have hsucc : efCumW q a k (m + 1) = efCumW q a k m + a m * edgeWeight q m (k + 1) := by
        unfold efCumW; rw [Finset.sum_range_succ]
      unfold efDraw; simp only [show m ≤ k by omega, ↓reduceIte]
      have hrem : a m * edgeWeight q m (k + 1) ≤ p.p (k + 1) - efCumW q a k m := by linarith
      have hdiv : a m ≤ max 0 (p.p (k + 1) - efCumW q a k m) / edgeWeight q m (k + 1) := by
        rw [le_div_iff₀ hwm]
        exact le_trans hrem (le_max_right _ _)
      exact min_eq_left hdiv
    rcases le_or_gt (p.p (k + 1)) (efCumW q a k (i + 1)) with hcase2 | hcase3
    · -- Case 2: demand met at index i, so efDraw(m) = 0 for all m > i,
      -- hence ρ_j = ∑_{m < i} a_m + F.pi i j, and F.pi i j ≤ a_i!
      have hzero_gt : ∀ m, i < m → m ≤ k → efDraw q p a k m = 0 := by
        intro m him hmk
        have hcum : p.p (k + 1) ≤ efCumW q a k m := by
          have hsub : Finset.range (i + 1) ⊆ Finset.range m := Finset.range_mono (by omega)
          have hle : efCumW q a k (i + 1) ≤ efCumW q a k m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r hr _ =>
              mul_nonneg ((efStateSeq hq0 hq1 p hp k).nonneg r)
                (edgeWeight_pos hq0 hq1 (by have := Finset.mem_range.mp hr; omega)).le)
          linarith
        unfold efDraw; simp only [hmk, ↓reduceIte]
        rw [max_eq_left (by linarith), zero_div, min_eq_right ((efStateSeq hq0 hq1 p hp k).nonneg m)]
      have hrho_exact : F.rho j = (∑ m ∈ Finset.range i, a m) + F.pi i j := by
        rw [hrho_eq, ← Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ k + 1 by omega),
          Finset.sum_range_succ]
        have hz : ∑ m ∈ Finset.Ico (i + 1) (k + 1), efDraw q p a k m = 0 :=
          Finset.sum_eq_zero (fun m hm => hzero_gt m (by have := (Finset.mem_Ico.mp hm).1; omega)
            (by have := (Finset.mem_Ico.mp hm).2; omega))
        rw [hz, add_zero, ← hpi_eq i hik]
        congr 1
        exact Finset.sum_congr rfl (fun m hm => hfull_lt m (Finset.mem_range.mp hm))
      have hpi_le_ai : F.pi i j ≤ a i := by
        rw [hpi_eq i hik]; exact (efDraw_bounds hq0 hq1 p _ i).2
      have hmin_eq : min (bCum F j) (efIntervalRight hq0 hq1 p hp j i) = bCum F j := by
        apply min_eq_left
        rw [hb_eq, hrho_exact]; unfold efIntervalRight efIntervalLeft; linarith
      rw [hmin_eq, hb_eq, hrho_exact]
      unfold efIntervalLeft
      have hdiff : bCum F k + ((∑ m ∈ Finset.range i, a m) + F.pi i j) -
          (bCum F k + ∑ m ∈ Finset.range i, a m) = F.pi i j := by ring
      rw [hdiff, max_eq_right (F.nonneg i j)]
    · -- Case 3: demand exceeds efCumW(i + 1), so F.pi i j = a_i and ρ_j ≥ ∑_{m ≤ i} a_m!
      have hpi_eq_ai : F.pi i j = a i := by
        rw [hpi_eq i hik]
        have hsucc : efCumW q a k (i + 1) = efCumW q a k i + a i * edgeWeight q i (k + 1) := by
          unfold efCumW; rw [Finset.sum_range_succ]
        unfold efDraw; simp only [hik, ↓reduceIte]
        have hdiv : a i ≤ max 0 (p.p (k + 1) - efCumW q a k i) / edgeWeight q i (k + 1) := by
          rw [le_div_iff₀ hwi]
          exact le_trans (by linarith) (le_max_right _ _)
        exact min_eq_left hdiv
      have hrho_ge : (∑ m ∈ Finset.range i, a m) + a i ≤ F.rho j := by
        rw [hrho_eq, ← Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ k + 1 by omega),
          Finset.sum_range_succ]
        have h1 : ∑ m ∈ Finset.range i, efDraw q p a k m = ∑ m ∈ Finset.range i, a m :=
          Finset.sum_congr rfl (fun m hm => hfull_lt m (Finset.mem_range.mp hm))
        have h2 : efDraw q p a k i = a i := by rw [← hpi_eq i hik, hpi_eq_ai]
        have h3 : 0 ≤ ∑ m ∈ Finset.Ico (i + 1) (k + 1), efDraw q p a k m :=
          Finset.sum_nonneg (fun m _ => (efDraw_bounds hq0 hq1 p _ m).1)
        linarith
      have hmin_eq : min (bCum F j) (efIntervalRight hq0 hq1 p hp j i) =
          efIntervalRight hq0 hq1 p hp j i := by
        apply min_eq_right
        rw [hb_eq]; unfold efIntervalRight efIntervalLeft; linarith
      rw [hmin_eq, hpi_eq_ai]
      unfold efIntervalRight
      have hdiff : efIntervalLeft hq0 hq1 p hp j i + a i - efIntervalLeft hq0 hq1 p hp j i = a i := by ring
      rw [hdiff, max_eq_right ((efStateSeq hq0 hq1 p hp k).nonneg i)]

/-- Prefix pattern of a uniform phase `u ∈ [0, 1)` on the first `n` slots: `Fin n → Bool`. -/
def phasePrefix {q : ℝ} (F : DAGFlow q) (n : ℕ) (u : ℝ) : Fin n → Bool :=
  fun j => decide (phaseInSched F u (j.1 + 1))

/-- The uniform-phase rule produces at most `n + 1` distinct prefix patterns on the first `n` slots
(Theorem 1(2)). -/
lemma phasePrefix_card_le {q : ℝ} (F : DAGFlow q) (n : ℕ) :
    ∃ P : Finset (Fin n → Bool), P.card ≤ n + 1 ∧
      ∀ u : ℝ, 0 ≤ u → u < 1 → phasePrefix F n u ∈ P := by
  -- For each j ∈ {1, ..., n}, since 0 ≤ b_j - b_{j-1} = ρ_j ≤ 1, the set of u ∈ [0, 1)
  -- where phaseInSched F u j holds is determined solely by which interval of [0, 1)
  -- cut by the n fractional parts {Int.fract (bCum F 1), ..., Int.fract (bCum F n)} contains u!
  -- Define the rank map `rank u := #{k ∈ {1, ..., n} | Int.fract (bCum F k) ≤ u} ∈ Fin (n + 1)`.
  -- We show: if `rank u₁ = rank u₂` (for u₁, u₂ ∈ [0, 1)), then `phasePrefix F n u₁ = phasePrefix F n u₂`!
  let rank : ℝ → Fin (n + 1) := fun u =>
    ⟨(Finset.Icc 1 n).filter (fun k => Int.fract (bCum F k) ≤ u) |>.card,
      Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))⟩
  have hmem_iff : ∀ (u : ℝ), 0 ≤ u → u < 1 → ∀ (j : ℕ), 1 ≤ j → j ≤ n →
      (phaseInSched F u j ↔
        if Int.fract (bCum F (j - 1)) ≤ Int.fract (bCum F j) then
          if bCum F j = bCum F (j - 1) then False
          else if bCum F j - bCum F (j - 1) = 1 then True
          else Int.fract (bCum F (j - 1)) ≤ u ∧ u < Int.fract (bCum F j)
        else
          Int.fract (bCum F (j - 1)) ≤ u ∨ u < Int.fract (bCum F j)) := by
    intro u hu0 hu1 j hj1 hjn
    set a := bCum F (j - 1)
    set b := bCum F j
    have ha0 : 0 ≤ a := by
      have := bCum_mono F (Nat.zero_le (j - 1))
      simpa [bCum] using this
    have hab : a ≤ b := bCum_mono F (by omega)
    have hdiff_le1 : b - a ≤ 1 := by
      have hb : b = a + F.rho j := by
        unfold a b; conv_lhs => rw [show j = (j - 1) + 1 by omega]
        simp [bCum, show (j - 1) + 1 = j by omega]
      linarith [F.rho_le_one j]
    -- Write a = ⌊a⌋ + fract a, b = ⌊b⌋ + fract b. Since 0 ≤ b - a ≤ 1, ⌊b⌋ ∈ {⌊a⌋, ⌊a⌋ + 1}.
    have hfa0 : 0 ≤ Int.fract a := Int.fract_nonneg a
    have hfa1 : Int.fract a < 1 := Int.fract_lt_one a
    have hfb0 : 0 ≤ Int.fract b := Int.fract_nonneg b
    have hfb1 : Int.fract b < 1 := Int.fract_lt_one b
    have hfl_a_nonneg : 0 ≤ ⌊a⌋ := Int.floor_nonneg.mpr ha0
    have hfl_b_nonneg : 0 ≤ ⌊b⌋ := Int.floor_nonneg.mpr (le_trans ha0 hab)
    have hphase_iff_int : phaseInSched F u j ↔ ∃ z : ℤ, a ≤ u + (z : ℝ) ∧ u + (z : ℝ) < b := by
      unfold phaseInSched
      simp only [hj1, true_and]
      constructor
      · rintro ⟨m, h1, h2⟩; exact ⟨(m : ℤ), by simpa using h1, by simpa using h2⟩
      · rintro ⟨z, h1, h2⟩
        have hz0 : 0 ≤ z := by
          by_contra hneg; push_neg at hneg
          have hz_le : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
          linarith
        have hzcast : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
          have : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
          exact_mod_cast this
        exact ⟨z.toNat, by linarith, by linarith⟩
    rw [hphase_iff_int]
    split_ifs with hfrac heq1 heq2
    · -- b = a
      simp only [iff_false, not_exists, not_and, not_lt]
      intro z h1; linarith
    · -- b - a = 1: always true! Take z = ⌊a⌋ if fract a ≤ u, else ⌊a⌋ + 1
      simp only [iff_true]
      by_cases hle : Int.fract a ≤ u
      · refine ⟨⌊a⌋, ?_, ?_⟩
        · linarith [Int.floor_add_fract a]
        · linarith [Int.floor_add_fract a]
      · push_neg at hle
        refine ⟨⌊a⌋ + 1, ?_, ?_⟩
        · push_cast; linarith [Int.floor_add_fract a]
        · push_cast; linarith [Int.floor_add_fract a]
    · -- fract a ≤ fract b, a < b < a + 1, so ⌊b⌋ = ⌊a⌋!
      have hfl_eq : ⌊b⌋ = ⌊a⌋ := by
        have h1 : (⌊b⌋ : ℝ) - (⌊a⌋ : ℝ) = (b - a) - (Int.fract b - Int.fract a) := by
          linarith [Int.floor_add_fract a, Int.floor_add_fract b]
        have hlt1 : (⌊b⌋ : ℝ) - (⌊a⌋ : ℝ) < 1 := by linarith [lt_of_le_of_ne hdiff_le1 heq2]
        have hge0 : 0 ≤ (⌊b⌋ : ℝ) - (⌊a⌋ : ℝ) := by
          have : ⌊a⌋ ≤ ⌊b⌋ := Int.floor_mono hab
          exact_mod_cast (by omega : (0 : ℤ) ≤ ⌊b⌋ - ⌊a⌋)
        have hz : ⌊b⌋ - ⌊a⌋ < 1 := by exact_mod_cast hlt1
        have hz0 : 0 ≤ ⌊b⌋ - ⌊a⌋ := Int.sub_nonneg.mpr (Int.floor_mono hab)
        omega
      constructor
      · rintro ⟨z, h1, h2⟩
        have hz_eq : z = ⌊a⌋ := by
          have hlo : (⌊a⌋ : ℝ) - 1 < (z : ℝ) := by linarith [Int.floor_add_fract a]
          have hhi : (z : ℝ) < (⌊a⌋ : ℝ) + 1 := by
            have : (⌊b⌋ : ℝ) = (⌊a⌋ : ℝ) := by exact_mod_cast hfl_eq
            linarith [Int.floor_add_fract b]
          have h1' : ⌊a⌋ - 1 < z := by exact_mod_cast hlo
          have h2' : z < ⌊a⌋ + 1 := by exact_mod_cast hhi
          omega
        subst hz_eq
        have : (⌊b⌋ : ℝ) = (⌊a⌋ : ℝ) := by exact_mod_cast hfl_eq
        constructor <;> linarith [Int.floor_add_fract a, Int.floor_add_fract b]
      · rintro ⟨h1, h2⟩
        refine ⟨⌊a⌋, ?_, ?_⟩
        · linarith [Int.floor_add_fract a]
        · have : (⌊b⌋ : ℝ) = (⌊a⌋ : ℝ) := by exact_mod_cast hfl_eq
          linarith [Int.floor_add_fract b]
    · -- fract b < fract a, so ⌊b⌋ = ⌊a⌋ + 1!
      push_neg at hfrac
      have hfl_eq : ⌊b⌋ = ⌊a⌋ + 1 := by
        have h1 : (⌊b⌋ : ℝ) - (⌊a⌋ : ℝ) = (b - a) + (Int.fract a - Int.fract b) := by
          linarith [Int.floor_add_fract a, Int.floor_add_fract b]
        have hgt0 : 0 < (⌊b⌋ : ℝ) - (⌊a⌋ : ℝ) := by linarith
        have hlt2 : (⌊b⌋ : ℝ) - (⌊a⌋ : ℝ) < 2 := by linarith
        have hz1 : 0 < ⌊b⌋ - ⌊a⌋ := by exact_mod_cast hgt0
        have hz2 : ⌊b⌋ - ⌊a⌋ < 2 := by exact_mod_cast hlt2
        omega
      constructor
      · rintro ⟨z, h1, h2⟩
        have hfb_cast : (⌊b⌋ : ℝ) = (⌊a⌋ : ℝ) + 1 := by exact_mod_cast hfl_eq
        have hz_cases : z = ⌊a⌋ ∨ z = ⌊a⌋ + 1 := by
          have hlo : (⌊a⌋ : ℝ) - 1 < (z : ℝ) := by linarith [Int.floor_add_fract a]
          have hhi : (z : ℝ) < (⌊a⌋ : ℝ) + 2 := by linarith [Int.floor_add_fract b]
          have h1' : ⌊a⌋ - 1 < z := by exact_mod_cast hlo
          have h2' : z < ⌊a⌋ + 2 := by exact_mod_cast hhi
          omega
        rcases hz_cases with rfl | rfl
        · left; linarith [Int.floor_add_fract a]
        · right; push_cast at h2; linarith [Int.floor_add_fract b]
      · rintro (h1 | h2)
        · refine ⟨⌊a⌋, ?_, ?_⟩
          · linarith [Int.floor_add_fract a]
          · have hfb_cast : (⌊b⌋ : ℝ) = (⌊a⌋ : ℝ) + 1 := by exact_mod_cast hfl_eq
            linarith [Int.floor_add_fract b]
        · refine ⟨⌊a⌋ + 1, ?_, ?_⟩
          · push_cast; linarith [Int.floor_add_fract a]
          · have hfb_cast : (⌊b⌋ : ℝ) = (⌊a⌋ : ℝ) + 1 := by exact_mod_cast hfl_eq
            push_cast; linarith [Int.floor_add_fract b]
  -- If rank u₁ = rank u₂ (for u₁, u₂ ∈ [0, 1)), then for every k ∈ {0, ..., n},
  -- (fract (bCum F k) ≤ u₁ ↔ fract (bCum F k) ≤ u₂)!
  have hrank_eq : ∀ u₁ u₂ : ℝ, 0 ≤ u₁ → u₁ < 1 → 0 ≤ u₂ → u₂ < 1 →
      rank u₁ = rank u₂ → phasePrefix F n u₁ = phasePrefix F n u₂ := by
    intro u₁ u₂ hu₁0 hu₁1 hu₂0 hu₂1 hr
    have hcard : ((Finset.Icc 1 n).filter (fun k => Int.fract (bCum F k) ≤ u₁)).card =
        ((Finset.Icc 1 n).filter (fun k => Int.fract (bCum F k) ≤ u₂)).card := by
      simpa [rank] using congrArg Fin.val hr
    have hset_eq : (Finset.Icc 1 n).filter (fun k => Int.fract (bCum F k) ≤ u₁) =
        (Finset.Icc 1 n).filter (fun k => Int.fract (bCum F k) ≤ u₂) := by
      rcases le_total u₁ u₂ with hle | hle
      · refine Finset.eq_of_subset_of_card_le ?_ (le_of_eq hcard.symm)
        intro k hk; simp only [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, le_trans hk.2 hle⟩
      · refine (Finset.eq_of_subset_of_card_le ?_ (le_of_eq hcard)).symm
        intro k hk; simp only [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, le_trans hk.2 hle⟩
    have hiff : ∀ k, k ≤ n → (Int.fract (bCum F k) ≤ u₁ ↔ Int.fract (bCum F k) ≤ u₂) := by
      intro k hk
      cases k with
      | zero => simp [bCum, hu₁0, hu₂0]
      | succ m =>
        have hmem : m + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hk⟩
        have h1 := Finset.ext_iff.mp hset_eq (m + 1)
        simpa [Finset.mem_filter, hmem] using h1
    ext ⟨j, hj⟩
    simp only [phasePrefix, decide_eq_decide]
    rw [hmem_iff u₁ hu₁0 hu₁1 (j + 1) (by omega) (by omega),
      hmem_iff u₂ hu₂0 hu₂1 (j + 1) (by omega) (by omega)]
    have h1 := hiff j (by omega)
    have h2 := hiff (j + 1) (by omega)
    have h2_lt : u₁ < Int.fract (bCum F (j + 1)) ↔ u₂ < Int.fract (bCum F (j + 1)) := by
      rw [← not_le, ← not_le, h2]
    simp only [Nat.add_sub_cancel]
    split_ifs <;> tauto
  -- Pick one representative pattern per rank value in Fin (n + 1)
  let rep : Fin (n + 1) → Fin n → Bool := fun r =>
    if h : ∃ u : ℝ, 0 ≤ u ∧ u < 1 ∧ rank u = r then
      phasePrefix F n (Classical.choose h)
    else fun _ => false
  refine ⟨Finset.univ.image rep, le_trans Finset.card_image_le (by simp), fun u hu0 hu1 => ?_⟩
  refine Finset.mem_image.mpr ⟨rank u, Finset.mem_univ _, ?_⟩
  unfold rep
  have hex : ∃ v : ℝ, 0 ≤ v ∧ v < 1 ∧ rank v = rank u := ⟨u, hu0, hu1, rfl⟩
  rw [dif_pos hex]
  obtain ⟨hv0, hv1, hrv⟩ := Classical.choose_spec hex
  exact hrank_eq _ u hv0 hv1 hu0 hu1 hrv

/-! ### 3. Theorem 1(1) & (3): Fixed-Output Unique Optimality and Capacity Flow Uniqueness -/

/-- Censored flow obtained from a `DAGFlow q` by collapsing all edges `(i, k)` with `i ≤ n < k`
into `(i, n + 1)`. -/
def DAGFlow.censor {q : ℝ} (F : DAGFlow q) (n : ℕ) : CensoredFlow q n where
  pi i j :=
    if j ≤ n then F.pi i j
    else if j = n + 1 ∧ i ≤ n then F.rho i - ∑ m ∈ Finset.range (n + 1), F.pi i m
    else 0
  rho i := if i ≤ n then F.rho i else if i = n + 1 then 1 else 0
  nonneg := fun i j => by
    split_ifs with h1 h2
    · exact F.nonneg i j
    · have hle : ∑ m ∈ Finset.range (n + 1), F.pi i m ≤ F.rho i := by
        rw [← (F.out_sum i).tsum_eq]
        exact (F.out_sum i).summable.sum_le_tsum _ (fun m _ => F.nonneg i m)
      linarith
    · exact le_rfl
  upper := fun i j hij => by
    split_ifs with h1 h2
    · exact F.upper i j hij
    · omega
    · rfl
  bound := fun i j hgt => by
    have h1 : ¬ j ≤ n := by omega
    have h2 : ¬ (j = n + 1 ∧ i ≤ n) := by omega
    simp [h1, h2]
  rho_zero := by simp [F.rho_zero]
  out_sum := fun i hi => by
    simp only [hi, ↓reduceIte]
    have hIcc : Finset.Icc (i + 1) (n + 1) = insert (n + 1) (Finset.Icc (i + 1) n) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp only [show ¬ n + 1 ≤ n by omega, ↓reduceIte, hi, and_self]
    have h1 : ∑ j ∈ Finset.Icc (i + 1) n,
        (if j ≤ n then F.pi i j
          else if j = n + 1 ∧ True then F.rho i - ∑ m ∈ Finset.range (n + 1), F.pi i m else 0) =
        ∑ j ∈ Finset.range (n + 1), F.pi i j := by
      have hsub : ∑ j ∈ Finset.Icc (i + 1) n, F.pi i j = ∑ j ∈ Finset.range (n + 1), F.pi i j := by
        rw [← Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ n + 1 by omega)]
        have hz : ∑ j ∈ Finset.range (i + 1), F.pi i j = 0 :=
          Finset.sum_eq_zero (fun j hj => F.upper i j (by have := Finset.mem_range.mp hj; omega))
        rw [hz, zero_add]
        exact Finset.sum_congr (by ext r; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega) (fun _ _ => rfl)
      rw [← hsub]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
      simp only [hjn, ↓reduceIte]
    rw [h1]; ring
  in_sum := fun j hj1 hjn => by
    by_cases hle : j ≤ n
    · simp only [hle, ↓reduceIte]
      exact F.in_sum j hj1
    · have hjeq : j = n + 1 := by omega
      subst hjeq
      simp only [show ¬ n + 1 ≤ n by omega, ↓reduceIte, true_and]
      have h1 : ∑ i ∈ Finset.range (n + 1),
          (if i ≤ n then F.rho i - ∑ m ∈ Finset.range (n + 1), F.pi i m else 0) =
          ∑ i ∈ Finset.range (n + 1), (F.rho i - ∑ m ∈ Finset.range (n + 1), F.pi i m) := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        simp [show i ≤ n by have := Finset.mem_range.mp hi; omega]
      rw [h1]
      -- Same cut identity as in DAGFlow.rho_le_one: ∑_{i ≤ n} (ρ_i - ∑_{m ≤ n} π_{im}) = 1!
      clear hj1 hjn hle h1
      induction n with
      | zero => simp [F.rho_zero, F.upper 0 0 le_rfl]
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hsplit : ∑ i ∈ Finset.range (m + 1),
              (F.rho i - ∑ r ∈ Finset.range (m + 2), F.pi i r) =
            (∑ i ∈ Finset.range (m + 1), (F.rho i - ∑ r ∈ Finset.range (m + 1), F.pi i r)) -
            ∑ i ∈ Finset.range (m + 1), F.pi i (m + 1) := by
          have hsub : ∀ i ∈ Finset.range (m + 1),
              F.rho i - ∑ r ∈ Finset.range (m + 2), F.pi i r =
              (F.rho i - ∑ r ∈ Finset.range (m + 1), F.pi i r) - F.pi i (m + 1) := by
            intro i _; rw [Finset.sum_range_succ]; ring
          rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib]
        rw [hsplit, ih, F.in_sum (m + 1) (by omega)]
        have hz : ∑ r ∈ Finset.range (m + 2), F.pi (m + 1) r = 0 :=
          Finset.sum_eq_zero (fun r hr => F.upper (m + 1) r (by have := Finset.mem_range.mp hr; omega))
        linarith

/-- **Theorem 1(3): At capacity, the optimal consecutive-edge flow `π* = π^EF(p*)` is unique
and satisfies non-crossing monotonicity.**
(Follows directly from Lemma 1(3) crossing margin + `nonCrossing_unique_eq_efFlow`!) -/
theorem theorem1_capacity_flow_unique {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (pstar : DistN) (hp_feas : pstar.Feasible q) (V z : ℕ → ℝ)
    (hslack : ∀ a b, a < b → 0 ≤ edgeSlack q V z a b)
    (htight : ∀ i, 1 ≤ i → ∃ l, i < l ∧ edgeSlack q V z i l = 0)
    (F : DAGFlow q) (hout : ∀ j, F.outP j = pstar.p j)
    (hopt_slack : ∀ i j, i < j → 0 < F.pi i j → edgeSlack q V z i j = 0) :
    F.NonCrossing ∧ ∀ i j, F.pi i j = (efFlow hq0 hq1 pstar hp_feas).pi i j := by
  have hnc : F.NonCrossing := by
    intro i h j k hih hhj hjk
    by_contra hboth
    push_neg at hboth
    have hik_pos : 0 < F.pi i k := lt_of_le_of_ne (F.nonneg i k) (Ne.symm hboth.1)
    have hhj_pos : 0 < F.pi h j := lt_of_le_of_ne (F.nonneg h j) (Ne.symm hboth.2)
    have hs1 : edgeSlack q V z i k = 0 := hopt_slack i k (by omega) hik_pos
    have hs2 : edgeSlack q V z h j = 0 := hopt_slack h j hhj hhj_pos
    have hjump := lemma1_secant_jump hq0 hq1 V z hslack htight hhj hjk
    have hmarg := lemma1_crossing_margin hq0 hq1 V z hslack hih hhj hjk hjump
    rw [hs1, hs2, max_self] at hmarg
    linarith [tauMargin_pos hq0 hq1 j]
  exact ⟨hnc, nonCrossing_unique_eq_efFlow hq0 hq1 pstar hp_feas F hout hnc⟩

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

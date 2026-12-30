import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for the Unit-Battery Binary Energy-Harvesting Timing Channel

This file defines the mathematical objects of the paper:
- Channel parameters `r q = 1 - q`, `a q = -Real.log (1 - q)`, geometric grid `xGrid q i = r^i`,
  and edge weights `edgeWeight q i j = r^i - r^j`.
- Entropy functionals (`negMulLog`, `binEnt`, `shannonEnt`, `klDiv`, `bregman`, `minEnt`).
- Probability distributions on `ℕ≥1` (`DistN`), survival functions, means, and feasibility.
- Infinite attempt schedules (`InfSchedule`) and unit DAG flows (`DAGFlow`) on `ℤ≥0`.
- Discrete and general causal timing strategies, discrete schedule mixtures, and timing capacity
  `capNats q` / `capBits q`.
- Bellman potential `bellmanV`, continuation branches `branchF`, edge slack `edgeSlack`,
  secant slopes `secantSlope`, crossing margin `tauMargin`, and clipped-availability program `PsiN`.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter Classical

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- Finite-sum Tendsto helper (avoids Mathlib v4.36 name drift). -/
lemma tendsto_finset_sum {α ι : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  induction s using Finset.cons_induction with
  | empty => simp [tendsto_const_nhds]
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    exact (h i (Finset.mem_cons_self i s)).add (ih (fun j hj => h j (Finset.mem_cons_of_mem hj)))

/-! ### 1. Basic Channel Parameters and Entropy Primitives -/

/-- No-arrival probability `r = 1 - q`. -/
def rParam (q : ℝ) : ℝ := 1 - q

/-- Exponential decay rate `a = -ln(1 - q)`. -/
def aParam (q : ℝ) : ℝ := -Real.log (1 - q)

/-- Decreasing geometric grid `x_i = (1 - q)^i`. -/
def xGrid (q : ℝ) (i : ℕ) : ℝ := (1 - q) ^ i

/-- Consecutive-edge weight `w_{ij} = x_i - x_j = (1 - q)^i - (1 - q)^j`. -/
def edgeWeight (q : ℝ) (i j : ℕ) : ℝ := xGrid q i - xGrid q j

/-- `-u ln u` with the convention `0 ln 0 = 0` (automatic from `Real.log 0 = 0`). -/
def negMulLog (u : ℝ) : ℝ := -(u * Real.log u)

/-- Binary entropy in nats: `h(u) = -u ln u - (1 - u) ln(1 - u)`. -/
def binEnt (u : ℝ) : ℝ := negMulLog u + negMulLog (1 - u)

/-- Geometric availability PMF on `ℕ≥1` (with mass `0` at `0`): `P(G = t) = q (1 - q)^(t - 1)`. -/
def geomPMF (q : ℝ) (t : ℕ) : ℝ := if t = 0 then 0 else q * (1 - q) ^ (t - 1)

/-- Geometric entropy `H(G) = h(1 - q) / q` in nats. -/
def geomEnt (q : ℝ) : ℝ := binEnt (1 - q) / q

/-- Nonnegative Bregman divergence summand `u ln(u/v) - u + v` (with `0 ln 0 = 0`). -/
def bregman (u v : ℝ) : ℝ := (if u = 0 then 0 else u * Real.log (u / v)) - u + v

/-! ### 2. Basic Properties of Parameters and Entropy Primitives -/

lemma rParam_pos {q : ℝ} (hq1 : q < 1) : 0 < rParam q := by
  unfold rParam; linarith

lemma rParam_lt_one {q : ℝ} (hq0 : 0 < q) : rParam q < 1 := by
  unfold rParam; linarith

lemma aParam_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < aParam q := by
  unfold aParam
  have h1 : 0 < 1 - q := by linarith
  have h2 : 1 - q < 1 := by linarith
  linarith [Real.log_neg h1 h2]

lemma xGrid_pos {q : ℝ} (hq1 : q < 1) (i : ℕ) : 0 < xGrid q i :=
  pow_pos (by linarith) i

lemma xGrid_le_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (i : ℕ) : xGrid q i ≤ 1 :=
  pow_le_one₀ (by linarith) (by linarith)

lemma xGrid_strictAnti {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : StrictAnti (xGrid q) := by
  intro i j hij
  exact pow_lt_pow_right_of_lt_one₀ (by linarith) (by linarith) hij

lemma edgeWeight_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {i j : ℕ} (hij : i < j) :
    0 < edgeWeight q i j := by
  unfold edgeWeight
  linarith [xGrid_strictAnti hq0 hq1 hij]

lemma edgeWeight_le_xGrid {q : ℝ} (hq1 : q < 1) (i j : ℕ) :
    edgeWeight q i j ≤ xGrid q i := by
  unfold edgeWeight
  linarith [xGrid_pos hq1 j]

lemma edgeWeight_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {i j : ℕ} (_hij : i < j) :
    edgeWeight q i j < 1 := by
  unfold edgeWeight
  have h1 : xGrid q i ≤ 1 := xGrid_le_one hq0 hq1 i
  have h2 : 0 < xGrid q j := xGrid_pos hq1 j
  linarith

lemma negMulLog_zero : negMulLog 0 = 0 := by simp [negMulLog]

lemma negMulLog_one : negMulLog 1 = 0 := by simp [negMulLog]

lemma negMulLog_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ negMulLog u := by
  unfold negMulLog
  rcases hu0.eq_or_lt with rfl | hpos
  · simp
  · have hlog : Real.log u ≤ 0 := Real.log_nonpos hu0 hu1
    nlinarith

lemma binEnt_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ binEnt u := by
  unfold binEnt
  exact add_nonneg (negMulLog_nonneg hu0 hu1) (negMulLog_nonneg (by linarith) (by linarith))

lemma binEnt_symm (u : ℝ) : binEnt (1 - u) = binEnt u := by
  unfold binEnt
  ring_nf

lemma bregman_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) : 0 ≤ bregman u v := by
  unfold bregman
  by_cases h0 : u = 0
  · subst h0; simp; linarith
  · have hupos : 0 < u := lt_of_le_of_ne hu (Ne.symm h0)
    simp only [h0, ↓reduceIte]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hv hupos)
    have h1 : Real.log (v / u) = -Real.log (u / v) := by
      rw [Real.log_div hv.ne' hupos.ne', Real.log_div hupos.ne' hv.ne']; ring
    rw [h1] at hlog
    have h2 : u * (-Real.log (u / v)) ≤ u * (v / u - 1) :=
      mul_le_mul_of_nonneg_left hlog hu
    have h3 : u * (v / u - 1) = v - u := by field_simp [hupos.ne']
    linarith

lemma bregman_eq_zero_iff {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    bregman u v = 0 ↔ u = v := by
  constructor
  · intro h
    by_contra hne
    unfold bregman at h
    by_cases h0 : u = 0
    · subst h0; simp at h; linarith
    · have hupos : 0 < u := lt_of_le_of_ne hu (Ne.symm h0)
      simp only [h0, ↓reduceIte] at h
      have hne' : v / u ≠ 1 := by
        intro heq
        apply hne
        have := (div_eq_one_iff_eq hupos.ne').mp heq
        exact this.symm
      have hlog := Real.log_lt_sub_one_of_pos (div_pos hv hupos) hne'
      have h1 : Real.log (v / u) = -Real.log (u / v) := by
        rw [Real.log_div hv.ne' hupos.ne', Real.log_div hupos.ne' hv.ne']; ring
      rw [h1] at hlog
      have h2 : u * (-Real.log (u / v)) < u * (v / u - 1) :=
        mul_lt_mul_of_pos_left hlog hupos
      have h3 : u * (v / u - 1) = v - u := by field_simp [hupos.ne']
      linarith
  · intro h; subst h
    unfold bregman
    have hne : u ≠ 0 := hv.ne'
    simp [hne]

/-! ### 3. Distributions on `ℕ≥1` -/

/-- A probability distribution on `ℕ≥1`, represented as `p : ℕ → ℝ` with `p 0 = 0`. -/
structure DistN where
  p : ℕ → ℝ
  zero_eq : p 0 = 0
  nonneg : ∀ t, 0 ≤ p t
  hasSum_one : HasSum p 1

namespace DistN

lemma le_one (d : DistN) (t : ℕ) : d.p t ≤ 1 := by
  have hle : d.p t ≤ ∑' k, d.p k :=
    d.hasSum_one.summable.le_tsum t (fun k _ => d.nonneg k)
  rwa [d.hasSum_one.tsum_eq] at hle

/-- Survival function `S_t = ∑_{j > t} p_j`. -/
def surv (d : DistN) (t : ℕ) : ℝ := ∑' j, if t < j then d.p j else 0

/-- Tail probability `P_t = ∑_{j ≥ t} p_j`. -/
def tailP (d : DistN) (t : ℕ) : ℝ := ∑' j, if t ≤ j then d.p j else 0

/-- Mean `E[T] = ∑_{t ≥ 1} t p_t`. -/
def mean (d : DistN) : ℝ := ∑' t : ℕ, (t : ℝ) * d.p t

/-- Finite mean predicate. -/
def FiniteMean (d : DistN) : Prop := Summable (fun t : ℕ => (t : ℝ) * d.p t)

/-- Shannon entropy `H(p) = ∑_{t ≥ 1} -p_t ln p_t`. -/
def entropy (d : DistN) : ℝ := ∑' t : ℕ, negMulLog (d.p t)

/-- KL divergence `D(v ‖ p) = ∑_{t ≥ 1} bregman(v_t, p_t)` (equals `∑ v_t ln(v_t/p_t)` when summable). -/
def klDiv (v d : DistN) : ℝ := ∑' t : ℕ, bregman (v.p t) (d.p t)

/-- Feasibility `S_t ≥ r^t` for all `t ≥ 0`. -/
def Feasible (q : ℝ) (d : DistN) : Prop := ∀ t : ℕ, xGrid q t ≤ d.surv t

/-- Full support `p_t > 0` for all `t ≥ 1`. -/
def FullSupport (d : DistN) : Prop := ∀ t : ℕ, 1 ≤ t → 0 < d.p t

lemma surv_zero (d : DistN) : d.surv 0 = 1 := by
  unfold surv
  have hfun : (fun j => if 0 < j then d.p j else 0) = d.p := by
    ext j
    cases j with
    | zero => simp [d.zero_eq]
    | succ k => simp
  rw [hfun, d.hasSum_one.tsum_eq]

lemma surv_nonneg (d : DistN) (t : ℕ) : 0 ≤ d.surv t :=
  tsum_nonneg (fun j => by split_ifs; exacts [d.nonneg j, le_rfl])

lemma surv_sub_succ (d : DistN) (t : ℕ) : d.surv t - d.surv (t + 1) = d.p (t + 1) := by
  unfold surv
  have hs1 : Summable (fun j => if t < j then d.p j else 0) :=
    d.hasSum_one.summable.of_nonneg_of_le (fun j => by split_ifs; exacts [d.nonneg j, le_rfl])
      (fun j => by split_ifs; exacts [le_rfl, d.nonneg j])
  have hs2 : Summable (fun j => if t + 1 < j then d.p j else 0) :=
    d.hasSum_one.summable.of_nonneg_of_le (fun j => by split_ifs; exacts [d.nonneg j, le_rfl])
      (fun j => by split_ifs; exacts [le_rfl, d.nonneg j])
  rw [← hs1.tsum_sub hs2]
  have hsingle : (fun j => (if t < j then d.p j else 0) - (if t + 1 < j then d.p j else 0)) =
      fun j => if j = t + 1 then d.p (t + 1) else 0 := by
    ext j
    by_cases hj : j = t + 1
    · subst hj; simp
    · by_cases h1 : t < j
      · have h2 : t + 1 < j := by omega
        simp [h1, h2, hj]
      · have h2 : ¬ (t + 1 < j) := by omega
        simp [h1, h2, hj]
  rw [hsingle, tsum_ite_eq]

lemma surv_eq_one_sub_sum (d : DistN) (t : ℕ) :
    d.surv t = 1 - ∑ j ∈ Finset.range (t + 1), d.p j := by
  induction t with
  | zero => simp [d.surv_zero, d.zero_eq]
  | succ k ih =>
    have hsub := d.surv_sub_succ k
    rw [Finset.sum_range_succ]
    linarith

lemma tailP_succ_eq_surv (d : DistN) (t : ℕ) : d.tailP (t + 1) = d.surv t := by
  simp only [tailP, surv, Nat.succ_le_iff]

lemma surv_tendsto_zero (d : DistN) : Tendsto d.surv atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => ∑ j ∈ Finset.range (t + 1), d.p j) atTop (𝓝 1) := by
    have ht := d.hasSum_one.tendsto_sum_nat
    exact ht.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun t => 1 - ∑ j ∈ Finset.range (t + 1), d.p j) atTop (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub h1
  simpa [sub_self, ← d.surv_eq_one_sub_sum] using h2

lemma mean_ge_one (d : DistN) (hm : d.FiniteMean) : 1 ≤ d.mean := by
  unfold mean
  have hle : ∀ t : ℕ, d.p t ≤ (t : ℝ) * d.p t := by
    intro t
    cases t with
    | zero => simp [d.zero_eq]
    | succ k =>
      have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
      nlinarith [d.nonneg (k + 1)]
  calc (1 : ℝ) = ∑' t, d.p t := d.hasSum_one.tsum_eq.symm
    _ ≤ ∑' t : ℕ, (t : ℝ) * d.p t := d.hasSum_one.summable.tsum_le_tsum hle hm

end DistN

/-! ### 4. Infinite Attempt Schedules and Unit DAG Flows -/

/-- An infinite attempt schedule `0 = s_0 < s_1 < s_2 < ...`. -/
structure InfSchedule where
  s : ℕ → ℕ
  zero_eq : s 0 = 0
  strictMono : StrictMono s

namespace InfSchedule

lemma pos_of_pos (S : InfSchedule) {k : ℕ} (hk : 1 ≤ k) : 1 ≤ S.s k := by
  have h := S.strictMono (show 0 < k by omega)
  rw [S.zero_eq] at h
  omega

lemma ge_index (S : InfSchedule) (k : ℕ) : k ≤ S.s k := S.strictMono.id_le k

/-- Conditional output distribution `W_S` on `ℕ≥1`. -/
def outPMF (q : ℝ) (S : InfSchedule) (t : ℕ) : ℝ :=
  if h : ∃ k : ℕ, S.s (k + 1) = t then
    edgeWeight q (S.s (Classical.choose h)) t
  else 0

/-- Mean of `W_S`: `E[T_S(G)] = ∑_{k ≥ 0} s_{k+1} (x_{s_k} - x_{s_{k+1}})`. -/
def mean (q : ℝ) (S : InfSchedule) : ℝ :=
  ∑' k : ℕ, (S.s (k + 1) : ℝ) * edgeWeight q (S.s k) (S.s (k + 1))

/-- Finite mean predicate for an infinite schedule. -/
def FiniteMean (q : ℝ) (S : InfSchedule) : Prop :=
  Summable (fun k : ℕ => (S.s (k + 1) : ℝ) * edgeWeight q (S.s k) (S.s (k + 1)))

/-- Conditional entropy `H(W_S) = ∑_{k ≥ 0} -w_{s_k, s_{k+1}} ln w_{s_k, s_{k+1}}`. -/
def condEnt (q : ℝ) (S : InfSchedule) : ℝ :=
  ∑' k : ℕ, negMulLog (edgeWeight q (S.s k) (S.s (k + 1)))

end InfSchedule

/-- A unit DAG flow `(π_{ij})_{0 ≤ i < j}` on `ℤ≥0` with visit probabilities `ρ_i`. -/
structure DAGFlow (q : ℝ) where
  pi : ℕ → ℕ → ℝ
  rho : ℕ → ℝ
  nonneg : ∀ i j, 0 ≤ pi i j
  upper : ∀ i j, j ≤ i → pi i j = 0
  rho_zero : rho 0 = 1
  out_sum : ∀ i, HasSum (fun j => pi i j) (rho i)
  in_sum : ∀ j, 1 ≤ j → ∑ i ∈ Finset.range j, pi i j = rho j

namespace DAGFlow

variable {q : ℝ}

lemma rho_nonneg (F : DAGFlow q) (i : ℕ) : 0 ≤ F.rho i := by
  rw [← (F.out_sum i).tsum_eq]
  exact tsum_nonneg (F.nonneg i)

/-- Output probability at slot `j`: `p_j = ∑_{i < j} π_{ij} w_{ij}` (with `p_0 = 0`). -/
def outP (F : DAGFlow q) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, F.pi i j * edgeWeight q i j

lemma outP_zero (F : DAGFlow q) : F.outP 0 = 0 := by
  simp [outP]

lemma outP_nonneg (hq0 : 0 < q) (hq1 : q < 1) (F : DAGFlow q) (j : ℕ) : 0 ≤ F.outP j := by
  unfold outP
  refine Finset.sum_nonneg (fun i hi => ?_)
  have hij : i < j := Finset.mem_range.mp hi
  exact mul_nonneg (F.nonneg i j) (edgeWeight_pos hq0 hq1 hij).le

/-- Mean of a DAG flow: `E[T] = ∑_{j ≥ 1} j p_j`. -/
def mean (F : DAGFlow q) : ℝ := ∑' j : ℕ, (j : ℝ) * F.outP j

/-- Finite mean predicate for a DAG flow. -/
def FiniteMean (F : DAGFlow q) : Prop := Summable (fun j : ℕ => (j : ℝ) * F.outP j)

/-- Conditional entropy `E[H(W)] = ∑_{j ≥ 1} ∑_{i < j} π_{ij} (-w_{ij} ln w_{ij})`. -/
def condEnt (F : DAGFlow q) : ℝ :=
  ∑' j : ℕ, ∑ i ∈ Finset.range j, F.pi i j * negMulLog (edgeWeight q i j)

/-- Marginal output entropy `H(p) = ∑_{j ≥ 1} -p_j ln p_j`. -/
def margEnt (F : DAGFlow q) : ℝ := ∑' j : ℕ, negMulLog (F.outP j)

/-- Mutual information `I(π) = H(p) - E[H(W)]`. -/
def mutualInfo (F : DAGFlow q) : ℝ := F.margEnt - F.condEnt

/-- Timing rate `R(π) = I(π) / E[T]`. -/
def rate (F : DAGFlow q) : ℝ := F.mutualInfo / F.mean

/-- Non-crossing property: no quadruple `0 ≤ i < h < j < k` with `π_{ik} > 0` and `π_{hj} > 0`. -/
def NonCrossing (F : DAGFlow q) : Prop :=
  ∀ i h j k : ℕ, i < h → h < j → j < k → F.pi i k = 0 ∨ F.pi h j = 0

end DAGFlow

/-! ### 5. Capacity and Bellman Potential Definitions -/

/-- Renewal timing capacity in nats per slot: `c(q) = sup_{π} I(π) / E[T]`. -/
def capNats (q : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ F : DAGFlow q, F.FiniteMean ∧ v = F.rate }

/-- Capacity in bits per slot: `C(q) = c(q) / ln 2`. -/
def capBits (q : ℝ) : ℝ := capNats q / Real.log 2

/-- Lagrangian objective `F(π) = I(π) - c(q) E[T]`. -/
def lagrangian (q : ℝ) (F : DAGFlow q) : ℝ := F.mutualInfo - capNats q * F.mean

/-- Shifted log-output potential `z_t = -ln p*_t - c t`. -/
def zPotential (c : ℝ) (p : ℕ → ℝ) (t : ℕ) : ℝ := -Real.log (p t) - c * (t : ℝ)

/-- Continuation branch function `F_j(x) = V_j + (x - x_j) (ln(x - x_j) + z_j)`. -/
def branchF (q : ℝ) (V z : ℕ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  V j + (x - xGrid q j) * (Real.log (x - xGrid q j) + z j)

/-- Edge slack `σ_{ij} = V_i - F_j(x_i)`. -/
def edgeSlack (q : ℝ) (V z : ℕ → ℝ) (i j : ℕ) : ℝ :=
  V i - branchF q V z j (xGrid q i)

/-- Secant slope `L_{ij} = (V_i - V_j) / (x_i - x_j)`. -/
def secantSlope (q : ℝ) (V : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (V i - V j) / edgeWeight q i j

/-- Shifted Bellman sequence `Φ_i = V_i - x_i ln x_i`. -/
def phiSeq (q : ℝ) (V : ℕ → ℝ) (i : ℕ) : ℝ :=
  V i - xGrid q i * Real.log (xGrid q i)

/-- Quantitative crossing-edge margin `τ_j = a q^2 x_j / (4 (1 + r))`. -/
def tauMargin (q : ℝ) (j : ℕ) : ℝ :=
  aParam q * q ^ 2 * xGrid q j / (4 * (1 + rParam q))

/-- Min-entropy exponent `s_*(q) = ln(q / (1 - e^{-c})) / ln(a / c)`. -/
def sStar (q : ℝ) : ℝ :=
  Real.log (q / (1 - Real.exp (-capNats q))) / Real.log (aParam q / capNats q)

/-- Clipped-channel exponential error bound `δ_N(q)`. -/
def deltaN (q : ℝ) (N : ℕ) : ℝ :=
  let eps := (1 - q) ^ (N + 1)
  (eps / (1 - eps)) * (Real.log 2 + q * (1 - Real.log eps + Real.log (1 / q)))

/-! ### 6. Discrete Strategies and Discrete Schedule Mixtures -/

/-- A countable-alphabet discrete causal timing strategy `(U, f)` with `T = f(U, G) ≥ G`. -/
structure DiscreteStrategy (q : ℝ) where
  prob : ℕ → ℝ
  prob_nonneg : ∀ u, 0 ≤ prob u
  prob_hasSum : HasSum prob 1
  wait : ℕ → ℕ → ℕ
  wait_ge : ∀ u g, 1 ≤ g → g ≤ wait u g
  /-- Conditional output distribution `w(t | u) = P(f(u, G) = t)`. -/
  condOut : ℕ → ℕ → ℝ
  condOut_def : ∀ u t, condOut u t = ∑' g : ℕ, if wait u g = t then geomPMF q g else 0
  /-- Finite overall mean `E[T] < ∞`. -/
  finiteMean : Summable (fun t : ℕ => (t : ℝ) * (∑' u : ℕ, prob u * condOut u t))

namespace DiscreteStrategy

variable {q : ℝ}

/-- Marginal output distribution `p_t = ∑_u P(U = u) w(t | u)`. -/
def outP (D : DiscreteStrategy q) (t : ℕ) : ℝ := ∑' u : ℕ, D.prob u * D.condOut u t

/-- Mean output time `E[T]`. -/
def meanT (D : DiscreteStrategy q) : ℝ := ∑' t : ℕ, (t : ℝ) * D.outP t

/-- Mutual information `I(U; T) = H(T) - ∑_u P(U = u) H(T | U = u)`. -/
def mutualInfo (D : DiscreteStrategy q) : ℝ :=
  (∑' t : ℕ, negMulLog (D.outP t)) -
  (∑' u : ℕ, D.prob u * (∑' t : ℕ, negMulLog (D.condOut u t)))

/-- Timing rate `I(U; T) / E[T]`. -/
def rate (D : DiscreteStrategy q) : ℝ := D.mutualInfo / D.meanT

/-- Maximum atom mass `sup_u P(U = u)`. -/
def maxAtom (D : DiscreteStrategy q) : ℝ := ⨆ u : ℕ, D.prob u

/-- Min-entropy `H_∞(U) = -ln sup_u P(U = u)`. -/
def minEnt (D : DiscreteStrategy q) : ℝ := -Real.log D.maxAtom

/-- Auxiliary Shannon entropy `H(U) = ∑_u -P(U = u) ln P(U = u)`. -/
def auxEnt (D : DiscreteStrategy q) : ℝ := ∑' u : ℕ, negMulLog (D.prob u)

/-- Finite support size predicate `|supp(U)| ≤ m`. -/
def SupportLe (D : DiscreteStrategy q) (m : ℕ) : Prop :=
  ∃ S : Finset ℕ, S.card ≤ m ∧ ∀ u, u ∉ S → D.prob u = 0

end DiscreteStrategy

/-- A discrete mixture of infinite schedules `ν = ∑_u α_u δ_{S_u}`. -/
structure DiscreteScheduleMix (q : ℝ) where
  prob : ℕ → ℝ
  prob_nonneg : ∀ u, 0 ≤ prob u
  prob_hasSum : HasSum prob 1
  sched : ℕ → InfSchedule
  /-- Induced DAG flow. -/
  flow : DAGFlow q
  /-- Each edge probability is the `ν`-mass of schedules traversing `(i, j)` consecutively. -/
  flow_eq : ∀ i j, i < j →
    flow.pi i j = ∑' u : ℕ, if ∃ k : ℕ, (sched u).s k = i ∧ (sched u).s (k + 1) = j
      then prob u else 0
  finiteMean : flow.FiniteMean

namespace DiscreteScheduleMix

variable {q : ℝ}

/-- Maximum atom mass `sup_S ν({S})`. -/
def maxAtom (M : DiscreteScheduleMix q) : ℝ :=
  ⨆ S : InfSchedule, ∑' u : ℕ, if M.sched u = S then M.prob u else 0

/-- Support size bound `|supp(ν)| ≤ m`. -/
def SupportLe (M : DiscreteScheduleMix q) (m : ℕ) : Prop :=
  ∃ T : Finset ℕ, T.card ≤ m ∧ ∀ u, u ∉ T → M.prob u = 0

end DiscreteScheduleMix

/-- Finite-alphabet capacity `c_m(q)` restricted to discrete strategies with `|supp(U)| ≤ m`. -/
def capFinite (q : ℝ) (m : ℕ) : ℝ :=
  sSup { v : ℝ | ∃ D : DiscreteStrategy q, D.SupportLe m ∧ v = D.rate }

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

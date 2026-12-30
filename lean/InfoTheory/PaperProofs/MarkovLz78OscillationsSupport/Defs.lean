import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Algebra.Order.Archimedean.Submonoid
import Mathlib.Topology.Algebra.Monoid

/-!
# Positive Markov Sources, Stationary Distribution, Fundamental Column, and Cycle-Cost Dichotomy

Core definitions and elementary structural results for Section II of
*Oscillations in LZ78 Redundancy for Markov Sources*:
- Strictly positive finite-state stochastic matrices `PosMarkov s` (`s ≥ 2`).
- Minimum/maximum entries `eps`, `pMax`, transition costs `a_{ij} = -log p_{ij}`,
  row entropies `h_i`, and total-variation contraction of `v ↦ v P` with factor `1 - s ε`.
- Existence and uniqueness of the stationary distribution `π` (with `π_j ≥ ε > 0`) and
  entropy rate `h > 0`.
- Existence and uniqueness of the fundamental column `b` satisfying
  `(I - P) b = (1 - h_i / h)` and `π · b = 0`, constructed via the geometrically convergent
  Neumann series `∑' n, P^n r`.
- Cycle-cost subgroup `cycleCostGroup P ≤ ℝ`, the nonlattice/lattice dichotomy, and
  modulo-`d` potentials `c_i` satisfying `a_{ij} ≡ c_j - c_i (mod d)`.
- Ideal factorial LZ78 phrase cost `L_78(m) = log₂(m!) + m log₂ s` and logarithmic scale
  `y_n = log(n h / log n)`.
-/

noncomputable section

open Finset Filter Topology
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-! ### 1. Strictly Positive Stochastic Matrices -/

/-- A strictly positive `s × s` stochastic matrix with alphabet size `s ≥ 2`. -/
structure PosMarkov (s : ℕ) where
  P : Fin s → Fin s → ℝ
  hs : 2 ≤ s
  pos : ∀ i j, 0 < P i j
  row_sum : ∀ i, ∑ j, P i j = 1

namespace PosMarkov

variable {s : ℕ} (M : PosMarkov s)

lemma s_pos (M : PosMarkov s) : 0 < s := lt_of_lt_of_le (by norm_num) M.hs

lemma univ_nonempty (M : PosMarkov s) : (Finset.univ : Finset (Fin s)).Nonempty :=
  ⟨⟨0, M.s_pos⟩, Finset.mem_univ _⟩

lemma univ_prod_nonempty (M : PosMarkov s) : (Finset.univ : Finset (Fin s × Fin s)).Nonempty :=
  ⟨(⟨0, M.s_pos⟩, ⟨0, M.s_pos⟩), Finset.mem_univ _⟩

lemma tendsto_sum_finset {ι α : Type*} {l : Filter α} {t : Finset ι}
    {f : ι → α → ℝ} {a : ι → ℝ} (h : ∀ i ∈ t, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ t, f i x) l (𝓝 (∑ i ∈ t, a i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma P_lt_one (i j : Fin s) : M.P i j < 1 := by
  have hs := M.hs
  have h1 : ∑ k, M.P i k = 1 := M.row_sum i
  have hne : ∃ k : Fin s, k ≠ j := by
    by_cases hj : j.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    · exact ⟨⟨0, M.s_pos⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
  obtain ⟨k, hkj⟩ := hne
  have hpair : M.P i j + M.P i k ≤ ∑ l, M.P i l := by
    have hsub : ({j, k} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => le_of_lt (M.pos i l))
    rwa [Finset.sum_pair hkj.symm] at hle
  linarith [M.pos i k]

/-- Minimum transition probability `ε = min_{i,j} p_{ij} > 0`. -/
def eps : ℝ :=
  (Finset.univ : Finset (Fin s × Fin s)).inf' M.univ_prod_nonempty (fun ij => M.P ij.1 ij.2)

/-- Maximum transition probability `p_* = max_{i,j} p_{ij} < 1`. -/
def pMax : ℝ :=
  (Finset.univ : Finset (Fin s × Fin s)).sup' M.univ_prod_nonempty (fun ij => M.P ij.1 ij.2)

lemma eps_le (i j : Fin s) : M.eps ≤ M.P i j :=
  Finset.inf'_le (f := fun ij : Fin s × Fin s => M.P ij.1 ij.2) (Finset.mem_univ (i, j))

lemma eps_pos : 0 < M.eps := by
  rw [eps, Finset.lt_inf'_iff]
  intro ij _
  exact M.pos ij.1 ij.2

lemma le_pMax (i j : Fin s) : M.P i j ≤ M.pMax :=
  Finset.le_sup' (f := fun ij : Fin s × Fin s => M.P ij.1 ij.2) (Finset.mem_univ (i, j))

lemma pMax_pos : 0 < M.pMax :=
  lt_of_lt_of_le (M.pos ⟨0, M.s_pos⟩ ⟨0, M.s_pos⟩) (M.le_pMax _ _)

lemma pMax_lt_one : M.pMax < 1 := by
  rw [pMax, Finset.sup'_lt_iff]
  intro ij _
  exact M.P_lt_one ij.1 ij.2

lemma s_mul_eps_le_one : (s : ℝ) * M.eps ≤ 1 := by
  have h0 : Fin s := ⟨0, M.s_pos⟩
  have hle : ∑ _j : Fin s, M.eps ≤ ∑ j : Fin s, M.P h0 j :=
    Finset.sum_le_sum fun j _ => M.eps_le h0 j
  simpa [M.row_sum h0] using hle

lemma contractionFactor_nonneg : 0 ≤ 1 - (s : ℝ) * M.eps := by
  linarith [M.s_mul_eps_le_one]

lemma contractionFactor_lt_one : 1 - (s : ℝ) * M.eps < 1 := by
  have hs : (0 : ℝ) < (s : ℝ) := by exact_mod_cast M.s_pos
  nlinarith [M.eps_pos]

/-- Transition cost `a_{ij} = -log p_{ij} > 0`. -/
def cost (i j : Fin s) : ℝ := -Real.log (M.P i j)

lemma cost_pos (i j : Fin s) : 0 < M.cost i j := by
  unfold cost
  linarith [Real.log_neg (M.pos i j) (M.P_lt_one i j)]

/-- Row entropy `h_i = ∑_j p_{ij} a_{ij} > 0`. -/
def rowEntropy (i : Fin s) : ℝ := ∑ j, M.P i j * M.cost i j

lemma rowEntropy_pos (i : Fin s) : 0 < M.rowEntropy i := by
  unfold rowEntropy
  exact Finset.sum_pos (fun j _ => mul_pos (M.pos i j) (M.cost_pos i j)) M.univ_nonempty

/-! ### 2. Probability Simplex, Total-Variation Contraction, and Stationary Distribution -/

/-- Probability row vector on `Fin s`. -/
def IsProbVec (v : Fin s → ℝ) : Prop :=
  (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1

/-- Left multiplication of a row vector by `P`: `(v P)_j = ∑_i v_i p_{ij}`. -/
def vecMul (v : Fin s → ℝ) : Fin s → ℝ :=
  fun j => ∑ i, v i * M.P i j

/-- Right multiplication of a column vector by `P`: `(P x)_i = ∑_j p_{ij} x_j`. -/
def mulVec (x : Fin s → ℝ) : Fin s → ℝ :=
  fun i => ∑ j, M.P i j * x j

/-- `ℓ¹` distance between vectors on `Fin s`. -/
def l1Dist (u v : Fin s → ℝ) : ℝ := ∑ i, |u i - v i|

lemma l1Dist_nonneg (u v : Fin s → ℝ) : 0 ≤ l1Dist u v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma l1Dist_eq_zero {u v : Fin s → ℝ} : l1Dist u v = 0 ↔ u = v := by
  constructor
  · intro h
    ext i
    have hi : |u i - v i| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (u j - v j))).mp h i
        (Finset.mem_univ i)
    exact sub_eq_zero.mp (abs_eq_zero.mp hi)
  · rintro rfl; simp [l1Dist]

lemma vecMul_ge_eps {v : Fin s → ℝ} (hv : IsProbVec v) (j : Fin s) :
    M.eps ≤ M.vecMul v j := by
  calc M.eps = (∑ i, v i) * M.eps := by rw [hv.2, one_mul]
    _ = ∑ i, v i * M.eps := Finset.sum_mul _ _ _
    _ ≤ ∑ i, v i * M.P i j := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (M.eps_le i j) (hv.1 i)

lemma isProbVec_vecMul {v : Fin s → ℝ} (hv : IsProbVec v) : IsProbVec (M.vecMul v) := by
  refine ⟨fun j => le_trans (le_of_lt M.eps_pos) (M.vecMul_ge_eps hv j), ?_⟩
  calc ∑ j, ∑ i, v i * M.P i j
      = ∑ i, ∑ j, v i * M.P i j := Finset.sum_comm
    _ = ∑ i, v i * ∑ j, M.P i j := Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ i, v i := by simp [M.row_sum]
    _ = 1 := hv.2

/-- Total-variation contraction of `v ↦ v P` with factor `1 - s ε`. -/
lemma l1Dist_vecMul_le {u v : Fin s → ℝ} (hu : ∑ i, u i = ∑ i, v i) :
    l1Dist (M.vecMul u) (M.vecMul v) ≤ (1 - (s : ℝ) * M.eps) * l1Dist u v := by
  have hzero : ∑ i, (u i - v i) = 0 := by rw [Finset.sum_sub_distrib, hu, sub_self]
  have hterm : ∀ j, M.vecMul u j - M.vecMul v j = ∑ i, (u i - v i) * (M.P i j - M.eps) := by
    intro j
    simp only [vecMul, ← Finset.sum_sub_distrib, ← sub_mul]
    have : ∑ i, (u i - v i) * (M.P i j - M.eps) =
        ∑ i, (u i - v i) * M.P i j - (∑ i, (u i - v i)) * M.eps := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hzero, zero_mul, sub_zero]
  calc l1Dist (M.vecMul u) (M.vecMul v)
      = ∑ j, |∑ i, (u i - v i) * (M.P i j - M.eps)| := by
        exact Finset.sum_congr rfl fun j _ => by rw [hterm j]
    _ ≤ ∑ j, ∑ i, |(u i - v i) * (M.P i j - M.eps)| :=
        Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, ∑ i, |u i - v i| * (M.P i j - M.eps) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (M.eps_le i j))]
    _ = ∑ i, ∑ j, |u i - v i| * (M.P i j - M.eps) := Finset.sum_comm
    _ = ∑ i, |u i - v i| * ∑ j, (M.P i j - M.eps) :=
        Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ i, |u i - v i| * (1 - (s : ℝ) * M.eps) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_sub_distrib, M.row_sum i, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    _ = (1 - (s : ℝ) * M.eps) * l1Dist u v := by
        rw [← Finset.sum_mul, mul_comm]; rfl

lemma l1Dist_iterate_vecMul_le {u v : Fin s → ℝ} (hu : IsProbVec u) (hv : IsProbVec v) (n : ℕ) :
    l1Dist (M.vecMul^[n] u) (M.vecMul^[n] v) ≤ (1 - (s : ℝ) * M.eps) ^ n * l1Dist u v := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hun : IsProbVec (M.vecMul^[n] u) := by
      clear ih; induction n with
      | zero => exact hu
      | succ k ihk => rw [Function.iterate_succ_apply']; exact M.isProbVec_vecMul ihk
    have hvn : IsProbVec (M.vecMul^[n] v) := by
      clear ih hun; induction n with
      | zero => exact hv
      | succ k ihk => rw [Function.iterate_succ_apply']; exact M.isProbVec_vecMul ihk
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
    calc l1Dist (M.vecMul (M.vecMul^[n] u)) (M.vecMul (M.vecMul^[n] v))
        ≤ (1 - (s : ℝ) * M.eps) * l1Dist (M.vecMul^[n] u) (M.vecMul^[n] v) :=
          M.l1Dist_vecMul_le (hun.2.trans hvn.2.symm)
      _ ≤ (1 - (s : ℝ) * M.eps) * ((1 - (s : ℝ) * M.eps) ^ n * l1Dist u v) :=
          mul_le_mul_of_nonneg_left ih M.contractionFactor_nonneg
      _ = _ := by ring

lemma l1Dist_le_two_of_isProbVec {u v : Fin s → ℝ} (hu : IsProbVec u) (hv : IsProbVec v) :
    l1Dist u v ≤ 2 := by
  calc ∑ i, |u i - v i|
      ≤ ∑ i, (|u i| + |v i|) := Finset.sum_le_sum fun i _ => abs_sub _ _
    _ = ∑ i, u i + ∑ i, v i := by
        rw [Finset.sum_add_distrib]
        congr 1 <;> exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (by first | exact hu.1 i | exact hv.1 i)
    _ = 2 := by rw [hu.2, hv.2]; norm_num

/-- Uniform probability row on `Fin s`. -/
def uniformVec : Fin s → ℝ := fun _ => (s : ℝ)⁻¹

lemma isProbVec_uniformVec (M : PosMarkov s) : IsProbVec (uniformVec (s := s)) := by
  have hs : (s : ℝ) ≠ 0 := by exact_mod_cast M.s_pos.ne'
  refine ⟨fun _ => inv_nonneg.mpr (by positivity), ?_⟩
  simp [uniformVec, Finset.sum_const, hs]

/-- Existence and uniqueness of the stationary distribution `π` via contraction iterates. -/
theorem existsUnique_stationary :
    ∃! π : Fin s → ℝ, IsProbVec π ∧ M.vecMul π = π := by
  let v0 : Fin s → ℝ := uniformVec
  have hv0 : IsProbVec v0 := M.isProbVec_uniformVec
  let seq : ℕ → (Fin s → ℝ) := fun n => M.vecMul^[n] v0
  have hseq_prob : ∀ n, IsProbVec (seq n) := by
    intro n; induction n with
    | zero => exact hv0
    | succ k ih => simpa [seq, Function.iterate_succ_apply'] using M.isProbVec_vecMul ih
  let r : ℝ := 1 - (s : ℝ) * M.eps
  have hr0 : 0 ≤ r := M.contractionFactor_nonneg
  have hr1 : r < 1 := M.contractionFactor_lt_one
  have hstep : ∀ n, l1Dist (seq n) (seq (n + 1)) ≤ 2 * r ^ n := by
    intro n
    have h1 := M.l1Dist_iterate_vecMul_le hv0 (M.isProbVec_vecMul hv0) n
    have h2 : M.vecMul^[n] (M.vecMul v0) = seq (n + 1) := by
      simp [seq, Function.iterate_succ_apply]
    rw [h2] at h1
    calc l1Dist (seq n) (seq (n + 1))
        ≤ r ^ n * l1Dist v0 (M.vecMul v0) := h1
      _ ≤ r ^ n * 2 := mul_le_mul_of_nonneg_left
          (l1Dist_le_two_of_isProbVec hv0 (M.isProbVec_vecMul hv0)) (pow_nonneg hr0 n)
      _ = 2 * r ^ n := mul_comm _ _
  have hcauchy_coord : ∀ i : Fin s, CauchySeq (fun n => seq n i) := by
    intro i
    refine cauchySeq_of_le_geometric r 2 hr1 fun n => ?_
    rw [Real.dist_eq]
    have hi : |seq n i - seq (n + 1) i| ≤ l1Dist (seq n) (seq (n + 1)) :=
      Finset.single_le_sum (f := fun j => |seq n j - seq (n + 1) j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    exact hi.trans (hstep n)
  choose π hπ using fun i => cauchySeq_tendsto_of_complete (hcauchy_coord i)
  have hπ_prob : IsProbVec π := by
    refine ⟨fun i => ge_of_tendsto (hπ i) (Eventually.of_forall fun n => (hseq_prob n).1 i), ?_⟩
    have hsum : Tendsto (fun n => ∑ i, seq n i) atTop (𝓝 (∑ i, π i)) :=
      tendsto_sum_finset fun i _ => hπ i
    have hconst : (fun n => ∑ i, seq n i) = fun _ => (1 : ℝ) := by
      ext n; exact (hseq_prob n).2
    rw [hconst] at hsum
    exact tendsto_nhds_unique hsum tendsto_const_nhds
  have hπ_fixed : M.vecMul π = π := by
    ext j
    have h1 : Tendsto (fun n => M.vecMul (seq n) j) atTop (𝓝 (M.vecMul π j)) := by
      unfold vecMul
      exact tendsto_sum_finset fun i _ => (hπ i).mul_const (M.P i j)
    have h2 : Tendsto (fun n => M.vecMul (seq n) j) atTop (𝓝 (π j)) := by
      have : (fun n => M.vecMul (seq n) j) = fun n => seq (n + 1) j := by
        ext n; simp [seq, Function.iterate_succ_apply']
      rw [this]
      exact (hπ j).comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h1 h2
  refine ⟨π, ⟨hπ_prob, hπ_fixed⟩, ?_⟩
  intro π' ⟨hπ'_prob, hπ'_fixed⟩
  have hle : l1Dist π' π ≤ r * l1Dist π' π := by
    calc l1Dist π' π = l1Dist (M.vecMul π') (M.vecMul π) := by rw [hπ'_fixed, hπ_fixed]
      _ ≤ r * l1Dist π' π := M.l1Dist_vecMul_le (hπ'_prob.2.trans hπ_prob.2.symm)
  have h0 : l1Dist π' π = 0 := by nlinarith [l1Dist_nonneg π' π]
  exact l1Dist_eq_zero.mp h0

/-- The unique stationary distribution `π` of `M`. -/
def pi : Fin s → ℝ := Classical.choose M.existsUnique_stationary

lemma pi_isProbVec : IsProbVec M.pi :=
  (Classical.choose_spec M.existsUnique_stationary).1.1

lemma pi_stationary : M.vecMul M.pi = M.pi :=
  (Classical.choose_spec M.existsUnique_stationary).1.2

lemma pi_unique {v : Fin s → ℝ} (hv : IsProbVec v) (hfix : M.vecMul v = v) : v = M.pi :=
  (Classical.choose_spec M.existsUnique_stationary).2 v ⟨hv, hfix⟩

lemma eps_le_pi (j : Fin s) : M.eps ≤ M.pi j := by
  rw [← M.pi_stationary]
  exact M.vecMul_ge_eps M.pi_isProbVec j

lemma pi_pos (j : Fin s) : 0 < M.pi j :=
  lt_of_lt_of_le M.eps_pos (M.eps_le_pi j)

/-- Entropy rate `h = ∑_i π_i h_i > 0` (in nats). -/
def entropyRate : ℝ := ∑ i, M.pi i * M.rowEntropy i

lemma entropyRate_pos : 0 < M.entropyRate :=
  Finset.sum_pos (fun i _ => mul_pos (M.pi_pos i) (M.rowEntropy_pos i)) M.univ_nonempty

/-! ### 3. Fundamental Column `b` Solving `(I - P) b = (1 - h_i / h)`, `π · b = 0` -/

lemma dot_vecMul_eq_dot_mulVec (v x : Fin s → ℝ) :
    ∑ j, M.vecMul v j * x j = ∑ i, v i * M.mulVec x i := by
  simp only [vecMul, mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma dot_iterate_vecMul_eq_dot_iterate_mulVec (v x : Fin s → ℝ) (n : ℕ) :
    ∑ j, (M.vecMul^[n] v) j * x j = ∑ i, v i * (M.mulVec^[n] x) i := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
    rw [ih (M.vecMul v), M.dot_vecMul_eq_dot_mulVec]

lemma pi_dot_mulVec (x : Fin s → ℝ) : ∑ i, M.pi i * M.mulVec x i = ∑ j, M.pi j * x j := by
  rw [← M.dot_vecMul_eq_dot_mulVec, M.pi_stationary]

lemma pi_dot_iterate_mulVec (x : Fin s → ℝ) (n : ℕ) :
    ∑ i, M.pi i * (M.mulVec^[n] x) i = ∑ j, M.pi j * x j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', M.pi_dot_mulVec, ih]

/-- For any column `x` with `π · x = 0`, `|(P^n x)_i| ≤ 2 (1 - s ε)^n max_j |x_j|`. -/
lemma abs_iterate_mulVec_le {x : Fin s → ℝ} (hx : ∑ j, M.pi j * x j = 0) (n : ℕ) (i : Fin s) :
    |(M.mulVec^[n] x) i| ≤
      2 * (1 - (s : ℝ) * M.eps) ^ n *
        ((Finset.univ : Finset (Fin s)).sup' M.univ_nonempty fun j => |x j|) := by
  let ei : Fin s → ℝ := fun k => if k = i then 1 else 0
  have hei : IsProbVec ei := by
    refine ⟨fun k => by dsimp [ei]; split_ifs <;> norm_num, by simp [ei]⟩
  have hval : (M.mulVec^[n] x) i = ∑ j, ((M.vecMul^[n] ei) j - M.pi j) * x j := by
    have h1 : ∑ j, (M.vecMul^[n] ei) j * x j = (M.mulVec^[n] x) i := by
      rw [M.dot_iterate_vecMul_eq_dot_iterate_mulVec]
      simp [ei]
    rw [← h1]
    simp only [sub_mul, Finset.sum_sub_distrib, hx, sub_zero]
  let B := (Finset.univ : Finset (Fin s)).sup' M.univ_nonempty fun j => |x j|
  have hB : ∀ j, |x j| ≤ B := fun j => Finset.le_sup' (fun k => |x k|) (Finset.mem_univ j)
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg (x ⟨0, M.s_pos⟩)) (hB ⟨0, M.s_pos⟩)
  have hpi_iter : ∀ k, M.vecMul^[k] M.pi = M.pi := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, M.pi_stationary]
  have hdist : l1Dist (M.vecMul^[n] ei) M.pi ≤ 2 * (1 - (s : ℝ) * M.eps) ^ n := by
    rw [← hpi_iter n]
    calc l1Dist (M.vecMul^[n] ei) (M.vecMul^[n] M.pi)
        ≤ (1 - (s : ℝ) * M.eps) ^ n * l1Dist ei M.pi :=
          M.l1Dist_iterate_vecMul_le hei M.pi_isProbVec n
      _ ≤ (1 - (s : ℝ) * M.eps) ^ n * 2 :=
          mul_le_mul_of_nonneg_left (l1Dist_le_two_of_isProbVec hei M.pi_isProbVec)
            (pow_nonneg M.contractionFactor_nonneg n)
      _ = 2 * (1 - (s : ℝ) * M.eps) ^ n := mul_comm _ _
  rw [hval]
  calc |∑ j, ((M.vecMul^[n] ei) j - M.pi j) * x j|
      ≤ ∑ j, |((M.vecMul^[n] ei) j - M.pi j) * x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |(M.vecMul^[n] ei) j - M.pi j| * |x j| :=
        Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ ≤ ∑ j, |(M.vecMul^[n] ei) j - M.pi j| * B :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hB j) (abs_nonneg _)
    _ = l1Dist (M.vecMul^[n] ei) M.pi * B := (Finset.sum_mul _ _ _).symm
    _ ≤ (2 * (1 - (s : ℝ) * M.eps) ^ n) * B := mul_le_mul_of_nonneg_right hdist hB_nn

/-- Existence and uniqueness of the fundamental column `b` solving `(I - P) b = (1 - h_i / h)`
and `π · b = 0`. -/
theorem existsUnique_fundCol :
    ∃! b : Fin s → ℝ,
      (∀ i, b i - M.mulVec b i = 1 - M.rowEntropy i / M.entropyRate) ∧
      ∑ i, M.pi i * b i = 0 := by
  let r : Fin s → ℝ := fun i => 1 - M.rowEntropy i / M.entropyRate
  have hr_mean : ∑ i, M.pi i * r i = 0 := by
    have hne : M.entropyRate ≠ 0 := M.entropyRate_pos.ne'
    calc ∑ i, M.pi i * (1 - M.rowEntropy i / M.entropyRate)
        = ∑ i, M.pi i - (∑ i, M.pi i * M.rowEntropy i) / M.entropyRate := by
          simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_div, mul_div_assoc]
      _ = 1 - M.entropyRate / M.entropyRate := by rw [M.pi_isProbVec.2]; rfl
      _ = 0 := by rw [div_self hne, sub_self]
  let B := (Finset.univ : Finset (Fin s)).sup' M.univ_nonempty fun j => |r j|
  have hsumm : ∀ i, Summable (fun n : ℕ => (M.mulVec^[n] r) i) := by
    intro i
    refine Summable.of_norm_bounded (g := fun n : ℕ => (2 * B) * (1 - (s : ℝ) * M.eps) ^ n)
      ((summable_geometric_of_lt_one M.contractionFactor_nonneg M.contractionFactor_lt_one).mul_left _) ?_
    intro n
    simpa [Real.norm_eq_abs, mul_assoc, mul_left_comm, mul_comm] using
      M.abs_iterate_mulVec_le hr_mean n i
  let b : Fin s → ℝ := fun i => ∑' n : ℕ, (M.mulVec^[n] r) i
  have hb_eq : ∀ i, b i - M.mulVec b i = r i := by
    intro i
    have hshift : M.mulVec b i = ∑' n : ℕ, (M.mulVec^[n + 1] r) i := by
      unfold mulVec
      calc ∑ j, M.P i j * (∑' n, (M.mulVec^[n] r) j)
          = ∑ j, ∑' n, M.P i j * (M.mulVec^[n] r) j :=
            Finset.sum_congr rfl fun j _ => (tsum_mul_left).symm
        _ = ∑' n, ∑ j, M.P i j * (M.mulVec^[n] r) j :=
            (Summable.tsum_finsetSum fun j _ => (hsumm j).mul_left (M.P i j)).symm
        _ = ∑' n, (M.mulVec^[n + 1] r) i := by
            congr 1; ext n; rw [Function.iterate_succ_apply']; rfl
    rw [hshift]
    have hsplit := (hsumm i).tsum_eq_zero_add
    simp only [Function.iterate_zero_apply] at hsplit
    linarith
  have hb_mean : ∑ i, M.pi i * b i = 0 := by
    calc ∑ i, M.pi i * (∑' n, (M.mulVec^[n] r) i)
        = ∑ i, ∑' n, M.pi i * (M.mulVec^[n] r) i :=
          Finset.sum_congr rfl fun i _ => (tsum_mul_left).symm
      _ = ∑' n, ∑ i, M.pi i * (M.mulVec^[n] r) i :=
          (Summable.tsum_finsetSum fun i _ => (hsumm i).mul_left (M.pi i)).symm
      _ = ∑' n, (0 : ℝ) := by
          congr 1; ext n; rw [M.pi_dot_iterate_mulVec r n, hr_mean]
      _ = 0 := tsum_zero
  refine ⟨b, ⟨hb_eq, hb_mean⟩, ?_⟩
  intro b' ⟨hb'_eq, hb'_mean⟩
  let d : Fin s → ℝ := fun i => b' i - b i
  have hd_fix : M.mulVec d = d := by
    ext i
    have h1 := hb'_eq i
    have h2 := hb_eq i
    have hlin : M.mulVec d i = M.mulVec b' i - M.mulVec b i := by
      simp [mulVec, d, mul_sub, Finset.sum_sub_distrib]
    linarith
  have hd_iter : ∀ n, M.mulVec^[n] d = d := by
    intro n; induction n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hd_fix]
  have hd_mean : ∑ i, M.pi i * d i = 0 := by
    simp only [d, mul_sub, Finset.sum_sub_distrib, hb'_mean, hb_mean, sub_self]
  ext i
  have hbound : ∀ n, |d i| ≤
      2 * (1 - (s : ℝ) * M.eps) ^ n *
        ((Finset.univ : Finset (Fin s)).sup' M.univ_nonempty fun j => |d j|) := by
    intro n
    simpa [hd_iter n] using M.abs_iterate_mulVec_le hd_mean n i
  have htend : Tendsto (fun n : ℕ =>
      2 * (1 - (s : ℝ) * M.eps) ^ n *
        ((Finset.univ : Finset (Fin s)).sup' M.univ_nonempty fun j => |d j|)) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one M.contractionFactor_nonneg M.contractionFactor_lt_one
    simpa using (hpow.const_mul 2).mul_const _
  have hle0 : |d i| ≤ 0 := ge_of_tendsto' htend hbound
  have h0 : d i = 0 := abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))
  exact sub_eq_zero.mp h0

/-- The unique fundamental column `b` of `M`. -/
def fundCol : Fin s → ℝ := Classical.choose M.existsUnique_fundCol

lemma fundCol_eq (i : Fin s) :
    M.fundCol i - M.mulVec M.fundCol i = 1 - M.rowEntropy i / M.entropyRate :=
  (Classical.choose_spec M.existsUnique_fundCol).1.1 i

lemma pi_dot_fundCol : ∑ i, M.pi i * M.fundCol i = 0 :=
  (Classical.choose_spec M.existsUnique_fundCol).1.2

/-! ### 4. Directed Cycle Costs, Lattice/Nonlattice Dichotomy, and Potentials -/

/-- Set of costs of directed cycles `v_0 → v_1 → ⋯ → v_{m-1} → v_0` (`m ≥ 1`). -/
def cycleCosts : Set ℝ :=
  { c : ℝ | ∃ (m : ℕ) (hm : 0 < m) (v : Fin m → Fin s),
      c = ∑ k : Fin m, M.cost (v k) (v ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩) }

/-- Additive subgroup of `ℝ` generated by all directed cycle costs. -/
def cycleCostGroup : AddSubgroup ℝ :=
  AddSubgroup.closure M.cycleCosts

lemma cost_loop_mem_cycleCosts (i : Fin s) : M.cost i i ∈ M.cycleCosts := by
  refine ⟨1, Nat.one_pos, fun _ => i, ?_⟩
  simp

lemma cycleCostGroup_nontrivial : M.cycleCostGroup ≠ ⊥ := by
  intro hbot
  have hmem : M.cost ⟨0, M.s_pos⟩ ⟨0, M.s_pos⟩ ∈ M.cycleCostGroup :=
    AddSubgroup.subset_closure (M.cost_loop_mem_cycleCosts _)
  rw [hbot, AddSubgroup.mem_bot] at hmem
  exact (M.cost_pos ⟨0, M.s_pos⟩ ⟨0, M.s_pos⟩).ne' hmem

/-- `M` is lattice with span `d > 0` if `cycleCostGroup M = d ℤ`. -/
def IsLattice (d : ℝ) : Prop :=
  0 < d ∧ M.cycleCostGroup = AddSubgroup.zmultiples d

/-- `M` is nonlattice if `cycleCostGroup M` is dense in `ℝ`. -/
def IsNonlattice : Prop :=
  Dense (M.cycleCostGroup : Set ℝ)

/-- Every nontrivial additive subgroup of `ℝ` is either dense or `d ℤ` for some `d > 0`. -/
lemma addSubgroup_dense_or_zmultiples (G : AddSubgroup ℝ) (hG : G ≠ ⊥) :
    Dense (G : Set ℝ) ∨ ∃ d : ℝ, 0 < d ∧ G = AddSubgroup.zmultiples d := by
  let S : Set ℝ := { x : ℝ | x ∈ G ∧ 0 < x }
  have hSne : S.Nonempty := by
    by_contra hemp
    apply hG
    ext x
    simp only [AddSubgroup.mem_bot]
    constructor
    · intro hx
      by_contra hx0
      rcases lt_or_gt_of_ne hx0 with hneg | hpos
      · exact hemp ⟨-x, G.neg_mem hx, neg_pos.mpr hneg⟩
      · exact hemp ⟨x, hx, hpos⟩
    · rintro rfl; exact G.zero_mem
  have hSbdd : BddBelow S := ⟨0, fun _ hx => le_of_lt hx.2⟩
  let d : ℝ := sInf S
  have hd_nn : 0 ≤ d := le_csInf hSne fun _ hx => le_of_lt hx.2
  rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
  · left
    rw [Metric.dense_iff]
    intro x r hr
    obtain ⟨g, ⟨hgG, hgpos⟩, hglt⟩ := exists_lt_of_csInf_lt hSne (by rw [← hd0]; linarith : d < r)
    let k : ℤ := ⌊x / g⌋
    refine ⟨(k : ℝ) * g, ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : (k : ℝ) ≤ x / g := Int.floor_le (x / g)
      have h2 : x / g < (k : ℝ) + 1 := Int.lt_floor_add_one (x / g)
      have h3 := (le_div_iff₀ hgpos).mp h1
      have h4 := (div_lt_iff₀ hgpos).mp h2
      constructor <;> linarith
    · simpa [zsmul_eq_mul] using G.zsmul_mem hgG k
  · right
    have hd_mem : d ∈ G := by
      by_contra hnot
      obtain ⟨x1, ⟨hx1G, hx1pos⟩, hx1lt⟩ := exists_lt_of_csInf_lt hSne (by linarith : d < 2 * d)
      have hdx1 : d < x1 := lt_of_le_of_ne (csInf_le hSbdd ⟨hx1G, hx1pos⟩) (fun h => hnot (h ▸ hx1G))
      obtain ⟨x2, ⟨hx2G, hx2pos⟩, hx2lt⟩ := exists_lt_of_csInf_lt hSne hdx1
      have hdiff_mem : x1 - x2 ∈ S := ⟨G.sub_mem hx1G hx2G, sub_pos.mpr hx2lt⟩
      have hle : d ≤ x1 - x2 := csInf_le hSbdd hdiff_mem
      have hdx2 : d ≤ x2 := csInf_le hSbdd ⟨hx2G, hx2pos⟩
      linarith
    refine ⟨d, hd_pos, ?_⟩
    ext x
    simp only [AddSubgroup.mem_zmultiples_iff]
    constructor
    · intro hx
      let k : ℤ := ⌊x / d⌋
      have hrem_mem : x - (k : ℝ) * d ∈ G := G.sub_mem hx (by simpa [zsmul_eq_mul] using G.zsmul_mem hd_mem k)
      have h1 : (k : ℝ) * d ≤ x := (le_div_iff₀ hd_pos).mp (Int.floor_le (x / d))
      have h2 : x < ((k : ℝ) + 1) * d := (div_lt_iff₀ hd_pos).mp (Int.lt_floor_add_one (x / d))
      have hrem_zero : x - (k : ℝ) * d = 0 := by
        by_contra hne
        have hpos : 0 < x - (k : ℝ) * d := lt_of_le_of_ne (sub_nonneg.mpr h1) (Ne.symm hne)
        have hle : d ≤ x - (k : ℝ) * d := csInf_le hSbdd ⟨hrem_mem, hpos⟩
        linarith
      exact ⟨k, by rw [zsmul_eq_mul]; linarith⟩
    · rintro ⟨k, rfl⟩
      exact G.zsmul_mem hd_mem k

/-- Every strictly positive Markov matrix is either nonlattice or lattice with a unique span `d > 0`. -/
theorem isNonlattice_or_isLattice :
    M.IsNonlattice ∨ ∃ d : ℝ, M.IsLattice d :=
  addSubgroup_dense_or_zmultiples M.cycleCostGroup M.cycleCostGroup_nontrivial

/-- Lattice and nonlattice are mutually exclusive. -/
lemma not_isNonlattice_of_isLattice {d : ℝ} (h : M.IsLattice d) : ¬ M.IsNonlattice := by
  intro hdense
  have hopen : IsOpen (Set.Ioo (0 : ℝ) d) := isOpen_Ioo
  have hne : (Set.Ioo (0 : ℝ) d).Nonempty := ⟨d / 2, by linarith [h.1], by linarith [h.1]⟩
  obtain ⟨x, ⟨hx0, hxd⟩, hxmem⟩ := hdense.inter_open_nonempty _ hopen hne
  change x ∈ M.cycleCostGroup at hxmem
  rw [h.2, AddSubgroup.mem_zmultiples_iff] at hxmem
  obtain ⟨k, rfl⟩ := hxmem
  rw [zsmul_eq_mul] at hx0 hxd
  have hk0 : (0 : ℤ) < k := by
    by_contra hk
    push Not at hk
    have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    nlinarith [h.1]
  have hk1 : (1 : ℤ) ≤ k := by omega
  have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  nlinarith [h.1]

/-- Canonical lattice potential `c_i = a_{0, i}` (cost of path from root `0` to `i`). -/
def potential (i : Fin s) : ℝ := M.cost ⟨0, M.s_pos⟩ i

lemma cost_sub_potential_mem_cycleCostGroup (i j : Fin s) :
    M.cost i j - (M.potential j - M.potential i) ∈ M.cycleCostGroup := by
  let r0 : Fin s := ⟨0, M.s_pos⟩
  have h3 : M.cost r0 i + M.cost i j + M.cost j r0 ∈ M.cycleCosts := by
    refine ⟨3, by omega, ![r0, i, j], ?_⟩
    simp [Fin.sum_univ_three, add_assoc]
  have h2 : M.cost r0 j + M.cost j r0 ∈ M.cycleCosts := by
    refine ⟨2, by omega, ![r0, j], ?_⟩
    simp [Fin.sum_univ_two]
  have hsub := M.cycleCostGroup.sub_mem (AddSubgroup.subset_closure h3)
    (AddSubgroup.subset_closure h2)
  have heq : (M.cost r0 i + M.cost i j + M.cost j r0) - (M.cost r0 j + M.cost j r0) =
      M.cost i j - (M.potential j - M.potential i) := by
    unfold potential; ring
  rwa [heq] at hsub

/-- In the lattice case with span `d`, `a_{ij} ≡ c_j - c_i (mod d)` for all `i, j`. -/
lemma exists_int_cost_eq_potential_diff {d : ℝ} (hlat : M.IsLattice d) (i j : Fin s) :
    ∃ k : ℤ, M.cost i j = M.potential j - M.potential i + (k : ℝ) * d := by
  have hmem := M.cost_sub_potential_mem_cycleCostGroup i j
  rw [hlat.2, AddSubgroup.mem_zmultiples_iff] at hmem
  obtain ⟨k, hk⟩ := hmem
  refine ⟨k, ?_⟩
  rw [zsmul_eq_mul] at hk
  linarith

/-! ### 5. Ideal Factorial LZ78 Cost and Logarithmic Scale `y_n` -/

/-- Ideal factorial LZ78 bit cost `L_78(m) = log₂(m!) + m log₂ s`. -/
def idealLZ78Cost (s m : ℕ) : ℝ :=
  Real.logb 2 (Nat.factorial m) + (m : ℝ) * Real.logb 2 s

/-- Logarithmic scale `y_n = log(n h / log n)`. -/
def ySeq (h : ℝ) (n : ℕ) : ℝ :=
  Real.log ((n : ℝ) * h / Real.log n)

lemma tendsto_ySeq_atTop {h : ℝ} (hh : 0 < h) :
    Tendsto (ySeq h) atTop atTop := by
  unfold ySeq
  refine Real.tendsto_log_atTop.comp ?_
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    h1.comp tendsto_natCast_atTop_atTop
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (n : ℝ) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    exact div_pos (Real.log_pos hn1) (by positivity)
  have hinv : Tendsto (fun n : ℕ => (Real.log (n : ℝ) / (n : ℝ))⁻¹) atTop atTop :=
    Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2 hpos)
  have hmul : Tendsto (fun n : ℕ => h * ((Real.log (n : ℝ) / (n : ℝ))⁻¹)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hh hinv
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n _
  field_simp

lemma tendsto_ySeq_diff_zero {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ => ySeq h (n + 1) - ySeq h n) atTop (𝓝 0) := by
  have heq : ∀ᶠ n : ℕ in atTop,
      ySeq h (n + 1) - ySeq h n =
        Real.log (((n : ℝ) + 1) / (n : ℝ)) - Real.log (Real.log ((n : ℝ) + 1) / Real.log (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hn0 : (0 : ℝ) < n := by linarith
    have hnp0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hlognp : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
    unfold ySeq
    push_cast
    rw [Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) hh.ne',
        Real.log_mul (by positivity) hh.ne',
        Real.log_div hnp0.ne' hn0.ne',
        Real.log_div hlognp.ne' hlogn.ne']
    ring
  refine (Tendsto.congr' (EventuallyEq.symm heq) ?_)
  have hrat : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ => 1 + (n : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have hlog_rat : Tendsto (fun n : ℕ => Real.log (((n : ℝ) + 1) / (n : ℝ))) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
    simpa [Function.comp_def, Real.log_one] using h
  have hlog_ratio : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / Real.log (n : ℝ)) atTop (𝓝 1) := by
    have hinvlog : Tendsto (fun n : ℕ => (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hprod : Tendsto (fun n : ℕ => 1 + Real.log (((n : ℝ) + 1) / (n : ℝ)) * (Real.log (n : ℝ))⁻¹)
        atTop (𝓝 (1 + 0 * 0)) :=
      tendsto_const_nhds.add (hlog_rat.mul hinvlog)
    simp only [mul_zero, add_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hn0 : (0 : ℝ) < n := by linarith
    have hlogn : Real.log (n : ℝ) ≠ 0 := (Real.log_pos hn1).ne'
    rw [Real.log_div (by positivity) hn0.ne']
    field_simp
    ring
  have hlog_log : Tendsto (fun n : ℕ => Real.log (Real.log ((n : ℝ) + 1) / Real.log (n : ℝ)))
      atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hlog_ratio
    simpa [Function.comp_def, Real.log_one] using h
  simpa using hlog_rat.sub hlog_log

end PosMarkov
end InfoTheory.PaperProofs.MarkovLz78Oscillations

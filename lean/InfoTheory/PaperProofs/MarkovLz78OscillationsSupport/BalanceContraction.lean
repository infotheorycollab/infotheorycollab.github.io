import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.Defs
import Mathlib.Topology.Connected.Basic

/-!
# Nonlinear Balance Contraction, Redundancy Profile `B`, and Cluster Interval

Formalizes the core deterministic engine of Theorem 1 (`th:profile`, Section III):
- The nonlinear phrase-balance map `Φ_x(q)_j = ∑_i q_i T_i(x + log q_i)_j` on the probability
  simplex (with `0 · T_i(-∞) = 0`).
- Exact total-variation contraction with factor `1 - s ε` from the increment lower bound
  `v T_i(x + log v) - u T_i(x + log u) ≥ ε (v - u) 1`.
- Existence, uniqueness, `≥ ε` lower bound, continuity, periodicity/constancy, and
  perturbation stability (`‖r - q(x)‖₁ ≤ ‖r - Φ_x(r)‖₁ / (s ε)`) of the fixed point `q(x)`.
- The redundancy profile `B(x) = ∑_i q_i(x) (log q_i(x) + h A_i(x + log q_i(x)))`, its
  continuity, periodicity/constancy, and explicit nonlattice formula.
- The cluster-set theorem: for any continuous constant or `d`-periodic function `f` and
  any sequence `y_n → ∞` with `y_{n+1} - y_n → 0`, the set of subsequential limits of
  `f(y_n) + o(1)` is the entire closed interval `Set.range f`.
-/

noncomputable section

open Finset Filter Topology Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

namespace PosMarkov

variable {s : ℕ} (M : PosMarkov s)

/-! ### 1. Scaled Mark Map and Nonlinear Balance Contraction -/

/-- Scaled mark contribution `u T_i(x + log u)` with `0 · T_i(-∞) = 0`. -/
def scaledMark (T : Fin s → ℝ → (Fin s → ℝ)) (i : Fin s) (x u : ℝ) (j : Fin s) : ℝ :=
  if 0 < u then u * T i (x + Real.log u) j else 0

/-- Nonlinear balance map `Φ_x(q)_j = ∑_i q_i T_i(x + log q_i)_j`. -/
def balanceMap (T : Fin s → ℝ → (Fin s → ℝ)) (x : ℝ) (q : Fin s → ℝ) : Fin s → ℝ :=
  fun j => ∑ i, scaledMark T i x (q i) j

/-- Hypotheses on the asymptotic mark profiles `T_i` from Appendix A / Theorem 1:
continuity, probability-row values, and the uniform `ε`-floor increment property. -/
structure MarkProfileHyp (T : Fin s → ℝ → (Fin s → ℝ)) : Prop where
  cont : ∀ i, Continuous (T i)
  prob : ∀ i x, IsProbVec (T i x)
  inc_ge : ∀ i x u v, 0 ≤ u → u ≤ v → ∀ j,
    M.eps * (v - u) ≤ scaledMark T i x v j - scaledMark T i x u j

lemma scaledMark_sum {T : Fin s → ℝ → (Fin s → ℝ)} (hT : M.MarkProfileHyp T)
    (i : Fin s) (x u : ℝ) (hu : 0 ≤ u) :
    ∑ j, scaledMark T i x u j = u := by
  unfold scaledMark
  split_ifs with h
  · rw [← Finset.mul_sum, (hT.prob i (x + Real.log u)).2, mul_one]
  · simp [le_antisymm (not_lt.mp h) hu]

lemma scaledMark_ge_eps {T : Fin s → ℝ → (Fin s → ℝ)} (hT : M.MarkProfileHyp T)
    (i : Fin s) (x u : ℝ) (hu : 0 ≤ u) (j : Fin s) :
    M.eps * u ≤ scaledMark T i x u j := by
  have h := hT.inc_ge i x 0 u (le_refl 0) hu j
  simp only [scaledMark, lt_irrefl, ↓reduceIte, sub_zero] at h
  exact h

lemma balanceMap_ge_eps {T : Fin s → ℝ → (Fin s → ℝ)} (hT : M.MarkProfileHyp T)
    (x : ℝ) {q : Fin s → ℝ} (hq : IsProbVec q) (j : Fin s) :
    M.eps ≤ balanceMap T x q j := by
  unfold balanceMap
  calc M.eps = M.eps * ∑ i, q i := by rw [hq.2, mul_one]
    _ = ∑ i, M.eps * q i := Finset.mul_sum _ _ _
    _ ≤ ∑ i, scaledMark T i x (q i) j :=
        Finset.sum_le_sum fun i _ => M.scaledMark_ge_eps hT i x (q i) (hq.1 i) j

lemma isProbVec_balanceMap {T : Fin s → ℝ → (Fin s → ℝ)} (hT : M.MarkProfileHyp T)
    (x : ℝ) {q : Fin s → ℝ} (hq : IsProbVec q) :
    IsProbVec (balanceMap T x q) := by
  refine ⟨fun j => le_trans (le_of_lt M.eps_pos) (M.balanceMap_ge_eps hT x hq j), ?_⟩
  unfold balanceMap
  rw [Finset.sum_comm]
  calc ∑ i, ∑ j, scaledMark T i x (q i) j
      = ∑ i, q i := Finset.sum_congr rfl fun i _ => M.scaledMark_sum hT i x (q i) (hq.1 i)
    _ = 1 := hq.2

/-- Key total-variation contraction of the nonlinear balance map with factor `1 - s ε`. -/
theorem balanceMap_contraction {T : Fin s → ℝ → (Fin s → ℝ)} (hT : M.MarkProfileHyp T)
    (x : ℝ) {q q' : Fin s → ℝ} (hq : IsProbVec q) (hq' : IsProbVec q') :
    l1Dist (balanceMap T x q) (balanceMap T x q') ≤
      (1 - (s : ℝ) * M.eps) * l1Dist q q' := by
  have hzero : ∑ i, (q i - q' i) = 0 := by
    rw [Finset.sum_sub_distrib, hq.2, hq'.2, sub_self]
  let Δ : Fin s → Fin s → ℝ := fun i j =>
    scaledMark T i x (q i) j - scaledMark T i x (q' i) j - M.eps * (q i - q' i)
  have hdiff : ∀ j, balanceMap T x q j - balanceMap T x q' j = ∑ i, Δ i j := by
    intro j
    simp only [balanceMap, Δ, Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, mul_zero, sub_zero]
  have hrow : ∀ i, ∑ j, |Δ i j| = (1 - (s : ℝ) * M.eps) * |q i - q' i| := by
    intro i
    rcases le_total (q' i) (q i) with hle | hle
    · have hnn : ∀ j, 0 ≤ Δ i j := fun j => by
        dsimp [Δ]; linarith [hT.inc_ge i x (q' i) (q i) (hq'.1 i) hle j]
      calc ∑ j, |Δ i j| = ∑ j, Δ i j := Finset.sum_congr rfl fun j _ => abs_of_nonneg (hnn j)
        _ = (∑ j, scaledMark T i x (q i) j) - (∑ j, scaledMark T i x (q' i) j) -
              ∑ _j : Fin s, M.eps * (q i - q' i) := by
            simp only [Δ, Finset.sum_sub_distrib]
        _ = q i - q' i - (s : ℝ) * (M.eps * (q i - q' i)) := by
            rw [M.scaledMark_sum hT i x (q i) (hq.1 i), M.scaledMark_sum hT i x (q' i) (hq'.1 i),
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (1 - (s : ℝ) * M.eps) * |q i - q' i| := by
            rw [abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    · have hnp : ∀ j, Δ i j ≤ 0 := fun j => by
        dsimp [Δ]; linarith [hT.inc_ge i x (q i) (q' i) (hq.1 i) hle j]
      calc ∑ j, |Δ i j| = ∑ j, -Δ i j := Finset.sum_congr rfl fun j _ => abs_of_nonpos (hnp j)
        _ = (∑ j, scaledMark T i x (q' i) j) - (∑ j, scaledMark T i x (q i) j) -
              ∑ _j : Fin s, M.eps * (q' i - q i) := by
            have hrew : ∀ j, -Δ i j =
                (scaledMark T i x (q' i) j - scaledMark T i x (q i) j) - M.eps * (q' i - q i) :=
              fun j => by dsimp [Δ]; ring
            simp_rw [hrew, Finset.sum_sub_distrib]
        _ = q' i - q i - (s : ℝ) * (M.eps * (q' i - q i)) := by
            rw [M.scaledMark_sum hT i x (q' i) (hq'.1 i), M.scaledMark_sum hT i x (q i) (hq.1 i),
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (1 - (s : ℝ) * M.eps) * |q i - q' i| := by
            rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
  calc l1Dist (balanceMap T x q) (balanceMap T x q')
      = ∑ j, |∑ i, Δ i j| := Finset.sum_congr rfl fun j _ => by rw [hdiff j]
    _ ≤ ∑ j, ∑ i, |Δ i j| := Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ j, |Δ i j| := Finset.sum_comm
    _ = ∑ i, (1 - (s : ℝ) * M.eps) * |q i - q' i| := Finset.sum_congr rfl fun i _ => hrow i
    _ = (1 - (s : ℝ) * M.eps) * l1Dist q q' := (Finset.mul_sum _ _ _).symm

/-! ### 2. Fixed Point `q(x)`: Existence, Uniqueness, Stability, Continuity, Periodicity -/

/-- Existence and uniqueness of the probability row `q(x)` solving `q(x) = Φ_x(q(x))`. -/
theorem existsUnique_balanceFixedPoint {T : Fin s → ℝ → (Fin s → ℝ)} (hT : M.MarkProfileHyp T)
    (x : ℝ) :
    ∃! q : Fin s → ℝ, IsProbVec q ∧ balanceMap T x q = q := by
  let v0 : Fin s → ℝ := uniformVec
  have hv0 : IsProbVec v0 := M.isProbVec_uniformVec
  let seq : ℕ → (Fin s → ℝ) := fun n => (balanceMap T x)^[n] v0
  have hseq_prob : ∀ n, IsProbVec (seq n) := by
    intro n; induction n with
    | zero => exact hv0
    | succ k ih => simpa [seq, Function.iterate_succ_apply'] using M.isProbVec_balanceMap hT x ih
  let r : ℝ := 1 - (s : ℝ) * M.eps
  have hr0 : 0 ≤ r := M.contractionFactor_nonneg
  have hr1 : r < 1 := M.contractionFactor_lt_one
  have hiter : ∀ n, l1Dist (seq n) (seq (n + 1)) ≤ 2 * r ^ n := by
    intro n
    have hrec : ∀ k, l1Dist (seq k) (seq (k + 1)) ≤ r ^ k * l1Dist (seq 0) (seq 1) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ']
        have h1 : seq (k + 1) = balanceMap T x (seq k) := by
          simp [seq, Function.iterate_succ_apply']
        have h2 : seq (k + 2) = balanceMap T x (seq (k + 1)) := by
          simp [seq, Function.iterate_succ_apply']
        rw [h1, h2]
        calc l1Dist (balanceMap T x (seq k)) (balanceMap T x (seq (k + 1)))
            ≤ r * l1Dist (seq k) (seq (k + 1)) :=
              M.balanceMap_contraction hT x (hseq_prob k) (hseq_prob (k + 1))
          _ ≤ r * (r ^ k * l1Dist (seq 0) (seq 1)) := mul_le_mul_of_nonneg_left ih hr0
          _ = _ := by ring
    calc l1Dist (seq n) (seq (n + 1))
        ≤ r ^ n * l1Dist (seq 0) (seq 1) := hrec n
      _ ≤ r ^ n * 2 := mul_le_mul_of_nonneg_left
          (l1Dist_le_two_of_isProbVec (hseq_prob 0) (hseq_prob 1)) (pow_nonneg hr0 n)
      _ = 2 * r ^ n := mul_comm _ _
  have hcauchy : ∀ i : Fin s, CauchySeq (fun n => seq n i) := by
    intro i
    refine cauchySeq_of_le_geometric r 2 hr1 fun n => ?_
    rw [Real.dist_eq]
    have hi : |seq n i - seq (n + 1) i| ≤ l1Dist (seq n) (seq (n + 1)) :=
      Finset.single_le_sum (f := fun j => |seq n j - seq (n + 1) j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    exact hi.trans (hiter n)
  choose q hq using fun i => cauchySeq_tendsto_of_complete (hcauchy i)
  have hq_prob : IsProbVec q := by
    refine ⟨fun i => ge_of_tendsto (hq i) (Eventually.of_forall fun n => (hseq_prob n).1 i), ?_⟩
    have hsum : Tendsto (fun n => ∑ i, seq n i) atTop (𝓝 (∑ i, q i)) :=
      tendsto_sum_finset fun i _ => hq i
    have hconst : (fun n => ∑ i, seq n i) = fun _ => (1 : ℝ) := by
      ext n; exact (hseq_prob n).2
    rw [hconst] at hsum
    exact tendsto_nhds_unique hsum tendsto_const_nhds
  have hq_fix : balanceMap T x q = q := by
    have hlim : Tendsto (fun n => l1Dist (seq (n + 1)) (balanceMap T x q)) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun n => r * l1Dist (seq n) q)
        (fun n => l1Dist_nonneg _ _) (fun n => ?_) ?_
      · have h1 : seq (n + 1) = balanceMap T x (seq n) := by
          simp [seq, Function.iterate_succ_apply']
        rw [h1]
        exact M.balanceMap_contraction hT x (hseq_prob n) hq_prob
      · have hdist : Tendsto (fun n => l1Dist (seq n) q) atTop (𝓝 0) := by
          unfold l1Dist
          have h0 : (0 : ℝ) = ∑ _i : Fin s, (0 : ℝ) := by simp
          rw [h0]
          refine tendsto_sum_finset fun i _ => ?_
          simpa [sub_self] using ((hq i).sub (tendsto_const_nhds (x := q i))).abs
        simpa using hdist.const_mul r
    have hlim2 : Tendsto (fun n => l1Dist (seq (n + 1)) (balanceMap T x q)) atTop
        (𝓝 (l1Dist q (balanceMap T x q))) := by
      unfold l1Dist
      refine tendsto_sum_finset fun i _ => ?_
      exact ((hq i).comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds |>.abs
    exact (l1Dist_eq_zero.mp (tendsto_nhds_unique hlim2 hlim)).symm
  refine ⟨q, ⟨hq_prob, hq_fix⟩, ?_⟩
  intro q' ⟨hq'_prob, hq'_fix⟩
  have hle : l1Dist q' q ≤ r * l1Dist q' q := by
    calc l1Dist q' q = l1Dist (balanceMap T x q') (balanceMap T x q) := by rw [hq'_fix, hq_fix]
      _ ≤ r * l1Dist q' q := M.balanceMap_contraction hT x hq'_prob hq_prob
  exact l1Dist_eq_zero.mp (by nlinarith [l1Dist_nonneg q' q])

/-- The unique balance fixed point `q(x)` solving `q(x) = Φ_x(q(x))`. -/
def balanceFixedPoint {T : Fin s → ℝ → (Fin s → ℝ)} (hT : M.MarkProfileHyp T) (x : ℝ) :
    Fin s → ℝ :=
  Classical.choose (M.existsUnique_balanceFixedPoint hT x)

lemma balanceFixedPoint_isProbVec {T : Fin s → ℝ → (Fin s → ℝ)} (hT : M.MarkProfileHyp T) (x : ℝ) :
    IsProbVec (M.balanceFixedPoint hT x) :=
  (Classical.choose_spec (M.existsUnique_balanceFixedPoint hT x)).1.1

lemma balanceFixedPoint_eq {T : Fin s → ℝ → (Fin s → ℝ)} (hT : M.MarkProfileHyp T) (x : ℝ) :
    balanceMap T x (M.balanceFixedPoint hT x) = M.balanceFixedPoint hT x :=
  (Classical.choose_spec (M.existsUnique_balanceFixedPoint hT x)).1.2

lemma balanceFixedPoint_unique {T : Fin s → ℝ → (Fin s → ℝ)} (hT : M.MarkProfileHyp T) (x : ℝ)
    {q : Fin s → ℝ} (hq : IsProbVec q) (hfix : balanceMap T x q = q) :
    q = M.balanceFixedPoint hT x :=
  (Classical.choose_spec (M.existsUnique_balanceFixedPoint hT x)).2 q ⟨hq, hfix⟩

lemma eps_le_balanceFixedPoint {T : Fin s → ℝ → (Fin s → ℝ)} (hT : M.MarkProfileHyp T)
    (x : ℝ) (j : Fin s) :
    M.eps ≤ M.balanceFixedPoint hT x j := by
  rw [← M.balanceFixedPoint_eq hT x]
  exact M.balanceMap_ge_eps hT x (M.balanceFixedPoint_isProbVec hT x) j

lemma balanceFixedPoint_pos {T : Fin s → ℝ → (Fin s → ℝ)} (hT : M.MarkProfileHyp T)
    (x : ℝ) (j : Fin s) :
    0 < M.balanceFixedPoint hT x j :=
  lt_of_lt_of_le M.eps_pos (M.eps_le_balanceFixedPoint hT x j)

/-- Triangle inequality for `l1Dist`. -/
lemma l1Dist_triangle (u v w : Fin s → ℝ) : l1Dist u w ≤ l1Dist u v + l1Dist v w := by
  unfold l1Dist
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    have := abs_add_le (u i - v i) (v i - w i)
    simpa [sub_add_sub_cancel] using this

/-- Perturbation stability: an approximate fixed point `r` of `Φ_x` satisfies
`‖r - q(x)‖₁ ≤ ‖r - Φ_x(r)‖₁ / (s ε)`. -/
theorem balanceFixedPoint_stability {T : Fin s → ℝ → (Fin s → ℝ)} (hT : M.MarkProfileHyp T)
    (x : ℝ) {r : Fin s → ℝ} (hr : IsProbVec r) :
    l1Dist r (M.balanceFixedPoint hT x) ≤
      l1Dist r (balanceMap T x r) / ((s : ℝ) * M.eps) := by
  have hsε : 0 < (s : ℝ) * M.eps := mul_pos (by exact_mod_cast M.s_pos) M.eps_pos
  rw [le_div_iff₀ hsε]
  have htri := l1Dist_triangle r (balanceMap T x r) (M.balanceFixedPoint hT x)
  have hcon := M.balanceMap_contraction hT x hr (M.balanceFixedPoint_isProbVec hT x)
  rw [M.balanceFixedPoint_eq hT x] at hcon
  linarith

lemma continuous_sum_finset {ι α : Type*} [TopologicalSpace α] {t : Finset ι}
    {f : ι → α → ℝ} (h : ∀ i ∈ t, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Continuity of `x ↦ q(x)`. -/
theorem continuous_balanceFixedPoint {T : Fin s → ℝ → (Fin s → ℝ)} (hT : M.MarkProfileHyp T) :
    Continuous (M.balanceFixedPoint hT) := by
  rw [continuous_pi_iff]
  intro j
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro δ hδ
  have hsε : 0 < (s : ℝ) * M.eps := mul_pos (by exact_mod_cast M.s_pos) M.eps_pos
  -- `x' ↦ l1Dist (q x) (Φ_{x'}(q x))` is continuous and vanishes at `x`.
  have hcont_map : Continuous (fun x' => l1Dist (M.balanceFixedPoint hT x)
      (balanceMap T x' (M.balanceFixedPoint hT x))) := by
    unfold l1Dist
    refine continuous_sum_finset fun k _ => ?_
    refine Continuous.abs (continuous_const.sub ?_)
    change Continuous (fun x' => ∑ i : Fin s, scaledMark T i x' (M.balanceFixedPoint hT x i) k)
    refine continuous_sum_finset fun i _ => ?_
    have hpos : 0 < M.balanceFixedPoint hT x i := M.balanceFixedPoint_pos hT x i
    have hfun : (fun x' => scaledMark T i x' (M.balanceFixedPoint hT x i) k) =
        fun x' => M.balanceFixedPoint hT x i * T i (x' + Real.log (M.balanceFixedPoint hT x i)) k := by
      ext x'; simp [scaledMark, hpos]
    rw [hfun]
    exact continuous_const.mul
      (((continuous_apply k).comp (hT.cont i)).comp (continuous_id.add continuous_const))
  have hval : l1Dist (M.balanceFixedPoint hT x) (balanceMap T x (M.balanceFixedPoint hT x)) = 0 := by
    rw [M.balanceFixedPoint_eq hT x, l1Dist_eq_zero]
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hcont_map.continuousAt (δ * ((s : ℝ) * M.eps))
    (mul_pos hδ hsε)
  refine ⟨η, hη, fun x' hx' => ?_⟩
  have h1 := hball hx'
  rw [hval, Real.dist_eq, sub_zero, abs_of_nonneg (l1Dist_nonneg _ _)] at h1
  have hstab := M.balanceFixedPoint_stability hT x' (M.balanceFixedPoint_isProbVec hT x)
  have hcoord : |M.balanceFixedPoint hT x j - M.balanceFixedPoint hT x' j| ≤
      l1Dist (M.balanceFixedPoint hT x) (M.balanceFixedPoint hT x') :=
    Finset.single_le_sum (f := fun k => |M.balanceFixedPoint hT x k - M.balanceFixedPoint hT x' k|)
      (fun k _ => abs_nonneg _) (Finset.mem_univ j)
  rw [Real.dist_eq, abs_sub_comm]
  calc |M.balanceFixedPoint hT x j - M.balanceFixedPoint hT x' j|
      ≤ l1Dist (M.balanceFixedPoint hT x) (M.balanceFixedPoint hT x') := hcoord
    _ ≤ l1Dist (M.balanceFixedPoint hT x) (balanceMap T x' (M.balanceFixedPoint hT x)) /
          ((s : ℝ) * M.eps) := hstab
    _ < (δ * ((s : ℝ) * M.eps)) / ((s : ℝ) * M.eps) := div_lt_div_of_pos_right h1 hsε
    _ = δ := mul_div_cancel_right₀ δ hsε.ne'

/-- Periodicity of `q(x)` when `T_i` are `d`-periodic. -/
lemma balanceFixedPoint_periodic {T : Fin s → ℝ → (Fin s → ℝ)} (hT : M.MarkProfileHyp T)
    {d : ℝ} (hper : ∀ i x, T i (x + d) = T i x) (x : ℝ) :
    M.balanceFixedPoint hT (x + d) = M.balanceFixedPoint hT x := by
  symm
  refine M.balanceFixedPoint_unique hT (x + d) (M.balanceFixedPoint_isProbVec hT x) ?_
  have hmap : balanceMap T (x + d) (M.balanceFixedPoint hT x) =
      balanceMap T x (M.balanceFixedPoint hT x) := by
    ext j
    unfold balanceMap scaledMark
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [add_right_comm, hper i (x + Real.log (M.balanceFixedPoint hT x i))]
    · rfl
  rw [hmap, M.balanceFixedPoint_eq hT x]

/-- In the nonlattice (constant `T_i ≡ t`) case, `q(x) = t` identically. -/
lemma balanceFixedPoint_const {T : Fin s → ℝ → (Fin s → ℝ)} (hT : M.MarkProfileHyp T)
    {t : Fin s → ℝ} (ht : ∀ i x, T i x = t) (x : ℝ) :
    M.balanceFixedPoint hT x = t := by
  have ht_prob : IsProbVec t := by
    have := hT.prob ⟨0, M.s_pos⟩ 0; rwa [ht] at this
  symm
  refine M.balanceFixedPoint_unique hT x ht_prob ?_
  ext j
  unfold balanceMap
  have hsum : ∑ i, scaledMark T i x (t i) j = ∑ i, t i * t j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold scaledMark
    split_ifs with h
    · rw [ht]
    · have hi0 : t i = 0 := le_antisymm (not_lt.mp h) (ht_prob.1 i)
      simp [hi0]
  rw [hsum, ← Finset.sum_mul, ht_prob.2, one_mul]

/-! ### 3. The Redundancy Profile `B(x)` -/

/-- Redundancy profile `B(x) = ∑_i q_i(x) (log q_i(x) + h A_i(x + log q_i(x)))`. -/
def profileB {T : Fin s → ℝ → (Fin s → ℝ)} (hT : M.MarkProfileHyp T)
    (A : Fin s → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i, M.balanceFixedPoint hT x i *
    (Real.log (M.balanceFixedPoint hT x i) +
      M.entropyRate * A i (x + Real.log (M.balanceFixedPoint hT x i)))

theorem continuous_profileB {T : Fin s → ℝ → (Fin s → ℝ)} (hT : M.MarkProfileHyp T)
    {A : Fin s → ℝ → ℝ} (hA : ∀ i, Continuous (A i)) :
    Continuous (M.profileB hT A) := by
  unfold profileB
  refine continuous_sum_finset fun i _ => ?_
  have hqi : Continuous (fun x => M.balanceFixedPoint hT x i) :=
    (continuous_apply i).comp (M.continuous_balanceFixedPoint hT)
  have hlog : Continuous (fun x => Real.log (M.balanceFixedPoint hT x i)) :=
    hqi.log fun x => (M.balanceFixedPoint_pos hT x i).ne'
  exact hqi.mul (hlog.add (continuous_const.mul ((hA i).comp (continuous_id.add hlog))))

lemma profileB_periodic {T : Fin s → ℝ → (Fin s → ℝ)} (hT : M.MarkProfileHyp T)
    {A : Fin s → ℝ → ℝ} {d : ℝ}
    (hTper : ∀ i x, T i (x + d) = T i x) (hAper : ∀ i x, A i (x + d) = A i x) (x : ℝ) :
    M.profileB hT A (x + d) = M.profileB hT A x := by
  unfold profileB
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [M.balanceFixedPoint_periodic hT hTper x, add_right_comm, hAper]

/-- Nonlattice formula: when `T_i ≡ t` and `A_i ≡ A_* + b_i`,
`B(x) = h A_* + ∑_i t_i (log t_i + h b_i)`. -/
lemma profileB_nonlattice {T : Fin s → ℝ → (Fin s → ℝ)} (hT : M.MarkProfileHyp T)
    {A : Fin s → ℝ → ℝ} {t : Fin s → ℝ} {Astar : ℝ}
    (hTc : ∀ i x, T i x = t) (hAc : ∀ i x, A i x = Astar + M.fundCol i) (x : ℝ) :
    M.profileB hT A x =
      M.entropyRate * Astar + ∑ i, t i * (Real.log (t i) + M.entropyRate * M.fundCol i) := by
  have ht_prob : IsProbVec t := by
    have := hT.prob ⟨0, M.s_pos⟩ 0; rwa [hTc] at this
  unfold profileB
  simp_rw [M.balanceFixedPoint_const hT hTc x, hAc]
  calc ∑ i, t i * (Real.log (t i) + M.entropyRate * (Astar + M.fundCol i))
      = ∑ i, (t i * (M.entropyRate * Astar) +
          t i * (Real.log (t i) + M.entropyRate * M.fundCol i)) :=
        Finset.sum_congr rfl fun i _ => by ring
    _ = (∑ i, t i) * (M.entropyRate * Astar) +
          ∑ i, t i * (Real.log (t i) + M.entropyRate * M.fundCol i) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = M.entropyRate * Astar + ∑ i, t i * (Real.log (t i) + M.entropyRate * M.fundCol i) := by
        rw [ht_prob.2, one_mul]

/-! ### 4. Cluster Set Equals Full Image Interval for Periodic/Constant Profiles -/

/-- For any continuous `d`-periodic (`d > 0`) function `f : ℝ → ℝ`, `y_n → ∞` with
`y_{n+1} - y_n → 0`, and `e_n → 0`, the set of subsequential limits of `f(y_n) + e_n`
equals `Set.range f`, which is a closed bounded interval. -/
theorem clusterSet_periodic_eq_range {f : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hf : Continuous f) (hper : ∀ x, f (x + d) = f x)
    {y e : ℕ → ℝ} (hy_top : Tendsto y atTop atTop)
    (hy_diff : Tendsto (fun n => y (n + 1) - y n) atTop (𝓝 0))
    (he : Tendsto e atTop (𝓝 0)) :
    { L : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => f (y (φ k)) + e (φ k)) atTop (𝓝 L) } =
      Set.range f := by
  have hper_int : ∀ (k : ℤ) (x : ℝ), f (x + k * d) = f x := by
    intro k x
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have : x + ↑(n + 1 : ℤ) * d = (x + (n : ℤ) * d) + d := by push_cast; ring
      rw [this, hper, ih]
    | pred n ih =>
      have : x + ↑((-n : ℤ) - 1) * d + d = x + (-n : ℤ) * d := by push_cast; ring
      rw [← hper, this, ih]
  have hrange_eq : Set.range f = f '' Set.Icc 0 d := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      let k : ℤ := ⌊x / d⌋
      refine ⟨x - k * d, ⟨?_, ?_⟩, ?_⟩
      · have h1 : (k : ℝ) ≤ x / d := Int.floor_le (x / d)
        have := (le_div_iff₀ hd).mp h1
        linarith
      · have h2 : x / d < (k : ℝ) + 1 := Int.lt_floor_add_one (x / d)
        have := (div_lt_iff₀ hd).mp h2
        linarith
      · have : x - (k : ℝ) * d = x + ((-k : ℤ) : ℝ) * d := by push_cast; ring
        rw [this, hper_int (-k) x]
    · rintro ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  have hclosed : IsClosed (Set.range f) := by
    rw [hrange_eq]
    exact (isCompact_Icc.image hf).isClosed
  ext L
  constructor
  · rintro ⟨φ, hφ, hlim⟩
    have hf_lim : Tendsto (fun k => f (y (φ k))) atTop (𝓝 L) := by
      have heφ : Tendsto (fun k => e (φ k)) atTop (𝓝 0) := he.comp hφ.tendsto_atTop
      simpa using hlim.sub heφ
    exact hclosed.mem_of_tendsto hf_lim (Eventually.of_forall fun k => ⟨y (φ k), rfl⟩)
  · rintro ⟨x0, rfl⟩
    -- Build a strictly increasing subsequence `φ k` with `y (φ k)` approaching `x0 (mod d)`.
    have hstep : ∀ (N : ℕ) (δ : ℝ), 0 < δ → ∃ n ≥ N, ∃ m : ℤ, |y n - (x0 + m * d)| < δ := by
      intro N δ hδ
      obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hy_diff δ hδ
      let N0 := max N N1
      let m : ℤ := ⌈(y N0 - x0) / d⌉ + 1
      have hstart : y N0 < x0 + m * d := by
        have h1 : (y N0 - x0) / d ≤ (⌈(y N0 - x0) / d⌉ : ℝ) := Int.le_ceil _
        have h2 := (div_le_iff₀ hd).mp h1
        have hm : (m : ℝ) = (⌈(y N0 - x0) / d⌉ : ℝ) + 1 := by simp [m]
        rw [hm]; nlinarith
      have hex : ∃ k : ℕ, x0 + m * d ≤ y (N0 + k) := by
        obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hy_top (x0 + m * d))
        exact ⟨M, hM (N0 + M) (Nat.le_add_left M N0)⟩
      let k0 := Nat.find hex
      have hk0_ge : x0 + m * d ≤ y (N0 + k0) := Nat.find_spec hex
      have hk0_pos : 0 < k0 := by
        by_contra h0
        have hk0 : k0 = 0 := by omega
        rw [hk0, add_zero] at hk0_ge
        linarith
      have hprev : y (N0 + (k0 - 1)) < x0 + m * d := by
        have hlt : k0 - 1 < k0 := by omega
        exact not_le.mp (Nat.find_min hex hlt)
      have hdiff_lt : |y (N0 + (k0 - 1) + 1) - y (N0 + (k0 - 1))| < δ := by
        have hge : N1 ≤ N0 + (k0 - 1) := le_trans (le_max_right N N1) (Nat.le_add_right N0 _)
        simpa [Real.dist_eq] using hN1 (N0 + (k0 - 1)) hge
      have hidx : N0 + (k0 - 1) + 1 = N0 + k0 := by omega
      rw [hidx] at hdiff_lt
      refine ⟨N0 + k0, le_trans (le_max_left N N1) (Nat.le_add_right N0 _), m, ?_⟩
      rw [abs_lt] at hdiff_lt ⊢
      constructor <;> linarith
    -- Recursively choose `φ k` strictly increasing with `|y (φ k) - (x0 + m_k d)| < 1 / (k + 1)`.
    have hchoose : ∀ k : ℕ, ∀ prev : ℕ,
        ∃ n > prev, ∃ m : ℤ, |y n - (x0 + m * d)| < ((k : ℝ) + 1)⁻¹ := by
      intro k prev
      obtain ⟨n, hn, m, hm⟩ := hstep (prev + 1) (((k : ℝ) + 1)⁻¹) (by positivity)
      exact ⟨n, by omega, m, hm⟩
    let build : ℕ → ℕ := Nat.rec (Classical.choose (hchoose 0 0))
      (fun k prev => Classical.choose (hchoose (k + 1) prev))
    have hstrict : StrictMono build := strictMono_nat_of_lt_succ fun k =>
      (Classical.choose_spec (hchoose (k + 1) (build k))).1
    have hclose : ∀ k, ∃ m : ℤ, |y (build k) - (x0 + m * d)| < ((k : ℝ) + 1)⁻¹ := by
      intro k
      cases k with
      | zero => exact (Classical.choose_spec (hchoose 0 0)).2
      | succ k => exact (Classical.choose_spec (hchoose (k + 1) (build k))).2
    choose m hm using hclose
    have hf_lim : Tendsto (fun k => f (y (build k))) atTop (𝓝 (f x0)) := by
      have hshift : ∀ k, f (y (build k)) = f (y (build k) - m k * d) := by
        intro k
        have : y (build k) - m k * d = y (build k) + ((-m k : ℤ) : ℝ) * d := by push_cast; ring
        rw [this, hper_int]
      simp_rw [hshift]
      refine hf.continuousAt.tendsto.comp ?_
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt ε⁻¹
      refine ⟨K, fun k hk => ?_⟩
      rw [Real.dist_eq]
      have h1 : |y (build k) - (m k : ℝ) * d - x0| < ((k : ℝ) + 1)⁻¹ := by
        simpa [sub_sub, add_comm] using hm k
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h2 : ((k : ℝ) + 1)⁻¹ < ε := by
        rw [inv_lt_comm₀ hk_pos hε]
        have hkK : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      exact h1.trans h2
    refine ⟨build, hstrict, ?_⟩
    simpa using hf_lim.add (he.comp hstrict.tendsto_atTop)

/-- For a continuous constant or `d`-periodic function, `Set.range f` is a compact closed interval. -/
lemma range_periodic_eq_Icc {f : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hf : Continuous f) (hper : ∀ x, f (x + d) = f x) :
    Set.range f = Set.Icc (sInf (Set.range f)) (sSup (Set.range f)) := by
  have hper_int : ∀ (k : ℤ) (x : ℝ), f (x + k * d) = f x := by
    intro k x
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have : x + ↑(n + 1 : ℤ) * d = (x + (n : ℤ) * d) + d := by push_cast; ring
      rw [this, hper, ih]
    | pred n ih =>
      have : x + ↑((-n : ℤ) - 1) * d + d = x + (-n : ℤ) * d := by push_cast; ring
      rw [← hper, this, ih]
  have hrange_eq : Set.range f = f '' Set.Icc 0 d := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      let k : ℤ := ⌊x / d⌋
      refine ⟨x - k * d, ⟨?_, ?_⟩, ?_⟩
      · linarith [(le_div_iff₀ hd).mp (Int.floor_le (x / d))]
      · linarith [(div_lt_iff₀ hd).mp (Int.lt_floor_add_one (x / d))]
      · have : x - (k : ℝ) * d = x + ((-k : ℤ) : ℝ) * d := by push_cast; ring
        rw [this, hper_int (-k) x]
    · rintro ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  have hne : (Set.range f).Nonempty := ⟨f 0, 0, rfl⟩
  have hcomp : IsCompact (Set.range f) := by rw [hrange_eq]; exact isCompact_Icc.image hf
  have hconn : IsConnected (Set.range f) := by
    rw [hrange_eq]
    exact (isConnected_Icc (le_of_lt hd)).image f hf.continuousOn
  exact hconn.Icc_subset (hcomp.sInf_mem hne) (hcomp.sSup_mem hne) |>.antisymm'
    (fun z hz => ⟨csInf_le hcomp.bddBelow hz, le_csSup hcomp.bddAbove hz⟩)

end PosMarkov
end InfoTheory.PaperProofs.MarkovLz78Oscillations

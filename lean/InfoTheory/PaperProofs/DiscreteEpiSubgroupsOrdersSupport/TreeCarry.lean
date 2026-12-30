import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.ConvEntropy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ZetaValues
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Tree-Channel Bound and Exact Carry-Jitter Maximum (Theorem 2)

This module formalizes **Theorem 2** (`thm:tree-carry`) of *Discrete Entropy Power Inequalities:
Subgroup Transfer, All-Order Thresholds, and Discrete Gaussian Obstructions*:

- **Part (a)** (`tree_channel_mi_le`, `tree_channel_mi_eq_attained`):
  For any finite tree `T = (V, E)`, `V`-valued random variable `J`, and countable-alphabet channel
  `(P_v)_{v ∈ V}`,
  `I(J; Y) ≤ ∑_{e={u,v} ∈ E} TV(P_u, P_v) * h₂(P(J ∈ A_e))`,
  with equality attained for every nonnegative edge-weight vector `(d_e)` with `∑ d_e ≤ 1`.
- **Part (b)** (`carryJitterOverhead_le_cpe`, `cpe_irwinHall_le`, `cpe_irwinHall_tendsto`,
  `carryJitterOverhead_le_psi`, `carryJitterOverhead_attains_psi`):
  Irwin–Hall carry-jitter overhead `A_k(W) = I(J_k; W + r J_k | F_k)`, upper bound
  `A_k(W) ≤ τ_r(W) * Cpe(T_{k-1}) ≤ τ_r(W) * (π / 6) * √(k - 1)`, CLT limit
  `Cpe(T_{k-1}) / √(k - 1) → Cpe(N(0, 1)) / √12 > 0`, and exact constrained maximum
  `sup_{τ_r(W) = θ} A_k(W) = Ψ(θ) = θ g(1/θ)`.
-/

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

open GroupPMF

section TreeChannelPartA

/-- Total variation distance between two PMFs on a discrete type `β`:
    `TV(p, q) = (1 / 2) ∑' y, |p(y) - q(y)|`. -/
noncomputable def tvDist {β : Type*} (p q : GroupPMF β) : ℝ :=
  (1 / 2 : ℝ) * ∑' y : β, |p.pmf y - q.pmf y|

lemma summable_abs_sub_pmf {β : Type*} (p q : GroupPMF β) :
    Summable (fun y : β => |p.pmf y - q.pmf y|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => ?_) (p.summable.add q.summable)
  calc |p.pmf y - q.pmf y| ≤ |p.pmf y| + |q.pmf y| := abs_sub _ _
    _ = p.pmf y + q.pmf y := by rw [abs_of_nonneg (p.nonneg y), abs_of_nonneg (q.nonneg y)]

lemma summable_pos_sub_pmf {β : Type*} (p q : GroupPMF β) :
    Summable (fun y : β => max (p.pmf y - q.pmf y) 0) := by
  refine Summable.of_nonneg_of_le (fun _ => le_max_right _ _) (fun y => ?_) p.summable
  exact max_le (by linarith [q.nonneg y]) (p.nonneg y)

lemma summable_min_pmf {β : Type*} (p q : GroupPMF β) :
    Summable (fun y : β => min (p.pmf y) (q.pmf y)) :=
  Summable.of_nonneg_of_le (fun y => le_min (p.nonneg y) (q.nonneg y)) (fun y => min_le_left _ _) p.summable

lemma tvDist_eq_tsum_pos_sub {β : Type*} (p q : GroupPMF β) :
    tvDist p q = ∑' y : β, max (p.pmf y - q.pmf y) 0 := by
  unfold tvDist
  have h1 : ∀ y : β, |p.pmf y - q.pmf y| = 2 * max (p.pmf y - q.pmf y) 0 - (p.pmf y - q.pmf y) := by
    intro y
    rcases le_total (p.pmf y) (q.pmf y) with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]; ring
  simp_rw [h1]
  rw [((summable_pos_sub_pmf p q).mul_left 2).tsum_sub (p.summable.sub q.summable),
      tsum_mul_left, p.summable.tsum_sub q.summable, p.tsum_one, q.tsum_one, sub_self, sub_zero]
  ring

lemma tvDist_eq_one_sub_tsum_min {β : Type*} (p q : GroupPMF β) :
    tvDist p q = 1 - ∑' y : β, min (p.pmf y) (q.pmf y) := by
  rw [tvDist_eq_tsum_pos_sub]
  have h1 : ∀ y : β, max (p.pmf y - q.pmf y) 0 = p.pmf y - min (p.pmf y) (q.pmf y) := by
    intro y
    rcases le_total (p.pmf y) (q.pmf y) with h | h
    · rw [max_eq_right (by linarith), min_eq_left h, sub_self]
    · rw [max_eq_left (by linarith), min_eq_right h]
  simp_rw [h1]
  rw [p.summable.tsum_sub (summable_min_pmf p q), p.tsum_one]

lemma tvDist_symm {β : Type*} (p q : GroupPMF β) : tvDist p q = tvDist q p := by
  unfold tvDist; congr 1; refine tsum_congr fun y => abs_sub_comm _ _

lemma tvDist_nonneg {β : Type*} (p q : GroupPMF β) : 0 ≤ tvDist p q :=
  mul_nonneg (by norm_num) (tsum_nonneg fun _ => abs_nonneg _)

lemma tvDist_le_one {β : Type*} (p q : GroupPMF β) : tvDist p q ≤ 1 := by
  rw [tvDist_eq_one_sub_tsum_min]
  have hnn : 0 ≤ ∑' y : β, min (p.pmf y) (q.pmf y) :=
    tsum_nonneg fun y => le_min (p.nonneg y) (q.nonneg y)
  linarith

lemma groupPMF_pmf_le_one {β : Type*} (p : GroupPMF β) (y : β) : p.pmf y ≤ 1 := by
  simpa [p.tsum_one] using p.summable.le_tsum y (fun _ _ => p.nonneg _)

/-- Shifted integer PMF `(shiftPMF W s)(x) = W(x - s)`. -/
noncomputable def shiftPMF (W : GroupPMF ℤ) (s : ℤ) : GroupPMF ℤ where
  pmf x := W.pmf (x - s)
  nonneg x := W.nonneg _
  summable := (Equiv.subRight s).summable_iff.mpr W.summable
  tsum_one := by
    have h := (Equiv.subRight s).tsum_eq W.pmf
    simpa [Equiv.subRight_apply] using h.trans W.tsum_one

lemma map_add_pmf_eq_shiftPMF (W : GroupPMF ℤ) (s y : ℤ) :
    (W.map (· + s)).pmf y = (shiftPMF W s).pmf y := by
  unfold GroupPMF.map shiftPMF; dsimp only
  refine (tsum_congr fun x => ?_).trans (tsum_ite_eq (y - s) fun _ => W.pmf (y - s))
  by_cases h : x = y - s
  · subst h; simp
  · have h' : x + s ≠ y := fun heq => h (by omega)
    simp [h, h']

/-- For `β = ℤ`, `tvDist W (shiftPMF W s) = shiftTV W s`. -/
lemma tvDist_shift_eq_shiftTV (W : GroupPMF ℤ) (s : ℤ) :
    tvDist W (shiftPMF W s) = shiftTV W s := by
  unfold tvDist shiftTV
  congr 1
  refine tsum_congr fun y => by rw [map_add_pmf_eq_shiftPMF]

/-- Explicit maximal-coupling Markov kernel from `p` to `q` on any discrete alphabet `β`
    with `DecidableEq β`. -/
noncomputable def maxCouplingKernel {β : Type*} [DecidableEq β] (p q : GroupPMF β) (x : β) :
    GroupPMF β :=
  let d := tvDist p q
  if hd : d = 0 then
    GroupPMF.dirac x
  else
    let alpha : ℝ := if p.pmf x = 0 then 0 else min 1 (q.pmf x / p.pmf x)
    have halpha_nn : 0 ≤ alpha := by
      dsimp only [alpha]; split_ifs
      · exact le_refl 0
      · exact le_min zero_le_one (div_nonneg (q.nonneg x) (p.nonneg x))
    have halpha_le : alpha ≤ 1 := by
      dsimp only [alpha]; split_ifs
      · exact zero_le_one
      · exact min_le_left _ _
    have hd_pos : 0 < d := lt_of_le_of_ne (tvDist_nonneg p q) (Ne.symm hd)
    have hsum_exc : ∑' y : β, max (q.pmf y - p.pmf y) 0 = d := by
      rw [← tvDist_eq_tsum_pos_sub, tvDist_symm]
    { pmf := fun y => (if y = x then alpha else 0) + (1 - alpha) * (max (q.pmf y - p.pmf y) 0 / d)
      nonneg := fun y => add_nonneg (by split_ifs <;> linarith)
        (mul_nonneg (by linarith) (div_nonneg (le_max_right _ _) hd_pos.le))
      summable := (summable_of_ne_finset_zero (s := {x}) fun y hy => by
        simp only [Finset.mem_singleton] at hy; simp [hy]).add
        (((summable_pos_sub_pmf q p).div_const d).mul_left (1 - alpha))
      tsum_one := by
        have hs1 : Summable (fun y : β => if y = x then alpha else 0) :=
          summable_of_ne_finset_zero (s := {x}) fun y hy => by
            simp only [Finset.mem_singleton] at hy; simp [hy]
        have hs2 : Summable (fun y : β => (1 - alpha) * (max (q.pmf y - p.pmf y) 0 / d)) :=
          ((summable_pos_sub_pmf q p).div_const d).mul_left (1 - alpha)
        rw [hs1.tsum_add hs2, tsum_ite_eq, tsum_mul_left, tsum_div_const, hsum_exc, div_self hd_pos.ne', mul_one]
        ring }

lemma maxCouplingKernel_marginal {β : Type*} [DecidableEq β] (p q : GroupPMF β) (y : β) :
    ∑' x : β, p.pmf x * (maxCouplingKernel p q x).pmf y = q.pmf y := by
  unfold maxCouplingKernel
  dsimp only
  split_ifs with hd
  · -- `tvDist p q = 0`, so `p = q`!
    have hpq : ∀ z : β, p.pmf z = q.pmf z := by
      intro z
      have h0 : ∑' w : β, |p.pmf w - q.pmf w| = 0 := by
        unfold tvDist at hd; linarith
      have hge := (summable_abs_sub_pmf p q).le_tsum z (fun _ _ => abs_nonneg _)
      have habs0 : |p.pmf z - q.pmf z| = 0 := le_antisymm (by linarith) (abs_nonneg _)
      linarith [abs_eq_zero.mp habs0]
    have hrew : (fun x : β => p.pmf x * (GroupPMF.dirac x).pmf y) = fun x => if x = y then p.pmf y else 0 := by
      funext x; unfold GroupPMF.dirac; dsimp only
      by_cases h : x = y
      · subst h; simp
      · have h' : y ≠ x := Ne.symm h; simp [h, h']
    rw [hrew, tsum_ite_eq, hpq y]
  · have hd_pos : 0 < tvDist p q := lt_of_le_of_ne (tvDist_nonneg p q) (Ne.symm hd)
    have hterm : ∀ x : β, p.pmf x * ((if y = x then (if p.pmf x = 0 then 0 else min 1 (q.pmf x / p.pmf x)) else 0) +
          (1 - (if p.pmf x = 0 then 0 else min 1 (q.pmf x / p.pmf x))) * (max (q.pmf y - p.pmf y) 0 / tvDist p q)) =
        (if x = y then min (p.pmf y) (q.pmf y) else 0) +
          max (p.pmf x - q.pmf x) 0 * (max (q.pmf y - p.pmf y) 0 / tvDist p q) := by
      intro x
      have hmin : p.pmf x * (if p.pmf x = 0 then 0 else min 1 (q.pmf x / p.pmf x)) = min (p.pmf x) (q.pmf x) := by
        by_cases h0 : p.pmf x = 0
        · rw [if_pos h0, h0, mul_zero, min_eq_left (q.nonneg x)]
        · rw [if_neg h0]
          have hpos : 0 < p.pmf x := lt_of_le_of_ne (p.nonneg x) (Ne.symm h0)
          rw [mul_min_of_nonneg _ _ hpos.le, mul_one, mul_div_cancel₀ _ h0]
      have hrem : p.pmf x * (1 - (if p.pmf x = 0 then 0 else min 1 (q.pmf x / p.pmf x))) = max (p.pmf x - q.pmf x) 0 := by
        have h1 : p.pmf x * (1 - (if p.pmf x = 0 then 0 else min 1 (q.pmf x / p.pmf x))) =
            p.pmf x - min (p.pmf x) (q.pmf x) := by rw [mul_sub, mul_one, hmin]
        rw [h1]
        rcases le_total (p.pmf x) (q.pmf x) with h | h
        · rw [min_eq_left h, sub_self, max_eq_right (by linarith)]
        · rw [min_eq_right h, max_eq_left (by linarith)]
      rw [mul_add, ← mul_assoc, hrem]
      congr 1
      by_cases hxy : x = y
      · subst hxy; simp [hmin]
      · have hyx : y ≠ x := Ne.symm hxy; simp [hxy, hyx]
    simp_rw [hterm]
    have hs1 : Summable (fun x : β => if x = y then min (p.pmf y) (q.pmf y) else 0) :=
      summable_of_ne_finset_zero (s := {y}) fun x hx => by simp only [Finset.mem_singleton] at hx; simp [hx]
    have hs2 : Summable (fun x : β => max (p.pmf x - q.pmf x) 0 * (max (q.pmf y - p.pmf y) 0 / tvDist p q)) :=
      (summable_pos_sub_pmf p q).mul_right _
    rw [hs1.tsum_add hs2, tsum_ite_eq, tsum_mul_right, ← tvDist_eq_tsum_pos_sub,
        mul_div_cancel₀ _ hd_pos.ne']
    rcases le_total (p.pmf y) (q.pmf y) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring

lemma maxCouplingKernel_neq_prob {β : Type*} [DecidableEq β] (p q : GroupPMF β) :
    ∑' x : β, p.pmf x * (1 - (maxCouplingKernel p q x).pmf x) = tvDist p q := by
  unfold maxCouplingKernel
  dsimp only
  split_ifs with hd
  · have hrew : (fun x : β => p.pmf x * (1 - (GroupPMF.dirac x).pmf x)) = fun _ => 0 := by
      funext x; unfold GroupPMF.dirac; simp
    rw [hrew, tsum_zero, hd]
  · have hd_pos : 0 < tvDist p q := lt_of_le_of_ne (tvDist_nonneg p q) (Ne.symm hd)
    -- Notice: when `p x > q x`, `max (q x - p x) 0 = 0`, so `1 - K(x, x) = 1 - q x / p x = (p x - q x) / p x`;
    -- when `p x ≤ q x`, `alpha = 1` (if `p x > 0`), so `1 - K(x, x) = 0`!
    have hpt : ∀ x : β, p.pmf x * (1 - ((if x = x then (if p.pmf x = 0 then 0 else min 1 (q.pmf x / p.pmf x)) else 0) +
          (1 - (if p.pmf x = 0 then 0 else min 1 (q.pmf x / p.pmf x))) * (max (q.pmf x - p.pmf x) 0 / tvDist p q))) =
        max (p.pmf x - q.pmf x) 0 := by
      intro x
      simp only [↓reduceIte]
      by_cases h0 : p.pmf x = 0
      · rw [h0, zero_mul, zero_sub, max_eq_right (neg_nonpos.mpr (q.nonneg x))]
      · rw [if_neg h0]
        have hpos : 0 < p.pmf x := lt_of_le_of_ne (p.nonneg x) (Ne.symm h0)
        rcases le_total (p.pmf x) (q.pmf x) with h | h
        · have hge1 : 1 ≤ q.pmf x / p.pmf x := (one_le_div hpos).mpr h
          rw [min_eq_left hge1, sub_self, zero_mul, add_zero, sub_self, mul_zero, max_eq_right (by linarith)]
        · have hle1 : q.pmf x / p.pmf x ≤ 1 := (div_le_one hpos).mpr h
          rw [min_eq_right hle1, max_eq_right (by linarith : q.pmf x - p.pmf x ≤ 0), zero_div, mul_zero,
              add_zero, mul_sub, mul_one, mul_div_cancel₀ _ h0, max_eq_left (by linarith)]
    refine (tsum_congr hpt).trans (tvDist_eq_tsum_pos_sub p q).symm

/-- Finite rooted tree on a finite vertex set `V`. -/
structure RootedTree (V : Type*) [Fintype V] [DecidableEq V] where
  root : V
  parent : V → Option V
  parent_root : parent root = none
  parent_ne_none : ∀ v : V, v ≠ root → (parent v).isSome
  depth : V → ℕ
  depth_parent : ∀ v u : V, parent v = some u → depth u < depth v

/-- `isAncestor T u v` holds iff `u` lies on the unique path from `v` to `T.root`. -/
def RootedTree.isAncestor {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) (u : V) : V → Bool :=
  fun v =>
    if v = u then true
    else match h : T.parent v with
      | none => false
      | some p =>
        have _ : T.depth p < T.depth v := T.depth_parent v p h
        T.isAncestor u p
termination_by v => T.depth v

/-- Subtree (connected component of `T \ {edge(parent v, v)}` containing `v`). -/
def RootedTree.subtreeSet {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) (v : V) : Finset V :=
  Finset.univ.filter fun w => T.isAncestor v w = true

lemma RootedTree.isAncestor_self {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) (v : V) : T.isAncestor v v = true := by
  unfold RootedTree.isAncestor; simp

lemma RootedTree.isAncestor_root {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) (u : V) (hu : u ≠ T.root) : T.isAncestor u T.root = false := by
  unfold RootedTree.isAncestor
  rw [if_neg (Ne.symm hu)]
  split
  · rfl
  · rename_i p hp; rw [T.parent_root] at hp; exact absurd hp (by simp)

lemma RootedTree.isAncestor_step {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) {u v p : V} (hp : T.parent v = some p) (hne : v ≠ u) :
    T.isAncestor u v = T.isAncestor u p := by
  conv_lhs => unfold RootedTree.isAncestor
  rw [if_neg hne]
  split
  · rename_i h; rw [hp] at h; exact absurd h (by simp)
  · rename_i q hq; rw [hp] at hq; cases hq; rfl

lemma RootedTree.isAncestor_depth_le {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) {v w : V} (hanc : T.isAncestor v w = true) :
    T.depth v ≤ T.depth w := by
  induction h : T.depth w using Nat.strong_induction_on generalizing w with
  | ind d ih =>
    by_cases hvw : w = v
    · subst hvw; rw [← h]
    · cases hp' : T.parent w with
      | none =>
        unfold RootedTree.isAncestor at hanc
        rw [if_neg hvw] at hanc
        split at hanc
        · exact absurd hanc (by simp)
        · rename_i q hq; rw [hp'] at hq; exact absurd hq (by simp)
      | some q =>
        rw [T.isAncestor_step hp' hvw] at hanc
        have hlt := T.depth_parent w q hp'
        have hq := ih (T.depth q) (by omega) hanc rfl
        omega

lemma RootedTree.not_isAncestor_parent {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) {v p : V} (hp : T.parent v = some p) :
    T.isAncestor v p = false := by
  by_contra htrue
  have h1 : T.isAncestor v p = true := by cases h : T.isAncestor v p <;> simp_all
  have h2 := T.isAncestor_depth_le h1
  have h3 := T.depth_parent v p hp
  omega

/-- Key separation property on a rooted tree: if `b : V → β` satisfies `b v ≠ b w`, then
    there exists a non-root vertex `e` with `parent e = some u`, `b e ≠ b u`, and
    `T.isAncestor e v ≠ T.isAncestor e w`! -/
lemma RootedTree.exists_separating_edge {V β : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) (b : V → β) {v w : V} (hvw : b v ≠ b w) :
    ∃ e u : V, T.parent e = some u ∧ b e ≠ b u ∧ T.isAncestor e v ≠ T.isAncestor e w := by
  induction h : T.depth v + T.depth w using Nat.strong_induction_on generalizing v w with
  | ind d ih =>
    by_cases hv : v = T.root
    · subst hv
      have hw : w ≠ T.root := fun h' => hvw (by rw [h'])
      cases hp : T.parent w with
      | none => exact absurd (by simp [hp] : (T.parent w).isSome = false) (by simp [T.parent_ne_none w hw])
      | some pw =>
        by_cases hbw : b w ≠ b pw
        · refine ⟨w, pw, hp, hbw, ?_⟩
          rw [T.isAncestor_root w hw, T.isAncestor_self w]; simp
        · push_neg at hbw
          have hlt := T.depth_parent w pw hp
          obtain ⟨e, u, hpe, hbeu, hsep⟩ := ih (T.depth T.root + T.depth pw) (by omega) (by rw [← hbw]; exact hvw) rfl
          refine ⟨e, u, hpe, hbeu, ?_⟩
          by_cases hwe : w = e
          · subst hwe
            have h1 : T.isAncestor w pw = false := T.not_isAncestor_parent hp
            have h2 : T.isAncestor w T.root = false := T.isAncestor_root w hw
            exact absurd (h2.trans h1.symm) hsep
          · rwa [T.isAncestor_step hp hwe]
    · cases hp : T.parent v with
      | none => exact absurd (by simp [hp] : (T.parent v).isSome = false) (by simp [T.parent_ne_none v hv])
      | some pv =>
        by_cases hle : T.depth w ≤ T.depth v
        · have hnot_anc : T.isAncestor v w = false := by
            by_contra hne_f
            have htrue : T.isAncestor v w = true := by cases h' : T.isAncestor v w <;> simp_all
            have hdv_le := T.isAncestor_depth_le htrue
            have hwv : w = v := by
              by_contra hne_wv
              cases hpw : T.parent w with
              | none =>
                have hwr : w = T.root := by
                  by_contra hne; exact absurd (by simp [hpw] : (T.parent w).isSome = false) (by simp [T.parent_ne_none w hne])
                subst hwr; rw [T.isAncestor_root v hv] at htrue; exact absurd htrue (by simp)
              | some pw =>
                rw [T.isAncestor_step hpw hne_wv] at htrue
                have hlt := T.depth_parent w pw hpw
                have hq := T.isAncestor_depth_le htrue
                omega
            exact hvw (by rw [hwv])
          by_cases hbv : b v ≠ b pv
          · refine ⟨v, pv, hp, hbv, ?_⟩
            rw [T.isAncestor_self v, hnot_anc]; simp
          · push_neg at hbv
            have hlt := T.depth_parent v pv hp
            obtain ⟨e, u, hpe, hbeu, hsep⟩ := ih (T.depth pv + T.depth w) (by omega) (by rw [← hbv]; exact hvw) rfl
            refine ⟨e, u, hpe, hbeu, ?_⟩
            by_cases hve : v = e
            · subst hve
              have h1 : T.isAncestor v pv = false := T.not_isAncestor_parent hp
              exact absurd (h1.trans hnot_anc.symm) hsep
            · rwa [T.isAncestor_step hp hve]
        · cases hpw : T.parent w with
          | none =>
            have hwr : w = T.root := by
              by_contra hne; exact absurd (by simp [hpw] : (T.parent w).isSome = false) (by simp [T.parent_ne_none w hne])
            subst hwr
            by_cases hbv : b v ≠ b pv
            · refine ⟨v, pv, hp, hbv, ?_⟩
              rw [T.isAncestor_self v, T.isAncestor_root v hv]; simp
            · push_neg at hbv
              have hlt := T.depth_parent v pv hp
              obtain ⟨e, u, hpe, hbeu, hsep⟩ := ih (T.depth pv + T.depth T.root) (by omega) (by rw [← hbv]; exact hvw) rfl
              refine ⟨e, u, hpe, hbeu, ?_⟩
              by_cases hve : v = e
              · subst hve
                have h1 : T.isAncestor v pv = false := T.not_isAncestor_parent hp
                have h2 : T.isAncestor v T.root = false := T.isAncestor_root v hv
                exact absurd (h1.trans h2.symm) hsep
              · rwa [T.isAncestor_step hp hve]
          | some pw =>
            have hnot_anc_w : T.isAncestor w v = false := by
              by_contra hne_f
              have htrue : T.isAncestor w v = true := by cases h' : T.isAncestor w v <;> simp_all
              have := T.isAncestor_depth_le htrue
              omega
            by_cases hbw : b w ≠ b pw
            · refine ⟨w, pw, hpw, hbw, ?_⟩
              rw [hnot_anc_w, T.isAncestor_self w]; simp
            · push_neg at hbw
              have hlt := T.depth_parent w pw hpw
              obtain ⟨e, u, hpe, hbeu, hsep⟩ := ih (T.depth v + T.depth pw) (by omega) (by rw [← hbw]; exact hvw) rfl
              refine ⟨e, u, hpe, hbeu, ?_⟩
              by_cases hwe : w = e
              · subst hwe
                have h1 : T.isAncestor w pw = false := T.not_isAncestor_parent hpw
                exact absurd (hnot_anc_w.trans h1.symm) hsep
              · rwa [T.isAncestor_step hpw hwe]

/-- Mutual information `I(J; Y)` for a finite input law `J : ProbDist V` and countable-alphabet
    channel `P : V → GroupPMF β`, defined via the always-finite KL representation
    `I(J; Y) = ∑_{v : V} J(v) * ∑'_{y : β} P_v(y) * ln(P_v(y) / Q(y))`. -/
noncomputable def treeChannelMI {V β : Type*} [Fintype V] (J : ProbDist V) (P : V → GroupPMF β) : ℝ :=
  let Q : β → ℝ := fun y => ∑ w : V, J.pmf w * (P w).pmf y
  ∑ v : V, J.pmf v * ∑' y : β, if (P v).pmf y = 0 then 0 else (P v).pmf y * Real.log ((P v).pmf y / Q y)

/-- Finite-alphabet entropy of a deterministic function `f : V → α` of `J : ProbDist V`. -/
noncomputable def pushforwardEntropy {V α : Type*} [Fintype V] [DecidableEq α]
    (J : ProbDist V) (f : V → α) : ℝ :=
  ∑ a ∈ Finset.univ.image f, entTerm (∑ v ∈ Finset.univ.filter (fun v => f v = a), J.pmf v)

/-- Subadditivity of `pushforwardEntropy` for a tuple of binary indicators indexed by a `Finset`:
    `H(f(J)) ≤ ∑_{e ∈ D} h₂(P(J ∈ A_e))` whenever `f v = f w` is implied by agreeing on all `A_e` (`e ∈ D`). -/
lemma pushforwardEntropy_le_sum_binEnt {V α ι : Type*} [Fintype V] [DecidableEq α] [DecidableEq ι]
    (J : ProbDist V) (f : V → α) (D : Finset ι) (A : ι → V → Bool)
    (hdet : ∀ v w : V, (∀ e ∈ D, A e v = A e w) → f v = f w) :
    pushforwardEntropy J f ≤ ∑ e ∈ D, binEnt (∑ v ∈ Finset.univ.filter (fun v => A e v = true), J.pmf v) := by
  classical
  -- Step 1: `H(f(J)) ≤ H((A e J)_{e ∈ D})` by data processing (grouping fibers of `g : V → (D → Bool)`).
  let g : V → (D → Bool) := fun v e => A e.1 v
  have hdp : pushforwardEntropy J f ≤ pushforwardEntropy J g := by
    unfold pushforwardEntropy
    -- Every `b ∈ image g` maps to a unique `a ∈ image f` (since `g v = g w → f v = f w`),
    -- and `entTerm (∑_i p_i) ≤ ∑_i entTerm p_i` (Wait: NO! `entTerm` is CONCAVE, so `entTerm (p + q) ≤ entTerm p + entTerm q`
    -- is subadditivity of `-x log x` for `x ≥ 0`: `- (p+q) log(p+q) ≤ -p log p - q log q`!)
    have hent_subadd : ∀ (s : Finset (D → Bool)) (p : (D → Bool) → ℝ), (∀ b ∈ s, 0 ≤ p b) →
        entTerm (∑ b ∈ s, p b) ≤ ∑ b ∈ s, entTerm (p b) := by
      intro s p hp
      by_cases hsum0 : ∑ b ∈ s, p b = 0
      · rw [hsum0]; unfold entTerm; simp only [le_refl, ↓reduceIte]
        exact Finset.sum_nonneg fun b hb => by
          have hb0 : p b = 0 := le_antisymm
            (by have := Finset.single_le_sum (fun x hx => hp x hx) hb; linarith) (hp b hb)
          rw [hb0]; simp
      · have hsum_pos : 0 < ∑ b ∈ s, p b :=
          lt_of_le_of_ne (Finset.sum_nonneg fun b hb => hp b hb) (Ne.symm hsum0)
        unfold entTerm
        rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hsum_pos))]
        have hsum_neg : -(∑ b ∈ s, p b) * Real.log (∑ b ∈ s, p b) =
            ∑ b ∈ s, -(p b * Real.log (∑ x ∈ s, p x)) := by
          rw [Finset.sum_neg_distrib, ← Finset.sum_mul, neg_mul]
        rw [hsum_neg]
        refine Finset.sum_le_sum fun b hb => ?_
        by_cases hb0 : p b = 0
        · simp [hb0]
        · have hb_pos : 0 < p b := lt_of_le_of_ne (hp b hb) (Ne.symm hb0)
          rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hb_pos))]
          have hle : p b ≤ ∑ x ∈ s, p x := Finset.single_le_sum (fun x hx => hp x hx) hb
          have hlog : Real.log (p b) ≤ Real.log (∑ x ∈ s, p x) := Real.log_le_log hb_pos hle
          nlinarith
    -- Group `Finset.univ.image g` by `f`:
    have hmap : ∀ b ∈ Finset.univ.image g, ∃ a ∈ Finset.univ.image f,
        ∀ v : V, g v = b → f v = a := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨v₀, _, rfl⟩
      refine ⟨f v₀, Finset.mem_image_of_mem f (Finset.mem_univ v₀), fun v hv => hdet v v₀ fun e he => ?_⟩
      exact congrFun hv ⟨e, he⟩
    choose φ hφ_mem hφ_eq using hmap
    let G : α → Finset (D → Bool) := fun a =>
      (Finset.univ.image g).filter fun b => ∀ v : V, g v = b → f v = a
    have hfiber_sum : ∀ a ∈ Finset.univ.image f,
        ∑ v ∈ Finset.univ.filter (fun v => f v = a), J.pmf v =
        ∑ b ∈ G a, ∑ v ∈ Finset.univ.filter (fun v => g v = b), J.pmf v := by
      intro a _
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, G, Finset.mem_image]
        constructor
        · intro hfv
          refine ⟨g v, ⟨⟨v, rfl⟩, fun w hw => ?_⟩, rfl⟩
          rw [← hfv]; exact hdet w v fun e he => congrFun hw ⟨e, he⟩
        · rintro ⟨b, ⟨_, hba⟩, hgv⟩
          exact hba v hgv
      · intro b₁ _ b₂ _ hne
        exact Finset.disjoint_left.mpr fun v hv₁ hv₂ => by
          simp only [Finset.mem_filter] at hv₁ hv₂
          exact hne (hv₁.2.symm.trans hv₂.2)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.image f) : Set α) G := by
      intro a₁ _ a₂ _ hne
      exact Finset.disjoint_left.mpr fun b hb₁ hb₂ => by
        simp only [G, Finset.mem_filter, Finset.mem_image] at hb₁ hb₂
        rcases hb₁.1 with ⟨v, _, rfl⟩
        exact hne ((hb₁.2 v rfl).symm.trans (hb₂.2 v rfl))
    calc ∑ a ∈ Finset.univ.image f, entTerm (∑ v ∈ Finset.univ.filter (fun v => f v = a), J.pmf v)
        = ∑ a ∈ Finset.univ.image f, entTerm (∑ b ∈ G a, ∑ v ∈ Finset.univ.filter (fun v => g v = b), J.pmf v) :=
          Finset.sum_congr rfl fun a ha => by rw [hfiber_sum a ha]
      _ ≤ ∑ a ∈ Finset.univ.image f, ∑ b ∈ G a, entTerm (∑ v ∈ Finset.univ.filter (fun v => g v = b), J.pmf v) :=
          Finset.sum_le_sum fun a _ => hent_subadd (G a) _ fun b _ => Finset.sum_nonneg fun v _ => J.nonneg v
      _ = ∑ b ∈ (Finset.univ.image f).biUnion G, entTerm (∑ v ∈ Finset.univ.filter (fun v => g v = b), J.pmf v) :=
          (Finset.sum_biUnion hdisj).symm
      _ = ∑ b ∈ Finset.univ.image g, entTerm (∑ v ∈ Finset.univ.filter (fun v => g v = b), J.pmf v) := by
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext b
          simp only [Finset.mem_biUnion, G, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨_, _, hb, _⟩; exact hb
          · rintro ⟨v, rfl⟩
            exact ⟨f v, ⟨v, rfl⟩, ⟨v, rfl⟩, fun w hw => hdet w v fun e he => congrFun hw ⟨e, he⟩⟩
  -- Step 2: Subadditivity `H((A e J)_{e ∈ D}) ≤ ∑_{e ∈ D} h₂(P(J ∈ A_e))` by induction on `D`!
  have hsub : ∀ (S : Finset ι),
      pushforwardEntropy J (fun v (e : S) => A e.1 v) ≤
      ∑ e ∈ S, binEnt (∑ v ∈ Finset.univ.filter (fun v => A e v = true), J.pmf v) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      unfold pushforwardEntropy
      simp only [Finset.sum_empty]
      -- `Finset.univ.image (fun _ (e : (∅ : Finset ι)) => ...)` has size ≤ 1, with total mass 1, so `entTerm 1 = 0`!
      by_cases hV : Nonempty V
      · rcases hV with ⟨v₀⟩
        have himg : Finset.univ.image (fun v (e : (∅ : Finset ι)) => A e.1 v) = {fun e => A e.1 v₀} := by
          ext b; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨v, rfl⟩; funext e; exact absurd e.2 (Finset.notMem_empty _)
          · rintro rfl; exact ⟨v₀, rfl⟩
        rw [himg, Finset.sum_singleton]
        have hfilt : Finset.univ.filter (fun v : V => (fun e : (∅ : Finset ι) => A e.1 v) = fun e => A e.1 v₀) = Finset.univ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          funext e; exact absurd e.2 (Finset.notMem_empty _)
        rw [hfilt, J.sum_one]; unfold entTerm; simp
      · have hemp : (Finset.univ : Finset V) = ∅ := Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hV)
        simp [hemp]
    | insert a S ha ih =>
      classical
      -- Pair subadditivity: `H(X, Y) ≤ H(X) + H(Y)` via Gibbs `∑_{x,y} p(x,y) log(p(x) p(y) / p(x,y)) ≤ 0`!
      rw [Finset.sum_insert ha]
      let f1 : V → Bool := fun v => A a v
      let f2 : V → (S → Bool) := fun v e => A e.1 v
      let f12 : V → Bool × (S → Bool) := fun v => (f1 v, f2 v)
      let T' : Finset ι := insert a S
      have heq_pair : pushforwardEntropy J (fun v (e : T') => A e.1 v) = pushforwardEntropy J f12 := by
        let φ : (T' → Bool) → Bool × (S → Bool) :=
          fun h => (h ⟨a, Finset.mem_insert_self a S⟩, fun e => h ⟨e.1, Finset.mem_insert_of_mem e.2⟩)
        have hφ_inj : Function.Injective φ := by
          intro h₁ h₂ heq
          funext ⟨e, he⟩
          rcases Finset.mem_insert.mp he with rfl | heS
          · exact congrArg Prod.fst heq
          · exact congrFun (congrArg Prod.snd heq) ⟨e, heS⟩
        have hcomp : f12 = φ ∘ (fun v (e : T') => A e.1 v) := rfl
        unfold pushforwardEntropy
        rw [hcomp, Finset.image_comp, Finset.sum_image (fun x _ y _ h => hφ_inj h)]
        refine Finset.sum_congr rfl fun b _ => ?_
        congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
        ext v; simp [hφ_inj.eq_iff]
      -- Second, `pushforwardEntropy J f12 ≤ pushforwardEntropy J f1 + pushforwardEntropy J f2`!
      have hpair_sub : pushforwardEntropy J f12 ≤ pushforwardEntropy J f1 + pushforwardEntropy J f2 := by
        let p1 : Bool → ℝ := fun x => ∑ v ∈ Finset.univ.filter (fun v => f1 v = x), J.pmf v
        let p2 : (S → Bool) → ℝ := fun y => ∑ v ∈ Finset.univ.filter (fun v => f2 v = y), J.pmf v
        let p12 : Bool × (S → Bool) → ℝ := fun xy => ∑ v ∈ Finset.univ.filter (fun v => f12 v = xy), J.pmf v
        have hp12_nn : ∀ xy, 0 ≤ p12 xy := fun xy => Finset.sum_nonneg fun v _ => J.nonneg v
        have hmarg1 : ∀ x : Bool, p1 x = ∑ y ∈ Finset.univ.image f2, p12 (x, y) := by
          intro x
          rw [← Finset.sum_biUnion]
          · refine Finset.sum_congr ?_ fun _ _ => rfl
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image, f12, Prod.mk.injEq]
            exact ⟨fun hx => ⟨f2 v, ⟨v, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
          · intro y₁ _ y₂ _ hne
            exact Finset.disjoint_left.mpr fun v hv₁ hv₂ => by
              simp only [Finset.mem_filter, f12, Prod.mk.injEq] at hv₁ hv₂
              exact hne (hv₁.2.2.symm.trans hv₂.2.2)
        have hmarg2 : ∀ y : S → Bool, p2 y = ∑ x ∈ Finset.univ.image f1, p12 (x, y) := by
          intro y
          rw [← Finset.sum_biUnion]
          · refine Finset.sum_congr ?_ fun _ _ => rfl
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image, f12, Prod.mk.injEq]
            exact ⟨fun hy => ⟨f1 v, ⟨v, rfl⟩, rfl, hy⟩, fun ⟨_, _, _, hy⟩ => hy⟩
          · intro x₁ _ x₂ _ hne
            exact Finset.disjoint_left.mpr fun v hv₁ hv₂ => by
              simp only [Finset.mem_filter, f12, Prod.mk.injEq] at hv₁ hv₂
              exact hne (hv₁.2.1.symm.trans hv₂.2.1)
        -- Sum over `Finset.univ.image f1 ×ˢ Finset.univ.image f2` of `p12(x,y) * log(p1(x) * p2(y) / p12(x,y)) ≤ 0`!
        have hgibbs : ∑ xy ∈ (Finset.univ.image f1) ×ˢ (Finset.univ.image f2),
            (if p12 xy = 0 then 0 else p12 xy * Real.log (p1 xy.1 * p2 xy.2 / p12 xy)) ≤
            ∑ xy ∈ (Finset.univ.image f1) ×ˢ (Finset.univ.image f2), (p1 xy.1 * p2 xy.2 - p12 xy) := by
          refine Finset.sum_le_sum fun xy hxy => ?_
          by_cases h0 : p12 xy = 0
          · rw [if_pos h0, h0, sub_zero]
            exact mul_nonneg (Finset.sum_nonneg fun v _ => J.nonneg v) (Finset.sum_nonneg fun v _ => J.nonneg v)
          · rw [if_neg h0]
            have hpos : 0 < p12 xy := lt_of_le_of_ne (hp12_nn xy) (Ne.symm h0)
            have hp1_ge : p12 xy ≤ p1 xy.1 := by
              rw [hmarg1]
              exact Finset.single_le_sum (fun y _ => hp12_nn (xy.1, y)) (Finset.mem_product.mp hxy).2
            have hp2_ge : p12 xy ≤ p2 xy.2 := by
              rw [hmarg2]
              exact Finset.single_le_sum (fun x _ => hp12_nn (x, xy.2)) (Finset.mem_product.mp hxy).1
            have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos (lt_of_lt_of_le hpos hp1_ge) (lt_of_lt_of_le hpos hp2_ge)) hpos)
            have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
            have hEq : p12 xy * (p1 xy.1 * p2 xy.2 / p12 xy - 1) = p1 xy.1 * p2 xy.2 - p12 xy := by
              field_simp [hpos.ne']
            linarith
        have hRHS_zero : ∑ xy ∈ (Finset.univ.image f1) ×ˢ (Finset.univ.image f2), (p1 xy.1 * p2 xy.2 - p12 xy) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_product, ← Finset.sum_mul_sum]
          have hsum1 : ∑ x ∈ Finset.univ.image f1, p1 x = 1 := by
            rw [← Finset.sum_biUnion]
            · have hU : (Finset.univ.image f1).biUnion (fun x => Finset.univ.filter (fun v => f1 v = x)) = Finset.univ := by
                ext v; simp
              rw [hU, J.sum_one]
            · intro x₁ _ x₂ _ hne; exact Finset.disjoint_left.mpr fun v h1 h2 => by
                simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
          have hsum2 : ∑ y ∈ Finset.univ.image f2, p2 y = 1 := by
            rw [← Finset.sum_biUnion]
            · have hU : (Finset.univ.image f2).biUnion (fun y => Finset.univ.filter (fun v => f2 v = y)) = Finset.univ := by
                ext v; simp
              rw [hU, J.sum_one]
            · intro y₁ _ y₂ _ hne; exact Finset.disjoint_left.mpr fun v h1 h2 => by
                simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
          have hsum12 : ∑ xy ∈ (Finset.univ.image f1) ×ˢ (Finset.univ.image f2), p12 xy = 1 := by
            rw [Finset.sum_product]
            simp_rw [← hmarg1]; exact hsum1
          rw [hsum1, hsum2, hsum12]; ring
        have hLHS_eq : ∑ xy ∈ (Finset.univ.image f1) ×ˢ (Finset.univ.image f2),
              (if p12 xy = 0 then 0 else p12 xy * Real.log (p1 xy.1 * p2 xy.2 / p12 xy)) =
            pushforwardEntropy J f12 - pushforwardEntropy J f1 - pushforwardEntropy J f2 := by
          have hsplit : ∀ xy ∈ (Finset.univ.image f1) ×ˢ (Finset.univ.image f2),
              (if p12 xy = 0 then 0 else p12 xy * Real.log (p1 xy.1 * p2 xy.2 / p12 xy)) =
              entTerm (p12 xy) + p12 xy * (if p1 xy.1 = 0 then 0 else Real.log (p1 xy.1)) +
                p12 xy * (if p2 xy.2 = 0 then 0 else Real.log (p2 xy.2)) := by
            intro xy hxy
            by_cases h0 : p12 xy = 0
            · simp [h0, entTerm]
            · have hpos : 0 < p12 xy := lt_of_le_of_ne (hp12_nn xy) (Ne.symm h0)
              have hp1_pos : 0 < p1 xy.1 := lt_of_lt_of_le hpos (by
                rw [hmarg1]; exact Finset.single_le_sum (fun y _ => hp12_nn (xy.1, y)) (Finset.mem_product.mp hxy).2)
              have hp2_pos : 0 < p2 xy.2 := lt_of_lt_of_le hpos (by
                rw [hmarg2]; exact Finset.single_le_sum (fun x _ => hp12_nn (x, xy.2)) (Finset.mem_product.mp hxy).1)
              rw [if_neg h0, if_neg hp1_pos.ne', if_neg hp2_pos.ne',
                  Real.log_div (mul_pos hp1_pos hp2_pos).ne' hpos.ne', Real.log_mul hp1_pos.ne' hp2_pos.ne']
              unfold entTerm
              rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hpos))]
              ring
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
          have hT1 : ∑ xy ∈ (Finset.univ.image f1) ×ˢ (Finset.univ.image f2), entTerm (p12 xy) = pushforwardEntropy J f12 := by
            unfold pushforwardEntropy
            refine (Finset.sum_subset (fun xy hxy => by
              rcases Finset.mem_image.mp hxy with ⟨v, _, rfl⟩
              exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem f1 (Finset.mem_univ v),
                Finset.mem_image_of_mem f2 (Finset.mem_univ v)⟩) (fun xy _ hnot => ?_)).symm
            have h0 : p12 xy = 0 := by
              dsimp only [p12]
              refine Finset.sum_eq_zero fun v hv => ?_
              simp only [Finset.mem_filter] at hv
              exact absurd (hv.2 ▸ Finset.mem_image_of_mem f12 (Finset.mem_univ v)) hnot
            rw [h0]; unfold entTerm; simp
          have hT2 : ∑ xy ∈ (Finset.univ.image f1) ×ˢ (Finset.univ.image f2),
                p12 xy * (if p1 xy.1 = 0 then 0 else Real.log (p1 xy.1)) = -pushforwardEntropy J f1 := by
            rw [Finset.sum_product]
            simp_rw [← Finset.sum_mul, ← hmarg1]
            unfold pushforwardEntropy
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases h0 : p1 x = 0
            · change p1 x * _ = -entTerm (p1 x); rw [h0]; unfold entTerm; simp
            · have hpos : 0 < p1 x := lt_of_le_of_ne (Finset.sum_nonneg fun v _ => J.nonneg v) (Ne.symm h0)
              rw [if_neg h0]; unfold entTerm
              rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hpos))]; ring
          have hT3 : ∑ xy ∈ (Finset.univ.image f1) ×ˢ (Finset.univ.image f2),
                p12 xy * (if p2 xy.2 = 0 then 0 else Real.log (p2 xy.2)) = -pushforwardEntropy J f2 := by
            rw [Finset.sum_product_right]
            simp_rw [← Finset.sum_mul, ← hmarg2]
            unfold pushforwardEntropy
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases h0 : p2 y = 0
            · change p2 y * _ = -entTerm (p2 y); rw [h0]; unfold entTerm; simp
            · have hpos : 0 < p2 y := lt_of_le_of_ne (Finset.sum_nonneg fun v _ => J.nonneg v) (Ne.symm h0)
              rw [if_neg h0]; unfold entTerm
              rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hpos))]; ring
          rw [hT1, hT2, hT3]; ring
        linarith
      -- Third, `pushforwardEntropy J f1 = binEnt (P(A a J = true))`!
      have hf1_eq : pushforwardEntropy J f1 = binEnt (∑ v ∈ Finset.univ.filter (fun v => A a v = true), J.pmf v) := by
        unfold pushforwardEntropy binEnt
        have hcomp : ∑ v ∈ Finset.univ.filter (fun v => A a v = false), J.pmf v =
            1 - ∑ v ∈ Finset.univ.filter (fun v => A a v = true), J.pmf v := by
          have hsum := Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V => A a v = true) J.pmf
          rw [J.sum_one] at hsum
          have hf_eq : Finset.univ.filter (fun v : V => ¬ A a v = true) = Finset.univ.filter (fun v : V => A a v = false) := by
            ext v; simp
          rw [hf_eq] at hsum; linarith
        rw [← hcomp]
        have hsub_bool : Finset.univ.image f1 ⊆ {true, false} := fun b _ => by cases b <;> simp
        rw [Finset.sum_subset hsub_bool (fun b _ hnot => by
          have h0 : ∑ v ∈ Finset.univ.filter (fun v => f1 v = b), J.pmf v = 0 := by
            refine Finset.sum_eq_zero fun v hv => ?_
            simp only [Finset.mem_filter] at hv
            exact absurd (hv.2 ▸ Finset.mem_image_of_mem f1 (Finset.mem_univ v)) hnot
          rw [h0]; unfold entTerm; simp)]
        rw [Finset.sum_pair (by decide)]
      rw [heq_pair]
      linarith
  exact le_trans hdp (hsub D)

/-- Tree-coupling weight on `V → β`:
    `Q(b) = P_root(b root) * ∏_{v ≠ root} K_{parent v → v}(b (parent v), b v)`. -/
noncomputable def treeCouplingWeight {V β : Type*} [Fintype V] [DecidableEq V] [DecidableEq β]
    (T : RootedTree V) (P : V → GroupPMF β) (b : V → β) : ℝ :=
  ∏ v : V, match T.parent v with
    | none => (P v).pmf (b v)
    | some u => (maxCouplingKernel (P u) (P v) (b u)).pmf (b v)

lemma treeCouplingWeight_nonneg {V β : Type*} [Fintype V] [DecidableEq V] [DecidableEq β]
    (T : RootedTree V) (P : V → GroupPMF β) (b : V → β) :
    0 ≤ treeCouplingWeight T P b := by
  unfold treeCouplingWeight
  refine Finset.prod_nonneg fun v _ => ?_
  cases T.parent v with
  | none => exact (P v).nonneg _
  | some u => exact (maxCouplingKernel (P u) (P v) (b u)).nonneg _

/-- Auxiliary induction on prefix-closed subsets `S ⊆ V` containing `T.root` for the tree coupling:
    summability, total mass `= 1`, vertex marginals `= P v`, and edge disagreement probability `= TV(P u, P v)`. -/
private lemma treeCoupling_prefix_props {V β : Type*} [Fintype V] [DecidableEq V] [DecidableEq β]
    (T : RootedTree V) (P : V → GroupPMF β) :
    ∀ (S : Finset V) (_ : T.root ∈ S) (hclosed : ∀ v ∈ S, ∀ u : V, T.parent v = some u → u ∈ S),
      let Q : (S → β) → ℝ := fun b =>
        ∏ v : S, match h : T.parent v.1 with
          | none => (P v.1).pmf (b v)
          | some u => (maxCouplingKernel (P u) (P v.1) (b ⟨u, hclosed v.1 v.2 u h⟩)).pmf (b v)
      Summable Q ∧
      (∑' b : S → β, Q b = 1) ∧
      (∀ (v : S) (y : β), ∑' b : S → β, (if b v = y then Q b else 0) = (P v.1).pmf y) ∧
      (∀ (v : S) (u : S), T.parent v.1 = some u.1 →
        ∑' b : S → β, (if b v ≠ b u then Q b else 0) = tvDist (P u.1) (P v.1)) := by
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    intro hroot hclosed
    let Q : (S → β) → ℝ := fun b =>
      ∏ v : S, match h : T.parent v.1 with
        | none => (P v.1).pmf (b v)
        | some u => (maxCouplingKernel (P u) (P v.1) (b ⟨u, hclosed v.1 v.2 u h⟩)).pmf (b v)
    have hQ_nn : ∀ b : S → β, 0 ≤ Q b := fun b =>
      Finset.prod_nonneg fun v _ => by
        split
        · exact (P v.1).nonneg _
        · exact (maxCouplingKernel _ _ _).nonneg _
    by_cases hS1 : S = {T.root}
    · -- Base case: `S = {T.root}`!
      let e : β ≃ (S → β) :=
        { toFun := fun y _ => y
          invFun := fun b => b ⟨T.root, hroot⟩
          left_inv := fun _ => rfl
          right_inv := fun b => by
            funext ⟨v, hv⟩
            have hv' : v = T.root := by rw [hS1] at hv; exact Finset.mem_singleton.mp hv
            subst hv'; rfl }
      have hQe : ∀ y : β, Q (e y) = (P T.root).pmf y := by
        intro y
        dsimp only [Q, e]
        have huniv : (Finset.univ : Finset S) = {⟨T.root, hroot⟩} := by
          ext ⟨v, hv⟩; simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
          rw [hS1] at hv; exact Finset.mem_singleton.mp hv
        rw [huniv, Finset.prod_singleton]
        split
        · rfl
        · rename_i u hu; rw [T.parent_root] at hu; exact absurd hu (by simp)
      have hsumm : Summable Q := by
        rw [← e.summable_iff]
        exact (P T.root).summable.congr fun y => (hQe y).symm
      refine ⟨hsumm, ?_, ?_, ?_⟩
      · rw [← e.tsum_eq Q]; exact (tsum_congr hQe).trans (P T.root).tsum_one
      · intro ⟨v, hv⟩ y
        have hv' : v = T.root := by rw [hS1] at hv; exact Finset.mem_singleton.mp hv
        subst hv'
        rw [← e.tsum_eq]
        have hrew : (fun z : β => if e z ⟨T.root, hv⟩ = y then Q (e z) else 0) =
            fun z => if z = y then (P T.root).pmf y else 0 := by
          funext z
          have hez : e z ⟨T.root, hv⟩ = z := rfl
          rw [hez]
          split_ifs with h
          · subst h; exact hQe z
          · rfl
        exact (tsum_congr fun x => congrFun hrew x).trans (tsum_ite_eq _ _)
      · intro ⟨v, hv⟩ ⟨u, hu⟩ hp
        have hv' : v = T.root := by rw [hS1] at hv; exact Finset.mem_singleton.mp hv
        subst hv'; rw [T.parent_root] at hp; exact absurd hp (by simp)
    · -- Inductive step: `S` has a vertex `v_max ≠ T.root` of maximum depth in `S`!
      have hne_empty : (S.erase T.root).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hS1
        ext x; simp only [Finset.mem_singleton]
        constructor
        · intro hx
          by_contra hne
          have hmem : x ∈ S.erase T.root := Finset.mem_erase.mpr ⟨hne, hx⟩
          rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
        · rintro rfl; exact hroot
      obtain ⟨vmax, hvmax_mem, hvmax_max⟩ := Finset.exists_max_image (S.erase T.root) T.depth hne_empty
      have hvmax_ne : vmax ≠ T.root := (Finset.mem_erase.mp hvmax_mem).1
      have hvmax_S : vmax ∈ S := (Finset.mem_erase.mp hvmax_mem).2
      -- `vmax` has a parent `umax ∈ S`, and `umax ≠ vmax`, so `umax ∈ S' := S.erase vmax`!
      have hp_some : (T.parent vmax).isSome := T.parent_ne_none vmax hvmax_ne
      cases hpmax : T.parent vmax with
      | none => simp [hpmax] at hp_some
      | some umax =>
        have humax_S : umax ∈ S := hclosed vmax hvmax_S umax hpmax
        have humax_ne : umax ≠ vmax := by
          intro h; subst h; exact lt_irrefl _ (T.depth_parent _ _ hpmax)
        let S' : Finset V := S.erase vmax
        have hS'_card : S'.card < k := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hvmax_S
        have hroot' : T.root ∈ S' := Finset.mem_erase.mpr ⟨Ne.symm hvmax_ne, hroot⟩
        have hclosed' : ∀ v ∈ S', ∀ u : V, T.parent v = some u → u ∈ S' := by
          intro v hv u hpu
          have hvS : v ∈ S := Finset.mem_of_mem_erase hv
          have huS : u ∈ S := hclosed v hvS u hpu
          refine Finset.mem_erase.mpr ⟨?_, huS⟩
          intro huv; subst huv
          -- If `T.parent v = some vmax`, then `depth vmax < depth v`, contradicting maximality of `vmax`!
          have hv_ne : v ≠ T.root := by intro h; subst h; rw [T.parent_root] at hpu; simp at hpu
          have hle := hvmax_max v (Finset.mem_erase.mpr ⟨hv_ne, hvS⟩)
          have hlt := T.depth_parent v u hpu
          omega
        have humax_S' : umax ∈ S' := Finset.mem_erase.mpr ⟨humax_ne, humax_S⟩
        obtain ⟨hQ'_summ, hQ'_one, hQ'_marg, hQ'_neq⟩ := ih S'.card hS'_card S' rfl hroot' hclosed'
        let Q' : (S' → β) → ℝ := fun b' =>
          ∏ v : S', match h : T.parent v.1 with
            | none => (P v.1).pmf (b' v)
            | some u => (maxCouplingKernel (P u) (P v.1) (b' ⟨u, hclosed' v.1 v.2 u h⟩)).pmf (b' v)
        -- Bijection `e : (S' → β) × β ≃ (S → β)` splitting off `vmax`!
        let e : (S' → β) × β ≃ (S → β) :=
          { toFun := fun p v =>
              if h : v.1 = vmax then p.2 else p.1 ⟨v.1, Finset.mem_erase.mpr ⟨h, v.2⟩⟩
            invFun := fun b => (fun v => b ⟨v.1, Finset.mem_of_mem_erase v.2⟩, b ⟨vmax, hvmax_S⟩)
            left_inv := fun ⟨b', y⟩ => by
              refine Prod.ext ?_ (by simp)
              funext ⟨v, hv⟩
              have hne : v ≠ vmax := (Finset.mem_erase.mp hv).1
              simp [hne]
            right_inv := fun b => by
              funext ⟨v, hv⟩
              dsimp only
              split_ifs with h
              · subst h; rfl
              · rfl }
        -- Key factorization: `Q (e (b', y)) = Q' b' * (maxCouplingKernel (P umax) (P vmax) (b' ⟨umax, humax_S'⟩)).pmf y`!
        have hfact : ∀ (b' : S' → β) (y : β),
            Q (e (b', y)) = Q' b' * (maxCouplingKernel (P umax) (P vmax) (b' ⟨umax, humax_S'⟩)).pmf y := by
          intro b' y
          dsimp only [Q, Q']
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨vmax, hvmax_S⟩ : S)), mul_comm]
          congr 1
          · refine Finset.prod_bij (fun (v : S) (hv : v ∈ Finset.univ.erase ⟨vmax, hvmax_S⟩) =>
                (⟨v.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hv).1 (Subtype.ext h), v.2⟩⟩ : S'))
              (fun _ _ => Finset.mem_univ _)
              (fun a₁ _ a₂ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
              (fun v' _ => ⟨⟨v'.1, Finset.mem_of_mem_erase v'.2⟩,
                Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp v'.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩,
                rfl⟩)
              (fun v hv => ?_)
            have hv_ne : v.1 ≠ vmax := fun h => (Finset.mem_erase.mp hv).1 (Subtype.ext h)
            split
            · rename_i hpv; split
              · change (P v.1).pmf (if h : v.1 = vmax then y else b' ⟨v.1, _⟩) = _
                rw [dif_neg hv_ne]
              · rename_i u hu; rw [hpv] at hu; exact absurd hu (by simp)
            · rename_i u hpv; split
              · rename_i h0; rw [hpv] at h0; exact absurd h0 (by simp)
              · rename_i u' hu'; rw [hpv] at hu'; cases hu'
                have hu_ne : u ≠ vmax := (Finset.mem_erase.mp (hclosed' v.1 (Finset.mem_erase.mpr ⟨hv_ne, v.2⟩) u hpv)).1
                change (maxCouplingKernel (P u) (P v.1) (if h : u = vmax then y else b' ⟨u, _⟩)).pmf
                  (if h : v.1 = vmax then y else b' ⟨v.1, _⟩) = _
                rw [dif_neg hv_ne, dif_neg hu_ne]
          · split
            · rename_i h0; rw [hpmax] at h0; exact absurd h0 (by simp)
            · rename_i u hu; rw [hpmax] at hu; cases hu
              change (maxCouplingKernel (P umax) (P vmax) (if h : umax = vmax then y else b' ⟨umax, _⟩)).pmf
                (if h : vmax = vmax then y else b' ⟨vmax, _⟩) = _
              rw [dif_pos rfl, dif_neg humax_ne]
        -- Helper: summability on `(S' → β) × β` of `Q' b' * K(b' umax, y)`
        have hsumm_prod : Summable (fun p : (S' → β) × β => Q (e p)) := by
          refine (summable_prod_of_nonneg (fun p => hQ_nn (e p))).mpr ⟨?_, ?_⟩
          · intro b'
            simp_rw [hfact]
            exact (maxCouplingKernel (P umax) (P vmax) (b' ⟨umax, humax_S'⟩)).summable.mul_left (Q' b')
          · simp_rw [hfact, tsum_mul_left, (maxCouplingKernel _ _ _).tsum_one, mul_one]
            exact hQ'_summ
        have hsumm : Summable Q := (e.summable_iff).mp hsumm_prod
        have hone : ∑' b : S → β, Q b = 1 := by
          rw [← e.tsum_eq, hsumm_prod.tsum_prod]
          simp_rw [hfact, tsum_mul_left, (maxCouplingKernel _ _ _).tsum_one, mul_one]
          exact hQ'_one
        refine ⟨hsumm, hone, ?_, ?_⟩
        · -- Marginals for `v : S`!
          intro v y
          rw [← e.tsum_eq]
          have hsumm_ind : Summable (fun p : (S' → β) × β => if e p v = y then Q (e p) else 0) :=
            Summable.of_nonneg_of_le (fun p => by split_ifs <;> [exact hQ_nn _; exact le_refl 0])
              (fun p => by split_ifs <;> [exact le_refl _; exact hQ_nn _]) hsumm_prod
          rw [hsumm_ind.tsum_prod]
          by_cases hvm : v.1 = vmax
          · -- `v = vmax`: sum over `y'` first (collapses to `y`), then group by `b' umax`!
            have hinner : ∀ b' : S' → β,
                (∑' z : β, if e (b', z) v = y then Q (e (b', z)) else 0) =
                Q' b' * (maxCouplingKernel (P umax) (P vmax) (b' ⟨umax, humax_S'⟩)).pmf y := by
              intro b'
              have hrew : (fun z : β => if e (b', z) v = y then Q (e (b', z)) else 0) =
                  fun z => if z = y then Q' b' * (maxCouplingKernel (P umax) (P vmax) (b' ⟨umax, humax_S'⟩)).pmf y else 0 := by
                funext z
                have hez : e (b', z) v = z := by dsimp only [e]; exact dif_pos hvm
                rw [hez]
                split_ifs with h
                · subst h; exact hfact b' z
                · rfl
              exact (tsum_congr fun x => congrFun hrew x).trans (tsum_ite_eq _ _)
            simp_rw [hinner]
            -- Fiber sum over `x = b' ⟨umax, humax_S'⟩`!
            have hfib : (∑' b' : S' → β, Q' b' * (maxCouplingKernel (P umax) (P vmax) (b' ⟨umax, humax_S'⟩)).pmf y) =
                ∑' x : β, (∑' b' : S' → β, if b' ⟨umax, humax_S'⟩ = x then Q' b' else 0) *
                  (maxCouplingKernel (P umax) (P vmax) x).pmf y := by
              have hsp : Summable (fun p : β × (S' → β) =>
                  if p.2 ⟨umax, humax_S'⟩ = p.1 then Q' p.2 * (maxCouplingKernel (P umax) (P vmax) p.1).pmf y else 0) := by
                refine (summable_prod_of_nonneg (fun p => by
                  split_ifs
                  · exact mul_nonneg (Finset.prod_nonneg fun _ _ => by split <;> [exact (P _).nonneg _; exact (maxCouplingKernel _ _ _).nonneg _])
                      ((maxCouplingKernel _ _ _).nonneg _)
                  · exact le_refl 0)).mpr ⟨?_, ?_⟩
                · intro x
                  refine Summable.of_nonneg_of_le (fun _ => by
                      split_ifs
                      · exact mul_nonneg (Finset.prod_nonneg fun _ _ => by split <;> [exact (P _).nonneg _; exact (maxCouplingKernel _ _ _).nonneg _])
                          ((maxCouplingKernel _ _ _).nonneg _)
                      · exact le_refl 0)
                    (fun b' => by
                      split_ifs
                      · exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => by split <;> [exact (P _).nonneg _; exact (maxCouplingKernel _ _ _).nonneg _])
                          (groupPMF_pmf_le_one (maxCouplingKernel _ _ _) _)
                      · exact Finset.prod_nonneg fun _ _ => by split <;> [exact (P _).nonneg _; exact (maxCouplingKernel _ _ _).nonneg _])
                    hQ'_summ
                · have hrew : ∀ x : β, (∑' b' : S' → β, if b' ⟨umax, humax_S'⟩ = x then
                        Q' b' * (maxCouplingKernel (P umax) (P vmax) x).pmf y else 0) =
                      (P umax).pmf x * (maxCouplingKernel (P umax) (P vmax) x).pmf y := by
                    intro x
                    have h1 : (fun b' : S' → β => if b' ⟨umax, humax_S'⟩ = x then
                        Q' b' * (maxCouplingKernel (P umax) (P vmax) x).pmf y else 0) =
                      fun b' => (if b' ⟨umax, humax_S'⟩ = x then Q' b' else 0) * (maxCouplingKernel (P umax) (P vmax) x).pmf y := by
                      funext b'; split_ifs <;> simp
                    rw [h1, tsum_mul_right, hQ'_marg ⟨umax, humax_S'⟩ x]
                  simp_rw [hrew]
                  exact Summable.of_nonneg_of_le (fun x => mul_nonneg ((P umax).nonneg x) ((maxCouplingKernel _ _ _).nonneg y))
                    (fun x => mul_le_of_le_one_right ((P umax).nonneg x) (groupPMF_pmf_le_one (maxCouplingKernel _ _ _) y)) (P umax).summable
              have hswap := hsp.tsum_comm' (fun x => hsp.comp_injective (Prod.mk_right_injective x))
                (fun b' => hsp.comp_injective (Prod.mk_left_injective b'))
              have hL : ∀ b' : S' → β, (∑' x : β, if b' ⟨umax, humax_S'⟩ = x then
                    Q' b' * (maxCouplingKernel (P umax) (P vmax) x).pmf y else 0) =
                  Q' b' * (maxCouplingKernel (P umax) (P vmax) (b' ⟨umax, humax_S'⟩)).pmf y := by
                intro b'
                have h1 : (fun x : β => if b' ⟨umax, humax_S'⟩ = x then
                    Q' b' * (maxCouplingKernel (P umax) (P vmax) x).pmf y else 0) =
                  fun x => if x = b' ⟨umax, humax_S'⟩ then
                    Q' b' * (maxCouplingKernel (P umax) (P vmax) (b' ⟨umax, humax_S'⟩)).pmf y else 0 := by
                  funext x; by_cases h : x = b' ⟨umax, humax_S'⟩
                  · subst h; simp
                  · have h' : b' ⟨umax, humax_S'⟩ ≠ x := Ne.symm h; simp [h, h']
                rw [h1, tsum_ite_eq]
              have hR : ∀ x : β, (∑' b' : S' → β, if b' ⟨umax, humax_S'⟩ = x then
                    Q' b' * (maxCouplingKernel (P umax) (P vmax) x).pmf y else 0) =
                  (∑' b' : S' → β, if b' ⟨umax, humax_S'⟩ = x then Q' b' else 0) *
                    (maxCouplingKernel (P umax) (P vmax) x).pmf y := by
                intro x
                rw [← tsum_mul_right]
                refine tsum_congr fun b' => by split_ifs <;> simp
              exact (tsum_congr fun b' => (hL b').symm).trans (hswap.trans (tsum_congr hR))
            rw [hfib]
            have hmarg_rew : (fun x : β => (∑' b' : S' → β, if b' ⟨umax, humax_S'⟩ = x then Q' b' else 0) *
                (maxCouplingKernel (P umax) (P vmax) x).pmf y) =
              fun x => (P umax).pmf x * (maxCouplingKernel (P umax) (P vmax) x).pmf y :=
              funext fun x => by rw [hQ'_marg ⟨umax, humax_S'⟩ x]
            rw [hmarg_rew, maxCouplingKernel_marginal, hvm]
          · -- `v ≠ vmax`: `e (b', z) v = b' v'`, so `z` sums out to `1`!
            have hinner : ∀ b' : S' → β,
                (∑' z : β, if e (b', z) v = y then Q (e (b', z)) else 0) =
                if b' ⟨v.1, Finset.mem_erase.mpr ⟨hvm, v.2⟩⟩ = y then Q' b' else 0 := by
              intro b'
              have hev : ∀ z : β, e (b', z) v = b' ⟨v.1, Finset.mem_erase.mpr ⟨hvm, v.2⟩⟩ := fun z => by
                dsimp only [e]; exact dif_neg hvm
              simp_rw [hev]
              split_ifs with h
              · simp_rw [hfact, tsum_mul_left, (maxCouplingKernel _ _ _).tsum_one, mul_one]
              · simp
            simp_rw [hinner]
            exact hQ'_marg ⟨v.1, Finset.mem_erase.mpr ⟨hvm, v.2⟩⟩ y
        · -- Edge disagreement probabilities for `(u, v)` with `T.parent v = some u`!
          intro v u hpvu
          rw [← e.tsum_eq]
          have hsumm_ind : Summable (fun p : (S' → β) × β => if e p v ≠ e p u then Q (e p) else 0) :=
            Summable.of_nonneg_of_le (fun p => by split_ifs <;> [exact hQ_nn _; exact le_refl 0])
              (fun p => by split_ifs <;> [exact le_refl _; exact hQ_nn _]) hsumm_prod
          rw [hsumm_ind.tsum_prod]
          by_cases hvm : v.1 = vmax
          · -- `v = vmax`, hence `u = umax`!
            have hum : u.1 = umax := by
              have h1 := hpvu; rw [hvm, hpmax] at h1; exact Option.some.inj h1.symm
            have hinner : ∀ b' : S' → β,
                (∑' z : β, if e (b', z) v ≠ e (b', z) u then Q (e (b', z)) else 0) =
                Q' b' * (1 - (maxCouplingKernel (P umax) (P vmax) (b' ⟨umax, humax_S'⟩)).pmf (b' ⟨umax, humax_S'⟩)) := by
              intro b'
              have hu_ne : u.1 ≠ vmax := by rw [hum]; exact humax_ne
              have hu_eq : (⟨u.1, Finset.mem_erase.mpr ⟨hu_ne, u.2⟩⟩ : S') = ⟨umax, humax_S'⟩ := Subtype.ext hum
              let x := b' ⟨umax, humax_S'⟩
              have hrew : (fun z : β => if e (b', z) v ≠ e (b', z) u then Q (e (b', z)) else 0) =
                  fun z => Q' b' * (maxCouplingKernel (P umax) (P vmax) x).pmf z -
                    (if z = x then Q' b' * (maxCouplingKernel (P umax) (P vmax) x).pmf x else 0) := by
                funext z
                have hev : e (b', z) v = z := by dsimp only [e]; exact dif_pos hvm
                have heu : e (b', z) u = x := by
                  change (if h : u.1 = vmax then z else b' ⟨u.1, Finset.mem_erase.mpr ⟨h, u.2⟩⟩) = x
                  rw [dif_neg hu_ne, hu_eq]
                rw [hev, heu]
                by_cases hz : z = x
                · subst hz; simp [hfact]
                · simp [hz, hfact, x]
              rw [hrew]
              have hs1 : Summable (fun z : β => Q' b' * (maxCouplingKernel (P umax) (P vmax) x).pmf z) :=
                (maxCouplingKernel _ _ _).summable.mul_left _
              have hs2 : Summable (fun z : β => if z = x then Q' b' * (maxCouplingKernel (P umax) (P vmax) x).pmf x else 0) :=
                summable_of_ne_finset_zero (s := {x}) fun z hz => by simp only [Finset.mem_singleton] at hz; simp [hz]
              rw [hs1.tsum_sub hs2, tsum_mul_left, (maxCouplingKernel _ _ _).tsum_one, tsum_ite_eq]
              ring
            simp_rw [hinner]
            -- Group by `x = b' ⟨umax, humax_S'⟩` just like before!
            have hfib : (∑' b' : S' → β, Q' b' * (1 - (maxCouplingKernel (P umax) (P vmax) (b' ⟨umax, humax_S'⟩)).pmf (b' ⟨umax, humax_S'⟩))) =
                ∑' x : β, (∑' b' : S' → β, if b' ⟨umax, humax_S'⟩ = x then Q' b' else 0) *
                  (1 - (maxCouplingKernel (P umax) (P vmax) x).pmf x) := by
              have hsp : Summable (fun p : β × (S' → β) =>
                  if p.2 ⟨umax, humax_S'⟩ = p.1 then Q' p.2 * (1 - (maxCouplingKernel (P umax) (P vmax) p.1).pmf p.1) else 0) := by
                refine (summable_prod_of_nonneg (fun p => by
                  split_ifs
                  · exact mul_nonneg (Finset.prod_nonneg fun _ _ => by split <;> [exact (P _).nonneg _; exact (maxCouplingKernel _ _ _).nonneg _])
                      (sub_nonneg.mpr (groupPMF_pmf_le_one (maxCouplingKernel _ _ _) _))
                  · exact le_refl 0)).mpr ⟨?_, ?_⟩
                · intro x
                  refine Summable.of_nonneg_of_le (fun _ => by
                      split_ifs
                      · exact mul_nonneg (Finset.prod_nonneg fun _ _ => by split <;> [exact (P _).nonneg _; exact (maxCouplingKernel _ _ _).nonneg _])
                          (sub_nonneg.mpr (groupPMF_pmf_le_one (maxCouplingKernel _ _ _) _))
                      · exact le_refl 0)
                    (fun b' => by
                      split_ifs
                      · exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => by split <;> [exact (P _).nonneg _; exact (maxCouplingKernel _ _ _).nonneg _])
                          (by linarith [(maxCouplingKernel (P umax) (P vmax) x).nonneg x])
                      · exact Finset.prod_nonneg fun _ _ => by split <;> [exact (P _).nonneg _; exact (maxCouplingKernel _ _ _).nonneg _])
                    hQ'_summ
                · have hrew : ∀ x : β, (∑' b' : S' → β, if b' ⟨umax, humax_S'⟩ = x then
                        Q' b' * (1 - (maxCouplingKernel (P umax) (P vmax) x).pmf x) else 0) =
                      (P umax).pmf x * (1 - (maxCouplingKernel (P umax) (P vmax) x).pmf x) := by
                    intro x
                    have h1 : (fun b' : S' → β => if b' ⟨umax, humax_S'⟩ = x then
                        Q' b' * (1 - (maxCouplingKernel (P umax) (P vmax) x).pmf x) else 0) =
                      fun b' => (if b' ⟨umax, humax_S'⟩ = x then Q' b' else 0) * (1 - (maxCouplingKernel (P umax) (P vmax) x).pmf x) := by
                      funext b'; split_ifs <;> simp
                    rw [h1, tsum_mul_right, hQ'_marg ⟨umax, humax_S'⟩ x]
                  simp_rw [hrew]
                  exact Summable.of_nonneg_of_le (fun x => mul_nonneg ((P umax).nonneg x) (sub_nonneg.mpr (groupPMF_pmf_le_one (maxCouplingKernel _ _ _) x)))
                    (fun x => mul_le_of_le_one_right ((P umax).nonneg x) (by linarith [(maxCouplingKernel (P umax) (P vmax) x).nonneg x])) (P umax).summable
              have hswap := hsp.tsum_comm' (fun x => hsp.comp_injective (Prod.mk_right_injective x))
                (fun b' => hsp.comp_injective (Prod.mk_left_injective b'))
              have hL : ∀ b' : S' → β, (∑' x : β, if b' ⟨umax, humax_S'⟩ = x then
                    Q' b' * (1 - (maxCouplingKernel (P umax) (P vmax) x).pmf x) else 0) =
                  Q' b' * (1 - (maxCouplingKernel (P umax) (P vmax) (b' ⟨umax, humax_S'⟩)).pmf (b' ⟨umax, humax_S'⟩)) := by
                intro b'
                have h1 : (fun x : β => if b' ⟨umax, humax_S'⟩ = x then
                    Q' b' * (1 - (maxCouplingKernel (P umax) (P vmax) x).pmf x) else 0) =
                  fun x => if x = b' ⟨umax, humax_S'⟩ then
                    Q' b' * (1 - (maxCouplingKernel (P umax) (P vmax) (b' ⟨umax, humax_S'⟩)).pmf (b' ⟨umax, humax_S'⟩)) else 0 := by
                  funext x; by_cases h : x = b' ⟨umax, humax_S'⟩
                  · subst h; simp
                  · have h' : b' ⟨umax, humax_S'⟩ ≠ x := Ne.symm h; simp [h, h']
                rw [h1, tsum_ite_eq]
              have hR : ∀ x : β, (∑' b' : S' → β, if b' ⟨umax, humax_S'⟩ = x then
                    Q' b' * (1 - (maxCouplingKernel (P umax) (P vmax) x).pmf x) else 0) =
                  (∑' b' : S' → β, if b' ⟨umax, humax_S'⟩ = x then Q' b' else 0) *
                    (1 - (maxCouplingKernel (P umax) (P vmax) x).pmf x) := by
                intro x
                rw [← tsum_mul_right]
                refine tsum_congr fun b' => by split_ifs <;> simp
              exact (tsum_congr fun b' => (hL b').symm).trans (hswap.trans (tsum_congr hR))
            rw [hfib]
            have hmarg_rew : (fun x : β => (∑' b' : S' → β, if b' ⟨umax, humax_S'⟩ = x then Q' b' else 0) *
                (1 - (maxCouplingKernel (P umax) (P vmax) x).pmf x)) =
              fun x => (P umax).pmf x * (1 - (maxCouplingKernel (P umax) (P vmax) x).pmf x) :=
              funext fun x => by rw [hQ'_marg ⟨umax, humax_S'⟩ x]
            rw [hmarg_rew, maxCouplingKernel_neq_prob, hvm, hum]
          · -- `v ≠ vmax`, so `u ≠ vmax` too (since `S'` is closed under `parent`), and `z` sums out!
            have hum : u.1 ≠ vmax := (Finset.mem_erase.mp (hclosed' v.1 (Finset.mem_erase.mpr ⟨hvm, v.2⟩) u.1 hpvu)).1
            have hinner : ∀ b' : S' → β,
                (∑' z : β, if e (b', z) v ≠ e (b', z) u then Q (e (b', z)) else 0) =
                if b' ⟨v.1, Finset.mem_erase.mpr ⟨hvm, v.2⟩⟩ ≠ b' ⟨u.1, Finset.mem_erase.mpr ⟨hum, u.2⟩⟩ then Q' b' else 0 := by
              intro b'
              have hev : ∀ z : β, e (b', z) v = b' ⟨v.1, Finset.mem_erase.mpr ⟨hvm, v.2⟩⟩ := fun z => by
                dsimp only [e]; exact dif_neg hvm
              have heu : ∀ z : β, e (b', z) u = b' ⟨u.1, Finset.mem_erase.mpr ⟨hum, u.2⟩⟩ := fun z => by
                dsimp only [e]; exact dif_neg hum
              simp_rw [hev, heu]
              split_ifs with h
              · simp_rw [hfact, tsum_mul_left, (maxCouplingKernel _ _ _).tsum_one, mul_one]
              · simp
            simp_rw [hinner]
            exact hQ'_neq ⟨v.1, Finset.mem_erase.mpr ⟨hvm, v.2⟩⟩ ⟨u.1, Finset.mem_erase.mpr ⟨hum, u.2⟩⟩ hpvu

/-- **Theorem 2(a) (Sharp Tree-Channel Inequality, eq. (10))**:
    For any finite rooted tree `T` on `V`, input law `J : ProbDist V`, and countable-alphabet
    channel `P : V → GroupPMF β`:
    `I(J; Y) ≤ ∑_{v ≠ root} TV(P_{parent v}, P_v) * h₂(P(J ∈ A_v))`. -/
theorem tree_channel_mi_le {V β : Type*} [Fintype V] [DecidableEq V] [DecidableEq β]
    (T : RootedTree V) (J : ProbDist V) (P : V → GroupPMF β) :
    treeChannelMI J P ≤
      ∑ v : V, match T.parent v with
        | none => 0
        | some u => tvDist (P u) (P v) * binEnt (∑ w ∈ T.subtreeSet v, J.pmf w) := by
  -- Transfer `treeCoupling_prefix_props` at `S = Finset.univ` to `V → β` via `Equiv.subtypeUnivEquiv`!
  obtain ⟨hQ_summ', hQ_one', hQ_marg', hQ_neq'⟩ :=
    treeCoupling_prefix_props T P Finset.univ (Finset.mem_univ T.root) (fun _ _ _ _ => Finset.mem_univ _)
  let eU : (V → β) ≃ ({x // x ∈ (Finset.univ : Finset V)} → β) :=
    { toFun := fun b v => b v.1
      invFun := fun b' v => b' ⟨v, Finset.mem_univ v⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let Q : (V → β) → ℝ := treeCouplingWeight T P
  have hQ_eq : ∀ b : V → β, Q b = ∏ v : {x // x ∈ (Finset.univ : Finset V)},
      match h : T.parent v.1 with
        | none => (P v.1).pmf (eU b v)
        | some u => (maxCouplingKernel (P u) (P v.1) (eU b ⟨u, Finset.mem_univ u⟩)).pmf (eU b v) := by
    intro b; unfold Q treeCouplingWeight
    have hprod := (Finset.prod_coe_sort (Finset.univ : Finset V) (fun v =>
      match T.parent v with
        | none => (P v).pmf (b v)
        | some u => (maxCouplingKernel (P u) (P v) (b u)).pmf (b v))).symm
    exact hprod.trans (Finset.prod_congr rfl fun v _ => by cases T.parent v.1 <;> rfl)
  have hQ_nn : ∀ b : V → β, 0 ≤ Q b := treeCouplingWeight_nonneg T P
  have hQ_summ : Summable Q := by
    have h := (eU.summable_iff).mpr hQ_summ'
    exact h.congr fun b => (hQ_eq b).symm
  have hQ_marg : ∀ (v : V) (y : β), ∑' b : V → β, (if b v = y then Q b else 0) = (P v).pmf y := by
    intro v y
    have h := hQ_marg' ⟨v, Finset.mem_univ v⟩ y
    rw [← eU.tsum_eq] at h
    exact (tsum_congr fun b => by
      have hev : eU b ⟨v, Finset.mem_univ v⟩ = b v := rfl
      rw [hev, hQ_eq b]).trans h
  have hQ_neq : ∀ (v u : V), T.parent v = some u →
      ∑' b : V → β, (if b v ≠ b u then Q b else 0) = tvDist (P u) (P v) := by
    intro v u hp
    have h := hQ_neq' ⟨v, Finset.mem_univ v⟩ ⟨u, Finset.mem_univ u⟩ hp
    rw [← eU.tsum_eq] at h
    exact (tsum_congr fun b => by
      have hev : eU b ⟨v, Finset.mem_univ v⟩ = b v := rfl
      have heu : eU b ⟨u, Finset.mem_univ u⟩ = b u := rfl
      rw [hev, heu, hQ_eq b]).trans h
  -- Step 1: `treeChannelMI J P ≤ ∑' b, Q b * pushforwardEntropy J b` via Gibbs inequality!
  let M : β → ℝ := fun y => ∑ w : V, J.pmf w * (P w).pmf y
  let r : (V → β) → β → ℝ := fun b y => ∑ v ∈ Finset.univ.filter (fun v => b v = y), J.pmf v
  have hr_nn : ∀ b y, 0 ≤ r b y := fun b y => Finset.sum_nonneg fun v _ => J.nonneg v
  have hM_eq : ∀ y : β, ∑' b : V → β, Q b * r b y = M y := by
    intro y
    have hrew : (fun b : V → β => Q b * r b y) = fun b => ∑ v : V, J.pmf v * (if b v = y then Q b else 0) := by
      funext b; dsimp only [r]
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [hrew, Summable.tsum_finsetSum (fun v _ => by
      refine (Summable.of_nonneg_of_le (fun b => by split_ifs <;> [exact hQ_nn b; exact le_refl 0])
        (fun b => by split_ifs <;> [exact le_refl _; exact hQ_nn b]) hQ_summ).mul_left _)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [tsum_mul_left, hQ_marg v y]
  have hstep1 : treeChannelMI J P ≤ ∑' b : V → β, Q b * pushforwardEntropy J b := by
    -- Express `pushforwardEntropy J b = ∑ v, J.pmf v * (if r b (b v) = 0 then 0 else -Real.log (r b (b v)))`!
    have hpf_eq : ∀ b : V → β, pushforwardEntropy J b =
        ∑ v : V, J.pmf v * (if r b (b v) = 0 then 0 else -Real.log (r b (b v))) := by
      intro b
      unfold pushforwardEntropy
      have hpart : ∑ v : V, J.pmf v * (if r b (b v) = 0 then 0 else -Real.log (r b (b v))) =
          ∑ a ∈ Finset.univ.image b, ∑ v ∈ Finset.univ.filter (fun v => b v = a),
            J.pmf v * (if r b (b v) = 0 then 0 else -Real.log (r b (b v))) := by
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext v; simp
        · intro a₁ _ a₂ _ hne; exact Finset.disjoint_left.mpr fun v h1 h2 => by
            simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
      rw [hpart]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hconst : ∑ v ∈ Finset.univ.filter (fun v => b v = a),
            J.pmf v * (if r b (b v) = 0 then 0 else -Real.log (r b (b v))) =
          (r b a) * (if r b a = 0 then 0 else -Real.log (r b a)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v hv => ?_
        simp only [Finset.mem_filter] at hv; rw [hv.2]
      rw [hconst]
      by_cases h0 : r b a = 0
      · change entTerm (r b a) = _; rw [h0]; unfold entTerm; simp
      · have hpos : 0 < r b a := lt_of_le_of_ne (hr_nn b a) (Ne.symm h0)
        rw [if_neg h0]; unfold entTerm
        rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hpos))]; ring
    -- Notice `0 ≤ pushforwardEntropy J b ≤ Real.log (Fintype.card V)` (bounded!), so `Q b * pushforwardEntropy J b` is summable!
    have hpf_bdd : ∀ b : V → β, 0 ≤ pushforwardEntropy J b ∧ pushforwardEntropy J b ≤ Real.log (Fintype.card V) := by
      intro b
      constructor
      · unfold pushforwardEntropy
        refine Finset.sum_nonneg fun a _ => entTerm_nonneg (Finset.sum_nonneg fun _ _ => J.nonneg _) ?_
        calc ∑ v ∈ Finset.univ.filter (fun v => b v = a), J.pmf v ≤ ∑ v : V, J.pmf v :=
              Finset.sum_le_univ_sum_of_nonneg J.nonneg
          _ = 1 := J.sum_one
      · by_cases hV : Fintype.card V = 0
        · have hemp : (Finset.univ : Finset V) = ∅ := Finset.card_eq_zero.mp hV
          unfold pushforwardEntropy; simp [hemp, hV]
        · have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
          have hcard_le : ((Finset.univ.image b).card : ℝ) ≤ Fintype.card V := by
            exact_mod_cast Finset.card_image_le
          have hsum_r : ∑ a ∈ Finset.univ.image b, r b a = 1 := by
            rw [← Finset.sum_biUnion]
            · have hU : (Finset.univ.image b).biUnion (fun a => Finset.univ.filter (fun v => b v = a)) = Finset.univ := by
                ext v; simp
              rw [hU, J.sum_one]
            · intro a₁ _ a₂ _ hne; exact Finset.disjoint_left.mpr fun v h1 h2 => by
                simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
          have hle : ∑ a ∈ Finset.univ.image b, (entTerm (r b a) - r b a * Real.log (Fintype.card V)) ≤ 0 := by
            calc ∑ a ∈ Finset.univ.image b, (entTerm (r b a) - r b a * Real.log (Fintype.card V))
                ≤ ∑ a ∈ Finset.univ.image b, (1 / (Fintype.card V : ℝ) - r b a) := by
                  refine Finset.sum_le_sum fun a _ => ?_
                  by_cases h0 : r b a = 0
                  · rw [h0]; unfold entTerm; simp
                  · have hpos : 0 < r b a := lt_of_le_of_ne (hr_nn b a) (Ne.symm h0)
                    unfold entTerm
                    rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hpos))]
                    have hlog := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < 1 / Fintype.card V) hpos)
                    rw [Real.log_div (by positivity) hpos.ne', Real.log_div one_ne_zero hVpos.ne', Real.log_one, zero_sub] at hlog
                    have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
                    have hEq : r b a * (1 / (Fintype.card V : ℝ) / r b a - 1) = 1 / (Fintype.card V : ℝ) - r b a := by
                      field_simp [hpos.ne', hVpos.ne']
                    linarith
              _ = ((Finset.univ.image b).card : ℝ) / (Fintype.card V : ℝ) - 1 := by
                  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum_r]; ring
              _ ≤ 0 := by rw [sub_nonpos, div_le_one hVpos]; exact hcard_le
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_r, one_mul] at hle
          unfold pushforwardEntropy; linarith
    -- For each `v : V` with `J.pmf v > 0`, show:
    -- `∑' y, (if P v y = 0 then 0 else P v y * log (P v y / M y)) ≤ ∑' b, Q b * (if r b (b v) = 0 then 0 else -log (r b (b v)))`!
    have hper_v : ∀ v : V, 0 < J.pmf v →
        (∑' y : β, if (P v).pmf y = 0 then 0 else (P v).pmf y * Real.log ((P v).pmf y / M y)) ≤
        ∑' b : V → β, Q b * (if r b (b v) = 0 then 0 else -Real.log (r b (b v))) := by
      intro v hv_pos
      have hr_ge : ∀ b : V → β, J.pmf v ≤ r b (b v) := fun b =>
        Finset.single_le_sum (fun w _ => J.nonneg w) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩)
      have hr_pos : ∀ b : V → β, 0 < r b (b v) := fun b => lt_of_lt_of_le hv_pos (hr_ge b)
      have hlog_bdd : ∀ b : V → β, 0 ≤ -Real.log (r b (b v)) ∧ -Real.log (r b (b v)) ≤ -Real.log (J.pmf v) := by
        intro b
        have hr1 : r b (b v) ≤ 1 := by
          calc r b (b v) ≤ ∑ w : V, J.pmf w := Finset.sum_le_univ_sum_of_nonneg J.nonneg
            _ = 1 := J.sum_one
        exact ⟨neg_nonneg.mpr (Real.log_nonpos (hr_pos b).le hr1),
          neg_le_neg (Real.log_le_log hv_pos (hr_ge b))⟩
      -- Decompose RHS over `y = b v`!
      have hRHS_split : (∑' b : V → β, Q b * (if r b (b v) = 0 then 0 else -Real.log (r b (b v)))) =
          ∑' y : β, ∑' b : V → β, if b v = y then Q b * (-Real.log (r b y)) else 0 := by
        have hsp : Summable (fun p : β × (V → β) => if p.2 v = p.1 then Q p.2 * (-Real.log (r p.2 p.1)) else 0) := by
          refine (summable_prod_of_nonneg (fun p => by
            split_ifs with h
            · rw [← h]; exact mul_nonneg (hQ_nn p.2) (hlog_bdd p.2).1
            · exact le_refl 0)).mpr ⟨?_, ?_⟩
          · intro y
            refine Summable.of_nonneg_of_le (fun b => by
                split_ifs with h
                · rw [← h]; exact mul_nonneg (hQ_nn b) (hlog_bdd b).1
                · exact le_refl 0)
              (fun b => by
                split_ifs with h
                · rw [← h]; exact mul_le_mul_of_nonneg_left (hlog_bdd b).2 (hQ_nn b)
                · exact mul_nonneg (hQ_nn b) (le_trans (hlog_bdd b).1 (hlog_bdd b).2))
              (hQ_summ.mul_right _)
          · refine Summable.of_nonneg_of_le (fun y => tsum_nonneg fun b => by
                split_ifs with h
                · rw [← h]; exact mul_nonneg (hQ_nn b) (hlog_bdd b).1
                · exact le_refl 0)
              (fun y => by
                have h1 : (∑' b : V → β, if b v = y then Q b * (-Real.log (r b y)) else 0) ≤
                    (∑' b : V → β, if b v = y then Q b else 0) * (-Real.log (J.pmf v)) := by
                  rw [← tsum_mul_right]
                  have hs1 : Summable (fun b : V → β => if b v = y then Q b * (-Real.log (r b y)) else 0) :=
                    Summable.of_nonneg_of_le (fun b => by
                        split_ifs with h
                        · rw [← h]; exact mul_nonneg (hQ_nn b) (hlog_bdd b).1
                        · exact le_refl 0)
                      (fun b => by
                        split_ifs with h
                        · rw [← h]; exact mul_le_mul_of_nonneg_left (hlog_bdd b).2 (hQ_nn b)
                        · exact mul_nonneg (hQ_nn b) (le_trans (hlog_bdd b).1 (hlog_bdd b).2))
                      (hQ_summ.mul_right _)
                  have hs2 : Summable (fun b : V → β => (if b v = y then Q b else 0) * (-Real.log (J.pmf v))) :=
                    (Summable.of_nonneg_of_le (fun b => by split_ifs <;> [exact hQ_nn b; exact le_refl 0])
                      (fun b => by split_ifs <;> [exact le_refl _; exact hQ_nn b]) hQ_summ).mul_right _
                  exact hs1.tsum_le_tsum (fun b => by
                    split_ifs with h
                    · rw [← h]; exact mul_le_mul_of_nonneg_left (hlog_bdd b).2 (hQ_nn b)
                    · simp) hs2
                rwa [hQ_marg v y] at h1)
              ((P v).summable.mul_right _)
        have hswap := hsp.tsum_comm' (fun y => hsp.comp_injective (Prod.mk_right_injective y))
          (fun b => hsp.comp_injective (Prod.mk_left_injective b))
        have hL : ∀ b : V → β, Q b * (if r b (b v) = 0 then 0 else -Real.log (r b (b v))) =
            ∑' y : β, if b v = y then Q b * (-Real.log (r b y)) else 0 := fun b => by
          rw [if_neg (hr_pos b).ne']
          have hrew : (fun y : β => if b v = y then Q b * (-Real.log (r b y)) else 0) =
              fun y => if y = b v then Q b * (-Real.log (r b (b v))) else 0 := by
            funext y; by_cases h : y = b v
            · subst h; simp
            · have h' : b v ≠ y := Ne.symm h; simp [h, h']
          exact ((tsum_congr fun x => congrFun hrew x).trans (tsum_ite_eq (b v) fun _ => Q b * (-Real.log (r b (b v))))).symm
        exact (tsum_congr hL).trans hswap
      rw [hRHS_split]
      -- Compare term-by-term for each `y : β`!
      have hs_lhs : Summable (fun y : β => if (P v).pmf y = 0 then 0 else (P v).pmf y * Real.log ((P v).pmf y / M y)) := by
        have hM_summ : Summable M := Summable.of_nonneg_of_le (fun y => Finset.sum_nonneg fun w _ => mul_nonneg (J.nonneg w) ((P w).nonneg y))
          (fun _ => le_refl _) (summable_sum fun w _ => (P w).summable.mul_left _)
        refine Summable.of_norm_bounded (hM_summ.add ((P v).summable.mul_right (-Real.log (J.pmf v)))) fun y => ?_
        by_cases h0 : (P v).pmf y = 0
        · rw [if_pos h0, norm_zero]
          exact add_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (J.nonneg w) ((P w).nonneg y))
            (mul_nonneg ((P v).nonneg y) (neg_nonneg.mpr (Real.log_nonpos hv_pos.le (by
              calc J.pmf v ≤ ∑ w : V, J.pmf w := Finset.single_le_sum (fun w _ => J.nonneg w) (Finset.mem_univ v)
                _ = 1 := J.sum_one))))
        · rw [if_neg h0, Real.norm_eq_abs, abs_mul, abs_of_nonneg ((P v).nonneg y)]
          have hp_pos : 0 < (P v).pmf y := lt_of_le_of_ne ((P v).nonneg y) (Ne.symm h0)
          have hM_ge : J.pmf v * (P v).pmf y ≤ M y :=
            Finset.single_le_sum (fun w _ => mul_nonneg (J.nonneg w) ((P w).nonneg y)) (Finset.mem_univ v)
          have hM_pos : 0 < M y := lt_of_lt_of_le (mul_pos hv_pos hp_pos) hM_ge
          rcases le_total ((P v).pmf y) (M y) with hle | hge
          · rw [abs_of_nonpos (Real.log_nonpos (div_nonneg hp_pos.le hM_pos.le) ((div_le_one hM_pos).mpr hle))]
            have hlog := Real.log_le_sub_one_of_pos (div_pos hM_pos hp_pos)
            rw [Real.log_div hM_pos.ne' hp_pos.ne'] at hlog
            rw [Real.log_div hp_pos.ne' hM_pos.ne']
            have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
            have hEq : (P v).pmf y * (M y / (P v).pmf y - 1) = M y - (P v).pmf y := by field_simp [hp_pos.ne']
            have hnn : 0 ≤ (P v).pmf y * (-Real.log (J.pmf v)) :=
              mul_nonneg hp_pos.le (neg_nonneg.mpr (Real.log_nonpos hv_pos.le (by
                calc J.pmf v ≤ ∑ w : V, J.pmf w := Finset.single_le_sum (fun w _ => J.nonneg w) (Finset.mem_univ v)
                  _ = 1 := J.sum_one)))
            linarith
          · rw [abs_of_nonneg (Real.log_nonneg ((one_le_div hM_pos).mpr hge))]
            have hdiv : (P v).pmf y / M y ≤ 1 / J.pmf v := by
              rw [div_le_div_iff₀ hM_pos hv_pos]; linarith
            have hlog := Real.log_le_log (div_pos hp_pos hM_pos) hdiv
            rw [Real.log_div one_ne_zero hv_pos.ne', Real.log_one, zero_sub] at hlog
            have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
            have hMnn : 0 ≤ M y := hM_pos.le
            linarith
      have hs_rhs : Summable (fun y : β => ∑' b : V → β, if b v = y then Q b * (-Real.log (r b y)) else 0) := by
        refine Summable.of_nonneg_of_le (fun y => tsum_nonneg fun b => by
            split_ifs with h
            · rw [← h]; exact mul_nonneg (hQ_nn b) (hlog_bdd b).1
            · exact le_refl 0)
          (fun y => by
            have h1 : (∑' b : V → β, if b v = y then Q b * (-Real.log (r b y)) else 0) ≤
                (∑' b : V → β, if b v = y then Q b else 0) * (-Real.log (J.pmf v)) := by
              rw [← tsum_mul_right]
              have hs1 : Summable (fun b : V → β => if b v = y then Q b * (-Real.log (r b y)) else 0) :=
                Summable.of_nonneg_of_le (fun b => by
                    split_ifs with h
                    · rw [← h]; exact mul_nonneg (hQ_nn b) (hlog_bdd b).1
                    · exact le_refl 0)
                  (fun b => by
                    split_ifs with h
                    · rw [← h]; exact mul_le_mul_of_nonneg_left (hlog_bdd b).2 (hQ_nn b)
                    · exact mul_nonneg (hQ_nn b) (le_trans (hlog_bdd b).1 (hlog_bdd b).2))
                  (hQ_summ.mul_right _)
              have hs2 : Summable (fun b : V → β => (if b v = y then Q b else 0) * (-Real.log (J.pmf v))) :=
                (Summable.of_nonneg_of_le (fun b => by split_ifs <;> [exact hQ_nn b; exact le_refl 0])
                  (fun b => by split_ifs <;> [exact le_refl _; exact hQ_nn b]) hQ_summ).mul_right _
              exact hs1.tsum_le_tsum (fun b => by
                split_ifs with h
                · rw [← h]; exact mul_le_mul_of_nonneg_left (hlog_bdd b).2 (hQ_nn b)
                · simp) hs2
            rwa [hQ_marg v y] at h1)
          ((P v).summable.mul_right _)
      refine hs_lhs.tsum_le_tsum (fun y => ?_) hs_rhs
      by_cases h0 : (P v).pmf y = 0
      · rw [if_pos h0]
        exact tsum_nonneg fun b => by
          split_ifs with h
          · rw [← h]; exact mul_nonneg (hQ_nn b) (hlog_bdd b).1
          · exact le_refl 0
      · rw [if_neg h0]
        have hp_pos : 0 < (P v).pmf y := lt_of_le_of_ne ((P v).nonneg y) (Ne.symm h0)
        have hM_ge : J.pmf v * (P v).pmf y ≤ M y :=
          Finset.single_le_sum (fun w _ => mul_nonneg (J.nonneg w) ((P w).nonneg y)) (Finset.mem_univ v)
        have hM_pos : 0 < M y := lt_of_lt_of_le (mul_pos hv_pos hp_pos) hM_ge
        -- Key Gibbs step: `P_v(y) * log(P_v(y) / M(y)) - ∑'_{b : b v = y} Q(b) * (-log r(b, y)) ≤ 0`!
        have hs_ind : Summable (fun b : V → β => if b v = y then Q b else 0) :=
          Summable.of_nonneg_of_le (fun b => by split_ifs <;> [exact hQ_nn b; exact le_refl 0])
            (fun b => by split_ifs <;> [exact le_refl _; exact hQ_nn b]) hQ_summ
        have hs_rlog : Summable (fun b : V → β => if b v = y then Q b * (-Real.log (r b y)) else 0) :=
          Summable.of_nonneg_of_le (fun b => by
              split_ifs with h
              · rw [← h]; exact mul_nonneg (hQ_nn b) (hlog_bdd b).1
              · exact le_refl 0)
            (fun b => by
              split_ifs with h
              · rw [← h]; exact mul_le_mul_of_nonneg_left (hlog_bdd b).2 (hQ_nn b)
              · exact mul_nonneg (hQ_nn b) (le_trans (hlog_bdd b).1 (hlog_bdd b).2))
            (hQ_summ.mul_right _)
        have hs_Qr : Summable (fun b : V → β => Q b * r b y) :=
          Summable.of_nonneg_of_le (fun b => mul_nonneg (hQ_nn b) (hr_nn b y))
            (fun b => mul_le_of_le_one_right (hQ_nn b) (by
              calc r b y ≤ ∑ w : V, J.pmf w := Finset.sum_le_univ_sum_of_nonneg J.nonneg
                _ = 1 := J.sum_one)) hQ_summ
        have hdiff_le : (P v).pmf y * Real.log ((P v).pmf y / M y) -
            (∑' b : V → β, if b v = y then Q b * (-Real.log (r b y)) else 0) ≤ 0 := by
          rw [← hQ_marg v y, ← tsum_mul_right, ← (hs_ind.mul_right _).tsum_sub hs_rlog]
          have hpt : ∀ b : V → β,
              (if b v = y then Q b else 0) * Real.log ((P v).pmf y / M y) -
                (if b v = y then Q b * (-Real.log (r b y)) else 0) ≤
              ((P v).pmf y / M y) * (Q b * r b y) - (if b v = y then Q b else 0) := by
            intro b
            by_cases hbv : b v = y
            · rw [if_pos hbv, if_pos hbv]
              have hrb : 0 < r b y := hbv ▸ hr_pos b
              have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos hp_pos hrb) hM_pos)
              rw [Real.log_div (mul_pos hp_pos hrb).ne' hM_pos.ne', Real.log_mul hp_pos.ne' hrb.ne'] at hlog
              rw [Real.log_div hp_pos.ne' hM_pos.ne']
              have hmul := mul_le_mul_of_nonneg_left hlog (hQ_nn b)
              have hEq : Q b * ((P v).pmf y * r b y / M y - 1) = (P v).pmf y / M y * (Q b * r b y) - Q b := by ring
              linarith
            · rw [if_neg hbv, if_neg hbv, zero_mul, sub_zero, sub_zero]
              exact mul_nonneg (div_nonneg hp_pos.le hM_pos.le) (mul_nonneg (hQ_nn b) (hr_nn b y))
          have hsum_le := ((hs_ind.mul_right _).sub hs_rlog).tsum_le_tsum hpt ((hs_Qr.mul_left _).sub hs_ind)
          rw [(hs_ind.mul_right _).tsum_sub hs_rlog, tsum_mul_right, hQ_marg v y,
              (hs_Qr.mul_left _).tsum_sub hs_ind, tsum_mul_left, hM_eq y, hQ_marg v y,
              div_mul_cancel₀ _ hM_pos.ne', sub_self] at hsum_le
          rw [(hs_ind.mul_right _).tsum_sub hs_rlog, tsum_mul_right, hQ_marg v y]
          exact hsum_le
        linarith
    -- Sum `hper_v` over `v : V` weighted by `J.pmf v`!
    unfold treeChannelMI
    calc ∑ v : V, J.pmf v * ∑' y : β, (if (P v).pmf y = 0 then 0 else (P v).pmf y * Real.log ((P v).pmf y / M y))
        ≤ ∑ v : V, J.pmf v * ∑' b : V → β, Q b * (if r b (b v) = 0 then 0 else -Real.log (r b (b v))) := by
          refine Finset.sum_le_sum fun v _ => ?_
          by_cases hv : 0 < J.pmf v
          · exact mul_le_mul_of_nonneg_left (hper_v v hv) (J.nonneg v)
          · have h0 : J.pmf v = 0 := le_antisymm (not_lt.mp hv) (J.nonneg v)
            simp [h0]
      _ = ∑' b : V → β, Q b * pushforwardEntropy J b := by
          simp_rw [← tsum_mul_left]
          rw [← Summable.tsum_finsetSum (fun v _ => by
            by_cases hv : 0 < J.pmf v
            · have hr_ge : ∀ b : V → β, J.pmf v ≤ r b (b v) := fun b =>
                Finset.single_le_sum (fun w _ => J.nonneg w) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩)
              have hr_pos : ∀ b : V → β, 0 < r b (b v) := fun b => lt_of_lt_of_le hv (hr_ge b)
              refine (Summable.of_nonneg_of_le (fun b => by
                  rw [if_neg (hr_pos b).ne']
                  exact mul_nonneg (hQ_nn b) (neg_nonneg.mpr (Real.log_nonpos (hr_pos b).le (by
                    calc r b (b v) ≤ ∑ w : V, J.pmf w := Finset.sum_le_univ_sum_of_nonneg J.nonneg
                      _ = 1 := J.sum_one))))
                (fun b => by
                  rw [if_neg (hr_pos b).ne']
                  exact mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log hv (hr_ge b))) (hQ_nn b))
                (hQ_summ.mul_right _)).mul_left _
            · have h0 : J.pmf v = 0 := le_antisymm (not_lt.mp hv) (J.nonneg v)
              simp [h0])]
          refine tsum_congr fun b => ?_
          rw [hpf_eq b, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by ring
  -- Step 2: For each `b : V → β`, apply `pushforwardEntropy_le_sum_binEnt` on `D(b) = {v | ∃ u, parent v = some u ∧ b v ≠ b u}`!
  have hstep2 : ∀ b : V → β,
      pushforwardEntropy J b ≤
        ∑ v : V, match T.parent v with
          | none => 0
          | some u => (if b v ≠ b u then 1 else 0) * binEnt (∑ w ∈ T.subtreeSet v, J.pmf w) := by
    intro b
    let D : Finset V := Finset.univ.filter fun v =>
      (match T.parent v with | none => false | some u => decide (b v ≠ b u)) = true
    have hdet : ∀ v w : V, (∀ e ∈ D, T.isAncestor e v = T.isAncestor e w) → b v = b w := by
      intro v w hagree
      by_contra hne
      obtain ⟨e, u, hpe, hbeu, hsep⟩ := T.exists_separating_edge b hne
      have heD : e ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ e, by simp [hpe, hbeu]⟩
      exact hsep (hagree e heD)
    have hle := pushforwardEntropy_le_sum_binEnt J b D (fun e w => T.isAncestor e w) hdet
    refine le_trans hle (le_of_eq ?_)
    dsimp only [D]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases T.parent v with
    | none => simp
    | some u =>
      by_cases hne : b v ≠ b u
      · simp [hne, RootedTree.subtreeSet]
      · simp [hne]
  -- Step 3: Average `hstep2` over `b ~ Q`!
  have hQ_pf_summ : Summable (fun b : V → β => Q b * pushforwardEntropy J b) := by
    -- `pushforwardEntropy J b` is bounded by `∑ v, binEnt (...)`!
    have hC : ∀ b : V → β, pushforwardEntropy J b ≤ ∑ v : V, binEnt (∑ w ∈ T.subtreeSet v, J.pmf w) := fun b =>
      le_trans (hstep2 b) (Finset.sum_le_sum fun v _ => by
        cases T.parent v with
        | none => exact binEnt_nonneg (Finset.sum_nonneg fun _ _ => J.nonneg _) (by
            calc ∑ w ∈ T.subtreeSet v, J.pmf w ≤ ∑ w : V, J.pmf w := Finset.sum_le_univ_sum_of_nonneg J.nonneg
              _ = 1 := J.sum_one)
        | some u =>
          by_cases hne : b v ≠ b u
          · simp [hne]
          · simp only [hne, ↓reduceIte, zero_mul]
            exact binEnt_nonneg (Finset.sum_nonneg fun _ _ => J.nonneg _) (by
              calc ∑ w ∈ T.subtreeSet v, J.pmf w ≤ ∑ w : V, J.pmf w := Finset.sum_le_univ_sum_of_nonneg J.nonneg
                _ = 1 := J.sum_one))
    refine Summable.of_nonneg_of_le (fun b => mul_nonneg (hQ_nn b) (by
        unfold pushforwardEntropy
        refine Finset.sum_nonneg fun a _ => entTerm_nonneg (Finset.sum_nonneg fun _ _ => J.nonneg _) (by
          calc ∑ w ∈ Finset.univ.filter (fun w => b w = a), J.pmf w ≤ ∑ w : V, J.pmf w :=
                Finset.sum_le_univ_sum_of_nonneg J.nonneg
            _ = 1 := J.sum_one)))
      (fun b => mul_le_mul_of_nonneg_left (hC b) (hQ_nn b))
      (hQ_summ.mul_right _)
  have hRHS_summ : ∀ v : V, Summable (fun b : V → β =>
      Q b * (match T.parent v with
        | none => 0
        | some u => (if b v ≠ b u then (1 : ℝ) else 0) * binEnt (∑ w ∈ T.subtreeSet v, J.pmf w))) := by
    intro v
    cases T.parent v with
    | none => simp [summable_zero]
    | some u =>
      have hrew : (fun b : V → β => Q b * ((if b v ≠ b u then (1 : ℝ) else 0) * binEnt (∑ w ∈ T.subtreeSet v, J.pmf w))) =
          fun b => (if b v ≠ b u then Q b else 0) * binEnt (∑ w ∈ T.subtreeSet v, J.pmf w) := by
        funext b; split_ifs <;> ring
      rw [hrew]
      exact (Summable.of_nonneg_of_le (fun b => by split_ifs <;> [exact hQ_nn b; exact le_refl 0])
        (fun b => by split_ifs <;> [exact le_refl _; exact hQ_nn b]) hQ_summ).mul_right _
  calc treeChannelMI J P
      ≤ ∑' b : V → β, Q b * pushforwardEntropy J b := hstep1
    _ ≤ ∑' b : V → β, ∑ v : V, Q b * (match T.parent v with
          | none => 0
          | some u => (if b v ≠ b u then (1 : ℝ) else 0) * binEnt (∑ w ∈ T.subtreeSet v, J.pmf w)) := by
        refine hQ_pf_summ.tsum_le_tsum (fun b => ?_) (summable_sum fun v _ => hRHS_summ v)
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hstep2 b) (hQ_nn b)
    _ = ∑ v : V, ∑' b : V → β, Q b * (match T.parent v with
          | none => 0
          | some u => (if b v ≠ b u then (1 : ℝ) else 0) * binEnt (∑ w ∈ T.subtreeSet v, J.pmf w)) :=
        Summable.tsum_finsetSum (fun v _ => hRHS_summ v)
    _ = ∑ v : V, match T.parent v with
          | none => 0
          | some u => tvDist (P u) (P v) * binEnt (∑ w ∈ T.subtreeSet v, J.pmf w) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        cases hp : T.parent v with
        | none => simp
        | some u =>
          have hrew : (fun b : V → β => Q b * ((if b v ≠ b u then (1 : ℝ) else 0) * binEnt (∑ w ∈ T.subtreeSet v, J.pmf w))) =
              fun b => (if b v ≠ b u then Q b else 0) * binEnt (∑ w ∈ T.subtreeSet v, J.pmf w) := by
            funext b; split_ifs <;> ring
          rw [hrew, tsum_mul_right, hQ_neq v u hp]

/-- **Theorem 2(a) equality attainment**:
    For every nonnegative edge-weight vector `d : V → ℝ` with `d T.root = 0` and `∑ v, d v ≤ 1`,
    there exists a channel `P : V → GroupPMF (Option (V × Bool))` such that
    `TV(P u, P v) = d v` for every edge `parent v = some u` and equality holds in eq. (10). -/
theorem tree_channel_mi_eq_attained {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) (J : ProbDist V) (d : V → ℝ)
    (hd_root : d T.root = 0) (hd_nn : ∀ v : V, 0 ≤ d v) (hd_sum : ∑ v : V, d v ≤ 1) :
    ∃ P : V → GroupPMF (Option (V × Bool)),
      (∀ v u : V, T.parent v = some u → tvDist (P u) (P v) = d v) ∧
      treeChannelMI J P =
        ∑ v : V, match T.parent v with
          | none => 0
          | some u => tvDist (P u) (P v) * binEnt (∑ w ∈ T.subtreeSet v, J.pmf w) := by
  let P : V → GroupPMF (Option (V × Bool)) := fun v =>
    { pmf := fun
        | none => 1 - ∑ e : V, d e
        | some (e, b) => if T.isAncestor e v = b then d e else 0
      nonneg := fun
        | none => by linarith
        | some (e, b) => by dsimp only; split_ifs <;> [exact hd_nn e; exact le_refl 0]
      summable := (hasSum_fintype _).summable
      tsum_one := by
        rw [tsum_fintype, Fintype.sum_option, Fintype.sum_prod_type]
        have hinner : ∀ e : V, ∑ b : Bool, (if T.isAncestor e v = b then d e else 0) = d e := by
          intro e; rw [Fintype.sum_bool]; cases T.isAncestor e v <;> simp
        simp_rw [hinner]; ring }
  have htv : ∀ v u : V, T.parent v = some u → tvDist (P u) (P v) = d v := by
    intro v u hp
    unfold tvDist
    rw [tsum_fintype, Fintype.sum_option, Fintype.sum_prod_type]
    simp only [P, sub_self, abs_zero, zero_add]
    have hinner : ∀ e : V, ∑ b : Bool, |(if T.isAncestor e u = b then d e else 0) -
        (if T.isAncestor e v = b then d e else 0)| = if e = v then 2 * d v else 0 := by
      intro e
      rw [Fintype.sum_bool]
      by_cases hev : e = v
      · subst hev
        rw [T.isAncestor_self e, T.not_isAncestor_parent hp]
        simp [abs_of_nonneg (hd_nn e)]; ring
      · rw [if_neg hev, T.isAncestor_step hp (Ne.symm hev)]
        simp
    simp_rw [hinner]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  refine ⟨P, htv, ?_⟩
  -- Compute `treeChannelMI J P` directly!
  let M : Option (V × Bool) → ℝ := fun y => ∑ w : V, J.pmf w * (P w).pmf y
  have hM_none : M none = 1 - ∑ e : V, d e := by
    dsimp only [M, P]; rw [← Finset.sum_mul, J.sum_one, one_mul]
  have hM_true : ∀ e : V, M (some (e, true)) = d e * (∑ w ∈ T.subtreeSet e, J.pmf w) := by
    intro e; dsimp only [M, P, RootedTree.subtreeSet]
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
  have hM_false : ∀ e : V, M (some (e, false)) = d e * (1 - ∑ w ∈ T.subtreeSet e, J.pmf w) := by
    intro e; dsimp only [M, P, RootedTree.subtreeSet]
    have hcomp : ∑ w ∈ Finset.univ.filter (fun w => T.isAncestor e w = false), J.pmf w =
        1 - ∑ w ∈ Finset.univ.filter (fun w => T.isAncestor e w = true), J.pmf w := by
      have hsum := Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : V => T.isAncestor e w = true) J.pmf
      rw [J.sum_one] at hsum
      have hf : Finset.univ.filter (fun w : V => ¬ T.isAncestor e w = true) =
          Finset.univ.filter (fun w : V => T.isAncestor e w = false) := by ext w; simp
      rw [hf] at hsum; linarith
    rw [← hcomp, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
  unfold treeChannelMI
  simp_rw [tsum_fintype, Fintype.sum_option, Fintype.sum_prod_type]
  -- The `none` term has `P v none = M none`, so `log(1) = 0`!
  have hnone_zero : ∀ v : V,
      (if (P v).pmf none = 0 then 0 else (P v).pmf none * Real.log ((P v).pmf none / M none)) = 0 := by
    intro v
    by_cases h0 : (P v).pmf none = 0
    · rw [if_pos h0]
    · rw [if_neg h0]; change (1 - ∑ e : V, d e) * Real.log ((1 - ∑ e : V, d e) / M none) = 0
      rw [hM_none, div_self (by exact h0), Real.log_one, mul_zero]
  have hnone_drop : ∀ v : V,
      J.pmf v * ((if (P v).pmf none = 0 then 0 else (P v).pmf none * Real.log ((P v).pmf none / M none)) +
        ∑ e : V, ∑ b : Bool, if (P v).pmf (some (e, b)) = 0 then 0
          else (P v).pmf (some (e, b)) * Real.log ((P v).pmf (some (e, b)) / M (some (e, b)))) =
      ∑ e : V, J.pmf v * ∑ b : Bool, if (P v).pmf (some (e, b)) = 0 then 0
          else (P v).pmf (some (e, b)) * Real.log ((P v).pmf (some (e, b)) / M (some (e, b))) := fun v => by
    rw [hnone_zero v, zero_add, Finset.mul_sum]
  change ∑ v : V, J.pmf v * ((if (P v).pmf none = 0 then 0 else (P v).pmf none * Real.log ((P v).pmf none / M none)) +
      ∑ e : V, ∑ b : Bool, if (P v).pmf (some (e, b)) = 0 then 0
        else (P v).pmf (some (e, b)) * Real.log ((P v).pmf (some (e, b)) / M (some (e, b)))) = _
  simp_rw [hnone_drop]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have he_eval : ∑ v : V, J.pmf v * ∑ b : Bool,
        (if (P v).pmf (some (e, b)) = 0 then 0 else (P v).pmf (some (e, b)) * Real.log ((P v).pmf (some (e, b)) / M (some (e, b)))) =
      d e * binEnt (∑ w ∈ T.subtreeSet e, J.pmf w) := by
    by_cases hde : d e = 0
    · rw [hde, zero_mul]
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun b _ => ?_
      dsimp only [P]; split_ifs <;> simp [hde]
    · have hde_pos : 0 < d e := lt_of_le_of_ne (hd_nn e) (Ne.symm hde)
      set p := ∑ w ∈ T.subtreeSet e, J.pmf w
      have hterm : ∀ v : V,
          J.pmf v * ∑ b : Bool, (if (P v).pmf (some (e, b)) = 0 then 0 else (P v).pmf (some (e, b)) * Real.log ((P v).pmf (some (e, b)) / M (some (e, b)))) =
          if T.isAncestor e v = true then J.pmf v * (d e * Real.log (1 / p))
          else J.pmf v * (d e * Real.log (1 / (1 - p))) := by
        intro v
        rw [Fintype.sum_bool]
        cases hanc : T.isAncestor e v
        · -- `false`:
          dsimp only [P]; simp only [hanc, Bool.false_eq_true, ↓reduceIte, zero_add]
          rw [if_neg hde, hM_false e]
          have hdiv : d e / (d e * (1 - p)) = 1 / (1 - p) := by
            by_cases h1p : 1 - p = 0
            · simp [h1p]
            · field_simp [hde, h1p]
          rw [hdiv]
        · -- `true`:
          dsimp only [P]; simp only [hanc, ↓reduceIte, add_zero]
          have hfalse : (true = false) = False := by decide
          simp only [hfalse, ↓reduceIte, add_zero]
          rw [if_neg hde, hM_true e]
          have hdiv : d e / (d e * p) = 1 / p := by
            by_cases hp0 : p = 0
            · simp [hp0]
            · field_simp [hde, hp0]
          rw [hdiv]
      simp_rw [hterm, Finset.sum_ite]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have hT : ∑ v ∈ Finset.univ.filter (fun v => T.isAncestor e v = true), J.pmf v = p := rfl
      have hF : ∑ v ∈ Finset.univ.filter (fun v => ¬ T.isAncestor e v = true), J.pmf v = 1 - p := by
        have hsum := Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V => T.isAncestor e v = true) J.pmf
        rw [J.sum_one] at hsum; linarith
      rw [hT, hF]
      unfold binEnt entTerm
      have hp_nn : 0 ≤ p := Finset.sum_nonneg fun _ _ => J.nonneg _
      have hp_le : p ≤ 1 := by
        calc p ≤ ∑ w : V, J.pmf w := Finset.sum_le_univ_sum_of_nonneg J.nonneg
          _ = 1 := J.sum_one
      have h1 : p * (d e * Real.log (1 / p)) = d e * (if p ≤ 0 then 0 else -p * Real.log p) := by
        by_cases hp0 : p = 0
        · simp [hp0]
        · have hp_pos : 0 < p := lt_of_le_of_ne hp_nn (Ne.symm hp0)
          rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hp_pos)),
              Real.log_div one_ne_zero hp_pos.ne', Real.log_one, zero_sub]; ring
      have h2 : (1 - p) * (d e * Real.log (1 / (1 - p))) = d e * (if 1 - p ≤ 0 then 0 else -(1 - p) * Real.log (1 - p)) := by
        by_cases h1p0 : 1 - p = 0
        · simp [h1p0]
        · have h1p_pos : 0 < 1 - p := lt_of_le_of_ne (by linarith) (Ne.symm h1p0)
          rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr h1p_pos)),
              Real.log_div one_ne_zero h1p_pos.ne', Real.log_one, zero_sub]; ring
      rw [h1, h2]; ring
  rw [he_eval]
  cases hp : T.parent e with
  | none =>
    have her : e = T.root := by
      by_contra hne; exact absurd (by simp [hp] : (T.parent e).isSome = false) (by simp [T.parent_ne_none e hne])
    rw [her, hd_root, zero_mul]
  | some u => dsimp only; rw [htv e u hp]

end TreeChannelPartA

section IrwinHallAndCarryPartB

/-- Irwin–Hall probability density function `f_{T_k}(x)` of the sum of `k` i.i.d. `Unif[0, 1)` variables.
    Defined recursively by convolution with `1_{[0, 1)}`. -/
noncomputable def irwinHallPDF : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, x => if 0 ≤ x ∧ x < 1 then 1 else 0
  | k + 2, x => ∫ u in (0 : ℝ)..1, irwinHallPDF (k + 1) (x - u)

/-- Irwin–Hall cumulative distribution function `F_{T_k}(x) = ∫_{-∞}^x f_{T_k}(t) dt`. -/
noncomputable def irwinHallCDF (k : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, irwinHallPDF k t

/-- Cumulative paired entropy `Cpe(F) = ∫_{-∞}^∞ h₂(F(x)) dx`. -/
noncomputable def cpe (F : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, binEnt (F x)

lemma irwinHallPDF_nonneg : ∀ (k : ℕ) (x : ℝ), 0 ≤ irwinHallPDF k x
  | 0, _ => le_refl 0
  | 1, x => by unfold irwinHallPDF; split_ifs <;> norm_num
  | k + 2, x => by
    unfold irwinHallPDF
    exact intervalIntegral.integral_nonneg (by norm_num) fun u _ => irwinHallPDF_nonneg (k + 1) (x - u)

lemma irwinHallPDF_le_one : ∀ (k : ℕ) (x : ℝ), irwinHallPDF k x ≤ 1
  | 0, _ => zero_le_one
  | 1, x => by unfold irwinHallPDF; split_ifs <;> norm_num
  | k + 2, x => by
    unfold irwinHallPDF
    by_cases hint : IntervalIntegrable (fun u : ℝ => irwinHallPDF (k + 1) (x - u)) volume 0 1
    · calc ∫ u in (0 : ℝ)..1, irwinHallPDF (k + 1) (x - u)
          ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by norm_num) hint intervalIntegrable_const
              fun u _ => irwinHallPDF_le_one (k + 1) (x - u)
        _ = 1 := by simp
    · rw [intervalIntegral.integral_undef hint]; exact zero_le_one

lemma irwinHallPDF_eq_zero_of_lt_zero : ∀ (k : ℕ) {x : ℝ}, x < 0 → irwinHallPDF k x = 0
  | 0, _, _ => rfl
  | 1, x, hx => by unfold irwinHallPDF; rw [if_neg (by intro h; linarith [h.1])]
  | k + 2, x, hx => by
    unfold irwinHallPDF
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_eq_zero_of_forall_eq_zero fun u hu =>
      irwinHallPDF_eq_zero_of_lt_zero (k + 1) (by linarith [hu.1])

lemma irwinHallPDF_eq_zero_of_ge : ∀ (k : ℕ) {x : ℝ}, (k : ℝ) ≤ x → irwinHallPDF k x = 0
  | 0, _, _ => rfl
  | 1, x, hx => by
    unfold irwinHallPDF
    have hx1 : (1 : ℝ) ≤ x := by simpa using hx
    rw [if_neg (by intro h; linarith [h.2])]
  | k + 2, x, hx => by
    unfold irwinHallPDF
    -- For `u ∈ [0, 1)`, `x - u > k + 1` (so `irwinHallPDF (k + 1) (x - u) = 0`), and `{1}` has measure 0!
    rw [intervalIntegral.integral_of_le (by norm_num)]
    have hae : ∀ᵐ u ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), irwinHallPDF (k + 1) (x - u) = 0 := by
      have hne1 : ∀ᵐ u ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), u ≠ 1 := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
        filter_upwards [compl_mem_ae_iff.mpr hnull] with u hu _
        exact hu
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1] with u hu hu1
      have hlt1 : u < 1 := lt_of_le_of_ne hu.2 hu1
      have hge : ((k + 1 : ℕ) : ℝ) ≤ x - u := by push_cast at hx ⊢; linarith
      exact irwinHallPDF_eq_zero_of_ge (k + 1) hge
    rw [integral_congr_ae hae, integral_zero]

/-- `irwinHallPDF k` is `Integrable` on `ℝ` for every `k : ℕ`, and continuous for `k ≥ 2`. -/
lemma irwinHallPDF_measurable : ∀ (k : ℕ), Measurable (irwinHallPDF k)
  | 0 => measurable_const
  | 1 => measurable_const.ite (measurableSet_Ico) measurable_const
  | k + 2 => by
    -- `x ↦ ∫ u in 0..1, f (x - u)` is continuous (in fact 1-Lipschitz!), hence measurable!
    have hind : Measurable (irwinHallPDF (k + 1)) := irwinHallPDF_measurable (k + 1)
    have hcont : Continuous (irwinHallPDF (k + 2)) := by
      -- For `x, y ∈ ℝ`, `|f(x) - f(y)| = |∫_{x-1}^x g - ∫_{y-1}^y g| ≤ 2 |x - y|` since `0 ≤ g ≤ 1`!
      refine Metric.continuous_iff.mpr fun x ε hε => ⟨ε / 2, by linarith, fun y hy => ?_⟩
      rw [Real.dist_eq] at hy ⊢
      have hint_g : Integrable (irwinHallPDF (k + 1)) volume := by
        have hsupp : ∀ t : ℝ, t ∉ Set.Icc (0 : ℝ) ((k + 1 : ℕ) : ℝ) → irwinHallPDF (k + 1) t = 0 := by
          intro t ht
          by_cases h0 : t < 0
          · exact irwinHallPDF_eq_zero_of_lt_zero (k + 1) h0
          · exact irwinHallPDF_eq_zero_of_ge (k + 1) (by
              by_contra hlt; exact ht ⟨not_lt.mp h0, le_of_not_ge hlt⟩)
        refine (integrableOn_const (C := (1 : ℝ)) (s := Set.Icc (0 : ℝ) ((k + 1 : ℕ) : ℝ))
            (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc |>.mono'
          hind.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (irwinHallPDF_nonneg (k + 1) t)]
        by_cases ht : t ∈ Set.Icc (0 : ℝ) ((k + 1 : ℕ) : ℝ)
        · rw [Set.indicator_of_mem ht]; exact irwinHallPDF_le_one (k + 1) t
        · rw [Set.indicator_of_notMem ht, hsupp t ht]
      have hshift : ∀ z : ℝ, irwinHallPDF (k + 2) z = ∫ t in (z - 1)..z, irwinHallPDF (k + 1) t := by
        intro z
        conv_lhs => unfold irwinHallPDF
        have h := intervalIntegral.integral_comp_sub_left (f := irwinHallPDF (k + 1)) (a := 0) (b := 1) z
        simpa using h
      rw [hshift x, hshift y]
      have hsplit : (∫ t in (x - 1)..x, irwinHallPDF (k + 1) t) - (∫ t in (y - 1)..y, irwinHallPDF (k + 1) t) =
          (∫ t in y..x, irwinHallPDF (k + 1) t) - (∫ t in (y - 1)..(x - 1), irwinHallPDF (k + 1) t) := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hint_g.intervalIntegrable (a := x - 1) (b := y - 1))
          (hint_g.intervalIntegrable (a := y - 1) (b := y))
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hint_g.intervalIntegrable (a := x - 1) (b := x))
          (hint_g.intervalIntegrable (a := x) (b := y))
        have h3 := intervalIntegral.integral_symm (μ := volume) x y (f := irwinHallPDF (k + 1))
        have h4 := intervalIntegral.integral_symm (μ := volume) (x - 1) (y - 1) (f := irwinHallPDF (k + 1))
        linarith
      rw [abs_sub_comm, hsplit]
      have hbd1 : |∫ t in y..x, irwinHallPDF (k + 1) t| ≤ |x - y| := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := 1)
          (f := irwinHallPDF (k + 1)) (fun t _ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (irwinHallPDF_nonneg _ _)]; exact irwinHallPDF_le_one _ _)
        simpa [Real.norm_eq_abs] using h
      have hbd2 : |∫ t in (y - 1)..(x - 1), irwinHallPDF (k + 1) t| ≤ |x - y| := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := y - 1) (b := x - 1) (C := 1)
          (f := irwinHallPDF (k + 1)) (fun t _ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (irwinHallPDF_nonneg _ _)]; exact irwinHallPDF_le_one _ _)
        have heq : |(x - 1) - (y - 1)| = |x - y| := by ring_nf
        simpa [Real.norm_eq_abs, heq] using h
      calc |(∫ t in y..x, irwinHallPDF (k + 1) t) - (∫ t in (y - 1)..(x - 1), irwinHallPDF (k + 1) t)|
          ≤ |∫ t in y..x, irwinHallPDF (k + 1) t| + |∫ t in (y - 1)..(x - 1), irwinHallPDF (k + 1) t| := abs_sub _ _
        _ ≤ |x - y| + |x - y| := add_le_add hbd1 hbd2
        _ = 2 * |y - x| := by rw [abs_sub_comm]; ring
        _ < ε := by linarith
    exact hcont.measurable

lemma irwinHallPDF_integrable (k : ℕ) : Integrable (irwinHallPDF k) volume := by
  have hsupp : ∀ t : ℝ, t ∉ Set.Icc (0 : ℝ) (k : ℝ) → irwinHallPDF k t = 0 := by
    intro t ht
    by_cases h0 : t < 0
    · exact irwinHallPDF_eq_zero_of_lt_zero k h0
    · exact irwinHallPDF_eq_zero_of_ge k (by by_contra hlt; exact ht ⟨not_lt.mp h0, le_of_not_ge hlt⟩)
  refine (integrableOn_const (C := (1 : ℝ)) (s := Set.Icc (0 : ℝ) (k : ℝ))
      (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc |>.mono'
    (irwinHallPDF_measurable k).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (irwinHallPDF_nonneg k t)]
  by_cases ht : t ∈ Set.Icc (0 : ℝ) (k : ℝ)
  · rw [Set.indicator_of_mem ht]; exact irwinHallPDF_le_one k t
  · rw [Set.indicator_of_notMem ht, hsupp t ht]

lemma irwinHallPDF_integral_one : ∀ (k : ℕ), 1 ≤ k → ∫ x : ℝ, irwinHallPDF k x = 1
  | 0, hk => by omega
  | 1, _ => by
    have hrew : irwinHallPDF 1 = (Set.Ico (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) := by
      funext x; unfold irwinHallPDF Set.indicator; simp [Set.mem_Ico]
    rw [hrew, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Real.volume_Ico]; norm_num
  | k + 2, _ => by
    have ih := irwinHallPDF_integral_one (k + 1) (by omega)
    have hprod : Integrable (fun p : ℝ × ℝ => irwinHallPDF (k + 1) (p.1 - p.2))
        (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
      have hbase : Integrable (fun p : ℝ × ℝ => ((Set.Icc (0 : ℝ) ((k + 2 : ℕ) : ℝ)).indicator (fun _ => (1 : ℝ)) p.1))
          (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
        have h1 := (integrableOn_const (μ := volume) (C := (1 : ℝ)) (s := Set.Icc (0 : ℝ) ((k + 2 : ℕ) : ℝ))
          (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
        have h2 := integrableOn_const (μ := volume) (C := (1 : ℝ)) (s := Set.Ioc (0 : ℝ) 1) (hs := measure_Ioc_lt_top.ne)
        exact (h1.mul_prod h2).congr (Filter.Eventually.of_forall fun p => by simp)
      refine hbase.mono' ((irwinHallPDF_measurable (k + 1)).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable ?_
      filter_upwards [MeasureTheory.Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (irwinHallPDF_nonneg _ _)]
      by_cases hx : p.1 ∈ Set.Icc (0 : ℝ) ((k + 2 : ℕ) : ℝ)
      · rw [Set.indicator_of_mem hx]; exact irwinHallPDF_le_one _ _
      · rw [Set.indicator_of_notMem hx]
        by_cases hlt : p.1 < 0
        · rw [irwinHallPDF_eq_zero_of_lt_zero _ (by linarith [hp.1])]
        · have hge : ((k + 2 : ℕ) : ℝ) < p.1 := by by_contra hle; exact hx ⟨not_lt.mp hlt, not_lt.mp hle⟩
          rw [irwinHallPDF_eq_zero_of_ge _ (by push_cast at hge ⊢; linarith [hp.2])]
    have hrew : ∀ x : ℝ, irwinHallPDF (k + 2) x = ∫ u in Set.Ioc (0 : ℝ) 1, irwinHallPDF (k + 1) (x - u) :=
      fun x => intervalIntegral.integral_of_le (by norm_num)
    simp_rw [hrew]
    rw [← MeasureTheory.integral_prod _ hprod, MeasureTheory.integral_prod_symm _ hprod]
    have hinner : ∀ u : ℝ, ∫ x : ℝ, irwinHallPDF (k + 1) (x - u) = 1 := fun u => by
      rw [MeasureTheory.integral_sub_right_eq_self (irwinHallPDF (k + 1)) u, ih]
    simp_rw [hinner]
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc]; norm_num

lemma irwinHallPDF_succ_eq_sub_cdf {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    irwinHallPDF (k + 1) x = irwinHallCDF k x - irwinHallCDF k (x - 1) := by
  have hk' : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  rcases hk' with ⟨m, rfl⟩
  have hshift : irwinHallPDF (m + 2) x = ∫ t in (x - 1)..x, irwinHallPDF (m + 1) t := by
    conv_lhs => unfold irwinHallPDF
    have h := intervalIntegral.integral_comp_sub_left (f := irwinHallPDF (m + 1)) (a := 0) (b := 1) x
    simpa using h
  rw [hshift, intervalIntegral.integral_of_le (by linarith)]
  unfold irwinHallCDF
  have hint := irwinHallPDF_integrable (m + 1)
  have hunion : Set.Iic (x - 1) ∪ Set.Ioc (x - 1) x = Set.Iic x := Set.Iic_union_Ioc_eq_Iic (by linarith)
  have hdisj : Disjoint (Set.Iic (x - 1)) (Set.Ioc (x - 1) x) :=
    Set.disjoint_left.mpr fun t h1 h2 => not_lt_of_ge h1 h2.1
  have hadd := setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn
  rw [hunion] at hadd
  linarith

lemma irwinHallCDF_nonneg (k : ℕ) (x : ℝ) : 0 ≤ irwinHallCDF k x :=
  setIntegral_nonneg measurableSet_Iic fun t _ => irwinHallPDF_nonneg k t

lemma irwinHallCDF_eq_zero_of_nonpos (k : ℕ) {x : ℝ} (hx : x ≤ 0) : irwinHallCDF k x = 0 := by
  unfold irwinHallCDF
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Iic x)), irwinHallPDF k t = 0 := by
    have hne0 : ∀ᵐ t ∂(volume.restrict (Set.Iic x)), t ≠ 0 := by
      rw [ae_restrict_iff' measurableSet_Iic]
      filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := (0 : ℝ)))] with t ht _
      exact ht
    filter_upwards [ae_restrict_mem measurableSet_Iic, hne0] with t ht ht0
    exact irwinHallPDF_eq_zero_of_lt_zero k (lt_of_le_of_ne (le_trans ht hx) ht0)
  rw [integral_congr_ae hae, integral_zero]

lemma irwinHallCDF_eq_one_of_ge {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : (k : ℝ) ≤ x) : irwinHallCDF k x = 1 := by
  unfold irwinHallCDF
  rw [← irwinHallPDF_integral_one k hk]
  have hcompl : ∫ t in (Set.Iic x)ᶜ, irwinHallPDF k t = 0 := by
    have hae : ∀ᵐ t ∂(volume.restrict (Set.Iic x)ᶜ), irwinHallPDF k t = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Iic.compl] with t ht
      have hgt : x < t := by simpa [Set.mem_Iic] using ht
      exact irwinHallPDF_eq_zero_of_ge k (le_trans hx hgt.le)
    rw [integral_congr_ae hae, integral_zero]
  have hadd := integral_add_compl (s := Set.Iic x) measurableSet_Iic (irwinHallPDF_integrable k)
  linarith

lemma irwinHallCDF_mono (k : ℕ) : Monotone (irwinHallCDF k) := by
  intro x y hxy
  unfold irwinHallCDF
  exact setIntegral_mono_set (irwinHallPDF_integrable k).integrableOn
    (Filter.Eventually.of_forall fun t => irwinHallPDF_nonneg k t)
    (Filter.Eventually.of_forall fun t ht => le_trans ht hxy)

lemma irwinHallCDF_le_one {k : ℕ} (hk : 1 ≤ k) (x : ℝ) : irwinHallCDF k x ≤ 1 := by
  calc irwinHallCDF k x ≤ irwinHallCDF k (max x k) := irwinHallCDF_mono k (le_max_left _ _)
    _ = 1 := irwinHallCDF_eq_one_of_ge hk (le_max_right _ _)

/-- Conditional carry PMF `P(J_k = j | F_k = f) = f_{T_k}(j + f)` for `k ≥ 1`, `f ∈ (0, 1)`. -/
noncomputable def carryCondDist (k : ℕ) (hk : 1 ≤ k) (f : ℝ) (hf0 : 0 < f) (hf1 : f < 1) :
    ProbDist (Fin k) where
  pmf j := irwinHallPDF k ((j : ℝ) + f)
  nonneg j := irwinHallPDF_nonneg k _
  sum_one := by
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero =>
        rw [Fin.sum_univ_one]
        simp [irwinHallPDF, hf0.le, hf1]
      | succ m =>
        -- Telescope `∑_{j=0}^{m+1} (F_{m+1}(j + f) - F_{m+1}(j - 1 + f)) = F_{m+1}(m + 1 + f) - F_{m+1}(f - 1) = 1 - 0`!
        have hterm : ∀ j : Fin (m + 2), irwinHallPDF (m + 2) ((j : ℝ) + f) =
            irwinHallCDF (m + 1) ((j : ℝ) + f) - irwinHallCDF (m + 1) (((j : ℝ) - 1) + f) := fun j => by
          rw [irwinHallPDF_succ_eq_sub_cdf (by omega)]
          congr 2; ring
        simp_rw [hterm]
        have htel : ∀ N : ℕ, ∑ j ∈ Finset.range N,
            (irwinHallCDF (m + 1) ((j : ℝ) + f) - irwinHallCDF (m + 1) (((j : ℝ) - 1) + f)) =
            irwinHallCDF (m + 1) (((N : ℝ) - 1) + f) - irwinHallCDF (m + 1) (f - 1) := by
          intro N
          induction N with
          | zero =>
            have hneg : (-1 : ℝ) + f = f - 1 := by ring
            simp [hneg]
          | succ N ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast
            have heq : (N : ℝ) + 1 - 1 + f = (N : ℝ) + f := by ring
            rw [heq]; ring
        rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => irwinHallCDF (m + 1) ((j : ℝ) + f) - irwinHallCDF (m + 1) (((j : ℝ) - 1) + f)),
            htel (m + 2)]
        have hhi : irwinHallCDF (m + 1) (((m + 2 : ℕ) : ℝ) - 1 + f) = 1 :=
          irwinHallCDF_eq_one_of_ge (by omega) (by push_cast; linarith)
        have hlo : irwinHallCDF (m + 1) (f - 1) = 0 :=
          irwinHallCDF_eq_zero_of_nonpos (m + 1) (by linarith)
        rw [hhi, hlo, sub_zero]

/-- Carry-jitter overhead `A_k(W) = I(J_k; W + r J_k | F_k) = ∫_0^1 I(J_k | F_k=f; W + r J_k) df`. -/
noncomputable def carryJitterOverhead (k : ℕ) (hk : 1 ≤ k) (r : ℕ) (W : GroupPMF ℤ) : ℝ :=
  ∫ f in Set.Ioo (0 : ℝ) 1,
    if h : 0 < f ∧ f < 1 then
      treeChannelMI (carryCondDist k hk f h.1 h.2) (fun j : Fin k => shiftPMF W ((r : ℤ) * (j : ℤ)))
    else 0

/-- **Theorem 2(b) first inequality** (`eq:Ak-cpe`, first part):
    For every `k ≥ 2`, `r ≥ 1`, and `W : GroupPMF ℤ`,
    `A_k(W) ≤ τ_r(W) * Cpe(T_{k-1})`. -/
theorem carryJitterOverhead_le_cpe {k : ℕ} (hk : 2 ≤ k) (r : ℕ) (W : GroupPMF ℤ) :
    carryJitterOverhead k (by omega) r W ≤ shiftTV W r * cpe (irwinHallCDF (k - 1)) := by
  -- Path rooted tree on `Fin k`: `root = 0`, `parent (j + 1) = some j`, `depth j = j`!
  let T : RootedTree (Fin k) :=
    { root := ⟨0, by omega⟩
      parent := fun j => if h : j.1 = 0 then none else some ⟨j.1 - 1, by omega⟩
      parent_root := by simp
      parent_ne_none := fun j hj => by
        have hne : j.1 ≠ 0 := fun h => hj (Fin.ext h)
        simp [hne]
      depth := fun j => j.1
      depth_parent := fun j u h => by
        by_cases h0 : j.1 = 0
        · simp [h0] at h
        · simp only [h0, ↓reduceDIte, Option.some.injEq] at h
          subst h; dsimp only; omega }
  -- Helper: `T.isAncestor u v = true ↔ u.1 ≤ v.1`!
  have hanc : ∀ u v : Fin k, T.isAncestor u v = decide (u.1 ≤ v.1) := by
    intro u v
    induction h : v.1 using Nat.strong_induction_on generalizing v with
    | ind d ih =>
      by_cases hvu : v = u
      · subst hvu; rw [T.isAncestor_self]; simp [← h]
      · by_cases hv0 : v.1 = 0
        · have hvroot : v = T.root := Fin.ext hv0
          subst hvroot
          have hu_ne : u ≠ T.root := Ne.symm hvu
          rw [T.isAncestor_root u hu_ne]
          have hgt : ¬ u.1 ≤ d := by
            intro hle; apply hu_ne; exact Fin.ext (by dsimp [T] at h ⊢; omega)
          simp [hgt]
        · have hp : T.parent v = some ⟨v.1 - 1, by omega⟩ := by simp [T, hv0]
          rw [T.isAncestor_step hp hvu, ih (v.1 - 1) (by omega) ⟨v.1 - 1, by omega⟩ rfl]
          have hne : v.1 ≠ u.1 := fun heq => hvu (Fin.ext heq)
          have hiff : u.1 ≤ v.1 - 1 ↔ u.1 ≤ d := by omega
          simp [hiff]
  -- For each `f ∈ (0, 1)`, apply `tree_channel_mi_le` on `T`!
  have hpt : ∀ f : ℝ, f ∈ Set.Ioo (0 : ℝ) 1 →
      (if h : 0 < f ∧ f < 1 then
        treeChannelMI (carryCondDist k (by omega) f h.1 h.2) (fun j : Fin k => shiftPMF W ((r : ℤ) * (j : ℤ)))
      else 0) ≤
      shiftTV W r * ∑ j ∈ Finset.range (k - 1), binEnt (irwinHallCDF (k - 1) ((j : ℝ) + f)) := by
    intro f hf
    rw [dif_pos (Set.mem_Ioo.mp hf)]
    have hle := tree_channel_mi_le T (carryCondDist k (by omega) f hf.1 hf.2) (fun j : Fin k => shiftPMF W ((r : ℤ) * (j : ℤ)))
    refine le_trans hle (le_of_eq ?_)
    -- Evaluate each term in the sum over `v : Fin k`!
    have htv_step : ∀ j : Fin k, ∀ hj : j.1 ≠ 0,
        tvDist (shiftPMF W ((r : ℤ) * ((⟨j.1 - 1, by omega⟩ : Fin k) : ℤ))) (shiftPMF W ((r : ℤ) * (j : ℤ))) = shiftTV W r := by
      intro j hj
      rw [← tvDist_shift_eq_shiftTV W r]
      unfold tvDist shiftPMF
      congr 1
      let s : ℤ := (r : ℤ) * ((j.1 - 1 : ℕ) : ℤ)
      let e : ℤ ≃ ℤ := Equiv.addRight s
      rw [← e.tsum_eq]
      refine tsum_congr fun z => ?_
      have h1 : z + s - s = z := add_sub_cancel_right z s
      have h2 : z + s - (r : ℤ) * (j : ℤ) = z - (r : ℤ) := by
        have hj1 : ((j.1 - 1 : ℕ) : ℤ) + 1 = (j.1 : ℤ) := by omega
        dsimp only [s]; nlinarith
      change |W.pmf (z + s - s) - W.pmf (z + s - (r : ℤ) * (j : ℤ))| = |W.pmf z - W.pmf (z - (r : ℤ))|
      rw [h1, h2]
    -- Evaluate `∑ w ∈ T.subtreeSet v, pmf w = 1 - irwinHallCDF (k - 1) ((v.1 - 1 : ℕ) + f)`!
    have hsub_mass : ∀ j : Fin k, j.1 ≠ 0 →
        binEnt (∑ w ∈ T.subtreeSet j, (carryCondDist k (by omega) f hf.1 hf.2).pmf w) =
        binEnt (irwinHallCDF (k - 1) (((j.1 - 1 : ℕ) : ℝ) + f)) := by
      intro j hj
      rw [← binEnt_symm]
      congr 1
      have hcomp : 1 - ∑ w ∈ T.subtreeSet j, (carryCondDist k (by omega) f hf.1 hf.2).pmf w =
          ∑ w ∈ Finset.univ.filter (fun w : Fin k => w.1 < j.1), irwinHallPDF k ((w : ℝ) + f) := by
        have hsum := Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : Fin k => j.1 ≤ w.1)
          (carryCondDist k (by omega) f hf.1 hf.2).pmf
        rw [(carryCondDist k (by omega) f hf.1 hf.2).sum_one] at hsum
        have h1 : T.subtreeSet j = Finset.univ.filter (fun w : Fin k => j.1 ≤ w.1) := by
          ext w; simp [RootedTree.subtreeSet, hanc]
        have h2 : Finset.univ.filter (fun w : Fin k => ¬ j.1 ≤ w.1) = Finset.univ.filter (fun w : Fin k => w.1 < j.1) := by
          ext w; simp
        rw [h1]; rw [h2] at hsum
        change 1 - ∑ w ∈ Finset.univ.filter (fun w : Fin k => j.1 ≤ w.1), (carryCondDist k (by omega) f hf.1 hf.2).pmf w =
          ∑ w ∈ Finset.univ.filter (fun w : Fin k => w.1 < j.1), (carryCondDist k (by omega) f hf.1 hf.2).pmf w
        linarith
      rw [hcomp]
      -- Telescope `∑_{w < j.1} (F_{k-1}(w + f) - F_{k-1}(w - 1 + f)) = F_{k-1}(j.1 - 1 + f)`!
      have hfilt : ∑ w ∈ Finset.univ.filter (fun w : Fin k => w.1 < j.1), irwinHallPDF k ((w : ℝ) + f) =
          ∑ m ∈ Finset.range j.1, irwinHallPDF k ((m : ℝ) + f) := by
        refine Finset.sum_bij (fun w _ => w.1)
          (fun w hw => Finset.mem_range.mpr (Finset.mem_filter.mp hw).2)
          (fun a _ b _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) j.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hfilt]
      have hk1 : k = (k - 1) + 1 := by omega
      have hterm : ∀ m : ℕ, irwinHallPDF k ((m : ℝ) + f) =
          irwinHallCDF (k - 1) ((m : ℝ) + f) - irwinHallCDF (k - 1) (((m : ℝ) - 1) + f) := fun m => by
        conv_lhs => rw [hk1]
        rw [irwinHallPDF_succ_eq_sub_cdf (by omega)]
        congr 2; ring
      simp_rw [hterm]
      have htel : ∀ N : ℕ, ∑ m ∈ Finset.range N,
          (irwinHallCDF (k - 1) ((m : ℝ) + f) - irwinHallCDF (k - 1) (((m : ℝ) - 1) + f)) =
          irwinHallCDF (k - 1) (((N : ℝ) - 1) + f) - irwinHallCDF (k - 1) (f - 1) := by
        intro N; induction N with
        | zero =>
          have hneg : (-1 : ℝ) + f = f - 1 := by ring
          simp [hneg]
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]; push_cast
          have heq : (N : ℝ) + 1 - 1 + f = (N : ℝ) + f := by ring
          rw [heq]; ring
      rw [htel j.1, irwinHallCDF_eq_zero_of_nonpos (k - 1) (x := f - 1) (by linarith [hf.2]), sub_zero]
      congr 1; rw [Nat.cast_sub (Nat.pos_of_ne_zero hj), Nat.cast_one]
    -- Reindex `v ∈ Fin k \ {0}` to `j ∈ Finset.range (k - 1)` via `v = j + 1`!
    rw [Finset.mul_sum]
    have hsplit0 : ∑ v : Fin k, (match T.parent v with
          | none => 0
          | some u => tvDist (shiftPMF W ((r : ℤ) * (u : ℤ))) (shiftPMF W ((r : ℤ) * (v : ℤ))) *
              binEnt (∑ w ∈ T.subtreeSet v, (carryCondDist k (by omega) f hf.1 hf.2).pmf w)) =
        ∑ v ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k),
          shiftTV W r * binEnt (irwinHallCDF (k - 1) (((v.1 - 1 : ℕ) : ℝ) + f)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin k))]
      have hroot0 : (match T.parent ⟨0, by omega⟩ with
          | none => (0 : ℝ)
          | some u => tvDist (shiftPMF W ((r : ℤ) * (u : ℤ))) (shiftPMF W ((r : ℤ) * ((⟨0, by omega⟩ : Fin k) : ℤ))) *
              binEnt (∑ w ∈ T.subtreeSet ⟨0, by omega⟩, (carryCondDist k (by omega) f hf.1 hf.2).pmf w)) = 0 := by
        simp [T]
      rw [hroot0, zero_add]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv0 : v.1 ≠ 0 := fun h => (Finset.mem_erase.mp hv).1 (Fin.ext h)
      have hp : T.parent v = some ⟨v.1 - 1, by omega⟩ := by simp [T, hv0]
      rw [hp]; dsimp only
      rw [htv_step v hv0, hsub_mass v hv0]
    trans ∑ v ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k),
        shiftTV W r * binEnt (irwinHallCDF (k - 1) (((v.1 - 1 : ℕ) : ℝ) + f))
    · convert hsplit0 using 1
      refine Finset.sum_congr rfl fun v _ => by cases T.parent v <;> rfl
    · refine Finset.sum_bij (fun v _ => v.1 - 1)
        (fun v hv => Finset.mem_range.mpr (by have := v.2; have hv0 : v.1 ≠ 0 := fun h => (Finset.mem_erase.mp hv).1 (Fin.ext h); omega))
        (fun a ha b hb h => by
          have ha0 : a.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp ha).1 (Fin.ext h0)
          have hb0 : b.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hb).1 (Fin.ext h0)
          exact Fin.ext (by omega))
        (fun j hj => ⟨⟨j + 1, by have := Finset.mem_range.mp hj; omega⟩,
          Finset.mem_erase.mpr ⟨by intro h; have h' := congrArg Fin.val h; dsimp only at h'; omega, Finset.mem_univ _⟩, by simp⟩)
        (fun _ _ => rfl)
  -- Integrate `hpt` over `f ∈ (0, 1)` and fold `∑_{j=0}^{k-2} ∫_0^1 h₂(F_{k-1}(j + f)) df = ∫_ℝ h₂(F_{k-1}(x)) dx`!
  have hF_cont : Continuous (irwinHallCDF (k - 1)) := by
    refine Metric.continuous_iff.mpr fun x ε hε => ⟨ε, hε, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    unfold irwinHallCDF
    have hint := irwinHallPDF_integrable (k - 1)
    have hdiff : ∀ a b : ℝ, a ≤ b →
        (∫ t in Set.Iic b, irwinHallPDF (k - 1) t) - (∫ t in Set.Iic a, irwinHallPDF (k - 1) t) =
        ∫ t in Set.Ioc a b, irwinHallPDF (k - 1) t := by
      intro a b hab
      have hunion : Set.Iic a ∪ Set.Ioc a b = Set.Iic b := Set.Iic_union_Ioc_eq_Iic hab
      have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) := Set.disjoint_left.mpr fun t h1 h2 => not_lt_of_ge h1 h2.1
      have hadd := setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn
      rw [hunion] at hadd; linarith
    have hbd : ∀ a b : ℝ, a ≤ b → |∫ t in Set.Ioc a b, irwinHallPDF (k - 1) t| ≤ b - a := by
      intro a b hab
      rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun t _ => irwinHallPDF_nonneg _ _)]
      calc ∫ t in Set.Ioc a b, irwinHallPDF (k - 1) t
          ≤ ∫ _ in Set.Ioc a b, (1 : ℝ) :=
            setIntegral_mono_on hint.integrableOn (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
              fun t _ => irwinHallPDF_le_one _ _
        _ = b - a := by rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    rcases le_total x y with hxy | hyx
    · rw [hdiff x y hxy]
      calc |∫ t in Set.Ioc x y, irwinHallPDF (k - 1) t| ≤ y - x := hbd x y hxy
        _ = |y - x| := (abs_of_nonneg (by linarith)).symm
        _ < ε := hy
    · rw [← abs_neg, neg_sub, hdiff y x hyx]
      calc |∫ t in Set.Ioc y x, irwinHallPDF (k - 1) t| ≤ x - y := hbd y x hyx
        _ = |y - x| := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        _ < ε := hy
  have hent_cont : Continuous entTerm := by
    have h1 : Continuous (fun x : ℝ => -(max x 0) * Real.log (max x 0)) := by
      have hml : Continuous (fun x : ℝ => x * Real.log x) := Real.continuous_mul_log
      have hcomp : Continuous (fun x : ℝ => max x 0 * Real.log (max x 0)) :=
        hml.comp (continuous_id.max (continuous_const (y := (0 : ℝ))))
      simpa [neg_mul] using hcomp.neg
    refine h1.congr fun x => ?_
    unfold entTerm
    by_cases hx : x ≤ 0
    · rw [if_pos hx, max_eq_right hx]; simp
    · rw [if_neg hx, max_eq_left (le_of_not_ge hx)]
  have hbinEnt_cont : Continuous binEnt :=
    (hent_cont).add (hent_cont.comp (continuous_const.sub continuous_id))
  have hbinEnt_Ioo_int : ∀ j : ℕ, IntegrableOn (fun f : ℝ => binEnt (irwinHallCDF (k - 1) ((j : ℝ) + f)))
      (Set.Ioo (0 : ℝ) 1) volume := fun j =>
    ((hbinEnt_cont.comp (hF_cont.comp (continuous_const.add continuous_id))).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hRHS_int : IntegrableOn (fun f : ℝ => shiftTV W r * ∑ j ∈ Finset.range (k - 1), binEnt (irwinHallCDF (k - 1) ((j : ℝ) + f)))
      (Set.Ioo (0 : ℝ) 1) volume := by
    have hsum_int : ∀ N : ℕ, IntegrableOn (fun f : ℝ => ∑ j ∈ Finset.range N, binEnt (irwinHallCDF (k - 1) ((j : ℝ) + f)))
        (Set.Ioo (0 : ℝ) 1) volume := by
      intro N
      induction N with
      | zero => simp
      | succ m ih =>
        have hrew : (fun f : ℝ => ∑ j ∈ Finset.range (m + 1), binEnt (irwinHallCDF (k - 1) ((j : ℝ) + f))) =
            fun f => (∑ j ∈ Finset.range m, binEnt (irwinHallCDF (k - 1) ((j : ℝ) + f))) +
              binEnt (irwinHallCDF (k - 1) ((m : ℝ) + f)) := by
          funext f; exact Finset.sum_range_succ _ m
        rw [hrew]; exact ih.add (hbinEnt_Ioo_int m)
    exact (hsum_int (k - 1)).const_mul _
  have hLHS_int : IntegrableOn (fun f : ℝ => if h : 0 < f ∧ f < 1 then
      treeChannelMI (carryCondDist k (by omega) f h.1 h.2) (fun j : Fin k => shiftPMF W ((r : ℤ) * (j : ℤ))) else 0)
      (Set.Ioo (0 : ℝ) 1) volume := by
    -- Bounded between `0` and `shiftTV W r * ∑ binEnt ≤ (k - 1) * log 2`, and measurable!
    have hmeas : Measurable (fun f : ℝ => if h : 0 < f ∧ f < 1 then
        treeChannelMI (carryCondDist k (by omega) f h.1 h.2) (fun j : Fin k => shiftPMF W ((r : ℤ) * (j : ℤ))) else 0) := by
      -- On `(0, 1)`, `treeChannelMI` is a finite sum over `j : Fin k` of `irwinHallPDF k (j + f)` times a `tsum` over `ℤ`
      -- of measurable functions of `f` (since `ℤ` is countable, `Measurable.tsum` applies!).
      have hrew : (fun f : ℝ => if h : 0 < f ∧ f < 1 then
          treeChannelMI (carryCondDist k (by omega) f h.1 h.2) (fun j : Fin k => shiftPMF W ((r : ℤ) * (j : ℤ))) else 0) =
          (Set.Ioo (0 : ℝ) 1).indicator (fun f => ∑ v : Fin k, irwinHallPDF k ((v : ℝ) + f) *
            ∑' y : ℤ, if (shiftPMF W ((r : ℤ) * (v : ℤ))).pmf y = 0 then 0 else
              (shiftPMF W ((r : ℤ) * (v : ℤ))).pmf y * Real.log ((shiftPMF W ((r : ℤ) * (v : ℤ))).pmf y /
                (∑ w : Fin k, irwinHallPDF k ((w : ℝ) + f) * (shiftPMF W ((r : ℤ) * (w : ℤ))).pmf y))) := by
        funext f
        by_cases hf : f ∈ Set.Ioo (0 : ℝ) 1
        · rw [Set.indicator_of_mem hf, dif_pos (Set.mem_Ioo.mp hf)]; rfl
        · rw [Set.indicator_of_notMem hf, dif_neg (by simpa [Set.mem_Ioo] using hf)]
      rw [hrew]
      refine Measurable.indicator ?_ measurableSet_Ioo
      refine Finset.measurable_sum Finset.univ fun v _ => ?_
      refine ((irwinHallPDF_measurable k).comp (measurable_const.add measurable_id)).mul ?_
      refine Measurable.tsum fun y => ?_
      by_cases h0 : (shiftPMF W ((r : ℤ) * (v : ℤ))).pmf y = 0
      · simp [h0, measurable_const]
      · simp only [h0, ↓reduceIte]
        refine measurable_const.mul (Real.measurable_log.comp (measurable_const.div ?_))
        exact Finset.measurable_sum Finset.univ
          (f := fun (w : Fin k) (f : ℝ) => irwinHallPDF k ((w : ℝ) + f) * (shiftPMF W ((r : ℤ) * (w : ℤ))).pmf y)
          fun w _ => ((irwinHallPDF_measurable k).comp (measurable_const.add measurable_id)).mul measurable_const
    have hnonneg : ∀ f ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ if h : 0 < f ∧ f < 1 then
        treeChannelMI (carryCondDist k (by omega) f h.1 h.2) (fun j : Fin k => shiftPMF W ((r : ℤ) * (j : ℤ))) else 0 := by
      intro f hf
      rw [dif_pos (Set.mem_Ioo.mp hf)]
      -- `treeChannelMI J P ≥ 0` by Gibbs `∑ v, J v ∑' y, P v y * log(P v y / M y) ≥ ∑ v, J v ∑' y, (P v y - M y) = 0`!
      let J := carryCondDist k (by omega) f hf.1 hf.2
      let P : Fin k → GroupPMF ℤ := fun j => shiftPMF W ((r : ℤ) * (j : ℤ))
      let M : ℤ → ℝ := fun y => ∑ w : Fin k, J.pmf w * (P w).pmf y
      have hM_summ : Summable M := summable_sum fun w _ => (P w).summable.mul_left _
      have hM_one : ∑' y : ℤ, M y = 1 := by
        rw [Summable.tsum_finsetSum (fun w _ => (P w).summable.mul_left _)]
        simp_rw [tsum_mul_left, (P _).tsum_one, mul_one]; exact J.sum_one
      have hper : ∀ v : Fin k, 0 < J.pmf v →
          0 ≤ ∑' y : ℤ, if (P v).pmf y = 0 then 0 else (P v).pmf y * Real.log ((P v).pmf y / M y) := by
        intro v hv
        have hs_lhs : Summable (fun y : ℤ => (P v).pmf y - M y) := (P v).summable.sub hM_summ
        have hs_rhs : Summable (fun y : ℤ => if (P v).pmf y = 0 then 0 else (P v).pmf y * Real.log ((P v).pmf y / M y)) := by
          refine Summable.of_norm_bounded (hM_summ.add ((P v).summable.mul_right (-Real.log (J.pmf v)))) fun y => ?_
          by_cases h0 : (P v).pmf y = 0
          · rw [if_pos h0, norm_zero]
            exact add_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (J.nonneg w) ((P w).nonneg y))
              (mul_nonneg ((P v).nonneg y) (neg_nonneg.mpr (Real.log_nonpos hv.le (by
                calc J.pmf v ≤ ∑ w : Fin k, J.pmf w := Finset.single_le_sum (fun w _ => J.nonneg w) (Finset.mem_univ v)
                  _ = 1 := J.sum_one))))
          · rw [if_neg h0, Real.norm_eq_abs, abs_mul, abs_of_nonneg ((P v).nonneg y)]
            have hp_pos : 0 < (P v).pmf y := lt_of_le_of_ne ((P v).nonneg y) (Ne.symm h0)
            have hM_ge : J.pmf v * (P v).pmf y ≤ M y :=
              Finset.single_le_sum (fun w _ => mul_nonneg (J.nonneg w) ((P w).nonneg y)) (Finset.mem_univ v)
            have hM_pos : 0 < M y := lt_of_lt_of_le (mul_pos hv hp_pos) hM_ge
            rcases le_total ((P v).pmf y) (M y) with hle | hge
            · rw [abs_of_nonpos (Real.log_nonpos (div_nonneg hp_pos.le hM_pos.le) ((div_le_one hM_pos).mpr hle))]
              have hlog := Real.log_le_sub_one_of_pos (div_pos hM_pos hp_pos)
              rw [Real.log_div hM_pos.ne' hp_pos.ne'] at hlog
              rw [Real.log_div hp_pos.ne' hM_pos.ne']
              have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
              have hEq : (P v).pmf y * (M y / (P v).pmf y - 1) = M y - (P v).pmf y := by field_simp [hp_pos.ne']
              have hnn : 0 ≤ (P v).pmf y * (-Real.log (J.pmf v)) :=
                mul_nonneg hp_pos.le (neg_nonneg.mpr (Real.log_nonpos hv.le (by
                  calc J.pmf v ≤ ∑ w : Fin k, J.pmf w := Finset.single_le_sum (fun w _ => J.nonneg w) (Finset.mem_univ v)
                    _ = 1 := J.sum_one)))
              linarith
            · rw [abs_of_nonneg (Real.log_nonneg ((one_le_div hM_pos).mpr hge))]
              have hdiv : (P v).pmf y / M y ≤ 1 / J.pmf v := by rw [div_le_div_iff₀ hM_pos hv]; linarith
              have hlog := Real.log_le_log (div_pos hp_pos hM_pos) hdiv
              rw [Real.log_div one_ne_zero hv.ne', Real.log_one, zero_sub] at hlog
              have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
              have hMnn : 0 ≤ M y := hM_pos.le
              linarith
        have hle := hs_lhs.tsum_le_tsum (fun y => by
          by_cases h0 : (P v).pmf y = 0
          · rw [if_pos h0, h0, zero_sub, neg_nonpos]; exact Finset.sum_nonneg fun w _ => mul_nonneg (J.nonneg w) ((P w).nonneg y)
          · rw [if_neg h0]
            have hp_pos : 0 < (P v).pmf y := lt_of_le_of_ne ((P v).nonneg y) (Ne.symm h0)
            have hM_pos : 0 < M y := lt_of_lt_of_le (mul_pos hv hp_pos)
              (Finset.single_le_sum (fun w _ => mul_nonneg (J.nonneg w) ((P w).nonneg y)) (Finset.mem_univ v))
            have hlog := Real.log_le_sub_one_of_pos (div_pos hM_pos hp_pos)
            rw [Real.log_div hM_pos.ne' hp_pos.ne'] at hlog
            rw [Real.log_div hp_pos.ne' hM_pos.ne']
            have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
            have hEq : (P v).pmf y * (M y / (P v).pmf y - 1) = M y - (P v).pmf y := by field_simp [hp_pos.ne']
            linarith) hs_rhs
        rw [(P v).summable.tsum_sub hM_summ, (P v).tsum_one, hM_one, sub_self] at hle
        exact hle
      unfold treeChannelMI
      refine Finset.sum_nonneg fun v _ => ?_
      by_cases hv : 0 < J.pmf v
      · exact mul_nonneg hv.le (hper v hv)
      · have h0 : J.pmf v = 0 := le_antisymm (not_lt.mp hv) (J.nonneg v)
        change 0 ≤ J.pmf v * _
        rw [h0, zero_mul]
    refine hRHS_int.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with f hf
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg f hf)]
    exact hpt f hf
  calc carryJitterOverhead k (by omega) r W
      ≤ ∫ f in Set.Ioo (0 : ℝ) 1, shiftTV W r * ∑ j ∈ Finset.range (k - 1), binEnt (irwinHallCDF (k - 1) ((j : ℝ) + f)) :=
        setIntegral_mono_on hLHS_int hRHS_int measurableSet_Ioo hpt
    _ = shiftTV W r * cpe (irwinHallCDF (k - 1)) := by
        rw [integral_const_mul]
        congr 1
        -- Fold `∫ f in Ioo 0 1, ∑_{j=0}^{k-2} binEnt (F (j + f)) = ∫ x, binEnt (F x)`!
        have hm_int : ∀ M : ℕ, IntegrableOn (fun f : ℝ => ∑ j ∈ Finset.range M, binEnt (irwinHallCDF (k - 1) ((j : ℝ) + f)))
            (Set.Ioo (0 : ℝ) 1) volume := by
          intro M
          induction M with
          | zero => simp
          | succ m' ihm =>
            have hr : (fun f : ℝ => ∑ j ∈ Finset.range (m' + 1), binEnt (irwinHallCDF (k - 1) ((j : ℝ) + f))) =
                fun f => (∑ j ∈ Finset.range m', binEnt (irwinHallCDF (k - 1) ((j : ℝ) + f))) +
                  binEnt (irwinHallCDF (k - 1) ((m' : ℝ) + f)) := funext fun f => Finset.sum_range_succ _ m'
            rw [hr]; exact ihm.add (hbinEnt_Ioo_int m')
        have hsum_int : ∀ N : ℕ, ∫ f in Set.Ioo (0 : ℝ) 1, ∑ j ∈ Finset.range N, binEnt (irwinHallCDF (k - 1) ((j : ℝ) + f)) =
            ∑ j ∈ Finset.range N, ∫ f in Set.Ioo (0 : ℝ) 1, binEnt (irwinHallCDF (k - 1) ((j : ℝ) + f)) := by
          intro N
          induction N with
          | zero => simp
          | succ m ih =>
            have hrew : (fun f : ℝ => ∑ j ∈ Finset.range (m + 1), binEnt (irwinHallCDF (k - 1) ((j : ℝ) + f))) =
                fun f => (∑ j ∈ Finset.range m, binEnt (irwinHallCDF (k - 1) ((j : ℝ) + f))) +
                  binEnt (irwinHallCDF (k - 1) ((m : ℝ) + f)) := funext fun f => Finset.sum_range_succ _ m
            rw [hrew, integral_add (hm_int m) (hbinEnt_Ioo_int m), ih, Finset.sum_range_succ]
        rw [hsum_int (k - 1)]
        have hshift_j' : ∀ j : ℕ, ∫ f in Set.Ioo (0 : ℝ) 1, binEnt (irwinHallCDF (k - 1) ((j : ℝ) + f)) =
            ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), binEnt (irwinHallCDF (k - 1) x) := by
          intro j
          rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          have h := intervalIntegral.integral_comp_add_left (f := fun x => binEnt (irwinHallCDF (k - 1) x)) (a := 0) (b := 1) (j : ℝ)
          simpa [add_zero, Nat.cast_add, Nat.cast_one] using h
        simp_rw [hshift_j']
        have hcont_bF : Continuous (fun x : ℝ => binEnt (irwinHallCDF (k - 1) x)) := hbinEnt_cont.comp hF_cont
        have htel_int : ∀ N : ℕ, ∑ j ∈ Finset.range N, ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), binEnt (irwinHallCDF (k - 1) x) =
            ∫ x in (0 : ℝ)..(N : ℝ), binEnt (irwinHallCDF (k - 1) x) := by
          intro N; induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ, ih,
                intervalIntegral.integral_add_adjacent_intervals
                  (hcont_bF.intervalIntegrable (μ := volume) 0 N)
                  (hcont_bF.intervalIntegrable (μ := volume) N (N + 1 : ℕ))]
        rw [htel_int (k - 1), intervalIntegral.integral_of_le (Nat.cast_nonneg _)]
        -- Since `binEnt (F_{k-1} x) = 0` outside `(0, k - 1]`, `∫ x in Ioc 0 (k-1), ... = ∫ x, ...`!
        unfold cpe
        symm
        rw [← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ Set.Ioc (0 : ℝ) ((k - 1 : ℕ) : ℝ)
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          by_cases h0 : x ≤ 0
          · dsimp only; rw [irwinHallCDF_eq_zero_of_nonpos (k - 1) h0]; unfold binEnt entTerm; simp
          · have hge : ((k - 1 : ℕ) : ℝ) ≤ x := by
              by_contra hlt; exact hx ⟨lt_of_not_ge h0, le_of_not_ge hlt⟩
            dsimp only; rw [irwinHallCDF_eq_one_of_ge (by omega) hge]; unfold binEnt entTerm; simp

/-- Mean and variance of the Irwin–Hall distribution `T_m` (`m ≥ 1`):
    `∫ x, (x - m/2) * f_{T_m}(x) = 0` and `∫ x, (x - m/2)^2 * f_{T_m}(x) = m / 12`. -/
lemma irwinHall_mean_and_var :
    ∀ (m : ℕ), 1 ≤ m →
      (∫ x : ℝ, (x - (m : ℝ) / 2) * irwinHallPDF m x = 0) ∧
      (∫ x : ℝ, (x - (m : ℝ) / 2) ^ 2 * irwinHallPDF m x = (m : ℝ) / 12) := by
  intro m hm
  have hint_poly : ∀ (k : ℕ) (p : ℝ → ℝ), Continuous p → Integrable (fun x => p x * irwinHallPDF k x) volume := by
    intro k p hp
    have hsupp : ∀ t : ℝ, t ∉ Set.Icc (0 : ℝ) (k : ℝ) → p t * irwinHallPDF k t = 0 := by
      intro t ht
      by_cases h0 : t < 0
      · rw [irwinHallPDF_eq_zero_of_lt_zero k h0, mul_zero]
      · rw [irwinHallPDF_eq_zero_of_ge k (by by_contra hlt; exact ht ⟨not_lt.mp h0, le_of_not_ge hlt⟩), mul_zero]
    have hbdd : ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) (k : ℝ), |p t| ≤ M := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp.continuousOn
      exact ⟨M, fun t ht => by simpa [Real.norm_eq_abs] using hM t ht⟩
    rcases hbdd with ⟨M, hM⟩
    refine (integrableOn_const (C := max M 0) (s := Set.Icc (0 : ℝ) (k : ℝ))
        (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc |>.mono'
      (hp.measurable.mul (irwinHallPDF_measurable k)).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs]
    by_cases ht : t ∈ Set.Icc (0 : ℝ) (k : ℝ)
    · rw [Set.indicator_of_mem ht, abs_mul, abs_of_nonneg (irwinHallPDF_nonneg k t)]
      calc |p t| * irwinHallPDF k t ≤ max M 0 * 1 :=
            mul_le_mul (le_trans (hM t ht) (le_max_left _ _)) (irwinHallPDF_le_one k t) (irwinHallPDF_nonneg k t) (le_max_right _ _)
        _ = max M 0 := mul_one _
    · rw [Set.indicator_of_notMem ht, hsupp t ht, abs_zero]
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      -- Base case `m = 1`: `f_1 = 1_{[0, 1)}`
      have hI : ∀ (p : ℝ → ℝ), Continuous p →
          ∫ x : ℝ, p x * irwinHallPDF 1 x = ∫ x in (0 : ℝ)..1, p x := by
        intro p hp
        rw [intervalIntegral.integral_of_le (by norm_num), ← MeasureTheory.integral_Ico_eq_integral_Ioc,
            ← integral_indicator measurableSet_Ico]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        unfold irwinHallPDF Set.indicator; simp [Set.mem_Ico]
      constructor
      · rw [hI (fun x : ℝ => x - ((1 : ℕ) : ℝ) / 2) (continuous_id.sub continuous_const)]
        have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun t : ℝ => (t - 1 / 2) ^ 2 / 2) (x - ((1 : ℕ) : ℝ) / 2) x := fun x _ => by
          have h1 : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 x := by simpa using (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
          convert ((h1.pow 2).div_const 2) using 1; norm_num
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_id.sub continuous_const).intervalIntegrable (μ := volume) 0 1)]
        norm_num
      · rw [hI (fun x : ℝ => (x - ((1 : ℕ) : ℝ) / 2) ^ 2) ((continuous_id.sub continuous_const).pow 2)]
        have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun t : ℝ => (t - 1 / 2) ^ 3 / 3) ((x - ((1 : ℕ) : ℝ) / 2) ^ 2) x := fun x _ => by
          have h1 : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 x := by simpa using (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
          convert ((h1.pow 3).div_const 3) using 1; norm_num
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (((continuous_id.sub continuous_const).pow 2).intervalIntegrable (μ := volume) 0 1)]
        norm_num
    | succ m' =>
      obtain ⟨hmean, hvar⟩ := ih (by omega)
      -- Helper: Fubini for `∫ x, p(x) * irwinHallPDF (m'+2) x = ∫ u in Ioc 0 1, ∫ t, p(t + u) * irwinHallPDF (m'+1) t`!
      have hfub : ∀ (p : ℝ → ℝ), Continuous p →
          ∫ x : ℝ, p x * irwinHallPDF (m' + 2) x =
          ∫ u in Set.Ioc (0 : ℝ) 1, ∫ t : ℝ, p (t + u) * irwinHallPDF (m' + 1) t := by
        intro p hp
        have hrew : ∀ x : ℝ, p x * irwinHallPDF (m' + 2) x =
            ∫ u in Set.Ioc (0 : ℝ) 1, p x * irwinHallPDF (m' + 1) (x - u) := fun x => by
          conv_lhs => unfold irwinHallPDF
          rw [intervalIntegral.integral_of_le (by norm_num), ← integral_const_mul]
        simp_rw [hrew]
        -- Show product integrability on `volume.prod (volume.restrict (Ioc 0 1))`
        have hbdd : ∃ M : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) ((m' + 2 : ℕ) : ℝ), |p x| ≤ M := by
          obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp.continuousOn
          exact ⟨M, fun x hx => by simpa [Real.norm_eq_abs] using hM x hx⟩
        rcases hbdd with ⟨M, hM⟩
        have hprod : Integrable (fun q : ℝ × ℝ => p q.1 * irwinHallPDF (m' + 1) (q.1 - q.2))
            (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
          have hbase : Integrable (fun q : ℝ × ℝ => (max M 0) * ((Set.Icc (0 : ℝ) ((m' + 2 : ℕ) : ℝ)).indicator (fun _ => (1 : ℝ)) q.1))
              (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
            have h1 := ((integrableOn_const (μ := volume) (C := (1 : ℝ)) (s := Set.Icc (0 : ℝ) ((m' + 2 : ℕ) : ℝ))
              (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).const_mul (max M 0)
            have h2 := integrableOn_const (μ := volume) (C := (1 : ℝ)) (s := Set.Ioc (0 : ℝ) 1) (hs := measure_Ioc_lt_top.ne)
            exact (h1.mul_prod h2).congr (Filter.Eventually.of_forall fun q => by simp)
          refine hbase.mono' ((hp.measurable.comp measurable_fst).mul
            ((irwinHallPDF_measurable (m' + 1)).comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable ?_
          filter_upwards [MeasureTheory.Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with q hq
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (irwinHallPDF_nonneg _ _)]
          by_cases hx : q.1 ∈ Set.Icc (0 : ℝ) ((m' + 2 : ℕ) : ℝ)
          · rw [Set.indicator_of_mem hx, mul_one]
            calc |p q.1| * irwinHallPDF (m' + 1) (q.1 - q.2) ≤ max M 0 * 1 :=
                  mul_le_mul (le_trans (hM q.1 hx) (le_max_left _ _)) (irwinHallPDF_le_one _ _) (irwinHallPDF_nonneg _ _) (le_max_right _ _)
              _ = max M 0 := mul_one _
          · rw [Set.indicator_of_notMem hx, mul_zero]
            have h0 : irwinHallPDF (m' + 1) (q.1 - q.2) = 0 := by
              by_cases hlt : q.1 < 0
              · exact irwinHallPDF_eq_zero_of_lt_zero _ (by linarith [hq.1])
              · have hge : ((m' + 2 : ℕ) : ℝ) < q.1 := by
                  by_contra hle; exact hx ⟨not_lt.mp hlt, not_lt.mp hle⟩
                exact irwinHallPDF_eq_zero_of_ge _ (by push_cast at hge ⊢; linarith [hq.2])
            rw [h0, mul_zero]
        rw [← MeasureTheory.integral_prod _ hprod, MeasureTheory.integral_prod_symm _ hprod]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        rw [← MeasureTheory.integral_add_right_eq_self (fun t : ℝ => p t * irwinHallPDF (m' + 1) (t - u)) u]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => by simp [add_sub_cancel_right])
      constructor
      · rw [hfub (fun x : ℝ => x - ((m' + 2 : ℕ) : ℝ) / 2) (continuous_id.sub continuous_const)]
        have hinner : ∀ u : ℝ, ∫ t : ℝ, (t + u - ((m' + 2 : ℕ) : ℝ) / 2) * irwinHallPDF (m' + 1) t = u - 1 / 2 := by
          intro u
          have hrew : (fun t : ℝ => (t + u - ((m' + 2 : ℕ) : ℝ) / 2) * irwinHallPDF (m' + 1) t) =
              fun t => (t - ((m' + 1 : ℕ) : ℝ) / 2) * irwinHallPDF (m' + 1) t + (u - 1 / 2) * irwinHallPDF (m' + 1) t := by
            funext t; push_cast; ring
          rw [hrew, integral_add (hint_poly (m' + 1) (fun t => t - ((m' + 1 : ℕ) : ℝ) / 2) (continuous_id.sub continuous_const))
              ((irwinHallPDF_integrable _).const_mul _), hmean, zero_add, integral_const_mul,
              irwinHallPDF_integral_one _ (by omega), mul_one]
        simp_rw [hinner]
        rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => (t - 1 / 2) ^ 2 / 2) (x - 1 / 2) x := fun x _ => by
          have h1 : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 x := by simpa using (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
          convert ((h1.pow 2).div_const 2) using 1; norm_num
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_id.sub continuous_const).intervalIntegrable (μ := volume) 0 1)]
        norm_num
      · rw [hfub (fun x : ℝ => (x - ((m' + 2 : ℕ) : ℝ) / 2) ^ 2) ((continuous_id.sub continuous_const).pow 2)]
        have hinner : ∀ u : ℝ, ∫ t : ℝ, (t + u - ((m' + 2 : ℕ) : ℝ) / 2) ^ 2 * irwinHallPDF (m' + 1) t =
            ((m' + 1 : ℕ) : ℝ) / 12 + (u - 1 / 2) ^ 2 := by
          intro u
          have hrew : (fun t : ℝ => (t + u - ((m' + 2 : ℕ) : ℝ) / 2) ^ 2 * irwinHallPDF (m' + 1) t) =
              fun t => (t - ((m' + 1 : ℕ) : ℝ) / 2) ^ 2 * irwinHallPDF (m' + 1) t +
                2 * (u - 1 / 2) * ((t - ((m' + 1 : ℕ) : ℝ) / 2) * irwinHallPDF (m' + 1) t) +
                (u - 1 / 2) ^ 2 * irwinHallPDF (m' + 1) t := by
            funext t; push_cast; ring
          have hi1 := hint_poly (m' + 1) (fun t => (t - ((m' + 1 : ℕ) : ℝ) / 2) ^ 2) ((continuous_id.sub continuous_const).pow 2)
          have hi2 := (hint_poly (m' + 1) (fun t => t - ((m' + 1 : ℕ) : ℝ) / 2) (continuous_id.sub continuous_const)).const_mul (2 * (u - 1 / 2))
          have hi12 : Integrable (fun t => (t - ((m' + 1 : ℕ) : ℝ) / 2) ^ 2 * irwinHallPDF (m' + 1) t +
              2 * (u - 1 / 2) * ((t - ((m' + 1 : ℕ) : ℝ) / 2) * irwinHallPDF (m' + 1) t)) volume := hi1.add hi2
          have hi3 := (irwinHallPDF_integrable (m' + 1)).const_mul ((u - 1 / 2) ^ 2)
          rw [hrew, integral_add hi12 hi3, integral_add hi1 hi2, hvar, integral_const_mul, hmean, mul_zero,
              add_zero, integral_const_mul, irwinHallPDF_integral_one _ (by omega), mul_one]
        simp_rw [hinner]
        rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun t : ℝ => ((m' + 1 : ℕ) : ℝ) / 12 * t + (t - 1 / 2) ^ 3 / 3)
              (((m' + 1 : ℕ) : ℝ) / 12 + (x - 1 / 2) ^ 2) x := fun x _ => by
          have h1 : HasDerivAt (fun t : ℝ => ((m' + 1 : ℕ) : ℝ) / 12 * t) (((m' + 1 : ℕ) : ℝ) / 12) x := by
            simpa using (hasDerivAt_id x).const_mul (((m' + 1 : ℕ) : ℝ) / 12)
          have h2 : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 x := by simpa using (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
          have h3 : HasDerivAt (fun t : ℝ => (t - 1 / 2) ^ 3 / 3) ((x - 1 / 2) ^ 2) x := by
            convert ((h2.pow 3).div_const 3) using 1; norm_num
          exact h1.add h3
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_const.add ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable (μ := volume) 0 1)]
        push_cast; ring

/-- `Cpe(T_1) = ∫_0^1 h₂(x) dx = 1 / 2`. -/
lemma cpe_irwinHall_one : cpe (irwinHallCDF 1) = 1 / 2 := by
  unfold cpe
  have hF1 : ∀ x : ℝ, irwinHallCDF 1 x = if x ≤ 0 then 0 else if x ≤ 1 then x else 1 := by
    intro x
    by_cases h0 : x ≤ 0
    · rw [if_pos h0, irwinHallCDF_eq_zero_of_nonpos 1 h0]
    · rw [if_neg h0]
      by_cases h1 : x ≤ 1
      · rw [if_pos h1]
        unfold irwinHallCDF
        have hae : ∀ᵐ t ∂(volume.restrict (Set.Iic x)), irwinHallPDF 1 t = (Set.Ico (0 : ℝ) x).indicator (fun _ => (1 : ℝ)) t := by
          have hnex : ∀ᵐ t ∂(volume.restrict (Set.Iic x)), t ≠ x := by
            rw [ae_restrict_iff' measurableSet_Iic]
            filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := x))] with t ht _
            exact ht
          filter_upwards [ae_restrict_mem measurableSet_Iic, hnex] with t ht htx
          unfold irwinHallPDF Set.indicator
          by_cases h0t : 0 ≤ t
          · have hlt : t < x := lt_of_le_of_ne ht htx
            rw [if_pos ⟨h0t, lt_of_lt_of_le hlt h1⟩, if_pos (Set.mem_Ico.mpr ⟨h0t, hlt⟩)]
          · rw [if_neg (by intro h; exact h0t h.1), if_neg (by intro h; exact h0t h.1)]
        rw [integral_congr_ae hae, integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
            Set.inter_eq_left.mpr (fun t (ht : t ∈ Set.Ico (0 : ℝ) x) => ht.2.le), setIntegral_const, smul_eq_mul, mul_one,
            Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]
        ring
      · rw [if_neg h1, irwinHallCDF_eq_one_of_ge (by omega) (by push_cast; linarith)]
  have hsupp : ∫ x : ℝ, binEnt (irwinHallCDF 1 x) = ∫ x in (0 : ℝ)..1, binEnt x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hF1 x]
    by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx, if_neg (not_le.mpr hx.1), if_pos hx.2]
    · rw [Set.indicator_of_notMem hx]
      by_cases h0 : x ≤ 0
      · rw [if_pos h0]; unfold binEnt entTerm; simp
      · rw [if_neg h0, if_neg (by intro h1; exact hx ⟨lt_of_not_ge h0, h1⟩)]; unfold binEnt entTerm; simp
  rw [hsupp]
  -- Evaluate `∫_0^1 (-x log x - (1-x) log (1-x)) dx = 2 * ∫_0^1 (-x log x) dx = 1/2`!
  have hent_int : ∫ x in (0 : ℝ)..1, entTerm x = 1 / 4 := by
    have hcont : Continuous entTerm := by
      have h1 : Continuous (fun x : ℝ => -(max x 0) * Real.log (max x 0)) := by
        have hcomp : Continuous (fun x : ℝ => max x 0 * Real.log (max x 0)) :=
          Real.continuous_mul_log.comp (continuous_id.max (continuous_const (y := (0 : ℝ))))
        simpa [neg_mul] using hcomp.neg
      refine h1.congr fun x => ?_
      unfold entTerm
      by_cases hx : x ≤ 0
      · rw [if_pos hx, max_eq_right hx]; simp
      · rw [if_neg hx, max_eq_left (le_of_not_ge hx)]
    -- Use `ε → 0⁺` on `[ε, 1]` with antiderivative `G(x) = -x^2 / 2 * log x + x^2 / 4`!
    have heps : ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∫ x in ε..1, entTerm x = 1 / 4 - (-ε ^ 2 / 2 * Real.log ε + ε ^ 2 / 4) := by
      intro ε hε0 hε1
      have hd : ∀ x ∈ Set.uIcc ε 1, HasDerivAt (fun t : ℝ => -t ^ 2 / 2 * Real.log t + t ^ 2 / 4) (entTerm x) x := by
        intro x hx
        rw [Set.uIcc_of_le hε1.le] at hx
        have hxpos : 0 < x := lt_of_lt_of_le hε0 hx.1
        have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
          convert ((hasDerivAt_pow 2 x).neg.div_const 2) using 1; ring
        have h2 : HasDerivAt (fun t : ℝ => Real.log t) x⁻¹ x := Real.hasDerivAt_log hxpos.ne'
        have h3 : HasDerivAt (fun t : ℝ => t ^ 2 / 4) (x / 2) x := by
          convert ((hasDerivAt_pow 2 x).div_const 4) using 1; ring
        have htot := (h1.mul h2).add h3
        convert htot using 1
        unfold entTerm
        rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hxpos))]
        field_simp [hxpos.ne']; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable (μ := volume) ε 1)]
      simp only [one_pow, Real.log_one, mul_zero, zero_add]
    -- Take limit `ε → 0⁺`!
    have ht1 : Tendsto (fun ε : ℝ => ∫ x in ε..1, entTerm x) (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..1, entTerm x)) := by
      have hcont_int : Continuous (fun a : ℝ => ∫ x in a..1, entTerm x) := by
        have h := intervalIntegral.continuous_primitive (μ := volume) (a := (0 : ℝ)) (fun a b => hcont.intervalIntegrable (μ := volume) a b)
        have hrew : (fun a : ℝ => ∫ x in a..1, entTerm x) = fun a => (∫ x in (0 : ℝ)..1, entTerm x) - ∫ x in (0 : ℝ)..a, entTerm x := by
          funext a
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable (μ := volume) 0 a) (hcont.intervalIntegrable (μ := volume) a 1)
          linarith
        rw [hrew]; exact continuous_const.sub h
      exact hcont_int.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun ε : ℝ => 1 / 4 - (-ε ^ 2 / 2 * Real.log ε + ε ^ 2 / 4)) (𝓝[>] 0) (𝓝 (1 / 4)) := by
      have hml : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun ε : ℝ => ε * Real.log ε) 0 := Real.continuous_mul_log.continuousAt
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hterm1 : Tendsto (fun ε : ℝ => -ε ^ 2 / 2 * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
        have hrew : (fun ε : ℝ => -ε ^ 2 / 2 * Real.log ε) = fun ε => (-ε / 2) * (ε * Real.log ε) := by
          funext ε; ring
        rw [hrew]
        have hc : ContinuousAt (fun ε : ℝ => -ε / 2) 0 := (continuous_id.neg.div_const 2).continuousAt
        have h0 : Tendsto (fun ε : ℝ => -ε / 2) (𝓝[>] 0) (𝓝 0) := by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        simpa using h0.mul hml
      have hterm2 : Tendsto (fun ε : ℝ => ε ^ 2 / 4) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun ε : ℝ => ε ^ 2 / 4) 0 := ((continuous_pow 2).div_const 4).continuousAt
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.sub (hterm1.add hterm2)
    have hev : (fun ε : ℝ => ∫ x in ε..1, entTerm x) =ᶠ[𝓝[>] 0]
        fun ε => 1 / 4 - (-ε ^ 2 / 2 * Real.log ε + ε ^ 2 / 4) := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
      exact heps ε hε.1 hε.2
    exact tendsto_nhds_unique (ht1.congr' hev) ht2
  have hcont_e : Continuous entTerm := by
    have h1 : Continuous (fun x : ℝ => -(max x 0) * Real.log (max x 0)) := by
      have hcomp : Continuous (fun x : ℝ => max x 0 * Real.log (max x 0)) :=
        Real.continuous_mul_log.comp (continuous_id.max (continuous_const (y := (0 : ℝ))))
      simpa [neg_mul] using hcomp.neg
    refine h1.congr fun x => ?_
    unfold entTerm
    by_cases hx : x ≤ 0
    · rw [if_pos hx, max_eq_right hx]; simp
    · rw [if_neg hx, max_eq_left (le_of_not_ge hx)]
  have hsymm : ∫ x in (0 : ℝ)..1, entTerm (1 - x) = 1 / 4 := by
    have h := intervalIntegral.integral_comp_sub_left (f := entTerm) (a := 0) (b := 1) (1 : ℝ)
    simpa [hent_int] using h
  have hadd : ∫ x in (0 : ℝ)..1, binEnt x = (∫ x in (0 : ℝ)..1, entTerm x) + ∫ x in (0 : ℝ)..1, entTerm (1 - x) :=
    intervalIntegral.integral_add (hcont_e.intervalIntegrable (μ := volume) 0 1)
      ((hcont_e.comp (continuous_const.sub continuous_id)).intervalIntegrable (μ := volume) 0 1)
  rw [hadd, hent_int, hsymm]
  norm_num

/-- Auxiliary integral: `∫ u in Set.Ioo (0 : ℝ) 1, (Real.log ((1 - u) / u)) ^ 2 = Real.pi ^ 2 / 3` (with integrability). -/
lemma integral_log_ratio_sq :
    IntegrableOn (fun u : ℝ => (Real.log ((1 - u) / u)) ^ 2) (Set.Ioo (0 : ℝ) 1) volume ∧
    ∫ u in Set.Ioo (0 : ℝ) 1, (Real.log ((1 - u) / u)) ^ 2 = Real.pi ^ 2 / 3 := by
  -- Step 1: `∫ u in Ioo 0 1, (Real.log u)^2 = 2` (monotone convergence from `[ε, 1]`!).
  have hlog2_int : IntegrableOn (fun u : ℝ => (Real.log u) ^ 2) (Set.Ioo 0 1) volume ∧
      ∫ u in Set.Ioo (0 : ℝ) 1, (Real.log u) ^ 2 = 2 := by
    have hdom : ∀ n : ℕ, ∫ u in ((1 : ℝ) / ((n + 2 : ℕ) : ℝ))..1, (Real.log u) ^ 2 =
        2 - ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) * ((Real.log ((1 : ℝ) / ((n + 2 : ℕ) : ℝ))) ^ 2 -
          2 * Real.log ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) + 2) := by
      intro n
      set ε : ℝ := 1 / ((n + 2 : ℕ) : ℝ)
      have hε0 : 0 < ε := by positivity
      have hε1 : ε ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ))]
        exact_mod_cast (by omega : 1 ≤ n + 2)
      have hd : ∀ x ∈ Set.uIcc ε 1,
          HasDerivAt (fun t : ℝ => t * ((Real.log t) ^ 2 - 2 * Real.log t + 2)) ((Real.log x) ^ 2) x := by
        intro x hx
        rw [Set.uIcc_of_le hε1] at hx
        have hxpos : 0 < x := lt_of_lt_of_le hε0 hx.1
        have hlog := Real.hasDerivAt_log hxpos.ne'
        have hinner : HasDerivAt (fun t : ℝ => (Real.log t) ^ 2 - 2 * Real.log t + 2)
            (2 * Real.log x * x⁻¹ - 2 * x⁻¹) x := by
          have hsq : HasDerivAt (fun t : ℝ => (Real.log t) ^ 2) (2 * Real.log x * x⁻¹) x := by
            convert hlog.pow 2 using 1; ring
          have h2l : HasDerivAt (fun t : ℝ => 2 * Real.log t) (2 * x⁻¹) x := hlog.const_mul 2
          simpa using (hsq.sub h2l).add_const 2
        have hprod := (hasDerivAt_id x).fun_mul hinner
        convert hprod using 1
        · rfl
        · simp only [id]; field_simp [hxpos.ne']; ring
      have hcont : ContinuousOn (fun t : ℝ => (Real.log t) ^ 2) (Set.uIcc ε 1) := by
        rw [Set.uIcc_of_le hε1]
        have hlog_c : ContinuousOn Real.log (Set.Icc ε 1) :=
          Real.continuousOn_log.mono fun t ht => Set.mem_compl_singleton_iff.mpr (lt_of_lt_of_le hε0 ht.1).ne'
        exact hlog_c.pow 2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
      simp [Real.log_one]
    -- Use `lintegral` monotone convergence (`lintegral_iSup`) to get both integrability and exact value `2`!
    have hlim_antideriv : Tendsto (fun n : ℕ =>
        2 - ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) * ((Real.log ((1 : ℝ) / ((n + 2 : ℕ) : ℝ))) ^ 2 -
          2 * Real.log ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) + 2)) atTop (𝓝 2) := by
      -- For `t = n + 2 ≥ 2`, `0 ≤ log t ≤ 2 * t^(1/4)` (`log u ≤ u - 1` at `u = t^(1/4)`), so `(log t)^2 / t ≤ 4 / √t → 0`!
      have hlog_bd : ∀ n : ℕ, |((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) * ((Real.log ((1 : ℝ) / ((n + 2 : ℕ) : ℝ))) ^ 2 -
          2 * Real.log ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) + 2)| ≤ 22 / Real.sqrt ((n + 2 : ℕ) : ℝ) := by
        intro n
        set t : ℝ := ((n + 2 : ℕ) : ℝ)
        have ht2 : (2 : ℝ) ≤ t := by dsimp only [t]; exact_mod_cast (by omega : 2 ≤ n + 2)
        have ht0 : 0 < t := by linarith
        have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
        have hlog_inv : Real.log (1 / t) = -Real.log t := by rw [one_div, Real.log_inv]
        rw [hlog_inv]
        have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
        have hlog_le : Real.log t ≤ 4 * Real.sqrt (Real.sqrt t) := by
          have hq : 0 < Real.sqrt (Real.sqrt t) := Real.sqrt_pos.mpr hst
          have h1 := Real.log_le_sub_one_of_pos hq
          have h2 : Real.log (Real.sqrt (Real.sqrt t)) = Real.log t / 4 := by
            rw [Real.log_sqrt hst.le, Real.log_sqrt ht0.le]; ring
          linarith
        have hsq_le : (Real.log t) ^ 2 ≤ 16 * Real.sqrt t := by
          have h1 : (Real.log t) ^ 2 ≤ (4 * Real.sqrt (Real.sqrt t)) ^ 2 :=
            pow_le_pow_left₀ hlog_nn hlog_le 2
          have h2 : (4 * Real.sqrt (Real.sqrt t)) ^ 2 = 16 * Real.sqrt t := by
            rw [mul_pow, Real.sq_sqrt hst.le]; ring
          linarith
        have hlin_le : Real.log t ≤ 2 * Real.sqrt t := by
          have h1 := Real.log_le_sub_one_of_pos hst
          rw [Real.log_sqrt ht0.le] at h1
          linarith
        have h1_le : 1 ≤ Real.sqrt t := by rw [Real.le_sqrt zero_le_one ht0.le]; linarith
        have hpos_in : 0 ≤ (-Real.log t) ^ 2 - 2 * (-Real.log t) + 2 := by nlinarith
        rw [abs_of_nonneg (mul_nonneg (by positivity) hpos_in)]
        have hnum : (-Real.log t) ^ 2 - 2 * (-Real.log t) + 2 ≤ 22 * Real.sqrt t := by nlinarith
        calc (1 / t) * ((-Real.log t) ^ 2 - 2 * (-Real.log t) + 2)
            ≤ (1 / t) * (22 * Real.sqrt t) := mul_le_mul_of_nonneg_left hnum (by positivity)
          _ = 22 / Real.sqrt t := by
              have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
              field_simp [ht0.ne', hst.ne']; linarith
      have hsqrt_inv : Tendsto (fun n : ℕ => 22 / Real.sqrt ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
        have h2 : Tendsto (fun n : ℕ => Real.sqrt ((n + 2 : ℕ) : ℝ)) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp h1
        simpa using tendsto_const_nhds.div_atTop h2
      have herr_zero : Tendsto (fun n : ℕ => ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) * ((Real.log ((1 : ℝ) / ((n + 2 : ℕ) : ℝ))) ^ 2 -
          2 * Real.log ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) + 2)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using hlog_bd n) hsqrt_inv
      simpa using tendsto_const_nhds.sub herr_zero
    -- Monotone convergence of `lintegral` over `Ioc (1/(n+2)) 1 ↑ Ioo 0 1`!
    let A : ℕ → Set ℝ := fun n => Set.Ioc (1 / ((n + 2 : ℕ) : ℝ)) 1
    have hA_mono : Monotone A := by
      intro m n hmn x hx
      refine ⟨lt_of_le_of_lt ?_ hx.1, hx.2⟩
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : m + 2 ≤ n + 2))
    have hA_union : (⋃ n : ℕ, A n) = Set.Ioo (0 : ℝ) 1 ∪ {1} := by
      ext x; simp only [Set.mem_iUnion, A, Set.mem_Ioc, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
      constructor
      · rintro ⟨n, h1, h2⟩
        have hx0 : 0 < x := lt_trans (by positivity) h1
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · right; rfl
        · left; exact ⟨hx0, hlt⟩
      · rintro (⟨hx0, hx1⟩ | rfl)
        · obtain ⟨N, hN⟩ := exists_nat_gt (1 / x)
          refine ⟨N, ?_, hx1.le⟩
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((N + 2 : ℕ) : ℝ))]
          have h1 : 1 < x * (N : ℝ) := by rw [div_lt_iff₀ hx0] at hN; linarith
          have h2 : (N : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ N + 2)
          nlinarith
        · exact ⟨0, by norm_num, le_refl 1⟩
    have hlint_eq : ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((Real.log u) ^ 2) = ENNReal.ofReal 2 := by
      have hIoc_eq : ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((Real.log u) ^ 2) =
          ∫⁻ u in (⋃ n : ℕ, A n), ENNReal.ofReal ((Real.log u) ^ 2) := by
        rw [hA_union, Set.Ioo_union_right zero_lt_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      rw [hIoc_eq]
      have hmeas_f : Measurable (fun u : ℝ => ENNReal.ofReal ((Real.log u) ^ 2)) :=
        (Real.measurable_log.pow_const 2).ennreal_ofReal
      have hmon_ind : Monotone (fun n : ℕ => (A n).indicator (fun u : ℝ => ENNReal.ofReal ((Real.log u) ^ 2))) := by
        intro m n hmn u
        dsimp only
        by_cases hu : u ∈ A m
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hA_mono hmn hu)]
        · rw [Set.indicator_of_notMem hu]; exact zero_le
      have hiSup_eq : (⋃ n : ℕ, A n).indicator (fun u : ℝ => ENNReal.ofReal ((Real.log u) ^ 2)) =
          fun u => ⨆ n : ℕ, (A n).indicator (fun u : ℝ => ENNReal.ofReal ((Real.log u) ^ 2)) u := by
        funext u
        by_cases hu : u ∈ ⋃ n : ℕ, A n
        · rw [Set.indicator_of_mem hu]
          rcases Set.mem_iUnion.mp hu with ⟨n₀, hn₀⟩
          refine le_antisymm ?_ (iSup_le fun n => Set.indicator_le_self _ _ u)
          exact le_iSup_of_le n₀ (by rw [Set.indicator_of_mem hn₀])
        · rw [Set.indicator_of_notMem hu]
          exact (le_antisymm (iSup_le fun n => by rw [Set.indicator_of_notMem (fun hn => hu (Set.mem_iUnion.mpr ⟨n, hn⟩))]) zero_le).symm
      rw [← lintegral_indicator (MeasurableSet.iUnion fun _ => measurableSet_Ioc), hiSup_eq,
          lintegral_iSup (fun n => hmeas_f.indicator measurableSet_Ioc) hmon_ind]
      have hterm : ∀ n : ℕ, ∫⁻ u, (A n).indicator (fun u : ℝ => ENNReal.ofReal ((Real.log u) ^ 2)) u =
          ENNReal.ofReal (∫ u in ((1 : ℝ) / ((n + 2 : ℕ) : ℝ))..1, (Real.log u) ^ 2) := by
        intro n
        rw [lintegral_indicator measurableSet_Ioc]
        have hε0 : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
        have hε1 : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ n + 2)
        have hcont : ContinuousOn (fun u : ℝ => (Real.log u) ^ 2) (Set.Icc (1 / ((n + 2 : ℕ) : ℝ)) 1) := by
          have hlog_c : ContinuousOn Real.log (Set.Icc (1 / ((n + 2 : ℕ) : ℝ)) 1) :=
            Real.continuousOn_log.mono fun u hu => Set.mem_compl_singleton_iff.mpr (lt_of_lt_of_le hε0 hu.1).ne'
          exact hlog_c.pow 2
        have hint : IntegrableOn (fun u : ℝ => (Real.log u) ^ 2) (A n) volume :=
          hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        rw [intervalIntegral.integral_of_le hε1,
            ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
      have hseq_eq : (fun n : ℕ => ∫⁻ u, (A n).indicator (fun u : ℝ => ENNReal.ofReal ((Real.log u) ^ 2)) u) =
          fun n => ENNReal.ofReal (2 - ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) *
            ((Real.log ((1 : ℝ) / ((n + 2 : ℕ) : ℝ))) ^ 2 - 2 * Real.log ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) + 2)) :=
        funext fun n => by rw [hterm n, hdom n]
      rw [hseq_eq]
      have ht_enn : Tendsto (fun n : ℕ => ENNReal.ofReal (2 - ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) *
          ((Real.log ((1 : ℝ) / ((n + 2 : ℕ) : ℝ))) ^ 2 - 2 * Real.log ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) + 2)))
          atTop (𝓝 (ENNReal.ofReal 2)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_antideriv
      have hmono_seq : Monotone (fun n : ℕ => ENNReal.ofReal (2 - ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) *
          ((Real.log ((1 : ℝ) / ((n + 2 : ℕ) : ℝ))) ^ 2 - 2 * Real.log ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) + 2))) := by
        intro m n hmn
        dsimp only
        rw [← hdom m, ← hdom n, ← hterm m, ← hterm n]
        exact lintegral_mono (hmon_ind hmn)
      exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_seq) ht_enn
    have hint_log2 : IntegrableOn (fun u : ℝ => (Real.log u) ^ 2) (Set.Ioo 0 1) volume := by
      refine ⟨(Real.measurable_log.pow_const 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _), hlint_eq]
      exact ENNReal.ofReal_lt_top
    refine ⟨hint_log2, ?_⟩
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_log2 (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    rw [hlint_eq] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) (by norm_num)).mp h1
  -- Step 2: `∫ u in Ioo 0 1, (Real.log (1 - u))^2 = 2` by `u ↦ 1 - u`!
  have hlog1m_int : IntegrableOn (fun u : ℝ => (Real.log (1 - u)) ^ 2) (Set.Ioo 0 1) volume ∧
      ∫ u in Set.Ioo (0 : ℝ) 1, (Real.log (1 - u)) ^ 2 = 2 := by
    let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.subLeft (1 : ℝ)
    have hmp : MeasurePreserving e (volume.restrict (Set.Ioo (0 : ℝ) 1)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      have hmp0 : MeasurePreserving e volume volume := Measure.measurePreserving_sub_left volume 1
      have hpre : e ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
        ext u
        change 0 < 1 - u ∧ 1 - u < 1 ↔ 0 < u ∧ u < 1
        constructor <;> intro h <;> constructor <;> linarith
      have h := hmp0.restrict_preimage (s := Set.Ioo (0 : ℝ) 1) measurableSet_Ioo
      rwa [hpre] at h
    have hint : IntegrableOn (fun u : ℝ => (Real.log (1 - u)) ^ 2) (Set.Ioo 0 1) volume :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hlog2_int.1
    refine ⟨hint, ?_⟩
    have heq := hmp.integral_comp' (g := fun u : ℝ => (Real.log u) ^ 2)
    exact heq.trans hlog2_int.2
  -- Step 3: `∫ u in Ioo 0 1, (-Real.log u) * (-Real.log (1 - u)) = 2 - Real.pi ^ 2 / 6` via Tonelli + `hasSum_zeta_two`!
  have hcross_int : IntegrableOn (fun u : ℝ => (-Real.log u) * (-Real.log (1 - u))) (Set.Ioo 0 1) volume ∧
      ∫ u in Set.Ioo (0 : ℝ) 1, (-Real.log u) * (-Real.log (1 - u)) = 2 - Real.pi ^ 2 / 6 := by
    -- Helper: `∫ u in Ioo 0 1, (-Real.log u) * u^(n + 1) = 1 / ((n + 2 : ℝ)^2)`!
    have hterm_int : ∀ n : ℕ, ∫⁻ u in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((-Real.log u) * u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) =
        ENNReal.ofReal (1 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ 2)) := by
      intro n
      have hcont : Continuous (fun u : ℝ => -(max u 0 * Real.log (max u 0)) * (max u 0) ^ n / ((n + 1 : ℕ) : ℝ)) := by
        have hml : Continuous (fun u : ℝ => max u 0 * Real.log (max u 0)) :=
          Real.continuous_mul_log.comp (continuous_id.max (continuous_const (y := (0 : ℝ))))
        exact ((hml.neg.mul ((continuous_id.max (continuous_const (y := (0 : ℝ)))).pow n)).div_const _)
      have hI : ∫ u in (0 : ℝ)..1, (-Real.log u) * u ^ (n + 1) / ((n + 1 : ℕ) : ℝ) =
          1 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ 2) := by
        -- Compare on `[ε, 1]` with antiderivative `G(u) = (u^(n+2) / (n+2)) * (-log u + 1/(n+2)) / (n+1)`!
        have heps : ∀ ε : ℝ, 0 < ε → ε < 1 →
            ∫ u in ε..1, (-(max u 0 * Real.log (max u 0)) * (max u 0) ^ n / ((n + 1 : ℕ) : ℝ)) =
            1 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ 2) -
              (ε ^ (n + 2) / ((n + 2 : ℕ) : ℝ) * (-Real.log ε + 1 / ((n + 2 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ)) := by
          intro ε hε0 hε1
          set m : ℝ := ((n + 2 : ℕ) : ℝ)
          have hm0 : (0 : ℝ) < m := by positivity
          have hd : ∀ x ∈ Set.uIcc ε 1,
              HasDerivAt (fun t : ℝ => t ^ (n + 2) / m * (-Real.log t + 1 / m) / ((n + 1 : ℕ) : ℝ))
                (-(max x 0 * Real.log (max x 0)) * (max x 0) ^ n / ((n + 1 : ℕ) : ℝ)) x := by
            intro x hx
            rw [Set.uIcc_of_le hε1.le] at hx
            have hxpos : 0 < x := lt_of_lt_of_le hε0 hx.1
            have h1 : HasDerivAt (fun t : ℝ => t ^ (n + 2) / m) (x ^ (n + 1)) x := by
              have hp := hasDerivAt_pow (n + 2) x
              convert hp.div_const m using 1
              have hm_eq : ((n + 2 : ℕ) : ℝ) = m := rfl
              rw [hm_eq]; field_simp [hm0.ne']; congr 1
            have h2 : HasDerivAt (fun t : ℝ => -Real.log t + 1 / m) (-x⁻¹) x := by
              simpa using (Real.hasDerivAt_log hxpos.ne').neg.add_const (1 / m)
            have h3 := (h1.mul h2).div_const ((n + 1 : ℕ) : ℝ)
            convert h3 using 1
            rw [max_eq_left hxpos.le]
            have hpow1 : x ^ (n + 2) * x⁻¹ = x ^ (n + 1) := by
              rw [pow_succ, mul_assoc, mul_inv_cancel₀ hxpos.ne', mul_one]
            have hpow2 : x * x ^ n = x ^ (n + 1) := by rw [pow_succ']
            have hnum : -(x * Real.log x * x ^ n) = x ^ (n + 1) * (-Real.log x + 1 / m) + x ^ (n + 2) / m * -x⁻¹ := by
              calc -(x * Real.log x * x ^ n) = -(Real.log x * (x * x ^ n)) := by ring
                _ = -(Real.log x * x ^ (n + 1)) := by rw [hpow2]
                _ = x ^ (n + 1) * (-Real.log x + 1 / m) - x ^ (n + 1) / m := by ring
                _ = x ^ (n + 1) * (-Real.log x + 1 / m) - (x ^ (n + 2) * x⁻¹) / m := by rw [hpow1]
                _ = x ^ (n + 1) * (-Real.log x + 1 / m) + x ^ (n + 2) / m * -x⁻¹ := by ring
            rw [← hnum]; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable (μ := volume) ε 1)]
          simp only [one_pow, Real.log_one, neg_zero, zero_add]
          have h1 : 1 / ((n + 2 : ℕ) : ℝ) * (1 / ((n + 2 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) =
              1 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ 2) := by ring
          rw [h1]
        -- Limit as `ε → 0⁺`!
        have ht1 : Tendsto (fun ε : ℝ => ∫ u in ε..1, -(max u 0 * Real.log (max u 0)) * (max u 0) ^ n / ((n + 1 : ℕ) : ℝ))
            (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..1, -(max u 0 * Real.log (max u 0)) * (max u 0) ^ n / ((n + 1 : ℕ) : ℝ))) := by
          have hcont_int : Continuous (fun a : ℝ => ∫ u in a..1, -(max u 0 * Real.log (max u 0)) * (max u 0) ^ n / ((n + 1 : ℕ) : ℝ)) := by
            have h := intervalIntegral.continuous_primitive (μ := volume) (a := (0 : ℝ)) (fun a b => hcont.intervalIntegrable (μ := volume) a b)
            have hrew : (fun a : ℝ => ∫ u in a..1, -(max u 0 * Real.log (max u 0)) * (max u 0) ^ n / ((n + 1 : ℕ) : ℝ)) =
                fun a => (∫ u in (0 : ℝ)..1, -(max u 0 * Real.log (max u 0)) * (max u 0) ^ n / ((n + 1 : ℕ) : ℝ)) -
                  ∫ u in (0 : ℝ)..a, -(max u 0 * Real.log (max u 0)) * (max u 0) ^ n / ((n + 1 : ℕ) : ℝ) := by
              funext a
              have hadd := intervalIntegral.integral_add_adjacent_intervals
                (hcont.intervalIntegrable (μ := volume) 0 a) (hcont.intervalIntegrable (μ := volume) a 1)
              linarith
            rw [hrew]; exact continuous_const.sub h
          exact hcont_int.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have ht2 : Tendsto (fun ε : ℝ => 1 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ 2) -
            (ε ^ (n + 2) / ((n + 2 : ℕ) : ℝ) * (-Real.log ε + 1 / ((n + 2 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ)))
            (𝓝[>] 0) (𝓝 (1 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ 2))) := by
          have hml : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
            have hc : ContinuousAt (fun ε : ℝ => ε * Real.log ε) 0 := Real.continuous_mul_log.continuousAt
            simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
          have hpow : Tendsto (fun ε : ℝ => ε ^ (n + 1)) (𝓝[>] 0) (𝓝 0) := by
            have hc : ContinuousAt (fun ε : ℝ => ε ^ (n + 1)) 0 := (continuous_pow (n + 1)).continuousAt
            simpa [zero_pow (Nat.succ_ne_zero n)] using hc.tendsto.mono_left nhdsWithin_le_nhds
          have hpow2 : Tendsto (fun ε : ℝ => ε ^ (n + 2)) (𝓝[>] 0) (𝓝 0) := by
            have hc : ContinuousAt (fun ε : ℝ => ε ^ (n + 2)) 0 := (continuous_pow (n + 2)).continuousAt
            simpa [zero_pow (Nat.succ_ne_zero (n + 1))] using hc.tendsto.mono_left nhdsWithin_le_nhds
          have hrew : (fun ε : ℝ => ε ^ (n + 2) / ((n + 2 : ℕ) : ℝ) * (-Real.log ε + 1 / ((n + 2 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ)) =
              fun ε => (-(ε ^ (n + 1) * (ε * Real.log ε)) + ε ^ (n + 2) / ((n + 2 : ℕ) : ℝ)) /
                (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
            funext ε; rw [pow_succ]; ring
          have h0 : Tendsto (fun ε : ℝ => ε ^ (n + 2) / ((n + 2 : ℕ) : ℝ) * (-Real.log ε + 1 / ((n + 2 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ)) (𝓝[>] 0) (𝓝 0) := by
            rw [hrew]
            have ha : Tendsto (fun ε : ℝ => -(ε ^ (n + 1) * (ε * Real.log ε))) (𝓝[>] 0) (𝓝 0) := by
              simpa using (hpow.mul hml).neg
            have hb : Tendsto (fun ε : ℝ => ε ^ (n + 2) / ((n + 2 : ℕ) : ℝ)) (𝓝[>] 0) (𝓝 0) := by
              simpa using hpow2.div_const (((n + 2 : ℕ) : ℝ))
            simpa using (ha.add hb).div_const (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))
          simpa using tendsto_const_nhds.sub h0
        have hev : (fun ε : ℝ => ∫ u in ε..1, -(max u 0 * Real.log (max u 0)) * (max u 0) ^ n / ((n + 1 : ℕ) : ℝ)) =ᶠ[𝓝[>] 0]
            fun ε => 1 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ 2) -
              (ε ^ (n + 2) / ((n + 2 : ℕ) : ℝ) * (-Real.log ε + 1 / ((n + 2 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ)) := by
          filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
          exact heps ε hε.1 hε.2
        have hval := tendsto_nhds_unique (ht1.congr' hev) ht2
        rw [← hval, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
            intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
        rw [max_eq_left hu.1.le, pow_succ']; ring
      have hint_n : IntegrableOn (fun u : ℝ => (-Real.log u) * u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (Set.Ioo 0 1) volume := by
        refine (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun (fun u hu => ?_) measurableSet_Ioo
        dsimp only; rw [max_eq_left hu.1.le, pow_succ']; ring
      rw [← hI, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ofReal_integral_eq_lintegral_ofReal hint_n]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact div_nonneg (mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le)) (pow_nonneg hu.1.le _)) (by positivity)
    -- Sum over `n : ℕ` via `lintegral_tsum`!
    have hlint_cross : ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((-Real.log u) * (-Real.log (1 - u))) =
        ENNReal.ofReal (2 - Real.pi ^ 2 / 6) := by
      have hae : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
          ENNReal.ofReal ((-Real.log u) * (-Real.log (1 - u))) =
          ∑' n : ℕ, ENNReal.ofReal ((-Real.log u) * u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hlog1m : HasSum (fun n : ℕ => u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (-Real.log (1 - u)) := by
          simpa [Nat.cast_add, Nat.cast_one] using
            Real.hasSum_pow_div_log_of_abs_lt_one (x := u) (by rw [abs_of_pos hu.1]; exact hu.2)
        have hmul : HasSum (fun n : ℕ => (-Real.log u) * u ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
            ((-Real.log u) * (-Real.log (1 - u))) := by
          have h := hlog1m.mul_left (-Real.log u)
          convert h using 1
          funext n; ring
        rw [← hmul.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n =>
          div_nonneg (mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le)) (pow_nonneg hu.1.le _)) (by positivity))
          hmul.summable]
      have hmeas_n : ∀ n : ℕ, AEMeasurable (fun a : ℝ => ENNReal.ofReal (-Real.log a * a ^ (n + 1) / ((n + 1 : ℕ) : ℝ)))
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun n =>
        (((Real.measurable_log.neg.mul (measurable_id.pow_const (n + 1))).div_const _).ennreal_ofReal).aemeasurable
      rw [lintegral_congr_ae hae, lintegral_tsum hmeas_n]
      simp_rw [hterm_int]
      -- Compute `∑' n : ℕ, 1 / ((n + 1) * (n + 2)^2) = 2 - π^2 / 6`!
      have hzeta : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
        have hz := hasSum_zeta_two
        have h0 := (hasSum_nat_add_iff' 2).mpr hz
        have hsum2 : ∑ i ∈ Finset.range 2, (1 : ℝ) / (i : ℝ) ^ 2 = 1 := by
          rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
        rw [hsum2] at h0
        simpa [Nat.cast_add] using h0
      have htel : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) 1 := by
        rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by
          rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : n + 1 ≤ n + 2)))]
        have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((1 : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) =
            1 - 1 / ((N + 1 : ℕ) : ℝ) := by
          intro N; induction N with
          | zero => simp
          | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
        simp_rw [hpart]
        have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        simpa using tendsto_const_nhds.sub hinv
      have hcomb : HasSum (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ 2)) (2 - Real.pi ^ 2 / 6) := by
        have hdiff := htel.sub hzeta
        have hrew : (fun n : ℕ => ((1 : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) - 1 / ((n + 2 : ℕ) : ℝ) ^ 2) =
            fun n => 1 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ 2) := by
          funext n
          have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          have h2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
          field_simp [h1.ne', h2.ne']
          push_cast; ring
        rw [hrew] at hdiff
        convert hdiff using 1; ring
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hcomb.summable, hcomb.tsum_eq]
    have hint_cross : IntegrableOn (fun u : ℝ => (-Real.log u) * (-Real.log (1 - u))) (Set.Ioo 0 1) volume := by
      refine ⟨(Real.measurable_log.neg.mul (Real.measurable_log.comp (measurable_const.sub measurable_id)).neg).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal]
      · rw [hlint_cross]; exact ENNReal.ofReal_lt_top
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le))
          (neg_nonneg.mpr (Real.log_nonpos (by linarith [hu.2]) (by linarith [hu.1])))
    refine ⟨hint_cross, ?_⟩
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_cross (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le))
        (neg_nonneg.mpr (Real.log_nonpos (by linarith [hu.2]) (by linarith [hu.1]))))
    rw [hlint_cross] at h1
    have h2pi_nn : 0 ≤ 2 - Real.pi ^ 2 / 6 := by
      -- Since `∫ (-log u)(-log(1-u)) ≥ 0` and `ENNReal.ofReal` matches!
      -- Wait: `π < 3.15 < √12`, so `π^2 / 6 < 2`! Actually `Real.pi_lt_d2` gives `π < 3.15`!
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      nlinarith [Real.pi_pos]
    exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioo fun u hu =>
      mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le))
        (neg_nonneg.mpr (Real.log_nonpos (by linarith [hu.2]) (by linarith [hu.1])))) h2pi_nn).mp h1
  -- Step 4: Combine `(log ((1-u)/u))^2 = (log (1-u))^2 + (log u)^2 - 2 * (-log u)(-log (1-u))`!
  have hrew : ∀ u ∈ Set.Ioo (0 : ℝ) 1, (Real.log ((1 - u) / u)) ^ 2 =
      ((Real.log (1 - u)) ^ 2 + (Real.log u) ^ 2) - 2 * ((-Real.log u) * (-Real.log (1 - u))) := by
    intro u hu
    rw [Real.log_div (by linarith [hu.2]) hu.1.ne']; ring
  refine ⟨((hlog1m_int.1.add hlog2_int.1).sub (hcross_int.1.const_mul 2)).congr_fun (fun u hu => (hrew u hu).symm) measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hrew]
  have h1 := integral_sub (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (hlog1m_int.1.add hlog2_int.1) (hcross_int.1.const_mul 2)
  dsimp only [Pi.add_apply] at h1
  have h2 := integral_add (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) hlog1m_int.1 hlog2_int.1
  rw [h1, h2, integral_const_mul, hlog1m_int.2, hlog2_int.2, hcross_int.2]
  ring

/-- Helper: `irwinHallPDF m` is continuous for `m ≥ 2` and strictly positive on `(0, m)` for `m ≥ 1`. -/
lemma irwinHallPDF_continuous {m : ℕ} (hm : 2 ≤ m) : Continuous (irwinHallPDF m) := by
  have hm' : ∃ k : ℕ, m = k + 2 := ⟨m - 2, by omega⟩
  rcases hm' with ⟨k, rfl⟩
  refine Metric.continuous_iff.mpr fun x ε hε => ⟨ε / 2, by linarith, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hint_g := irwinHallPDF_integrable (k + 1)
  have hshift : ∀ z : ℝ, irwinHallPDF (k + 2) z = ∫ t in (z - 1)..z, irwinHallPDF (k + 1) t := by
    intro z; conv_lhs => unfold irwinHallPDF
    have h := intervalIntegral.integral_comp_sub_left (f := irwinHallPDF (k + 1)) (a := 0) (b := 1) z
    simpa using h
  rw [hshift x, hshift y]
  have hsplit : (∫ t in (x - 1)..x, irwinHallPDF (k + 1) t) - (∫ t in (y - 1)..y, irwinHallPDF (k + 1) t) =
      (∫ t in y..x, irwinHallPDF (k + 1) t) - (∫ t in (y - 1)..(x - 1), irwinHallPDF (k + 1) t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_g.intervalIntegrable (a := x - 1) (b := y - 1))
      (hint_g.intervalIntegrable (a := y - 1) (b := y))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_g.intervalIntegrable (a := x - 1) (b := x))
      (hint_g.intervalIntegrable (a := x) (b := y))
    have h3 := intervalIntegral.integral_symm (μ := volume) x y (f := irwinHallPDF (k + 1))
    have h4 := intervalIntegral.integral_symm (μ := volume) (x - 1) (y - 1) (f := irwinHallPDF (k + 1))
    linarith
  rw [abs_sub_comm, hsplit]
  have hbd1 : |∫ t in y..x, irwinHallPDF (k + 1) t| ≤ |x - y| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := 1)
      (f := irwinHallPDF (k + 1)) (fun t _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (irwinHallPDF_nonneg _ _)]; exact irwinHallPDF_le_one _ _)
    simpa [Real.norm_eq_abs] using h
  have hbd2 : |∫ t in (y - 1)..(x - 1), irwinHallPDF (k + 1) t| ≤ |x - y| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := y - 1) (b := x - 1) (C := 1)
      (f := irwinHallPDF (k + 1)) (fun t _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (irwinHallPDF_nonneg _ _)]; exact irwinHallPDF_le_one _ _)
    have heq : |(x - 1) - (y - 1)| = |x - y| := by ring_nf
    simpa [Real.norm_eq_abs, heq] using h
  calc |(∫ t in y..x, irwinHallPDF (k + 1) t) - (∫ t in (y - 1)..(x - 1), irwinHallPDF (k + 1) t)|
      ≤ |∫ t in y..x, irwinHallPDF (k + 1) t| + |∫ t in (y - 1)..(x - 1), irwinHallPDF (k + 1) t| := abs_sub _ _
    _ ≤ |x - y| + |x - y| := add_le_add hbd1 hbd2
    _ = 2 * |y - x| := by rw [abs_sub_comm]; ring
    _ < ε := by linarith

lemma irwinHallPDF_pos_on_Ioo : ∀ (m : ℕ), 1 ≤ m → ∀ x : ℝ, 0 < x → x < (m : ℝ) → 0 < irwinHallPDF m x
  | 0, hm, _, _, _ => by omega
  | 1, _, x, hx0, hx1 => by
    unfold irwinHallPDF; rw [if_pos ⟨hx0.le, by simpa using hx1⟩]; exact zero_lt_one
  | m + 2, _, x, hx0, hx1 => by
    conv_rhs => unfold irwinHallPDF
    -- Choose a nonempty subinterval `[a, b] ⊆ [0, 1]` where `x - u ∈ (0, m + 1)`!
    let a : ℝ := max 0 (x - ((m + 1 : ℕ) : ℝ))
    let b : ℝ := min 1 x
    have hab : a < b := by
      dsimp only [a, b]
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      refine ⟨⟨zero_lt_one, hx0⟩, ⟨?_, ?_⟩⟩
      · push_cast at hx1 ⊢; linarith
      · have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        linarith
    have ha0 : 0 ≤ a := le_max_left _ _
    have hb1 : b ≤ 1 := min_le_left _ _
    let mid : ℝ := (a + b) / 2
    let δ : ℝ := (b - a) / 4
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hsub : Set.Icc (mid - δ) (mid + δ) ⊆ Set.Ioc (0 : ℝ) 1 := by
      intro u hu
      refine ⟨lt_of_le_of_lt ha0 (by dsimp only [mid, δ] at hu ⊢; linarith [hu.1]),
        le_trans (by dsimp only [mid, δ] at hu ⊢; linarith [hu.2]) hb1⟩
    have hpos_on : ∀ u ∈ Set.Icc (mid - δ) (mid + δ), 0 < irwinHallPDF (m + 1) (x - u) := by
      intro u hu
      have hu_a : a < u := by dsimp only [mid, δ] at hu ⊢; linarith [hu.1]
      have hu_b : u < b := by dsimp only [mid, δ] at hu ⊢; linarith [hu.2]
      refine irwinHallPDF_pos_on_Ioo (m + 1) (by omega) (x - u) ?_ ?_
      · have : u < x := lt_of_lt_of_le hu_b (min_le_right _ _); linarith
      · have : x - ((m + 1 : ℕ) : ℝ) < u := lt_of_le_of_lt (le_max_right _ _) hu_a; linarith
    -- For `m = 0`, `irwinHallPDF 1 (x - u) = 1` on `[mid - δ, mid + δ]`; for `m ≥ 1`, continuous positive on compact `[mid - δ, mid + δ]` has positive minimum!
    have hmin : ∃ c : ℝ, 0 < c ∧ ∀ u ∈ Set.Icc (mid - δ) (mid + δ), c ≤ irwinHallPDF (m + 1) (x - u) := by
      cases m with
      | zero =>
        refine ⟨1, zero_lt_one, fun u hu => ?_⟩
        have hpos := hpos_on u hu
        unfold irwinHallPDF at hpos ⊢
        split_ifs at hpos ⊢ <;> linarith
      | succ m' =>
        have hcont : Continuous (fun u : ℝ => irwinHallPDF (m' + 2) (x - u)) :=
          (irwinHallPDF_continuous (by omega)).comp (continuous_const.sub continuous_id)
        obtain ⟨u₀, hu₀, hmin_u₀⟩ := isCompact_Icc.exists_isMinOn
          (Set.nonempty_Icc.mpr (by linarith : mid - δ ≤ mid + δ)) hcont.continuousOn
        exact ⟨irwinHallPDF (m' + 2) (x - u₀), hpos_on u₀ hu₀, fun u hu => hmin_u₀ hu⟩
    rcases hmin with ⟨c, hc0, hc⟩
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hint1 : IntegrableOn (fun u : ℝ => irwinHallPDF (m + 1) (x - u)) (Set.Ioc 0 1) volume := by
      have h1 := ((irwinHallPDF_integrable (m + 1)).comp_sub_left x).integrableOn (s := Set.Ioc 0 1)
      exact h1
    have hle1 : ∫ u in Set.Icc (mid - δ) (mid + δ), (c : ℝ) ≤
        ∫ u in Set.Ioc (0 : ℝ) 1, irwinHallPDF (m + 1) (x - u) := by
      calc ∫ u in Set.Icc (mid - δ) (mid + δ), (c : ℝ)
          ≤ ∫ u in Set.Icc (mid - δ) (mid + δ), irwinHallPDF (m + 1) (x - u) :=
            setIntegral_mono_on (integrableOn_const (μ := volume) (hs := measure_Icc_lt_top.ne))
              (hint1.mono_set hsub) measurableSet_Icc hc
        _ ≤ ∫ u in Set.Ioc (0 : ℝ) 1, irwinHallPDF (m + 1) (x - u) :=
            setIntegral_mono_set hint1 (Filter.Eventually.of_forall fun u => irwinHallPDF_nonneg _ _)
              (Filter.Eventually.of_forall hsub)
    have hval : ∫ u in Set.Icc (mid - δ) (mid + δ), (c : ℝ) = 2 * δ * c := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith)]; ring
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hδ) hc0]

/-- **Theorem 2(b) variance upper bound on `Cpe(T_m)`** (`eq:Ak-cpe`, second inequality):
    For every `m ≥ 1`, `Cpe(T_m) ≤ (π / 6) * √m`. -/
theorem cpe_irwinHall_le {m : ℕ} (hm : 1 ≤ m) :
    cpe (irwinHallCDF m) ≤ (Real.pi / 6) * Real.sqrt m := by
  by_cases hm1 : m = 1
  · subst hm1
    rw [cpe_irwinHall_one, Nat.cast_one, Real.sqrt_one, mul_one]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    linarith
  · have hm2 : 2 ≤ m := by omega
    have hf_cont : Continuous (irwinHallPDF m) := irwinHallPDF_continuous hm2
    have hF_deriv : ∀ x : ℝ, HasDerivAt (irwinHallCDF m) (irwinHallPDF m x) x := by
      intro x
      have hrew : ∀ y : ℝ, irwinHallCDF m y = ∫ t in (0 : ℝ)..y, irwinHallPDF m t := by
        intro y
        rcases le_total 0 y with hy | hy
        · unfold irwinHallCDF
          rw [intervalIntegral.integral_of_le hy]
          have hunion : Set.Iic (0 : ℝ) ∪ Set.Ioc (0 : ℝ) y = Set.Iic y := Set.Iic_union_Ioc_eq_Iic hy
          have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc (0 : ℝ) y) :=
            Set.disjoint_left.mpr fun t h1 h2 => not_lt_of_ge h1 h2.1
          have hadd := setIntegral_union hdisj measurableSet_Ioc
            (irwinHallPDF_integrable m).integrableOn (irwinHallPDF_integrable m).integrableOn
          rw [hunion] at hadd
          have h0 : ∫ t in Set.Iic (0 : ℝ), irwinHallPDF m t = 0 := irwinHallCDF_eq_zero_of_nonpos m (le_refl 0)
          linarith
        · rw [irwinHallCDF_eq_zero_of_nonpos m hy, intervalIntegral.integral_symm,
              intervalIntegral.integral_of_le hy]
          have h0 : ∫ t in Set.Ioc y 0, irwinHallPDF m t = 0 := by
            have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioc y 0)), irwinHallPDF m t = 0 := by
              have hne0 : ∀ᵐ t ∂(volume.restrict (Set.Ioc y 0)), t ≠ 0 := by
                rw [ae_restrict_iff' measurableSet_Ioc]
                filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := (0 : ℝ)))] with t ht _
                exact ht
              filter_upwards [ae_restrict_mem measurableSet_Ioc, hne0] with t ht ht0
              exact irwinHallPDF_eq_zero_of_lt_zero m (lt_of_le_of_ne ht.2 ht0)
            rw [integral_congr_ae hae, integral_zero]
          rw [h0, neg_zero]
      have hfun : irwinHallCDF m = fun y => ∫ t in (0 : ℝ)..y, irwinHallPDF m t := funext hrew
      rw [hfun]
      exact intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 x)
        (hf_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hf_cont.continuousAt
    have hF_cont : Continuous (irwinHallCDF m) :=
      continuous_iff_continuousAt.mpr fun x => (hF_deriv x).continuousAt
    have hF_Ioo : ∀ x : ℝ, 0 < x → x < (m : ℝ) → 0 < irwinHallCDF m x ∧ irwinHallCDF m x < 1 := by
      intro x hx0 hxm
      constructor
      · -- `F_m(x) = ∫_0^x f_m > 0` since `f_m > 0` on `(0, x)`!
        unfold irwinHallCDF
        obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn
          (Set.nonempty_Icc.mpr (by linarith : x / 4 ≤ 3 * x / 4)) hf_cont.continuousOn
        have hc0 : 0 < irwinHallPDF m u₀ :=
          irwinHallPDF_pos_on_Ioo m hm u₀ (by linarith [hu₀.1]) (by linarith [hu₀.2])
        have hsub : Set.Icc (x / 4) (3 * x / 4) ⊆ Set.Iic x := fun t ht => by
          have ht2 : t ≤ 3 * x / 4 := ht.2
          exact le_trans ht2 (by linarith)
        have hle : (x / 2) * irwinHallPDF m u₀ ≤ ∫ t in Set.Iic x, irwinHallPDF m t := by
          calc (x / 2) * irwinHallPDF m u₀
              = ∫ _ in Set.Icc (x / 4) (3 * x / 4), irwinHallPDF m u₀ := by
                rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
                    ENNReal.toReal_ofReal (by linarith)]; ring
            _ ≤ ∫ t in Set.Icc (x / 4) (3 * x / 4), irwinHallPDF m t :=
                setIntegral_mono_on (integrableOn_const (μ := volume) (hs := measure_Icc_lt_top.ne))
                  (irwinHallPDF_integrable m).integrableOn measurableSet_Icc fun t ht => hmin ht
            _ ≤ ∫ t in Set.Iic x, irwinHallPDF m t :=
                setIntegral_mono_set (irwinHallPDF_integrable m).integrableOn
                  (Filter.Eventually.of_forall fun t => irwinHallPDF_nonneg m t)
                  (Filter.Eventually.of_forall hsub)
        linarith [mul_pos (by linarith : 0 < x / 2) hc0]
      · -- `1 - F_m(x) = ∫_x^m f_m > 0`!
        have hdiff : 1 - irwinHallCDF m x = ∫ t in Set.Ioc x (m : ℝ), irwinHallPDF m t := by
          rw [← irwinHallCDF_eq_one_of_ge hm (le_refl (m : ℝ))]
          unfold irwinHallCDF
          have hunion : Set.Iic x ∪ Set.Ioc x (m : ℝ) = Set.Iic (m : ℝ) := Set.Iic_union_Ioc_eq_Iic hxm.le
          have hdisj : Disjoint (Set.Iic x) (Set.Ioc x (m : ℝ)) :=
            Set.disjoint_left.mpr fun t h1 h2 => not_lt_of_ge h1 h2.1
          have hadd := setIntegral_union hdisj measurableSet_Ioc
            (irwinHallPDF_integrable m).integrableOn (irwinHallPDF_integrable m).integrableOn
          rw [hunion] at hadd; linarith
        set a := (3 * x + (m : ℝ)) / 4
        set b := (x + 3 * (m : ℝ)) / 4
        obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn
          (Set.nonempty_Icc.mpr (by dsimp only [a, b]; linarith : a ≤ b)) hf_cont.continuousOn
        have hc0 : 0 < irwinHallPDF m u₀ :=
          irwinHallPDF_pos_on_Ioo m hm u₀ (by dsimp only [a] at hu₀; linarith [hu₀.1])
            (by dsimp only [b] at hu₀; linarith [hu₀.2])
        have hsub : Set.Icc a b ⊆ Set.Ioc x (m : ℝ) := fun t ht =>
          ⟨by dsimp only [a] at ht; linarith [ht.1], by dsimp only [b] at ht; linarith [ht.2]⟩
        have hle : ((m : ℝ) - x) / 2 * irwinHallPDF m u₀ ≤ ∫ t in Set.Ioc x (m : ℝ), irwinHallPDF m t := by
          calc ((m : ℝ) - x) / 2 * irwinHallPDF m u₀
              = ∫ _ in Set.Icc a b, irwinHallPDF m u₀ := by
                  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
                      ENNReal.toReal_ofReal (by dsimp only [a, b]; linarith)]
                  dsimp only [a, b]; ring
            _ ≤ ∫ t in Set.Icc a b, irwinHallPDF m t :=
                setIntegral_mono_on (integrableOn_const (μ := volume) (hs := measure_Icc_lt_top.ne))
                  (irwinHallPDF_integrable m).integrableOn measurableSet_Icc fun t ht => hmin ht
            _ ≤ ∫ t in Set.Ioc x (m : ℝ), irwinHallPDF m t :=
                setIntegral_mono_set (irwinHallPDF_integrable m).integrableOn
                  (Filter.Eventually.of_forall fun t => irwinHallPDF_nonneg m t)
                  (Filter.Eventually.of_forall hsub)
        linarith [mul_pos (by linarith : 0 < ((m : ℝ) - x) / 2) hc0]
    -- For every `δ ∈ (0, 1/2)`, bound `∫_δ^{m-δ} h₂(F_m(x)) dx` by IBP + Cauchy–Schwarz + change of variable!
    have hbinEnt_deriv : ∀ u : ℝ, 0 < u → u < 1 → HasDerivAt binEnt (Real.log ((1 - u) / u)) u := by
      intro u hu0 hu1
      have h1 : HasDerivAt (fun t : ℝ => -t * Real.log t) (-Real.log u - 1) u := by
        have h := ((hasDerivAt_id u).fun_neg).fun_mul (Real.hasDerivAt_log hu0.ne')
        convert h using 1
        · rfl
        · simp only [id]; field_simp [hu0.ne']; ring
      have h2 : HasDerivAt (fun t : ℝ => -(1 - t) * Real.log (1 - t)) (Real.log (1 - u) + 1) u := by
        have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by simpa using (hasDerivAt_id u).const_sub 1
        have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-((1 - u)⁻¹)) u := by
          convert (Real.hasDerivAt_log (by linarith : 1 - u ≠ 0)).comp u hsub using 1
          · rfl
          · ring
        have h := (hsub.fun_neg).fun_mul hlog
        convert h using 1
        field_simp [(by linarith : 1 - u ≠ 0)]
      have htot := h1.add h2
      have hev : binEnt =ᶠ[𝓝 u] fun t : ℝ => -t * Real.log t + -(1 - t) * Real.log (1 - t) := by
        filter_upwards [Ioo_mem_nhds hu0 hu1] with t ht
        unfold binEnt entTerm
        rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr ht.1)),
            ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr (by linarith [ht.2])))]
      convert htot.congr_of_eventuallyEq hev using 1
      rw [Real.log_div (by linarith) hu0.ne']; ring
    have hdelta_bd : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
        ∫ x in δ..((m : ℝ) - δ), binEnt (irwinHallCDF m x) ≤
          ((m : ℝ) / 2 - δ) * (binEnt (irwinHallCDF m ((m : ℝ) - δ)) + binEnt (irwinHallCDF m δ)) +
          (Real.pi / 6) * Real.sqrt m := by
      intro δ hδ0 hδ1
      have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have hle_ab : δ ≤ (m : ℝ) - δ := by linarith
      -- IBP on `[δ, m - δ]`:
      have hderiv_ibp : ∀ x ∈ Set.uIcc δ ((m : ℝ) - δ),
          HasDerivAt (fun t : ℝ => (t - (m : ℝ) / 2) * binEnt (irwinHallCDF m t))
            (binEnt (irwinHallCDF m x) + (x - (m : ℝ) / 2) * (Real.log ((1 - irwinHallCDF m x) / irwinHallCDF m x) * irwinHallPDF m x)) x := by
        intro x hx
        rw [Set.uIcc_of_le hle_ab] at hx
        have hx0 : 0 < x := lt_of_lt_of_le hδ0 hx.1
        have hxm : x < (m : ℝ) := lt_of_le_of_lt hx.2 (by linarith)
        have hFx := hF_Ioo x hx0 hxm
        have h1 : HasDerivAt (fun t : ℝ => t - (m : ℝ) / 2) 1 x := by simpa using (hasDerivAt_id x).sub_const ((m : ℝ) / 2)
        have h2 : HasDerivAt (fun t : ℝ => binEnt (irwinHallCDF m t))
            (Real.log ((1 - irwinHallCDF m x) / irwinHallCDF m x) * irwinHallPDF m x) x :=
          (hbinEnt_deriv (irwinHallCDF m x) hFx.1 hFx.2).comp x (hF_deriv x)
        simpa using h1.fun_mul h2
      have hcont_bF : ContinuousOn (fun x : ℝ => binEnt (irwinHallCDF m x)) (Set.Icc δ ((m : ℝ) - δ)) := by
        have hbe : Continuous binEnt := by
          have hent : Continuous entTerm := by
            have h1 : Continuous (fun x : ℝ => -(max x 0) * Real.log (max x 0)) := by
              have hcomp : Continuous (fun x : ℝ => max x 0 * Real.log (max x 0)) :=
                Real.continuous_mul_log.comp (continuous_id.max (continuous_const (y := (0 : ℝ))))
              simpa [neg_mul] using hcomp.neg
            refine h1.congr fun x => ?_
            unfold entTerm; by_cases hx : x ≤ 0
            · rw [if_pos hx, max_eq_right hx]; simp
            · rw [if_neg hx, max_eq_left (le_of_not_ge hx)]
          exact hent.add (hent.comp (continuous_const.sub continuous_id))
        exact (hbe.comp hF_cont).continuousOn
      have hcont_logF : ContinuousOn (fun x : ℝ => Real.log ((1 - irwinHallCDF m x) / irwinHallCDF m x)) (Set.Icc δ ((m : ℝ) - δ)) := by
        refine Real.continuousOn_log.comp
          ((continuousOn_const.sub hF_cont.continuousOn).div hF_cont.continuousOn fun x hx =>
            (hF_Ioo x (lt_of_lt_of_le hδ0 hx.1) (lt_of_le_of_lt hx.2 (by linarith))).1.ne')
          (fun x hx => ?_)
        have hFx := hF_Ioo x (lt_of_lt_of_le hδ0 hx.1) (lt_of_le_of_lt hx.2 (by linarith))
        exact (div_pos (by linarith [hFx.2]) hFx.1).ne'
      have hcont_term2 : ContinuousOn (fun x : ℝ => (x - (m : ℝ) / 2) * (Real.log ((1 - irwinHallCDF m x) / irwinHallCDF m x) * irwinHallPDF m x))
          (Set.Icc δ ((m : ℝ) - δ)) :=
        (continuousOn_id.sub continuousOn_const).mul (hcont_logF.mul hf_cont.continuousOn)
      have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_ibp
        ((hcont_bF.add hcont_term2).mono (by rw [Set.uIcc_of_le hle_ab])).intervalIntegrable
      rw [intervalIntegral.integral_add
            (hcont_bF.mono (by rw [Set.uIcc_of_le hle_ab])).intervalIntegrable
            (hcont_term2.mono (by rw [Set.uIcc_of_le hle_ab])).intervalIntegrable] at hibp
      have hbd_eq : ((m : ℝ) - δ - (m : ℝ) / 2) * binEnt (irwinHallCDF m ((m : ℝ) - δ)) -
          (δ - (m : ℝ) / 2) * binEnt (irwinHallCDF m δ) =
          ((m : ℝ) / 2 - δ) * (binEnt (irwinHallCDF m ((m : ℝ) - δ)) + binEnt (irwinHallCDF m δ)) := by ring
      -- Bound `-∫ term2` by Cauchy–Schwarz!
      let A := ∫ x in δ..((m : ℝ) - δ), (x - (m : ℝ) / 2) ^ 2 * irwinHallPDF m x
      let B := ∫ x in δ..((m : ℝ) - δ), (Real.log ((1 - irwinHallCDF m x) / irwinHallCDF m x)) ^ 2 * irwinHallPDF m x
      have hA_le : A ≤ (m : ℝ) / 12 := by
        dsimp only [A]
        rw [intervalIntegral.integral_of_le hle_ab]
        calc ∫ x in Set.Ioc δ ((m : ℝ) - δ), (x - (m : ℝ) / 2) ^ 2 * irwinHallPDF m x
            ≤ ∫ x : ℝ, (x - (m : ℝ) / 2) ^ 2 * irwinHallPDF m x := by
              have hint_v : Integrable (fun x : ℝ => (x - (m : ℝ) / 2) ^ 2 * irwinHallPDF m x) volume := by
                have hsupp : ∀ t : ℝ, t ∉ Set.Icc (0 : ℝ) (m : ℝ) → (t - (m : ℝ) / 2) ^ 2 * irwinHallPDF m t = 0 := by
                  intro t ht; by_cases h0 : t < 0
                  · rw [irwinHallPDF_eq_zero_of_lt_zero m h0, mul_zero]
                  · rw [irwinHallPDF_eq_zero_of_ge m (by by_contra hlt; exact ht ⟨not_lt.mp h0, le_of_not_ge hlt⟩), mul_zero]
                obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
                  (((continuous_id.sub (continuous_const (y := (m : ℝ) / 2))).pow 2).continuousOn (s := Set.Icc (0 : ℝ) (m : ℝ)))
                refine (integrableOn_const (μ := volume) (C := max M 0) (s := Set.Icc (0 : ℝ) (m : ℝ))
                  (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc |>.mono'
                  (((continuous_id.sub continuous_const).pow 2).measurable.mul (irwinHallPDF_measurable m)).aestronglyMeasurable
                  (Filter.Eventually.of_forall fun t => ?_)
                rw [Real.norm_eq_abs]
                by_cases ht : t ∈ Set.Icc (0 : ℝ) (m : ℝ)
                · rw [Set.indicator_of_mem ht, abs_mul, abs_of_nonneg (irwinHallPDF_nonneg m t)]
                  have hMt : |(t - (m : ℝ) / 2) ^ 2| ≤ M := by simpa [Real.norm_eq_abs] using hM t ht
                  calc |(t - (m : ℝ) / 2) ^ 2| * irwinHallPDF m t ≤ max M 0 * 1 :=
                        mul_le_mul (le_trans hMt (le_max_left _ _)) (irwinHallPDF_le_one m t) (irwinHallPDF_nonneg m t) (le_max_right _ _)
                    _ = max M 0 := mul_one _
                · rw [Set.indicator_of_notMem ht, hsupp t ht, abs_zero]
              exact setIntegral_le_integral hint_v (Filter.Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (irwinHallPDF_nonneg m x))
          _ = (m : ℝ) / 12 := (irwinHall_mean_and_var m hm).2
      have hB_le : B ≤ Real.pi ^ 2 / 3 := by
        dsimp only [B]
        have hF_img : ∀ x ∈ Set.Icc δ ((m : ℝ) - δ), irwinHallCDF m x ∈ Set.Icc (irwinHallCDF m δ) (irwinHallCDF m ((m : ℝ) - δ)) :=
          fun x hx => ⟨irwinHallCDF_mono m hx.1, irwinHallCDF_mono m hx.2⟩
        have hF_ab : irwinHallCDF m δ ≤ irwinHallCDF m ((m : ℝ) - δ) := irwinHallCDF_mono m hle_ab
        have hFd0 : 0 < irwinHallCDF m δ := (hF_Ioo δ hδ0 (by linarith)).1
        have hFm1 : irwinHallCDF m ((m : ℝ) - δ) < 1 := (hF_Ioo ((m : ℝ) - δ) (by linarith) (by linarith)).2
        have hg_cont : ContinuousOn (fun u : ℝ => (Real.log ((1 - u) / u)) ^ 2)
            (Set.Icc (irwinHallCDF m δ) (irwinHallCDF m ((m : ℝ) - δ))) := by
          have hdiv_cont : ContinuousOn (fun u : ℝ => (1 - u) / u)
              (Set.Icc (irwinHallCDF m δ) (irwinHallCDF m ((m : ℝ) - δ))) :=
            (continuousOn_const.sub continuousOn_id).div continuousOn_id fun u hu => (lt_of_lt_of_le hFd0 hu.1).ne'
          refine (Real.continuousOn_log.comp hdiv_cont fun u hu => ?_).pow 2
          exact (div_pos (by linarith [hu.2, hFm1]) (lt_of_lt_of_le hFd0 hu.1)).ne'
        have hchg := intervalIntegral.integral_comp_mul_deriv' (a := δ) (b := (m : ℝ) - δ)
          (f := irwinHallCDF m) (f' := irwinHallPDF m)
          (g := fun u : ℝ => (Real.log ((1 - u) / u)) ^ 2)
          (fun x _ => hF_deriv x)
          (hf_cont.continuousOn.mono (by rw [Set.uIcc_of_le hle_ab]))
          (hg_cont.mono (by
            intro u hu
            rw [Set.uIcc_of_le hle_ab] at hu
            rcases hu with ⟨x, hx, rfl⟩
            exact hF_img x hx))
        -- Wait: `integral_comp_mul_deriv'` gives `∫_δ^{m-δ} g(F(x)) * f(x) dx = ∫_{F(δ)}^{F(m-δ)} g(u) du`!
        dsimp only [Function.comp_apply] at hchg
        rw [hchg, intervalIntegral.integral_of_le hF_ab]
        have hsub : Set.Ioc (irwinHallCDF m δ) (irwinHallCDF m ((m : ℝ) - δ)) ⊆ Set.Ioo (0 : ℝ) 1 :=
          fun u hu => ⟨lt_trans hFd0 hu.1, lt_of_le_of_lt hu.2 hFm1⟩
        calc ∫ u in Set.Ioc (irwinHallCDF m δ) (irwinHallCDF m ((m : ℝ) - δ)), (Real.log ((1 - u) / u)) ^ 2
            ≤ ∫ u in Set.Ioo (0 : ℝ) 1, (Real.log ((1 - u) / u)) ^ 2 :=
              setIntegral_mono_set integral_log_ratio_sq.1 (Filter.Eventually.of_forall fun _ => sq_nonneg _)
                (Filter.Eventually.of_forall hsub)
          _ = Real.pi ^ 2 / 3 := integral_log_ratio_sq.2
      -- Cauchy–Schwarz: `|∫ term2| ≤ √A * √B ≤ (π / 6) * √m`!
      have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hle_ab fun x _ => mul_nonneg (sq_nonneg _) (irwinHallPDF_nonneg m x)
      have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg hle_ab fun x _ => mul_nonneg (sq_nonneg _) (irwinHallPDF_nonneg m x)
      have hcs : -(∫ x in δ..((m : ℝ) - δ), (x - (m : ℝ) / 2) * (Real.log ((1 - irwinHallCDF m x) / irwinHallCDF m x) * irwinHallPDF m x)) ≤
          Real.sqrt A * Real.sqrt B := by
        -- For every `t > 0`, `0 ≤ ∫ (t * (x - m/2) + (1/t) * log(...))^2 * f(x) dx = t^2 A + 2 ∫ term2 + (1/t^2) B`!
        by_cases hAB0 : A = 0 ∨ B = 0
        · -- If `A = 0` or `B = 0`, `∫ (ε (x - m/2) + log(...))^2 * f ≥ 0` for all `ε` gives `∫ term2 = 0`!
          have h0 : ∀ s : ℝ, 0 ≤ s ^ 2 * A + 2 * s * (∫ x in δ..((m : ℝ) - δ),
              (x - (m : ℝ) / 2) * (Real.log ((1 - irwinHallCDF m x) / irwinHallCDF m x) * irwinHallPDF m x)) + B := by
            intro s
            have hnn : 0 ≤ ∫ x in δ..((m : ℝ) - δ),
                (s * (x - (m : ℝ) / 2) + Real.log ((1 - irwinHallCDF m x) / irwinHallCDF m x)) ^ 2 * irwinHallPDF m x :=
              intervalIntegral.integral_nonneg hle_ab fun x _ => mul_nonneg (sq_nonneg _) (irwinHallPDF_nonneg m x)
            have hexp : ∀ x : ℝ, (s * (x - (m : ℝ) / 2) + Real.log ((1 - irwinHallCDF m x) / irwinHallCDF m x)) ^ 2 * irwinHallPDF m x =
                (s ^ 2 * ((x - (m : ℝ) / 2) ^ 2 * irwinHallPDF m x) +
                  2 * s * ((x - (m : ℝ) / 2) * (Real.log ((1 - irwinHallCDF m x) / irwinHallCDF m x) * irwinHallPDF m x))) +
                (Real.log ((1 - irwinHallCDF m x) / irwinHallCDF m x)) ^ 2 * irwinHallPDF m x := fun x => by ring
            have hi1 : IntervalIntegrable (fun x : ℝ => (x - (m : ℝ) / 2) ^ 2 * irwinHallPDF m x) volume δ ((m : ℝ) - δ) :=
              (((continuousOn_id.sub continuousOn_const).pow 2).mul hf_cont.continuousOn).mono (by rw [Set.uIcc_of_le hle_ab]) |>.intervalIntegrable
            have hi2 : IntervalIntegrable (fun x : ℝ => (x - (m : ℝ) / 2) * (Real.log ((1 - irwinHallCDF m x) / irwinHallCDF m x) * irwinHallPDF m x)) volume δ ((m : ℝ) - δ) :=
              (hcont_term2.mono (by rw [Set.uIcc_of_le hle_ab])).intervalIntegrable
            have hi3 : IntervalIntegrable (fun x : ℝ => (Real.log ((1 - irwinHallCDF m x) / irwinHallCDF m x)) ^ 2 * irwinHallPDF m x) volume δ ((m : ℝ) - δ) :=
              ((hcont_logF.pow 2).mul hf_cont.continuousOn).mono (by rw [Set.uIcc_of_le hle_ab]) |>.intervalIntegrable
            simp_rw [hexp] at hnn
            rw [intervalIntegral.integral_add ((hi1.const_mul _).add (hi2.const_mul _)) hi3,
                intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
                intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
            exact hnn
          set I := ∫ x in δ..((m : ℝ) - δ), (x - (m : ℝ) / 2) * (Real.log ((1 - irwinHallCDF m x) / irwinHallCDF m x) * irwinHallPDF m x)
          rcases hAB0 with hA0 | hB0
          · rw [hA0, Real.sqrt_zero, zero_mul]
            by_contra hlt; push_neg at hlt
            have hneg := h0 ((B + 1) / (2 * (-I)))
            rw [hA0, mul_zero, zero_add] at hneg
            have hIne : I ≠ 0 := by linarith
            have heq : 2 * ((B + 1) / (2 * -I)) * I = -(B + 1) := by field_simp [hIne]
            linarith
          · rw [hB0, Real.sqrt_zero, mul_zero]
            by_contra hlt; push_neg at hlt
            have hneg := h0 (-I / (A + 1))
            rw [hB0, add_zero] at hneg
            have : (-I / (A + 1)) ^ 2 * A + 2 * (-I / (A + 1)) * I =
                (-I) ^ 2 * (A - 2 * (A + 1)) / (A + 1) ^ 2 := by field_simp [(by linarith : A + 1 ≠ 0)]; ring
            have hpos : 0 < (-I) ^ 2 := sq_pos_of_pos hlt
            have hden : 0 < (A + 1) ^ 2 := by positivity
            have hnum_neg : (-I) ^ 2 * (A - 2 * (A + 1)) < 0 := mul_neg_of_pos_of_neg hpos (by linarith)
            have hdiv_neg : (-I) ^ 2 * (A - 2 * (A + 1)) / (A + 1) ^ 2 < 0 := div_neg_of_neg_of_pos hnum_neg hden
            linarith
        · push_neg at hAB0
          have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hAB0.1)
          have hBpos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hAB0.2)
          set s : ℝ := Real.sqrt B / Real.sqrt A
          have hs_pos : 0 < s := div_pos (Real.sqrt_pos.mpr hBpos) (Real.sqrt_pos.mpr hApos)
          have hnn : 0 ≤ ∫ x in δ..((m : ℝ) - δ),
              (s * (x - (m : ℝ) / 2) + Real.log ((1 - irwinHallCDF m x) / irwinHallCDF m x)) ^ 2 * irwinHallPDF m x :=
            intervalIntegral.integral_nonneg hle_ab fun x _ => mul_nonneg (sq_nonneg _) (irwinHallPDF_nonneg m x)
          have hexp : ∀ x : ℝ, (s * (x - (m : ℝ) / 2) + Real.log ((1 - irwinHallCDF m x) / irwinHallCDF m x)) ^ 2 * irwinHallPDF m x =
              (s ^ 2 * ((x - (m : ℝ) / 2) ^ 2 * irwinHallPDF m x) +
                2 * s * ((x - (m : ℝ) / 2) * (Real.log ((1 - irwinHallCDF m x) / irwinHallCDF m x) * irwinHallPDF m x))) +
              (Real.log ((1 - irwinHallCDF m x) / irwinHallCDF m x)) ^ 2 * irwinHallPDF m x := fun x => by ring
          have hi1 : IntervalIntegrable (fun x : ℝ => (x - (m : ℝ) / 2) ^ 2 * irwinHallPDF m x) volume δ ((m : ℝ) - δ) :=
            (((continuousOn_id.sub continuousOn_const).pow 2).mul hf_cont.continuousOn).mono (by rw [Set.uIcc_of_le hle_ab]) |>.intervalIntegrable
          have hi2 : IntervalIntegrable (fun x : ℝ => (x - (m : ℝ) / 2) * (Real.log ((1 - irwinHallCDF m x) / irwinHallCDF m x) * irwinHallPDF m x)) volume δ ((m : ℝ) - δ) :=
            (hcont_term2.mono (by rw [Set.uIcc_of_le hle_ab])).intervalIntegrable
          have hi3 : IntervalIntegrable (fun x : ℝ => (Real.log ((1 - irwinHallCDF m x) / irwinHallCDF m x)) ^ 2 * irwinHallPDF m x) volume δ ((m : ℝ) - δ) :=
            ((hcont_logF.pow 2).mul hf_cont.continuousOn).mono (by rw [Set.uIcc_of_le hle_ab]) |>.intervalIntegrable
          simp_rw [hexp] at hnn
          rw [intervalIntegral.integral_add ((hi1.const_mul _).add (hi2.const_mul _)) hi3,
              intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
          have hsA : s ^ 2 * A = B := by
            dsimp only [s]; rw [div_pow, Real.sq_sqrt hBpos.le, Real.sq_sqrt hApos.le, div_mul_cancel₀ _ hApos.ne']
          have h2s : 2 * s * (Real.sqrt A * Real.sqrt B) = 2 * B := by
            dsimp only [s]; field_simp [(Real.sqrt_pos.mpr hApos).ne']; rw [Real.sq_sqrt hBpos.le]
          have hdiv : 2 * s * (-(∫ x in δ..((m : ℝ) - δ), (x - (m : ℝ) / 2) *
              (Real.log ((1 - irwinHallCDF m x) / irwinHallCDF m x) * irwinHallPDF m x))) ≤ 2 * B := by linarith
          nlinarith [hs_pos]
      have hsqrt_prod : Real.sqrt A * Real.sqrt B ≤ (Real.pi / 6) * Real.sqrt m := by
        calc Real.sqrt A * Real.sqrt B
            ≤ Real.sqrt ((m : ℝ) / 12) * Real.sqrt (Real.pi ^ 2 / 3) :=
              mul_le_mul (Real.sqrt_le_sqrt hA_le) (Real.sqrt_le_sqrt hB_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = Real.sqrt (((Real.pi / 6) * Real.sqrt m) ^ 2) := by
              rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (m : ℝ) / 12)]
              congr 1; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; ring
          _ = (Real.pi / 6) * Real.sqrt m := Real.sqrt_sq (by positivity)
      linarith
    -- Take `δ → 0⁺` in `hdelta_bd`!
    have hbe_cont : Continuous (fun x : ℝ => binEnt (irwinHallCDF m x)) := by
      have hent : Continuous entTerm := by
        have h1 : Continuous (fun x : ℝ => -(max x 0) * Real.log (max x 0)) := by
          have hcomp : Continuous (fun x : ℝ => max x 0 * Real.log (max x 0)) :=
            Real.continuous_mul_log.comp (continuous_id.max (continuous_const (y := (0 : ℝ))))
          simpa [neg_mul] using hcomp.neg
        refine h1.congr fun x => ?_
        unfold entTerm; by_cases hx : x ≤ 0
        · rw [if_pos hx, max_eq_right hx]; simp
        · rw [if_neg hx, max_eq_left (le_of_not_ge hx)]
      exact (hent.add (hent.comp (continuous_const.sub continuous_id))).comp hF_cont
    have hcpe_eq : cpe (irwinHallCDF m) = ∫ x in (0 : ℝ)..(m : ℝ), binEnt (irwinHallCDF m x) := by
      unfold cpe
      rw [intervalIntegral.integral_of_le (Nat.cast_nonneg m), ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Set.Ioc (0 : ℝ) (m : ℝ)
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        dsimp only
        by_cases h0 : x ≤ 0
        · rw [irwinHallCDF_eq_zero_of_nonpos m h0]; unfold binEnt entTerm; simp
        · rw [irwinHallCDF_eq_one_of_ge hm (by by_contra hlt; exact hx ⟨lt_of_not_ge h0, le_of_not_ge hlt⟩)]
          unfold binEnt entTerm; simp
    rw [hcpe_eq]
    have ht_lhs : Tendsto (fun δ : ℝ => ∫ x in δ..((m : ℝ) - δ), binEnt (irwinHallCDF m x)) (𝓝[>] 0)
        (𝓝 (∫ x in (0 : ℝ)..(m : ℝ), binEnt (irwinHallCDF m x))) := by
      have hprim := intervalIntegral.continuous_primitive (μ := volume) (a := (0 : ℝ)) (fun a b => hbe_cont.intervalIntegrable (μ := volume) a b)
      have hrew : (fun δ : ℝ => ∫ x in δ..((m : ℝ) - δ), binEnt (irwinHallCDF m x)) =
          fun δ => (∫ x in (0 : ℝ)..((m : ℝ) - δ), binEnt (irwinHallCDF m x)) - ∫ x in (0 : ℝ)..δ, binEnt (irwinHallCDF m x) := by
        funext δ
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hbe_cont.intervalIntegrable (μ := volume) 0 δ) (hbe_cont.intervalIntegrable (μ := volume) δ ((m : ℝ) - δ))
        linarith
      rw [hrew]
      have h1 : Tendsto (fun δ : ℝ => ∫ x in (0 : ℝ)..((m : ℝ) - δ), binEnt (irwinHallCDF m x)) (𝓝[>] 0)
          (𝓝 (∫ x in (0 : ℝ)..(m : ℝ), binEnt (irwinHallCDF m x))) := by
        have hc := hprim.comp (continuous_const (y := (m : ℝ)) |>.sub continuous_id)
        have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa [Function.comp_def] using ht
      have h2 : Tendsto (fun δ : ℝ => ∫ x in (0 : ℝ)..δ, binEnt (irwinHallCDF m x)) (𝓝[>] 0) (𝓝 0) := by
        have ht := (hprim.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa using ht
      simpa using h1.sub h2
    have ht_rhs : Tendsto (fun δ : ℝ => ((m : ℝ) / 2 - δ) * (binEnt (irwinHallCDF m ((m : ℝ) - δ)) + binEnt (irwinHallCDF m δ)) +
        (Real.pi / 6) * Real.sqrt m) (𝓝[>] 0) (𝓝 ((Real.pi / 6) * Real.sqrt m)) := by
      have hc : Continuous (fun δ : ℝ => ((m : ℝ) / 2 - δ) * (binEnt (irwinHallCDF m ((m : ℝ) - δ)) + binEnt (irwinHallCDF m δ)) +
          (Real.pi / 6) * Real.sqrt m) :=
        ((continuous_const.sub continuous_id).mul ((hbe_cont.comp (continuous_const.sub continuous_id)).add hbe_cont)).add continuous_const
      have h0 : ((m : ℝ) / 2 - 0) * (binEnt (irwinHallCDF m ((m : ℝ) - 0)) + binEnt (irwinHallCDF m 0)) +
          (Real.pi / 6) * Real.sqrt m = (Real.pi / 6) * Real.sqrt m := by
        rw [sub_zero, sub_zero, irwinHallCDF_eq_one_of_ge hm (le_refl (m : ℝ)), irwinHallCDF_eq_zero_of_nonpos m (le_refl 0)]
        unfold binEnt entTerm; simp
      have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [h0] at ht
    refine le_of_tendsto_of_tendsto ht_lhs ht_rhs ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
    exact hdelta_bd δ hδ.1 hδ.2

end IrwinHallAndCarryPartB

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

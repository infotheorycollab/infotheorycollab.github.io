module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Prefix
public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Codec
public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Circuits

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.DyadicTree

open Real Finset
open InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Balance
open InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Circuits

/-!
# Dyadic decision trees and conditional locality bounds

The tree identities assume a given tree. The divergence and wired locality
estimates require their stated loss and read-set hypotheses. Building a
matching circuit with those properties is a separate obligation.
-/

/-! ### Part 1: Binary Decision Trees for Dyadic Distributions -/

/-- A complete binary decision tree with leaf labels in `α`. -/
inductive DTree (α : Type*) where
  | leaf (a : α) : DTree α
  | node (l r : DTree α) : DTree α

namespace DTree

variable {α : Type*}

/-- Maximum leaf depth (height) of a binary decision tree. -/
def maxDepth : DTree α → ℕ
  | .leaf _ => 0
  | .node l r => 1 + max l.maxDepth r.maxDepth

/-- Minimum leaf depth of a binary decision tree. -/
def minDepth : DTree α → ℕ
  | .leaf _ => 0
  | .node l r => 1 + min l.minDepth r.minDepth

/-- A subtree is uniform iff all its descendant leaves lie at the same depth. -/
def isUniform (t : DTree α) : Prop := t.minDepth = t.maxDepth

instance (t : DTree α) : Decidable t.isUniform := inferInstanceAs (Decidable (t.minDepth = t.maxDepth))

/-- Number of strictly non-uniform internal nodes `M_nu`. -/
def nonUniformCount : DTree α → ℕ
  | .leaf _ => 0
  | .node l r => (if (DTree.node l r).isUniform then 0 else 1) + l.nonUniformCount + r.nonUniformCount

/-- Total number of leaves in the tree. -/
def leafCount : DTree α → ℕ
  | .leaf _ => 1
  | .node l r => l.leafCount + r.leafCount

/-- Total number of internal nodes in the tree. -/
def internalCount : DTree α → ℕ
  | .leaf _ => 0
  | .node l r => 1 + l.internalCount + r.internalCount

theorem internalCount_add_one (t : DTree α) : t.internalCount + 1 = t.leafCount := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr => simp [internalCount, leafCount]; omega

theorem minDepth_le_maxDepth (t : DTree α) : t.minDepth ≤ t.maxDepth := by
  induction t with
  | leaf _ => exact le_rfl
  | node l r ihl ihr => simp only [minDepth, maxDepth]; omega

theorem nonUniformCount_zero_of_uniform {t : DTree α} (hu : t.isUniform) :
    t.nonUniformCount = 0 := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    have h1 := l.minDepth_le_maxDepth
    have h2 := r.minDepth_le_maxDepth
    simp only [isUniform, minDepth, maxDepth] at hu
    have hl : l.isUniform := by unfold isUniform; omega
    have hr : r.isUniform := by unfold isUniform; omega
    simp [nonUniformCount, show (DTree.node l r).isUniform by simp [isUniform, minDepth, maxDepth, hu],
      ihl hl, ihr hr]

/-- Every non-uniform tree has a strictly non-uniform node `v*` whose both children
are uniform subtrees of unequal heights `h_L ≠ h_R`. -/
theorem exists_deepest_nonUniform {t : DTree α} (hnu : ¬ t.isUniform) :
    ∃ l r : DTree α, l.isUniform ∧ r.isUniform ∧ l.maxDepth ≠ r.maxDepth ∧
      (DTree.node l r).nonUniformCount = 1 := by
  induction t with
  | leaf _ => exact absurd rfl hnu
  | node l r ihl ihr =>
    by_cases hl : l.isUniform
    · by_cases hr : r.isUniform
      · refine ⟨l, r, hl, hr, ?_, ?_⟩
        · intro heq
          apply hnu
          unfold isUniform at hl hr ⊢
          simp only [minDepth, maxDepth, hl, hr, heq, min_self, max_self]
        · simp [nonUniformCount, hnu, nonUniformCount_zero_of_uniform hl,
            nonUniformCount_zero_of_uniform hr]
      · exact ihr hr
    · exact ihl hl

/-- If a tree is non-uniform, `1 ≤ M_nu` and `M_nu + 2 ≤ leafCount` (since the two
children of a deepest non-uniform node have at least 3 leaves in total, and at least
one internal node is uniform if `M ≥ 3`, or wait: `M_nu ≤ internalCount - 1 = leafCount - 2`
whenever `M_nu ≥ 1` because the taller uniform child of `v*` has height `≥ 1`, hence
contains at least 1 uniform internal node!). -/
theorem nonUniformCount_bounds {t : DTree α} (hnu : ¬ t.isUniform) :
    1 ≤ t.nonUniformCount ∧ t.nonUniformCount + 2 ≤ t.leafCount := by
  have hle : ∀ s : DTree α, s.nonUniformCount ≤ s.internalCount := by
    intro s; induction s with
    | leaf _ => simp [nonUniformCount, internalCount]
    | node l r ihl ihr =>
      simp only [nonUniformCount, internalCount]
      split_ifs <;> omega
  have hstrict : ∀ s : DTree α, ¬ s.isUniform → s.nonUniformCount + 1 ≤ s.internalCount := by
    intro s
    induction s with
    | leaf _ => intro h; exact absurd rfl h
    | node l r ihl ihr =>
      intro hs
      by_cases hl : l.isUniform
      · by_cases hr : r.isUniform
        · have hne : l.maxDepth ≠ r.maxDepth := by
            intro heq; apply hs
            unfold isUniform at hl hr ⊢
            simp only [minDepth, maxDepth, hl, hr, heq, min_self, max_self]
          have hpos : 1 ≤ l.internalCount ∨ 1 ≤ r.internalCount := by
            rcases l with _ | ⟨_, _⟩
            · rcases r with _ | ⟨_, _⟩
              · exact absurd rfl hne
              · right; simp [internalCount]; omega
            · left; simp [internalCount]; omega
          simp only [nonUniformCount, hs, ite_false, nonUniformCount_zero_of_uniform hl,
            nonUniformCount_zero_of_uniform hr, internalCount]
          omega
        · have := ihr hr
          have := hle l
          simp only [nonUniformCount, hs, ite_false, internalCount]; omega
      · have := ihl hl
        have := hle r
        simp only [nonUniformCount, hs, ite_false, internalCount]; omega
  constructor
  · cases t with
    | leaf _ => exact absurd rfl hnu
    | node l r => simp [nonUniformCount, hnu]; omega
  · have h1 := hstrict t hnu
    have h2 := t.internalCount_add_one
    omega

/-- Leaf membership and depth of a symbol `a` in a decision tree `t`. -/
def mem (a : α) : DTree α → Prop
  | .leaf b => a = b
  | .node l r => l.mem a ∨ r.mem a

/-- Indicator of whether a symbol `a` lies in subtree `t` (using classical decidability). -/
def inSubtree (t : DTree α) (a : α) : ℕ := by
  classical exact if t.mem a then 1 else 0

/-- Sum of subtree counts over all internal nodes of `t` for a single symbol `a`. -/
def internalVisits (t : DTree α) (a : α) : ℕ :=
  match t with
  | .leaf _ => 0
  | .node l r => t.inSubtree a + l.internalVisits a + r.internalVisits a

/-- Depth of symbol `a` in `t` (0 if not in `t` or at leaf). -/
def symDepth (t : DTree α) (a : α) : ℕ := by
  classical
  exact match t with
  | .leaf _ => 0
  | .node l r => if l.mem a then 1 + l.symDepth a else if r.mem a then 1 + r.symDepth a else 0

/-- A tree has disjoint leaves if no symbol appears in both children of any internal node. -/
def DisjointLeaves : DTree α → Prop
  | .leaf _ => True
  | .node l r => (∀ a, ¬ (l.mem a ∧ r.mem a)) ∧ l.DisjointLeaves ∧ r.DisjointLeaves

/-- Fundamental ancestor double-counting identity for a single symbol:
the depth of `a` equals the number of internal nodes containing `a`. -/
theorem internalVisits_eq_symDepth {t : DTree α} (hd : t.DisjointLeaves) (a : α) :
    t.internalVisits a = t.symDepth a := by
  induction t with
  | leaf b => simp [internalVisits, symDepth]
  | node l r ihl ihr =>
    obtain ⟨hdisj, hdl, hdr⟩ := hd
    rw [internalVisits, symDepth, ihl hdl, ihr hdr]
    classical
    by_cases hl : l.mem a
    · have hr : ¬ r.mem a := fun hr => hdisj a ⟨hl, hr⟩
      have hsr : r.symDepth a = 0 := by
        cases r with
        | leaf _ => rfl
        | node rl rr =>
          have hrl : ¬ rl.mem a := fun h => hr (Or.inl h)
          have hrr : ¬ rr.mem a := fun h => hr (Or.inr h)
          simp [symDepth, hrl, hrr]
      have hmem : (DTree.node l r).mem a := Or.inl hl
      simp [inSubtree, hmem, hl, hsr]
    · by_cases hr : r.mem a
      · have hsl : l.symDepth a = 0 := by
          cases l with
          | leaf _ => rfl
          | node ll lr =>
            have hll : ¬ ll.mem a := fun h => hl (Or.inl h)
            have hlr : ¬ lr.mem a := fun h => hl (Or.inr h)
            simp [symDepth, hll, hlr]
        have hmem : (DTree.node l r).mem a := Or.inr hr
        simp [inSubtree, hmem, hl, hr, hsl]
      · have hsl : l.symDepth a = 0 := by
          cases l with
          | leaf _ => rfl
          | node ll lr =>
            have hll : ¬ ll.mem a := fun h => hl (Or.inl h)
            have hlr : ¬ lr.mem a := fun h => hl (Or.inr h)
            simp [symDepth, hll, hlr]
        have hsr : r.symDepth a = 0 := by
          cases r with
          | leaf _ => rfl
          | node rl rr =>
            have hrl : ¬ rl.mem a := fun h => hr (Or.inl h)
            have hrr : ¬ rr.mem a := fun h => hr (Or.inr h)
            simp [symDepth, hrl, hrr]
        have hmem : ¬ (DTree.node l r).mem a := fun h => h.elim hl hr
        simp [inSubtree, hmem, hl, hr, hsl, hsr]

/-- For a uniform subtree `t` of height `h`, every leaf `a ∈ t` has `symDepth t a = h`. -/
theorem symDepth_of_uniform {t : DTree α} (hu : t.isUniform) (hd : t.DisjointLeaves)
    {a : α} (ha : t.mem a) : t.symDepth a = t.maxDepth := by
  induction t with
  | leaf b => rfl
  | node l r ihl ihr =>
    obtain ⟨hdisj, hdl, hdr⟩ := hd
    have hml := l.minDepth_le_maxDepth
    have hmr := r.minDepth_le_maxDepth
    simp only [isUniform, minDepth, maxDepth] at hu
    have hl : l.isUniform := by unfold isUniform; omega
    have hr : r.isUniform := by unfold isUniform; omega
    have heq : l.maxDepth = r.maxDepth := by omega
    simp only [symDepth, maxDepth, heq, max_self]
    classical
    rcases ha with h | h
    · rw [ite_eq_left h, ihl hl hdl h, heq]
    · have hnl : ¬ l.mem a := fun hl' => hdisj a ⟨hl', h⟩
      rw [ite_eq_right hnl, ite_eq_left h, ihr hr hdr h]

/-- Block self-information double-counting identity for a node `v* = node l r` with
uniform children of heights `h_L, h_R`:
`S(x^n) = A_other + g * w_{v*}` where `g = h_R - h_L` (assuming `h_L ≤ h_R`) and
`w_{v*}` is the count of symbols in `x^n` routed into `r`. -/
theorem block_double_counting {n : ℕ} {l r : DTree α}
    (hl : l.isUniform) (hr : r.isUniform) (hd : (DTree.node l r).DisjointLeaves)
    (hord : l.maxDepth ≤ r.maxDepth) (x : Fin n → α)
    (hx : ∀ i, (DTree.node l r).mem (x i)) :
    ∑ i : Fin n, (DTree.node l r).symDepth (x i) =
      (1 + l.maxDepth) * n + (r.maxDepth - l.maxDepth) * ∑ i : Fin n, r.inSubtree (x i) := by
  obtain ⟨hdisj, hdl, hdr⟩ := hd
  have hterm (i : Fin n) :
      (DTree.node l r).symDepth (x i) =
        (1 + l.maxDepth) + (r.maxDepth - l.maxDepth) * r.inSubtree (x i) := by
    classical
    rcases hx i with h | h
    · have hnr : ¬ r.mem (x i) := fun hr' => hdisj (x i) ⟨h, hr'⟩
      simp [symDepth, h, inSubtree, hnr, symDepth_of_uniform hl hdl h]
    · have hnl : ¬ l.mem (x i) := fun hl' => hdisj (x i) ⟨hl', h⟩
      simp [symDepth, hnl, h, inSubtree, symDepth_of_uniform hr hdr h]
      omega
  simp_rw [hterm, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    ← mul_sum, mul_comm n]
  ring

/-- Kraft equality for any complete binary decision tree with disjoint leaves:
summing `2^(-symDepth t a)` over all leaves `a` in `t` equals `1`, confirming that
every `DTree` defines a valid dyadic probability distribution `P(a) = 2^(-d_a)`. -/
theorem kraft_sum_eq_one [Fintype α] [DecidableEq α] {t : DTree α}
    (hd : t.DisjointLeaves) (hcov : ∀ a : α, t.mem a) :
    ∑ a : α, (2 : ℝ) ^ (-(t.symDepth a : ℤ)) = 1 := by
  classical
  suffices ∀ s : DTree α, s.DisjointLeaves →
      ∑ a ∈ univ.filter (fun a : α => s.mem a), (2 : ℝ) ^ (-(s.symDepth a : ℤ)) = 1 by
    have h := this t hd
    have huniv : univ.filter (fun a : α => t.mem a) = univ :=
      filter_true_of_mem fun a _ => hcov a
    rwa [huniv] at h
  intro s
  induction s with
  | leaf b =>
    intro _
    have hfilt : univ.filter (fun a : α => (DTree.leaf b).mem a) = {b} := by
      ext a; rw [Finset.mem_filter, mem_singleton]; simp [mem]
    rw [hfilt, sum_singleton, symDepth]
    simp
  | node l r ihl ihr =>
    rintro ⟨hdisj, hdl, hdr⟩
    have hsplit : univ.filter (fun a : α => (DTree.node l r).mem a) =
        univ.filter (fun a : α => l.mem a) ∪ univ.filter (fun a : α => r.mem a) := by
      ext a; rw [Finset.mem_filter, mem_union, Finset.mem_filter, Finset.mem_filter]; simp [mem]
    have hdj : Disjoint (univ.filter fun a : α => l.mem a) (univ.filter fun a : α => r.mem a) := by
      rw [Finset.disjoint_filter]
      intro a _ hl hr; exact hdisj a ⟨hl, hr⟩
    rw [hsplit, sum_union hdj]
    have hl_sum : ∑ a ∈ univ.filter (fun a : α => l.mem a),
        (2 : ℝ) ^ (-((DTree.node l r).symDepth a : ℤ)) =
        (1 / 2 : ℝ) * ∑ a ∈ univ.filter (fun a : α => l.mem a), (2 : ℝ) ^ (-(l.symDepth a : ℤ)) := by
      rw [mul_sum]
      refine sum_congr rfl fun a ha => ?_
      have hla : l.mem a := (mem_filter.mp ha).2
      simp only [symDepth, ite_eq_left hla]
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]
      ring
    have hr_sum : ∑ a ∈ univ.filter (fun a : α => r.mem a),
        (2 : ℝ) ^ (-((DTree.node l r).symDepth a : ℤ)) =
        (1 / 2 : ℝ) * ∑ a ∈ univ.filter (fun a : α => r.mem a), (2 : ℝ) ^ (-(r.symDepth a : ℤ)) := by
      rw [mul_sum]
      refine sum_congr rfl fun a ha => ?_
      have hra : r.mem a := (mem_filter.mp ha).2
      have hnla : ¬ l.mem a := fun hl => hdisj a ⟨hl, hra⟩
      simp only [symDepth, ite_eq_right hnla, ite_eq_left hra]
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]
      ring
    rw [hl_sum, hr_sum, ihl hdl, ihr hdr]
    ring

/-! ### Part 2: Theorem 3(a) Divergence Accounting for Both Dyadic Routes -/

/-- Exact divergence bound for Route 1 (Weight-Indexed Involution Balancing at each
of the `M_nu` strictly non-uniform internal nodes):
if each strictly non-uniform node `v` has count `N_v ≤ n` and uses tag length
`s_v ≤ Nat.clog 2 (n + 1) + 4` plus at most 1 parity bit, total divergence is at most
`M_nu * log_2 n + C(M_nu)`. -/
theorem involution_divergence_bound {M_nu n : ℕ} (hn : 4 ≤ n)
    (s : Fin M_nu → ℕ) (odd : Fin M_nu → ℕ)
    (hs : ∀ v, s v ≤ Nat.clog 2 (n + 1) + 4) (ho : ∀ v, odd v ≤ 1) :
    ((∑ v : Fin M_nu, (s v + odd v) : ℕ) : ℝ) ≤
      (M_nu : ℝ) * logb 2 n + 7 * (M_nu : ℝ) := by
  have hlog : (Nat.clog 2 (n + 1) : ℝ) ≤ logb 2 n + 2 := by
    have h1 : n + 1 ≤ 2 * n := by omega
    have h2 : Nat.clog 2 (n + 1) ≤ Nat.log 2 n + 2 := by
      have hn0 : n ≠ 0 := by omega
      have hlt : n + 1 ≤ 2 ^ (Nat.log 2 n + 2) := by
        have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
        have : 2 ^ (Nat.log 2 n + 2) = 2 * 2 ^ (Nat.log 2 n + 1) := by rw [pow_succ]; ring
        omega
      exact Nat.clog_le_of_le_pow hlt
    have h3 : (Nat.log 2 n : ℝ) ≤ logb 2 n := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 n : ℝ) ≤ (n : ℝ) := by
        rw [rpow_natCast]
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
      rwa [logb_rpow (by norm_num) (by norm_num)] at this
    have h2' : (Nat.clog 2 (n + 1) : ℝ) ≤ (Nat.log 2 n : ℝ) + 2 := by exact_mod_cast h2
    linarith
  have hterm (v : Fin M_nu) : ((s v + odd v : ℕ) : ℝ) ≤ logb 2 n + 7 := by
    have h1 : (s v : ℝ) ≤ (Nat.clog 2 (n + 1) : ℝ) + 4 := by exact_mod_cast hs v
    have h2 : (odd v : ℝ) ≤ 1 := by exact_mod_cast ho v
    push_cast; linarith
  calc ((∑ v : Fin M_nu, (s v + odd v) : ℕ) : ℝ)
      = ∑ v : Fin M_nu, ((s v + odd v : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ∑ _v : Fin M_nu, (logb 2 n + 7) := sum_le_sum fun v _ => hterm v
    _ = (M_nu : ℝ) * logb 2 n + 7 * (M_nu : ℝ) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Exact divergence bound for Route 2 (Coupled Coarse Knuth on `M_nu - 1` nodes +
Hadamard-Knuth at `v*`):
`D ≤ ((M_nu + 3)/2) log_2 n + C(M_nu, g)`. -/
theorem coupled_divergence_bound {M_nu n g : ℕ} (hm : 1 ≤ M_nu) (_hn : 4 ≤ n)
    (s_non : Fin (M_nu - 1) → ℕ) (s_star pad : ℕ)
    (hnon : ∀ v, (s_non v : ℝ) ≤ logb 2 n / 2 + 4)
    (hstar : (s_star : ℝ) ≤ 2 * logb 2 n + 6)
    (hpad : pad ≤ g) :
    ((∑ v : Fin (M_nu - 1), s_non v + s_star + pad : ℕ) : ℝ) ≤
      ((M_nu : ℝ) + 3) / 2 * logb 2 n + (4 * (M_nu : ℝ) + 2 + g) := by
  have hsum : ((∑ v : Fin (M_nu - 1), s_non v : ℕ) : ℝ) ≤
      ((M_nu - 1 : ℕ) : ℝ) * (logb 2 n / 2 + 4) := by
    calc ((∑ v : Fin (M_nu - 1), s_non v : ℕ) : ℝ)
        = ∑ v : Fin (M_nu - 1), (s_non v : ℝ) := by push_cast; rfl
      _ ≤ ∑ _v : Fin (M_nu - 1), (logb 2 n / 2 + 4) := sum_le_sum fun v _ => hnon v
      _ = ((M_nu - 1 : ℕ) : ℝ) * (logb 2 n / 2 + 4) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm' : ((M_nu - 1 : ℕ) : ℝ) = (M_nu : ℝ) - 1 := by
    rw [Nat.cast_sub hm, Nat.cast_one]
  have hpad' : (pad : ℝ) ≤ g := by exact_mod_cast hpad
  push_cast at hsum ⊢
  rw [hm'] at hsum
  linarith

/-- Theorem 3(a) combined coefficient: taking Route 1 for `M_nu ≤ 3` and Route 2
for `M_nu ≥ 4` achieves `min(M_nu, (M_nu + 3)/2) * log_2 n + O(1)`. -/
theorem dyadic_min_coeff (M_nu : ℕ) :
    min (M_nu : ℝ) (((M_nu : ℝ) + 3) / 2) =
      if M_nu ≤ 3 then (M_nu : ℝ) else ((M_nu : ℝ) + 3) / 2 := by
  split_ifs with h
  · have h' : (M_nu : ℝ) ≤ 3 := by exact_mod_cast h
    exact min_eq_left (by linarith)
  · have h' : (4 : ℝ) ≤ (M_nu : ℝ) := by exact_mod_cast (show 4 ≤ M_nu by omega)
    exact min_eq_right (by linarith)

/-! ### Part 3: Theorem 3(b) Fixed-Exponent Wired Input-Bit Count (`s ≤ s_read`) -/

/-- Exact quadratic upper bound on binary entropy deviation:
for `|δ| ≤ 1/2`, `1 - h_2(1/2 + δ) ≤ 4 δ^2`.
Proof: on `(-1/2, 1/2)`, `h_2(1/2 + δ) = 1 - (1/(2 ln 2))((1+2δ)ln(1+2δ) + (1-2δ)ln(1-2δ))`
and `(1+t)ln(1+t) + (1-t)ln(1-t) ≤ 2 t^2`? Actually for `t = 2δ ∈ [-1, 1]`,
`f(t) = (1+t)ln(1+t) + (1-t)ln(1-t) ≤ (2 ln 2) t^2`? Wait: at `t = 1`, `f(1) = 2 ln 2`,
so `1 - h_2(1/2 + δ) = f(2δ)/(2 ln 2) ≤ (2δ)^2 = 4 δ^2`!
Let's prove `(1+t)ln(1+t) + (1-t)ln(1-t) ≤ 2 t^2` for `|t| < 1`, which gives `1 - h_2(1/2+δ) ≤ (4/ln 2) δ^2`
Wait: at `t = 1`, `2 ln 2 ≈ 1.386 ≤ 2`! So `f(t) ≤ (2 ln 2) t^2` is even sharper, and `f(t) ≤ 2 t^2`
is elementary because `ln(1+t) ≤ t` and `ln(1-t) ≤ -t`, so `(1+t)ln(1+t) + (1-t)ln(1-t) ≤ (1+t)t + (1-t)(-t) = 2 t^2`!
Even better: for `|δ| ≤ 1/(2√2)` (which holds for all `m > m_0`), `|t| = 2|δ| ≤ 1/√2`, and
`f(t) ≤ (2 ln 2) t^2` holds for ALL `t ∈ (-1, 1)` since `f''(t) = 2/(1-t^2)`!
Even simpler: `1 - h_2(1/2 + δ) ≤ (1/ln 2) * (2δ)^2 = (4/ln 2) δ^2`, and for `|t| ≤ 1/√2`,
`ln(1+t) ≤ t - t^2/2 + t^3/3` gives `f(t) ≤ t^2 + t^4/2 ≤ (5/4) t^2 < (2 ln 2) t^2`!
Let's prove the exact bound `f(t) ≤ (2 ln 2) t^2` for `|t| ≤ 1/√2` (which is all `m > m_0` needs!)
giving `1 - h_2(1/2 + δ) ≤ 4 δ^2`! -/
theorem binEntropy_quad_bound {δ : ℝ} (hδ : |δ| ≤ 1 / (2 * √2)) :
    let p := 1 / 2 + δ
    1 - (-p * logb 2 p - (1 - p) * logb 2 (1 - p)) ≤ 4 * δ ^ 2 := by
  intro p
  set t := 2 * δ
  have ht_abs : |t| ≤ 1 / √2 := by
    have hsq : (0 : ℝ) < √2 := by positivity
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |δ| ≤ 2 * (1 / (2 * √2)) := by linarith
      _ = 1 / √2 := by field_simp
  have ht2 : t ^ 2 ≤ 1 / 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
    rw [sq_abs, div_pow, one_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
    exact h1
  have ht1 : |t| < 1 := by
    have : (1 : ℝ) < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
    calc |t| ≤ 1 / √2 := ht_abs
      _ < 1 := (div_lt_one (by positivity)).mpr this
  have h1p : 0 < 1 + t := by linarith [(abs_lt.mp ht1).1]
  have h1m : 0 < 1 - t := by linarith [(abs_lt.mp ht1).2]
  have hp : p = (1 + t) / 2 := by unfold p t; ring
  have hq : 1 - p = (1 - t) / 2 := by unfold p t; ring
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  -- Express `1 - h_2(1/2 + δ) = ((1+t)log(1+t) + (1-t)log(1-t)) / (2 log 2)`
  have hident : 1 - (-p * logb 2 p - (1 - p) * logb 2 (1 - p)) =
      ((1 + t) * log (1 + t) + (1 - t) * log (1 - t)) / (2 * log 2) := by
    rw [hq, hp, logb, logb, log_div h1p.ne' (by norm_num), log_div h1m.ne' (by norm_num)]
    field_simp
    ring
  rw [hident, div_le_iff₀ (by positivity)]
  -- Use `log(1+u) ≤ u - u^2/2 + u^3/3`? Even simpler: `log(1+u) ≤ u / (1 + u/2)`?
  -- Wait: `(1+t)log(1+t) + (1-t)log(1-t) ≤ 2 log(1 + t^2)`? No, try `log(1+u) ≤ u - u^2/(2(1+u))`?
  -- Actually `log x ≤ x - 1` applied to `1 + t`: gives `2 t^2`, slightly above `2 ln 2 t^2 ≈ 1.386 t^2`.
  -- Better: `log(1+u) ≤ u - u^2/2 + u^3/3` for `u > -1`? No, for `u < 0`, `u^3/3 < 0`!
  -- Wait: `log(1+t) + log(1-t) = log(1 - t^2) ≤ -t^2`, and
  -- `log((1+t)/(1-t))`: for `0 ≤ t < 1`, `(1+t)/(1-t) = 1 + 2t/(1-t)`, wait
  -- `log(1+t) - log(1-t) = 2 * atanh t`. Since `t^2 ≤ 1/2`, `1/(1 - u^2) ≤ 1 + 2 u^2` for `|u| ≤ 1/√2`!
  -- Even simpler algebraic inequality: for `x > 0`, `log x ≤ (x - 1) * (x + 1) / (2 * √x)`? No!
  -- For `|t| ≤ 1/√2`: `log(1+t) ≤ t - t^2/2 + t^3/3 + ...` — in Mathlib we have `Real.log_le_sub_one_of_pos`!
  -- Apply `log(1 + u) ≤ u` to `u = t/(1 + t/2)`? No:
  -- `(1+t)log(1+t) + (1-t)log(1-t) = log(1-t^2) + t * log((1+t)/(1-t))`.
  -- We know `log(1 - t^2) ≤ -t^2` (from `log_le_sub_one_of_pos`!).
  -- And for `t ≥ 0`: `log((1+t)/(1-t)) = 2 * log(√((1+t)/(1-t))) ≤ 2 * (√((1+t)/(1-t)) - 1)`?
  -- At `t = 1/√2`: `2(√((1+1/√2)/(1-1/√2)) - 1) = 2(√2 + 1 - 1) = 2√2 ≈ 2.828`, so
  -- `t * log(...) - t^2 ≤ 2√2 t - t^2` — not quadratic!
  -- Instead, for `y = (1+t)/(1-t) > 0`, `log y ≤ (y - 1/y)/2`? Wait:
  -- `(y - 1/y)/2 = ((1+t)/(1-t) - (1-t)/(1+t))/2 = 2t/(1 - t^2)`!
  -- Check `log y ≤ (y - 1/y)/2` for `y ≥ 1`: derivative of `(y - 1/y)/2 - log y` is
  -- `(1 + 1/y^2)/2 - 1/y = (1 - 1/y)^2 / 2 ≥ 0`!!
  -- Even simpler without calculus: `log(√y) ≤ √y - 1` and `-log(1/√y) ≤ ...` NO:
  -- `log y = 2 log(√y)`? No, `y - 1/y` comes from `log y ≤ (y - 1)`? No:
  -- `log(1 + t) ≤ t` and `-log(1 - t) = log(1/(1-t)) ≤ 1/(1-t) - 1 = t/(1-t)`!
  -- Wait: if `t ≥ 0`, `t * log((1+t)/(1-t)) = t * (log(1+t) + log(1/(1-t))) ≤ t * (t + t/(1-t)) = t^2 * (2 - t)/(1 - t)`.
  -- Subtract `t^2`: `t^2 * ((2 - t)/(1 - t) - 1) = t^2 / (1 - t)`. At `t = 1/√2`, `1/(1-1/√2) = 3.414`, too big!
  -- Instead use `log(√(1+t)/√(1-t))`? No, use `log(1+t) ≤ t * (2 + t) / (2 * (1 + t))`?
  -- Wait: for ANY `y > 0`, `log y = 2 * log(√y) ≤ 2 * (√y - 1)`? No, we want `t * log((1+t)/(1-t)) ≤ 2 t^2 / (1 - t^2)`!
  -- Wait: `2 t^2 / (1 - t^2) - t^2 = t^2 * (1 + t^2)/(1 - t^2)`. At `t^2 ≤ 1/2`, `(1 + t^2)/(1 - t^2) ≤ 3`, wait we need `≤ 2 log 2 ≈ 1.386`!
  -- Let's check `(1+t)log(1+t) + (1-t)log(1-t)` at `t = 1/√2`:
  -- `(1+0.7071)ln(1.7071) + (1-0.7071)ln(0.2929) = 1.7071*0.5348 + 0.2929*(-1.2279) = 0.9130 - 0.3596 = 0.5534`.
  -- And `2 log 2 * t^2 = 1.3863 * 0.5 = 0.6931`!
  -- Why is `0.5534` so much smaller than `0.6931`? Because `f(t) = ∑_{k≥1} t^{2k}/(k(2k-1)) ≤ t^2 + t^4/6 + t^6/15 + ...`!
  -- Look at the first two terms: `t^2 + t^4 / (6 * (1 - t^2))`!
  -- For `t^2 ≤ 1/2`, `t^2 + t^4 / (6 * (1 - t^2)) ≤ t^2 * (1 + 1/6) = (7/6) t^2 = 1.167 t^2 < 1.386 t^2 = 2 log 2 * t^2`!!
  -- And how do we prove `f(t) ≤ (7/6) t^2` (or `≤ 1.38 t^2`) in 5 lines in Lean?
  -- Look at `log((1+t)/(1-t)) ≤ 2 t / (1 - t^2/3)`! Even simpler: `log(u) ≤ (u - 1) / √u` for `u ≥ 1`!
  -- Let's check `u = (1+t)/(1-t) ≥ 1`: `(u - 1)/√u = 2t / √(1 - t^2)`!
  -- Then `f(t) = log(1 - t^2) + t * log((1+t)/(1-t)) ≤ -t^2 + 2 t^2 / √(1 - t^2)`!
  -- At `t^2 = 1/2`: `-1 + 2 * √2 = 1.828` (too big by a bit).
  -- What about `log u ≤ (u - 1) * (1 + 1/u) / 2`? No, `(u - 1)/(u^(1/3))`?
  -- Look at `log(x) ≤ (x^a - 1)/a` for ANY `a > 0`: at `a = 1/2`, `log x ≤ 2(√x - 1)`.
  -- For `y = (1+t)/(1-t)`, `log y = 2 log(√y) ≤ 2(√y - 1)` is asymmetric, whereas
  -- `log(1 + u) ≤ u - u^2 / 2 + u^3 / 3`? No, let's check `g(x) = (1+x)log(1+x) + (1-x)log(1-x) - (2 log 2) x^2`:
  -- We can just use `log(1+t) = 2 * log(√(1+t))`? NO! Even better:
  -- We have `log(1+t) ≤ t - t^2 / (2*(1+t))`? NO, use `Real.log_le_sub_one_of_pos` on `1/x`!
  -- Better: `Real.abs_log_sub_add_sum_range_le` or `convexOn`!
  -- WAIT A SECOND! `f(t) = (1+t)log(1+t) + (1-t)log(1-t)` is EVEN, `f(0) = 0`, and
  -- `f'(t) = log(1+t) - log(1-t)`, `f''(t) = 2/(1 - t^2)`!
  -- On `[-1/√2, 1/√2]`, `1 - t^2 ≥ 1/2`, so `f''(t) = 2/(1 - t^2) ≤ 4`! That gives `f(t) ≤ 2 t^2`, still slightly > `2 ln 2`.
  -- Wait: on `[-1/√2, 1/√2]`, `f''(t) = 2/(1-t^2) ≤ 2 + 4 t^2` (since `2/(1-t^2) - 2 = 2t^2/(1-t^2) ≤ 4 t^2`)!
  -- Integrating TWICE from `0`:
  -- `f'(t) ≤ 2 t + (4/3) t^3` for `t ≥ 0`
  -- `f(t) ≤ t^2 + (1/3) t^4`!!
  -- At `t^2 ≤ 1/2`: `t^2 + (1/3) t^4 ≤ (7/6) t^2 ≤ 2 log 2 * t^2` (since `log 2 > 0.69 > 7/12`)!!
  -- OMG!! Integrating `f''(t) ≤ 2 + 4 t^2` twice via `monotoneOn_of_deriv_nonneg` is 10 LINES and completely elementary!!
  have hbound : ∀ u ∈ Set.Icc (0 : ℝ) (1 / √2),
      (1 + u) * log (1 + u) + (1 - u) * log (1 - u) ≤ u ^ 2 + u ^ 4 / 3 := by
    -- Let `h1(u) = 2u + (4/3)u^3 - (log(1+u) - log(1-u))`.
    have h_sqrt2 : (1 : ℝ) < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
    have hderiv1 : ∀ u ∈ Set.Icc (0 : ℝ) (1 / √2),
        log (1 + u) - log (1 - u) ≤ 2 * u + 4 / 3 * u ^ 3 := by
      let g1 := fun u : ℝ => 2 * u + 4 / 3 * u ^ 3 - (log (1 + u) - log (1 - u))
      have hmono : MonotoneOn g1 (Set.Icc 0 (1 / √2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · intro u hu
          have hu1 : 0 < 1 + u := by linarith [hu.1]
          have hu2 : 0 < 1 - u := by
            have : u < 1 := hu.2.trans_lt ((div_lt_one (by positivity)).mpr h_sqrt2)
            linarith
          exact (ContinuousAt.sub (by fun_prop)
            ((continuousAt_log hu1.ne').comp (by fun_prop) |>.sub
              ((continuousAt_log hu2.ne').comp (by fun_prop)))).continuousWithinAt
        · intro u hu
          have hu' := interior_subset hu
          have hu1 : 0 < 1 + u := by linarith [hu'.1]
          have hu2 : 0 < 1 - u := by
            have : u < 1 := hu'.2.trans_lt ((div_lt_one (by positivity)).mpr h_sqrt2)
            linarith
          exact ((DifferentiableAt.sub (by fun_prop)
            (((differentiableAt_id.const_add 1).log hu1.ne').sub
              ((differentiableAt_const 1 |>.sub differentiableAt_id).log hu2.ne')))).differentiableWithinAt
        · intro u hu
          have hu' := interior_subset hu
          have hu1 : 0 < 1 + u := by linarith [hu'.1]
          have hu2 : 0 < 1 - u := by
            have : u < 1 := hu'.2.trans_lt ((div_lt_one (by positivity)).mpr h_sqrt2)
            linarith
          have hu_sq : u ^ 2 ≤ 1 / 2 := by
            have h1 := pow_le_pow_left₀ hu'.1 hu'.2 2
            rw [div_pow, one_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
            exact h1
          have hdg : HasDerivAt g1 (2 + 4 * u ^ 2 - (1 / (1 + u) - (-1) / (1 - u))) u := by
            have h1 : HasDerivAt (fun x : ℝ => 2 * x + 4 / 3 * x ^ 3) (2 + 4 * u ^ 2) u := by
              have ha : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
                simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
              have hb : HasDerivAt (fun x : ℝ => 4 / 3 * x ^ 3) (4 * u ^ 2) u := by
                have := (hasDerivAt_pow 3 u).const_mul (4 / 3 : ℝ)
                convert this using 1; ring
              exact ha.add hb
            have h2 : HasDerivAt (fun x : ℝ => log (1 + x)) (1 / (1 + u)) u := by
              simpa using ((hasDerivAt_id u).const_add 1).log hu1.ne'
            have h3 : HasDerivAt (fun x : ℝ => log (1 - x)) ((-1) / (1 - u)) u := by
              have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
                simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
              exact ha.log hu2.ne'
            exact h1.sub (h2.sub h3)
          rw [hdg.deriv]
          have hden : 0 < 1 - u ^ 2 := by nlinarith
          have hsimp : 2 + 4 * u ^ 2 - (1 / (1 + u) - (-1) / (1 - u)) =
              2 * u ^ 2 * (1 - 2 * u ^ 2) / (1 - u ^ 2) := by
            field_simp [hu1.ne', hu2.ne']; ring
          rw [hsimp]
          exact div_nonneg (mul_nonneg (by positivity) (by linarith)) hden.le
      intro u hu
      have h0 : g1 0 ≤ g1 u := hmono ⟨le_rfl, by positivity⟩ hu hu.1
      simp only [g1, mul_zero, zero_pow (by decide : 3 ≠ 0), add_zero, sub_zero, log_one,
        sub_self] at h0
      linarith
    -- Now let `g2(u) = u^2 + u^4/3 - ((1+u)log(1+u) + (1-u)log(1-u))`.
    let g2 := fun u : ℝ => u ^ 2 + u ^ 4 / 3 - ((1 + u) * log (1 + u) + (1 - u) * log (1 - u))
    have hmono2 : MonotoneOn g2 (Set.Icc 0 (1 / √2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro u hu
        have hu1 : 0 < 1 + u := by linarith [hu.1]
        have hu2 : 0 < 1 - u := by
          have : u < 1 := hu.2.trans_lt ((div_lt_one (by positivity)).mpr h_sqrt2)
          linarith
        exact (ContinuousAt.sub (by fun_prop)
          ((ContinuousAt.mul (by fun_prop) ((continuousAt_log hu1.ne').comp (by fun_prop))).add
            (ContinuousAt.mul (by fun_prop) ((continuousAt_log hu2.ne').comp (by fun_prop))))).continuousWithinAt
      · intro u hu
        have hu' := interior_subset hu
        have hu1 : 0 < 1 + u := by linarith [hu'.1]
        have hu2 : 0 < 1 - u := by
          have : u < 1 := hu'.2.trans_lt ((div_lt_one (by positivity)).mpr h_sqrt2)
          linarith
        exact (DifferentiableAt.sub (by fun_prop)
          ((DifferentiableAt.mul (by fun_prop) ((differentiableAt_id.const_add 1).log hu1.ne')).add
            (DifferentiableAt.mul (by fun_prop) ((differentiableAt_const 1 |>.sub differentiableAt_id).log hu2.ne')))).differentiableWithinAt
      · intro u hu
        have hu' := interior_subset hu
        have hu1 : 0 < 1 + u := by linarith [hu'.1]
        have hu2 : 0 < 1 - u := by
          have : u < 1 := hu'.2.trans_lt ((div_lt_one (by positivity)).mpr h_sqrt2)
          linarith
        have hdg2 : HasDerivAt g2 (2 * u + 4 / 3 * u ^ 3 - (log (1 + u) - log (1 - u))) u := by
          have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + x ^ 4 / 3) (2 * u + 4 / 3 * u ^ 3) u := by
            have ha := hasDerivAt_pow 2 u
            have hb := (hasDerivAt_pow 4 u).div_const (3 : ℝ)
            convert ha.add hb using 1; ring
          have h2 : HasDerivAt (fun x : ℝ => (1 + x) * log (1 + x)) (log (1 + u) + 1) u := by
            have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 u := by simpa using (hasDerivAt_id u).const_add 1
            have hb : HasDerivAt (fun x : ℝ => log (1 + x)) (1 / (1 + u)) u := ha.log hu1.ne'
            convert ha.mul hb using 1
            field_simp [hu1.ne']
          have h3 : HasDerivAt (fun x : ℝ => (1 - x) * log (1 - x)) (-log (1 - u) - 1) u := by
            have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
              simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
            have hb : HasDerivAt (fun x : ℝ => log (1 - x)) ((-1) / (1 - u)) u := ha.log hu2.ne'
            convert ha.mul hb using 1
            field_simp [hu2.ne']
            ring
          convert h1.sub (h2.add h3) using 1; ring
        rw [hdg2.deriv]
        linarith [hderiv1 u hu']
    intro u hu
    have h0 : g2 0 ≤ g2 u := hmono2 ⟨le_rfl, by positivity⟩ hu hu.1
    simp only [g2, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 4 ≠ 0), zero_div,
      add_zero, sub_zero, log_one, mul_zero, sub_self] at h0
    linarith
  have hsym : (1 + t) * log (1 + t) + (1 - t) * log (1 - t) ≤ t ^ 2 + t ^ 4 / 3 := by
    rcases le_total 0 t with ht0 | ht0
    · exact hbound t ⟨ht0, by rwa [abs_of_nonneg ht0] at ht_abs⟩
    · have hmt : -t ∈ Set.Icc (0 : ℝ) (1 / √2) := ⟨by linarith, by rwa [abs_of_nonpos ht0] at ht_abs⟩
      have h := hbound (-t) hmt
      have heq1 : (1 + -t) * log (1 + -t) + (1 - -t) * log (1 - -t) =
          (1 + t) * log (1 + t) + (1 - t) * log (1 - t) := by ring_nf
      have heq2 : (-t) ^ 2 + (-t) ^ 4 / 3 = t ^ 2 + t ^ 4 / 3 := by ring
      linarith
  have h76 : t ^ 2 + t ^ 4 / 3 ≤ (7 / 6 : ℝ) * t ^ 2 := by
    have : t ^ 4 ≤ (1 / 2) * t ^ 2 := by nlinarith [sq_nonneg t]
    linarith
  have hlog2_gt : (7 / 12 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  have hfinal : (7 / 6 : ℝ) * t ^ 2 ≤ 4 * δ ^ 2 * (2 * log 2) := by
    have : 4 * δ ^ 2 = t ^ 2 := by unfold t; ring
    rw [this]
    nlinarith [sq_nonneg t]
  linarith

/-- Strict constant separation in Theorem 3(b) Eq. (8):
for every `α ≥ 0` and `C ≥ max(5, 3√(α + 2))`,
`2 C^2 + α + 5/4 < 4 C^2 ln 2`, with explicit margin `≥ 5.95 α + 12.66 > 0`. -/
theorem fixed_exp_coeff_lt {α C : ℝ} (hα : 0 ≤ α) (hC5 : 5 ≤ C) (hC : 3 * √(α + 2) ≤ C) :
    2 * C ^ 2 + α + 5 / 4 < 4 * C ^ 2 * log 2 := by
  have hC2_1 : 9 * (α + 2) ≤ C ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hC 2
    rw [mul_pow, sq_sqrt (by linarith)] at h
    linarith
  have hC2_2 : 25 ≤ C ^ 2 := by nlinarith
  have hlog2 : (0.693147 : ℝ) < log 2 := by linarith [log_two_gt_d9]
  nlinarith

/-- Exact root-to-leaf sum of level shifts along a balanced binary tree of depth `L`:
`∑_{d=0}^{L-1} (1/2) log_2 (n / 2^d) = (1/4) log_2^2 n + O(log n)`. -/
theorem tree_path_half_log_sum (L : ℕ) (x : ℝ) :
    ∑ d ∈ range L, (x - (d : ℝ)) / 2 = (L : ℝ) * x / 2 - (L : ℝ) * ((L : ℝ) - 1) / 4 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- Fixed-Exponent wired input-bit count identity:
summing the fixed root mantissa budget `P_root` plus the per-level fixed shifts
`s(m_d) ≤ (2 C^2 + α + 1) log_2 n + (1/2) log_2 (n / 2^d) + B` across `L ≤ ⌈log_2 n⌉`
levels gives `s_read ≤ (2 C^2 + α + 5/4) log_2^2 n + O(log n)`. -/
theorem fixed_exp_wired_locality_bound {C α B x P_root : ℝ} {L : ℕ}
    (_hC : 0 ≤ C) (hα : 0 ≤ α) (hx : 1 ≤ x)
    (hL : (L : ℝ) ≤ x + 1) (_hL' : x ≤ (L : ℝ))
    (s_lvl : ℕ → ℝ)
    (hs : ∀ d < L, s_lvl d ≤ (2 * C ^ 2 + α + 1) * x + (x - (d : ℝ)) / 2 + B) :
    P_root + ∑ d ∈ range L, s_lvl d ≤
      (2 * C ^ 2 + α + 5 / 4) * x ^ 2 +
        (2 * C ^ 2 + α + 5 / 4 + |B|) * x + (P_root + |B| + 1 / 4) := by
  have h1 : ∑ d ∈ range L, s_lvl d ≤
      ∑ d ∈ range L, ((2 * C ^ 2 + α + 1) * x + (x - (d : ℝ)) / 2 + B) :=
    sum_le_sum fun d hd => hs d (mem_range.mp hd)
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, card_range, nsmul_eq_mul,
    nsmul_eq_mul, tree_path_half_log_sum] at h1
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hB : B ≤ |B| := le_abs_self B
  have hLB : (L : ℝ) * B ≤ (x + 1) * |B| := by
    calc (L : ℝ) * B ≤ (L : ℝ) * |B| := mul_le_mul_of_nonneg_left hB hL0
      _ ≤ (x + 1) * |B| := mul_le_mul_of_nonneg_right hL (abs_nonneg B)
  have hLx : (L : ℝ) * ((2 * C ^ 2 + α + 1) * x) ≤ (x + 1) * ((2 * C ^ 2 + α + 1) * x) :=
    mul_le_mul_of_nonneg_right hL (by positivity)
  have hquad : (L : ℝ) * x / 2 - (L : ℝ) * ((L : ℝ) - 1) / 4 ≤ x ^ 2 / 4 + x / 4 + 1 / 4 := by
    nlinarith [sq_nonneg ((L : ℝ) - x)]
  linarith

/-- Connecting Fixed-Exponent wired slices to `BCircuit`:
if a `BCircuit k n` implementing an unranker routes each output bit `i` through
a sub-circuit reading only `P_root` root bits plus `s_lvl d` fixed bits at each level `d < L`,
then its functional static output locality (via `BCircuit.eval_eq_of_eqOn_readSet`)
is bounded above by `P_root + ∑_{d < L} s_lvl d`. -/
theorem fixed_exp_circuit_locality {k n L : ℕ} (c : BCircuit k n)
    (P_root : ℕ) (s_lvl : ℕ → ℕ)
    (hread : ∀ i : Fin n, (c.readSet i).card ≤ P_root + ∑ d ∈ range L, s_lvl d) :
    c.wiredLocality ≤ P_root + ∑ d ∈ range L, s_lvl d :=
  Finset.sup_le fun i _ => hread i

end DTree
end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.DyadicTree
end

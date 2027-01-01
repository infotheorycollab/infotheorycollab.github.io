module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Circuits
public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Prefix

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.CircuitBounds

open Real Finset
open InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Circuits
open InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Circuits.BCircuit

/-!
# Boolean reduction, prefix and butterfly circuits

Size and depth bounds for explicit circuits, followed by arithmetic identities
for resource accounting. The shifter estimate is numerical. No threshold
shifter is synthesized here. See Routing for evaluation of the butterflies.
-/

/-! ### Part 1: Associative Binary Reduction Tree (`BCircuit`) -/

/-- Balanced binary reduction tree over `2^L` inputs of width `w` using a binary
operator circuit `op : BCircuit (w + w) w`. -/
def binTree {w : ℕ} (op : BCircuit (w + w) w) : (L : ℕ) → BCircuit (2 ^ L * w) w
  | 0 => wire (n := 2 ^ 0 * w) (m := w) fun i => ⟨i.val, by simp⟩
  | L + 1 =>
    let sub := binTree op L
    let both := sub.par sub
    let rew : BCircuit (2 ^ (L + 1) * w) (2 ^ L * w + 2 ^ L * w) :=
      wire fun i => ⟨i.val, by
        have hi := i.isLt
        have hpow : 2 ^ (L + 1) * w = 2 ^ L * w + 2 ^ L * w := by
          rw [pow_succ]; ring
        omega⟩
    op.comp (both.comp rew)

theorem binTree_size {w : ℕ} (op : BCircuit (w + w) w) (L : ℕ) :
    (binTree op L).size = (2 ^ L - 1) * op.size := by
  induction L with
  | zero => simp [binTree]
  | succ L ih =>
    simp only [binTree, comp_size, wire_size, zero_add, par_size, ih]
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
    zify [h1, h2]
    rw [pow_succ]
    ring

theorem binTree_depth_le {w : ℕ} (op : BCircuit (w + w) w) (L : ℕ) :
    (binTree op L).depth ≤ L * op.depth := by
  induction L with
  | zero => simp [binTree]
  | succ L ih =>
    simp only [binTree]
    refine (comp_depth_le _ _).trans ?_
    rw [Nat.succ_mul]
    refine Nat.add_le_add_right ?_ _
    refine (comp_depth_le _ _).trans ?_
    simp only [wire_depth, zero_add]
    refine (par_depth_le _ _).trans ?_
    rw [max_self]
    exact ih

/-! ### Part 2: Parallel Prefix Network (Ladner–Fischer `BCircuit`) -/

/-- Recursive parallel prefix network over `2^L` inputs of width `w` using an associative
binary operator circuit `op : BCircuit (w + w) w`.
Splits input into left and right halves of `2^L` elements, computes prefix sums in parallel,
and combines the last left prefix with every right prefix in parallel. -/
def prefixNet {w : ℕ} (op : BCircuit (w + w) w) : (L : ℕ) → BCircuit (2 ^ L * w) (2 ^ L * w)
  | 0 => BCircuit.id (2 ^ 0 * w)
  | L + 1 =>
    let sub := prefixNet op L
    let both := sub.par sub
    let splitIn : BCircuit (2 ^ (L + 1) * w) (2 ^ L * w + 2 ^ L * w) :=
      wire fun i => ⟨i.val, by
        have hi := i.isLt
        have hpow : 2 ^ (L + 1) * w = 2 ^ L * w + 2 ^ L * w := by rw [pow_succ]; ring
        omega⟩
    -- After `both`, wires `0 .. 2^L*w - 1` are left prefixes (with last element at `(2^L - 1)*w .. 2^L*w - 1`)
    -- and wires `2^L*w .. 2^(L+1)*w - 1` are right prefixes.
    let leftPass : BCircuit (2 ^ L * w + 2 ^ L * w) (2 ^ L * w) :=
      wire fun i => ⟨i.val, by omega⟩
    let rightCombine : Fin (2 ^ L) → BCircuit (2 ^ L * w + 2 ^ L * w) w := fun j =>
      op.comp (wire fun b : Fin (w + w) =>
        if hb : b.val < w then
          ⟨(2 ^ L - 1) * w + b.val, by
            have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
            have hmul : (2 ^ L - 1) * w + w = 2 ^ L * w := by
              rw [Nat.sub_mul, one_mul]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left w h1)
            omega⟩
        else
          ⟨2 ^ L * w + j.val * w + (b.val - w), by
            have hj : j.val + 1 ≤ 2 ^ L := j.isLt
            have hmul : (j.val + 1) * w ≤ 2 ^ L * w := Nat.mul_le_mul_right w hj
            rw [Nat.add_mul, one_mul] at hmul
            omega⟩)
    let combineLayer : BCircuit (2 ^ L * w + 2 ^ L * w) (2 ^ L * w + 2 ^ L * w) :=
      leftPass.fan (fanList (2 ^ L) rightCombine)
    let joinOut : BCircuit (2 ^ L * w + 2 ^ L * w) (2 ^ (L + 1) * w) :=
      wire fun i => ⟨i.val, by
        have hi := i.isLt
        have hpow : 2 ^ (L + 1) * w = 2 ^ L * w + 2 ^ L * w := by rw [pow_succ]; ring
        omega⟩
    joinOut.comp (combineLayer.comp (both.comp splitIn))

theorem prefixNet_depth_le {w : ℕ} (op : BCircuit (w + w) w) (L : ℕ) :
    (prefixNet op L).depth ≤ L * op.depth := by
  induction L with
  | zero => simp [prefixNet, BCircuit.id]
  | succ L ih =>
    simp only [prefixNet]
    refine (comp_depth_le _ _).trans ?_
    simp only [wire_depth, add_zero]
    refine (comp_depth_le _ _).trans ?_
    have hboth : ((prefixNet op L).par (prefixNet op L) |>.comp
        (wire (n := 2 ^ (L + 1) * w) (m := 2 ^ L * w + 2 ^ L * w) fun i => ⟨i.val, by
          have hi := i.isLt
          have hpow : 2 ^ (L + 1) * w = 2 ^ L * w + 2 ^ L * w := by rw [pow_succ]; ring
          omega⟩)).depth ≤ L * op.depth := by
      refine (comp_depth_le _ _).trans ?_
      simp only [wire_depth, zero_add]
      refine (par_depth_le _ _).trans ?_
      rw [max_self]; exact ih
    have hcomb : ((wire (n := 2 ^ L * w + 2 ^ L * w) (m := 2 ^ L * w) fun i => ⟨i.val, by omega⟩).fan
        (fanList (2 ^ L) fun j : Fin (2 ^ L) => op.comp (wire fun b : Fin (w + w) =>
          if hb : b.val < w then
            ⟨(2 ^ L - 1) * w + b.val, by
              have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
              have hmul : (2 ^ L - 1) * w + w = 2 ^ L * w := by
                rw [Nat.sub_mul, one_mul]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left w h1)
              omega⟩
          else
            ⟨2 ^ L * w + j.val * w + (b.val - w), by
              have hj : j.val + 1 ≤ 2 ^ L := j.isLt
              have hmul : (j.val + 1) * w ≤ 2 ^ L * w := Nat.mul_le_mul_right w hj
              rw [Nat.add_mul, one_mul] at hmul
              omega⟩))).depth ≤ op.depth := by
      refine (fan_depth_le _ _).trans ?_
      simp only [wire_depth, zero_max]
      refine (fanList_depth_le (2 ^ L) _).trans (Finset.sup_le fun j _ => ?_)
      refine (comp_depth_le _ _).trans ?_
      simp only [wire_depth, zero_add, le_refl]
    calc _ ≤ L * op.depth + op.depth := Nat.add_le_add hboth hcomb
      _ = (L + 1) * op.depth := by rw [Nat.succ_mul]

theorem prefixNet_size_le {w : ℕ} (op : BCircuit (w + w) w) (L : ℕ) :
    (prefixNet op L).size ≤ L * 2 ^ L * op.size := by
  induction L with
  | zero => simp [prefixNet, BCircuit.id]
  | succ L ih =>
    simp only [prefixNet, comp_size, wire_size, zero_add, add_zero, par_size, fan_size,
      fanList_size, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
    rw [hpow]
    calc (prefixNet op L).size + (prefixNet op L).size + 2 ^ L * op.size
        ≤ L * 2 ^ L * op.size + L * 2 ^ L * op.size + 2 ^ L * op.size := by omega
      _ ≤ (L + 1) * (2 * 2 ^ L) * op.size := by
          have : (L + 1) * (2 * 2 ^ L) * op.size =
              L * 2 ^ L * op.size + L * 2 ^ L * op.size + 2 ^ L * op.size + 2 ^ L * op.size := by ring
          omega

/-! ### Part 3: Nassimi–Sahni Omega Butterfly Stage and Concentration-then-Distribution Pair -/

/-- A single Omega butterfly routing stage on `N' = 2^L` slots of payload width `w`
with `N'` control bits (selecting pass-through vs. swap for each pair):
depth `= 3`, size `= 4 * N' * w` gates. -/
def omegaStage (N' w : ℕ) (partner : Fin N' → Fin N') :
    BCircuit (N' + N' * w) (N' * w) :=
  let bitCircuit : Fin (N' * w) → BCircuit (N' + N' * w) 1 := fun idx =>
    have hw : 0 < w := Nat.pos_of_ne_zero fun hw0 =>
      Nat.not_lt_zero idx.val (idx.isLt.trans_eq (by rw [hw0, Nat.mul_zero]))
    let slot : Fin N' := ⟨idx.val / w,
      Nat.div_lt_of_lt_mul (idx.isLt.trans_eq (Nat.mul_comm N' w))⟩
    let bitPos : ℕ := idx.val % w
    let pSlot : Fin N' := partner slot
    mux1.comp (wire fun j : Fin 3 =>
      match j.val with
      | 0 => ⟨slot.val, by omega⟩
      | 1 => ⟨N' + pSlot.val * w + bitPos, by
          have h1 : pSlot.val + 1 ≤ N' := pSlot.isLt
          have h2 : (pSlot.val + 1) * w ≤ N' * w := Nat.mul_le_mul_right w h1
          have h3 : bitPos < w := Nat.mod_lt _ hw
          rw [Nat.add_mul, one_mul] at h2
          omega⟩
      | _ => ⟨N' + slot.val * w + bitPos, by
          have h1 : slot.val + 1 ≤ N' := slot.isLt
          have h2 : (slot.val + 1) * w ≤ N' * w := Nat.mul_le_mul_right w h1
          have h3 : bitPos < w := Nat.mod_lt _ hw
          rw [Nat.add_mul, one_mul] at h2
          omega⟩)
  (wire fun i : Fin (N' * w) => ⟨i.val, by simp⟩).comp (fanList (N' * w) bitCircuit)

theorem omegaStage_size (N' w : ℕ) (partner : Fin N' → Fin N') :
    (omegaStage N' w partner).size = 4 * N' * w := by
  simp only [omegaStage, comp_size, wire_size, add_zero, zero_add, fanList_size,
    mux1_size, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem omegaStage_depth_le (N' w : ℕ) (partner : Fin N' → Fin N') :
    (omegaStage N' w partner).depth ≤ 3 := by
  unfold omegaStage
  refine (comp_depth_le _ _).trans ?_
  simp only [wire_depth, add_zero]
  refine (fanList_depth_le (N' * w) _).trans (Finset.sup_le fun i _ => ?_)
  refine (comp_depth_le _ _).trans ?_
  simp [wire_depth, mux1_depth]

/-- An `L`-stage Omega butterfly network on `N' = 2^L` slots of payload width `w`
(taking `L * N'` routing control bits and `N' * w` payload bits):
depth `≤ 3 * L` and size `= 4 * L * N' * w`.
A concentration-then-distribution pair (Appendix B) composes two `L`-stage networks
in depth `≤ 6 * L = O(log N')` and work `= 8 * L * N' * w = O(N' log N' * w)`. -/
def omegaNetwork (N' w : ℕ) (partners : ℕ → Fin N' → Fin N') :
    (L : ℕ) → BCircuit (L * N' + N' * w) (N' * w)
  | 0 => wire fun i => ⟨0 * N' + i.val, by omega⟩
  | L + 1 =>
    let stage := omegaStage N' w (partners L)
    let prev := omegaNetwork N' w partners L
    let passCtrl : BCircuit ((L + 1) * N' + N' * w) N' :=
      wire fun i => ⟨L * N' + i.val, by rw [Nat.succ_mul]; omega⟩
    let prevInput : BCircuit ((L + 1) * N' + N' * w) (L * N' + N' * w) :=
      wire fun i =>
        if hi : i.val < L * N' then ⟨i.val, by rw [Nat.succ_mul]; omega⟩
        else ⟨(L + 1) * N' + (i.val - L * N'), by omega⟩
    stage.comp (passCtrl.fan (prev.comp prevInput))

theorem omegaNetwork_size (N' w : ℕ) (partners : ℕ → Fin N' → Fin N') (L : ℕ) :
    (omegaNetwork N' w partners L).size = 4 * L * N' * w := by
  induction L with
  | zero => simp [omegaNetwork]
  | succ L ih =>
    simp only [omegaNetwork, comp_size, wire_size, zero_add, fan_size, omegaStage_size, ih]
    ring

theorem omegaNetwork_depth_le (N' w : ℕ) (partners : ℕ → Fin N' → Fin N') (L : ℕ) :
    (omegaNetwork N' w partners L).depth ≤ 3 * L := by
  induction L with
  | zero => simp [omegaNetwork]
  | succ L ih =>
    simp only [omegaNetwork]
    refine (comp_depth_le _ _).trans ?_
    have hst := omegaStage_depth_le N' w (partners L)
    have hfan : ((wire (n := (L + 1) * N' + N' * w) (m := N') fun i =>
        ⟨L * N' + i.val, by rw [Nat.succ_mul]; omega⟩).fan
        ((omegaNetwork N' w partners L).comp
          (wire fun i : Fin (L * N' + N' * w) =>
            if hi : i.val < L * N' then ⟨i.val, by rw [Nat.succ_mul]; omega⟩
            else ⟨(L + 1) * N' + (i.val - L * N'), by omega⟩))).depth ≤ 3 * L := by
      refine (fan_depth_le _ _).trans ?_
      simp only [wire_depth, zero_max]
      refine (comp_depth_le _ _).trans ?_
      simp only [wire_depth, zero_add]
      exact ih
    omega

/-! ### Part 4: Exact Level-Sum Resource Bounds for Theorems 1, 2, 3(b), 7(c), 8(b,c) -/

/-- Theorem 1(a) & 2 depth sum: summing `h` over tree levels `h = 1 .. L` gives `L(L+1)/2 = O(log^2 n)`. -/
theorem tree_depth_sum (L : ℕ) :
    ∑ h ∈ range L, (h + 1) = L * (L + 1) / 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih]
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self L
    have h1 : L * (L + 1) = 2 * k := by omega
    have h2 : (L + 1) * (L + 1 + 1) = 2 * (k + L + 1) := by nlinarith
    rw [h1, h2]
    omega

/-- Theorem 1(a) work sum across `L` balanced binary tree levels:
if level `h` has work `≤ C * n * (h + 1)`, total work across `L` levels is `≤ C * n * L * (L + 1) / 2`. -/
theorem tree_work_sum (n L C : ℕ) (w_lvl : ℕ → ℕ)
    (hw : ∀ h < L, w_lvl h ≤ C * n * (h + 1)) :
    ∑ h ∈ range L, w_lvl h ≤ C * n * (L * (L + 1) / 2) := by
  calc ∑ h ∈ range L, w_lvl h
      ≤ ∑ h ∈ range L, C * n * (h + 1) := sum_le_sum fun h hh => hw h (mem_range.mp hh)
    _ = C * n * ∑ h ∈ range L, (h + 1) := by rw [← mul_sum]
    _ = C * n * (L * (L + 1) / 2) := by rw [tree_depth_sum]

/-- Theorem 1(b) lexicographic unranking `B`-ary CRT level depth:
with branching factor `B ≥ 2` and `O(log B)` depth per `B`-ary level, a `K`-digit
prefix tree of depth `⌈log_B K⌉` runs in depth `O(log K)` per FP-BT tree level,
summing to `O(log^2 n)` total depth across `⌈log_2 n⌉` levels. -/
theorem crt_level_depth_bound (c_crt L : ℕ) (d_lvl : ℕ → ℕ)
    (hd : ∀ h < L, d_lvl h ≤ c_crt * (h + 1)) :
    ∑ h ∈ range L, d_lvl h ≤ c_crt * (L * (L + 1) / 2) := by
  calc ∑ h ∈ range L, d_lvl h
      ≤ ∑ h ∈ range L, c_crt * (h + 1) := sum_le_sum fun h hh => hd h (mem_range.mp hh)
    _ = c_crt * ∑ h ∈ range L, (h + 1) := by rw [← mul_sum]
    _ = c_crt * (L * (L + 1) / 2) := by rw [tree_depth_sum]

/-- Theorem 2 Stage-2 suffix-`B` total gate budget:
summing `O(r * L^2)` gates over suffix lengths `r = 1 .. R` gives `O(R^2 * L^2)`.
With `R = O(M * √n)` (fixed-center or tilted Shell-Box), this is `O(M^2 * n * log^2 n)`
per layer (`O(M^3 * n * log^2 n)` across `M - 1` layers). -/
theorem suffix_circuits_work (R L C : ℕ) :
    ∑ r ∈ range R, C * (r + 1) * L ^ 2 = C * L ^ 2 * (R * (R + 1) / 2) := by
  have h1 : ∑ r ∈ range R, C * (r + 1) * L ^ 2 = C * L ^ 2 * ∑ r ∈ range R, (r + 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun r _ => by ring
  rw [h1, tree_depth_sum]

/-- Theorem 3(b) `TC^1` wire-count bound for general `p ≠ 1/2`:
a `t`-stage radix-`r` threshold barrel shifter (`r^t ≥ S`, `t = ⌈1/ε⌉`) has depth `O(t)`
and wire count `O(t * m * r)` per node of length `m`, summing across `n / m` nodes per
level to `O(t * n * S^(1/t)) = O((1/ε) * n^(1 + ε))` wires. -/
theorem tc1_radix_shifter_wires {n m r t : ℕ} (_hm : 0 < m) :
    (n / m) * (t * m * r) ≤ t * n * r := by
  have h1 : (n / m) * m ≤ n := Nat.div_mul_le_self n m
  calc (n / m) * (t * m * r) = t * ((n / m) * m) * r := by ring
    _ ≤ t * n * r := Nat.mul_le_mul_right r (Nat.mul_le_mul_left t h1)

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.CircuitBounds
end

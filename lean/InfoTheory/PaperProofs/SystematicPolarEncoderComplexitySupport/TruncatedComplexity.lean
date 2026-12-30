import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.TruncatedPrefix
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.SscOperationCount

/-! Finite depth, size, and SSC scheduling bounds for the truncated prefix tree. -/

open Matrix

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
namespace PrunedCircuit

/-- Maximum number of mixed nodes along a path in the pruned tree. -/
def treeDepth : {m : ℕ} → PrunedCircuit m → ℕ
  | _, .zero _ | _, .wires _ => 0
  | _, .mixed left right => max left.treeDepth right.treeDepth + 1

def leafCount : {m : ℕ} → PrunedCircuit m → ℕ
  | _, .zero _ | _, .wires _ => 1
  | _, .mixed left right => left.leafCount + right.leafCount

/-- Entry and exit each use one XOR layer, with parallel child evaluations. -/
def xorDepth : {m : ℕ} → PrunedCircuit m → ℕ
  | _, .zero _ | _, .wires _ => 0
  | _, .mixed left right => max left.xorDepth right.xorDepth + 2

/-- A fully parallel primitive stage at each leaf and three at each mixed node.
The two children are processed in SC order. -/
def sscStages : {m : ℕ} → PrunedCircuit m → ℕ
  | _, .zero _ | _, .wires _ => 1
  | _, .mixed left right => 3 + left.sscStages + right.sscStages

theorem treeDepth_compile_le_of_no_mixed (m : ℕ) (p : Word m → Prop) (s : ℕ) (h : s ≤ m)
    (hp : ∀ w : Word s, ¬MixedPrefix p h w) : (compile m p).treeDepth ≤ s := by
  classical
  induction m generalizing s with
  | zero =>
    unfold compile
    split <;> simp [treeDepth]
  | succ m ih =>
    unfold compile
    split_ifs with hall hnone
    · simp [treeDepth]
    · simp [treeDepth]
    · cases s with
      | zero =>
        exfalso
        apply hp (fun i => Fin.elim0 i)
        obtain ⟨v, hv⟩ := not_forall.mp hnone
        obtain ⟨u, hu⟩ := not_forall.mp hall
        exact ⟨⟨v, fun i => Fin.elim0 i, not_not.mp hv⟩, ⟨u, fun i => Fin.elim0 i, hu⟩⟩
      | succ s =>
        have child (b : Bool) : (compile m (headSlice p b)).treeDepth ≤ s := by
          apply ih (headSlice p b) s (Nat.le_of_succ_le_succ h)
          intro w hm
          exact hp (Fin.cons b w) ((mixedPrefix_cons h b w p).mpr hm)
        exact Nat.succ_le_succ (max_le (child false) (child true))

theorem leafCount_le_pow_treeDepth {m : ℕ} (c : PrunedCircuit m) : c.leafCount ≤ 2 ^ c.treeDepth := by
  induction c with
  | zero | wires => simp [leafCount, treeDepth]
  | mixed left right ihLeft ihRight =>
    simp only [leafCount, treeDepth, pow_succ, Nat.mul_two]
    exact Nat.add_le_add (ihLeft.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
      (ihRight.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))

theorem xorDepth_eq_twice_treeDepth {m : ℕ} (c : PrunedCircuit m) : c.xorDepth = 2 * c.treeDepth := by
  induction c with
  | zero | wires => rfl
  | mixed left right ihLeft ihRight =>
    simp only [xorDepth, treeDepth, ihLeft, ihRight, Nat.mul_add]
    rw [← mul_max, Nat.mul_one]

theorem gates_le_treeDepth_mul_card {m : ℕ} (c : PrunedCircuit m) : c.gates ≤ c.treeDepth * 2 ^ m := by
  induction c with
  | zero | wires => simp [gates, treeDepth]
  | @mixed m left right ihLeft ihRight =>
    let d := max left.treeDepth right.treeDepth
    have hl := ihLeft.trans (Nat.mul_le_mul_right (2 ^ m) (le_max_left left.treeDepth right.treeDepth))
    have hr := ihRight.trans (Nat.mul_le_mul_right (2 ^ m) (le_max_right left.treeDepth right.treeDepth))
    calc
      _ = 2 ^ (m + 1) + left.gates + right.gates := by rw [gates, two_head_gate_layers]
      _ ≤ 2 ^ (m + 1) + d * 2 ^ m + d * 2 ^ m := Nat.add_le_add (Nat.add_le_add_left hl _) hr
      _ = _ := by simp [d, treeDepth, pow_succ, Nat.mul_two, Nat.add_mul, Nat.mul_add]; omega

theorem sscStages_le_four_leafCount {m : ℕ} (c : PrunedCircuit m) : c.sscStages + 3 ≤ 4 * c.leafCount := by
  induction c with
  | zero | wires => simp [sscStages, leafCount]
  | mixed left right ihLeft ihRight =>
    simp only [sscStages, leafCount, Nat.mul_add]
    omega

end PrunedCircuit

theorem truncatedInformation_no_mixed {s t : ℕ} (p : Word (s + t) → Prop) (w : Word s) :
    ¬MixedPrefix (truncatedInformation p) (Nat.le_add_right s t) w := by
  rw [mixedPrefix_suffix]
  rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  exact hv (by simpa [suffixSlice, truncatedInformation] using hu)

/-- The finite circuit and fully parallel decoder cost bounds in Theorem 3(c)–(d). -/
theorem truncatedInformation_finite_complexity {s t : ℕ} (p : Word (s + t) → Prop)
    [DecidablePred (truncatedInformation p)]
    (closed : ∀ x y : Word (s + t), x ≤ y → p x → p y) :
    let c := PrunedCircuit.compile (s + t) (truncatedInformation p)
    (∀ x, c.eval x = canonicalProjection (upper (s + t)) (truncatedInformation p) *ᵥ x) ∧
    c.xorDepth ≤ 2 * s ∧ c.gates ≤ s * 2 ^ (s + t) ∧ c.treeDepth ≤ s ∧ c.leafCount ≤ 2 ^ s ∧
    c.sscStages ≤ 4 * 2 ^ s ∧ c.sscLlrUpdates ≤ s * 2 ^ (s + t) := by
  let c := PrunedCircuit.compile (s + t) (truncatedInformation p)
  have hd : c.treeDepth ≤ s := PrunedCircuit.treeDepth_compile_le_of_no_mixed _ _ s
    (Nat.le_add_right s t) (truncatedInformation_no_mixed p)
  have hl : c.leafCount ≤ 2 ^ s := c.leafCount_le_pow_treeDepth.trans (Nat.pow_le_pow_right (by decide) hd)
  have hg : c.gates ≤ s * 2 ^ (s + t) :=
    c.gates_le_treeDepth_mul_card.trans (Nat.mul_le_mul_right _ hd)
  refine ⟨?_, c.xorDepth_eq_twice_treeDepth ▸ Nat.mul_le_mul_left 2 hd, hg, hd, hl, ?_,
    c.sscLlrUpdates_eq_gates ▸ hg⟩
  · intro x
    rw [PrunedCircuit.eval_compile, upper_canonicalProjection _ (truncatedInformation_upward closed)]
    rfl
  · exact (Nat.le_add_right _ 3).trans (c.sscStages_le_four_leafCount.trans (Nat.mul_le_mul_left _ hl))

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

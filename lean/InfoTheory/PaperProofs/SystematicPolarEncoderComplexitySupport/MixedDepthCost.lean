import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MixedPrefixes

/-! An exact bound on the pruned encoder cost from a single cut of its tree. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

namespace PrunedCircuit

private theorem gates_le_full {m : ℕ} (c : PrunedCircuit m) : c.gates ≤ m * 2 ^ m := by
  induction c with
  | zero => simp [gates]
  | wires => simp [gates]
  | @mixed m left right ihL ihR =>
    calc
      _ = 2 ^ (m + 1) + left.gates + right.gates := by
        rw [gates, two_head_gate_layers]
      _ ≤ 2 ^ (m + 1) + m * 2 ^ m + m * 2 ^ m :=
        Nat.add_le_add (Nat.add_le_add_left ihL _) ihR
      _ = (m + 1) * 2 ^ (m + 1) := by rw [pow_succ]; ring

/-- All layers above the cut can cost at most a full layer. Below it only
mixed prefixes contribute, with the full two-pass size in each subtree. -/
theorem gates_compile_le_at_depth {m : ℕ} (p : Word m → Prop) (s : ℕ) (hs : s ≤ m) :
    (compile m p).gates ≤ s * 2 ^ m + mixedCount p s * ((m - s) * 2 ^ (m - s)) := by
  classical
  induction m generalizing s with
  | zero =>
    have h : s = 0 := by omega
    subst s
    exact (gates_le_full _).trans (by simp)
  | succ m ih =>
    cases s with
    | zero =>
      rw [mixedCount_zero_depth]
      by_cases h : (∃ w, p w) ∧ ∃ w, ¬p w
      · simpa [h] using gates_le_full (compile (m + 1) p)
      · obtain hp | hn := not_and_or.mp h
        · push Not at hp
          simp [compile, hp, gates, h]
        · push Not at hn
          simp [compile, hn, gates, h]
    | succ s =>
      have hs' : s ≤ m := Nat.le_of_succ_le_succ hs
      rw [mixedCount_succ, Nat.succ_sub_succ_eq_sub]
      unfold compile
      split_ifs
      · simp [gates]
      · simp [gates]
      · calc
          _ = 2 ^ (m + 1) + (compile m (headSlice p false)).gates +
              (compile m (headSlice p true)).gates := by rw [gates, two_head_gate_layers]
          _ ≤ 2 ^ (m + 1) +
              (s * 2 ^ m + mixedCount (headSlice p false) s * ((m - s) * 2 ^ (m - s))) +
              (s * 2 ^ m + mixedCount (headSlice p true) s * ((m - s) * 2 ^ (m - s))) :=
            Nat.add_le_add (Nat.add_le_add_left (ih _ s hs') _) (ih _ s hs')
          _ = _ := by rw [pow_succ]; ring

end PrunedCircuit

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

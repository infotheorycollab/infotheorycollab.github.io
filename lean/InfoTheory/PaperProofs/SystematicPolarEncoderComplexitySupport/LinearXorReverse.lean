import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.LinearXorReverseInputs

/-! Transpose an ordered XOR construction by propagating weighted uses backwards. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Move every weight on the last gate to its two sources. The first use of
every retained wire is free. Empty weight lists require no gate or propagation. -/
theorem xorWeightedWires_reverse {I O V : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (c : LinearXorCircuit I O m) (S : Set ((V → ZMod 2) → ZMod 2))
    (hzero : 0 ∈ S) (L : List (XorWeightedWire I V m)) (hL : ∀ z ∈ L, z.2 ∈ S) :
    ∃ (n : ℕ) (T : Set ((V → ZMod 2) → ZMod 2))
      (w : I → (V → ZMod 2) → ZMod 2) (active : Finset I),
      XorSignalSteps S n T ∧ (∀ i, w i ∈ T) ∧ (∀ i ∉ active, w i = 0) ∧
      n + active.card ≤ m + L.length ∧
      ∀ (x : I → ZMod 2) (y : V → ZMod 2),
        (∑ i, x i * w i y) = (L.map fun z => c.readSignal x z.1 * z.2 y).sum := by
  induction m generalizing S with
  | zero => simpa using xorWeightedWires_inputs c S hzero L hL
  | succ m ih =>
    obtain ⟨last,prev,hLast,hPrev,hLength,hSplit⟩ := xorWeightedWires_splitLast c S L hL
    cases last with
    | nil =>
      obtain ⟨n,T,w,active,hRun,hAll,hZero,hCount,hEval⟩ := ih c.withoutLast S hzero prev hPrev
      refine ⟨n,T,w,active,hRun,hAll,hZero, by simp at hLength; omega, ?_⟩
      intro x y
      rw [hEval, hSplit]
      simp
    | cons f last =>
      obtain ⟨U,hU,hWt⟩ := xorSignal_sum_from_first S f last hLast
      let a := (c.sources (Fin.last m)).1
      let b := (c.sources (Fin.last m)).2
      let wt := (f :: last).sum
      let next := (a,wt) :: (b,wt) :: prev
      have hNext : ∀ z ∈ next, z.2 ∈ U := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hWt
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact hWt
          · exact hU.available (hPrev z hz)
      obtain ⟨n,T,w,active,hRun,hAll,hZero,hCount,hEval⟩ :=
        ih c.withoutLast U (hU.available hzero) next hNext
      refine ⟨last.length + n,T,w,active,hU.append hRun,hAll,hZero,?_,?_⟩
      · simp only [next, List.length_cons] at hCount
        simp only [List.length_cons] at hLength
        omega
      · intro x y
        rw [hEval, hSplit, c.last_readSignal]
        simp only [next, List.map_cons, List.sum_cons]
        have hWtEval := xorSignal_sum_apply (f :: last) y
        simp only [wt, List.map_cons, List.sum_cons] at hWtEval
        change c.withoutLast.readSignal x a * wt y +
          (c.withoutLast.readSignal x b * wt y +
            (prev.map fun z => c.withoutLast.readSignal x z.1 * z.2 y).sum) =
          (c.withoutLast.readSignal x a + c.withoutLast.readSignal x b) *
            (f y + (last.map fun g => g y).sum) +
            (prev.map fun z => c.withoutLast.readSignal x z.1 * z.2 y).sum
        rw [show wt y = f y + (last.map fun g => g y).sum from hWtEval]
        ring

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

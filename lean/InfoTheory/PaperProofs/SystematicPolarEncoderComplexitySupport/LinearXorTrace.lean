import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.LinearXorConstruction

/-! Every fan-in-two netlist also gives a trace of signal additions. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

namespace LinearXorCircuit

private def readPrefixSignal {I O V : Type*} {n k : ℕ} (c : LinearXorCircuit I O n)
    (f : I → (V → ZMod 2) → ZMod 2) (hk : k ≤ n) : XorSignal I k → (V → ZMod 2) → ZMod 2
  | .zero => 0
  | .input i => f i
  | .gate j => fun x => c.gateValue (fun i => f i x) j.val (j.isLt.trans_le hk)

private def availableAfter {I O V : Type*} {n : ℕ} (c : LinearXorCircuit I O n)
    (f : I → (V → ZMod 2) → ZMod 2) (S : Set ((V → ZMod 2) → ZMod 2)) (k : ℕ) (hk : k ≤ n) :
    Set ((V → ZMod 2) → ZMod 2) :=
  S ∪ Set.range (fun j : Fin k => fun x => c.gateValue (fun i => f i x) j.val (j.isLt.trans_le hk))

private theorem readPrefixSignal_available {I O V : Type*} {n k : ℕ} (c : LinearXorCircuit I O n)
    (f : I → (V → ZMod 2) → ZMod 2) (S : Set ((V → ZMod 2) → ZMod 2))
    (hzero : 0 ∈ S) (hf : ∀ i, f i ∈ S) (hk : k ≤ n) (s : XorSignal I k) :
    c.readPrefixSignal f hk s ∈ c.availableAfter f S k hk := by
  cases s with
  | zero => exact Or.inl hzero
  | input i => exact Or.inl (hf i)
  | gate j => exact Or.inr ⟨j,rfl⟩

/-- An existing circuit can be run on any already available input bundle,
retaining those signals and adding exactly one computed signal per gate. -/
theorem realize_as_signalSteps {I O V : Type*} {n : ℕ} (c : LinearXorCircuit I O n)
    (S : Set ((V → ZMod 2) → ZMod 2)) (hzero : 0 ∈ S)
    (f : I → (V → ZMod 2) → ZMod 2) (hf : ∀ i, f i ∈ S) :
    ∃ T, XorSignalSteps S n T ∧ ∀ j, (fun x => c.evaluate (fun i => f i x) j) ∈ T := by
  have hsteps (k : ℕ) (hk : k ≤ n) : XorSignalSteps S k (c.availableAfter f S k hk) := by
    induction k with
    | zero =>
      have hz : c.availableAfter f S 0 hk = S := by
        ext w
        constructor
        · rintro (hw | ⟨j, _⟩)
          · exact hw
          · exact Fin.elim0 j
        · exact Or.inl
      rw [hz]
      exact .none
    | succ k ih =>
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      have hn : k < n := Nat.lt_of_succ_le hk
      let src := c.sources ⟨k,hn⟩
      let new := fun x => c.gateValue (fun i => f i x) k hn
      have hnew : new = c.readPrefixSignal f hk' src.1 + c.readPrefixSignal f hk' src.2 := by
        funext x
        rw [show new x = c.gateValue (fun i => f i x) k hn from rfl, gateValue]
        change _ = c.readPrefixSignal f hk' src.1 x + c.readPrefixSignal f hk' src.2 x
        cases src.1 <;> cases src.2 <;> rfl
      have hnext : c.availableAfter f S (k + 1) hk = insert new (c.availableAfter f S k hk') := by
        ext w
        constructor
        · rintro (hw | ⟨j, rfl⟩)
          · exact Set.mem_insert_of_mem _ (Or.inl hw)
          · by_cases hj : j.val < k
            · exact Set.mem_insert_of_mem _ (Or.inr ⟨⟨j.val,hj⟩,rfl⟩)
            · have hjk : j.val = k := by
                have hj' := j.isLt
                omega
              exact Or.inl (by simp [new, hjk])
        · rintro (rfl | hw | ⟨j, rfl⟩)
          · exact Or.inr ⟨Fin.last k,rfl⟩
          · exact Or.inl hw
          · exact Or.inr ⟨j.castSucc,rfl⟩
      rw [hnext, hnew]
      exact .add (ih hk') (c.readPrefixSignal_available f S hzero hf hk' _)
        (c.readPrefixSignal_available f S hzero hf hk' _)
  refine ⟨c.availableAfter f S n le_rfl, hsteps n le_rfl, ?_⟩
  intro j
  have heval : (fun x => c.evaluate (fun i => f i x) j) =
      c.readPrefixSignal f le_rfl (c.output j) := by
    funext x
    unfold evaluate
    cases c.output j <;> rfl
  rw [heval]
  exact c.readPrefixSignal_available f S hzero hf le_rfl (c.output j)

end LinearXorCircuit

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

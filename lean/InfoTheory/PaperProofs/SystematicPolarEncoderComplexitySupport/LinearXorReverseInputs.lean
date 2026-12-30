import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.LinearXorReverseSplit

/-! Combine weighted uses of each original input with the first use free. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

theorem xorSignal_sum_apply {V : Type*} (L : List ((V → ZMod 2) → ZMod 2)) (y : V → ZMod 2) :
    L.sum y = (L.map fun f => f y).sum := by
  induction L with
  | nil => rfl
  | cons f L ih => simp only [List.sum_cons, Pi.add_apply, List.map_cons, ih]

/-- A nonempty list of weights costs one gate fewer than its length. -/
theorem xorSignal_sum_from_first {V : Type*} (S : Set ((V → ZMod 2) → ZMod 2))
    (f : (V → ZMod 2) → ZMod 2) (L : List ((V → ZMod 2) → ZMod 2))
    (h : ∀ g ∈ f :: L, g ∈ S) :
    ∃ T, XorSignalSteps S L.length T ∧ (f :: L).sum ∈ T := by
  induction L generalizing f with
  | nil => exact ⟨S, .none, by simpa using h f (List.mem_cons_self)⟩
  | cons g L ih =>
    obtain ⟨T,hT,hSum⟩ := ih g (fun w hw => h w (List.mem_cons_of_mem _ hw))
    have hf := hT.available (h f (List.mem_cons_self))
    exact ⟨insert (f + (g :: L).sum) T, .add hT hf hSum, Set.mem_insert _ _⟩

private def inputWeight {I V : Type*} [DecidableEq I] (i : I) :
    XorWeightedWire I V 0 → Option ((V → ZMod 2) → ZMod 2)
  | (.input j, f) => if j = i then some f else none
  | _ => none

private def inputWeights {I V : Type*} [DecidableEq I] (i : I) (L : List (XorWeightedWire I V 0)) :
    List ((V → ZMod 2) → ZMod 2) := L.filterMap (inputWeight i)

private theorem inputWeights_mem {I V : Type*} [DecidableEq I] (i : I)
    (L : List (XorWeightedWire I V 0)) (S : Set ((V → ZMod 2) → ZMod 2))
    (h : ∀ z ∈ L, z.2 ∈ S) (f : (V → ZMod 2) → ZMod 2)
    (hf : f ∈ inputWeights i L) : f ∈ S := by
  obtain ⟨⟨w,g⟩, hz, he⟩ := List.mem_filterMap.mp hf
  cases w with
  | zero => simp [inputWeight] at he
  | input j =>
    by_cases hij : j = i
    · have h' : g = f := by simpa [inputWeight, hij] using he
      exact h' ▸ h _ hz
    · simp [inputWeight, hij] at he
  | gate k => exact Fin.elim0 k

private theorem inputWeights_total_length_le {I V : Type*} [Fintype I] [DecidableEq I]
    (L : List (XorWeightedWire I V 0)) :
    (∑ i : I, (inputWeights i L).length) ≤ L.length := by
  induction L with
  | nil => simp [inputWeights]
  | cons z L ih =>
    obtain ⟨w,f⟩ := z
    cases w with
    | zero =>
      simp only [inputWeights, List.filterMap_cons, inputWeight, List.length_cons] at *
      exact ih.trans (Nat.le_succ _)
    | input j =>
      have hLen (i : I) : (inputWeights i ((.input j,f) :: L)).length =
          (if j = i then 1 else 0) + (inputWeights i L).length := by
        by_cases hi : j = i <;> simp [inputWeights, inputWeight, hi, add_comm]
      simp only [hLen, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        List.length_cons]
      omega
    | gate k => exact Fin.elim0 k

private theorem inputWeights_dot_sum {I O V : Type*} [Fintype I] [DecidableEq I]
    (c : LinearXorCircuit I O 0) (L : List (XorWeightedWire I V 0))
    (x : I → ZMod 2) (y : V → ZMod 2) :
    (∑ i, x i * (inputWeights i L).sum y) =
      (L.map fun z => c.readSignal x z.1 * z.2 y).sum := by
  induction L with
  | nil => simp [inputWeights]
  | cons z L ih =>
    obtain ⟨w,f⟩ := z
    cases w with
    | zero =>
      have hWeights (i : I) : inputWeights i ((.zero, f) :: L) = inputWeights i L := by
        simp [inputWeights, inputWeight, List.filterMap_cons]
      rw [show (∑ i, x i * (inputWeights i ((.zero, f) :: L)).sum y) =
        (∑ i, x i * (inputWeights i L).sum y) from Finset.sum_congr rfl fun i _ => by rw [hWeights]]
      simpa only [List.map_cons, List.sum_cons, LinearXorCircuit.readSignal, zero_mul, zero_add] using ih
    | input j =>
      have hTerm (i : I) :
          x i * (inputWeights i ((.input j,f) :: L)).sum y =
            (if i = j then x j * f y else 0) + x i * (inputWeights i L).sum y := by
        by_cases hi : i = j
        · subst i
          simp [inputWeights, inputWeight, mul_add]
        · have hj : j ≠ i := fun he => hi he.symm
          simp [inputWeights, inputWeight, hi, hj]
      simp only [hTerm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        List.map_cons, List.sum_cons, LinearXorCircuit.readSignal]
      rw [ih]
      rfl
    | gate k => exact Fin.elim0 k

/-- At the beginning of the primal netlist, combine the weights on each input.
Each input receiving at least one weight saves one gate against the raw term count. -/
theorem xorWeightedWires_inputs {I O V : Type*} [Fintype I] [DecidableEq I]
    (c : LinearXorCircuit I O 0) (S : Set ((V → ZMod 2) → ZMod 2))
    (hzero : 0 ∈ S) (L : List (XorWeightedWire I V 0)) (hL : ∀ z ∈ L, z.2 ∈ S) :
    ∃ (n : ℕ) (T : Set ((V → ZMod 2) → ZMod 2))
      (w : I → (V → ZMod 2) → ZMod 2) (active : Finset I),
      XorSignalSteps S n T ∧ (∀ i, w i ∈ T) ∧ (∀ i ∉ active, w i = 0) ∧
      n + active.card ≤ L.length ∧
      ∀ (x : I → ZMod 2) (y : V → ZMod 2),
        (∑ i, x i * w i y) = (L.map fun z => c.readSignal x z.1 * z.2 y).sum := by
  classical
  let cost (i : I) := (inputWeights i L).length - 1
  let active := Finset.univ.filter fun i : I => inputWeights i L ≠ []
  have hRun (K : Finset I) :
      ∃ T, XorSignalSteps S (∑ i ∈ K, cost i) T ∧
        ∀ i ∈ K, (inputWeights i L).sum ∈ T := by
    induction K using Finset.induction_on with
    | empty =>
      refine ⟨S, ?_, by simp⟩
      simp only [Finset.sum_empty]
      exact .none
    | @insert i K hi ih =>
      obtain ⟨T,hT,hK⟩ := ih
      cases he : inputWeights i L with
      | nil =>
        have hc : cost i = 0 := by simp [cost, he]
        refine ⟨T, by simpa [Finset.sum_insert hi, hc] using hT, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa [he] using hT.available hzero
        · exact hK j hj
      | cons f l =>
        obtain ⟨U,hU,hSig⟩ := xorSignal_sum_from_first T f l (fun g hg =>
          hT.available (inputWeights_mem i L S hL g (he.symm ▸ hg)))
        have hc : cost i = l.length := by simp [cost, he]
        refine ⟨U, by simpa [Finset.sum_insert hi, hc, add_comm] using hT.append hU, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa only [he] using hSig
        · exact hU.available (hK j hj)
  obtain ⟨T,hT,hAll⟩ := hRun Finset.univ
  refine ⟨_, T, fun i => (inputWeights i L).sum, active, hT, fun i => hAll i (Finset.mem_univ _),
    ?_, ?_, inputWeights_dot_sum c L⟩
  · intro i hi
    have he : inputWeights i L = [] := by simpa [active] using hi
    simp [he]
  · have hCard : active.card = ∑ i : I, if inputWeights i L ≠ [] then 1 else 0 := by
      dsimp only [active]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    calc
      _ = ∑ i : I, (cost i + if inputWeights i L ≠ [] then 1 else 0) := by
        rw [hCard, Finset.sum_add_distrib]
      _ = ∑ i : I, (inputWeights i L).length := by
        apply Finset.sum_congr rfl
        intro i _
        cases he : inputWeights i L <;> simp [cost, he]
      _ ≤ _ := inputWeights_total_length_le L

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

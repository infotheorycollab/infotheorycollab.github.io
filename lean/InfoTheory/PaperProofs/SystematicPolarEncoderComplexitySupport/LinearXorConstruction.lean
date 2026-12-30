import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.LinearXorCircuit
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Building a linear XOR circuit by adding one available pair of signals at a time. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

namespace LinearXorCircuit

def readSignal {ι ο : Type*} {n : ℕ} (c : LinearXorCircuit ι ο n) (x : ι → ZMod 2) :
    XorSignal ι n → ZMod 2
  | .zero => 0
  | .input i => x i
  | .gate k => c.gateValue x k.val k.isLt

def XorSignal.weaken {ι : Type*} {n k : ℕ} (h : n ≤ k) : XorSignal ι n → XorSignal ι k
  | .zero => .zero
  | .input i => .input i
  | .gate j => .gate (Fin.castLE h j)

/-- Add one final gate, with the same preceding gates. -/
def appendGate {ι ο : Type*} {n : ℕ} (c : LinearXorCircuit ι ο n) (a b : XorSignal ι n) :
    LinearXorCircuit ι (XorSignal ι (n + 1)) (n + 1) where
  sources k := if h : k.val < n then c.sources ⟨k.val,h⟩ else
    (show n = k.val by have hk := k.isLt; omega) ▸ (a,b)
  output := id

private theorem appendGate_gateValue_before {ι ο : Type*} {n : ℕ} (c : LinearXorCircuit ι ο n)
    (a b : XorSignal ι n) (x : ι → ZMod 2) (k : ℕ) (hk : k < n) :
    (c.appendGate a b).gateValue x k (Nat.lt_succ_of_lt hk) = c.gateValue x k hk := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [gateValue, gateValue]
    rcases hs : c.sources ⟨k, hk⟩ with ⟨u,v⟩
    simp only [appendGate, dite_eq_left hk, hs]
    have hread (s : XorSignal ι k) :
        (match s with
          | .zero => 0
          | .input i => x i
          | .gate j => (c.appendGate a b).gateValue x j.val (j.isLt.trans (Nat.lt_succ_of_lt hk))) =
        (match s with
          | .zero => 0
          | .input i => x i
          | .gate j => c.gateValue x j.val (j.isLt.trans hk)) := by
      cases s with
      | zero => rfl
      | input => rfl
      | gate j => exact ih j.val j.isLt (j.isLt.trans hk)
    exact congrArg₂ (· + ·) (hread u) (hread v)

theorem appendGate_readSignal_weaken {ι ο : Type*} {n : ℕ} (c : LinearXorCircuit ι ο n)
    (a b : XorSignal ι n) (x : ι → ZMod 2) (s : XorSignal ι n) :
    (c.appendGate a b).readSignal x (XorSignal.weaken (Nat.le_succ n) s) = c.readSignal x s := by
  cases s with
  | zero => rfl
  | input => rfl
  | gate j => exact appendGate_gateValue_before c a b x j.val j.isLt

theorem appendGate_readSignal_last {ι ο : Type*} {n : ℕ} (c : LinearXorCircuit ι ο n)
    (a b : XorSignal ι n) (x : ι → ZMod 2) :
    (c.appendGate a b).readSignal x (.gate (Fin.last n)) = c.readSignal x a + c.readSignal x b := by
  change (c.appendGate a b).gateValue x n (Nat.lt_succ_self n) = _
  rw [gateValue]
  simp only [appendGate, lt_irrefl, dite_false]
  have hread (s : XorSignal ι n) :
      (match s with
        | .zero => 0
        | .input i => x i
        | .gate j => (c.appendGate a b).gateValue x j.val (j.isLt.trans (Nat.lt_succ_self n))) =
      c.readSignal x s := by
    cases s with
    | zero => rfl
    | input => rfl
    | gate j => exact appendGate_gateValue_before c a b x j.val j.isLt
  exact congrArg₂ (· + ·) (hread a) (hread b)

/-- A final free wiring layer changes only the outputs of a fixed netlist. -/
def wireOutputs {ι ο ν : Type*} {n : ℕ} (c : LinearXorCircuit ι ο n) (outputs : ν → XorSignal ι n) :
    LinearXorCircuit ι ν n :=
  ⟨c.sources, outputs⟩

private theorem wireOutputs_gateValue {ι ο ν : Type*} {n : ℕ} (c : LinearXorCircuit ι ο n)
    (outputs : ν → XorSignal ι n) (x : ι → ZMod 2) (k : ℕ) (hk : k < n) :
    (c.wireOutputs outputs).gateValue x k hk = c.gateValue x k hk := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [gateValue, gateValue]
    simp only [wireOutputs]
    have hread (s : XorSignal ι k) :
        (match s with
          | .zero => 0
          | .input i => x i
          | .gate j => (c.wireOutputs outputs).gateValue x j.val (j.isLt.trans hk)) =
        (match s with
          | .zero => 0
          | .input i => x i
          | .gate j => c.gateValue x j.val (j.isLt.trans hk)) := by
      cases s with
      | zero => rfl
      | input => rfl
      | gate j => exact ih j.val j.isLt (j.isLt.trans hk)
    exact congrArg₂ (· + ·) (hread _) (hread _)

theorem wireOutputs_readSignal {ι ο ν : Type*} {n : ℕ} (c : LinearXorCircuit ι ο n)
    (outputs : ν → XorSignal ι n) (x : ι → ZMod 2) (s : XorSignal ι n) :
    (c.wireOutputs outputs).readSignal x s = c.readSignal x s := by
  cases s with
  | zero => rfl
  | input => rfl
  | gate k => exact wireOutputs_gateValue c outputs x k.val k.isLt

theorem wireOutputs_evaluate {ι ο ν : Type*} {n : ℕ} (c : LinearXorCircuit ι ο n)
    (outputs : ν → XorSignal ι n) (x : ι → ZMod 2) (j : ν) :
    (c.wireOutputs outputs).evaluate x j = c.readSignal x (outputs j) := by
  cases h : outputs j with
  | zero => simp [evaluate, wireOutputs, readSignal, h]
  | input i => simp [evaluate, wireOutputs, readSignal, h]
  | gate k =>
    simp only [evaluate, wireOutputs, h, readSignal]
    exact wireOutputs_gateValue c outputs x k.val k.isLt

end LinearXorCircuit

/-- An ordered sequence of XOR operations, from an initial set of signals. -/
inductive XorSignalSteps {ι : Type*} (start : Set ((ι → ZMod 2) → ZMod 2)) :
    ℕ → Set ((ι → ZMod 2) → ZMod 2) → Prop
  | none : XorSignalSteps start 0 start
  | add {n endSet f g} : XorSignalSteps start n endSet → f ∈ endSet → g ∈ endSet →
      XorSignalSteps start (n + 1) (insert (f + g) endSet)

/-- A circuit extension leaves previously available signals accessible. -/
theorem XorSignalSteps.available {I : Type*} {S T : Set ((I → ZMod 2) → ZMod 2)}
    {n : ℕ} (h : XorSignalSteps S n T) : S ⊆ T := by
  induction h with
  | none => exact Set.Subset.rfl
  | add _ _ _ ih => exact ih.trans (Set.subset_insert _ _)

/-- Concatenation adds the two gate counts. -/
theorem XorSignalSteps.append {I : Type*} {S T U : Set ((I → ZMod 2) → ZMod 2)}
    {n k : ℕ} (h : XorSignalSteps S n T) (h' : XorSignalSteps T k U) : XorSignalSteps S (n + k) U := by
  induction h' with
  | none => simpa using h
  | add _ hf hg ih => exact XorSignalSteps.add ih hf hg

/-- One independent XOR for each index realizes a whole layer. -/
theorem xorSignal_batch {I J : Type*} (S : Set ((I → ZMod 2) → ZMod 2))
    (indices : Finset J) (left right : J → (I → ZMod 2) → ZMod 2)
    (hl : ∀ j ∈ indices, left j ∈ S) (hr : ∀ j ∈ indices, right j ∈ S) :
    ∃ T, XorSignalSteps S indices.card T ∧ ∀ j ∈ indices, left j + right j ∈ T := by
  classical
  induction indices using Finset.induction_on with
  | empty => exact ⟨S, .none, by simp⟩
  | @insert j indices hj ih =>
    have hjl := hl j (Finset.mem_insert_self _ _)
    have hjr := hr j (Finset.mem_insert_self _ _)
    obtain ⟨T, hT, hsignal⟩ := ih
      (fun k hk => hl k (Finset.mem_insert_of_mem hk))
      (fun k hk => hr k (Finset.mem_insert_of_mem hk))
    refine ⟨insert (left j + right j) T, ?_, ?_⟩
    · simpa only [Finset.card_insert_of_notMem hj] using
        XorSignalSteps.add hT (hT.available hjl) (hT.available hjr)
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hsignal k hk)

/-- The freely available binary inputs, together with the zero signal. -/
def inputSignals (ι : Type*) : Set ((ι → ZMod 2) → ZMod 2) :=
  insert 0 (Set.range fun i x => x i)

/-- Every ordered construction starting from the free inputs is realizable
by a fan-in-two circuit of the construction's actual length. -/
theorem xorSignalSteps_realize {ι ο : Type*} {n : ℕ} {S : Set ((ι → ZMod 2) → ZMod 2)}
    (h : XorSignalSteps (inputSignals ι) n S) (f : (ι → ZMod 2) → ο → ZMod 2)
    (hf : ∀ j, (fun x => f x j) ∈ S) :
    ∃ c : LinearXorCircuit ι ο n, ∀ x, c.evaluate x = f x := by
  classical
  have hnet : ∃ c : LinearXorCircuit ι Unit n, ∀ s ∈ S, ∃ wire, ∀ x, c.readSignal x wire = s x := by
    clear hf f
    induction h with
    | none =>
      refine ⟨⟨fun k => Fin.elim0 k, fun _ => .zero⟩, ?_⟩
      rintro s (rfl | ⟨i, rfl⟩)
      · exact ⟨.zero, fun _ => rfl⟩
      · exact ⟨.input i, fun _ => rfl⟩
    | @add n S f g _ hf hg ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨a, ha⟩ := hc f hf
      obtain ⟨b, hb⟩ := hc g hg
      let d := c.appendGate a b
      refine ⟨d.wireOutputs (fun _ => .zero), ?_⟩
      intro s hs
      rcases hs with rfl | hs
      · refine ⟨.gate (Fin.last n), fun x => ?_⟩
        rw [LinearXorCircuit.wireOutputs_readSignal]
        exact (LinearXorCircuit.appendGate_readSignal_last c a b x).trans
          (congrArg₂ (· + ·) (ha x) (hb x))
      · obtain ⟨a', ha'⟩ := hc s hs
        refine ⟨LinearXorCircuit.XorSignal.weaken (Nat.le_succ n) a', fun x => ?_⟩
        rw [LinearXorCircuit.wireOutputs_readSignal]
        exact (LinearXorCircuit.appendGate_readSignal_weaken c a b x a').trans (ha' x)
  obtain ⟨c, hc⟩ := hnet
  choose outputs hout using fun j => hc (fun x => f x j) (hf j)
  refine ⟨c.wireOutputs outputs, fun x => funext fun j => ?_⟩
  rw [LinearXorCircuit.wireOutputs_evaluate, hout]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

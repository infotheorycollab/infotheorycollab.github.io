import Mathlib.Data.ZMod.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! Fan-in-two binary linear circuits with free fan-out and relabeling of wires. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- An input, the free zero signal, or the output of a preceding gate. -/
inductive XorSignal (ι : Type*) (gates : ℕ)
  | zero
  | input (i : ι)
  | gate (k : Fin gates)

namespace XorSignal

def reindex {ι ι' : Type*} {n : ℕ} (e : ι → ι') : XorSignal ι n → XorSignal ι' n
  | .zero => .zero
  | .input i => .input (e i)
  | .gate k => .gate k

end XorSignal

/-- Gates are ordered so that each pair of sources is available before the gate. -/
structure LinearXorCircuit (ι ο : Type*) (n : ℕ) where
  sources (k : Fin n) : XorSignal ι k.val × XorSignal ι k.val
  output (j : ο) : XorSignal ι n

namespace LinearXorCircuit

def gateValue {ι ο : Type*} {n : ℕ} (c : LinearXorCircuit ι ο n) (x : ι → ZMod 2)
    (k : ℕ) (hk : k < n) : ZMod 2 :=
  let sources := c.sources ⟨k, hk⟩
  let value : XorSignal ι k → ZMod 2
    | .zero => 0
    | .input i => x i
    | .gate j => gateValue c x j.val (j.isLt.trans hk)
  value sources.1 + value sources.2
termination_by k

def evaluate {ι ο : Type*} {n : ℕ} (c : LinearXorCircuit ι ο n) (x : ι → ZMod 2)
    (j : ο) : ZMod 2 :=
  match c.output j with
  | .zero => 0
  | .input i => x i
  | .gate k => c.gateValue x k.val k.isLt

/-- Input and output wires can be relabeled without introducing gates. -/
def reindex {ι ι' ο ο' : Type*} {n : ℕ} (c : LinearXorCircuit ι ο n)
    (eIn : ι' ≃ ι) (eOut : ο' ≃ ο) : LinearXorCircuit ι' ο' n where
  sources k := ((c.sources k).1.reindex eIn.symm, (c.sources k).2.reindex eIn.symm)
  output j := (c.output (eOut j)).reindex eIn.symm

private theorem gateValue_reindex {ι ι' ο ο' : Type*} {n : ℕ} (c : LinearXorCircuit ι ο n)
    (eIn : ι' ≃ ι) (eOut : ο' ≃ ο) (x : ι' → ZMod 2) (k : ℕ) (hk : k < n) :
    (c.reindex eIn eOut).gateValue x k hk = c.gateValue (x ∘ eIn.symm) k hk := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [gateValue, gateValue]
    rcases hsrc : c.sources ⟨k, hk⟩ with ⟨a,b⟩
    simp only [reindex, hsrc]
    have hread (s : XorSignal ι k) :
        (match s.reindex eIn.symm with
          | .zero => 0
          | .input i => x i
          | .gate j => (c.reindex eIn eOut).gateValue x j.val (j.isLt.trans hk)) =
        (match s with
          | .zero => 0
          | .input i => (x ∘ eIn.symm) i
          | .gate j => c.gateValue (x ∘ eIn.symm) j.val (j.isLt.trans hk)) := by
      cases s with
      | zero => rfl
      | input => rfl
      | gate j => exact ih j.val j.isLt (j.isLt.trans hk)
    exact congrArg₂ (· + ·) (hread a) (hread b)

theorem evaluate_reindex {ι ι' ο ο' : Type*} {n : ℕ} (c : LinearXorCircuit ι ο n)
    (eIn : ι' ≃ ι) (eOut : ο' ≃ ο) (x : ι' → ZMod 2) (j : ο') :
    (c.reindex eIn eOut).evaluate x j = c.evaluate (x ∘ eIn.symm) (eOut j) := by
  unfold evaluate
  simp only [reindex]
  cases h : c.output (eOut j) with
  | zero => rfl
  | input => rfl
  | gate k => exact gateValue_reindex c eIn eOut x k.val k.isLt

end LinearXorCircuit

/-- Minimum gate count over circuits that realize the given binary map. -/
noncomputable def xorGateComplexity {ι ο : Type*} (f : (ι → ZMod 2) → ο → ZMod 2) : ℕ :=
  sInf {n | ∃ c : LinearXorCircuit ι ο n, ∀ x, c.evaluate x = f x}

/-- Permuting inputs and outputs preserves the exact minimum XOR count. -/
theorem xorGateComplexity_reindex {ι ι' ο ο' : Type*} (f : (ι → ZMod 2) → ο → ZMod 2)
    (eIn : ι' ≃ ι) (eOut : ο' ≃ ο) :
    xorGateComplexity (fun x j => f (x ∘ eIn.symm) (eOut j)) = xorGateComplexity f := by
  unfold xorGateComplexity
  congr 1
  ext n
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c.reindex eIn.symm eOut.symm, fun x => ?_⟩
    funext j
    rw [LinearXorCircuit.evaluate_reindex]
    rw [hc]
    simp [Function.comp_def]
  · rintro ⟨c, hc⟩
    refine ⟨c.reindex eIn eOut, fun x => ?_⟩
    funext j
    rw [LinearXorCircuit.evaluate_reindex, hc]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

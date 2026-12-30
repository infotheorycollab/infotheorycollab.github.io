import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.LinearXorConstruction
import Mathlib.Tactic.Ring

/-! Separate the last gate of an ordered XOR netlist before transposing it. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

namespace LinearXorCircuit

/-- Keep the preceding gates and omit the old output wiring. -/
def withoutLast {I O : Type*} {n : ℕ} (c : LinearXorCircuit I O (n + 1)) :
    LinearXorCircuit I O n :=
  ⟨fun i => c.sources i.castSucc, fun _ => .zero⟩

private theorem withoutLast_gateValue {I O : Type*} {n : ℕ} (c : LinearXorCircuit I O (n + 1))
    (x : I → ZMod 2) (i : ℕ) (hi : i < n) :
    c.withoutLast.gateValue x i hi = c.gateValue x i (Nat.lt_succ_of_lt hi) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [gateValue, gateValue]
    rcases h : c.sources ⟨i, Nat.lt_succ_of_lt hi⟩ with ⟨a,b⟩
    simp only [withoutLast, Fin.castSucc_mk, h]
    have hRead (s : XorSignal I i) :
        (match s with
          | .zero => 0
          | .input j => x j
          | .gate j => c.withoutLast.gateValue x j.val (j.isLt.trans hi)) =
        (match s with
          | .zero => 0
          | .input j => x j
          | .gate j => c.gateValue x j.val (j.isLt.trans (Nat.lt_succ_of_lt hi))) := by
      cases s with
      | zero => rfl
      | input => rfl
      | gate j => exact ih j.val j.isLt (j.isLt.trans hi)
    exact congrArg₂ (· + ·) (hRead a) (hRead b)

theorem withoutLast_readSignal {I O : Type*} {n : ℕ} (c : LinearXorCircuit I O (n + 1))
    (x : I → ZMod 2) (w : XorSignal I n) :
    c.readSignal x (XorSignal.weaken (Nat.le_succ n) w) = c.withoutLast.readSignal x w := by
  cases w with
  | zero => rfl
  | input => rfl
  | gate j => exact (c.withoutLast_gateValue x j.val j.isLt).symm

theorem last_readSignal {I O : Type*} {n : ℕ} (c : LinearXorCircuit I O (n + 1))
    (x : I → ZMod 2) :
    c.readSignal x (.gate (Fin.last n)) =
      c.withoutLast.readSignal x (c.sources (Fin.last n)).1 +
      c.withoutLast.readSignal x (c.sources (Fin.last n)).2 := by
  change c.gateValue x n (Nat.lt_succ_self n) = _
  rw [gateValue]
  have hRead (s : XorSignal I n) :
      (match s with
        | .zero => 0
        | .input i => x i
        | .gate j => c.gateValue x j.val (j.isLt.trans (Nat.lt_succ_self n))) =
        c.withoutLast.readSignal x s := by
    cases s with
    | zero => rfl
    | input => rfl
    | gate j => exact (c.withoutLast_gateValue x j.val j.isLt).symm
  exact congrArg₂ (· + ·) (hRead _) (hRead _)

end LinearXorCircuit

/-- In the transposed calculation, weights are signals on the original output wires. -/
abbrev XorWeightedWire (I V : Type*) (n : ℕ) := XorSignal I n × ((V → ZMod 2) → ZMod 2)

/-- Separate the terms attached to the last gate from those attached to earlier wires.
The total number of terms is unchanged, and the weighted evaluation splits exactly. -/
theorem xorWeightedWires_splitLast {I O V : Type*} {n : ℕ} (c : LinearXorCircuit I O (n + 1))
    (S : Set ((V → ZMod 2) → ZMod 2)) (L : List (XorWeightedWire I V (n + 1)))
    (hL : ∀ z ∈ L, z.2 ∈ S) :
    ∃ last : List ((V → ZMod 2) → ZMod 2), ∃ prev : List (XorWeightedWire I V n),
      (∀ f ∈ last, f ∈ S) ∧ (∀ z ∈ prev, z.2 ∈ S) ∧ last.length + prev.length = L.length ∧
      ∀ (x : I → ZMod 2) (y : V → ZMod 2),
        (L.map fun z => c.readSignal x z.1 * z.2 y).sum =
          c.readSignal x (.gate (Fin.last n)) * (last.map fun f => f y).sum +
            (prev.map fun z => c.withoutLast.readSignal x z.1 * z.2 y).sum := by
  induction L with
  | nil => exact ⟨[], [], by simp, by simp, rfl, fun _ _ => by simp⟩
  | cons z L ih =>
    obtain ⟨a,f⟩ := z
    have hf : f ∈ S := hL (a,f) (List.mem_cons_self)
    obtain ⟨last,prev,hLast,hPrev,hLength,hSum⟩ := ih
      (fun z hz => hL z (List.mem_cons_of_mem _ hz))
    have addPrev (w : XorSignal I n) (hw : LinearXorCircuit.XorSignal.weaken (Nat.le_succ n) w = a) :
        ∃ last' : List ((V → ZMod 2) → ZMod 2), ∃ prev' : List (XorWeightedWire I V n),
          (∀ g ∈ last', g ∈ S) ∧ (∀ z ∈ prev', z.2 ∈ S) ∧
          last'.length + prev'.length = ((a,f) :: L).length ∧
          ∀ (x : I → ZMod 2) (y : V → ZMod 2),
            (((a,f) :: L).map fun z => c.readSignal x z.1 * z.2 y).sum =
              c.readSignal x (.gate (Fin.last n)) * (last'.map fun g => g y).sum +
                (prev'.map fun z => c.withoutLast.readSignal x z.1 * z.2 y).sum := by
      refine ⟨last, (w,f) :: prev, hLast, ?_, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hf
        · exact hPrev z hz
      · simp only [List.length_cons]
        omega
      · intro x y
        simp only [List.map_cons, List.sum_cons]
        rw [← hw, c.withoutLast_readSignal, hSum]
        ring
    cases a with
    | zero => exact addPrev .zero rfl
    | input i => exact addPrev (.input i) rfl
    | gate i =>
      by_cases hi : i.val < n
      · apply addPrev (.gate ⟨i.val,hi⟩)
        congr 1
      · have hi' : i = Fin.last n := by
          apply Fin.ext
          change i.val = n
          have hit := i.isLt
          omega
        subst i
        refine ⟨f :: last, prev, ?_, hPrev, ?_, ?_⟩
        · intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact hf
          · exact hLast g hg
        · simp only [List.length_cons]
          omega
        · intro x y
          simp only [List.map_cons, List.sum_cons]
          rw [hSum]
          ring

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

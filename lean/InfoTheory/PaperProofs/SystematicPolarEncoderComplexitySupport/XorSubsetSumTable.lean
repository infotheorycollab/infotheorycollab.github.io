import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.LinearXorConstruction
import Mathlib.Algebra.BigOperators.Fin

/-! Shared subset sums for binary linear circuits. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The signal obtained by summing the wires selected by a binary word. -/
def xorSubsetSum {I : Type*} {m : ℕ}
    (f : Fin m → (I → ZMod 2) → ZMod 2) (selected : Fin m → Bool) : (I → ZMod 2) → ZMod 2 :=
  ∑ i, if selected i then f i else 0

/-- All subset sums of a block of size `m` can be made available with at
most one new XOR per nonempty subset, retaining the existing wires. -/
theorem xorSubsetSum_table {I : Type*} {m : ℕ} (S : Set ((I → ZMod 2) → ZMod 2))
    (hzero : 0 ∈ S) (f : Fin m → (I → ZMod 2) → ZMod 2) (hf : ∀ i, f i ∈ S) :
    ∃ T, XorSignalSteps S (2 ^ m - 1) T ∧ ∀ w, xorSubsetSum f w ∈ T := by
  classical
  induction m with
  | zero => exact ⟨S, XorSignalSteps.none, fun _ => by simpa [xorSubsetSum] using hzero⟩
  | succ m ih =>
    let tail (i : Fin m) := f i.succ
    obtain ⟨T, hT, htail⟩ := ih tail (fun i => hf i.succ)
    obtain ⟨U, hU, hu⟩ := xorSignal_batch T (Finset.univ : Finset (Fin m → Bool))
      (fun _ => f 0) (xorSubsetSum tail) (fun _ _ => hT.available (hf 0)) (fun w _ => htail w)
    have hcard : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by simp [Fintype.card_fun]
    have hcost : 2 ^ m - 1 + (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ (m + 1) - 1 := by
      rw [hcard, pow_succ]
      have hp : 0 < (2 : ℕ) ^ m := Nat.two_pow_pos m
      omega
    refine ⟨U, hcost ▸ hT.append hU, ?_⟩
    intro w
    unfold xorSubsetSum
    rw [Fin.sum_univ_succ]
    cases hw : w 0
    · simpa only [hw, Bool.false_eq_true, ite_false, zero_add, xorSubsetSum, tail] using
        hU.available (htail (fun i => w i.succ))
    · simpa only [hw, ite_true, xorSubsetSum, tail] using hu (fun i => w i.succ) (Finset.mem_univ _)

/-- Summing a list of available signals costs at most one gate per summand. -/
theorem xorSignal_sum {I : Type*} (S : Set ((I → ZMod 2) → ZMod 2)) (hzero : 0 ∈ S)
    (terms : List ((I → ZMod 2) → ZMod 2)) (h : ∀ s ∈ terms, s ∈ S) :
    ∃ T, XorSignalSteps S terms.length T ∧ terms.sum ∈ T := by
  induction terms with
  | nil => exact ⟨S, .none, hzero⟩
  | cons x l ih =>
    obtain ⟨T, hT, hl⟩ := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hx := hT.available (h x (List.mem_cons_self ..))
    exact ⟨insert (x + l.sum) T, .add hT hx hl, Set.mem_insert _ _⟩

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

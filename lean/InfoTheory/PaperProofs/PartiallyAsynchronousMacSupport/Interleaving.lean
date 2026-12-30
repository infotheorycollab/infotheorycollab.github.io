import InfoTheory.Solutions.PartiallyAsynchronousMacSupport.Interleaving

/-!
# Lemma 1: Row-Major Interleaving Reduction

Re-exports the kernel-verified row-major interleaving reduction from
`InfoTheory.Solutions.PartiallyAsynchronousMacSupport.Interleaving` and adds
`currentColumn_bijective` for exact statement parity with Lemma 1 in `main.tex`.
-/

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

open InfoTheory.Problems.PartiallyAsynchronousMac (shiftedSym)
open InfoTheory.Solutions.PartiallyAsynchronousMac

export InfoTheory.Solutions.PartiallyAsynchronousMac
  (interleaveWord interleaveWord_at columnDelay currentColumn
   columnDelay_balance columnDelay_le_iff currentColumn_injective
   shiftedSym_interleave)

/-- Part 1 of Lemma 1: `c ↦ h(D, c)` is a bijection on `Fin B`. -/
theorem currentColumn_bijective {B : ℕ} (D : ℕ) :
    Function.Bijective (currentColumn (B := B) D) :=
  Finite.injective_iff_bijective.mp (currentColumn_injective D)

/-- Lemma 1, Part 1 bundled: balance identity, bijectivity of `c ↦ h(D, c)`,
    and delay trimming equivalence `e(D, c) ≤ d_m ↔ D ≤ d_m * B + c`. -/
theorem lemma1_interleaving_part1 {B D d_m : ℕ} (c : Fin B) :
    D + (currentColumn D c).val = columnDelay D c * B + c.val ∧
    Function.Bijective (currentColumn (B := B) D) ∧
    (columnDelay D c ≤ d_m ↔ D ≤ d_m * B + c.val) :=
  ⟨columnDelay_balance D c, currentColumn_bijective D, columnDelay_le_iff c⟩

/-- Lemma 1, Part 2: exact short-window symbol reduction on every retained column. -/
theorem lemma1_interleaving_part2 {X : Type*} {m d_m B r D_max D M : ℕ}
    (hd : d_m < m) (hD_max : D_max < m * B + r) (hD : D ≤ D_max)
    (hwindow : d_m * B ≤ D_max) (pad : X) (words : Fin M → Fin B → Fin m → X)
    (prev curr next : Fin M) (c : Fin B) (htrim : D ≤ d_m * B + c.val)
    (hleft : r ≤ (currentColumn D c).val) (hright : (currentColumn D c).val + r < B)
    (j : Fin (m + d_m)) :
    shiftedSym hD_max (fun msg => interleaveWord pad (words msg)) prev curr next D hD
        ⟨j.val * B + c.val, by
          have hj : j.val * B + c.val < (m + d_m) * B := by
            have h := Nat.mul_le_mul_right B (Nat.succ_le_of_lt j.isLt)
            rw [Nat.succ_mul] at h
            have := c.isLt
            omega
          rw [Nat.add_mul] at hj
          omega⟩ =
      shiftedSym (M := 3) hd
        (fun label =>
          if label = 0 then words prev ⟨(currentColumn D c).val + r, hright⟩
          else if label = 1 then words curr (currentColumn D c)
          else words next ⟨(currentColumn D c).val - r, by
            have := (currentColumn D c).isLt
            omega⟩)
        0 1 2 (columnDelay D c) ((columnDelay_le_iff c).2 htrim) j :=
  shiftedSym_interleave hd hD_max hD hwindow pad words prev curr next c htrim hleft hright j

end InfoTheory.PaperProofs.PartiallyAsynchronousMac

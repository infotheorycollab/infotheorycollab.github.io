import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ReserveAtoms
import Mathlib.Data.Nat.Log

/-! Allocation of short, pairwise disjoint subprefixes in the valuation reserve. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open CssStabilizerGvBarriers Filter

/-- A fixed outer cylinder contains enough distinct length-`clog 2 m`
subprefixes for all indices strictly below (m). -/
theorem valuationSubprefixes {m t : ℕ} (a : BitVector t) :
    ∃ e : Fin m ↪ BitVector (t+Nat.clog 2 m),
      ∀ i j, e i (Fin.castAdd (Nat.clog 2 m) j) = a j := by
  let ℓ := Nat.clog 2 m
  have hcard : Fintype.card (Fin m) ≤ Fintype.card (BitVector ℓ) := by
    simpa [BitVector,ZMod.card] using Nat.le_pow_clog (by decide : 1 < 2) m
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le hcard
  let e : Fin m ↪ BitVector (t+ℓ) :=
    ⟨fun i => Fin.append a (p i), fun {i j} h => p.injective (by
      funext k
      have hk := congrFun h (Fin.natAdd t k)
      simpa only [Fin.append_right] using hk)⟩
  exact ⟨e, fun i j => Fin.append_left a (p i) j⟩

private theorem linear_le_two_pow (q : ℕ) (hq : 12 ≤ q) :
    200*(q+1) ≤ 2^q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hq
  induction k with
  | zero => norm_num
  | succ k ih =>
      change 200*(12+(k+1)+1) ≤ 2^(12+(k+1))
      rw [show 12+(k+1) = 12+k+1 by omega,pow_succ]
      omega

/-- With fixed outer prefix, all valuation subprefixes eventually cost
at most one hundredth of the full evaluation dimension. -/
theorem valuationSubprefixes_eventually_budget (t : ℕ) :
    ∀ᶠ m : ℕ in atTop, 100*(t+Nat.clog 2 m) ≤ m := by
  filter_upwards [eventually_ge_atTop (200*(max t 12))] with m hm
  let q := m/200
  have hq : max t 12 ≤ q := by dsimp [q]; omega
  have hq₀ : 12 ≤ q := (le_max_right _ _).trans hq
  have ht : t ≤ q := (le_max_left _ _).trans hq
  have hmQ : m ≤ 200*(q+1) := by dsimp [q]; omega
  have hlog := Nat.clog_le_of_le_pow (hmQ.trans (linear_le_two_pow q hq₀))
  have hmul : 200*q ≤ m := by dsimp [q]; omega
  omega

open Lean in
run_cmd do
  for name in #[``valuationSubprefixes, ``valuationSubprefixes_eventually_budget] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus

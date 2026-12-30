import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-! Integer block sizes for the three-monomial valuation corrections. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

/-- After fixing L coordinates and leaving j-2 coordinates unused, split
the rest into three nearly equal groups. The lower bound on the order
and upper bound on the prefix length suffice uniformly for every j. -/
theorem valuation_block_sizes {m r L j : ℕ}
    (hm : 100 ≤ m) (hr : 49*m ≤ 100*r) (hL : 100*L ≤ m)
    (hj₀ : 2 ≤ j) (hj₁ : j < m-r) :
    ∃ u v w : ℕ,
      L+(u+(v+(w+(j-2)))) = m ∧
      m ≤ 7*u ∧ u ≤ v ∧ v ≤ w ∧ w ≤ u+1 ∧ 3 ≤ u ∧ L+w ≤ r := by
  let a := m-L-(j-2)
  let u := a/3
  let v := (a+1)/3
  let w := (a+2)/3
  have hsum : u+v+w = a := by dsimp [u,v,w]; omega
  have haLow : r-L+3 ≤ a := by dsimp [a]; omega
  have haHigh : a ≤ m := by dsimp [a]; omega
  have hrl : 48*m ≤ 100*(r-L) := by omega
  have hu : a ≤ 3*u+2 := by dsimp [u]; omega
  have hw : 3*w ≤ a+2 := by dsimp [w]; omega
  refine ⟨u,v,w,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp [a] at hsum
    omega
  · omega
  · dsimp [u,v]
    omega
  · dsimp [v,w]
    omega
  · dsimp [u,w]
    omega
  · omega
  · omega

open Lean in
run_cmd do
  for ax in ← collectAxioms ``valuation_block_sizes do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus

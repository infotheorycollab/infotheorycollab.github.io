import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Reset
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
variable {n : ℕ} {D : System n} {h : Finset (Fin n) → ℝ}

/-- Any source with only local demands can carry an arbitrary amount of
independent randomness while all other variables are constant. -/
theorem uncapped_unbounded {j : Fin n} (hj : j ∈ D.src) (hn : ¬ D.nonlocal j)
    (B : ℝ) : ∃ x ∈ D.yyz, x ∈ D.outer ∧ D.positiveRank x 0 ∧ B < x {j} := by
  let a := |B| + 1
  have ha : 0 ≤ a := by unfold a; positivity
  have hx := D.yyz_cone.scale ha (bit_yyz hj)
  refine ⟨_,hx,D.yyz_subset_outer hx,⟨?_,le_rfl,?_,?_⟩,?_⟩
  · intro p hp
    by_cases h : j ∈ p.2
    · simp [bit,h]
    have he : j ≠ p.1 := fun e => hn ⟨p,hp,e.symm,h⟩
    simp [bit,h,he]
  · intro i _
    simp only [Pi.smul_apply,smul_eq_mul,bit]
    split <;> simp [ha]
  · intro i hi
    have he : j ≠ i := by rintro rfl; exact mem_compl.mp hi hj
    simp [bit,he]
  · simpa [bit,a] using (lt_of_le_of_lt (le_abs_self B) (lt_add_one |B|))

open Lean in
run_cmd do
  for n in #[``uncapped_unbounded] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end

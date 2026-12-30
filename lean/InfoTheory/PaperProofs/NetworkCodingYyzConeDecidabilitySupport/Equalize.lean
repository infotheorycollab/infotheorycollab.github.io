import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Reset
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
variable {n : ℕ} {D : System n} {h : Finset (Fin n) → ℝ}

variable {r : ℝ}

lemma equalize_one (hh : h ∈ D.outer) (hf : D.positiveRank h r) {j : Fin n}
    (hj : j ∈ D.src) :
    ∃ g ∈ D.outer, D.positiveRank g r ∧ g {j} = r ∧
      ∀ i ∈ D.src, i ≠ j → g {i} = h {i} := by
  obtain ⟨hd,hr,hs,he⟩ := hf
  rcases (hs j hj).eq_or_lt with heq|hlt
  · exact ⟨h,hh,⟨hd,hr,hs,he⟩,heq.symm,fun _ _ _ => rfl⟩
  let a := r / h {j}
  have hp := hr.trans_lt hlt
  have ha : 0 ≤ a := div_nonneg hr hp.le
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ((div_le_one hp).mpr hlt.le)
  let g := a • h + (1-a) • contract j h
  have hg : g ∈ D.outer := D.outer_cone.add (D.outer_cone.scale ha hh)
    (D.outer_cone.scale hb (contract_outer hj hh))
  have eq (A) : g A = a * h A + (1-a) * contract j h A := rfl
  have hj' : g {j} = r := by
    rw [eq,contract_apply]
    simp [a,div_mul_cancel₀ _ hp.ne']
  have hi (i) (his : i ∈ D.src) (hne : i ≠ j) : g {i} = h {i} := by
    rw [eq,contract_src (D.outer_poly hh) hh.2.1 hj his hne]
    ring
  refine ⟨g,hg,⟨?_,hr,?_,?_⟩,hj',hi⟩
  · intro p hq
    rw [eq,eq,contract_preserves (D.outer_poly hh) j (hd p hq),hd p hq]
  · intro i his
    by_cases hij : i = j
    · exact (hij ▸ hj' : g {i} = r).ge
    exact (hs i his).trans_eq (hi i his hij).symm
  · intro e hes
    rw [eq]
    have hle := mul_le_mul_of_nonneg_left (contract_mono (D.outer_poly hh) j {e}) hb
    linarith only [hle,he e hes]

theorem equalize (hh : h ∈ D.outer) (hf : D.positiveRank h r) :
    ∃ g ∈ D.outer, D.positiveRank g r ∧ ∀ i ∈ D.src, g {i} = r := by
  suffices hs : ∀ s ⊆ D.src, ∃ g ∈ D.outer, D.positiveRank g r ∧
      ∀ i ∈ s, g {i} = r from hs D.src (Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨h,hh,hf,by simp⟩
  | @insert j s hj ih =>
    intro hs
    obtain ⟨hj',hs'⟩ := insert_subset_iff.mp hs
    obtain ⟨x,hx,hx',he⟩ := ih hs'
    obtain ⟨g,hg,hg',h1,h2⟩ := equalize_one hx hx' hj'
    refine ⟨g,hg,hg',?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|his
    · exact h1
    exact (h2 i (hs' his) (by rintro rfl; exact hj his)).trans (he i his)

open Lean in
run_cmd do
  for n in #[``equalize_one, ``equalize] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end

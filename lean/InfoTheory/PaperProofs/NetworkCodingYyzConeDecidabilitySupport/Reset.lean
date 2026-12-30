import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.SharedBits
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Mixture
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Compact
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
variable {n : ℕ} {D : System n} {h : Finset (Fin n) → ℝ}

def bit (j : Fin n) : Space n := fun A => if j ∈ A then 1 else 0

lemma bit_yyz {j : Fin n} (hj : j ∈ D.src) : bit j ∈ D.yyz := by
  have hr : bit j = bitRay {j} := by
    funext A
    simp [bit,bitRay,Finset.Nonempty]
  refine subset_generated _ ⟨by rw [hr];exact r_mem_entropic _,?_,?_⟩
  · unfold System.independent
    simp [bit,hj,sum_ite_eq]
  · intro e he
    have hne : j ≠ e := by rintro rfl;exact mem_compl.mp he hj
    simp [bit,hne]

def reset (j : Fin n) (t : ℝ) (x : Space n) := contract j x + t • bit j

lemma reset_row (j : Fin n) (t : ℝ) (x : Space n) (A : Finset (Fin n)) :
    reset j t x A = x (insert j A) - x {j} + if j ∈ A then t else 0 := by
  simp [reset,contract_apply,bit,mul_ite]

lemma reset_single {j : Fin n} (hj : j ∈ D.src) (t : ℝ) (hx : h ∈ D.outer)
    {i : Fin n} (hi : i ∈ D.src) :
    reset j t h {i} = if i = j then t else h {i} := by
  by_cases he : i = j
  · subst i
    simp [reset_row]
  · simp [reset,contract_src (D.outer_poly hx) hx.2.1 hj hi he,bit,he,Ne.symm he]

lemma reset_edge {j : Fin n} (hj : j ∈ D.src) (t : ℝ) (hx : h ∈ D.outer)
    {i : Fin n} (hi : i ∈ D.edges) : reset j t h {i} ≤ h {i} := by
  have hne : j ≠ i := by rintro rfl;exact mem_compl.mp hi hj
  simpa [reset,bit,hne] using contract_mono (D.outer_poly hx) j {i}

lemma reset_decodes {j : Fin n} (hn : ¬D.nonlocal j) (t : ℝ) (hx : h ∈ D.outer)
    (hd : D.decoded h) : D.decoded (reset j t h) := by
  intro p hp
  have he : j ∈ insert p.1 p.2 ↔ j ∈ p.2 := by
    rw [mem_insert]
    apply or_iff_right_of_imp
    intro he
    by_contra hn'
    exact hn ⟨p,hp,he.symm,hn'⟩
  simp only [reset,Pi.add_apply,Pi.smul_apply,bit,he,
    contract_preserves (D.outer_poly hx) j (hd p hp)]

def Stable (D : System n) (K : Set (Space n)) :=
  ∀ j ∈ D.src, ∀ t : ℝ, 0 ≤ t → ∀ x ∈ K, reset j t x ∈ K

lemma stable_yyz (D : System n) : Stable D D.yyz :=
  fun _ hj _ ht _ hx => D.yyz_cone.add (contract_yyz hj hx)
    (D.yyz_cone.scale ht (bit_yyz hj))

lemma stable_outer (D : System n) : Stable D D.outer :=
  fun _ hj _ ht _ hx => D.outer_cone.add (contract_outer hj hx)
    (D.outer_cone.scale ht (D.yyz_subset_outer (bit_yyz hj)))

open Lean in
run_cmd do
  for n in #[``bit, ``bit_yyz, ``reset, ``reset_row, ``reset_single, ``reset_edge, ``reset_decodes, ``Stable, ``stable_yyz, ``stable_outer] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end

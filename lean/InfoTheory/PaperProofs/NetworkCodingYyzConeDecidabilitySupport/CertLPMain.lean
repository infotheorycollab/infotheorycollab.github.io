import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertLPSignals
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertLPMask
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertLP
open Finset
open scoped Classical
variable {Z W : Type} [DecidableEq Z] [DecidableEq W]

open Gadget
variable {n : ℕ} [NeZero n]

/-- A unit-rate weighted solution, before free expansion of integer weights. -/
theorem weighted (g : Finset (Fin n) → ℝ) (hg : Poly g) :
    ∃ u : Finset (Label n) → ℝ, Poly u ∧ (∀ z, u {z} = weight g z) ∧
      u (univ.image src) = (∑ A : Part n, g A.val) ∧
      (∀ x, u (insert (sig x) (inputs x)) = u (inputs x)) ∧
      ∀ p, u (insert (src (target p)) (side p)) = u (side p) :=
  ⟨rank g,rank_poly hg,single hg,independent hg,
    fun x => gets_single.mp (local_map hg x),fun p => gets_single.mp (decode hg p)⟩

lemma every_request {g : Finset (Fin n) → ℝ} (hg : Poly g) {z : Label n}
    {A : Finset (Label n)} (h : want z A) : Gets (rank g) A {z} := by
  cases h with
  | all x => exact all_get hg _
  | localMap x => exact local_map hg x
  | request p => exact decode hg p

lemma full_mass {g : Finset (Fin n) → ℝ} (hg : Poly g) :
    mass (weight g) univ = total g + rank g univ := by
  have hu := all_get hg univ
  unfold Gets at hu
  rw [union_eq_right.mpr (subset_univ _),independent hg] at hu
  rw [hu]
  simp [mass,weight,Fintype.sum_sum_type,total,add_comm]

/-- All source and signal labels now index independent messages.
Broadcasting the masked signals permits every required recovery at a
cost equal to the total signal weight. -/
theorem masked (g : Finset (Fin n) → ℝ) (hg : Poly g) :
    ∃ u : Finset (Label n ⊕ Unit) → ℝ, Poly u ∧
      (∀ A : Finset (Label n), u (A.image Sum.inl) = ∑ z ∈ A, weight g z) ∧
      u {Sum.inr ()} = total g ∧
      u univ = (∑ z, weight g z) ∧
      ∀ z A, want z A →
        u (insert (Sum.inl z) (insert (Sum.inr ()) (A.image Sum.inl))) =
          u (insert (Sum.inr ()) (A.image Sum.inl)) := by
  have h := rank_poly hg
  refine ⟨mask (rank g) (weight g) (total g),
    mask_poly h (fun z => (single hg z).le) (full_mass hg),
    mask_message _ _ _,?_,?_,fun z A hz => mask_recover _ _ (every_request hg hz)⟩
  · simpa [h.empty_eq_zero] using mask_broadcast (rank g) (weight g) (total g) ∅
  have e : (univ : Finset (Label n ⊕ Unit)).toLeft = univ := by ext; simp
  simp only [mask,mem_univ,↓reduceIte,e]
  exact (full_mass hg).symm

open Lean in
run_cmd do
  for n in #[``weighted, ``every_request, ``full_mass, ``masked] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertLP
end

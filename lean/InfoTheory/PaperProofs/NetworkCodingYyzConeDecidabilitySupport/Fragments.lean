import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertLPBase
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Expansion
variable {Z : Type} [DecidableEq Z] (w : Z → ℕ)

abbrev Atom := Σ z, Fin (w z)
def row (z : Z) : Finset (Atom w) :=
  univ.image (fun k : Fin (w z) => (⟨z,k⟩ : Atom w))
def rows (A : Finset Z) := A.biUnion (row w)

@[simp] lemma mem_row (x : Atom w) (z : Z) : x ∈ row w z ↔ x.1 = z := by
  rcases x with ⟨i,k⟩
  constructor
  · intro hx
    obtain ⟨l,_,he⟩ := mem_image.mp hx
    exact (congrArg Sigma.fst he).symm
  · intro he
    change i = z at he
    subst z
    exact mem_image_of_mem _ (mem_univ k)

@[simp] lemma mem_rows (x : Atom w) (A : Finset Z) : x ∈ rows w A ↔ x.1 ∈ A := by
  simp [rows,mem_biUnion]

@[simp] lemma card_row (z : Z) : (row w z).card = w z := by
  unfold row
  rw [card_image_of_injective,card_univ,Fintype.card_fin]
  intro i j he
  exact eq_of_heq (Sigma.mk.inj he).2

lemma card_rows (A : Finset Z) : (rows w A).card = ∑ z ∈ A, w z := by
  unfold rows
  rw [card_biUnion]
  · simp
  · intro i _ j _ hij
    exact disjoint_left.mpr fun x hx hy =>
      hij (((mem_row w x i).mp hx).symm.trans ((mem_row w x j).mp hy))

lemma image_rows (hw : ∀ z, 0 < w z) (A : Finset Z) :
    (rows w A).image Sigma.fst = A := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (mem_rows ..).mp hx
  · intro hz
    exact mem_image.mpr ⟨⟨z,0,hw z⟩,(mem_rows ..).mpr hz,rfl⟩

variable (u : Finset Z → ℝ)
def collapsed (T : Finset (Atom w)) := u (T.image Sigma.fst)
def rank := CertLP.cap (collapsed w u) (fun _ => 1)

lemma collapsed_poly (hu : Poly u) : Poly (collapsed w u) := by
  have he : collapsed w u = fun T : Finset (Atom w) =>
      u (T.biUnion (fun x => {x.1})) := by
    funext T
    unfold collapsed
    apply congrArg u
    ext
    simp [mem_biUnion,eq_comm]
  rw [he]
  exact CertLP.cover_poly hu _

lemma rank_poly (hu : Poly u) : Poly (rank w u) :=
  CertLP.cap_poly (collapsed_poly w u hu) (fun _ => zero_le_one)

lemma unit_cap (hu : Poly u) (x : Atom w) : rank w u {x} ≤ 1 := by
  unfold rank
  refine (CertLP.cap_le (collapsed w u) (fun _ => 1) (empty_subset ({x} : Finset (Atom w)))).trans ?_
  simp [collapsed,CertLP.mass,hu.empty_eq_zero]

end Expansion

open Lean in
run_cmd do
  for n in #[``Expansion.mem_row, ``Expansion.mem_rows, ``Expansion.card_row, ``Expansion.card_rows, ``Expansion.image_rows, ``Expansion.collapsed_poly, ``Expansion.rank_poly, ``Expansion.unit_cap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end

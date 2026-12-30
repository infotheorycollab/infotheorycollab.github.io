import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Model
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Dichotomy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {cap : Edge V} {e : Encoder N M cap}

def Quasi (e : Encoder N M cap) : Prop :=
  ∀ I : Set (Wire V K), ∃ a, Flat (agrees e I) a

def incoming (N : MultiSourceDAG V K) (v : Fin V) : Set (Wire V K) :=
  {i | Sum.elim (fun j => N.src j = v) (fun p => p.2 = v) i}

theorem sees (e : Encoder N M cap) (v : Fin V) :
    agrees e (incoming N v) = view N e.send v := by
  funext x y
  apply propext
  constructor
  · intro h
    exact ⟨fun w => h (.inr (w,v)) rfl,fun i hi => Fin.ext (h (.inl i) hi)⟩
  rintro ⟨hw,hi⟩ (i|⟨u,z⟩) h
  · exact congrArg Fin.val (hi i h)
  change z = v at h
  subst z
  exact hw u

theorem joint_view (e : Encoder N M cap) (v : Fin V) (i : Fin K) :
    agrees e (insert (.inl i) (incoming N v)) =
      Joint (view N e.send v) (fun x y => x i = y i) := by
  rw [← sees]
  funext x y
  apply propext
  constructor
  · intro h
    exact ⟨fun j hj => h j (Set.mem_insert_of_mem _ hj),
      Fin.ext (h (.inl i) (Set.mem_insert _ _))⟩
  rintro ⟨hw,hi⟩ j (rfl|hj)
  · exact congrArg Fin.val hi
  exact hw j hj

theorem quasi_exact (h : Quasi e) {S : Finset (Msg K M)} (hs : Decodes e S)
    (hm : Fintype.card (Msg K M) < 2*S.card) : Decodes e univ := by
  intro v i hd x _ y _
  obtain ⟨a,ha⟩ := h (incoming N v)
  obtain ⟨b,hb⟩ := h (insert (.inl i) (incoming N v))
  rw [sees] at ha
  rw [joint_view] at hb
  have hv : Equivalence (view N e.send v) :=
    ⟨fun _ => ⟨fun _ => rfl,fun _ _ => rfl⟩,
     fun k => ⟨fun w => (k.1 w).symm,fun j l => (k.2 j l).symm⟩,
     fun k l => ⟨fun w => (k.1 w).trans (l.1 w),fun j d => (k.2 j d).trans (l.2 j d)⟩⟩
  exact functional (X := fun x y => x i = y i) hv ⟨fun _ => rfl,Eq.symm,Eq.trans⟩ ha hb S (hs v i hd) hm x y

open Lean in
run_cmd do
  for n in #[``Quasi, ``incoming, ``sees, ``joint_view, ``quasi_exact] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end

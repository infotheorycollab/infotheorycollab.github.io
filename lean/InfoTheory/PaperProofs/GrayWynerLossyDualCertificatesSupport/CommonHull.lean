import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.PrivateHull
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Finset
namespace Moments
variable {X : Type} [Fintype X] (A B : Layer X)

abbrev Coord := Bool × Option Bool
abbrev Stats := Coord → ℝ
abbrev PV (X : Type) := X ⊕ Bool → ℝ

def compatible : Set (PV X × PV X) :=
  (privateHull A ×ˢ privateHull B) ∩ {p | prior p.1 = prior p.2}

def combine (p : PV X × PV X) : X ⊕ Coord → ℝ :=
  Sum.elim (prior p.1) (fun j =>
    match j.2 with
    | none => if j.1 then A.H (prior p.1) else B.H (prior p.1)
    | some b => if j.1 then stat p.1 b else stat p.2 b)

def atoms := combine A B '' compatible A B

theorem cont_prior {J : Type} [Fintype J] :
    Continuous (prior (X := X) (J := J)) :=
  continuous_pi fun x => continuous_apply (Sum.inl x : X ⊕ J)

theorem compact_atoms : IsCompact (atoms A B) := by
  have h : IsCompact (compatible A B) :=
    ((private_compact A).prod (private_compact B)).inter_right
      (isClosed_eq (cont_prior.comp continuous_fst) (cont_prior.comp continuous_snd))
  apply h.image
  apply continuous_pi
  rintro (x|⟨b,_|t⟩)
  · exact (continuous_apply (Sum.inl x : X ⊕ Bool)).comp continuous_fst
  · cases b
    · exact B.contH.comp (cont_prior.comp continuous_fst)
    · exact A.contH.comp (cont_prior.comp continuous_fst)
  · cases b
    · exact (continuous_apply (Sum.inr t : X ⊕ Bool)).comp continuous_snd
    · exact (continuous_apply (Sum.inr t : X ⊕ Bool)).comp continuous_fst

theorem atom_prior : ∀ v ∈ atoms A B, prior v ∈ simplex X := by
  rintro _ ⟨p,h,rfl⟩
  exact private_prior A h.1.1

def row {r : X → ℝ} (s t : Split r) : Stats :=
  fun j => match j.2 with
    | none => if j.1 then A.H r else B.H r
    | some b => if j.1 then privateValues A s b else privateValues B t b

theorem atom_iff {r : X → ℝ} {y : Stats} :
    Sum.elim r y ∈ atoms A B ↔ ∃ s t : Split r, row A B s t = y := by
  constructor
  · rintro ⟨⟨v,w⟩,⟨⟨hv,hw⟩,he⟩,h⟩
    have h₁ : prior v = r := funext fun x => congrFun h (.inl x)
    have h₂ : prior w = r := Eq.trans (Eq.symm he) h₁
    have ev : Sum.elim r (stat v) = v := by
      rw [← h₁]
      ext j
      cases j <;> rfl
    have ew : Sum.elim r (stat w) = w := by
      rw [← h₂]
      ext j
      cases j <;> rfl
    obtain ⟨s,hs⟩ := (private_iff A (r := r) (y := stat v)).mp (by rw [ev];exact hv)
    obtain ⟨t,ht⟩ := (private_iff B (r := r) (y := stat w)).mp (by rw [ew];exact hw)
    refine ⟨s,t,?_⟩
    ext j
    have hj := congrFun h (.inr j)
    rcases j with ⟨b,_|c⟩
    · simpa only [combine,Sum.elim_inr,h₁,row] using hj
    · simpa only [combine,Sum.elim_inr,row,hs,ht] using hj
  · rintro ⟨s,t,rfl⟩
    refine ⟨(Sum.elim r (privateValues A s),Sum.elim r (privateValues B t)),
      ⟨⟨(private_iff A).mpr ⟨s,rfl⟩,(private_iff B).mpr ⟨t,rfl⟩⟩,rfl⟩,?_⟩
    rfl

end Moments

open Lean in
run_cmd do
  for n in #[``Moments.compact_atoms, ``Moments.atom_prior, ``Moments.atom_iff] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end

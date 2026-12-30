import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.SharpEntropy

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Sharp
open InfoTheory.Bridge
open scoped Classical

namespace Coloc

abbrev Shared (o k : ℕ) := Bits o × Bits k
abbrev VA (o k d : ℕ) := Shared o k × Bits (2*d) × Bits d × Bits (2*d)
abbrev Small (o k d : ℕ) := Bits d × Shared o k × Bits (2*d) × Bits d
abbrev Large (o k d t r : ℕ) := Bits d × VA o k d × Bits t × Bits r
abbrev Space (o k d t r : ℕ) := Small o k d × Large o k d t r

variable {o k d t r : ℕ}
local notation "Ω" => Space o k d t r

def z1 (x : Ω) := (x.1,x.2.1)
def zQ (x : Ω) := (x.2,x.1.1)
def v1 (x : Ω) := x.2.2.1
def v2 (x : Ω) := ((v1 x).1.1,x.1.1,x.2.1 - (v1 x).2.2.1,x.2.2.2.1)
def wp (x : Ω) := ((v1 x).2.2.2,x.2.2.2)
def wpp (x : Ω) := (v1 x).1.2
def w (x : Ω) := (x.1.2.1 - (v1 x).1,x.1.2.2.1 - (v1 x).2.1,(v1 x).2.1,
  x.1.2.2.2 - (x.2.1 - (v1 x).2.2.1))

/-- The common coordinates of v1 and v2 occur exactly once in this encoding. -/
def joint (x : Ω) := (v1 x,x.1.1,x.2.1,x.2.2.2.1)

theorem local_maps :
    Depends (Prod.fst : Ω → _) z1 ∧ Depends (Prod.snd : Ω → _) zQ ∧
    Depends (v1 : Ω → _) zQ ∧ Depends (v2 : Ω → _) zQ ∧ Depends (wp : Ω → _) zQ ∧
    Depends (w : Ω → _) (pair z1 v1) ∧ Depends (wpp : Ω → _) (pair v1 v2) :=
  ⟨⟨Prod.fst,fun _ => rfl⟩,⟨Prod.fst,fun _ => rfl⟩,
   ⟨fun z => z.1.2.1,fun _ => rfl⟩,
   ⟨fun z => (z.1.2.1.1.1,z.2,z.1.1-z.1.2.1.2.2.1,z.1.2.2.1),fun _ => rfl⟩,
   ⟨fun z => (z.1.2.1.2.2.2,z.1.2.2),fun _ => rfl⟩,
   ⟨fun p => (p.1.1.2.1-p.2.1,p.1.1.2.2.1-p.2.2.1,p.2.2.1,
     p.1.1.2.2.2-(p.1.2-p.2.2.2.1)),fun _ => rfl⟩,
   ⟨fun p => p.1.1.2,fun _ => rfl⟩⟩

theorem upper : Depends (Prod.snd : Ω → _) (pair z1 (pair w wp)) := by
  refine ⟨fun p => (p.1.2,(p.1.1.2.1-p.2.1.1,p.2.1.2.2.1,
    p.1.2-(p.1.1.2.2.2-p.2.1.2.2.2),p.2.2.1),p.2.2.2),?_⟩
  intro x
  simp [pair,z1,w,wp,v1]

theorem lower : Depends (Prod.fst : Ω → _) (pair w (pair v2 wpp)) := by
  refine ⟨fun p => (p.2.1.2.1,p.1.1+(p.2.1.1,p.2.2),
    p.1.2.1+p.1.2.2.1,p.1.2.2.2+p.2.1.2.2.1),?_⟩
  intro x
  simp [pair,w,wpp,v2,v1]

lemma joint_eq : H (pair (v1 : Ω → _) v2) = H (joint : Ω → _) := by
  apply same
  · exact ⟨fun p => (p.1,p.1.1.1,p.2.1,p.2.2.1-p.1.2.2.1,p.2.2.2),fun _ => rfl⟩
  refine ⟨fun p => (p.1,p.2.2.1,p.2.2.2.1+p.1.2.2.1,p.2.2.2.2),?_⟩
  intro x
  simp [joint,pair,v2]

end Coloc

open Lean in
run_cmd do
  for n in #[``Coloc.local_maps, ``Coloc.upper, ``Coloc.lower, ``Coloc.joint_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Sharp
end

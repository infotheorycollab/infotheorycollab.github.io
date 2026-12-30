import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.SharpEntropy

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Sharp
open InfoTheory.Bridge
open scoped Classical

namespace Index

abbrev Common (o k : ℕ) := Bits o × Bits k
abbrev VA (o k d e : ℕ) := Common o k × Bits (d+e) × Bits (d+e)
abbrev Small (o k d e : ℕ) := Bits e × Common o k × Bits (d+e)
abbrev Large (o k d e t r : ℕ) := Bits e × VA o k d e × Bits t × Bits r
abbrev Space (o k d e t r : ℕ) := Small o k d e × Large o k d e t r

variable {o k d e t r : ℕ}
local notation "Ω" => Space o k d e t r

def b (x : Ω) := x.1.1 - x.2.1
def v1 (x : Ω) := x.2.2.1
def v2 (x : Ω) := ((v1 x).1.1,x.2.1,x.2.2.2.1)
def wp (x : Ω) := ((v1 x).2.2,x.2.2.2)
def wpp (x : Ω) := (v1 x).1.2
def w (x : Ω) := (x.1.2.1-(v1 x).1,x.1.2.2-(v1 x).2.1,(v1 x).2.1)
def joint (x : Ω) := (v1 x,x.2.1,x.2.2.2.1)

/-- Entropy conditional on the explicit XOR broadcast. -/
def HC {Y : Type} [Fintype Y] (f : Ω → Y) := H (pair b f) - H (b : Ω → _)

theorem local_maps :
    Depends (v1 : Ω → _) Prod.snd ∧ Depends (v2 : Ω → _) Prod.snd ∧
    Depends (wp : Ω → _) Prod.snd ∧ Depends (w : Ω → _) (pair Prod.fst v1) ∧
    Depends (wpp : Ω → _) (pair v1 v2) :=
  ⟨⟨fun z => z.2.1,fun _ => rfl⟩,
   ⟨fun z => (z.2.1.1.1,z.1,z.2.2.1),fun _ => rfl⟩,
   ⟨fun z => (z.2.1.2.2,z.2.2),fun _ => rfl⟩,
   ⟨fun p => (p.1.2.1-p.2.1,p.1.2.2-p.2.2.1,p.2.2.1),fun _ => rfl⟩,
   ⟨fun p => p.1.1.2,fun _ => rfl⟩⟩

theorem upper : Depends (Prod.snd : Ω → _) (pair Prod.fst (pair w (pair wp b))) := by
  refine ⟨fun p => (p.1.1-p.2.2.2,(p.1.2.1-p.2.1.1,p.2.1.2.2,p.2.2.1.1),p.2.2.1.2),?_⟩
  intro x
  simp [pair,b,w,v1,wp]

theorem lower : Depends (Prod.fst : Ω → _) (pair w (pair v2 (pair wpp b))) := by
  refine ⟨fun p => (p.2.2.2+p.2.1.2.1,p.1.1+(p.2.1.1,p.2.2.1),p.1.2.1+p.1.2.2),?_⟩
  intro x
  simp [pair,b,w,wpp,v1,v2]

lemma joint_eq : HC (pair (v1 : Ω → _) v2) = HC (joint : Ω → _) := by
  unfold HC
  congr 1
  apply same
  · exact ⟨fun p => (p.1,p.2.1,p.2.1.1.1,p.2.2),fun _ => rfl⟩
  exact ⟨fun p => (p.1,p.2.1,p.2.2.2),fun _ => rfl⟩

lemma conditioned_all : H (pair (b : Ω → _) id) = H (id : Ω → Ω) :=
  same ⟨fun x => (b x,x),fun _ => rfl⟩ ⟨Prod.snd,fun _ => rfl⟩

end Index

open Lean in
run_cmd do
  for n in #[``Index.local_maps, ``Index.upper, ``Index.lower, ``Index.joint_eq, ``Index.conditioned_all] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Sharp
end

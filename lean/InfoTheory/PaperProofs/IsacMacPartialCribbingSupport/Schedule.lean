import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Size
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.SourceCoding
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Decode Bridge
open scoped Classical
set_option synthInstance.maxSize 1024
namespace Packing
variable {A B D E X Y G H O L R J K I : Type} {m : ℕ}
  [Fintype A] [Fintype B] [Fintype O] [Fintype X] [Fintype Y] [Fintype G] [Fintype H]
  [Fintype L] [Fintype R] [Fintype J] [Fintype K] [Fintype I]
  [DecidableEq L] [DecidableEq R] [DecidableEq J] [DecidableEq K] [DecidableEq I]
  (C : Channel A B X Y G H O D E) (U : Cloud X Y)
open Filter Topology
variable {z x : Point} {r s η : ℝ} {t : Tests} {k : ℕ}

def margins (z x : Point) (r s : ℝ) (t : Tests) (η : ℝ) :=
  room (x.1-r+(shannonEntropy C.a-z.1)) t.left η ∧
  room (x.2.1-s+(shannonEntropy C.b-z.2.1)) t.right η ∧
  room r t.x η ∧ room s t.y η ∧ room (r+s) t.both η ∧ room (total x) t.all η

theorem arrange (h : C.strict U z x) :
    ∃ r ∈ Set.Icc 0 x.1, ∃ s ∈ Set.Icc 0 x.2.1,
      ∃ t, valid C U t ∧ ∀ᶠ η in 𝓝 (0:ℝ), margins C z x r s t η := by
  obtain ⟨_,_,_,_,r,s,hr,hs,hl,hu,hx,hy,hb,ha⟩ := h
  obtain ⟨l,ll,el⟩ := threshold hl
  obtain ⟨u,lu,eu⟩ := threshold hu
  obtain ⟨i,li,ei⟩ := threshold hx
  obtain ⟨j,lj,ej⟩ := threshold hy
  obtain ⟨b,lb,eb⟩ := threshold hb
  obtain ⟨a,la,ea⟩ := threshold ha
  exact ⟨r,hr,s,hs,⟨l,u,i,j,b,a⟩,⟨ll,lu,li,lj,lb,la⟩,
    el.and (eu.and (ei.and (ej.and (eb.and ea))))⟩

theorem estimate (hr : r ∈ Set.Icc 0 x.1) (hs : s ∈ Set.Icc 0 x.2.1)
    (hz : z.1 ≤ shannonEntropy C.a ∧ z.2.1 ≤ shannonEntropy C.b)
    (hg : margins C z x r s t η) (he : 0 < η) (hm : 0 < m) (hm' : 1/(m:ℝ) ≤ η)
    (S : Sensing A B D E m k) (hp : Sensing.packed C.a C.b C.d C.e z η S) :
    bound C U t (Fintype.card (Mail (x.1-r) m × S.Left))
      (Fintype.card (Mail (x.2.1-s) m × S.Right))
      (Fintype.card (Mail r m)) (Fintype.card (Mail s m))
      (Fintype.card (Candidates (Mail (x.1-r) m × Mail (x.2.1-s) m) (Mail r m) (Mail s m))) m
      ≤ envelope C U t η m := by
  obtain ⟨_,_,pl,pr,sl,sr⟩ := hp
  obtain ⟨hl,hu,hx,hy,hb,ha⟩ := hg
  letI : Nonempty S.Left := ⟨fun i => ⟨0,S.kp i⟩⟩
  letI : Nonempty S.Right := ⟨fun i => ⟨0,S.lp i⟩⟩
  have L' := of_rate S.Left hm (sub_nonneg.mpr hz.1) (fun h => sl (by linarith)) pl
  have R' := of_rate S.Right hm (sub_nonneg.mpr hz.2) (fun h => sr (by linarith)) pr
  have p := mail_size hm (sub_nonneg.mpr hr.2) hm'
  have q := mail_size hm (sub_nonneg.mpr hs.2) hm'
  have i := mail_size hm hr.1 hm'
  have j := mail_size hm hs.1 hm'
  have a := (p.prod q).prod (i.prod j)
  rw [show x.1-r+(x.2.1-s)+(r+s) = total x by unfold total; ring] at a
  simp only [Candidates,Fintype.card_prod]
  exact bound_le C U t η ((p.prod L').fits_of hl (by linarith))
    ((q.prod R').fits_of hu (by linarith)) (i.fits_of hx (by linarith))
    (j.fits_of hy (by linarith)) ((i.prod j).fits_of hb (by linarith))
    (a.fits_of ha (by linarith))
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.margins, ``Packing.arrange, ``Packing.estimate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end

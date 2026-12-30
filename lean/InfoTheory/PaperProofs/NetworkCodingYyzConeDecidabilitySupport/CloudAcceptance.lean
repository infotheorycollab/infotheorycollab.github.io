import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CloudTest
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CloudOuter
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset CertRec Metric StrictLinearIipUndecidability
open scoped Classical
namespace Screening
variable {α : Type} [Primcodable α]

open System
variable {u v : Stream}

abbrev Batch := (Request × ℕ) × List Point × List Point

def good (b : Batch) :=
  ¬ Cert.Nonlocal (net b.1.1.1) ∨
    half b.1.1 ≤ b.1.2 ∧ test b.1.1.1 b.1.2 (half b.1.1) b.2.1 b.2.2

theorem prim_half : Primrec half :=
  Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

set_option maxHeartbeats 1000000 in
theorem prim_good : PrimrecPred good := by
  have hx : Primrec (fun b : Batch => b.1.1) := Primrec.fst.comp Primrec.fst
  have hm : Primrec (fun b : Batch => b.1.2) := Primrec.snd.comp Primrec.fst
  have hg := Primrec.fst.comp hx
  have hj := prim_half.comp hx
  exact (prim_nonlocal.comp hg).not.or ((Primrec.nat_le.comp hj hm).and
    (prim_test hg hm hj (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

def accepts (u v : Stream) (z : Request × ℕ) := good (z,v z,u z)

lemma accepts_iff (u v : Stream) (x : Request) (m : ℕ) (hd : Cert.Nonlocal (net x.1)) :
    accepts u v (x,m) ↔ half x ≤ m ∧
    (D x.1).fits (family v x m) (family u x m) m (mesh (half x)) := by
  simp only [accepts,good,hd,not_true_eq_false,false_or,test_iff,family]

lemma nonempty_target (x : Request) : (target x).Nonempty :=
  ⟨0,(D x.1).yyz_cone.zero,show 0 ≤ budget x by unfold budget;positivity⟩

lemma finite_family (v : Stream) (x : Request) (m : ℕ) : (family v x m).Finite :=
  (v (x,m)).finite_toSet.image _

lemma terminates (h : ClosureIdentity) (x : Request) (hd : Cert.Nonlocal (net x.1))
    (hu : InnerData u x) (hv : OuterData v x) : ∃ m, accepts u v (x,m) := by
  have ht := target_eq h x hd
  have hn := nonempty_target x
  rw [ht] at hn
  have hde := hu.dense
  rw [ht] at hde
  obtain ⟨m,hm⟩ := (D x.1).eventual_cover (A:=ambient x)
    (Radial.compact _ _) (hn.mono Set.inter_subset_left) (fun _ hy => hy.1)
    (finite_family v x) hv.nonempty hv.error hu.mono hde (half x)
  exact ⟨m,(accepts_iff u v x m hd).mpr hm⟩

end Screening

open Lean in
run_cmd do
  for n in #[``Screening.prim_half, ``Screening.prim_good, ``Screening.accepts_iff, ``Screening.nonempty_target, ``Screening.finite_family, ``Screening.terminates] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end

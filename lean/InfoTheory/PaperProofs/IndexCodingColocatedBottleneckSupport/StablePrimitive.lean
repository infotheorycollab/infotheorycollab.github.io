import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.StableTable
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.PrimTags
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
open Render
namespace UpperCut

variable {A : Type} [Primcodable A]

theorem p_time : Primrec time := Primrec.succ.comp (Primrec.fst.comp Primrec.snd)
theorem p_size : Primrec size := Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))

theorem p_read {d : A → Data} {i k : A → ℕ} (hd : Primrec d) (hi : Primrec i) (hk : Primrec k) :
    Primrec (fun x => read (d x) (i x) (k x)) :=
  Primrec.nat_mod.comp ((Primrec.list_getD 0).comp ((Primrec.list_getD []).comp
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hd))) hi) hk)
    (CertRec.power.comp (Primrec.const 2) (p_time.comp hd))

theorem p_same {d : A → Data} {i j k : A → ℕ} (hd : Primrec d) (hi : Primrec i)
    (hj : Primrec j) (hk : Primrec k) : PrimrecPred (fun x => same (d x) (i x) (j x) (k x)) :=
  Primrec.eq.comp (p_read hd hi hk) (p_read hd hj hk)

theorem p_link {g : A → Digraph} {i j : A → ℕ} (hg : Primrec g) (hi : Primrec i)
    (hj : Primrec j) : PrimrecPred (fun x => linked (g x) (i x) (j x)) :=
  (Primrec.eq.comp hi hj).not.and (CertRec.member.comp (Primrec.snd.comp hg) (hi.pair hj))

theorem p_valid : PrimrecPred valid := by
  unfold valid
  apply CertRec.allLt p_size
  apply CertRec.allLt (p_size.comp Primrec.fst)
  have hd : Primrec (fun z : (Data × ℕ) × ℕ => z.1.1) := Primrec.fst.comp Primrec.fst
  have hn := Render.p_count.comp (Primrec.fst.comp hd)
  apply PrimrecPred.and
  · apply CertRec.implies _ (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    apply CertRec.allLt hn
    exact p_same (hd.comp Primrec.fst) (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst) Primrec.snd
  apply CertRec.allLt hn
  have ha : Primrec (fun z : ((Data × ℕ) × ℕ) × ℕ => z.1.1.1) := hd.comp Primrec.fst
  apply CertRec.implies _ (p_same ha (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.snd.comp Primrec.fst) Primrec.snd)
  apply CertRec.allLt (hn.comp Primrec.fst)
  apply CertRec.implies (p_link (Primrec.fst.comp (ha.comp Primrec.fst))
    (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact p_same (ha.comp Primrec.fst)
    (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd

end UpperCut

open Lean in
run_cmd do
  for n in #[``UpperCut.p_time, ``UpperCut.p_size, ``UpperCut.p_read, ``UpperCut.p_same, ``UpperCut.p_link, ``UpperCut.p_valid] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end

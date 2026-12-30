import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertInnerPrim
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Screening
open CertRec Finset StrictLinearIipUndecidability
open Real Filter Topology
open scoped Classical
variable {n k : ℕ} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

namespace Samples
open InfoTheory.Problems.LinearInformationInequalityDecidability
abbrev Seed := Cutoff.Table × ℕ
def readSeed (n : ℕ) := (Encodable.decode n : Option Seed).getD default
def resolution (p q k : ℕ) := 2*(p+1)*(k+1)*(q+1)
def fit (p q k j : ℕ) := j*(q+1) ≤ p * resolution p q k
def blank (n : ℕ) : Point := Radial.stretch (n-1) 1 0 default
def emit (n m j : ℕ) (t : Cutoff.Table) :=
  Radial.stretch (n-1) m j (Cutoff.laws.sample (n-1,t) m)
def packet (g : Graph) (p q k : ℕ) (s : Seed) : List Point :=
  blank (width g) :: (if valid g s.1 ∧ fit p q k s.2 then
    [emit (width g) (resolution p q k) s.2 s.1] else [])
def out (x : Request × ℕ) := packet x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 (readSeed x.2)

variable {A : Type} [Primcodable A] {a m j : A → ℕ} {v : A → Point}

lemma prim_stretch (ha : Primrec a) (hm : Primrec m) (hj : Primrec j) (hv : Primrec v) :
    Primrec (fun x => Radial.stretch (a x) (m x) (j x) (v x)) :=
  (IneqCode.prim_table ha (SignedCode.prim_scale.comp (hj.comp Primrec.fst)
    (IneqCode.prim_atMask.comp (Primrec.fst.comp (hv.comp Primrec.fst)) Primrec.snd)).to₂).pair
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp hm (Primrec.succ.comp (Primrec.snd.comp hv)))
      (Primrec.const 1))

lemma prim_resolution {p q k : A → ℕ} (hp : Primrec p) (hq : Primrec q) (hk : Primrec k) :
    Primrec (fun x => resolution (p x) (q x) (k x)) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp
    (Primrec.const 2) (Primrec.succ.comp hp)) (Primrec.succ.comp hk)) (Primrec.succ.comp hq)

theorem prim_out : Primrec out := by
  let X := Request × ℕ
  have g : Primrec (fun z : X => z.1.1) := Primrec.fst.comp Primrec.fst
  have p : Primrec (fun z : X => z.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have q : Primrec (fun z : X => z.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have k : Primrec (fun z : X => z.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have h : Primrec readSeed := Primrec.option_getD_default.comp Primrec.decode
  have t := Primrec.fst.comp (h.comp (Primrec.snd (α:=Request)))
  have j := Primrec.snd.comp (h.comp (Primrec.snd (α:=Request)))
  have a := Primrec.nat_sub.comp (prim_width.comp g) (Primrec.const 1)
  have m := prim_resolution p q k
  have he := prim_stretch a m j (Cutoff.laws.prim_sample.comp (a.pair t) m)
  have hz := prim_stretch a (Primrec.const 1) (Primrec.const 0) (Primrec.const default)
  exact Primrec.list_cons.comp hz
    (Primrec.ite ((prim_valid g t).and (Primrec.nat_le.comp
      (Primrec.nat_mul.comp j (Primrec.succ.comp q)) (Primrec.nat_mul.comp p m)))
      (Primrec.list_cons.comp he (Primrec.const [])) (Primrec.const []))
end Samples

open Lean in
run_cmd do
  for n in #[``Samples.Seed, ``Samples.readSeed, ``Samples.resolution, ``Samples.fit, ``Samples.blank, ``Samples.emit, ``Samples.packet, ``Samples.out, ``Samples.prim_stretch, ``Samples.prim_resolution, ``Samples.prim_out] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Screening
end

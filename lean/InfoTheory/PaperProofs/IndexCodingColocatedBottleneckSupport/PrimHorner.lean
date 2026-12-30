import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Horner
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace RootGap

theorem p_times : Primrec₂ times := by
  have h₁ : Primrec (fun z : Coeff × Coeff => z.1.1) := Primrec.fst.comp Primrec.fst
  have h₂ : Primrec (fun z : Coeff × Coeff => z.1.2) := Primrec.snd.comp Primrec.fst
  have h₃ : Primrec (fun z : Coeff × Coeff => z.2.1) := Primrec.fst.comp Primrec.snd
  have h₄ : Primrec (fun z : Coeff × Coeff => z.2.2) := Primrec.snd.comp Primrec.snd
  exact ((Primrec.nat_add.comp (Primrec.nat_mul.comp h₁ h₃)
    (Primrec.nat_mul.comp h₂ h₄)).pair (Primrec.nat_add.comp
      (Primrec.nat_mul.comp h₁ h₄) (Primrec.nat_mul.comp h₂ h₃))).to₂

theorem p_carry : Primrec₂ carry := by
  let A := (Coeff × Poly) × Coeff × Coeff × Poly
  have hk : Primrec (fun x : A => x.1.1) := Primrec.fst.comp Primrec.fst
  have hc : Primrec (fun x : A => x.2.1) := Primrec.fst.comp Primrec.snd
  have ht : Primrec (fun x : A => x.2.2) := Primrec.snd.comp Primrec.snd
  have hf : Primrec₂ (fun (x : Coeff × Poly) (z : Coeff × Coeff × Poly) =>
      (z.1,z.1.add (times x.1 z.2.1) :: z.2.2)) :=
    (hc.pair (Primrec.list_cons.comp
      (SignedCode.prim_add.comp hc (p_times.comp hk (Primrec.fst.comp ht)))
      (Primrec.snd.comp ht))).to₂
  exact (Primrec.list_foldr Primrec.snd (Primrec.const ((0,0),[])) hf).to₂

theorem p_shift : Primrec₂ shift := by
  let A := (Coeff × Poly) × Coeff × Poly
  have hk : Primrec (fun x : A => x.1.1) := Primrec.fst.comp Primrec.fst
  have hc : Primrec (fun x : A => x.2.1) := Primrec.fst.comp Primrec.snd
  have ht := p_carry.comp hk (Primrec.snd.comp Primrec.snd)
  have hf : Primrec₂ (fun (x : Coeff × Poly) (z : Coeff × Poly) =>
      linear x.1 z.1 z.2) :=
    (Primrec.list_cons.comp (SignedCode.prim_add.comp hc (p_times.comp hk (Primrec.fst.comp ht)))
      (Primrec.snd.comp ht)).to₂
  exact (Primrec.list_foldr Primrec.snd (Primrec.const []) hf).to₂

end RootGap

open Lean in
run_cmd do
  for n in #[``RootGap.p_times, ``RootGap.p_carry, ``RootGap.p_shift] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end

import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ScreenRational
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.RadialCode
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.RowTable
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset CertRec
open scoped Classical
namespace Screening
variable {α : Type} [Primcodable α] (g : Graph)

open StrictLinearIipUndecidability InfoTheory.Problems.LinearInformationInequalityDecidability
open Known.Certificates.LinearInformationInequalityDecidability
abbrev Point := RationalEntropyCode

def address (n : ℕ) : Fin (2^n) ≃ Finset (Fin n) :=
  Equiv.ofBijective _ (maskSubset_bijective n)

def point (n : ℕ) (v : Point) : Space n := fun S =>
  ((v.1.atMask ((address n).symm S).val).value:ℝ) / ((v.2+1:ℕ):ℝ)

lemma point_eq (a : ℕ) (v : Point) : point (a+1) v = codePoint a v := by
  funext S
  obtain ⟨m,rfl⟩ := (address (a+1)).surjective S
  unfold point
  rw [Equiv.symm_apply_apply]
  exact (Radial.mask a v m).symm

def bitset (n : ℕ) (P : ℕ → Prop) := (univ : Finset (Fin n)).filter (fun i => P i.val)

def matchesAt (n m : ℕ) (P : ℕ → Prop) :=
  ∀ i < n, (m.testBit i = true ↔ P i)

lemma matches_iff (n : ℕ) (m : Fin (2^n)) (P : ℕ → Prop) :
    matchesAt n m.val P ↔ (address n).symm (bitset n P) = m := by
  rw [Equiv.symm_apply_eq]
  change _ ↔ bitset n P = maskSubset n m.val
  simp [Finset.ext_iff,bitset,maskSubset,matchesAt,Fin.forall_iff,iff_comm]

lemma address_sum (n : ℕ) (P : ℕ → Prop) :
    ((address n).symm (bitset n P)).val =
    ∑ m ∈ range (2^n), if matchesAt n m P then m else 0 := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [matches_iff]
  simp

abbrev Pred (P : α → ℕ → Prop) := PrimrecPred (fun z : α × ℕ => P z.1 z.2)

lemma prim_address {n : α → ℕ} {P : α → ℕ → Prop} (hn : Primrec n) (hp : Pred P) :
    Primrec (fun a => ((address (n a)).symm (bitset (n a) (P a))).val) := by
  simp_rw [address_sum]
  apply prSum (prim_pow2.comp hn)
  unfold Primrec₂
  apply Primrec.ite _ Primrec.snd (Primrec.const 0)
  apply allLt (hn.comp Primrec.fst)
  have hb : PrimrecPred (fun z : (α × ℕ) × ℕ => z.1.2.testBit z.2 = true) :=
    Primrec.eq.comp (Cutoff.prim_bit.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.const true)
  have hc : PrimrecPred (fun z : (α × ℕ) × ℕ => P z.1.1 z.2) := hp.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  exact ((implies hb hc).and (implies hc hb)).of_eq fun _ => iff_def.symm

lemma at_point {n : α → ℕ} {P : α → ℕ → Prop} {v : α → Point}
    (hn : Primrec n) (hv : Primrec v) (hp : Pred P) :
    At (fun a => (v a).2+1) (fun a => point (n a) (v a) (bitset (n a) (P a))) := by
  have hk := IneqCode.prim_atMask.comp (Primrec.fst.comp hv) (prim_address hn hp)
  exact ⟨Primrec.succ.comp (Primrec.snd.comp hv),fun _ => Nat.succ_pos _,_,_,
    Primrec.fst.comp hk,Primrec.snd.comp hk,fun _ => by simp [point,SignedCode.value]⟩

end Screening

open Lean in
run_cmd do
  for n in #[``Screening.point_eq, ``Screening.address_sum, ``Screening.prim_address, ``Screening.at_point] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end

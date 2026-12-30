import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetPrimLabels
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
open Cert InfoTheory.Problems.NetworkCodingCapacityDecidability
open CertRec CertIso Gadget
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open InfoTheory.Problems.LinearInformationInequalityDecidability
open Finset
open scoped Classical
variable {X Y A B : Type}

def amount (v : RationalEntropyCode) (a : ℕ) :=
  let x := v.1.atMask a
  x.1 - x.2 + ones v.1.arity a

def width (v : RationalEntropyCode) (s : Tag) :=
  let r := amount v
  let n := v.1.arity
  if s.1 = 2 ∨ s.1 = 4 then r (top n) - r s.2.1
  else if s.1 = 5 then r (join n (2^s.2.2) s.2.1) - r (2^s.2.2)
  else r s.2.1

lemma prim_amount : Primrec₂ amount := by
  have a : Primrec (fun x : RationalEntropyCode × ℕ => x.1.1.atMask x.2) :=
    IneqCode.prim_atMask.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact (Primrec.nat_add.comp (Primrec.nat_sub.comp (Primrec.fst.comp a) (Primrec.snd.comp a))
    (prim_ones.comp (IneqCode.prim_arity.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)).to₂

lemma prim_width : Primrec₂ width := by
  have h : Primrec (fun x : RationalEntropyCode × Tag => x.1.1.arity) :=
    IneqCode.prim_arity.comp (Primrec.fst.comp Primrec.fst)
  have k : Primrec (fun x : RationalEntropyCode × Tag => x.2.1) := Primrec.fst.comp Primrec.snd
  have a : Primrec (fun x : RationalEntropyCode × Tag => x.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have b : Primrec (fun x : RationalEntropyCode × Tag => 2^x.2.2.2) :=
    p2.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have r := prim_amount.comp Primrec.fst a
  exact (Primrec.ite ((Primrec.eq.comp k (Primrec.const 2)).or (Primrec.eq.comp k (Primrec.const 4)))
    (Primrec.nat_sub.comp (prim_amount.comp Primrec.fst (prim_top.comp h)) r)
    (Primrec.ite (Primrec.eq.comp k (Primrec.const 5))
      (Primrec.nat_sub.comp (prim_amount.comp Primrec.fst (prim_join h b a))
        (prim_amount.comp Primrec.fst b)) r)).to₂

variable {v : RationalEntropyCode}

lemma amount_real (hv : promise v) (A : Finset (Fin v.1.arity)) :
    (amount v (bits A) : ℝ) = (realRank (q v) + modular v.1.arity) A := by
  have hp := hv.2.2.1 ∅ A (empty_subset _)
  rw [hv.2.1] at hp
  have he : (v.1.atMask (bits A)).2 ≤ (v.1.atMask (bits A)).1 := by
    simpa [realRank,q,SignedCode.value,sub_nonneg] using hp
  simp [amount,ones_bits,realRank,q,modular,SignedCode.value,Nat.cast_sub he]

lemma cost_real (hv : promise v) (z : Label v.1.arity) :
    (width v (label z) : ℝ) = weight (realRank (q v) + modular v.1.arity) z := by
  let n := v.1.arity
  let r := realRank (q v) + modular n
  have dif (A B : Finset (Fin n)) (h : A ⊆ B) :
      ((amount v (bits B) - amount v (bits A) : ℕ) : ℝ) = r B - r A := by
    have e : amount v (bits A) ≤ amount v (bits B) := by
      apply (Nat.cast_le (α:=ℝ)).mp
      rw [amount_real hv,amount_real hv]
      exact (shift_poly hv.2).2.1 A B h
    rw [Nat.cast_sub e,amount_real hv,amount_real hv]
  rcases z with A|x
  · exact amount_real hv A.val
  cases x with
  | v i => simpa [bits_one] using! amount_real hv {i}
  | e A => simpa [bits_top] using! dif A.val.val univ (subset_univ _)
  | w p => exact amount_real hv p.val.1.val
  | prime p => simpa [bits_top] using! dif p.val.1.val univ (subset_univ _)
  | helper p =>
    have h := dif {p.val.2} (insert p.val.2 p.val.1.val)
      (singleton_subset_iff.mpr (mem_insert_self ..))
    rw [← singleton_union,bits_union,bits_one,singleton_union] at h
    exact h

lemma width_eq (hv : promise v) (z : Label v.1.arity) :
    width v (label z) = integerWeights (q v) z := by
  have he (x : Label v.1.arity) : qweight (q v) x = width v (label x) := by
    apply Rat.cast_injective (α := ℝ)
    rw [qweight_real,Rat.cast_natCast,cost_real hv]
  simp [integerWeights,he]

open Lean in
run_cmd do
  for n in #[``amount, ``width, ``prim_amount, ``prim_width, ``amount_real, ``cost_real, ``width_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
end

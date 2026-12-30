import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetMask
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

lemma p2 : Primrec (fun n : ℕ => 2 ^ n) := power.comp (Primrec.const 2) Primrec.id

lemma prim_top : Primrec top := Primrec.nat_sub.comp p2 (Primrec.const 1)

lemma bit : Primrec₂ Nat.testBit :=
  (Primrec.eq.decide.comp (Primrec.nat_mod.comp
    (Primrec.nat_div.comp Primrec.fst (p2.comp Primrec.snd))
    (Primrec.const 2)) (Primrec.const 1)).to₂.of_eq fun _ _ =>
      Nat.testBit_eq_decide_div_mod_eq.symm

variable [Primcodable X]

lemma rec_lowBits {n f : X → ℕ} (hn : Primrec n)
    (hf : Primrec₂ (fun x j => (f x).testBit j)) :
    Primrec fun x => f x % 2 ^ n x := by
  have h : Primrec₂ (fun x j => if (f x).testBit j then 2^j else 0) :=
    (Primrec.ite (Primrec.eq.comp hf (Primrec.const true))
      (p2.comp Primrec.snd) (Primrec.const 0)).to₂
  refine prim_range hn (fun x k => f x % 2^k) (z := 0) Primrec.nat_add h (by simp [Nat.mod_one]) ?_
  intro x k
  rw [pow_succ,Nat.mod_mul]
  rcases Nat.mod_two_eq_zero_or_one (f x / 2^k) with e | e <;>
    simp [Nat.testBit_eq_decide_div_mod_eq,e]

lemma prim_join {n a b : X → ℕ} (hn : Primrec n) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => join (n x) (a x) (b x) :=
  rec_lowBits (f := fun x => a x ||| b x) hn
    ((Primrec.or.comp (bit.comp (ha.comp Primrec.fst) Primrec.snd)
      (bit.comp (hb.comp Primrec.fst) Primrec.snd)).to₂.of_eq
      fun _ _ => (Nat.testBit_or _ _ _).symm)

lemma prim_meet {n a b : X → ℕ} (hn : Primrec n) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => meet (n x) (a x) (b x) :=
  rec_lowBits (f := fun x => a x &&& b x) hn
    ((Primrec.and.comp (bit.comp (ha.comp Primrec.fst) Primrec.snd)
      (bit.comp (hb.comp Primrec.fst) Primrec.snd)).to₂.of_eq
      fun _ _ => (Nat.testBit_and _ _ _).symm)

def ones (n m : ℕ) := ((List.range n).filter (fun i => m.testBit i)).length

lemma prim_ones : Primrec₂ ones := by
  have h : PrimrecRel (fun i m : ℕ => Nat.testBit m i = true) :=
    Primrec.eq.comp (bit.comp Primrec.snd Primrec.fst) (Primrec.const true)
  exact (Primrec.list_length.comp
    (h.listFilter.comp (Primrec.list_range.comp Primrec.fst) Primrec.snd)).to₂.of_eq
    fun _ _ => by simp [ones]

lemma ones_bits {n : ℕ} (A : Finset (Fin n)) : ones n (bits A) = A.card := by
  let l := (List.range n).filter (fun i => (bits A).testBit i)
  have h : l.toFinset = A.image Fin.val := by
    ext i
    simp only [l,List.mem_toFinset,List.mem_filter,List.mem_range,mem_image]
    constructor
    · rintro ⟨hi,hb⟩
      exact ⟨⟨i,hi⟩,(mem_bits A ⟨i,hi⟩).mp hb,rfl⟩
    rintro ⟨j,hj,rfl⟩
    exact ⟨j.isLt,(mem_bits A j).mpr hj⟩
  change l.length = _
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),h,card_image_of_injective _ (Fin.val_injective)]

open Lean in
run_cmd do
  for n in #[``p2, ``prim_top, ``bit, ``rec_lowBits, ``prim_join, ``prim_meet, ``ones, ``prim_ones, ``ones_bits] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
end

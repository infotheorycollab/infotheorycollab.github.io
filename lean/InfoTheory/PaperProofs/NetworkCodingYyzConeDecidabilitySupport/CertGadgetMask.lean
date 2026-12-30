import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetPrimitive
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.RationalMembership
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.RationalWeights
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

def mask (n : ℕ) : Fin (2 ^ n) ≃ Finset (Fin n) :=
  Equiv.ofBijective _
    (Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective n)

def bits {n : ℕ} (A : Finset (Fin n)) := ((mask n).symm A).val

lemma bits_lt {n : ℕ} (A : Finset (Fin n)) : bits A < 2^n := ((mask n).symm A).isLt

lemma bits_inj (n : ℕ) : Function.Injective (@bits n) :=
  (Fin.val_injective).comp (mask n).symm.injective

lemma bits_mask {n m : ℕ} (h : m < 2 ^ n) : bits (maskSubset n m) = m :=
  congrArg Fin.val ((mask n).symm_apply_apply ⟨m,h⟩)

lemma mask_bits {n : ℕ} (A : Finset (Fin n)) : maskSubset n (bits A) = A :=
  (mask n).apply_symm_apply A

lemma mem_bits {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    (bits A).testBit i = true ↔ i ∈ A :=
  (show _ ↔ i ∈ maskSubset n (bits A) by simp [maskSubset]).trans (by rw [mask_bits])

lemma bits_empty (n : ℕ) : bits (∅ : Finset (Fin n)) = 0 := by
  simpa [maskSubset] using bits_mask (n:=n) (m:=0) (by positivity)

def top (n : ℕ) := 2^n - 1

lemma bits_top (n : ℕ) : bits (univ : Finset (Fin n)) = top n := by
  rw [← maskSubset_top]
  exact bits_mask (Nat.sub_lt (by positivity) (by decide))

lemma bits_one {n : ℕ} (i : Fin n) : bits {i} = 2^i.val := by
  have h : maskSubset n (2^i.val) = {i} := by
    ext j
    simp [maskSubset,Nat.testBit_two_pow,Fin.ext_iff,eq_comm]
  rw [← h]
  exact bits_mask (Nat.pow_lt_pow_right (by decide) i.isLt)

def join (n a b : ℕ) := (a ||| b) % 2^n
def meet (n a b : ℕ) := (a &&& b) % 2^n

lemma bits_union {n : ℕ} (S T : Finset (Fin n)) :
    bits (S ∪ T) = join n (bits S) (bits T) := by
  have h : maskSubset n (join n (bits S) (bits T)) = S ∪ T := by
    ext i; simp [maskSubset,join,mem_bits]
  exact h ▸ bits_mask (Nat.mod_lt _ (by positivity))

lemma bits_inter {n : ℕ} (S T : Finset (Fin n)) :
    bits (S ∩ T) = meet n (bits S) (bits T) := by
  have h : maskSubset n (meet n (bits S) (bits T)) = S ∩ T := by
    ext i; simp [maskSubset,meet,mem_bits]
  exact h ▸ bits_mask (Nat.mod_lt _ (by positivity))

def q (v : RationalEntropyCode) : Finset (Fin v.1.arity) → ℚ :=
  fun A => (v.1.atMask (bits A)).value

lemma real_q (v : RationalEntropyCode) : realRank (q v) = v.1.vector := by
  ext A
  change (((v.1.atMask (bits A)).value : ℚ) : ℝ) = ((v.1.atMask (bits A)).value : ℝ)
  simp

def promise (v : RationalEntropyCode) :=
  2 ≤ v.1.arity ∧ IsPolymatroid v.1.arity (realRank (q v))

open Lean in
run_cmd do
  for n in #[``mask, ``bits, ``bits_lt, ``bits_inj, ``bits_mask, ``mask_bits, ``mem_bits, ``bits_empty, ``top, ``bits_top, ``bits_one, ``join, ``meet, ``bits_union, ``bits_inter, ``q, ``real_q, ``promise] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
end

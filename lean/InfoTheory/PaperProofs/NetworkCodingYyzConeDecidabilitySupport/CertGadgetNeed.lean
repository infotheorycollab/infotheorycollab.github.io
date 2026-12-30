import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetWidth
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

def symbols (n a : ℕ) :=
  ((List.range n).filter (fun i => a.testBit i)).map letter

def needs (n : ℕ) (z : Tag) : List Tag :=
  let a := z.2.1
  let i := z.2.2
  if z.1 = 3 then sourceTag a :: symbols n a
  else if z.1 = 5 then symbols n (join n (2^i) a)
  else if z.1 = 6 then symbols n (top n)
  else if z.1 = 7 then partTag 2 a :: symbols n a
  else if z.1 = 8 then [sourceTag a,mark 3 z.2,mark 4 z.2]
  else if z.1 = 9 then [mark 3 z.2,letter i,mark 5 z.2]
  else [sourceTag (top n)]

def targetKey (n : ℕ) (z : Tag) := if z.1 = 9 then z.2.1 else top n

variable {n : ℕ} [NeZero n]

lemma symbol_iff (A : Finset (Fin n)) (l : Label n) :
    label l ∈ symbols n (bits A) ↔ l ∈ vs A := by
  simp only [symbols,List.mem_map,List.mem_filter,List.mem_range,vs,mem_image]
  constructor
  · rintro ⟨i,⟨hi,hb⟩,e⟩
    exact ⟨⟨i,hi⟩,(mem_bits A ⟨i,hi⟩).mp hb,(enum_labels n).inj e⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨i,⟨i.isLt,(mem_bits A i).mpr hi⟩,rfl⟩

lemma label_src (A : Part n) : label (src A) = sourceTag (partKey A) := rfl
lemma label_full (n : ℕ) [NeZero n] : label (src (full n)) = sourceTag (top n) := by
  rw [label_src,partKey,full,bits_top]
lemma label_sig (x : Sig n) : label (sig x) = signal x := rfl

lemma needs_input (x : Sig n) (l : Label n) :
    label l ∈ needs n (signal x) ↔ l ∈ inputs x := by
  have i := (enum_labels n).inj
  cases x with
  | v j | e j | prime j =>
    simp [signal,letter,partTag,mark,needs,inputs,← label_full,i.eq_iff]
  | w p =>
    change label l ∈ sourceTag (partKey p.val.1) :: symbols n (bits p.val.1.val) ↔ _
    rw [List.mem_cons,← label_src,i.eq_iff,symbol_iff]
    exact (mem_insert).symm
  | helper p =>
    change label l ∈ symbols n (join n (2^p.val.2.val) (bits p.val.1.val)) ↔ _
    rw [← bits_one,← bits_union,singleton_union,symbol_iff]
    rfl

lemma needs_side (p : Sink n) (l : Label n) :
    label l ∈ needs n (sink p) ↔ l ∈ side p := by
  have i := (enum_labels n).inj
  cases p with
  | all =>
    change label l ∈ symbols n (top n) ↔ l ∈ vs univ
    rw [← bits_top n,symbol_iff]
  | one A =>
    change label l ∈ label (sig (.e A)) :: symbols n (bits A.val.val) ↔ _
    rw [List.mem_cons,i.eq_iff,symbol_iff]
    exact mem_insert.symm
  | upper q =>
    change label l ∈ [label (src q.val.1),label (sig (.w q)),label (sig (.prime q))] ↔ _
    simp [i.eq_iff,side]
  | lower q =>
    change label l ∈ [label (sig (.w q)),label (sig (.v q.val.2)),label (sig (.helper q))] ↔ _
    simp [i.eq_iff,side]

lemma target_eq (p : Sink n) : targetKey n (sink p) = partKey (target p) := by
  cases p <;> simp [targetKey,target,sink,partTag,mark,full,partKey,pairKey,bits_top]

open Lean in
run_cmd do
  for n in #[``symbols, ``needs, ``targetKey, ``symbol_iff, ``label_src, ``label_full, ``label_sig, ``needs_input, ``needs_side, ``target_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
end

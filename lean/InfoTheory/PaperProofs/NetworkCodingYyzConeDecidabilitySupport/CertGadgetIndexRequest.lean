import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetPrimNeed
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupDag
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

namespace I
abbrev Request := Tag × List Tag

def tidy (n : ℕ) (s : Tag) (xs : List Tag) : Request :=
  (s,(labels n).filter fun a => decide (a ∈ xs))

def requests (n : ℕ) :=
  let roots := (subs n).map sourceTag
  (signals n).map (fun x => tidy n x roots) ++
    (signals n).map (fun x => tidy n x (needs n x)) ++
    (sinks n).map (fun p => tidy n (sourceTag (targetKey n p)) (needs n p))

variable {n : ℕ} [NeZero n]
abbrev Index (n : ℕ) := Fin (Fintype.card (Label n))

def key (i : Index n) := label ((Gadget.number n).symm i)
lemma key_enum (n : ℕ) [NeZero n] : Enum (@key n) (labels n) :=
  (enum_labels n).of_equiv (Gadget.number n).symm
lemma key_num (l : Label n) : key (Gadget.number n l) = label l := by simp [key]

def represent (n : ℕ) [NeZero n] (d : Index n × Finset (Index n)) : Request :=
  (key d.1,(labels n).filter fun a => decide (a ∈ d.2.image key))

lemma side_key (d : Index n × Finset (Index n)) (i : Index n) :
    key i ∈ (represent n d).2 ↔ i ∈ d.2 := by
  simp [represent,(key_enum n).at_mem,(key_enum n).inj.eq_iff]

lemma represent_inj (n : ℕ) [NeZero n] : Function.Injective (represent n) := by
  intro d e h
  apply Prod.ext
  · exact (key_enum n).inj (congrArg Prod.fst h)
  ext i
  rw [← side_key d,← side_key e,h]

lemma listed_iff (l : Label n) (A : Finset (Label n)) :
    label l ∈ (listed A).image key ↔ l ∈ A := by
  rw [listed,image_image]
  change label l ∈ A.image (fun z => key (Gadget.number n z)) ↔ _
  simp only [key_num,mem_image,(enum_labels n).inj.eq_iff,exists_eq_right]

lemma represented (l : Label n) (A : Finset (Label n)) (a : Tag) (xs : List Tag)
    (ha : label l = a) (hx : ∀ z : Label n, label z ∈ xs ↔ z ∈ A) :
    represent n (Gadget.number n l, listed A) = tidy n a xs := by
  rw [represent,tidy]
  refine Prod.ext ((key_num _).trans ha) ?_
  apply List.filter_congr
  intro x h
  obtain ⟨z,rfl⟩ := ((enum_labels n).mem _).mp h
  simp only [decide_eq_decide,listed_iff,hx]

lemma all_keys (l : Label n) :
    label l ∈ (subs n).map sourceTag ↔ l ∈ univ.image src := by
  rw [(enum_sources n).mem,mem_image]
  simp [← label_src,(enum_labels n).inj.eq_iff]

lemma req_iff (d : Index n × Finset (Index n)) :
    represent n d ∈ requests n ↔ ∃ l A, want l A ∧ Gadget.number n l = d.1 ∧ listed A = d.2 := by
  have a (x : Sig n) := represented (sig x) (univ.image src) (signal x)
    ((subs n).map sourceTag) rfl all_keys
  have b (x : Sig n) := represented (sig x) (inputs x) (signal x)
    (needs n (signal x)) rfl (needs_input x)
  have c (p : Sink n) := represented (src (target p)) (side p)
    (sourceTag (targetKey n (sink p))) (needs n (sink p))
    (by rw [target_eq,label_src]) (needs_side p)
  simp only [requests,List.mem_append,List.mem_map]
  constructor
  · rintro ((⟨x,hx,h⟩|⟨x,hx,h⟩)|⟨x,hx,h⟩)
    · obtain ⟨x,rfl⟩ := ((enum_signals n).mem _).mp hx
      have e := represent_inj n ((a x).trans h)
      exact ⟨_,_,.all x,congrArg Prod.fst e,congrArg Prod.snd e⟩
    · obtain ⟨x,rfl⟩ := ((enum_signals n).mem _).mp hx
      have e := represent_inj n ((b x).trans h)
      exact ⟨_,_,.localMap x,congrArg Prod.fst e,congrArg Prod.snd e⟩
    obtain ⟨p,rfl⟩ := ((enum_sinks n).mem _).mp hx
    have e := represent_inj n ((c p).trans h)
    exact ⟨_,_,.request p,congrArg Prod.fst e,congrArg Prod.snd e⟩
  rintro ⟨l,A,h,h1,h2⟩
  have e : d = (Gadget.number n l,listed A) := Prod.ext h1.symm h2.symm
  rw [e]
  cases h with
  | all x => exact .inl (.inl ⟨_,(enum_signals n).at_mem x,(a x).symm⟩)
  | localMap x => exact .inl (.inr ⟨_,(enum_signals n).at_mem x,(b x).symm⟩)
  | request p => exact .inr ⟨_,(enum_sinks n).at_mem p,(c p).symm⟩
set_option maxHeartbeats 600000 in
lemma enum_req (w : Label n → ℕ) (hw : ∀ z, 0 < w z) :
    Enum (fun d : (ic w hw).demands => represent n d.val) (requests n) := by
  refine ⟨(represent_inj n).comp Subtype.val_injective,fun a => ?_⟩
  constructor
  · simp only [requests,List.mem_append,List.mem_map]
    rintro ((⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)|⟨x,hx,rfl⟩)
    · obtain ⟨x,rfl⟩ := ((enum_signals n).mem _).mp hx
      exact ⟨⟨_,request_mem w hw (.all x)⟩,represented (sig x) (univ.image src) (signal x) ((subs n).map sourceTag) rfl all_keys⟩
    · obtain ⟨x,rfl⟩ := ((enum_signals n).mem _).mp hx
      exact ⟨⟨_,request_mem w hw (.localMap x)⟩,represented (sig x) (inputs x) (signal x) (needs n (signal x)) rfl (needs_input x)⟩
    obtain ⟨p,rfl⟩ := ((enum_sinks n).mem _).mp hx
    exact ⟨⟨_,request_mem w hw (.request p)⟩,represented (src (target p)) (side p)
      (sourceTag (targetKey n (sink p))) (needs n (sink p)) (by rw [target_eq,label_src]) (needs_side p)⟩
  rintro ⟨d,rfl⟩
  exact (req_iff d.val).mpr ((request_iff w hw _).mp d.property)
end I

open Lean in
run_cmd do
  for n in #[``I.Request, ``I.tidy, ``I.requests, ``I.Index, ``I.key, ``I.key_enum, ``I.key_num, ``I.represent, ``I.side_key, ``I.represent_inj, ``I.listed_iff, ``I.represented, ``I.all_keys, ``I.req_iff, ``I.enum_req] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
end

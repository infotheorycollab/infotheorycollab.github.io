import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetFamilies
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

def signals (n : ℕ) : List Tag :=
  (List.range n).map letter ++ (small n).map (partTag 2) ++
    (pairs n).map (mark 3) ++ (pairs n).map (mark 4) ++ (pairs n).map (mark 5)

def labels (n : ℕ) : List Tag := (subs n).map sourceTag ++ signals n

def sinks (n : ℕ) : List Tag :=
  [(6,0,0)] ++ (small n).map (partTag 7) ++ (pairs n).map (mark 8) ++ (pairs n).map (mark 9)

def ports (n : ℕ) := signals n ++ sinks n

lemma enum_signals (n : ℕ) [NeZero n] : Enum (@signal n) (signals n) := by
  constructor
  · intro x y
    cases x <;> cases y <;> simp [signal,partTag,letter,mark,part_inj.eq_iff,pair_inj.eq_iff]
      <;> grind
  intro a
  simp only [signals,List.mem_append,List.mem_map]
  constructor
  · rintro ((((⟨i,h,rfl⟩|⟨i,h,rfl⟩)|⟨i,h,rfl⟩)|⟨i,h,rfl⟩)|⟨i,h,rfl⟩)
    · exact ⟨.v ⟨i,List.mem_range.mp h⟩,rfl⟩
    · obtain ⟨A,rfl⟩ := ((enum_small n).mem _).mp h
      exact ⟨.e A,rfl⟩
    · obtain ⟨p,rfl⟩ := ((enum_pairs n).mem _).mp h
      exact ⟨.w p,rfl⟩
    · obtain ⟨p,rfl⟩ := ((enum_pairs n).mem _).mp h
      exact ⟨.prime p,rfl⟩
    · obtain ⟨p,rfl⟩ := ((enum_pairs n).mem _).mp h
      exact ⟨.helper p,rfl⟩
  rintro ⟨(i|A|p|p|p),rfl⟩
  · exact .inl (.inl (.inl (.inl ⟨i,List.mem_range.mpr i.isLt,rfl⟩)))
  · exact .inl (.inl (.inl (.inr ⟨_,(enum_small n).at_mem A,rfl⟩)))
  · exact .inl (.inl (.inr ⟨_,(enum_pairs n).at_mem p,rfl⟩))
  · exact .inl (.inr ⟨_,(enum_pairs n).at_mem p,rfl⟩)
  exact .inr ⟨_,(enum_pairs n).at_mem p,rfl⟩

lemma enum_sinks (n : ℕ) [NeZero n] : Enum (@sink n) (sinks n) := by
  constructor
  · intro x y
    cases x <;> cases y <;> simp [sink,partTag,mark,part_inj.eq_iff,pair_inj.eq_iff] <;> grind
  intro a
  simp only [sinks,List.mem_append,List.mem_map,List.mem_singleton]
  constructor
  · rintro (((rfl|⟨i,h,rfl⟩)|⟨i,h,rfl⟩)|⟨i,h,rfl⟩)
    · exact ⟨.all,rfl⟩
    · obtain ⟨A,rfl⟩ := ((enum_small n).mem _).mp h
      exact ⟨.one A,rfl⟩
    · obtain ⟨p,rfl⟩ := ((enum_pairs n).mem _).mp h
      exact ⟨.upper p,rfl⟩
    · obtain ⟨p,rfl⟩ := ((enum_pairs n).mem _).mp h
      exact ⟨.lower p,rfl⟩
  rintro ⟨(_|A|p|p),rfl⟩
  · exact .inl (.inl (.inl rfl))
  · exact .inl (.inl (.inr ⟨_,(enum_small n).at_mem A,rfl⟩))
  · exact .inl (.inr ⟨_,(enum_pairs n).at_mem p,rfl⟩)
  exact .inr ⟨_,(enum_pairs n).at_mem p,rfl⟩

lemma enum_elim {xs ys : List A} {f : X → A} {g : Y → A} (h : Enum f xs) (k : Enum g ys)
    (hd : ∀ x y, f x ≠ g y) : Enum (Sum.elim f g) (xs ++ ys) := by
  constructor
  · rintro (x|x) (y|y) he
    · exact congrArg Sum.inl (h.inj he)
    · exact (hd x y he).elim
    · exact (hd y x he.symm).elim
    exact congrArg Sum.inr (k.inj he)
  intro a
  simp [h.mem,k.mem,Sum.exists]

lemma enum_sources (n : ℕ) [NeZero n] :
    Enum (fun A : Part n => sourceTag (partKey A)) ((subs n).map sourceTag) := by
  refine ⟨fun x y e => part_inj (congrArg (fun t : Tag => t.2.1) e),fun a => ?_⟩
  simp [List.mem_map,(enum_parts n).mem]

lemma enum_labels (n : ℕ) [NeZero n] : Enum (@label n) (labels n) := by
  apply enum_elim (enum_sources n) (enum_signals n)
  intro A x
  cases x <;> simp [sourceTag,signal,partTag,letter,mark]

lemma enum_ports (n : ℕ) [NeZero n] : Enum (@port n) (ports n) := by
  apply enum_elim (enum_signals n) (enum_sinks n)
  intro x p
  cases x <;> cases p <;> simp [sink,signal,partTag,letter,mark]

open Lean in
run_cmd do
  for n in #[``signals, ``labels, ``sinks, ``ports, ``enum_signals, ``enum_sinks, ``enum_elim, ``enum_sources, ``enum_labels, ``enum_ports] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
end

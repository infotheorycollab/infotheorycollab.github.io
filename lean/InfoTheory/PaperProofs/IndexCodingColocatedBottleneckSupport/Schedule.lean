import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetNeed
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Gadget CertGadget
namespace Lifted
variable {n : ℕ} [NeZero n]

abbrev Demand (A : Part n) := {p : Sink n // target p = A}

def demandTags (n a : ℕ) : List CertGadget.Tag :=
  (CertGadget.sinks n).dedup.filter (fun s => decide (CertGadget.targetKey n s = a))

theorem demandTags_nodup (n a : ℕ) : (demandTags n a).Nodup :=
  (List.nodup_dedup _).filter _

theorem mem_demandTags (A : Part n) (t : CertGadget.Tag) :
    t ∈ demandTags n (partKey A) ↔ ∃ p : Demand A, sink p.val = t := by
  simp only [demandTags, List.mem_filter, List.mem_dedup, decide_eq_true_eq]
  constructor
  · rintro ⟨hm, ht⟩
    obtain ⟨p, rfl⟩ := ((enum_sinks n).mem t).mp hm
    rw [target_eq] at ht
    exact ⟨⟨p, part_inj ht⟩, rfl⟩
  · rintro ⟨⟨p, hp⟩, rfl⟩
    exact ⟨(enum_sinks n).at_mem p, by rw [target_eq, hp]⟩

theorem demandTags_length (A : Part n) :
    (demandTags n (partKey A)).length = Fintype.card (Demand A) := by
  have h1 : (demandTags n (partKey A)).toFinset = univ.image (fun p : Demand A => sink p.val) := by
    ext t
    simp [List.mem_toFinset, mem_demandTags]
  rw [← List.toFinset_card_of_nodup (demandTags_nodup n (partKey A)), h1,
    card_image_of_injective _ (fun p q h => Subtype.ext ((enum_sinks n).inj h)), card_univ]

theorem demanded (A : Part n) : Nonempty (Demand A) := by
  by_cases he : A.val = univ
  · exact ⟨⟨.all,Subtype.ext he.symm⟩⟩
  obtain ⟨i,hi⟩ := not_forall.mp (fun h => he (eq_univ_of_forall h))
  exact ⟨⟨.lower ⟨(A,i),hi⟩,rfl⟩⟩

def steps (A : Part n) := Fintype.card (Demand A) - 1

theorem count (A : Part n) : steps A + 1 = Fintype.card (Demand A) := by
  letI := demanded A
  exact Nat.sub_add_cancel (Fintype.card_pos (α:=Demand A))

def schedule (A : Part n) : Fin (steps A+1) ≃ Demand A :=
  let e1 : Fin (steps A + 1) ≃ Fin (demandTags n (partKey A)).length :=
    finCongr ((count A).trans (demandTags_length A).symm)
  let f : Fin (steps A + 1) → Demand A := fun i =>
    ((mem_demandTags A _).mp (List.getElem_mem (e1 i).isLt)).choose
  have hf : ∀ i, sink (f i).val = (demandTags n (partKey A))[e1 i] := fun i =>
    ((mem_demandTags A _).mp (List.getElem_mem (e1 i).isLt)).choose_spec
  have hinj : Function.Injective f := by
    intro i j hij
    have h := (hf i).symm.trans ((congrArg (fun p : Demand A => sink p.val) hij).trans (hf j))
    exact e1.injective (Fin.ext ((List.Nodup.getElem_inj_iff (demandTags_nodup n (partKey A))).mp h))
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by rw [Fintype.card_fin, count]⟩)

def visit (A : Part n) (i : Fin (steps A+1)) := (schedule A i).val

theorem sink_visit (A : Part n) (i : Fin (steps A + 1)) :
    sink (visit A i) =
      (demandTags n (partKey A))[i.val]'(by rw [demandTags_length, ← count]; exact i.isLt) := by
  have h := ((mem_demandTags A _).mp (List.getElem_mem
    ((finCongr ((count A).trans (demandTags_length A).symm)) i).isLt)).choose_spec
  simpa [visit, schedule] using h

@[simp] theorem visit_target (A : Part n) (i : Fin (steps A+1)) :
    target (visit A i) = A := (schedule A i).property

theorem covers (p : Sink n) : ∃ i, visit (target p) i = p := by
  obtain ⟨i,hi⟩ := (schedule (target p)).surjective ⟨p,rfl⟩
  exact ⟨i,congrArg Subtype.val hi⟩

abbrev Stage (n : ℕ) [NeZero n] := Σ A : Part n, Fin (steps A)
abbrev Wire (n : ℕ) [NeZero n] := Label n ⊕ Stage n ⊕ Stage n
def old (l : Label n) : Wire n := .inl l
def fresh (A : Part n) (i : Fin (steps A)) : Wire n := .inr (.inl ⟨A,i⟩)
def bottleneck (A : Part n) (i : Fin (steps A)) : Wire n := .inr (.inr ⟨A,i⟩)

def width (w : Label n → ℕ) : Wire n → ℕ
  | .inl l => w l
  | .inr (.inl j) | .inr (.inr j) => w (src j.1)

end Lifted

open Lean in
run_cmd do
  for n in #[``Lifted.demandTags, ``Lifted.demandTags_nodup, ``Lifted.mem_demandTags, ``Lifted.demandTags_length, ``Lifted.demanded, ``Lifted.count, ``Lifted.schedule, ``Lifted.sink_visit, ``Lifted.visit_target, ``Lifted.covers, ``Lifted.width] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end

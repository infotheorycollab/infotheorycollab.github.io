import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.MatroidRecover
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.RadialEquivalence
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open StrictLinearIipUndecidability CertGadget Finset CertRec
open InfoTheory.Problems.LinearInformationInequalityDecidability
open scoped Classical
namespace NaturalMatroid
variable {α : Type} [Primcodable α]

/-- Rank axioms on the integer numerator. -/
def IsRank (v : Code) := Algorithm.valid v ∧ ∀ i, v.1.vector {i} ≤ 1

/-- Conjecture 10.2, on explicit integer rank tables. -/
def KT2 := ∃ bad : Code → Prop, REPred bad ∧ ∀ v, IsRank v → (bad v ↔ ¬ AMEM v)

/-- CITED: Kupavskii–Terekhov 2610.27892v1, Theorems 2.4 and 2.7
(the latter citing Matúš, Theorem 4). The inverse uses grouping below. -/
def ExpansionLaw := ∀ v w : Code, Algorithm.valid v → ∀ b : Fin w.1.arity ≃ Atom v,
  Realizes v w b → IsRank w ∧ (AMEM v → AMEM w)

def positive (v : Code) := 0 < (copiesOf v).length

lemma reduction (h : ExpansionLaw) {bad : Code → Prop}
    (hb : ∀ w, IsRank w → (bad w ↔ ¬ AMEM w)) (v : Code) :
    ¬ AMEM v ↔ ¬ Algorithm.valid v ∨ positive v ∧ bad (table v) := by
  by_cases hv : Algorithm.valid v
  · simp only [hv,not_true_eq_false,false_or]
    constructor
    · intro hn
      have hp := nonempty v hv hn
      have hr := realizes v hv hp
      exact ⟨hp,(hb _ (h _ _ hv _ hr).1).mpr fun hw => hn (reverse _ hv hr hw)⟩
    rintro ⟨hp,hn⟩ ha
    obtain ⟨hm,he⟩ := h _ _ hv _ (realizes v hv hp)
    exact (hb _ hm).mp hn (he ha)
  exact iff_of_true (fun ha => hv (Known.almostEntropic_isPolymatroid
    ((AMEM_iff_numerator v).mp ha))) (.inl hv)

theorem kt_iff (h : ExpansionLaw) : KT2 ↔ CoREPred AMEM := by
  refine ⟨?_,fun ha => ⟨_,ha,fun _ _ => Iff.rfl⟩⟩
  rintro ⟨bad,hr,hb⟩
  have hp : PrimrecPred positive :=
    Primrec.nat_lt.comp (Primrec.const 0) (Primrec.list_length.comp prim_copies)
  obtain ⟨f,hf,he⟩ := re_iff_stage.mp (re_preimage hr prim_table.to_comp)
  let step := fun v k => decide (¬ Algorithm.valid v) || (decide (positive v) && f v k)
  have hs : Computable₂ step :=
    Primrec.or.to_comp.comp (Algorithm.prim_valid.not.computablePred.decide.comp Computable.fst)
      (Primrec.and.to_comp.comp (hp.computablePred.decide.comp Computable.fst) hf)
  refine re_iff_stage.mpr ⟨step,hs,fun v => ?_⟩
  rw [reduction h hb,he v]
  simp only [step,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro (hv|⟨hp,k,hk⟩)
    · exact ⟨0,.inl hv⟩
    exact ⟨k,.inr ⟨hp,hk⟩⟩
  rintro ⟨k,hv|⟨hp,hk⟩⟩
  · exact .inl hv
  exact .inr ⟨hp,k,hk⟩

theorem equivalent (h : ExpansionLaw) :
    (KT2 ↔ Radial.HCG) ∧ (KT2 ↔ REPred SIIP) := by
  have he := (kt_iff h).trans Radial.equivalent.1.symm
  exact ⟨he,he.trans Radial.equivalent.2⟩

end NaturalMatroid

open Lean in
run_cmd do
  for n in #[``NaturalMatroid.reduction, ``NaturalMatroid.kt_iff, ``NaturalMatroid.equivalent] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end

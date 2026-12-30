import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.RankReduction
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open StrictLinearIipUndecidability CertGadget CertRec
open InfoTheory.Problems.LinearInformationInequalityDecidability
open scoped Classical
namespace Algorithm
variable {P : Graph → Prop} {a b : Graph → ℝ}

/-- A comparison on promised inputs. Run both semideciders and return
the first answer. Both answers are allowed inside the open gap. -/
def OnClass (P : Graph → Prop) (a : Graph → ℝ) :=
  ∃ Y N : Query Graph → Prop, REPred Y ∧ REPred N ∧
    ∀ g, P g → ∀ p q k : ℕ, (Y (g,p,q,k) ∨ N (g,p,q,k)) ∧
      (Y (g,p,q,k) → (p:ℝ)/(q+1:ℝ) - 1/(k+1:ℝ) < a g) ∧
      (N (g,p,q,k) → a g < (p:ℝ)/(q+1:ℝ) + 1/(k+1:ℝ))

lemma OnClass.congr (h : OnClass P a) (he : ∀ g, P g → a g = b g) : OnClass P b := by
  obtain ⟨Y,N,hy,hn,h⟩ := h
  exact ⟨Y,N,hy,hn,fun g hg => by rw [← he g hg];exact h g hg⟩

lemma Weak.onClass (h : Weak a) : OnClass P a := by
  obtain ⟨f,hf,h⟩ := h
  have ht : ComputablePred (fun x => f x = true) :=
    (Primrec.beq.to_comp.comp hf (Computable.const true)).computablePred
  refine ⟨_,_,ht.to_re,ht.not.to_re,fun g _ p q k =>
    ⟨em _,?_,?_⟩⟩
  · intro hy
    by_contra! he
    simp [(h g p q k).2 he] at hy
  · exact fun hn => lt_of_not_ge fun he => hn ((h g p q k).1 he)

lemma onClass_of_cuts (hl : Lower a) (hu : Upper b) (he : ∀ g, P g → a g = b g) :
    OnClass P a := by
  have hf : Computable (fun x : Query Graph => (x.1,x.2.1,x.2.2.1)) :=
    Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
      (Computable.fst.comp (Computable.snd.comp Computable.snd)))
  refine ⟨_,_,re_preimage hl hf,re_preimage hu prim_right.to_comp,fun g hg p q k => ?_⟩
  change ((p:ℝ)/(q+1:ℝ) < a g ∨ b g < _) ∧
    ((p:ℝ)/(q+1:ℝ) < a g → _) ∧ (b g < _ → _)
  rw [right_value,← he g hg]
  exact ⟨(lt_or_ge ((p:ℝ)/(q+1:ℝ)) (a g)).imp_right
    (fun h => h.trans_lt (lt_add_of_pos_right _ (by positivity))),
    fun h => (sub_le_self _ (by positivity)).trans_lt h,id⟩

end Algorithm

open Lean in
run_cmd do
  for n in #[``Algorithm.OnClass.congr, ``Algorithm.Weak.onClass, ``Algorithm.onClass_of_cuts] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end

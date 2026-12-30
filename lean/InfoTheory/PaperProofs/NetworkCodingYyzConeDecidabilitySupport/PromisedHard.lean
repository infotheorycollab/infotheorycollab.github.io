import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GraphFamilies
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open StrictLinearIipUndecidability CertGadget CertRec
open InfoTheory.Problems.LinearInformationInequalityDecidability
open scoped Classical
namespace Algorithm
open Gadget InfoTheory.Problems.NetworkCodingCapacityDecidability
open Screening

variable {W : Type} [Primcodable W] {wp : W → Prop}

/-- The conditional group input in mask coordinates. Only the
nontrivial-word direction uses Yashfe's finite-family construction. -/
structure WordReduction (wp : W → Prop) where
  family : W → List Code
  effective : Computable family
  promised : ∀ w, ∀ v ∈ family w, promise v
  accepts : ∀ w, ¬ wp w ↔ ∃ v ∈ family w, AMEM v

def restricted (P : Graph → Prop) (g : Graph) :=
  P g ∧ zero g = capacity g ∧ capacity g ≤ 1

def recognizes (P : Graph → Prop) (a : Graph → ℝ) (r : Graph → Prop) :=
  ∀ g, restricted P g → (r g ↔ 1 ≤ a g)

def HardOn (P : Graph → Prop) (a : Graph → ℝ) :=
  (¬ ∃ r, REPred r ∧ recognizes P a r) ∧
  (¬ ∃ r, ComputablePred r ∧ recognizes P a r) ∧
  ¬ ∃ b : Graph → ℕ × ℕ, Computable b ∧
    ∀ g, restricted P g → a g < 1 → ((b g).1+1:ℝ)/((b g).2+1:ℝ) ≤ 1-a g

theorem hardOn {P : Graph → Prop} {a : Graph → ℝ}
    (d : WordReduction wp) (hr : REPred wp) (hu : ¬ ComputablePred wp)
    {f : Code → Graph} (hf : Computable f) (hm : ∀ v, promise v → P (f v))
    (he : ∀ v, promise v → atOne v (f v))
    (hz : ∀ g, P g → zero g = capacity g)
    (ha : ∀ g, P g → a g = capacity g) : HardOn P a := by
  have hn : ¬ ∃ r, REPred r ∧ recognizes P a r := by
    rintro ⟨r,hc,hs⟩
    apply Threshold.family_not_re (accept:=fun v => r (f v)) hr hu d.effective _
      (re_preimage hc hf)
    intro w
    rw [d.accepts]
    refine exists_congr fun v => and_congr_right fun hv => ?_
    have hp := d.promised w v hv
    have hg := hm v hp
    obtain ⟨hb,hi⟩ := he v hp
    rw [hs _ ⟨hg,hz _ hg,hb⟩,ha _ hg,← hi]
    exact ⟨fun h => h.ge,le_antisymm hb⟩
  refine ⟨hn,fun ⟨r,hc,hs⟩ => hn ⟨r,hc.to_re,hs⟩,?_⟩
  rintro ⟨b,hb,hg⟩
  have hk := Computable.snd.comp hb
  apply hn
  refine ⟨_,re_preimage lower (Computable.id.pair (hk.pair hk)),fun g hp => ?_⟩
  let k := (b g).2
  change ((k:ℝ)/(k+1:ℝ) < capacity g) ↔ 1 ≤ a g
  rw [← ha g hp.1,show (k:ℝ)/(k+1:ℝ) = 1 - 1/(k+1:ℝ) by field_simp;ring]
  constructor
  · intro h
    by_contra! hlt
    have he : 1/(k+1:ℝ) ≤ 1-a g :=
      (div_le_div_of_nonneg_right (by simp) (by positivity)).trans (hg g hp hlt)
    linarith only [h,he]
  exact fun h => (sub_lt_self _ (by positivity)).trans_le h

end Algorithm

open Lean in
run_cmd do
  for n in #[``Algorithm.hardOn] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end

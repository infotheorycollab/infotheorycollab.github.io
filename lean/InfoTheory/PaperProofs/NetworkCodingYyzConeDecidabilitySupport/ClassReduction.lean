import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ClassComparison
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open StrictLinearIipUndecidability CertGadget CertRec
open InfoTheory.Problems.LinearInformationInequalityDecidability
open scoped Classical
namespace Algorithm
variable {P : Graph → Prop} {a b : Graph → ℝ}

theorem OnClass.search (h : OnClass P a) :
    ∃ bad : Graph → Prop, REPred bad ∧ ∀ g, P g → (bad g ↔ a g < 1) := by
  obtain ⟨Y,N,_,hn,h⟩ := h
  have hf : Computable (fun x : Graph × ℕ => (x.1,x.2,x.2,x.2)) :=
    Computable.fst.pair (Computable.snd.pair (Computable.snd.pair Computable.snd))
  refine ⟨_,re_exists_nat (re_preimage hn hf),fun g hg => ?_⟩
  change (∃ k, N (g,k,k,k)) ↔ _
  have e (k : ℕ) : (k:ℝ)/(k+1:ℝ) = 1 - 1/(k+1:ℝ) := by field_simp;ring
  constructor
  · rintro ⟨k,hk⟩
    simpa only [e,sub_add_cancel] using (h g hg k k k).2.2 hk
  intro ha
  obtain ⟨k,hk⟩ := exists_nat_gt (2/(1-a g))
  have h1 : 2/(k+1:ℝ) < 1-a g := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith only [ha,(div_lt_iff₀ (sub_pos.mpr ha)).mp hk]
  refine ⟨k,(h g hg k k k).1.resolve_left fun hy => ?_⟩
  have he := (h g hg k k k).2.1 hy
  rw [e,sub_sub,← add_div,one_add_one_eq_two] at he
  linarith only [he,h1]

theorem OnClass.nets (h : OnClass P a) {f : Code → Graph} (hf : Computable f)
    (hp : ∀ v, promise v → P (f v))
    (he : ∀ v, promise v → (a (f v) < 1 ↔ ¬ AMEM v)) : Radial.HCG := by
  obtain ⟨bad,hr,hb⟩ := h.search
  obtain ⟨u,hu,heq⟩ := re_iff_stage.mp (re_preimage hr hf)
  let step := fun v k => decide (¬ valid v) || (decide (promise v) && u v k)
  have hs : Computable₂ step :=
    Primrec.or.to_comp.comp (prim_valid.not.computablePred.decide.comp Computable.fst)
      (Primrec.and.to_comp.comp (prim_promise.computablePred.decide.comp Computable.fst) hu)
  refine Radial.equivalent.1.mpr (re_iff_stage.mpr ⟨step,hs,fun v => ?_⟩)
  rw [amem_criterion (a:=a ∘ f) he]
  simp only [step,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Function.comp_apply]
  constructor
  · rintro (hv|⟨hv,ha⟩)
    · exact ⟨0,.inl hv⟩
    obtain ⟨k,hk⟩ := (heq v).mp ((hb _ (hp v hv)).mpr ha)
    exact ⟨k,.inr ⟨hv,hk⟩⟩
  rintro ⟨k,hv|⟨hv,hk⟩⟩
  · exact .inl hv
  exact .inr ⟨hv,(hb _ (hp v hv)).mp ((heq v).mpr ⟨k,hk⟩)⟩

end Algorithm

open Lean in
run_cmd do
  for n in #[``Algorithm.OnClass.search, ``Algorithm.OnClass.nets] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end

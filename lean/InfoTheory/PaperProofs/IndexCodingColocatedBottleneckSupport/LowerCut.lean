import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Promised
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.GapSearch
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.RankReduction
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
open Render
namespace UpperCut

open Filter

theorem rate_above (h : Render.uniform) :
    REPred (fun x : Pair => (x.2 : ℝ) < rate x.1) := by
  obtain ⟨a,ha,he⟩ := h
  let f : Pair → ℕ → Render.Input := fun x k => (x.1,x.2*(k+1)+1,k,k)
  have hf : Computable₂ f :=
    (Computable.fst.comp Computable.fst).pair ((Computable.succ.comp
      (Primrec.nat_mul.to_comp.comp (Computable.snd.comp Computable.fst)
        (Computable.succ.comp Computable.snd))).pair (Computable.snd.pair Computable.snd))
  apply re_iff_stage.mpr
  refine ⟨fun x k => !(a (f x k)),Primrec.not.to_comp.comp (ha.comp hf),?_⟩
  intro x
  have hs (k : ℕ) : (rate x.1 ≤ x.2 → a (f x k) = true) ∧
      ((x.2:ℝ) + 2/(k+1:ℝ) ≤ rate x.1 → a (f x k) = false) := by
    have hb := he x.1 (x.2*(k+1)+1) k k
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_one,add_div,
      mul_div_cancel_right₀ _ (by positivity),add_sub_cancel_right,add_assoc,← add_div,
      one_add_one_eq_two] at hb
    exact hb
  constructor
  · intro hg
    have ht : Tendsto (fun k : ℕ => (2:ℝ)/(k+1:ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop)
    obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds (sub_pos.mpr hg))).exists
    have hf' : a (f x k) = false := (hs k).2 (by linarith)
    exact ⟨k, by simp [hf']⟩
  rintro ⟨k,hk⟩
  by_contra! hh
  simp [(hs k).1 hh] at hk

end UpperCut

open Lean in
run_cmd do
  for n in #[``UpperCut.rate_above] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end

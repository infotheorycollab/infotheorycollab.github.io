import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Coupling
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Information

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer ShearerGibbsStability
variable {Ω B G : Type} [Fintype Ω] [Fintype B] [Fintype G] {n : ℕ}

theorem conditional_sum (P : ProbDist Ω) (x : Ω → Fin n → G) (y : Ω → B) :
    given P x y ≤ ∑ i, given P (fun w => x w i) y := by
  have h (s : Finset (Fin n)) :
      given P (pick x s) y ≤ ∑ i ∈ s, given P (fun w => x w i) y := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact (conditional_polymatroid P x y).1.le
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      apply le_trans _ (add_le_add le_rfl ih)
      have hs : H P (pair (pick x (insert i s)) y) + H P y ≤
          H P (pair (fun w => x w i) y) + H P (pair (pick x s) y) := by
        apply H_sub <;> simp only [pair, Prod.mk.injEq, pick_eq, Finset.mem_insert] <;> grind
      unfold given
      linarith
  have e : given P (pick x Finset.univ) y = given P x y := by
    unfold given
    congr 1
    apply H_eq
    simp [pair, pick, funext_iff]
  exact e ▸ h Finset.univ

def changeRate (P : ProbDist Ω) (x y : Ω → G) :=
  mean P (fun w => mismatch (x w) (y w))

lemma changeRate_eq (P : ProbDist Ω) (x y : Ω → G) :
    changeRate P x y = estErrorProb (P.map (pair x y)) id := by
  let f : G × G → ℝ := fun p => mismatch p.1 p.2
  change mean P (f ∘ pair x y) = _
  rw [← mean_map]
  simp [mean,f,mismatch,estErrorProb,mul_ite,eq_comm]

lemma changeRate_mem (P : ProbDist Ω) (x y : Ω → G) :
    changeRate P x y ∈ Icc (0:ℝ) 1 := by
  rw [changeRate_eq]
  exact ⟨estErrorProb_nonneg _ _,estErrorProb_le_one _ _⟩

theorem letter_bound (P : ProbDist Ω) (x y : Ω → G) (hc : 2 ≤ Fintype.card G) :
    given P x y ≤ Real.qaryEntropy (Fintype.card G) (changeRate P x y) / Real.log 2 := by
  let Q := P.map (pair x y)
  have hf := fano_inequality Q id hc
  have he : condEntropy Q = given P x y := by
    unfold condEntropy given H
    rw [← Known.Operational.map_snd_eq_snd]
    dsimp only [Q]
    rw [map_comp_eq]
    rfl
  rw [he, binaryEntropy_eq_binEntropy_div (estErrorProb_nonneg Q id)
    (estErrorProb_le_one Q id)] at hf
  rw [changeRate_eq,Real.qaryEntropy]
  push_cast
  apply hf.trans_eq
  unfold log2 Q
  ring

theorem conditional_change (P : ProbDist Ω) (x y : Ω → Fin n → G) (b : Ω → B)
    (hc : 2 ≤ Fintype.card G) :
    given P x b ≤ given P y b +
      (∑ i, Real.qaryEntropy (Fintype.card G)
        (changeRate P (fun w => x w i) (fun w => y w i))) / Real.log 2 := by
  have h : given P x b ≤ given P y b + given P x y := by
    have h' : H P (pair x b) + H P y ≤ H P (pair y b) + H P (pair x y) := by
      apply H_sub <;> simp only [pair,Prod.mk.injEq] <;> grind
    unfold given
    linarith
  rw [Finset.sum_div]
  refine h.trans (add_le_add le_rfl ((conditional_sum P x y).trans ?_))
  refine Finset.sum_le_sum fun i _ => le_trans ?_
    (letter_bound P (fun w => x w i) (fun w => y w i) hc)
  exact given_le P _ fun _ _ e => congrFun e i

open Lean in
run_cmd do
  for n in #[``conditional_sum, ``changeRate_mem, ``letter_bound, ``conditional_change] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end

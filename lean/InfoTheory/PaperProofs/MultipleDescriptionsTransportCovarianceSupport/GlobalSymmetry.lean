import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.GlobalOrbit
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
open Real Set Filter Topology

open Structure InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open scoped Classical

open InfoTheory.Bridge

lemma marginal_swap (t : Atom) (x : Bool) :
    ((law (push swap t)).map src).pmf x = ((law t).map src).pmf x := by
  rw [law_push,map_comp_eq];rfl

lemma marginal_flip (t : Atom) (x : Bool) :
    ((law (push flip t)).map src).pmf x = ((law t).map src).pmf (!x) := by
  rw [law_push,map_comp_eq]
  simp only [ProbDist.map,Function.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : src i = !x
  · have e : src (flip i) = x := by simp [show src (flip i) = !src i by rfl,h]
    simp [h,e]
  · have e : src (flip i) ≠ x := by
      intro he
      exact h (by rw [← he];exact (Bool.not_not _).symm)
    simp [h,e]

lemma flip_fixed {t : Atom} (h : t ∈ fixed fair Bool Bool Bool) :
    push flip t ∈ fixed fair Bool Bool Bool := by
  intro x
  rw [marginal_flip,h (!x),fair_pmf,fair_pmf]

lemma swap_fixed {t : Atom} (h : t ∈ fixed fair Bool Bool Bool) :
    push swap t ∈ fixed fair Bool Bool Bool := by
  intro x
  rw [marginal_swap,h x]

lemma budgets (v : Fin 6 → ℝ) {R d D : ℝ} (h0 : v 2 ≤ d)
    (hs : (v 3 + v 4)/2 ≤ D) (hr : v 5 ≤ R) (h : v 0 + v 1 ≤ v 5) (k : Fin 6) :
    1/4*v k + 1/4*v k + 1/4*(![v 1,v 0,v 2,v 4,v 3,v 5] k) +
      1/4*(![v 1,v 0,v 2,v 4,v 3,v 5] k) ≤ cap (sym R d D) k := by
  fin_cases k <;> norm_num [cap,sym] <;> linarith only [h0,hs,hr,h]

def orbit (t : Atom) : Fin 4 → Atom :=
  ![t,push flip t,push swap t,push flip (push swap t)]

lemma average (t : Atom) (f : Atom → ℝ) :
    ∑ i : Fin 4, 1/4 * f (orbit t i) =
      1/4*f t + 1/4*f (push flip t) + 1/4*f (push swap t) +
        1/4*f (push flip (push swap t)) := by
  rw [Fin.sum_univ_four]
  <;> rfl

lemma avgMarginal (t : Atom) (x : Bool) :
    ∑ i : Fin 4, 1/4 * ((law (orbit t i)).map src).pmf x = fair.pmf x := by
  rw [average t (fun s => ((law s).map src).pmf x)]
  rw [marginal_flip,marginal_flip,marginal_swap,marginal_swap,fair_pmf]
  have ha := ((law t).map src).sum_one
  rw [Fintype.sum_bool] at ha
  generalize ((law t).map src) = Q at *
  cases x <;> simp only [Bool.not_true,Bool.not_false] <;> linarith only [ha]

lemma avgCost (t : Atom) {R d D : ℝ} (h0 : costs dHam fair t 2 ≤ d)
    (hs : (costs dHam fair t 3 + costs dHam fair t 4)/2 ≤ D)
    (hr : costs dHam fair t 5 ≤ R) (k : Fin 6) :
    ∑ i : Fin 4, 1/4 * costs dHam fair (orbit t i) k ≤ cap (sym R d D) k := by
  rw [average t (fun s => costs dHam fair s k)]
  rw [flip_cost,flip_cost,swap_cost]
  exact budgets _ h0 hs hr (individual_sum t) k

theorem symmetric (eg : Bool) (t : Atom) (hf : eg = true → t ∈ fixed fair Bool Bool Bool)
    {R d D : ℝ} (h0 : costs dHam fair t 2 ≤ d)
    (hs : (costs dHam fair t 3 + costs dHam fair t 4)/2 ≤ D)
    (hr : costs dHam fair t 5 ≤ R) : sym R d D ∈ raw dHam fair eg := by
  let z := orbit t
  refine ⟨4,fun _ => 1/4,z,⟨⟨fun _ => by norm_num,by norm_num⟩,?_,?_⟩,?_⟩
  · exact avgMarginal t
  · exact avgCost t h0 hs hr
  intro e i
  fin_cases i
  · exact hf e
  · exact flip_fixed (hf e)
  · exact swap_fixed (hf e)
  · exact flip_fixed (swap_fixed (hf e))

open Lean in
run_cmd do
  for n in #[``marginal_flip, ``marginal_swap, ``symmetric] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
end

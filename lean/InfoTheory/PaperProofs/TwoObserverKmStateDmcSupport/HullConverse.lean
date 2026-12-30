import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.HullRecursion

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer InfoTheory.Known.Operational
namespace Frontier
variable {G Ω B : Type} [Fintype G] [AddCommGroup G] [Fintype Ω] [Fintype B] {n : ℕ}

lemma constant_word (P : ProbDist Ω) (t : Ω → Fin 0 → G) (b : Ω → B) :
    given P t b = 0 := by
  apply sub_eq_zero.mpr
  apply H_eq
  intro i j
  simp [pair,Subsingleton.elim (t i) (t j)]

theorem single_letter (ν : ProbDist G) (P : ProbDist Ω) (t : Ω → Fin n → G)
    (b : Ω → B) (hn : 0 < n) :
    ∃ f : ℝ, (f/n,(f - given P t b)/n) ∈ hull ν ∧ f ≤ noisyEntropy ν P t b := by
  induction n with
  | zero => omega
  | succ k ih =>
    let a := given (ν.prod P) (fun z => head t z.2 + z.1) (pair (tail t) b ∘ Prod.snd)
    let u := given P (head t) (pair (tail t) b)
    have ha : (a,a-u) ∈ hull ν := hull_letter ν P (head t) (pair (tail t) b)
    have hb := noisy_split ν P t b
    rw [split_given]
    by_cases hk : k = 0
    · subst k
      rw [constant_word,add_zero]
      refine ⟨a,by simpa using ha,?_⟩
      exact le_trans (le_add_of_nonneg_right (given_nonneg _ _ _)) hb
    obtain ⟨f,hf,hg⟩ := ih (tail t) (Nat.pos_of_ne_zero hk)
    refine ⟨a+f,?_,le_trans (add_le_add le_rfl hg) hb⟩
    have hp : 0 < (k:ℝ) := by positivity
    let r := (1:ℝ)/(k+1)
    let s := (k:ℝ)/(k+1)
    have hr : 0 ≤ r := by unfold r;positivity
    have hs : 0 ≤ s := by unfold s;positivity
    have he : r+s = 1 := by unfold r s;field_simp;ring
    have hm := (convex_convexHull ℝ _ : Convex ℝ (hull ν)) ha hf hr hs he
    have eq : ((a+f)/((k+1:ℕ):ℝ),(a+f-(u+given P (tail t) b))/((k+1:ℕ):ℝ)) =
        r • (a,a-u) + s • (f/k,(f-given P (tail t) b)/k) := by
      apply Prod.ext <;> simp [r,s,smul_eq_mul] <;> field_simp <;> ring
    exact eq.symm ▸ hm

end Frontier

open Lean in
run_cmd do
  for n in #[``Frontier.single_letter] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end

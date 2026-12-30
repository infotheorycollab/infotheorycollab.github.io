import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Conditional

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer
namespace Frontier
variable {Ω G U V : Type} [Fintype Ω] [Fintype G] [Fintype U] [Fintype V]
  [AddCommGroup G]

/-- Both entropy bounds with only a single residual term. In the second
bound we cancel the common conditioning before using independent input. -/
theorem state_cuts (P : ProbDist Ω) (s t x : Ω → G) (u : Ω → U) (v : Ω → V)
    (hu : Det u s) (ht : H P s ≤ H P t) (hi : info P x (pair s t) = 0) :
    let a := x + s
    let e := given P x (pair u v)
    given P s (pair a v) ≤ H P u + e ∧
      given P s (pair a v) - given P t (pair a v) ≤ H P v - H P x + e := by
  intro a e
  have hs : given P s (pair a v) ≤ H P u + e := by
    have h1 : given P s (pair a v) ≤ given P (pair s u) (pair a v) := by
      unfold given
      refine sub_le_sub ?_ le_rfl
      apply H_le
      intro i j h
      simp only [pair,Prod.mk.injEq] at h ⊢
      exact ⟨h.1.1,h.2⟩
    rw [given_chain] at h1
    have ha : given P s (pair u (pair a v)) = given P x (pair u (pair a v)) := by
      apply given_factors
      intro i j h
      have h' : x i + s i = x j + s j := congrArg Prod.fst (congrArg Prod.snd h)
      constructor <;> intro eq <;> rw [eq] at h'
      · exact add_right_cancel h'
      exact add_left_cancel h'
    rw [ha] at h1
    rw [add_comm] at h1
    refine h1.trans (add_le_add (given_le_H _ _ _) ?_)
    apply given_le
    intro i j h
    simp only [pair,Prod.mk.injEq] at h ⊢
    exact ⟨h.1,h.2.2⟩
  refine ⟨hs,?_⟩
  have hsa : H P (pair s (pair a v)) ≤ H P s + H P v + e := by
    have he : H P (pair s (pair a v)) = H P (pair x (pair s v)) := by
      apply H_eq
      intro i j
      simp only [pair,a,Pi.add_apply,Prod.mk.injEq]
      constructor
      · rintro ⟨h1,h2,h3⟩
        rw [h1] at h2
        exact ⟨add_right_cancel h2,h1,h3⟩
      rintro ⟨h1,h2,h3⟩
      exact ⟨h2,by rw [h1,h2],h3⟩
    have h1 := info_nonnegative P s v
    have h2 : given P x (pair s v) ≤ e := by
      apply given_le
      intro i j h
      simp only [pair,Prod.mk.injEq] at h ⊢
      exact ⟨hu i j h.1,h.2⟩
    unfold info at h1
    unfold given at h2
    linarith
  have hta : H P t + H P x ≤ H P (pair t (pair a v)) := by
    have hg : given P a (pair s t) = given P x (pair s t) := by
      apply given_factors
      intro i j h
      have hs : s i = s j := congrArg Prod.fst h
      simp [a,hs]
    have h1 : given P a (pair s t) ≤ given P a t :=
      given_le P a fun _ _ h => congrArg Prod.snd h
    have h2 : H P (pair a t) ≤ H P (pair t (pair a v)) := by
      apply H_le
      simp only [pair,Prod.mk.injEq]
      grind
    rw [info_eq] at hi
    unfold given at h1 hi hg
    linarith
  unfold given
  linarith

end Frontier

open Lean in
run_cmd do
  for n in #[``Frontier.state_cuts] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end

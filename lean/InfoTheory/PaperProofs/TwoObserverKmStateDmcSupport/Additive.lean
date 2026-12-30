import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Rigidity

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer

variable {Ω G U V X : Type} [Fintype X] [Fintype Ω] [Fintype G] [AddCommGroup G] [Fintype U] [Fintype V]

/-- T and (X,Z) are independent, with T uniform. The group may itself
be a full block alphabet, and X need not have independent coordinates. -/
theorem additive_state (P : ProbDist Ω) (x : Ω → X) (enc : X → G) (z t : Ω → G) (u : Ω → U) (v : Ω → V)
    (hx : info P x z = 0) (ht : info P t (pair x z) = 0)
    (hunif : H P t = log2 (Fintype.card G))
    (hu : Det u (t + z)) (hv : Det v (pair t ((enc ∘ x) + z))) :
    State P x z ((enc ∘ x)+z) u v (pair t ((enc ∘ x)+z)) := by
  have he : H P (pair x ((enc ∘ x) + z)) = H P (pair x z) := by
    apply H_eq
    intro i j
    simp only [pair, Prod.mk.injEq, Pi.add_apply, Function.comp_apply]
    constructor
    · rintro ⟨a,b⟩
      rw [a] at b
      exact ⟨a, add_left_cancel b⟩
    · rintro ⟨a,b⟩
      exact ⟨a, by rw [a,b]⟩
  have hh : H P (pair (t + z) (pair x z)) = H P (pair t (pair x z)) := by
    apply H_eq
    intro i j
    simp only [pair, Prod.mk.injEq, Pi.add_apply, Function.comp_apply]
    constructor
    · rintro ⟨a,b,c⟩
      rw [c] at a
      exact ⟨add_right_cancel a,b,c⟩
    · rintro ⟨a,b,c⟩
      exact ⟨by rw [a,c],b,c⟩
  have htz : info P t (pair x ((enc ∘ x)+z)) = 0 := by
    refine le_antisymm (le_trans (info_le P t _ (pair x z) ?_) ht.le)
      (info_nonnegative P _ _)
    intro i j h
    simp only [pair, Prod.mk.injEq, Pi.add_apply, Function.comp_apply] at h ⊢
    rw [h.1,h.2]
    exact ⟨rfl,rfl⟩
  refine ⟨?_, ?_, ?_, (fun _ _ e => congrArg Prod.snd e), hv, ?_, ?_⟩
  · rw [info_flip]
    apply le_antisymm _ (info_nonnegative _ _ _)
    refine (info_le P _ _ _ hu).trans ?_
    rw [info_flip]
    have ha : H P (t + z) ≤ log2 (Fintype.card G) := shannonEntropy_le_log2_card _
    unfold info at ht ⊢
    linarith
  · unfold info at hx ⊢
    linarith
  · rw [info_chain, cinfo_flip, ← sub_eq_zero]
    have h₁ := info_chain P t x ((enc ∘ x)+z)
    linarith [info_nonnegative P t ((enc ∘ x)+z), cinfo_nonnegative P t x ((enc ∘ x)+z)]
  · intro i j hij
    simp only [pair, Prod.mk.injEq, Pi.add_apply, Function.comp_apply] at hij
    obtain ⟨a,b⟩ := hij
    rw [b] at a
    exact add_left_cancel a
  · intro i j hij
    exact congrArg₂ (· + ·) (congrArg enc (congrArg Prod.snd hij)) (congrArg Prod.fst hij)

open Lean in
run_cmd do
  for n in #[``additive_state] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end

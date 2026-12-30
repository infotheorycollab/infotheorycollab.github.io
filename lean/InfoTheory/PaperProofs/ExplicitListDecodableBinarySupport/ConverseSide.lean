import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConversePlan

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {s N q : ℕ} {Ω γ β : Type} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ArrayRows s N q) (W : Ω → γ)

lemma next_refines (j : Fin s) {x w : Ω} (h : side X W (j.val+1) x = side X W (j.val+1) w) :
    side X W j.val x = side X W j.val w ∧ X x j = X w j := by
  simp only [side,pair,past,Prod.mk.injEq,prior_step] at h ⊢
  exact ⟨⟨h.1.1,h.2⟩,h.1.2⟩

lemma last_eq (x w : Ω) :
    side X W s x = side X W s w ↔ pair X W x = pair X W w := by
  simp [side,past,pair,prior,funext_iff]

lemma initial_eq (x w : Ω) :
    side X W 0 x = side X W 0 w ↔ W x = W w := by
  simp [side,past,pair,prior_eq]

lemma telescoping (f : ℕ → ℝ) :
    ∑ j : Fin s, (f j.val - f (j.val+1)) = f 0 - f s := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f i - f (i+1)),Finset.sum_range_sub']

lemma row_chain (w : Ω) :
    ∑ j : Fin s, z (side X W j.val) (row X j) w = z W X w := by
  have he (j : Fin s) :
      size (pair (side X W j.val) (row X j)) w = size (side X W (j.val+1)) w := by
    apply size_eq
    intro x
    simp [side,pair,row,past,prior_step,and_assoc,and_comm,and_left_comm]
  have h0 : size (side X W 0) w = size W w := size_eq w (fun x => initial_eq X W x w)
  have hs : size (side X W s) w = size (pair W X) w :=
    size_eq w (fun x => by rw [last_eq];simp [pair,and_comm])
  unfold z
  simp_rw [he]
  rw [telescoping (fun i => log (size (side X W i) w)),h0,hs]

lemma row_chain_av :
    av (z trivObs X) ≤ av (z trivObs W) +
      ∑ j : Fin s, av (z (side X W j.val) (row X j)) := by
  have h := chain_le trivObs X W
  rw [z_congr (u:=pair trivObs W) (v:=W) X (fun _ _ => by simp [trivObs,pair])] at h
  rw [← av_sum]
  simpa only [row_chain] using h


open Lean in
run_cmd do
  for n in #[``next_refines, ``last_eq, ``initial_eq, ``telescoping, ``row_chain, ``row_chain_av] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end

import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseChain

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {Ω α β γ : Type} [Fintype Ω] [Nonempty Ω] [Fintype β]
    {I : Type} [Fintype I] (U : I → Ω → α) (X : I → Ω → β)

def phi (W : Ω → γ) := ∑ i, av (z (pair (U i) W) (X i))

lemma phi_pos (W : Ω → γ) : 0 ≤ phi U X W :=
  Finset.sum_nonneg (fun _ _ => av_pos (z_pos _ _))

lemma phi_bound (W : Ω → γ) : phi U X W ≤ Fintype.card I * log (Fintype.card β) := by
  simpa [phi] using Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => alphabet_entropy (pair (U i) W) (X i))

lemma cell_eq (u : Ω → α) (x w : Ω) : cell u x = cell u w ↔ u x = u w := by
  constructor
  · intro h
    rw [← mem_cell,← h]; simp
  · intro h; simp [cell,h]

lemma fiber_copy (u : Ω → γ) :
    phi U X (cell u) = phi U X u ∧
    z trivObs (cell u) = z trivObs u := by
  constructor
  · exact Finset.sum_congr rfl (fun i _ => congrArg av
      (z_congr (X i) (fun x w => by simp [pair,cell_eq])))
  · funext w; rw [z_triv,z_triv,size_eq (u:=cell u) (v:=u) w (fun x => cell_eq u x w)]

theorem decrement {k : ℝ} (hk : 0 < k) :
    ∃ W : Ω → Finset Ω,
      k*av (z trivObs W) ≤ Fintype.card I * log (Fintype.card β) ∧
      ∀ (A : Type) [Fintype A] (S : Ω → A),
        phi U X W - phi U X (pair W S) ≤ k*log (Fintype.card A) := by
  let cost := fun W : Ω → Finset Ω => phi U X W + k*av (z trivObs W)
  obtain ⟨W,_,hW⟩ := Finset.univ.exists_min_image cost Finset.univ_nonempty
  have he (T : Type) (u : Ω → T) :
      phi U X W + k*av (z trivObs W) ≤ phi U X u + k*av (z trivObs u) := by
    obtain ⟨h₁,h₂⟩ := fiber_copy U X u
    rw [← h₁,← h₂]
    exact hW _ (Finset.mem_univ _)
  refine ⟨W,?_,?_⟩
  · have h : z (trivObs (Ω:=Ω)) trivObs = fun _ => 0 := by
      funext w; simp [z_triv,trivObs,size,cell]
    have h' := he _ trivObs
    rw [h,av_const] at h'
    linarith [phi_pos U X W,phi_bound U X (trivObs (Ω:=Ω))]
  · intro A fa S
    have h := (pair_le trivObs W S).trans
      (add_le_add_right (alphabet_entropy trivObs S) _)
    linarith [he _ (pair W S),mul_le_mul_of_nonneg_left h hk.le]


open Lean in
run_cmd do
  for n in #[``phi_pos, ``phi_bound, ``cell_eq, ``fiber_copy, ``decrement] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end

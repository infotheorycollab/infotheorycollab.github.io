import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedIndependent

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [Fintype F] [Fintype V] [Fintype W]

def bad (S : Finset V) {d : ℕ} (L : V →ₗ[F] W) (x : Fin d → S) : ℝ :=
  if LinearIndependent F (fun i => (x i).1) then
    if ∀ i, L (x i).1 = 0 then 1 else 0
  else 0

lemma bad_pos (S : Finset V) {d : ℕ} (L : V →ₗ[F] W) (x : Fin d → S) :
    0 ≤ bad S L x := by unfold bad; split_ifs <;> norm_num

def badSum (S : Finset V) (d : ℕ) (L : V →ₗ[F] W) := ∑ x : Fin d → S, bad S L x

lemma bad_small (S : Finset V) {d : ℕ} (L : V →ₗ[F] W) (h : badSum S d L < 1) :
    (S.filter (fun x => L x = 0)).card ≤ Fintype.card F ^ (d-1) := by
  by_contra! hh
  obtain ⟨x,hx,hi⟩ := large_independent _ hh
  let y := fun i => (⟨x i,(Finset.mem_filter.mp (hx i)).1⟩ : S)
  have he : bad S L y = 1 := by
    have hL (i : Fin d) : L (x i) = 0 := (Finset.mem_filter.mp (hx i)).2
    simp [bad,y,hi,hL]
  exact h.not_ge (he ▸ Finset.single_le_sum (f:=bad S L)
    (fun x _ => bad_pos S L x) (Finset.mem_univ y))

variable [Fintype (V →ₗ[F] W)]

lemma bad_count (S : Finset V) (d : ℕ) :
    (∑ L : V →ₗ[F] W, badSum S d L) * (Fintype.card W:ℝ)^d ≤
      (S.card:ℝ)^d * (Fintype.card (V →ₗ[F] W):ℝ) := by
  unfold badSum
  rw [Finset.sum_comm,Finset.sum_mul]
  have hh (x : Fin d → S) :
      (∑ L : V →ₗ[F] W, bad S L x) * (Fintype.card W:ℝ)^d ≤
        (Fintype.card (V →ₗ[F] W):ℝ) := by
    by_cases hi : LinearIndependent F (fun i => (x i).1)
    · simpa [bad,hi] using (tuple_count (W:=W) hi).le
    · simp [bad,hi]
  simpa [Fintype.card_fun] using Finset.sum_le_sum (s:=Finset.univ) (fun x _ => hh x)


open Lean in
run_cmd do
  for n in #[``bad_pos, ``bad_small, ``bad_count] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end

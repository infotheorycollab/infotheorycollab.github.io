import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseTrial

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {s N q m : ℕ} {p ε : ℝ} {T Ω : Type} [Fintype T] [Fintype Ω] [Nonempty Ω]
    {G : Grid T p ε} (P : Plan s m N q) (E : Trial s m N q G Ω)
    (W : Ω → Finset Ω) (τ : ℝ)


def received (j : Fin s) (w : Ω) (A : Finset (Fin N)) (i : Fin N) :=
  if i ∈ A then (marker P E W τ j i w).elim (E.Z w i) (fun t => E.Y (i,t) w)
    else E.Z w i

lemma close_attack (j : Fin s) (w : Ω) (A : Finset (Fin N))
    (h : ∑ i ∈ A, G.cost (marker P E W τ j i w) ≤ p*N) :
    dist (E.Z w) (received P E W τ j w A) ≤ p*N*m := by
  have hi (i : Fin N) :
      (hammingDistVec (E.Z w i) (received P E W τ j w A i):ℝ) ≤
        if i ∈ A then G.cost (marker P E W τ j i w)*m else 0 := by
    unfold received
    split
    · cases marker P E W τ j i w with
      | none => simp [Grid.cost]
      | some t => exact E.close i t w
    · simp
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i)
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,← Finset.sum_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

def clipped (B : ℝ) (j : Fin s) (i : Fin N) (w : Ω) := min (surprise E.X W j i w) B

structure Witness (B : ℝ) (j : Fin s) (w : Ω) where
  A : Finset (Fin N)
  S : Fin P.A
  D : Finset (Fin N)
  fin : ∀ i ∈ A, marker P E W τ j i w ≠ none
  residual : (∑ i, clipped E W B j i w) ≤ (∑ i ∈ A, clipped E W B j i w) +
    (∑ i, clipped E W B j i w * G.value (marker P E W τ j i w)) +
      Fintype.card (Option T)*B
  ok : valid P j (E.X w) (received P E W τ j w A) S D

lemma witness_exists (hc : ∀ w, covered P p (E.X w) (E.Z w))
    {B : ℝ} (hb : 0 ≤ B) (j : Fin s) (w : Ω) :
    Nonempty (Witness P E W τ B j w) := by
  obtain ⟨A,hA,hc',hr⟩ := group_choice G (fun i => marker P E W τ j i w)
    (fun i => clipped E W B j i w) hb (fun _ => min_le_right _ _)
  rw [Fintype.card_fin] at hc'
  obtain ⟨S,D,ho⟩ := hc w j _ (close_attack P E W τ j w A hc')
  exact ⟨⟨A,S,D,hA,hr,ho⟩⟩

abbrev Strategy (B : ℝ) := ∀ j w, Witness P E W τ B j w


open Lean in
run_cmd do
  for n in #[``close_attack, ``witness_exists] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end

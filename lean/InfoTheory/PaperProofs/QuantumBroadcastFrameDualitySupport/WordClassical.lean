import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.WordFamily

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ
open Matrix Spectral Set Measured
open scoped Classical Matrix
variable {I V L X : Type} {d n : ℕ} [Fintype I] [Fintype V] [Fintype L]

lemma bits_reindex {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    (A : Op D) (B : Op E) (e : E ≃ D) (h : ∀ i j, A (e i) (e j) = B i j) :
    bits A = bits B := by
  have he : Matrix.reindex e.symm e.symm A = B := Matrix.ext h
  rw [← he]
  simp only [bits,negS,Matrix.charpoly_reindex]

def classicalChannel (N : Channel X I d) : Channel X I (Fintype.card I) :=
  ⟨N.f,fun x => pureLabel (Fintype.equivFin I (N.f x))⟩

lemma classical_entries (N : Channel X I d) (x : Fin n → X) (i j : Fin n → I) :
    word (N:=classicalChannel N) x (fun k => Fintype.equivFin I (i k))
      (fun k => Fintype.equivFin I (j k)) =
    if i=j then (if i=N.f ∘ x then 1 else 0) else 0 := by
  simp only [word,of_apply,classicalChannel,pureLabel,Matrix.diagonal_apply,
    EmbeddingLike.apply_eq_iff_eq]
  by_cases hij : i=j
  · subst j
    simp only [if_true]
    by_cases hi : i = N.f ∘ x
    · simp [hi]
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hi
    rw [if_neg hi,Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)]
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hij
  rw [if_neg hij,Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)]

abbrev WordInput (n : ℕ) (I V : Type) := (Fin n → I) × (Fin n → V)

def encode (x : L → WordInput n I V) : List (Input L (I × V)) :=
  List.ofFn fun i l => ((x l).1 i,(x l).2 i)

def zipWord (z : WordInput n I V) (i : Fin n) := (z.1 i,z.2 i)

lemma encode_entropy {e : ℕ} (N : Channel (I × V) I e)
    (p : ProbDist L) (x : L → WordInput n I V) :
    S p (block (second N) (encode x)) =
    bits (average p (fun l => word (N:=N) (zipWord (x l)))) := by
  rw [block_entropy]
  apply word_eq (N:=N) (by simp [encode])
  intro l i
  unfold inputs encode
  erw [List.get_ofFn]
  all_goals rfl

lemma encode_first (N : Channel (I × V) I d) (hf : N.f = Prod.fst)
    (p : ProbDist (WordInput n I V)) :
    S p (block (first N) (encode id)) = -energy (ProbDist.fst p).pmf / Real.log 2 := by
  change S p (block (second (classicalChannel N)) (encode id)) = _
  rw [encode_entropy,← diagonal_bits]
  apply bits_reindex _ _ (Equiv.arrowCongr (Equiv.refl _) (Fintype.equivFin I))
  intro i j
  change average p (fun l => word (N:=classicalChannel N) (zipWord l))
      (fun k => Fintype.equivFin I (i k)) (fun k => Fintype.equivFin I (j k)) = _
  simp only [average,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,classical_entries,hf,
    show ∀ z : WordInput n I V, Prod.fst ∘ zipWord z = z.1 from fun _ => rfl,Matrix.diagonal_apply]
  by_cases hij : i=j
  · subst j
    simp [Fintype.sum_prod_type,ProbDist.fst]
    all_goals refine (Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_).trans ?_
    all_goals try
      intro x _ h
      simp [Ne.symm h]
    all_goals simp
  simp [hij]

open Lean in
run_cmd do
  for n in #[``classical_entries,``encode_entropy,``encode_first] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ
end

import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.BasisModel
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.EncoderMax

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ
open Set Matrix Spectral Assignment Measured Increment
open scoped Classical Matrix
variable {I V L : Type} {d : ℕ} [Fintype I] [Fintype V] [Fintype L]

lemma entropy_push (p : ProbDist L) (x : L → I) (a : Wire I) :
    S p (a.pull x) = S (ProbDist.map x p) a := by
  unfold S
  congr 1
  change (∑ i, (p.pmf i:ℂ) • (a.atLabel (x i)).mat) = _
  simp only [ProbDist.map,Complex.ofReal_sum,Finset.sum_smul]
  rw [Finset.sum_comm (s:=Finset.univ (α:=I))]
  simp [apply_ite,ite_smul]

lemma diagonal_bits (p : I → ℝ) [DecidableEq I] :
    bits (diagonal fun i => (p i:ℂ)) = -energy p / Real.log 2 := by
  unfold bits negS
  rw [charpoly_diagonal,Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr
    (fun _ _ => Polynomial.X_sub_C_ne_zero _))]
  simp_rw [Polynomial.roots_X_sub_C]
  rw [Multiset.bind_singleton,Multiset.map_map]
  change -(∑ i, entropyTerm (p i)) / Real.log 2 = _
  simp [energy,entropyTerm,phi]

lemma label_entropy (p : ProbDist (I × V)) :
    S p (label Prod.fst) = -energy (ProbDist.fst p).pmf / Real.log 2 := by
  rw [← diagonal_bits]
  refine entropy_reindex p (label Prod.fst) (Fintype.equivFin I) _ ?_
  intro i j
  change (∑ l : I × V, (p.pmf l:ℂ) * (pureLabel (Fintype.equivFin I l.1)).mat
    (Fintype.equivFin I i) (Fintype.equivFin I j)) = _
  by_cases hij : i = j
  · subst j
    simp [label,pureLabel,Fintype.sum_prod_type,ProbDist.fst]
    all_goals refine (Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_).trans ?_
    all_goals try
      intro x _ h
      simp [Ne.symm h]
    all_goals simp
  simp [label,pureLabel,diagonal_apply,hij]
  all_goals exact fun h => (hij ((Fintype.equivFin I).injective h)).elim

def posterior [Nonempty V] (p : ProbDist (I × V)) (i : I) (v : V) :=
  if (ProbDist.fst p).pmf i = 0 then ProbDist.uniform.pmf v
  else p.pmf (i,v) / (ProbDist.fst p).pmf i

lemma posterior_law [Nonempty V] (p : ProbDist (I × V)) :
    posterior p ∈ kernel I V ∧
    Family.joint (ProbDist.fst p).pmf (posterior p) = p.pmf := by
  constructor
  · intro i
    constructor
    · intro v
      unfold posterior
      split
      · exact ProbDist.uniform.nonneg _
      exact div_nonneg (p.nonneg _) ((ProbDist.fst p).nonneg _)
    by_cases h : (ProbDist.fst p).pmf i = 0
    · simp only [posterior,h,if_true,ProbDist.sum_one]
    simp only [posterior,h,if_false,← Finset.sum_div]
    exact div_self h
  funext ⟨i,v⟩
  unfold Family.joint posterior
  split
  · rename_i h
    have hv : p.pmf (i,v) ≤ (ProbDist.fst p).pmf i :=
      Finset.single_le_sum (f:=fun j => p.pmf (i,j)) (fun _ _ => p.nonneg _) (Finset.mem_univ v)
    rw [h,zero_mul]
    exact (p.nonneg _).antisymm (hv.trans_eq h)
  · rename_i h
    exact mul_div_cancel₀ _ h

open Lean in
run_cmd do
  for n in #[``entropy_push, ``diagonal_bits, ``label_entropy, ``posterior_law] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ
end

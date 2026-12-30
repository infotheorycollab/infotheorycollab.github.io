import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Conflict
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.InteriorVariation

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory
variable {n : ℕ} {q : ℝ} (hq : q ∈ Interior)

theorem local_nonneg (l : List Bool) (D k : ℕ) : 0 ≤ localError l D k :=
  by unfold localError window; exact Finset.sum_nonneg fun _ _ => (gap_bound _ _).1

theorem lag_sum (w : Word n) (j : ℕ) :
    ∑ i ∈ Finset.range n, gap (bit w i) (bit w (i+j)) ≤ (mismatch w j:ℝ) + j := by
  let f (i : ℕ) := gap (bit w i) (bit w (i+j))
  have he : ∑ i ∈ Finset.range n, f i = (∑ i ∈ Finset.range (n-j), f i) +
      ∑ i ∈ Finset.range (n-(n-j)), f (n-j+i) := by
    rw [← Finset.sum_range_add,Nat.add_sub_of_le (Nat.sub_le n j)]
  rw [he,count_err,Nat.cast_sum]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i _
    unfold f gap err
    split_ifs <;> norm_num
  apply le_trans (Finset.sum_le_sum fun i _ => (gap_bound _ _).2)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  exact_mod_cast (by omega : n-(n-j) ≤ j)

theorem total_local (w : Word n) (D : ℕ) :
    ∑ k ∈ Finset.range n, localError (List.ofFn w) D k ≤
      D * ((variation D w:ℝ) + D) := by
  simp only [localError,window,digit_ofFn]
  rw [Finset.sum_comm]
  apply le_trans (b := ∑ _j ∈ Finset.range D, ((variation D w:ℝ) + D))
  · apply Finset.sum_le_sum
    intro j hj
    have h := (Finset.mem_range.mp hj).le
    exact (lag_sum w j).trans (by exact_mod_cast Nat.add_le_add (mismatch_le w h) h)
  simp [mul_add]

theorem partial_local (w : Word n) (D N : ℕ) :
    ∑ k ∈ Finset.range N, localError (List.ofFn w) D k ≤
      D * ((variation D w:ℝ)+D) := by
  apply le_trans _ (total_local w D)
  rcases le_total N n with h|h
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
      (fun _ _ _ => local_nonneg _ _ _)
  exact le_of_eq (Finset.sum_subset (Finset.range_mono h) (by
    intro i _ hi
    have he := Nat.le_of_not_gt (mt Finset.mem_range.mpr hi)
    have hz (j : ℕ) (hj : i ≤ j) : bit w j = false := by
      rw [bit,dif_neg (not_lt.mpr (he.trans hj))]
    simp [localError,window,digit_ofFn,hz i le_rfl,fun j => hz (i+j) (Nat.le_add_right _ _),gap])).symm

theorem sum_site (x : Word n) (D : ℕ) :
    ∑ i, sitePart hq x D i ≤ D * (avgVariation hq D x + D) := by
  unfold sitePart
  rw [Finset.sum_comm]
  apply le_trans (b := ∑ u, (masks hq n).pmf u * (D*((variation D (extract u x):ℝ)+D)))
  · apply Finset.sum_le_sum
    intro u _
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ ((masks hq n).nonneg _)
    simp only [marked,rank_sum]
    simpa only [ofFn_extract] using total_local (extract u x) D
  simp only [mul_left_comm ((masks hq n).pmf _) (D:ℝ),← Finset.mul_sum]
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,ProbDist.sum_one,one_mul,avgVariation]
  exact le_rfl

theorem sum_ranks (x : Word n) (D N : ℕ) :
    ∑ i ∈ Finset.range N, rankPart hq x D i ≤ D * (avgVariation hq D x + D) := by
  unfold rankPart
  rw [Finset.sum_comm]
  apply le_trans (b := ∑ u, (masks hq n).pmf u * (D*((variation D (extract u x):ℝ)+D)))
  · apply Finset.sum_le_sum
    intro u _
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ ((masks hq n).nonneg _)
    simpa only [ofFn_extract] using partial_local (extract u x) D N
  simp only [mul_left_comm ((masks hq n).pmf _) (D:ℝ),← Finset.mul_sum]
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,ProbDist.sum_one,one_mul,avgVariation]
  exact le_rfl

run_cmd do
  for result in #[``local_nonneg, ``lag_sum, ``total_local, ``partial_local, ``sum_site, ``sum_ranks] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation

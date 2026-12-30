import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RankResidual
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Distance
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real MeasureTheory InfoTheory
variable {m n N : ℕ} {q : ℝ}
noncomputable section

theorem rank_discord (x u v : Word n) (hn : (N:ℝ) ≤ n*q) :
    ∑ j ∈ Finset.range N, gap (bit (extract u x) j) (bit (extract v x) j) ≤
      (∫ t, discord q x u t) + ∫ t, discord q x v t := by
  let f (i : Fin N) := gap (bit (extract u x) i.val) (bit (extract v x) i.val)
  have hi := (stair_integral zero_lt_one f)
  rw [← Fin.sum_univ_eq_sum_range,← one_mul (∑ i, f i),← hi.2,
    ← integral_add (discord_integrable q x u) (discord_integrable q x v)]
  apply integral_mono hi.1 ((discord_integrable q x u).add (discord_integrable q x v))
  intro t
  by_cases ht : t ∈ Set.Ico 0 ((N:ℝ)*1)
  · obtain ⟨i,he,hf⟩ := stair_value zero_lt_one f ht
    rw [mul_one] at ht
    have hq : t ∈ Set.Ico 0 (n*q) := ⟨ht.1,ht.2.trans_le hn⟩
    have hh (u : Word n) : discord q x u t = gap (bit (extract u x) i.val) (input q x t) := by
      rw [discord,Set.indicator_of_mem hq,sample,← ofFn_extract,digit_ofFn,he,div_one]
      simp [gap,eq_comm]
    rw [hf,Pi.add_apply,hh,hh]
    exact gap_triangle _ _ _
  have hs : stair 1 f t = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Set.indicator_of_notMem
    intro h
    apply ht
    exact ⟨le_trans (by positivity) h.1,lt_of_lt_of_le h.2
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show i.val+1 ≤ N from i.isLt)) zero_le_one)⟩
  rw [hs]
  exact add_nonneg (discord_nonneg _ _ _ _) (discord_nonneg _ _ _ _)

theorem lag_partial (w : Word n) (j N : ℕ) :
    ∑ i ∈ Finset.range N, gap (bit w i) (bit w (i+j)) ≤ (mismatch w j:ℝ) + j := by
  refine le_trans ?_ (lag_sum w j)
  rcases le_total N n with h|h
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
      (fun _ _ _ => (gap_bound _ _).1)
  exact le_of_eq (Finset.sum_subset (Finset.range_mono h) (by
    intro i _ hi
    have he := Nat.le_of_not_gt (mt Finset.mem_range.mpr hi)
    have hz (j : ℕ) (hj : i ≤ j) : bit w j = false := by
      rw [bit,dif_neg (not_lt.mpr (he.trans hj))]
    simp [hz i le_rfl,hz (i+j) (Nat.le_add_right _ _),gap])).symm

theorem lag_reverse (w : Word n) (j N : ℕ) :
    ∑ i ∈ Finset.range N, gap (bit w i) (bit w (i-j)) ≤ (mismatch w j:ℝ) + j + j := by
  let f i := gap (bit w i) (bit w (i-j))
  refine (Finset.sum_le_sum_of_subset_of_nonneg (f := f)
    (Finset.range_mono (Nat.le_add_left N j)) (fun _ _ _ => (gap_bound _ _).1)).trans ?_
  rw [Finset.sum_range_add,add_comm]
  apply add_le_add
  · have he (i : ℕ) : f (j+i) = gap (bit w i) (bit w (i+j)) := by
      simp [f,Nat.add_comm j i,gap,eq_comm]
    simp_rw [he]
    exact lag_partial w j N
  apply le_trans (Finset.sum_le_sum fun i _ => (gap_bound _ _).2)
  simp

theorem twoSided_sum (y : Word n) (z : Word m) (N D : ℕ) :
    ∑ j ∈ Finset.range N, twoSided y D j (bit z j) ≤
      D * (2*((variation D y:ℝ) + ∑ j ∈ Finset.range N, gap (bit z j) (bit y j)) + 3*D) := by
  let f (j i : ℕ) := gap (bit y (j+i)) (bit z j) + gap (bit y (j-(i+1))) (bit z j)
  let g j := gap (bit z j) (bit y j)
  have he (j i : ℕ) : f j i ≤ gap (bit y j) (bit y (j+i)) +
      gap (bit y j) (bit y (j-(i+1))) + 2*g j := by
    have hs (a b : Bool) : gap a b = gap b a := by simp [gap,eq_comm]
    unfold f g
    linarith [gap_triangle (bit y (j+i)) (bit z j) (bit y j),
      gap_triangle (bit y (j-(i+1))) (bit z j) (bit y j),hs (bit y j) (bit y (j+i)),
      hs (bit y j) (bit y (j-(i+1)))]
  have hh (i : ℕ) (hi : i ∈ Finset.range D) : (∑ j ∈ Finset.range N, f j i) ≤
      2*((variation D y:ℝ) + ∑ j ∈ Finset.range N, g j) + 3*D := by
    have hl := Finset.mem_range.mp hi
    have hp : (mismatch y i:ℝ) ≤ variation D y := by exact_mod_cast mismatch_le y hl.le
    have ht : (mismatch y (i+1):ℝ) ≤ variation D y := by exact_mod_cast mismatch_le y hl
    have hw : (i:ℝ)+1 ≤ D := by exact_mod_cast hl
    refine (Finset.sum_le_sum (fun j _ => he j i)).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
    have hr := lag_reverse y (i+1) N
    rw [Nat.cast_add,Nat.cast_one] at hr
    linarith [lag_partial y i N]
  simp only [twoSided,← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using Finset.sum_le_sum hh

end

run_cmd do
  for result in #[``rank_discord, ``lag_partial, ``lag_reverse, ``twoSided_sum] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation

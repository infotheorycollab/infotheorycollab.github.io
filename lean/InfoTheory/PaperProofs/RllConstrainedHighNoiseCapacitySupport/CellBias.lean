import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellLaw

/-! The exact one-point moment in Lemma 5(a), and the corresponding
frequency of defects on every adjacent edge. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section

lemma two_fair_seeds (f : Bool → Bool → ℝ) :
    av (iidDist fairSeed 2) (fun x => f (x 0) (x 1)) =
      (f true true + f true false + f false true + f false false) / 4 := by
  unfold av
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
  norm_num [iidDist,fairSeed,ProbDist.uniform,Fin.prod_univ_two,Fintype.sum_bool,
    finTwoArrowEquiv]
  ring

lemma conditional_cell_mean {n : ℕ} (θ : Fin (n+1)) :
    av (iidDist fairSeed (1+1)) ((fun x => spin (bitAt 0 x)) ∘ cellRead θ 1) =
      if θ = 0 then 1/2 else 0 := by
  have he : ((fun x => spin (bitAt 0 x)) ∘ cellRead θ 1) =
      fun x => spin (cellBit n θ.val (x 0) (x 1)) := by
    funext x
    simp [Function.comp,bitAt,cellRead,paddedIndex,Nat.mod_eq_of_lt θ.isLt,
      Nat.div_eq_of_lt θ.isLt]
  rw [he]
  change av (iidDist fairSeed 2) (fun x => spin (cellBit n θ.val (x 0) (x 1))) = _
  rw [two_fair_seeds (fun a b => spin (cellBit n θ.val a b))]
  by_cases h : θ = 0
  · subst θ
    simp only [Fin.val_zero,cell_start_sign]
    norm_num [spin]
  have ho : θ.val ≠ 0 := fun h' => h (Fin.ext h')
  simp only [ite_eq_right h, cell_inside_sign n _ ho]
  norm_num [spin]

theorem cell_bias (n : ℕ) : (cellSource n).bias = 1/(2*((n:ℝ)+1)) := by
  change meanSign ((cellLaw n 1).map (bitAt 0)) = _
  rw [← av_sign, av_cellLaw]
  rw [sum_eq_single (0 : Fin (n+1))]
  · rw [conditional_cell_mean, Fintype.card_fin, Nat.cast_succ]
    simp [one_div,mul_inv_rev,mul_comm]
  · intro θ _ h
    rw [conditional_cell_mean, ite_eq_right h, mul_zero]
  · simp

theorem cell_single (n T i : ℕ) (hi : i < T) :
    av (cellLaw n T) (fun x => spin (bitAt i x)) = 1/(2*((n:ℝ)+1)) := by
  rw [av_sign, ← cell_bias]
  exact (cellSource n).moments.single T i hi

theorem cell_defect (n T i : ℕ) (hn : 0 < n) (hi : i+1 < T) :
    av (cellLaw n T) (fun x => if bitAt i x = false ∧ bitAt (i+1) x = false then 1 else 0) =
      1/(2*((n:ℝ)+1)) := by
  have he : av (cellLaw n T)
      (fun x => if bitAt i x = false ∧ bitAt (i+1) x = false then 1 else 0) =
      (av (cellLaw n T) (fun x => spin (bitAt i x)) +
        av (cellLaw n T) (fun x => spin (bitAt (i+1) x))) / 2 := by
    unfold av
    rw [← sum_add_distrib, sum_div]
    refine sum_congr rfl fun x _ => ?_
    rcases ((cellLaw n T).nonneg x).eq_or_lt with h | h
    · simp [← h]
    have hl := cellSource_legal n hn T x h i hi
    cases h0 : bitAt i x <;> cases h1 : bitAt (i+1) x <;>
      simp [h0,h1,spin] at hl ⊢
  rw [he, cell_single n T i (by omega), cell_single n T (i+1) hi]
  ring

end
run_cmd do
  for result in #[``two_fair_seeds, ``conditional_cell_mean, ``cell_bias, ``cell_single,
      ``cell_defect] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity

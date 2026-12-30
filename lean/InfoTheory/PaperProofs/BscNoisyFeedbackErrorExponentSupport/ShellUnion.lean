import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.UniformRivals
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ShellWeights

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section
variable {m k : ℕ}

theorem union_weight {d lo hi T : ℝ} (hd : 0 < d ∧ d < 1/2) (x : Word m)
    (L : Word m → ℝ) (hL : ∀ u, 0 ≤ L u)
    (e : (Fin k → Word m) → ℝ) (he : ∀ X, 0 ≤ e X ∧ e X ≤ 1)
    (hevent : ∀ X, 0 < e X → ∃ i : Fin k, shell d lo hi (mismatch x (X i)) ∧
      T ≤ L (mismatch x (X i))) :
    let P := ∑ X, listMass m k * e X
    0 ≤ P ∧ P ≤ 1 ∧
      P*T ≤ ((k:ℝ)+2)*shellFactor m d hi * ∑ u, rowProduct (1-d) d u * L u := by
  classical
  let H := fun u => if shell d lo hi u then L u else 0
  have hn (u) : 0 ≤ H u := by unfold H; split; exact hL _; exact le_rfl
  have hM : 0 ≤ listMass m k := by unfold listMass; positivity
  have ht (X : Fin k → Word m) : e X*T ≤ ∑ i, H (mismatch x (X i)) := by
    by_cases hh : 0 < e X
    · obtain ⟨i,hi',h⟩ := hevent X hh
      refine le_trans ?_ (Finset.single_le_sum (f:=fun i => H (mismatch x (X i)))
        (fun _ _ => hn _) (Finset.mem_univ i))
      unfold H
      rw [ite_eq_left hi']
      exact (mul_le_mul_of_nonneg_left h (he X).1).trans
        (mul_le_of_le_one_left (hL _) (he X).2)
    · rw [le_antisymm (le_of_not_gt hh) (he X).1,zero_mul]
      exact Finset.sum_nonneg fun _ _ => hn _
  have hw (u : Word m) : ((2:ℝ)^m)⁻¹ * H u ≤
      shellFactor m d hi * (rowProduct (1-d) d u * L u) := by
    unfold H
    split
    · rename_i hu
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (shell_uniform_bound hd hu) (hL u)
    · rw [mul_zero]
      exact mul_nonneg (exp_pos _).le
        (mul_nonneg (row_pos (show 0 < 1-d by linarith [hd.2]) hd.1 u).le (hL _))
  refine ⟨Finset.sum_nonneg fun X _ => mul_nonneg hM (he X).1,?_,?_⟩
  · exact (Finset.sum_le_sum fun X _ => mul_le_of_le_one_right hM (he X).2).trans_eq
      (uniform_list_mass _ _)
  · rw [Finset.sum_mul]
    simp_rw [mul_assoc (listMass m k)]
    refine (Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (ht X) hM).trans ?_
    simp only [Finset.mul_sum (a:=listMass m k)]
    rw [Finset.sum_comm]
    simp_rw [uniform_mismatch]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hs := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => hw u)
    rw [← Finset.mul_sum (a:=shellFactor m d hi)] at hs
    rw [mul_assoc ((k:ℝ)+2)]
    exact mul_le_mul (by linarith) hs (Finset.sum_nonneg fun u _ =>
      mul_nonneg (by positivity) (hn u)) (by positivity)

theorem gallager_fraction {w ρ P B : ℝ} (hw : 0 < w) (hr : 0 < ρ ∧ ρ ≤ 1)
    (hp : 0 ≤ P ∧ P ≤ 1) (hb : P*w^(1/(1+ρ)) ≤ B) :
    w*P ≤ w^(1/(1+ρ))*B^ρ := by
  let b := 1/(1+ρ)
  have hv := rpow_pos_of_pos hw b
  have he : w^b*(w^b)^ρ = w := by
    rw [← rpow_mul hw.le,← rpow_add hw,show b+b*ρ = 1 by
      unfold b
      have h₀ := hr.1
      field_simp, rpow_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (mul_nonneg hp.1 hv.le) hb hr.1.le) hv.le)
  rw [mul_rpow hp.1 hv.le,mul_left_comm,he,mul_comm]
  exact mul_le_mul_of_nonneg_right (self_le_rpow_of_le_one hp.1 hp.2 hr.2) hw.le

end
open Lean Elab Command in
run_cmd do
  for result in #[``union_weight,``gallager_fraction] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

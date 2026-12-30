import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassCounting

/-! First-moment converse using only single-coordinate projections. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
open Finset
variable {I A B C : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B] [Fintype C]
    {W : Channel I A B} {Z : Rule I A B} {X : C → I → A} {ε : ℝ}

lemma mean_le_one (W : Channel I A B) (Z : Rule I A B) (i : I) : W.mean Z i ≤ 1 := by
  have h (a : A) : W.localMean Z i a ≤ 1 := by
    refine le_trans ?_ (W.total i a).le
    exact sum_le_sum (fun b _ => mul_le_of_le_one_right (W.nonneg _ _ _) (Z.le_one _ _ _))
  have hh := sum_le_sum (s:=univ) (fun a _ => h a)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
  exact (div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)).trans (div_self_le_one _)

theorem mean_cut [Nonempty C] (hc : ∀ x y, 0 < W.prob (X x) y → Hits Z (X x) y)
    (hX : Uniform X 1) : Z.cut ≤ ∑ i, W.mean Z i := by
  have hx (x : C) : Z.cut ≤ ∑ i, ∑ y, W.prob (X x) y * Z.z i (y i) (X x i) := by
    have h (y : I → B) : W.prob (X x) y*Z.cut ≤
        W.prob (X x) y * ∑ i, Z.z i (y i) (X x i) := by
      rcases (W.prob_nonneg (X x) y).eq_or_lt with hy|hy
      · simp [← hy]
      exact mul_le_mul_of_nonneg_left (hc x y hy) hy.le
    have hs := sum_le_sum (s:=univ) fun y _ => h y
    rw [← sum_mul,W.prob_total,one_mul] at hs
    simp_rw [mul_sum] at hs
    rw [sum_comm] at hs
    exact hs
  have hm (i : I) : ∑ x, ∑ y, W.prob (X x) y * Z.z i (y i) (X x i) =
      (Fintype.card C:ℝ)*W.mean Z i := by
    simpa using W.moments Z hX {i} (by simp)
  have hh := sum_le_sum (s:=univ) (fun x _ => hx x)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hh
  simp_rw [hm] at hh
  rw [← mul_sum] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

theorem first_moment [Nonempty C] (hc : ∀ x y, 0 < W.prob (X x) y → Hits Z (X x) y)
    (hX : Uniform X 1) (G : Finset I) (he : 0 ≤ ε) (hs : ∀ i ∉ G, W.mean Z i ≤ ε) :
    Z.cut ≤ G.card + Fintype.card I * ε := by
  refine (mean_cut hc hX).trans ?_
  calc
    _ ≤ ∑ i : I, ((if i ∈ G then (1:ℝ) else 0)+ε) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ G
      · rw [if_pos hi]; exact (mean_le_one W Z i).trans (le_add_of_nonneg_right he)
      · rw [if_neg hi,zero_add];exact hs i hi
    _ = _ := by simp [sum_add_distrib,Fintype.sum_ite_mem]

open Lean in
run_cmd do
  for n in #[``mean_le_one, ``mean_cut, ``first_moment] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
end

import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseSelectors

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {s N q m : ℕ} {p ε : ℝ} {T Ω : Type} [Fintype T] [Fintype Ω] [Nonempty Ω]
    {G : Grid T p ε} (P : Plan s m N q) (E : Trial s m N q G Ω)
    (W : Ω → Finset Ω) (τ : ℝ)


def tail (B : ℝ) (j : Fin s) (i : Fin N) (w : Ω) :=
  max (surprise E.X W j i w - B) 0

lemma tail_bound {B : ℝ} (hb : log q ≤ B) (j : Fin s) (i : Fin N) :
    av (tail E W B j i) ≤ 1 := by
  have hq : 0 < q := Nat.zero_lt_of_lt (symb E.X j i (Classical.arbitrary Ω)).isLt
  have h := univ_ratio (side E.X W j.val) (symb E.X j i) hq (Fintype.card_fin _).le
  apply le_trans _ (positive_log h)
  exact av_mono (fun _ => max_le_max (sub_le_sub_left hb _) le_rfl)

variable {C : ℝ} (H : Strategy P E W τ (C*m))

lemma pay_one (hc : 0 ≤ C) (ht : 0 < τ) (j : Fin s) (i : Fin N) (w : Ω) :
    (if i ∈ (H j w).D then surprise E.X W j i w else 0) +
      (if i ∈ (H j w).A then clipped E W (C*m) j i w else 0) ≤
    clipped E W (C*m) j i w + tail E W (C*m) j i w +
      C/τ * (∑ t, loss P E W τ H (j,i,t) w) := by
  have h₁ : 0 ≤ C/τ * (∑ t, loss P E W τ H (j,i,t) w) :=
    mul_nonneg (div_nonneg hc ht.le) (Finset.sum_nonneg (fun _ _ => loss_pos _ _ _ _ _ _ _))
  have h₂ : surprise E.X W j i w ≤ clipped E W (C*m) j i w + tail E W (C*m) j i w := by
    unfold clipped tail
    rcases le_total (surprise E.X W j i w) (C*m) with h|h
    · rw [min_eq_left h]; exact le_add_of_nonneg_right (le_max_right _ _)
    rw [min_eq_right h]; linarith [le_max_left (surprise E.X W j i w-C*m) 0]
  have hz : 0 ≤ surprise E.X W j i w := z_pos _ _ _
  have h₃ : 0 ≤ tail E W (C*m) j i w := le_max_right _ _
  split_ifs with hd ha
  · have h₄ := mul_le_mul_of_nonneg_left (loss_attacked P E W τ H j i w hd ha)
      (div_nonneg hc ht.le)
    rw [← mul_assoc,div_mul_cancel₀ _ ht.ne'] at h₄
    have h₅ : clipped E W (C*m) j i w ≤ C*m := min_le_right _ _
    linarith
  all_goals linarith

lemma pay_row (hc : 0 ≤ C) (ht : 0 < τ) (j : Fin s) (w : Ω) :
    ∑ i ∈ (H j w).D, surprise E.X W j i w ≤
      (∑ i, reward P E W τ j i w) + Fintype.card (Option T)*(C*m) +
      (∑ i, tail E W (C*m) j i w) +
      C/τ * (∑ i, ∑ t, loss P E W τ H (j,i,t) w) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => pay_one P E W τ H hc ht j i w)
  simp only [Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,← Finset.mul_sum] at h
  have he : ∑ i, clipped E W (C*m) j i w * G.value (marker P E W τ j i w) ≤
      ∑ i, reward P E W τ j i w :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (min_le_left _ _) (G.value_mem _).1)
  linarith [(H j w).residual]


open Lean in
run_cmd do
  for n in #[``tail_bound, ``pay_one, ``pay_row] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end

import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedBinaryVolume
import InfoTheory.Known.Coding

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators

open InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed


variable {m : ℕ}

lemma binary_moment (y : Fin m → Fin 2) (θ : ℝ) :
    ∑ x : Fin m → Fin 2, exp (-θ*(hammingDistVec y x:ℝ)) = (1+tilt θ)^m := by
  let g (i : Fin m) (b : Fin 2) := exp (if y i ≠ b then -θ else 0)
  have hg (i : Fin m) : ∑ b, g i b = 1+tilt θ := by
    rw [Fin.sum_univ_two]
    have he : y i = 0 ∨ y i = 1 := by omega
    rcases he with e|e <;> simp [g,e,tilt,add_comm]
  have he (x : Fin m → Fin 2) : exp (-θ*(hammingDistVec y x:ℝ)) = ∏ i, g i (x i) := by
    unfold g hammingDistVec
    rw [← exp_sum,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  simp_rw [he]
  rw [← Fintype.prod_sum g]
  simp [hg]

lemma entropy_odds {t : ℝ} (ht : t ∈ Ioc (0:ℝ) (1/2)) :
    binEntropy t - odds t*t = log (1+tilt (odds t)) := by
  have hh := tangent_self t
  rw [tangent,threshold,c,h] at hh
  have h₁ := log_logistic (odds t)
  rw [logistic_odds ht] at h₁
  have := ln2
  field_simp at hh
  linarith

theorem ball_upper {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) (y : Fin m → Fin 2) :
    ((Known.hammingBall y ⌊t*m⌋₊).card : ℝ) ≤ exp (m*binEntropy t) := by
  rcases ht.1.eq_or_lt with h0|h0
  · subst t
    simp [Known.card_hammingBall]
  have hh : t ∈ Ioc (0:ℝ) (1/2) := ⟨h0,ht.2⟩
  let B := Known.hammingBall y ⌊t*m⌋₊
  have hx (x : Fin m → Fin 2) (h : x ∈ B) : (hammingDistVec y x:ℝ) ≤ t*m :=
    (Nat.cast_le.mpr (Known.mem_hammingBall.mp h)).trans (Nat.floor_le (by positivity))
  apply le_of_mul_le_mul_right _ (exp_pos (-odds t * (t*m)))
  rw [← exp_add,show m*binEntropy t + -odds t*(t*m) = m*(binEntropy t-odds t*t) by ring,
    entropy_odds hh,exp_nat_mul,exp_log (add_pos zero_lt_one (tilt_pos _)),← binary_moment y]
  calc
    _ = ∑ _x ∈ B, exp (-odds t*(t*m)) := by simp [B]
    _ ≤ ∑ x ∈ B, exp (-odds t*(hammingDistVec y x:ℝ)) :=
      Finset.sum_le_sum fun x h => exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (hx x h) (neg_nonpos.mpr (odds_nonneg hh)))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => (exp_pos _).le


open Lean in
run_cmd do
  for n in #[``binary_moment, ``entropy_odds, ``ball_upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
end

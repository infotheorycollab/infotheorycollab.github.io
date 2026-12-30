import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.PieceSum
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.QuadraticCut

/-! An all-orders estimate from exponentially accurate analytic pieces. The quadratic cutoff leaves the coefficient estimates at factorial growth. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey

variable {n : ℕ}

variable {a c B : ℝ} {F : ℕ → ℂ → ℂ}

def approxFactor (a c B : ℝ) (m : ℕ) :=
  B * (4/a)^m * ∑' k, moment c (2*m) k

theorem final_error (ha : 0 < a) (hc : 0 < c) (hb : 0 < B) {x : ℝ} (hx : 0 < x)
    {N : ℕ} (hN : a < x*((N:ℝ)+2)^2) (m : ℕ) :
    B * exp (-c*N) ≤ approxFactor a c B m * x^m := by
  have ht : a ≤ x * ((N:ℝ)+1)^2 * 4 := by
    have hh : ((N:ℝ)+2)^2 ≤ ((N:ℝ)+1)^2 * 4 :=
      by nlinarith [Nat.cast_nonneg (α := ℝ) N]
    linarith [mul_le_mul_of_nonneg_left hh hx.le]
  have he : 1 ≤ (4/a)*((N:ℝ)+1)^2*x := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,one_le_div ha]
    linarith
  have hu : moment c (2*m) N ≤ ∑' k, moment c (2*m) k :=
    (moment_sum hc (2*m)).1.le_tsum N (fun k _ => by unfold moment; positivity)
  calc
    _ ≤ B * exp (-c*N) * ((4/a)*((N:ℝ)+1)^2*x)^m :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ he)
    _ = B * (4/a)^m * moment c (2*m) N * x^m := by
      rw [moment,pow_mul,mul_pow,mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity))
      (by positivity)

theorem expansion (h : Pieces (pieces F) a c B) (E : ℝ → ℂ)
    (he : ∀ k : ℕ, ∀ x : ℝ, 0 < x → x*((k:ℝ)+1)^2 ≤ a →
      ‖E x - F k x‖ ≤ B * exp (-c*k)) (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ, 0 < x → x ≤ a →
      ‖E x - piecePolynomial (pieces F) m x‖ ≤ D*x^m := by
  let C := approxFactor a c B m + remainderFactor a c B m
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro x hx hu
  obtain ⟨N,hN⟩ := select_prefix hx hu
  have hn : a < x*((N:ℝ)+2)^2 := by
    have hh := lt_of_not_ge (mt (hN (N+1)).mp (by omega))
    rw [Nat.cast_add,Nat.cast_one,add_assoc,show (1:ℝ)+1=2 by norm_num] at hh
    exact hh
  have hs := (he N x hx ((hN N).mpr le_rfl)).trans (final_error h.pos h.decay h.bound hx hn m)
  have ht := h.clipped_error hx.le (clipped_prefix F hN) m
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F N x) _).trans ((add_le_add hs ht).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right _ C) (by positivity)

open Lean in
run_cmd do
  for nm in #[``final_error,``expansion] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey
end

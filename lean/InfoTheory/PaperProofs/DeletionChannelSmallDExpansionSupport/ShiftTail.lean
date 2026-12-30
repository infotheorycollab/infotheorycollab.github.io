import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RawShift

import Mathlib.Data.Nat.Choose.Bounds
/-! Uniform control of the normalized mixture beyond zero erasures, with the factor length times deletion probability retained. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

def tailWeight (j : ℕ) := (j+2:ℝ)^2 * (1/2:ℝ)^j
def tailConstant := ∑' j, tailWeight j

theorem tail_summable : Summable tailWeight := by
  have hh := summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num : ‖(1/2:ℝ)‖ < 1)
  refine (((summable_nat_add_iff 2).mpr hh).mul_left 4).congr ?_
  intro j
  simp only [tailWeight,Nat.cast_add,Nat.cast_ofNat,pow_add]
  ring

theorem tail_nonneg : 0 ≤ tailConstant := tsum_nonneg (fun j => by unfold tailWeight; positivity)

variable {a K : ℝ} {t z : ℂ} {k i : ℕ}

def ScoreBound (a : ℝ) (t : ℂ) (k : ℕ) (K : ℝ) :=
  ∀ i < k, ∀ j : ℕ, ‖1+t*centered a (i+j)‖ ≤ K*(j+1:ℝ)^2

theorem ScoreBound.term (h : ScoreBound a t k K) (hi : i < k)
    (hz : (k:ℝ)*‖z‖ ≤ 1/2) (j : ℕ) :
    ‖rawShift a t z i (j+1)‖ ≤ (K*(k*‖z‖))*tailWeight j := by
  have hk : (i+1+1:ℝ) ≤ 2*k := by exact_mod_cast (by omega : i+1+1 ≤ 2*k)
  have hc : (((i+1+(j+1)).choose (j+1)):ℝ) ≤ (i+1+1:ℝ)^(j+1) := by
    exact_mod_cast Nat.choose_add_le_add_one_pow (i+1) (j+1)
  have he : (i+1+1:ℝ)*(‖z‖/2) ≤ k*‖z‖ := by nlinarith [norm_nonneg z]
  have hp := pow_le_pow_left₀ (by positivity) he (j+1)
  have ht := pow_le_pow_left₀ (by positivity) hz j
  rw [rawShift,norm_mul,norm_mul,Complex.norm_natCast,norm_pow,norm_div,
    show ‖(2:ℂ)‖ = 2 by norm_num]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity)) (h i hi (j+1))
    (norm_nonneg _) (by positivity)).trans ?_
  rw [← mul_pow]
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (h i hi 0)
  refine (mul_le_mul_of_nonneg_right hp (by positivity)).trans ?_
  rw [pow_succ]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity))
    (by positivity)).trans_eq ?_
  simp only [tailWeight,Nat.cast_add,Nat.cast_one]
  ring

theorem ScoreBound.shift (h : ScoreBound a t k K) (hi : i < k)
    (hz : (k:ℝ)*‖z‖ ≤ 1/2) :
    Summable (rawShift a t z i) ∧
    ‖(∑' j, rawShift a t z i j) - (1+t*centered a i)‖ ≤ K*(k*‖z‖)*tailConstant := by
  have ht := tail_summable.mul_left (K*(k*‖z‖))
  have hs : Summable (fun j => rawShift a t z i (j+1)) :=
    ht.of_norm_bounded (h.term hi hz)
  have hh := (summable_nat_add_iff 1).mp hs
  refine ⟨hh,?_⟩
  rw [hh.tsum_eq_zero_add,show rawShift a t z i 0 = 1+t*centered a i by simp [rawShift],
    add_sub_cancel_left,tailConstant,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum (h.term hi hz) ht)

open Lean in
run_cmd do
  for nm in #[``tail_summable,``tail_nonneg,``ScoreBound.term,``ScoreBound.shift] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end

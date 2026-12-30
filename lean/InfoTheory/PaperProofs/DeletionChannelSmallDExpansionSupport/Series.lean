import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! Absolute convergence and truncation of the signed gap operator. -/
noncomputable section
open Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

theorem gap_mass (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    HasSum (fun k : Fin n → ℕ => r ^ (∑ i, k i)) ((1-r)⁻¹ ^ n) := by
  induction n with
  | zero =>
    convert (hasSum_fintype (fun k : Fin 0 → ℕ => r ^ (∑ i, k i))) using 1
    simp
  | succ n ih =>
    let e : (ℕ × (Fin n → ℕ)) ≃ (Fin (n+1) → ℕ) := Fin.consEquiv (fun _ => ℕ)
    have h := hasSum_geometric_of_lt_one hr hr'
    have h₁ : 0 ≤ (fun i : ℕ => r^i) := fun i => pow_nonneg hr i
    have h₂ : 0 ≤ (fun k : Fin n → ℕ => r^(∑ i, k i)) := fun k => pow_nonneg hr _
    have hprod := Summable.mul_of_nonneg h.summable ih.summable h₁ h₂
    have hs := HasSum.mul h ih hprod
    rw [pow_succ', ← e.hasSum_iff]
    simpa [Function.comp_def, e, Fin.sum_univ_succ, pow_add] using hs

variable {n : ℕ}

def gapTerm (t : ℂ) (F : (Fin n → ℕ) → ℂ) (k : Fin n → ℕ) :=
  (1-t)^n * t^(∑ i, k i) * F k

def gapSum (t : ℂ) (F : (Fin n → ℕ) → ℂ) := ∑' k, gapTerm t F k

def truncateGaps (t : ℂ) (F : (Fin n → ℕ) → ℂ) (L : ℕ) :=
  ∑' k, if (∑ i, k i) ≤ L then gapTerm t F k else 0

theorem weighted_gap_bound {t : ℂ} {F : (Fin n → ℕ) → ℂ} {C r : ℝ}
    (hf : ∀ k, ‖F k‖ ≤ C) (hr : 0 ≤ r) (hs : r * ‖t‖ < 1) :
    Summable (fun k => r^(∑ i, k i) * ‖gapTerm t F k‖) ∧
    (∑' k, r^(∑ i, k i) * ‖gapTerm t F k‖) ≤ (‖1-t‖ / (1-r*‖t‖))^n * C := by
  have hh := ((gap_mass n (mul_nonneg hr (norm_nonneg t)) hs).mul_left
    (‖1-t‖^n)).mul_right C
  have hb (k : Fin n → ℕ) : r^(∑ i, k i) * ‖gapTerm t F k‖ ≤
      ‖1-t‖^n * (r * ‖t‖)^(∑ i, k i) * C := by
    simp only [gapTerm, norm_mul, norm_pow, mul_pow]
    calc
      _ = ‖1-t‖^n * (r^(∑ i, k i) * ‖t‖^(∑ i, k i)) * ‖F k‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hf k) (by positivity)
  have hg := Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg hr _) (norm_nonneg _))
    hb hh.summable
  refine ⟨hg, (hg.tsum_le_tsum hb hh.summable).trans_eq ?_⟩
  rw [hh.tsum_eq, div_eq_mul_inv, mul_pow]

theorem truncation_bound {t : ℂ} {F : (Fin n → ℕ) → ℂ} {C : ℝ}
    (hf : ∀ k, ‖F k‖ ≤ C) (hs : 2 * ‖t‖ < 1) (L : ℕ) :
    ‖truncateGaps t F L‖ ≤ (‖1-t‖ / (1-2*‖t‖))^n * C ∧
    ‖gapSum t F - truncateGaps t F L‖ ≤
      (‖1-t‖ / (1-2*‖t‖))^n * C / 2^L := by
  let g := fun k => gapTerm t F k
  let u := fun k : Fin n → ℕ => if (∑ i, k i) ≤ L then g k else 0
  let f := fun k : Fin n → ℕ => (2:ℝ)^(∑ i, k i) * ‖g k‖
  obtain ⟨ha,hb⟩ := weighted_gap_bound hf (by norm_num : (0:ℝ) ≤ 2) hs
  have hg (k) : ‖g k‖ ≤ f k :=
    le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))
  have hu (k) : ‖u k‖ ≤ f k := by
    unfold u
    split
    · exact hg k
    · rw [norm_zero]; exact (norm_nonneg _).trans (hg k)
  have hu' := Summable.of_nonneg_of_le (fun k => norm_nonneg _) hu ha
  have hg' := Summable.of_nonneg_of_le (fun k => norm_nonneg _) hg ha
  refine ⟨(norm_tsum_le_tsum_norm hu').trans ((hu'.tsum_le_tsum hu ha).trans hb), ?_⟩
  have hd (k) : ‖g k - u k‖ ≤ f k / 2^L := by
    rw [le_div_iff₀ (by positivity)]
    unfold u f
    split
    · simp only [sub_self, norm_zero, zero_mul]; positivity
    · rename_i h
      rw [sub_zero, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (le_of_not_ge h)) (norm_nonneg _)
  have hh := Summable.of_nonneg_of_le (fun k => norm_nonneg _) hd (ha.div_const (2^L))
  change ‖(∑' k, g k) - ∑' k, u k‖ ≤ _
  rw [← hg'.of_norm.tsum_sub hu'.of_norm]
  refine (norm_tsum_le_tsum_norm hh).trans ((hh.tsum_le_tsum hd (ha.div_const _)).trans ?_)
  rw [tsum_div_const]
  exact div_le_div_of_nonneg_right hb (by positivity)

open Lean in
run_cmd do
  for nm in #[``gap_mass, ``weighted_gap_bound, ``truncation_bound] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end

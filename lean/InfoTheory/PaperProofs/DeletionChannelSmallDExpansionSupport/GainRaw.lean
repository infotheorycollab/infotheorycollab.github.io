import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.QuadraticLaw
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.OutputDisk

/-! Complex binomial shortening for a centered tilt with a polynomially bounded second variation. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
open Renewal
open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Singular (raw rawTerm)

abbrev Direction := {h : ℕ → ℝ // PolynomialGrowth h}

def rawCTerm (a : Direction) (t z : ℂ) (n k : ℕ) :=
  tiltScore a.val t n * ((1-z)^k * z^(n+1-k) * (n+1).choose k)

def rawC (a : Direction) (t z : ℂ) (k : ℕ) := ∑' n, rawCTerm a t z n k

theorem raw_real {p : RunLaw} {a : Direction} {t : ℝ} (hm : Matches (tiltScore a.val) t p) (d : ℝ) (k : ℕ) :
    rawC a t d k = (raw p d k:ℂ) := by
  unfold rawC raw
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rw [rawCTerm,hm n,rawTerm]
  push_cast
  rfl

theorem raw_zeroC {a : Direction} {t z : ℂ} (n k : ℕ) (hk : n+1 < k) :
    rawCTerm a t z n k = 0 := by simp [rawCTerm,Nat.choose_eq_zero_of_lt hk]

theorem row_norm (a : Direction) (t z : ℂ) (R : ℝ) (n : ℕ) :
    (∑ k ∈ range (n+2), ‖rawCTerm a t z n k‖ * R^k) =
      ‖tiltScore a.val t n‖ * (‖1-z‖*R + ‖z‖)^(n+1) := by
  rw [add_pow,mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [rawCTerm,norm_mul,norm_pow,Complex.norm_natCast,mul_pow]
  ring

theorem single_norm (a : Direction) (t z : ℂ) {R : ℝ} (hr : 0 ≤ R) (n k : ℕ) :
    ‖rawCTerm a t z n k‖ * R^k ≤
      ‖tiltScore a.val t n‖ * (‖1-z‖*R + ‖z‖)^(n+1) := by
  by_cases hk : n+1 < k
  · rw [raw_zeroC n k hk,norm_zero,zero_mul]
    positivity
  rw [← row_norm a t z R]
  exact single_le_sum (f := fun j => ‖rawCTerm a t z n j‖*R^j) (fun _ _ => by positivity)
    (mem_range.mpr (by omega))


def rowMajor (a : Direction) (b : ℝ) (n : ℕ) :=
  (1 + (|centered center n| + |a.val n|))*b^(n+1)

theorem major_sum (a : Direction) {b : ℝ} (hb : 0 ≤ b) (hu : b < 1) :
    Summable (rowMajor a b) := by
  have ha : PolynomialGrowth (fun n => |a.val n|) := by
    obtain ⟨k,C,hC,h⟩ := a.property
    exact ⟨k,C,hC,fun n => by rw [abs_abs]; exact h n⟩
  have hz : PolynomialGrowth (fun n => |centered center n|) := by
    obtain ⟨k,C,hC,h⟩ := center_growth
    exact ⟨k,C,hC,fun n => by rw [abs_abs]; exact h n⟩
  obtain ⟨k,C,hC,h⟩ := (PolynomialGrowth.const 1).add (hz.add ha)
  have hv := summable_pow_mul_geometric_of_norm_lt_one k (by rwa [norm_of_nonneg hb])
  refine (((summable_nat_add_iff 1).mpr hv).mul_left C).of_norm_bounded ?_
  intro n
  rw [rowMajor,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hb _)]
  refine (mul_le_mul_of_nonneg_right (h n) (pow_nonneg hb _)).trans_eq ?_
  simp only [Nat.cast_add,Nat.cast_one,mul_assoc]

theorem raw_major (a : Direction) {t z : ℂ} (ht : ‖t‖ ≤ 1) {R b : ℝ}
    (hr : 0 ≤ R) (hz : ‖1-z‖*R + ‖z‖ ≤ 2*b) (n : ℕ) :
    (∑ k ∈ range (n+2), ‖rawCTerm a t z n k‖ * R^k) ≤ rowMajor a b n := by
  have hv : ‖(centered center n:ℂ)+t*(a.val n:ℂ)‖ ≤ |centered center n| + |a.val n| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) ht)
  have hh : ‖(1:ℂ)+t*((centered center n:ℂ)+t*(a.val n:ℂ))‖ ≤
      1 + (|centered center n| + |a.val n|) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_mul]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (norm_nonneg _) ht).trans hv)
  rw [row_norm,tiltScore,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (fairRun.nonneg n)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hh (fairRun.nonneg n))
    (pow_le_pow_left₀ (by positivity) hz (n+1)) (by positivity) (by
      have := fairRun.nonneg n; positivity)).trans_eq ?_
  rw [rowMajor,mul_right_comm]
  change (1/2:ℝ)^(n+1)*(2*b)^(n+1)*_ = _
  rw [← mul_pow,show (1/2:ℝ)*(2*b)=b by ring,mul_comm]

theorem coeff_major (a : Direction) {t z : ℂ} (ht : ‖t‖ ≤ 1) {R b : ℝ}
    (hr : 0 ≤ R) (hz : ‖1-z‖*R + ‖z‖ ≤ 2*b) (n k : ℕ) :
    ‖rawCTerm a t z n k‖ * R^k ≤ rowMajor a b n := by
  refine (single_norm a t z hr n k).trans ?_
  rw [← row_norm]
  exact raw_major a ht hr hz n


open Lean in
run_cmd do
  for nm in #[``raw_real,``raw_zeroC,``row_norm,``single_norm,``major_sum,``raw_major,``coeff_major] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
end

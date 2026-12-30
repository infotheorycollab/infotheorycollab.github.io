import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RawLaw
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Centering

/-! Complex continuations of shortened run probabilities, expanded as a mixture of binomial rows. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

def rawCTerm (a : ℝ) (t z : ℂ) (n k : ℕ) :=
  affine a t n * ((1-z)^k * z^(n+1-k) * (n+1).choose k)

def rawC (a : ℝ) (t z : ℂ) (k : ℕ) := ∑' n, rawCTerm a t z n k

theorem raw_real {p : RunLaw} {a t : ℝ} (hm : Matches (affine a) t p) (d : ℝ) (k : ℕ) :
    rawC a t d k = (raw p d k:ℂ) := by
  unfold rawC raw
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rw [rawCTerm,hm n,rawTerm]
  push_cast
  rfl

theorem raw_zeroC {a : ℝ} {t z : ℂ} (n k : ℕ) (hk : n+1 < k) :
    rawCTerm a t z n k = 0 := by simp [rawCTerm,Nat.choose_eq_zero_of_lt hk]

theorem row_norm (a : ℝ) (t z : ℂ) (R : ℝ) (n : ℕ) :
    (∑ k ∈ range (n+2), ‖rawCTerm a t z n k‖ * R^k) =
      ‖affine a t n‖ * (‖1-z‖*R + ‖z‖)^(n+1) := by
  rw [add_pow,mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [rawCTerm,norm_mul,norm_pow,Complex.norm_natCast,mul_pow]
  ring

theorem single_norm (a : ℝ) (t z : ℂ) {R : ℝ} (hr : 0 ≤ R) (n k : ℕ) :
    ‖rawCTerm a t z n k‖ * R^k ≤
      ‖affine a t n‖ * (‖1-z‖*R + ‖z‖)^(n+1) := by
  by_cases hk : n+1 < k
  · rw [raw_zeroC n k hk,norm_zero,zero_mul]
    positivity
  rw [← row_norm a t z R]
  exact single_le_sum (f := fun j => ‖rawCTerm a t z n j‖*R^j) (fun _ _ => by positivity)
    (mem_range.mpr (by omega))

open Lean in
run_cmd do
  for nm in #[``raw_real,``raw_zeroC,``row_norm,``single_norm] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end

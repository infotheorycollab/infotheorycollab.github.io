import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.BuildConfig
import Mathlib.Data.Nat.Log

/-! Dyadic alphabet, folded block length and padding estimates. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Build
open Filter

def bits (n : ℕ) := Nat.clog 2 (n+1)
def blocks (M n : ℕ) := n / (M*bits n)

lemma field_bounds {n : ℕ} (hn : 0 < n) :
    0 < bits n ∧ n+1 ≤ 2^bits n ∧ 2^bits n ≤ 2*n := by
  have hb : 0 < bits n := Nat.clog_pos (by decide) (by omega)
  refine ⟨hb,Nat.le_pow_clog (by decide) _,?_⟩
  have ht : 2^(bits n-1) < n+1 := Nat.pow_lt_of_lt_clog (by change bits n-1 < bits n;omega)
  have hh := Nat.mul_le_mul_left 2 (show 2^(bits n-1) ≤ n by omega)
  rwa [← pow_succ',Nat.sub_add_cancel hb] at hh

lemma square (b : ℕ) (hb : 4 ≤ b) : b*b ≤ 2^b := by
  induction b,hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    rw [pow_succ]
    nlinarith

lemma large_bits (k : ℕ) : ∀ᶠ n in atTop, k ≤ bits n := by
  filter_upwards [eventually_ge_atTop (2^k)] with n hn
  exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    (show 2^k < n+1 by omega) |>.le

lemma large_blocks (M k : ℕ) (hM : 0 < M) : ∀ᶠ n in atTop, k ≤ blocks M n := by
  filter_upwards [eventually_ge_atTop 1,large_bits 4,large_bits (2*k*M)] with n hn hb hk
  have hs := (square _ hb).trans (field_bounds hn).2.2
  rw [blocks,Nat.le_div_iff_mul_le (by positivity)]
  have hh := Nat.mul_le_mul_right (bits n) hk
  nlinarith

lemma padding (M n : ℕ) (hM : 0 < M) (hn : 0 < n) :
    M*bits n*blocks M n ≤ n ∧ n < M*bits n*blocks M n + M*bits n := by
  have hb := (field_bounds hn).1
  unfold blocks
  exact ⟨Nat.mul_div_le _ _,by
    have hh := Nat.mod_add_div n (M*bits n)
    have h := Nat.mod_lt n (show 0 < M*bits n by positivity)
    omega⟩

lemma radius (M : ℕ) (hM : 0 < M) {p η : ℝ} (hp : 0 < p) (hη : 0 < η) :
    ∀ᶠ n in atTop, p*n ≤ (p+η)*(M*bits n:ℕ)*blocks M n := by
  obtain ⟨k,hk⟩ := exists_nat_gt (p/η)
  filter_upwards [eventually_ge_atTop 1,large_blocks M k hM] with n hn h
  have hh := (div_lt_iff₀ hη).mp (hk.trans_le (Nat.cast_le.mpr h))
  have ht := (padding _ _ hM hn).2
  have hv : (n:ℝ) < (M*bits n:ℕ)* (blocks M n:ℝ) + (M*bits n:ℕ) := by exact_mod_cast ht
  linarith [mul_lt_mul_of_pos_left hv hp,
    mul_le_mul_of_nonneg_right hh.le (Nat.cast_nonneg (M*bits n))]

open Lean in
run_cmd do
  for n in #[``bits, ``blocks, ``field_bounds, ``square, ``large_bits,
      ``large_blocks, ``padding, ``radius] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Build
end

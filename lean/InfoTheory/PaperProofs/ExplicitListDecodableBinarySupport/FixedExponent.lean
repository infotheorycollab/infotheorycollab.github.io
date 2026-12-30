import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedUpper
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedSpectrum
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


lemma floor_limit {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun N : ℕ => (⌊a*(N:ℝ)⌋₊:ℝ)/N) atTop (𝓝 a) :=
  (tendsto_nat_floor_mul_div_atTop ha).comp tendsto_natCast_atTop_atTop

lemma floor_bound {a : ℝ} (ha : 0 ≤ a) (h1 : a ≤ 1) (N : ℕ) :
    ⌊a*(N:ℝ)⌋₊ ≤ N := by
  exact_mod_cast ((Nat.floor_le (by positivity : 0 ≤ a*(N:ℝ))).trans
    (mul_le_of_le_one_left (Nat.cast_nonneg _) h1))

lemma exponent_lt {m N K d q : ℕ} {R U : ℝ}
    (hm : 0 < m) (hn : 0 < N) (hq : 0 < q)
    (hk : K ≤ N) (hr : K*log q ≤ N*(m*log 2)*R) (hd : 1 < d*(U-R)) :
    (Fintype.card (Fin N → BitVector m):ℝ) * exp (N * (log q - m*log 2*U))^d <
      (((q:ℝ)^(N-K))^d) := by
  rw [Fintype.card_fun,Fintype.card_fin,binary_card,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  rw [← log_lt_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_exp,log_pow,log_pow,Nat.cast_sub hk]
  have := ln2
  linarith [mul_lt_mul_of_pos_left hd (by positivity : 0 < (N:ℝ)*(m*log 2)),
    mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg d : (0:ℝ) ≤ d)]

lemma floor_rate {a : ℝ} {m q : ℕ} (ha : 0 ≤ a) :
    Tendsto (fun N : ℕ => rate m N (q^⌊a*(N:ℝ)⌋₊)) atTop
      (𝓝 (a * log q / (m*log 2))) := by
  have h := ((floor_limit ha).mul_const (log q)).div_const (m*log 2)
  apply h.congr'
  filter_upwards with N
  rw [rate,Nat.cast_pow,log_pow]
  ring


open Lean in
run_cmd do
  for n in #[``floor_limit, ``floor_bound, ``exponent_lt, ``floor_rate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end

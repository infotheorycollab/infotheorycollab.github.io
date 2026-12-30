import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SlopePair
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Absorb

/-! The geometric cutoff error and the second difference sum decay exponentially after the three register-size factors. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

theorem curve_decay {L : ℕ} (hl : 1000 ≤ L) :
    4 * (2 * curveError (7*(L+1)) L (1/100000)) ≤
      10^20 * exp (-(L:ℝ)/1000) := by
  let N := ((7*(L+1):ℕ):ℝ)
  let E := exp (N*(1/100000))
  let Z := exp (-3*(L:ℝ)/1000)
  have hp : 1 ≤ N := by unfold N; exact_mod_cast (show 1 ≤ 7*(L+1) by omega)
  have hn : N ≤ 14 * (L:ℝ) := by unfold N; exact_mod_cast (show 7*(L+1) ≤ 14*L by omega)
  have he : 0 ≤ E := (exp_pos _).le
  have hz : 0 ≤ Z := (exp_pos _).le
  have htail : 1 / (2:ℝ)^L ≤ Z := by
    have hh : exp (-(L:ℝ)/8) ≤ Z := exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) L])
    refine le_trans ?_ hh
    apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 72)).mp
    rw [← mul_div_assoc,mul_one]
    exact tail_exp L
  have hc : N ≤ N^3 := by simpa using pow_le_pow_right₀ hp (show 1 ≤ 3 by decide)
  have hb : N ≤ 140000 * exp (L/10000) := by
    linarith [add_one_le_exp ((L:ℝ)/10000)]
  calc
    _ = 384 * E * (N * (1/2^L)) + 2304 * E * (N^3 * Z) := by
      unfold curveError
      change 4 * (2 * (12 * (4*E*N)/2^L +
        2*(N*(3*(4*E*(N*(12*N*exp (-((3*L:ℕ):ℝ)/1000)))))))) = _
      unfold Z
      push_cast
      rw [neg_mul]
      ring
    _ ≤ 2688 * E * (N^3 * Z) := by
      have hh := mul_le_mul hc htail (by positivity) (by positivity)
      linarith only [mul_le_mul_of_nonneg_left hh he]
    _ ≤ 2688 * E * ((140000 * exp (L/10000))^3 * Z) := by gcongr
    _ = (2688 * 140000^3) * exp (N*(1/100000) + (3*(L:ℝ)/10000 + -3*L/1000)) := by
      unfold E Z
      rw [exp_add,exp_add (3*(L:ℝ)/10000),show 3*(L:ℝ)/10000 = 3*(L/10000) by ring,
        show exp (3*((L:ℝ)/10000)) = exp ((L:ℝ)/10000)^3 by simpa using exp_nat_mul ((L:ℝ)/10000) 3]
      ring
    _ ≤ _ := mul_le_mul (by norm_num) (exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) L]))
      (exp_pos _).le (by norm_num)

open Lean in
run_cmd do
  for nm in #[``curve_decay] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end

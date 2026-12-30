import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.BuildLength

/-! Restrict unused polynomial coefficients to realize exactly A t bits
in a padded block of B t bits. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Build
open Filter

variable {p R z : ℝ} {L : List (Step p)} {x : ℚ}

lemma message_budget (d : Chain p L x z) (C : Config L) (hR : 0 < R) (hz : R < z) :
    ∀ᶠ n in atTop, R*n ≤ ((bits n * coeffs C.M (blocks C.M n) L:ℕ):ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((R*C.M+L.length)/((z-R)*C.M))
  filter_upwards [eventually_ge_atTop 1,large_blocks _ k C.mult] with n hn hN
  have hh := (div_lt_iff₀ (mul_pos (sub_pos.mpr hz) (Nat.cast_pos.mpr C.mult))).mp
    (hk.trans_le (Nat.cast_le.mpr hN))
  have hb := (field_bounds hn).1
  have hw := (padding _ _ C.mult hn).2
  have ht : (n:ℝ) < C.M*(bits n:ℝ)*blocks C.M n+C.M*(bits n:ℝ) := by exact_mod_cast hw
  have hc := coeff_lower (N:=blocks C.M n) d C.fits
  rw [Nat.cast_mul]
  linarith [mul_lt_mul_of_pos_left ht hR,mul_lt_mul_of_pos_right hh (Nat.cast_pos.mpr hb),
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (bits n))]

lemma per_row_rank (C : Config L) (D : Step p) (hD : D ∈ L) :
    ∀ᶠ n in atTop, 0 < D.K C.M (blocks C.M n) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(D.r:ℝ))
  filter_upwards [large_blocks C.M k C.mult] with n hN
  have hi := (div_lt_iff₀ D.rate.1).mp (hk.trans_le (Nat.cast_le.mpr hN))
  have hw : (1:ℝ) ≤ D.W C.M := by exact_mod_cast C.window.trans_le (C.fits D hD).2.2.1
  apply Nat.le_floor
  rw [Nat.cast_one]
  linarith [mul_le_mul_of_nonneg_left hw (mul_nonneg D.rate.1.le
    (Nat.cast_nonneg (blocks C.M n)))]

lemma exact_bits {A B t : ℕ} (hB : 0 < B) {M : ℕ}
    (h : (A:ℝ)/B * (B*t:ℕ) ≤ ((bits (B*t) * coeffs M (blocks M (B*t)) L:ℕ):ℝ)) :
    A*t ≤ bits (B*t)*coeffs M (blocks M (B*t)) L := by
  rw [Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ (Nat.cast_pos.mpr hB).ne'] at h
  exact_mod_cast h

open Lean in
run_cmd do
  for n in #[``message_budget, ``per_row_rank, ``exact_bits] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Build
end

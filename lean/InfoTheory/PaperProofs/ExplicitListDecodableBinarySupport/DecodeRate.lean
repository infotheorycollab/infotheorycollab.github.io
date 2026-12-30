import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.DecodeAssemble
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.DecodeIntegers

/-! The total rounding loss is at most the sum of all row widths,
strictly less than one binary inner block. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Decode
open Mesh Real

variable {p z R : ℝ} {x : ℚ} {L : List (Piece p)} {m N : ℕ}

lemma volume_pos (L : List (Piece p)) (m N : ℕ) : 0 < volume L (count m N) := by
  induction L with
  | nil => simp [volume]
  | cons D L ih =>
    change 0 < D.total (span m D) N*volume L (count m N)
    exact Nat.mul_pos (by unfold Piece.total;positivity) ih

lemma volume_rate (d : Design p L x z) (hm : 0 < m) (ha : ∀ D ∈ L, Aligned D m) (N : ℕ) :
    z*m*N*log 2 - dim m x * log 2 ≤ log (volume L (count m N)) := by
  induction d with
  | nil => simp [volume,dim]
  | @cons L b z d D hD ih =>
    subst b
    have hx := ih (fun T hT => ha T (List.mem_cons_of_mem _ hT))
    have hv := (D.rate_bound hm (ha D (by simp)).2 N).2
    have hp : 0 < D.total (span m D) N := by unfold Piece.total; positivity
    have hs := volume_pos L m N
    change _ ≤ log ((D.total (span m D) N * volume L (count m N) : ℕ):ℝ)
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity),← dim_span m D,Nat.cast_add]
    linarith

lemma exceeds (d : Design p L x z) (hm : 0 < m) (ha : ∀ D ∈ L, Aligned D m)
    (hN : 1 < (z-R)*N) :
    R*m*N*log 2 < log (volume L (count m N)) := by
  refine lt_of_lt_of_le ?_ (volume_rate d hm ha N)
  have hh : dim m x < m :=
    Nat.floor_lt (by
      cases d with
      | nil => simp
      | cons _ D _ => exact mul_nonneg D.valid.mem.1 (Nat.cast_nonneg _)) |>.mpr
        (mul_lt_of_lt_one_left (Nat.cast_pos.mpr hm) (end_bounds d).1)
  have hv := mul_lt_mul_of_pos_right hN (mul_pos (Nat.cast_pos.mpr hm : (0:ℝ)<m) ln2)
  linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hh : (dim m x:ℝ)<m) ln2]

open Lean in
run_cmd do
  for n in #[``volume_pos, ``volume_rate, ``exceeds] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Decode
end

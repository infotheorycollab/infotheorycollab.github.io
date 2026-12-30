import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact decoding with arbitrarily small input amplitude when Bob has no noise. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

private theorem message_fraction {M : ℕ} (m : Fin M) :
    0 ≤ (m.val : ℝ) / M ∧ (m.val : ℝ) / M < 1 := by
  have hM : 0 < (M : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt m.isLt
  have hm : (m.val : ℝ) < (M : ℝ) := by exact_mod_cast m.isLt
  exact ⟨div_nonneg (Nat.cast_nonneg _) hM.le, (div_lt_iff₀ hM).2 (by simpa only [one_mul] using hm)⟩

/-- The transmitted offset places the fractional part of the state, in units
of the spacing, at the fraction encoding the message. -/
def noiselessOffset {M : ℕ} (d : ℝ) (m : Fin M) (s : ℝ) : ℝ :=
  d * ((m.val : ℝ) / M - Int.fract (s / d))

/-- Read the fractional part in units of the spacing as a message index. -/
def noiselessIndex (M : ℕ) [NeZero M] (d y : ℝ) : Fin M :=
  Fin.ofNat M ⌊(M : ℝ) * Int.fract (y / d)⌋₊

theorem noiselessOffset_measurable {M : ℕ} (d : ℝ) :
    Measurable (fun (p : Fin M × ℝ) => noiselessOffset d p.1 p.2) := by
  have hm : Measurable (fun m : Fin M => (m.val : ℝ) / M) := measurable_of_countable _
  have hs : Measurable (fun p : Fin M × ℝ => p.2 / d) := by
    simpa only [div_eq_mul_inv] using (measurable_snd.mul_const d⁻¹ :
      Measurable (fun p : Fin M × ℝ => p.2 * d⁻¹))
  exact ((hm.comp measurable_fst).sub hs.fract).const_mul d

theorem noiselessIndex_measurable (M : ℕ) [NeZero M] (d : ℝ) :
    Measurable (noiselessIndex M d) := by
  have hs : Measurable (fun y : ℝ => y / d) := by
    simpa only [div_eq_mul_inv, id_eq] using (measurable_id.mul_const d⁻¹ :
      Measurable (fun y : ℝ => y * d⁻¹))
  have h := (hs.fract.const_mul (M : ℝ)).nat_floor
  exact (measurable_of_countable (Fin.ofNat M)).comp h

/-- The modulation obeys a pointwise input-amplitude bound for every state. -/
theorem abs_noiselessOffset_le {M : ℕ} {d : ℝ} (hd : 0 ≤ d) (m : Fin M) (s : ℝ) :
    |noiselessOffset d m s| ≤ d := by
  rw [noiselessOffset, abs_mul, abs_of_nonneg hd]
  obtain ⟨hm0, hm1⟩ := message_fraction m
  have hs0 := Int.fract_nonneg (s / d)
  have hs1 := Int.fract_lt_one (s / d)
  have h : |(m.val : ℝ) / M - Int.fract (s / d)| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h hd

/-- The receiver recovers every message for every real state. -/
theorem noiselessIndex_offset {M : ℕ} [NeZero M] {d : ℝ} (hd : 0 < d)
    (m : Fin M) (s : ℝ) :
    noiselessIndex M d (s + noiselessOffset d m s) = m := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hy : (s + noiselessOffset d m s) / d =
      (⌊s / d⌋ : ℤ) + (m.val : ℝ) / M := by
    rw [noiselessOffset, add_div, mul_comm d, mul_div_cancel_right₀ _ hd.ne', Int.fract]
    ring
  apply Fin.ext
  unfold noiselessIndex
  rw [hy, Int.fract_intCast_add, Int.fract_eq_self.mpr (message_fraction m),
    mul_comm (M : ℝ), div_mul_cancel₀ _ hM, Nat.floor_natCast]
  exact Nat.mod_eq_of_lt m.isLt

end

open Lean in
run_cmd do
  for decl in #[``noiselessOffset_measurable, ``noiselessIndex_measurable,
      ``abs_noiselessOffset_le, ``noiselessIndex_offset] do
    let axioms ← collectAxioms decl
    let bad := axioms.filter (fun a => a != ``propext && a != ``Classical.choice && a != ``Quot.sound)
    unless bad.isEmpty do
      throwError "{decl} depends on disallowed axioms: {bad}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

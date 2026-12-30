import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Scalar comparison and sharp crossover for the reverse packing inequality. -/
noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real

def cutoff (d : ℝ) := √(1 - 1 / (2*d)^2)
def radius (a t : ℝ) := √(1 + 4*a^2 + 4*a*t)
def F (d s : ℝ) := d * radius s (cutoff d)
def vac (k : ℝ) := √(k^2 - 1/4)
def crit (k d : ℝ) := (vac k - vac d) / (2*d)

variable {d k s : ℝ}

theorem vac_sq (hd : 1/2 ≤ d) : vac d ^ 2 = d^2 - 1/4 :=
  sq_sqrt (by nlinarith)

theorem cutoff_id (hd : 1/2 ≤ d) : d * cutoff d = vac d := by
  have h : 0 < d := by linarith
  unfold cutoff vac
  conv_lhs => lhs; rw [← sqrt_sq h.le]
  rw [← sqrt_mul (sq_nonneg d)]
  congr 1
  field_simp
  <;> ring

theorem F_sq (hd : 1/2 ≤ d) (hs : 0 ≤ s) :
    F d s ^ 2 = (2*d*s + vac d)^2 + 1/4 := by
  have ht : 0 ≤ cutoff d := sqrt_nonneg _
  unfold F radius
  rw [mul_pow, sq_sqrt (by positivity)]
  linear_combination 4*d*s * (cutoff_id hd) - vac_sq hd

theorem F_pos (hd : 1/2 ≤ d) (hs : 0 ≤ s) : 0 < F d s := by
  have h : 0 < d := by linarith
  unfold F radius cutoff
  positivity

theorem F_mono (hd : 1/2 ≤ d) (hk : d ≤ k) (hs : 0 ≤ s) :
    F d s ≤ F k s := by
  have h : 0 < d := by linarith
  have hv : vac d ≤ vac k := sqrt_le_sqrt (by nlinarith)
  have hl : 0 ≤ 2*d*s + vac d := by unfold vac; positivity
  have hm : 2*d*s + vac d ≤ 2*k*s + vac k := by nlinarith
  have hsq := pow_le_pow_left₀ hl hm 2
  nlinarith [F_pos (hd.trans hk) hs, F_sq hd hs, F_sq (hd.trans hk) hs]

theorem crit_range (hd : 1/2 ≤ d) (hk : d < k) :
    0 < crit k d ∧ crit k d ≤ vac k := by
  have h : 0 < d := by linarith
  have hv : vac d < vac k := sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  have hp : 0 ≤ vac d := sqrt_nonneg _
  unfold crit
  exact ⟨div_pos (by linarith) (by positivity),
    (div_le_iff₀ (by positivity)).2 (by nlinarith)⟩

theorem F_lt_iff (hd : 1/2 ≤ d) (hk : d < k) (hs : 0 ≤ s) :
    F d s < k ↔ s < crit k d := by
  have h : 0 < d := by linarith
  have hp : 0 ≤ vac d := sqrt_nonneg _
  have hq : 0 ≤ vac k := sqrt_nonneg _
  have hl : 0 ≤ 2*d*s + vac d := by positivity
  have he := F_sq hd hs
  have hf := vac_sq (hd.trans hk.le)
  unfold crit
  rw [lt_div_iff₀ (by positivity)]
  constructor
  · intro hh
    by_contra! hc
    have hm : vac k ≤ 2*d*s + vac d := by linarith
    nlinarith [pow_le_pow_left₀ hq hm 2, F_pos hd hs]
  · intro hh
    have hm : 2*d*s + vac d < vac k := by linarith
    nlinarith [pow_lt_pow_left₀ hm hl (by decide : (2:ℕ) ≠ 0)]

open Lean in
run_cmd do
  for result in [``vac_sq, ``cutoff_id, ``F_sq, ``F_pos, ``F_mono, ``crit_range, ``F_lt_iff] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison

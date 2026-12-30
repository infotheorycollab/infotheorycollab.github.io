import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.Defs

/-! A logarithmic depth cutoff yields the required polynomial match tail. -/

noncomputable section

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- For any positive transition bound `p < 1`, the additional number of
letters needed for a power-`a` tail grows logarithmically. -/
def dstLogCutoff (p a : ℝ) (m : ℕ) : ℕ :=
  1 + ⌈(a / (-Real.log p)) * Real.log ((m : ℝ) + 2)⌉₊

theorem dstLogCutoff_pos (p a : ℝ) (m : ℕ) : 1 ≤ dstLogCutoff p a m := by
  unfold dstLogCutoff
  omega

/-- Each potential pairwise match beyond the cutoff has probability at
most the selected negative power of the horizon. -/
theorem dstLogCutoff_match_bound {p : ℝ} (hp : 0 < p) (hpOne : p < 1)
    (a : ℝ) (m : ℕ) : p ^ (dstLogCutoff p a m - 1) ≤ ((m : ℝ) + 2) ^ (-a) := by
  have hLog : Real.log p < 0 := Real.log_neg hp hpOne
  let r := (a / (-Real.log p)) * Real.log ((m : ℝ) + 2)
  have hCeil : r ≤ (⌈r⌉₊ : ℝ) := Nat.le_ceil r
  have hR : dstLogCutoff p a m - 1 = ⌈r⌉₊ := by
    unfold dstLogCutoff r
    omega
  rw [hR, ← Real.rpow_natCast, Real.rpow_def_of_pos hp, Real.rpow_def_of_pos (by positivity)]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ Real.log p * r := mul_le_mul_of_nonpos_left hCeil hLog.le
    _ = _ := by dsimp [r]; field_simp [hLog.ne]

/-- Bounding all `s` stacks and pairs by the worst pair still gives the
polynomial margin needed for the good event. -/
theorem dstLogCutoff_all_pairs {p : ℝ} (hp : 0 < p) (hpOne : p < 1) (s m : ℕ)
    (hs : s ≤ m + 2) :
    (s : ℝ) * (m : ℝ) ^ 2 * p ^ (dstLogCutoff p 11 m - 1) ≤ ((m : ℝ) + 2) ^ (-8 : ℝ) := by
  have hM : (m : ℝ) ≤ (m : ℝ) + 2 := by linarith
  have hS : (s : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast hs
  have hPair : (s : ℝ) * (m : ℝ) ^ 2 ≤ ((m : ℝ) + 2) ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc
      _ ≤ ((m : ℝ) + 2) * ((m : ℝ) + 2) ^ 2 :=
        mul_le_mul hS (pow_le_pow_left₀ (by positivity) hM 2) (by positivity) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ((m : ℝ) + 2) ^ (3 : ℝ) * ((m : ℝ) + 2) ^ (-11 : ℝ) :=
      mul_le_mul hPair (dstLogCutoff_match_bound hp hpOne 11 m) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; norm_num

end InfoTheory.PaperProofs.MarkovLz78Oscillations

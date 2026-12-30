import InfoTheory.PaperProofs.SlepianWolfHighRateCornerSupport.ProbTools

/-!
# Cited Published Literature Inputs

Per `paper/MANUSCRIPT_STANDARDS.md` §1.6, results cited directly from published
peer-reviewed literature are exempt from local formalization and are packaged here
as explicit hypothesis structures (never `axiom` declarations):

1. `ZeroRateCCConverse`: The zero-rate constant-composition converse of
   Csiszár–Körner (2011, Prob. 10.22) and Bondaschi–Dalai (2022, Sec. V),
   stating `Ē_cc(W, Q, r) ≤ C[f_W](Q)` for every `r > 0`.
   (In `OneSidedEnvelope.lean`, we also prove this unconditionally for every
   binary-input channel `|X| = 2` via our self-contained Plotkin–Chebyshev argument.)
2. `MRRW1Bound`: The McEliece–Rodemich–Rumsey–Welch first linear programming
   bound (McEliece et al., *IEEE T-IT* 1977) combined with Lemma 3 on `BSC(p)`,
   giving `Ē_cc(BSC(p), Q, r) ≤ δ_MRRW1(r) · B(p)` for every `Q ∈ P({0, 1})`
   and `r > 0`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.SlepianWolfHighRateCorner

/-- **Cited Input 1 (Csiszár–Körner 2011 Prob. 10.22; Bondaschi–Dalai 2022 Sec. V):**
    Zero-rate constant-composition converse `Ē_cc(W, Q, r) ≤ C[f_W](Q)` for all `r > 0`. -/
structure ZeroRateCCConverse {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (W : DMC X Y) (Q : ProbDist X) : Prop where
  bound : ∀ r : ℝ, 0 < r → upperCCReliability W Q r ≤ concaveEnvelope (channelQuadForm W) Q

/-- MRRW1 asymptotic minimum-distance bound `δ_MRRW1(r) = 1/2 - √(u(1 - u))` where `u = h₂⁻¹(r)`. -/
noncomputable def deltaMRRW1 (r : ℝ) : ℝ :=
  let u := invBinaryEntropy r
  (1 / 2 : ℝ) - Real.sqrt (u * (1 - u))

/-- BSC Bhattacharyya distance `B(p) = -log₂(2 √(p (1 - p)))`. -/
noncomputable def bscBhattDist (p : ℝ) : ℝ :=
  -log2 (2 * Real.sqrt (p * (1 - p)))

/-- **Cited Input 2 (McEliece–Rodemich–Rumsey–Welch 1977 + Lemma 3):**
    For `BSC(p)` (`0 < p < 1/2`), every composition `Q` and positive rate `r > 0`
    satisfies `Ē_cc(BSC(p), Q, r) ≤ δ_MRRW1(r) · B(p)`. -/
structure MRRW1Bound (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) : Prop where
  cc_bound : ∀ (Q : ProbDist Bool) (r : ℝ), 0 < r →
    upperCCReliability (bsc p hp0.le (by linarith)) Q r ≤ deltaMRRW1 r * bscBhattDist p

/-- Sanity check: `0 < B(p)` for `0 < p < 1/2`. -/
lemma bscBhattDist_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) : 0 < bscBhattDist p := by
  unfold bscBhattDist
  have hprod : 0 < p * (1 - p) := by nlinarith
  have hlt : 2 * Real.sqrt (p * (1 - p)) < 1 := by
    have hsq : p * (1 - p) < 1 / 4 := by nlinarith [sq_pos_of_ne_zero (show p - 1 / 2 ≠ 0 by linarith)]
    have hrt : Real.sqrt (p * (1 - p)) < 1 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    linarith
  have hlog : log2 (2 * Real.sqrt (p * (1 - p))) < log2 1 :=
    log2_lt_log2 (by positivity) hlt
  have h0 : log2 1 = 0 := by simp [log2]
  linarith

/-- Sanity check: `0 ≤ δ_MRRW1(r)` for all `r : ℝ`. -/
lemma deltaMRRW1_nonneg (r : ℝ) : 0 ≤ deltaMRRW1 r := by
  unfold deltaMRRW1
  set u := invBinaryEntropy r
  have hle : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hrt : Real.sqrt (u * (1 - u)) ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  linarith

end InfoTheory.PaperProofs.SlepianWolfHighRateCorner

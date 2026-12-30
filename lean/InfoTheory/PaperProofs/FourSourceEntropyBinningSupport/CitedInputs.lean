import InfoTheory.Core

/-!
# Certified Numerical Input for Branch (1, 1) of Theorem 3(b)(ii)

The proof of Theorem 3(b)(ii) takes the one-dimensional rational-interval bound for branch `(1, 1)`
of the degraded ternary witness in Appendix C as a hypothesis:
  `∀ r ∈ [0, 1], h₂(r) - 3 h₂((1 + r) / 2) + 4 h₂((1 + r) / 4) ≤ 31 / 40 + 129 / 40 * r + 11142 / 10^8`.

In `main.tex` (Theorem 3(b)(ii) and Appendix C), this 1D bound is explicitly stated as
*"proved via exact rational interval arithmetic for one branch"* and is certified over 2370
adaptive exact-rational subintervals with pure-stdlib Taylor interval arithmetic in
`paper/four-source-entropy-binning/code/verify_four_source_certs.py` (`cert_3_degraded_w0_pos_r1_vs_r2`).

The manuscript review records the Lean build, replay, and statement-comparison status.
-/

open InfoTheory

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-- The 1D function `ψ(r) = h₂(r) - 3 h₂((1 + r) / 2) + 4 h₂((1 + r) / 4)` from Appendix C. -/
def branch11Psi (r : ℝ) : ℝ :=
  binaryEntropy r - 3 * binaryEntropy ((1 + r) / 2) + 4 * binaryEntropy ((1 + r) / 4)

/-- The affine upper-bounding line `ℓ(r) = 31 / 40 + (129 / 40) r` from Appendix C. -/
def branch11Line (r : ℝ) : ℝ :=
  (31 : ℝ) / 40 + (129 : ℝ) / 40 * r

/-- **Certified `NUMERIC` input** (`code/verify_four_source_certs.py`, `cert_3`, 2370 adaptive
    exact-rational boxes): for all `r ∈ [0, 1]`,
    `ψ(r) ≤ 31 / 40 + (129 / 40) r + 11142 / 10^8`. -/
def Branch11IntervalBound : Prop :=
  ∀ r : ℝ, 0 ≤ r → r ≤ 1 → branch11Psi r ≤ branch11Line r + (11142 : ℝ) / 10 ^ 8

/-- Non-vacuity check at `r = 1`: `ψ(1) = 0 - 3·0 + 4·1 = 4`, while `ℓ(1) = 4`,
    so `ψ(1) ≤ ℓ(1) + 11142 / 10^8` holds strictly. -/
theorem branch11Psi_at_one :
    branch11Psi 1 ≤ branch11Line 1 + (11142 : ℝ) / 10 ^ 8 := by
  have h0 : binaryEntropy 0 = 0 := by simp [binaryEntropy, negPLogP, log2]
  have h1 : binaryEntropy 1 = 0 := by simp [binaryEntropy, negPLogP, log2]
  have hhalf : binaryEntropy (1 / 2) = 1 := by
    have hpos : ¬ ((1 / 2 : ℝ) ≤ 0) := by norm_num
    have hlog : log2 (1 / 2) = -1 := by
      unfold log2
      rw [one_div, Real.log_inv, neg_div, div_self (Real.log_pos (by norm_num)).ne']
    unfold binaryEntropy negPLogP
    norm_num [hpos, hlog]
  unfold branch11Psi branch11Line
  have h11 : (1 + (1 : ℝ)) / 2 = 1 := by norm_num
  have h14 : (1 + (1 : ℝ)) / 4 = 1 / 2 := by norm_num
  rw [h11, h14, h1, hhalf]
  norm_num

end InfoTheory.PaperProofs.FourSourceEntropyBinning

import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonCost
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonWitness

/-! Finite pair-energy inequality under local transition conditions.
No assumptions on distance multiplicities of the codebook are used. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Finset Spectrum
variable {n w k r l L t M : ℕ} (hn : 2*w ≤ n) {V z a b c A B : ℝ} (C : Fin M → Word n)

theorem remove_diagonal {A B Q D M W P : ℝ}
    (hW : 0 < W) (hM : 0 ≤ M) (hP : 0 ≤ P) (hB : W*D ≤ B)
    (h : A*M^2 ≤ P*(M*D+Q)) (hs : 2*P*B ≤ M*W*A) :
    M^2*A ≤ 2*P*Q := by
  apply le_of_mul_le_mul_left _ hW
  linarith only [mul_le_mul_of_nonneg_left hB (mul_nonneg hP hM),
    mul_le_mul_of_nonneg_left hs hM,mul_le_mul_of_nonneg_left h hW.le]

theorem finite_transfer (x : Slice n w) (ha : 0 ≤ a) (hw : a*w ≤ 1/2)
    (hk' : 0 < k) (hk : k ≤ w) (hz : 0 ≤ z) (hv : 0 ≤ V)
    (h : ∀ d ≤ n, V*(commonCount n w d:ℝ)*(1-a*d/2)^t ≤ z^d)
    (hA : A ≤ V*(n.choose w:ℝ)^2*killed (step hn a) k t 0)
    (hs : 2*(2:ℝ)^n*(((t:ℝ)+1)*(n.choose k:ℝ)*(1+z)^n) ≤ M*(n.choose w:ℝ)*A) :
    (M:ℝ)^2*A ≤ 2*(2:ℝ)^n*pairs C z := by
  have hW : (0:ℝ) < n.choose w := by exact_mod_cast Nat.choose_pos (show w ≤ n by omega)
  let D := (n.choose w:ℝ)*V*diag hn a k t
  have hD : (n.choose w:ℝ)*D ≤ ((t:ℝ)+1)*(n.choose k:ℝ)*(1+z)^n := by
    unfold D
    convert diag_upper hn x ha hw hk hz hv h using 1
    ring
  apply remove_diagonal hW (Nat.cast_nonneg M) (by positivity) hD _ hs
  have h₁ := mul_le_mul_of_nonneg_left (cube_charge hn C ha hw hk' hk t) hv
  rw [mul_left_comm V ((2:ℝ)^n)] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (weighted_charge C (b:=diag hn a k t) h)
    (by positivity))
  unfold D
  linarith only [h₂,mul_le_mul_of_nonneg_right hA (sq_nonneg (M:ℝ))]

theorem finite_energy (x : Slice n w) (ha : 0 ≤ a) (hw : a*w ≤ 1/2)
    (hk : k ≤ w) (hr : r ≤ w) (hl : 0 < l) (hL : l+L < k)
    (hb : ∀ i, l ≤ i → i ≤ l+L → b ≤ step hn a i i)
    (hc : ∀ i, l ≤ i → i < l+L → c ≤ Real.sqrt (step hn a i (i+1)*step hn a (i+1) i))
    (hloss : ((L:ℝ)+1)*(1-a*r) < (L+1:ℝ)*b+L*(2*c))
    (hz : 0 ≤ z) (hv : 0 ≤ V)
    (h : ∀ d ≤ n, V*(commonCount n w d:ℝ)*(1-a*d/2)^(t+t) ≤ z^d)
    (hA : A ≤ n.choose (2*r)*(V*(commonCount n w (2*r):ℝ)*(1-a*r)^(t+t)))
    (hs : 2*(2:ℝ)^n*((((t+t:ℕ):ℝ)+1)*(n.choose k:ℝ)*(1+z)^n) ≤ M*(n.choose w:ℝ)*A) :
    (M:ℝ)^2*A ≤ 2*(2:ℝ)^n*pairs C z := by
  exact finite_transfer hn C x ha hw (by omega) hk hz hv h
    (hA.trans (local_lower hn hr hv (local_return hn ha hw hk hr hl hL hb hc hloss x t))) hs

end
open Lean Elab Command in
run_cmd do
  for result in #[``remove_diagonal,``finite_transfer,``finite_energy] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson

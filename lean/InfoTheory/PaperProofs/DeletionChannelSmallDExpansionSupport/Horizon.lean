import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.FiniteChain

/-! The exponential moment absorbs all possible cuts up to a dyadic horizon. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
open Mask Align

variable (X : StationaryLaw) {d : ℝ}

theorem horizon_bound {L q : ℕ} (hl : 1000 ≤ L) (hq : q ≤ 2^L) :
    exp (-8 * L) * ((q+1:ℝ)^3 * (q*L+1:ℝ)) ≤ L * exp (-(L:ℝ)/2000) := by
  have hl' : (1000:ℝ) ≤ L := by exact_mod_cast hl
  have he : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have hq' : (q:ℝ) ≤ exp L := by
    have := pow_le_pow_left₀ (by norm_num) he L
    rw [← exp_nat_mul,mul_one] at this
    exact le_trans (by exact_mod_cast hq) this
  have ha : (q:ℝ)+1 ≤ exp ((L:ℝ)+1) := by
    rw [exp_add]
    nlinarith [add_one_le_exp L]
  have hb : (q*L+1:ℝ) ≤ exp ((L:ℝ)+1) * exp L := by
    refine le_trans (b := ((q:ℝ)+1)*(L+1:ℝ)) (by nlinarith) ?_
    exact mul_le_mul ha (add_one_le_exp _) (by positivity) (exp_pos _).le
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (pow_le_pow_left₀ (by positivity) ha 3) hb (by positivity) (by positivity)) (exp_pos _).le) ?_
  refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le (by linarith : (1:ℝ) ≤ L))
  rw [← exp_nat_mul,← exp_add,← exp_add,← exp_add,exp_le_exp]
  norm_num
  linarith

def chainError (d : ℝ) (L : ℕ) :=
  18 * exp (-(L:ℝ)/2000) + 48 * X.badMass L * (L*d)

theorem affine_estimate (hd : 0 ≤ d) (hu : d ≤ 1/4000) {L q : ℕ} (hl : 1000 ≤ L)
    (hq : 1 ≤ q) (ht : q ≤ 2^L) :
    |X.logEmb d (q*L) - (q * (X.logEmb d (2*L) - X.logEmb d L) +
      (2 * X.logEmb d L - X.logEmb d (2*L)))| ≤ q * L * X.chainError d L := by
  rw [show q * (X.logEmb d (2*L) - X.logEmb d L) +
      (2 * X.logEmb d L - X.logEmb d (2*L)) =
      q * X.logEmb d L + ((q:ℝ)-1) * (X.logEmb d (2*L) - X.logEmb d L - X.logEmb d L)
      by ring]
  refine (X.finite_chain hd hu hl hq).trans ?_
  rw [mul_assoc (2 * (q:ℝ)) (exp _)]
  unfold chainError
  linarith only [mul_le_mul_of_nonneg_left (horizon_bound hl ht) (Nat.cast_nonneg q)]

open Lean in
run_cmd do
  for nm in #[``horizon_bound,``affine_estimate] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
end

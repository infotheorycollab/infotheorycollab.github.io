import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.MeanGap
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RateStep

/-! The error at a fixed horizon is at most the entropy cost of revealing one cut. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
open Mask Align

variable (X : StationaryLaw) {d : ℝ}

theorem rate_gap (hd : 0 ≤ d) (hu : d < 1) {n : ℕ} (hn : 0 < n) :
    |n * X.A d - X.logEmb d n| ≤ log ((n:ℝ)+1) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have ha := X.embedding_limit hd hu.le
  have hb := rate_step (C := (X.logEmb d n + log ((n:ℝ)+1)) / n) ha hn (M := 0)
    (fun m _ => by
      rw [mul_div_cancel₀ _ hp.ne',Nat.add_comm]
      linarith [X.logEmb_cut hd hu n m])
  have hc := rate_step (u := fun m => -X.logEmb d m) (C := -X.logEmb d n / n)
    (r := -X.A d) (by simpa only [neg_div] using ha.neg) hn (M := 0)
    (fun m _ => by
      rw [mul_div_cancel₀ _ hp.ne']
      exact X.neg_logEmb_subadd hd hu.le m n)
  rw [le_div_iff₀ hp] at hb hc
  exact abs_le.mpr ⟨by linarith [log_nonneg (by linarith : 1 ≤ (n:ℝ)+1)],by linarith⟩

theorem dyadic_gap (hd : 0 ≤ d) (hu : d < 1) {L : ℕ} (hl : 1000 ≤ L) :
    |(2:ℝ)^L * L * X.A d - X.logEmb d (2^L*L)| ≤ 2 * L := by
  have hL : 0 < L := by omega
  have ha := X.rate_gap hd hu (n := 2^L*L) (by positivity)
  push_cast at ha
  refine ha.trans ?_
  rw [log_le_iff_le_exp (by positivity)]
  have ht : L + 1 ≤ 2^L := Nat.lt_two_pow_self
  have hz : (L:ℝ) + 1 ≤ 2^L := by exact_mod_cast ht
  have he : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have hh := pow_le_pow_left₀ (by norm_num) he L
  rw [← exp_nat_mul,mul_one] at hh
  rw [two_mul,exp_add]
  refine le_trans (b := (2:ℝ)^L * (L+1)) ?_ (mul_le_mul hh (hz.trans hh)
    (by positivity) (exp_pos _).le)
  linarith

open Lean in
run_cmd do
  for nm in #[``rate_gap,``dyadic_gap] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
end

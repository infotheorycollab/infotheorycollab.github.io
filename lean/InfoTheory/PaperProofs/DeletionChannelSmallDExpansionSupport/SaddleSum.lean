import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SaddleEnvelope

/-! An elementary upper bound on the entire infinite series, with a residual geometric factor independent of derivative order. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Filter
open scoped Topology

def massTerm (w : ℕ → ℝ) (m k : ℕ) := (1/2:ℝ)^k * w k ^ m

def momentRoot (w : ℕ → ℝ) (m : ℕ) :=
  (∑' k, massTerm w m k)^((m:ℝ)⁻¹) / ((m:ℝ)*log m)

variable {w : ℕ → ℝ} {a b B C : ℝ}

theorem tilt_eq (a : ℝ) (w : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    massTerm w m k = exp (a-log 2)^k * (w k * exp (-(a*(k/(m:ℝ)))))^m := by
  have hm' : (m:ℝ) ≠ 0 := by positivity
  rw [massTerm,mul_pow,mul_comm (w k ^ m),← mul_assoc,← exp_nat_mul,← exp_nat_mul,← exp_add]
  have hh : (k:ℝ)*(a-log 2) + m * -(a*(k/(m:ℝ))) = k*(-log 2) := by field_simp; ring
  rw [hh,exp_nat_mul,exp_neg,exp_log (by norm_num : (0:ℝ) < 2),one_div]

theorem tilt_total (h : RegularWeight w b) (ha : 0 < a) (hu : a < log 2)
    (hb : b < B) (hc : 0 < C) (he : ∀ k : ℕ, w k ≤ C+B*((k:ℝ)*log k))
    {m : ℕ} (hm : 1 ≤ m) :
    Summable (massTerm w m) ∧
      (∑' k, massTerm w m k) ≤ (1-exp (a-log 2))⁻¹ * (tiltPeak a B C m)^m := by
  have hp := exp_pos (a-log 2)
  have hr : exp (a-log 2) < 1 := exp_lt_one_iff.mpr (sub_neg.mpr hu)
  have ht := (summable_geometric_of_lt_one hp.le hr).mul_right (tiltPeak a B C m ^ m)
  have hf (k : ℕ) : massTerm w m k ≤ exp (a-log 2)^k * tiltPeak a B C m ^ m := by
    rw [tilt_eq a w hm k]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (h.nonneg k) (exp_pos _).le)
      (tilt_uniform ha (h.pos.trans hb) hc he (by exact_mod_cast hm) k) _) (pow_nonneg hp.le _)
  have hs := Summable.of_nonneg_of_le (fun k => by
    unfold massTerm
    have := h.nonneg k
    positivity) hf ht
  refine ⟨hs,(hs.tsum_le_tsum hf ht).trans_eq ?_⟩
  rw [tsum_mul_right,tsum_geometric_of_lt_one hp.le hr]

open Lean in
run_cmd do
  for nm in #[``tilt_eq,``tilt_total] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end

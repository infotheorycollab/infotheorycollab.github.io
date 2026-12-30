import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Scalar
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss
open Filter Topology Real

/-- Revealed-mask information per survivor in nats, as a function of bias. -/
noncomputable def revealed (ρ : ℝ) : ℝ := log 2 - binEntropy ((1-ρ)/2)

theorem revealed_pos {ρ : ℝ} (hρ : 0 < ρ) (h : ρ ≤ 1) : 0 < revealed ρ := by
  unfold revealed
  rw [sub_pos, ← binEntropy_two_inv]
  apply binEntropy_strictMonoOn
  · constructor <;> linarith
  · constructor <;> norm_num
  · linarith

theorem revealed_mono {ρ σ : ℝ} (hρ : 0 ≤ ρ) (h : ρ ≤ σ) (hs : σ ≤ 1) :
    revealed ρ ≤ revealed σ := by
  apply sub_le_sub_left
  apply binEntropy_strictMonoOn.monotoneOn
  · constructor <;> linarith
  · constructor <;> linarith
  · linarith

theorem revealed_eq {ρ : ℝ} (hp : 0 ≤ ρ) (hl : ρ < 1) :
    revealed ρ = ((1-ρ)*log (1-ρ) + (1+ρ)*log (1+ρ))/2 := by
  unfold revealed binEntropy
  rw [show 1-(1-ρ)/2 = (1+ρ)/2 by ring, log_inv, log_inv,
    log_div (by linarith : 1-ρ ≠ 0) (by norm_num),
    log_div (by linarith : 1+ρ ≠ 0) (by norm_num)]
  ring

theorem revealed_taylor {ρ : ℝ} (hp : 0 ≤ ρ) (hl : ρ ≤ 1/2) :
    |revealed ρ - ρ^2 / 2| ≤ 3 * ρ^4 := by
  have h (x : ℝ) (hx : |x| = ρ) :
      |x + x^2/2 + x^3/3 + log (1-x)| ≤ 2*ρ^4 := by
    have h₀ := abs_log_sub_add_sum_range_le (show |x| < 1 by linarith) 3
    norm_num [Finset.sum_range_succ, hx] at h₀
    apply h₀.trans
    rw [div_le_iff₀ (by linarith : 0 < 1-ρ)]
    nlinarith [mul_nonneg (pow_nonneg hp 4) (show 0 ≤ 1-2*ρ by linarith)]
  have hm := mul_le_mul_of_nonneg_left (h ρ (abs_of_nonneg hp))
    (show 0 ≤ 1-ρ by linarith)
  have ha := mul_le_mul_of_nonneg_left (h (-ρ) ((abs_neg ρ).trans (abs_of_nonneg hp)))
    (show 0 ≤ 1+ρ by linarith)
  rw [sub_neg_eq_add] at ha
  have hmul {a b : ℝ} (ha : 0 ≤ a) : a * |b| = |a*b| := by rw [abs_mul, abs_of_nonneg ha]
  rw [hmul (by linarith : 0 ≤ 1-ρ), abs_le] at hm
  rw [hmul (by linarith : 0 ≤ 1+ρ), abs_le] at ha
  rw [revealed_eq hp (by linarith), abs_le]
  constructor <;> linarith [hm.1, hm.2, ha.1, ha.2, pow_nonneg hp 4]

run_cmd do
  for result in #[``revealed_pos, ``revealed_mono, ``revealed_eq, ``revealed_taylor] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss

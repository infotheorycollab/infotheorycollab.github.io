import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RawRecurrence
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Centering

/-! For real deletion probabilities, keeping an entire run lower bounds the complete output-run mass. This supplies a strictly positive denominator for logarithmic derivatives. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
variable {X : StationaryLaw} {p q : RunLaw} {μ ν d : ℝ}

theorem raw_summable (p : RunLaw) (hd : 0 ≤ d) (hu : d < 1) (k : ℕ) :
    Summable (fun n => rawTerm p d n k) := by
  have hh := (raw_joint p hd hu (s := 1) zero_le_one le_rfl).prod_symm
  simpa [Function.uncurry] using hh.prod_factor k

theorem raw_lower (p : RunLaw) (hd : 0 ≤ d) (hu : d < 1) (k : ℕ) :
    p.mass k * (1-d)^(k+1) ≤ raw p d (k+1) := by
  refine le_trans ?_ ((raw_summable p hd hu (k+1)).le_tsum k
    (fun i _ => raw_nonneg p hd hu _ _))
  simp [rawTerm]

theorem output_lower (h : Residual X p μ) (hd : 0 ≤ d) (hu : d < 1)
    (hq : Residual (X.thinned hd hu) q ν) (k : ℕ) :
    p.mass k * (1-d)^(k+1) ≤ q.mass k := by
  rw [recurrence h hd hu hq]
  exact (raw_lower p hd hu k).trans (le_add_of_nonneg_right
    (mul_nonneg (p.pgf_bound hd hu.le).1 (convolution_unit p q hd hu k).1))

theorem affine_lower {t : ℝ} (hm : Matches (affine center) t p)
    (ht : 0 ≤ t) (hs : t * exp (center-1) ≤ 1/2)
    (h : Residual X p μ) (hd : 0 ≤ d) (hu : d < 1)
    (hq : Residual (X.thinned hd hu) q ν) (k : ℕ) :
    (1/2:ℝ)*((1-d)/2)^(k+1) ≤ q.mass k := by
  have he : p.mass k = fairRun.mass k * (1+t*centered center k) := by
    apply Complex.ofReal_injective
    simpa [affine] using (hm k).symm
  refine le_trans ?_ (output_lower h hd hu hq k)
  rw [show (1-d)/2 = (1/2:ℝ)*(1-d) by ring,mul_pow,← mul_assoc,he,mul_comm (1/2:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (sub_nonneg.mpr hu.le) _)
  exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left (score_below k) ht] : (1/2:ℝ) ≤ 1+t*centered center k)
    (fairRun.nonneg k)

open Lean in
run_cmd do
  for nm in #[``raw_summable,``raw_lower,``output_lower,``affine_lower] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end

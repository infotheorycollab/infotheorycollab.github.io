import Mathlib.Analysis.SpecialFunctions.Exponential
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ExpTerm
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Rms

/-! Pass a geometric bound on finite Taylor sums to the exponential kernel. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

open Filter Stretch
open scoped Topology

def partialExp (k : ℕ) (z : ℂ) := ∑ j ∈ range k, z^(j+1) / ((j+1).factorial:ℂ)

theorem partial_tendsto (z : ℂ) :
    Tendsto (fun k => partialExp k z) atTop (𝓝 (Complex.exp z - 1)) := by
  rw [Complex.exp_eq_exp_ℂ]
  have ht := ((NormedSpace.expSeries_div_hasSum_exp z).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)).sub_const 1
  simpa [Function.comp_def,sum_range_succ',partialExp] using ht

theorem two_norm (f : Word n → ℂ) : normP 2 f = rms f := by
  rw [normP,rms,← sqrt_div (by positivity),sqrt_eq_rpow]
  simp [Word]

theorem partial_rms (f : Word n → ℂ) (h : ∀ p : ℝ, 1 ≤ p → normP p f ≤ p/512) (k : ℕ) :
    rms (fun x => partialExp k (f x)) ≤ 1/32 := by
  rw [← two_norm]
  refine (normP_sum (by norm_num : (1:ℝ) ≤ 2) (range k)
    (fun j x => f x^(j+1) / ((j+1).factorial:ℂ))).trans ?_
  have ht := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num)).mul_right
    (1/64:ℝ)
  refine le_trans ?_ ((ht.summable.sum_le_tsum (range k) (fun _ _ => by positivity)).trans (by rw [ht.tsum_eq]; norm_num))
  apply sum_le_sum
  intro j _
  rw [← pow_succ]
  exact exp_term_norm f h (by omega)

theorem exp_rms (f : Word n → ℂ) (h : ∀ p : ℝ, 1 ≤ p → normP p f ≤ p/512) :
    rms (fun x => Complex.exp (f x) - 1) ≤ 1/32 := by
  have ht : Tendsto (fun k => rms (fun x => partialExp k (f x))) atTop
      (𝓝 (rms (fun x => Complex.exp (f x) - 1))) := by
    unfold rms
    exact (tendsto_finsetSum _ (fun i _ => (partial_tendsto (f i)).norm.pow 2)).sqrt.div_const _
  exact le_of_tendsto ht (Eventually.of_forall (partial_rms f h))

open Lean in
run_cmd do
  for nm in #[``partial_tendsto,``two_norm,``partial_rms,``exp_rms] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end

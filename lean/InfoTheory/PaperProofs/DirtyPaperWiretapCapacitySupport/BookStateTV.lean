import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BookPosteriorKernel
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.WiretapKernelTV
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.WiretapMessageTV
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.SoftCoveringMeasure

/-! Exact ideal-to-intermediate TV for a fixed Gaussian book. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

variable {M J : Type*} [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype J] [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J] {n : ℕ}

private abbrev V (n : ℕ) := Fin n → ℝ

/-- Bin-averaged Gaussian state law conditional on the message. -/
def bookStateCoverKernel (ν : Measure J) (a b ρ c : ℝ)
    (w : M × J → V n) : Kernel M (V n) where
  toFun m := (books (normalSD b) n).withDensity
    (likelihoodMarginal ν (gaussianBookLikelihood a b ρ c (fun j => w (m,j))))
  measurable' := measurable_of_countable _

theorem bookStateCover_markov (ν : Measure J) [IsProbabilityMeasure ν]
    (hν : ∀ j, ν {j} = (Fintype.card J : ℝ≥0∞)⁻¹)
    {a b ρ c : ℝ} (hb : 0 < b) (hc : 0 < c) (w : M × J → V n) :
    IsMarkovKernel (bookStateCoverKernel ν a b ρ c w) :=
  ⟨fun m => (gaussianBook_posterior ν hν (a := a) (ρ := ρ) hb hc (fun j => w (m,j))).1⟩

/-- The covered state marginal is the same uniform likelihood mixture
appearing in the soft-covering bound. -/
theorem bookStateCover_eq_coveredOutput {m : ℕ} (hm : 0 < m)
    (ν : Measure (Fin m)) (hν : ∀ j, ν {j} = (m : ℝ≥0∞)⁻¹)
    (a b ρ c : ℝ) (w : M × Fin m → V n) (j : M) :
    bookStateCoverKernel ν a b ρ c w j =
      coveredOutput (books (normalSD b) n)
        (fun p => Real.exp (blockLog (gaussianIota a b ρ c) p)) (fun i => w (j,i)) := by
  change (books (normalSD b) n).withDensity
      (likelihoodMarginal ν (gaussianBookLikelihood a b ρ c (fun i => w (j,i)))) =
    (books (normalSD b) n).withDensity (fun g => ENNReal.ofReal
      (sampleMean (fun x => Real.exp (blockLog (gaussianIota a b ρ c) (g,x))) (fun i => w (j,i))))
  congr 1
  funext g
  unfold likelihoodMarginal gaussianBookLikelihood sampleMean
  rw [lintegral_fintype]
  simp_rw [hν, mul_comm _ ((m:ℝ≥0∞)⁻¹), ← Finset.mul_sum]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hm)]
  simp

/-- Averaging the state marginal TV discrepancies gives the full
ideal-to-intermediate TV before clipping and receiver observation. -/
theorem bookState_tv (U : Measure M) [IsProbabilityMeasure U]
    (ν : Measure J) [IsProbabilityMeasure ν]
    (hν : ∀ j, ν {j} = (Fintype.card J : ℝ≥0∞)⁻¹)
    {a b ρ c : ℝ} (hb : 0 < b) (hc : 0 < c) (w : M × J → V n) :
    let G := books (normalSD b) n
    let cover := bookStateCoverKernel ν a b ρ c w
    let post := (bookPosteriorKernel (M := M) (n := n) ν a b ρ c).comap
      (fun z : M × V n => (w,z)) (by fun_prop)
    tvDist ((U ⊗ₘ cover) ⊗ₘ post) ((U.prod G) ⊗ₘ post) =
      ∑ m, (U {m}).toReal * tvDist (cover m) G := by
  intro G cover post
  haveI : IsMarkovKernel cover := bookStateCover_markov ν hν hb hc w
  haveI : IsMarkovKernel (bookPosteriorKernel (M := M) (n := n) ν a b ρ c) :=
    bookPosteriorKernel_markov ν hν a b ρ c
  haveI : IsMarkovKernel post := inferInstanceAs (IsMarkovKernel
    ((bookPosteriorKernel (M := M) (n := n) ν a b ρ c).comap
      (fun z : M × V n => (w,z)) (by fun_prop)))
  rw [tvDist_common_conditional_kernel _ _ post, ← Measure.compProd_const]
  simp only [tvDist_same_message, Kernel.const_apply]

open Lean in
run_cmd do
  for decl in #[``bookStateCoverKernel, ``bookStateCover_markov, ``bookStateCover_eq_coveredOutput, ``bookState_tv] do
    let ax ← Lean.collectAxioms decl
    let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

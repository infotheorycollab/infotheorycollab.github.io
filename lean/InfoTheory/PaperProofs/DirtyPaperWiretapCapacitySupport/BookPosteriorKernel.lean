import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianLikelihoodPosterior
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.PosteriorSeed

/-! The Gaussian posterior is jointly measurable in the whole random book. -/

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

variable {M J : Type*} [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype J] [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J] {n : ℕ}

abbrev BookState (M J : Type*) (n : ℕ) := (M × J → Fin n → ℝ) × M × (Fin n → ℝ)

private def bookRatio (a b ρ c : ℝ) (z : BookState M J n) (j : J) : ℝ≥0∞ :=
  gaussianBookLikelihood a b ρ c (fun i => z.1 (z.2.1,i)) z.2.2 j

private theorem measurable_bookRatio (a b ρ c : ℝ) :
    Measurable (uncurry (bookRatio (M := M) (J := J) (n := n) a b ρ c)) := by
  apply measurable_from_prod_countable_left
  intro j
  let eval := fun p : BookState M J n => (p.1,p.2.1)
  have hEval : Measurable eval := by unfold eval; fun_prop
  have hWord : Measurable (fun p : (M × J → Fin n → ℝ) × M => p.1 (p.2,j)) := by
    apply measurable_from_prod_countable_left
    intro m
    exact measurable_pi_apply (m,j)
  have h : Measurable (blockLog (n := n) (gaussianIota a b ρ c)) := by
    unfold blockLog gaussianIota
    fun_prop
  exact h.exp.ennreal_ofReal.comp ((measurable_snd.comp measurable_snd).prodMk (hWord.comp hEval))

/-- The actual normalized posterior, with the whole random codebook as an
input so its seed representation is also measurable in that book. -/
def bookPosteriorKernel (ν : Measure J) [IsProbabilityMeasure ν] (a b ρ c : ℝ) :
    Kernel (BookState M J n) J :=
  likelihoodPosterior ν (bookRatio a b ρ c)

theorem bookPosteriorKernel_markov (ν : Measure J) [IsProbabilityMeasure ν]
    (hν : ∀ j, ν {j} = (Fintype.card J : ℝ≥0∞)⁻¹) (a b ρ c : ℝ) :
    IsMarkovKernel (bookPosteriorKernel (M := M) (n := n) ν a b ρ c) := by
  apply likelihoodPosterior_markov ν (measurable_bookRatio a b ρ c)
  · intro z
    let j : J := Classical.choice inferInstance
    have hp : 0 < bookRatio a b ρ c z j := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    have hmass : 0 < ν {j} := by
      rw [hν]
      exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
    rw [likelihoodMarginal, lintegral_fintype]
    exact ((ENNReal.mul_pos hp.ne' hmass.ne').trans_le
      (Finset.single_le_sum (f := fun i => bookRatio a b ρ c z i * ν {i})
        (fun _ _ => zero_le) (Finset.mem_univ j))).ne'
  · intro z
    rw [likelihoodMarginal, lintegral_fintype]
    exact ENNReal.sum_ne_top.mpr fun j _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

private theorem measurable_normalized_density {G : Type*} [MeasurableSpace G]
    (ν : Measure J) [IsProbabilityMeasure ν] {f : G → J → ℝ≥0∞}
    (hf : Measurable (uncurry f)) :
    Measurable (uncurry fun g j => (likelihoodMarginal ν f g)⁻¹ * f g j) :=
  ((hf.lintegral_prod_right).comp measurable_fst).inv.mul hf

/-- Fixing the random book and message recovers the posterior for that
deterministic Gaussian bin. -/
theorem bookPosteriorKernel_apply (ν : Measure J) [IsProbabilityMeasure ν]
    (a b ρ c : ℝ) (z : BookState M J n) :
    bookPosteriorKernel ν a b ρ c z =
      likelihoodPosterior ν (gaussianBookLikelihood a b ρ c (fun j => z.1 (z.2.1,j))) z.2.2 := by
  let L := gaussianBookLikelihood a b ρ c (fun j => z.1 (z.2.1,j))
  have hL : Measurable (uncurry L) := by
    apply measurable_from_prod_countable_left
    intro j
    unfold L gaussianBookLikelihood blockLog gaussianIota
    fun_prop
  unfold bookPosteriorKernel likelihoodPosterior
  rw [Kernel.withDensity_apply _ (measurable_normalized_density ν (measurable_bookRatio (M := M) (n := n) a b ρ c)),
    Kernel.withDensity_apply _ (measurable_normalized_density ν hL), Kernel.const_apply, Kernel.const_apply]
  rfl

open Lean in
run_cmd do
  for decl in #[``bookPosteriorKernel, ``bookPosteriorKernel_markov, ``bookPosteriorKernel_apply] do
    let ax ← Lean.collectAxioms decl
    let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

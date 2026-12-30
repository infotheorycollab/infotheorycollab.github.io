import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianLikelihoodRows
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.LikelihoodPosterior
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.WiretapIdealPacking

/-! The posterior encoder for a fixed finite Gaussian bin. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

variable {J : Type*} [Fintype J] [Nonempty J] [MeasurableSpace J]
  [MeasurableSingletonClass J] {n : ℕ}

/-- Likelihood ratios relative to the Gaussian output reference law,
in the output-first coordinates of the posterior kernel. -/
noncomputable def gaussianBookLikelihood (a b ρ c : ℝ) (w : J → Fin n → ℝ)
    (g : Fin n → ℝ) (j : J) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (blockLog (gaussianIota a b ρ c) (g,w j)))

/-- The ideal Gaussian bin has a probability output marginal and a Markov
posterior. The posterior weights use the same output reference for each bin. -/
theorem gaussianBook_posterior (ν : Measure J) [IsProbabilityMeasure ν]
    (hν : ∀ j, ν {j} = (Fintype.card J : ℝ≥0∞)⁻¹)
    {a b ρ c : ℝ} (hb : 0 < b) (hc : 0 < c) (w : J → Fin n → ℝ) :
    let μ := books (normalSD b) n
    let L := gaussianBookLikelihood a b ρ c w
    IsProbabilityMeasure (μ.withDensity (likelihoodMarginal ν L)) ∧
    IsMarkovKernel (likelihoodPosterior ν L) ∧
    (μ.prod ν).withDensity (Function.uncurry L) =
      μ.withDensity (likelihoodMarginal ν L) ⊗ₘ likelihoodPosterior ν L ∧
    ∀ g j, likelihoodPosterior ν L g {j} = L g j / ∑ i, L g i := by
  intro μ L
  have hL : Measurable (Function.uncurry L) := by
    apply measurable_from_prod_countable_left
    intro j
    unfold L gaussianBookLikelihood blockLog gaussianIota
    fun_prop
  have hnorm (j : J) : (∫⁻ g, L g j ∂μ) = 1 := by
    have h := congrArg (fun P : Measure (Fin n → ℝ) => P Set.univ)
      (gaussian_block_likelihood (a := a) (ρ := ρ) hb hc (w j))
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      measure_univ, μ, L, gaussianBookLikelihood] using h
  have hrows (g : Fin n → ℝ) (j : J) : L g j ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfin (g : Fin n → ℝ) : likelihoodMarginal ν L g ≠ ⊤ := by
    rw [likelihoodMarginal, lintegral_fintype]
    exact ENNReal.sum_ne_top.mpr fun j _ => ENNReal.mul_ne_top (hrows g j) (measure_ne_top _ _)
  have hpos (g : Fin n → ℝ) : likelihoodMarginal ν L g ≠ 0 := by
    classical
    let j : J := Classical.choice inferInstance
    have hp : 0 < L g j := ENNReal.ofReal_pos.mpr (exp_pos _)
    have hmass : 0 < ν {j} := by
      rw [hν]
      exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
    rw [likelihoodMarginal, lintegral_fintype]
    exact ((ENNReal.mul_pos hp.ne' hmass.ne').trans_le
      (Finset.single_le_sum (f := fun i : J => L g i * ν {i})
        (fun _ _ => zero_le) (Finset.mem_univ j))).ne'
  exact ⟨likelihoodMarginal_probability μ ν hL hnorm, likelihoodPosterior_markov ν hL hpos hfin,
    likelihoodPosterior_factor μ ν hL hpos hfin, fun g j =>
      likelihoodPosterior_uniform_singleton ν hν hL g j (hpos g) (hfin g) (hrows g)⟩

/-- The fixed Gaussian bin posterior is exactly the ratio of the physical
conditional density of the chosen entry to the sum of those densities. -/
theorem gaussianBook_posterior_pdf (ν : Measure J) [IsProbabilityMeasure ν]
    (hν : ∀ j, ν {j} = (Fintype.card J : ℝ≥0∞)⁻¹)
    {a b ρ c : ℝ} (hb : 0 < b) (hc : 0 < c) (w : J → Fin n → ℝ)
    (g : Fin n → ℝ) (j : J) :
    let density := fun l => ENNReal.ofReal
      (∏ k, gaussianPDFReal (b*(ρ*(w l k/a))) ((b*c)^2).toNNReal (g k))
    likelihoodPosterior ν (gaussianBookLikelihood a b ρ c w) g {j} =
      density j / ∑ l, density l := by
  intro density
  let m := ∏ k, gaussianPDFReal 0 (b^2).toNNReal (g k)
  have hm : 0 < m := Finset.prod_pos fun k _ =>
    gaussianPDFReal_pos _ _ _ (by positivity)
  let L := gaussianBookLikelihood a b ρ c w
  have h (l : J) : ENNReal.ofReal m * L g l = density l := by
    unfold L gaussianBookLikelihood density m
    rw [← ENNReal.ofReal_mul hm.le, gaussianPacking_density hb hc]
  rw [(gaussianBook_posterior ν hν hb hc w).2.2.2 g j]
  change L g j / (∑ l, L g l) = _
  rw [← ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top,
    Finset.mul_sum]
  simp_rw [h]

open Lean in
run_cmd do
  for result in #[``gaussianBook_posterior, ``gaussianBook_posterior_pdf] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

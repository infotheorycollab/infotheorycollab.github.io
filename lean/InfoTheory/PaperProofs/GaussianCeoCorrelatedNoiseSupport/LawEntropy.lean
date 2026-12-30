import InfoTheory.Bridge.CoverThomas
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Finite laws of measurable maps and entropy bookkeeping

`lawOf P F hF` is the distribution of a finite-valued map `F` on a probability space.  We record:
the law of a composition is the pushforward law, marginals, subadditivity
`H(X, Y) ≤ H(X) + H(Y)`, invariance under bijections, and
`∫ g ∘ F dP = ∑ₓ P(F = x) g x`.
-/

open MeasureTheory

namespace InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {γ δ : Type*} [Fintype γ] [Fintype δ]

/-- Distribution of a finite-valued map with measurable fibres. -/
def lawOf (P : Measure Ω) [IsProbabilityMeasure P] (F : Ω → γ)
    (hF : ∀ x, MeasurableSet (F ⁻¹' {x})) : ProbDist γ where
  pmf x := P.real (F ⁻¹' {x})
  nonneg x := measureReal_nonneg
  sum_one := by
    classical
    have hdisj : Pairwise (Function.onFun Disjoint fun x : γ => F ⁻¹' {x}) := by
      intro x y hxy
      exact Disjoint.preimage F (Set.disjoint_singleton.mpr hxy)
    have : ∑ x, P.real (F ⁻¹' {x}) = P.real (⋃ x, F ⁻¹' {x}) := by
      rw [measureReal_def, measure_iUnion hdisj hF, tsum_fintype,
        ENNReal.toReal_sum (fun x _ => measure_ne_top _ _)]
      rfl
    rw [this, ← Set.preimage_iUnion, Set.iUnion_of_singleton, Set.preimage_univ, probReal_univ]

lemma shannonEntropy_congr {P Q : ProbDist γ} (h : ∀ x, P.pmf x = Q.pmf x) :
    shannonEntropy P = shannonEntropy Q := by
  unfold shannonEntropy; simp_rw [h]

lemma measurableSet_preimage_comp (F : Ω → γ) (hF : ∀ x, MeasurableSet (F ⁻¹' {x}))
    (f : γ → δ) : ∀ y, MeasurableSet ((f ∘ F) ⁻¹' {y}) := by
  classical
  intro y
  have : (f ∘ F) ⁻¹' {y} = ⋃ x ∈ (Finset.univ.filter fun x => f x = y), F ⁻¹' {x} := by
    ext ω; simp
  rw [this]
  exact Finset.measurableSet_biUnion _ fun x _ => hF x

lemma lawOf_comp_pmf [DecidableEq δ] (P : Measure Ω) [IsProbabilityMeasure P] (F : Ω → γ)
    (hF : ∀ x, MeasurableSet (F ⁻¹' {x})) (f : γ → δ) (y : δ) :
    (lawOf P (f ∘ F) (measurableSet_preimage_comp F hF f)).pmf y =
      ∑ x, if f x = y then (lawOf P F hF).pmf x else 0 := by
  simp only [lawOf]
  have : (f ∘ F) ⁻¹' {y} = ⋃ x ∈ (Finset.univ.filter fun x => f x = y), F ⁻¹' {x} := by
    ext ω; simp
  rw [this, measureReal_biUnion_finset]
  · rw [Finset.sum_filter]
  · intro x _ x' _ hxx'
    exact Disjoint.preimage F (Set.disjoint_singleton.mpr hxx')
  · exact fun x _ => hF x

/-- Entropy is invariant under a bijection of the values. -/
lemma shannonEntropy_lawOf_equiv (P : Measure Ω) [IsProbabilityMeasure P] (F : Ω → γ)
    (hF : ∀ x, MeasurableSet (F ⁻¹' {x})) (e : γ ≃ δ) :
    shannonEntropy (lawOf P (e ∘ F) (measurableSet_preimage_comp F hF e)) =
      shannonEntropy (lawOf P F hF) := by
  classical
  rw [← InfoTheory.Bridge.shannonEntropy_map_equiv e (lawOf P F hF)]
  apply shannonEntropy_congr
  intro y
  rw [lawOf_comp_pmf P F hF]
  first
    | rfl
    | (simp only [ProbDist.map]; exact Finset.sum_congr rfl fun x _ => by congr 1)

/-- Subadditivity `H(F₁, F₂) ≤ H(F₁) + H(F₂)`. -/
lemma shannonEntropy_lawOf_pair_le (P : Measure Ω) [IsProbabilityMeasure P] (F : Ω → γ × δ)
    (hF : ∀ x, MeasurableSet (F ⁻¹' {x})) :
    shannonEntropy (lawOf P F hF) ≤
      shannonEntropy (lawOf P (Prod.fst ∘ F) (measurableSet_preimage_comp F hF Prod.fst)) +
      shannonEntropy (lawOf P (Prod.snd ∘ F) (measurableSet_preimage_comp F hF Prod.snd)) := by
  classical
  have hmi := InfoTheory.Bridge.mutualInfo_nonneg (lawOf P F hF)
  unfold mutualInfo at hmi
  have h1 : shannonEntropy (lawOf P F hF).fst =
      shannonEntropy (lawOf P (Prod.fst ∘ F) (measurableSet_preimage_comp F hF Prod.fst)) := by
    apply shannonEntropy_congr; intro a
    rw [lawOf_comp_pmf P F hF]
    simp only [ProbDist.fst, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have h2 : shannonEntropy (lawOf P F hF).snd =
      shannonEntropy (lawOf P (Prod.snd ∘ F) (measurableSet_preimage_comp F hF Prod.snd)) := by
    apply shannonEntropy_congr; intro b
    rw [lawOf_comp_pmf P F hF]
    simp only [ProbDist.snd, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb; simp [hb]
    · simp
  linarith

/-- `∫ g(F ω) dP = ∑ₓ P(F = x) g(x)`. -/
lemma integral_comp_lawOf (P : Measure Ω) [IsProbabilityMeasure P] (F : Ω → γ)
    (hF : ∀ x, MeasurableSet (F ⁻¹' {x})) (g : γ → ℝ) :
    ∫ ω, g (F ω) ∂P = ∑ x, (lawOf P F hF).pmf x * g x := by
  classical
  have e : (fun ω => g (F ω)) = fun ω => ∑ x, (F ⁻¹' {x}).indicator (fun _ => g x) ω := by
    funext ω
    rw [Finset.sum_eq_single (F ω)]
    · simp
    · intro x _ hx
      rw [Set.indicator_of_notMem]
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact fun h => hx h.symm
    · simp
  rw [e, integral_finsetSum]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_indicator_const _ (hF x), smul_eq_mul]
    rfl
  · intro x _
    exact (integrable_const (g x)).indicator (hF x)

end

end InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise

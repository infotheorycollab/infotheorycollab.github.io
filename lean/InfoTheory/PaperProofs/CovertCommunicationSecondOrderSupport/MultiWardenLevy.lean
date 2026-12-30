import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiWardenGaussian
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Theorem 1, Step 3. Lévy convergence for the conditional warden laws
on the actual centered subspace. Uniformity uses weak neighborhoods. -/

open InfoTheory Finset Real Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {Z I : Type*} [Fintype Z] {n : ℕ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]

/-- The pushforward of the finite law under the centered statistic, with
values in H. The subspace proof leaves the statistic unchanged. -/
def multiWardenCenteredLaw (P : ProbDist Z) (G : Z → E) (H : Submodule ℝ E)
    (hG : ∀ z, G z ∈ H) : ProbabilityMeasure H :=
  letI : MeasurableSpace Z := ⊤
  let F : Z → H := fun z => ⟨G z - ∑ a, P.pmf a • G a,
    H.sub_mem (hG z) (H.sum_mem fun a _ => H.smul_mem _ (hG a))⟩
  ProbabilityMeasure.map (show ProbabilityMeasure Z from ⟨InfoTheory.Bridge.toMeasure P,inferInstance⟩) F

theorem multiWardenCenteredLaw_char [BorelSpace E] (P : ProbDist Z) (G : Z → E)
    (H : Submodule ℝ E) (hG : ∀ z, G z ∈ H) (t : H) :
    charFun (multiWardenCenteredLaw P G H hG : Measure H) t = multiWardenChar P G (t : E) := by
  let : MeasurableSpace Z := ⊤
  let : MeasurableSingletonClass Z := ⟨fun _ => trivial⟩
  let F : Z → H := fun z => ⟨G z - ∑ a, P.pmf a • G a,
    H.sub_mem (hG z) (H.sum_mem fun a _ => H.smul_mem _ (hG a))⟩
  change charFun ((InfoTheory.Bridge.toMeasure P).map F) t = _
  rw [charFun_apply,integral_map (measurable_of_finite F).aemeasurable (by fun_prop),
    integral_fintype Integrable.of_finite]
  refine sum_congr rfl fun z _ => ?_
  have hr : (InfoTheory.Bridge.toMeasure P).real {z} = P.pmf z := by
    simp [Measure.real, InfoTheory.Bridge.toMeasure_singleton, ENNReal.toReal_ofReal (P.nonneg z)]
  rw [hr,Complex.real_smul,real_inner_comm] <;> rfl

def multiWardenGaussianLaw (H : Submodule ℝ (EuclideanSpace ℝ Z)) : ProbabilityMeasure H :=
  ⟨stdGaussian H,inferInstance⟩

variable [DecidableEq Z]

def multiWardenConditionalLaw (P : Option I → ProbDist Z)
    (H : Submodule ℝ (EuclideanSpace ℝ Z)) (hG : ∀ z, multiWardenEval (P none) z ∈ H)
    (x : Fin n → Option I) : ProbabilityMeasure H :=
  multiWardenCenteredLaw (trueWordLaw (P ∘ x)) (multiWardenScore (multiWardenEval (P none)))
    H (fun y => H.smul_mem (√(n:ℝ))⁻¹ (H.sum_mem fun i _ => hG (y i)))

variable [Fintype I]

/-- Any sequence of words with eventually at most K√n active coordinates
has the standard Gaussian limit on H after subtracting the conditional mean. -/
theorem multiWarden_weak (P : Option I → ProbDist Z)
    (H : Submodule ℝ (EuclideanSpace ℝ Z)) (hG : ∀ z, multiWardenEval (P none) z ∈ H)
    (hI : ∀ t : H, multiWardenCov (P none) (multiWardenEval (P none)) t t = ‖t‖^2)
    (K : ℝ) (x : ∀ n : ℕ, Fin n → Option I)
    (hx : ∀ᶠ n in atTop, ((univ.filter fun j => (x n j).isSome).card:ℝ) ≤ K * √(n:ℝ)) :
    Tendsto (fun n => multiWardenConditionalLaw P H hG (x n)) atTop
      (𝓝 (multiWardenGaussianLaw H)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  change Tendsto _ atTop (𝓝 (charFun (stdGaussian H) t))
  have he : charFun (stdGaussian H) t =
      Complex.exp ((-(‖t‖^2/2) : ℝ) : ℂ) := by
    rw [charFun_stdGaussian]
    push_cast
    rw [neg_div]
  rw [he,Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hx,multiWarden_char_uniform P (t : EuclideanSpace ℝ Z) K hε] with n hn h
  have hb := h (x n) hn
  rw [hI t] at hb
  rw [dist_eq_norm]
  have hc : charFun (multiWardenConditionalLaw P H hG (x n) : Measure H) t =
      multiWardenChar (trueWordLaw (P ∘ x n)) (multiWardenScore (multiWardenEval (P none)))
        (t : EuclideanSpace ℝ Z) :=
    multiWardenCenteredLaw_char (trueWordLaw (P ∘ x n)) (multiWardenScore (multiWardenEval (P none)))
      H (fun y => H.smul_mem (√(n:ℝ))⁻¹ (H.sum_mem fun i _ => hG (y i))) t
  rw [hc]
  exact hb

/-- Uniformity in the weak topology. For each weak neighborhood U, the
same blocklength threshold works for every word with w ≤ K√n. -/
theorem multiWarden_weak_uniform (P : Option I → ProbDist Z)
    (H : Submodule ℝ (EuclideanSpace ℝ Z)) (hG : ∀ z, multiWardenEval (P none) z ∈ H)
    (hI : ∀ t : H, multiWardenCov (P none) (multiWardenEval (P none)) t t = ‖t‖^2)
    (K : ℝ) (hK : 0 ≤ K) {U : Set (ProbabilityMeasure H)}
    (hU : U ∈ 𝓝 (multiWardenGaussianLaw H)) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → Option I,
      ((univ.filter fun j => (x j).isSome).card:ℝ) ≤ K * √(n:ℝ) →
      multiWardenConditionalLaw P H hG x ∈ U := by
  classical
  let A := fun (n : ℕ) (x : Fin n → Option I) =>
    ((univ.filter fun j => (x j).isSome).card:ℝ) ≤ K * √(n:ℝ)
  let B := fun (n : ℕ) (x : Fin n → Option I) => multiWardenConditionalLaw P H hG x ∈ U
  have hs (n : ℕ) : ∃ x, A n x ∧ (B n x → ∀ y, A n y → B n y) := by
    by_cases h : ∀ y, A n y → B n y
    · refine ⟨fun _ => none,?_,fun _ => h⟩
      simp [A,mul_nonneg hK (Real.sqrt_nonneg _)]
    push Not at h
    obtain ⟨x,hx,hbad⟩ := h
    exact ⟨x,hx,fun hgood => (hbad hgood).elim⟩
  choose x hx hgood using hs
  have ht := multiWarden_weak P H hG hI K x (Eventually.of_forall hx)
  filter_upwards [ht.eventually (eventually_mem_set.mpr hU)] with n hn
  exact hgood n hn

end

open Lean in
run_cmd do
  for decl in [``multiWardenCenteredLaw_char, ``multiWarden_weak, ``multiWarden_weak_uniform] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

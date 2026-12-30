import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaKernel
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CitedInputs
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Lean.Util.CollectAxioms

/-! Passage from the cited Harris inequality for the continuous-time
transition law to association of its empty-start stationary limit. -/

open MeasureTheory Filter Set unitInterval
open scoped Topology NNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- Positive association of bounded increasing observables on the queue lattice. -/
def alohaCTAssociated {m : ℕ} (μ : ProbabilityMeasure (AlohaCTState m)) : Prop :=
  ∀ f g : AlohaCTState m → ℝ, IsCoordIncreasing f → IsCoordIncreasing g →
    (∃ C, ∀ x, |f x| ≤ C) → (∃ C, ∀ x, |g x| ≤ C) →
    (∫ x, f x ∂(μ : Measure (AlohaCTState m))) * (∫ x, g x ∂(μ : Measure (AlohaCTState m))) ≤
      ∫ x, f x * g x ∂(μ : Measure (AlohaCTState m))

/-- Association of bounded increasing observables is closed under weak
convergence of probability measures on the discrete queue lattice. -/
theorem aloha_ct_association_weak_limit {m : ℕ} {J : Type*} {l : Filter J} [l.NeBot]
    {μt : J → ProbabilityMeasure (AlohaCTState m)} {μ : ProbabilityMeasure (AlohaCTState m)}
    (hlim : Tendsto μt l (𝓝 μ)) (hassoc : ∀ i, alohaCTAssociated (μt i)) :
    alohaCTAssociated μ := by
  intro f g hfi hgi hf hg
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  let F := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete f C (fun x => by simpa only [Real.norm_eq_abs] using hC x)
  let G := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete g D (fun x => by simpa only [Real.norm_eq_abs] using hD x)
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim
  have hF : Tendsto (fun i => ∫ x, f x ∂(μt i : Measure (AlohaCTState m))) l
      (𝓝 (∫ x, f x ∂(μ : Measure (AlohaCTState m)))) := h F
  have hG : Tendsto (fun i => ∫ x, g x ∂(μt i : Measure (AlohaCTState m))) l
      (𝓝 (∫ x, g x ∂(μ : Measure (AlohaCTState m)))) := h G
  have hFG : Tendsto (fun i => ∫ x, f x * g x ∂(μt i : Measure (AlohaCTState m))) l
      (𝓝 (∫ x, f x * g x ∂(μ : Measure (AlohaCTState m)))) := h (F * G)
  exact le_of_tendsto_of_tendsto (hF.mul hG) hFG
    (Eventually.of_forall fun i => hassoc i f g hfi hgi ⟨C, hC⟩ ⟨D, hD⟩)

/-- Continuous-time probability law started at the empty ordinary queues. -/
def alohaCTEmptyLaw {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I) (p : Fin m → I) (t : ℝ≥0) :
    ProbabilityMeasure (AlohaCTState m) :=
  ⟨(alohaCTLaw rates p₁ p t 0).toMeasure, inferInstance⟩

/-- Anantharam's countable Harris inequality (Lemma 4 of the 1991 paper)
gives association of each finite-time law started at zero. Under that
published input, the queue law reached from empty is associated. -/
theorem aloha_ct_stationary_association_of_harris {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I) (p : Fin m → I)
    {π : ProbabilityMeasure (AlohaCTState m)}
    (hHarris : ∀ t, alohaCTAssociated (alohaCTEmptyLaw rates p₁ p t))
    (hstable : Tendsto (alohaCTEmptyLaw rates p₁ p) atTop (𝓝 π)) :
    alohaCTAssociated π :=
  aloha_ct_association_weak_limit hstable hHarris

/-- In particular, the ordinary busy indicators have nonnegative covariance. -/
theorem aloha_ct_associated_busy_pair {m : ℕ} {π : ProbabilityMeasure (AlohaCTState m)}
    (hπ : alohaCTAssociated π) (i j : Fin m) :
    let busy := fun k (q : AlohaCTState m) => if 0 < q k then (1 : ℝ) else 0
    (∫ q, busy i q ∂(π : Measure (AlohaCTState m))) * (∫ q, busy j q ∂(π : Measure (AlohaCTState m))) ≤
      ∫ q, busy i q * busy j q ∂(π : Measure (AlohaCTState m)) := by
  intro busy
  have hmono (k : Fin m) : IsCoordIncreasing (busy k) := by
    intro x y hxy
    by_cases hx : 0 < x k
    · have hy := hx.trans_le (hxy k)
      simp [busy, hx, hy]
    · simp only [busy, if_neg hx]
      split_ifs <;> norm_num
  have hb (k : Fin m) : ∃ C, ∀ x, |busy k x| ≤ C := by
    refine ⟨1, fun x => ?_⟩
    unfold busy
    split_ifs <;> norm_num
  exact hπ (busy i) (busy j) (hmono i) (hmono j) (hb i) (hb j)

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_association_weak_limit, ``aloha_ct_stationary_association_of_harris,
      ``aloha_ct_associated_busy_pair] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

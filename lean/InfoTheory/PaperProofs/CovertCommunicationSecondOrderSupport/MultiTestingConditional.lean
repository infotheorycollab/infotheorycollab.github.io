import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiTestingCover

/-! Uniform approximation of the split test on bounded physical shifts. -/
open InfoTheory InfoTheory.Bridge Real MeasureTheory Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

open scoped InnerProductSpace
variable {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
  (Q : Option I → ProbDist Z) (H : Submodule ℝ (EuclideanSpace ℝ Z))
  (hG : ∀ z, multiWardenEval (Q none) z ∈ H)
  (u : I → H) (hu : ∀ i, multiWardenU (Q none) (Q (some i)) = (u i : EuclideanSpace ℝ Z))
  (hI : ∀ t : H, multiWardenCov (Q none) (multiWardenEval (Q none)) t t = ‖t‖^2)
  (d : I → ℝ) (hgeom : ProjectionGeometry u d)
  (g v : H) (hg : ‖g‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪g,v⟫_ℝ = 0)

def multiTestingScore {n : ℕ} (z : Fin n → Z) : H :=
  ⟨multiWardenScore (multiWardenEval (Q none)) z,
    H.smul_mem (√(n:ℝ))⁻¹ (H.sum_mem fun i _ => hG (z i))⟩

include hu in
theorem multiChance_shift {n : ℕ} (hn : 0 < n) (x : Fin n → Option I)
    (B : Set H) (hB : MeasurableSet B) :
    multiChance (trueWordLaw (Q ∘ x)) ((multiTestingScore Q H hG) ⁻¹' B) =
    ((multiWardenConditionalLaw Q H hG x : Measure H).map (· + multiWardenShift u x)).real B := by
  let : MeasurableSpace (Fin n → Z) := ⊤
  let : MeasurableSingletonClass (Fin n → Z) := ⟨fun _ => trivial⟩
  let P := trueWordLaw (Q ∘ x)
  let G := multiWardenScore (n := n) (multiWardenEval (Q none))
  let F := fun z : Fin n → Z => multiTestingScore Q H hG z - multiWardenShift u x
  have he : (multiWardenConditionalLaw Q H hG x : Measure H) = (toMeasure P).map F := by
    let C := fun z : Fin n → Z => (⟨G z - ∑ a, P.pmf a • G a,
      H.sub_mem (multiTestingScore Q H hG z).property
        (H.sum_mem fun a _ => H.smul_mem _ (multiTestingScore Q H hG a).property)⟩ : H)
    change (toMeasure P).map C = _
    have hf : C = F := by
      funext z
      apply Subtype.ext
      exact congrArg (G z - ·) (multiWardenShift_mean Q H u hu hn x)
    rw [hf]
  rw [he, Measure.map_map (by fun_prop) (measurable_of_finite F),
    ← integral_indicator_one hB,integral_map (f := B.indicator (1 : H → ℝ)) (measurable_of_finite _).aemeasurable
      ((measurable_const.indicator hB).aestronglyMeasurable),integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hr : (toMeasure P).real {z} = P.pmf z := by
    simp [Measure.real, toMeasure_singleton, ENNReal.toReal_ofReal (P.nonneg z)]
  rw [hr]
  simp only [Function.comp_apply,F,sub_add_cancel]
  simp only [Set.indicator,Set.mem_preimage,
    Pi.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
  <;> rfl

include hu hI hgeom hg hv ho in
theorem multiAccept_uniform {l h : ℝ} (hl : l < h) {K : ℝ} (hK : 0 ≤ K)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → Option I, ‖multiWardenShift u x‖ ≤ K →
      let y := multiWardenShift u x
      |multiChance (trueWordLaw (Q ∘ x)) ((multiTestingScore Q H hG) ⁻¹' multiAccept g v l h) -
        multiSplit l h ⟪g,y⟫_ℝ (multiStrip ⟪v,y⟫_ℝ)| < ε := by
  classical
  by_contra hc
  rw [eventually_atTop] at hc
  push Not at hc
  choose n hn x hx hbad using hc
  have ht : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  let a := fun j => multiWardenShift u (x j)
  have hmem (j) : a j ∈ Metric.closedBall (0:H) K := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hx j
  obtain ⟨y,_,φ,hφ,hy⟩ := (isCompact_closedBall (0:H) K).tendsto_subseq hmem
  have hnφ := ht.comp hφ.tendsto_atTop
  have hμ : Tendsto (fun j => multiWardenConditionalLaw Q H hG (x (φ j)))
      atTop (𝓝 (multiWardenGaussianLaw H)) := by
    intro U hU
    change ∀ᶠ j in atTop, multiWardenConditionalLaw Q H hG (x (φ j)) ∈ U
    filter_upwards [hnφ.eventually (multiWarden_weak_ball Q H hG hI u d hgeom hu K hK hU)] with j hj
    exact (hj (x (φ j)) (hx (φ j))).2
  have hlim := multiAccept_limit g v hg hv ho hl hμ hy
  have hcont : Continuous (fun z : H => multiSplit l h ⟪g,z⟫_ℝ (multiStrip ⟪v,z⟫_ℝ)) := by
    have hΦ : Continuous stdNormalCDF := continuous_iff_continuousAt.mpr
      fun z => (multiTesting_cdf_deriv z).continuousAt
    unfold multiSplit multiStrip
    fun_prop
  have hsub := (hlim.sub (hcont.continuousAt.tendsto.comp hy)).abs
  rw [sub_self, abs_zero] at hsub
  obtain ⟨j,hj,hj'⟩ := ((hsub.eventually (gt_mem_nhds he)).and
    (hnφ.eventually (eventually_gt_atTop 0))).exists
  apply hbad (φ j)
  rw [multiChance_shift Q H hG u hu hj' _ _ (multiAccept_measurable _ _ _ _)]
  exact hj

end
open Lean in
run_cmd do
  for decl in [``multiChance_shift,
      ``multiAccept_uniform] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder


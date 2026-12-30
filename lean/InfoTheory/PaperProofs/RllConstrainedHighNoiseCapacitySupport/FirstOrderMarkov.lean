import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderPast

/-! The actual stationary law on integer paths has the specified
transition law and is Markov of every positive order. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Filter InfoTheory.Bridge
noncomputable section

abbrev fullPathMeasure := Measure Paths

variable {Q : FirstOrder} {μ : ProbabilityMeasure Paths}

lemma first_order_conditional (hμ : Realizes Q.source μ) (a : ℤ) (b : Bool)
    {m : MeasurableSpace Paths} (hm : recentSigma a 1 ≤ m) (hu : m ≤ historySigma a) :
    (fun x => Q.row (x a) b) =ᵐ[(μ : fullPathMeasure)]
      (μ : fullPathMeasure)[nextEvent a b | m] := by
  let g := fun x : Paths => Q.row (x a) b
  have h0 : Measurable[recentSigma a 1] g := by
    intro D _
    refine ⟨(fun w : Words 1 => Q.row (w 0) b) ⁻¹' D, Set.toFinite _ |>.measurableSet,?_⟩
    ext x
    simp [g]
  have h1 : StronglyMeasurable[m] g := h0.stronglyMeasurable.mono hm
  have h2 : Integrable g (μ : fullPathMeasure) := by
    refine Integrable.of_bound ((h1.mono (hu.trans (history_le a))).aestronglyMeasurable) 1 ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (Q.row_nonneg _ _)]
    exact (Finset.single_le_sum (f := Q.row (x a)) (fun c _ => Q.row_nonneg _ c)
      (Finset.mem_univ b)).trans_eq (Q.row_sum _)
  have hn : Integrable (nextEvent a b) (μ : fullPathMeasure) := by
    have he : nextEvent a b = {x : Paths | x (a+1) = b}.indicator (fun _ => (1:ℝ)) := by
      funext x
      simp [nextEvent, Set.indicator]
    rw [he]
    exact (integrable_const _).indicator ((measurable_pi_apply _) (measurableSet_singleton _))
  refine ae_eq_condExp_of_forall_setIntegral_eq (hu.trans (history_le a)) hn
    (fun _ _ _ => h2.integrableOn) (fun s hs _ => ?_) h1.aestronglyMeasurable
  exact finite_history_integral a h2 hn (first_order_recent hμ a b) s (hu _ hs)

theorem FirstOrder.markov (hμ : Realizes Q.source μ) {m : ℕ} (hm : 1 ≤ m) :
    MarkovOrder μ m := by
  intro a b
  exact (first_order_conditional hμ a b (recent_le_history a 1) le_rfl).symm.trans
    (first_order_conditional hμ a b (recent_mono a hm) (recent_le_history a m))

theorem FirstOrder.integer_source (Q : FirstOrder) :
    ∃ μ : ProbabilityMeasure Paths, ShiftStationary μ ∧ LegalPaths μ ∧
      (∀ m : ℕ, 1 ≤ m → MarkovOrder μ m) ∧
      windowLaw μ = Q.law ∧
      ∀ a : ℤ, ∀ b : Bool, (fun x => Q.row (x a) b) =ᵐ[(μ : fullPathMeasure)]
        (μ : fullPathMeasure)[nextEvent a b | historySigma a] := by
  obtain ⟨μ,hμ⟩ := stationary_realization Q.source
  refine ⟨μ,fun a n => (hμ a n).trans (hμ 0 n).symm,
    realized_legal Q.source Q.legal μ hμ,fun _ hm => FirstOrder.markov hμ hm,?_,
    fun a b => first_order_conditional hμ a b (recent_le_history a 1) le_rfl⟩
  funext n
  exact (toMeasure_eq_iff _ _).mp ((windowLaw_measure μ n).trans (hμ 0 n))

theorem FirstOrder.rate_mem (Q : FirstOrder) {B : Type} [Fintype B]
    (W : DMC Bool B) {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hr : RateLimit W Q.source R) :
    R ∈ markovRates W m := by
  obtain ⟨μ,hs,hl,hord,he,_⟩ := Q.integer_source
  refine ⟨μ,hs,hl,hord m hm,?_⟩
  rw [he]
  exact hr

end
run_cmd do
  for result in #[``first_order_conditional, ``FirstOrder.markov, ``FirstOrder.integer_source, ``FirstOrder.rate_mem] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity

import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.SuffixPrediction
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.MarkerPrediction
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalBias

/-! Markov order of the two-sided renewal source and membership in
the actual finite-memory rate region. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Filter InfoTheory.Bridge Finset
noncomputable section

variable {X : Type} [Fintype X] {H : HiddenBinary X} {m : ℕ}
  {μ : ProbabilityMeasure Paths} {b : Bool} {p : Words (m+1) → ℝ}

lemma HiddenBinary.predict_conditional (hμ : Realizes H.source μ)
    (h : ∀ w, H.Predicts w b (p w)) (a : ℤ)
    {A : MeasurableSpace Paths} (hm : recentSigma a (m+1) ≤ A) (hu : A ≤ historySigma a) :
    (fun x => p (readWindow (a-m) (m+1) x)) =ᵐ[(μ : fullPathMeasure)]
      (μ : fullPathMeasure)[nextEvent a b | A] := by
  let g := fun x => p (readWindow (a-m) (m+1) x)
  have h0 : Measurable[recentSigma a (m+1)] g := by
    intro D _
    let rev := fun w : Words (m+1) => fun j : Fin (m+1) => w ⟨m-j.val,by omega⟩
    refine ⟨(p ∘ rev) ⁻¹' D, Set.toFinite _ |>.measurableSet,?_⟩
    have he (x : Paths) : rev (fun j => x (a-j.val)) = readWindow (a-m) (m+1) x := by
      funext j
      change x (a-↑(m-j.val:ℕ)) = x (a-m+↑j.val)
      congr 1
      omega
    ext x
    simp only [Function.comp_apply,g,Set.mem_preimage,he]
  have h1 : StronglyMeasurable[A] g := h0.stronglyMeasurable.mono hm
  have h2 : Integrable g (μ : fullPathMeasure) := by
    refine Integrable.of_bound ((h1.mono (hu.trans (history_le a))).aestronglyMeasurable)
      (∑ w, ‖p w‖) ?_
    exact Eventually.of_forall fun x => single_le_sum (f := fun w => ‖p w‖)
      (fun w _ => norm_nonneg _) (mem_univ (readWindow (a-m) (m+1) x))
  have hn : Integrable (nextEvent a b) (μ : fullPathMeasure) := by
    have he : nextEvent a b = {x : Paths | x (a+1) = b}.indicator (fun _ => (1:ℝ)) := by
      funext x
      simp [nextEvent, Set.indicator]
    rw [he]
    exact (integrable_const _).indicator ((measurable_pi_apply _) (measurableSet_singleton _))
  refine ae_eq_condExp_of_forall_setIntegral_eq (hu.trans (history_le a)) hn
    (fun _ _ _ => h2.integrableOn) (fun s hs _ => ?_) h1.aestronglyMeasurable
  exact finite_history_integral a h2 hn (HiddenBinary.predict_recent hμ h a) s (hu _ hs)

theorem Blocks.marked_order {B : Blocks X} {M : ℕ} (hm : B.Marked M)
    (hμ : Realizes B.chain.source μ) (hu : M+3 ≤ m) : MarkovOrder μ m := by
  intro a b
  choose q hq using fun w => Blocks.recent_predicts hm (show M+3 ≤ M+2+1 from le_rfl) w b
  exact (HiddenBinary.predict_conditional hμ hq a (recent_le_history a _) le_rfl).symm.trans
    (HiddenBinary.predict_conditional hμ hq a (recent_mono a hu) (recent_le_history a m))

def renewalSource (n L : ℕ) := (renewalBlocks n L).chain.source

theorem renewal_integer_source (n : ℕ) {L : ℕ} (hL : 3 ≤ L) :
    ∃ μ : ProbabilityMeasure Paths, ShiftStationary μ ∧ LegalPaths μ ∧
      (∀ m : ℕ, (n+2)*L+11 ≤ m → MarkovOrder μ m) ∧
      windowLaw μ = (renewalSource n L).law := by
  obtain ⟨μ,hμ⟩ := stationary_realization (renewalSource n L)
  have hm := renewal_marked n hL
  refine ⟨μ,fun a n => (hμ a n).trans (hμ 0 n).symm,
    realized_legal _ (Blocks.marked_legal hm) μ hμ,
    fun _ hu => Blocks.marked_order hm hμ hu,?_⟩
  funext k
  exact (toMeasure_eq_iff _ _).mp ((windowLaw_measure μ k).trans (hμ 0 k))

theorem renewal_rate_mem {n L : ℕ} (hL : 3 ≤ L) {Y : Type} [Fintype Y]
    (W : DMC Bool Y) (hm : (n+2)*L+11 ≤ m) {R : ℝ} (hr : RateLimit W (renewalSource n L) R) :
    R ∈ markovRates W m := by
  obtain ⟨μ,hs,hl,ho,he⟩ := renewal_integer_source n hL
  refine ⟨μ,hs,hl,ho m hm,?_⟩
  rw [he]
  exact hr

end
run_cmd do
  for result in #[``HiddenBinary.predict_conditional, ``Blocks.marked_order, ``renewal_integer_source, ``renewal_rate_mem] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity

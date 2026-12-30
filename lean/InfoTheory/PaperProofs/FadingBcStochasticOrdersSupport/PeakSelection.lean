import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.DeterministicCode

/-! From arbitrarily small errors at every sufficiently large length to
a sequence on all positive lengths, including the zero-rate endpoint. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {p : ℝ}

private noncomputable def emptyCode (n : ℕ) (r : ℝ × ℝ) :
    FadingBroadcastCode n (fadingMessageCount n r.1) (fadingMessageCount n r.2) where
  encode _ := 0
  decode₁ _ := 0
  decode₂ _ := 0
  measurable_decode₁ := measurable_const
  measurable_decode₂ := measurable_const

private theorem empty_peak (hp : 0 ≤ p) (n : ℕ) (r : ℝ × ℝ) :
    fadingHasPeakCode μ₁ μ₂ p r n ((emptyCode n r).averageError μ₁ μ₂) :=
  fadingDeterministic_peak μ₁ μ₂ _ (fun _ => by
    simpa [emptyCode,fadingWordEnergy] using mul_nonneg (Nat.cast_nonneg n) hp)

theorem fadingPeak_origin (hp : 0 ≤ p) :
    (0,0) ∈ fadingPeakAchievable μ₁ μ₂ p := by
  refine ⟨le_rfl,le_rfl,fun _ => 0,tendsto_const_nhds,fun n => ?_⟩
  have hz (m : ℕ) : fadingMessageCount m 0 = 1 := by simp [fadingMessageCount]
  have he (m : ℕ) : (emptyCode m (0,0)).averageError μ₁ μ₂ = 0 := by
    have hs : Subsingleton (Fin (fadingMessageCount m 0)) := by rw [hz]; infer_instance
    have h (a b : Fin (fadingMessageCount m 0)) : (a ≠ b) ↔ False := iff_false_intro (fun h => h (Subsingleton.elim _ _))
    simp [FadingBroadcastCode.averageError,FadingBroadcastCode.errorAt,emptyCode,h]
  simpa only [he] using empty_peak μ₁ μ₂ hp (n+1) (0,0)

theorem fadingPeak_of_eventually (hp : 0 ≤ p) (r : ℝ × ℝ)
    (h₁ : 0 ≤ r.1) (h₂ : 0 ≤ r.2)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ a : ℝ, 0 ≤ a ∧ a < 4*ε ∧ fadingHasPeakCode μ₁ μ₂ p r n a) :
    r ∈ fadingPeakAchievable μ₁ μ₂ p := by
  let E := fun n => {a : ℝ | 0 ≤ a ∧ fadingHasPeakCode μ₁ μ₂ p r n a}
  have hn (n) : (E n).Nonempty := by
    refine ⟨_, ?_, empty_peak μ₁ μ₂ hp n r⟩
    unfold FadingBroadcastCode.averageError FadingBroadcastCode.errorAt
    positivity
  have hb (n) : BddBelow (E n) := ⟨0,fun _ ha => ha.1⟩
  have hx (n : ℕ) : ∃ a ∈ E (n+1), a < sInf (E (n+1)) + 1 / ((n+1 : ℕ) : ℝ) :=
    exists_lt_of_csInf_lt (hn _) (lt_add_of_pos_right _ (by positivity))
  choose e he ht using hx
  refine ⟨h₁,h₂,e,?_,fun n => (he n).2⟩
  apply tendsto_order.2
  refine ⟨fun l hl => Eventually.of_forall fun n => hl.trans_le (he n).1, fun u hu => ?_⟩
  have hc : Tendsto (fun n : ℕ => 1 / ((n+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1)
  filter_upwards [hc.eventually_lt_const (half_pos hu),
    (tendsto_add_atTop_nat 1).eventually (h (u/8) (by positivity))] with n hδ hcode
  obtain ⟨a,ha,ha',hca⟩ := hcode
  have hmin := csInf_le (hb (n+1)) (show a ∈ E (n+1) from ⟨ha,hca⟩)
  exact (ht n).trans (by linarith)

open Lean in
run_cmd do
  for result in #[``fadingPeak_origin, ``fadingPeak_of_eventually] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders

import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.MixtureLipschitz
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RationalTable

/-! A uniform perturbation estimate for real rows on rational alphabets.
The polynomial approximates the information on both sides of the perturbation. -/

open MeasureTheory ProbabilityTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {I : Type} [Fintype I]

noncomputable def tableInfo (μ : Measure ℂ) (p : I → ℝ) (b : I → Fin 2 → ℚ) : ℝ :=
  (fadingAuxiliaryInformation μ ((fadingTableLaw p (tableSymbol ∘ b)).map (fun y => (y,y)))).toReal

theorem tableInfo_continuity (hImmse : GuoShamaiVerduVectorIMMSE2005) {r : Bool}
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (hμ : CanonicalTableReceiver r μ)
    {p q : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    (hq : ∀ i, 0 ≤ q i) (hq' : ∑ i, q i = 1)
    (b : I → Fin 2 → ℚ) {N : ℕ} (hN : 0 < N) :
    |tableInfo μ p b - tableInfo μ q b| ≤
      4*Fintype.card I/Real.sqrt N + 2*N*(∑ i, |p i-q i|) + 4*Fintype.card I/Real.sqrt N := by
  let σ := μ.map (fun g => ‖g‖^2)
  haveI : IsProbabilityMeasure σ := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hs : ∀ᵐ s ∂σ, 0 ≤ s :=
    (ae_map_iff (by fun_prop) measurableSet_Ici).mpr (.of_forall fun _ => sq_nonneg _)
  let x := tableSymbol ∘ b
  have h₁ := table_coherent_error hImmse μ hμ.integrable hμ.transform hp hp' x hN
  have h₂ := table_coherent_error hImmse μ hμ.integrable hμ.transform hq hq' x hN
  have h₃ := finitePlanePolynomial_lipschitz hp hp' hq hq' (planeParts ∘ x) N σ hs hμ.transform
  rw [abs_sub_comm] at h₂
  unfold tableInfo
  refine (abs_sub_le _ _ _).trans (add_le_add ((abs_sub_le _ _ _).trans (add_le_add h₁ ?_)) h₂)
  rw [sub_sub_sub_cancel_right]
  exact h₃

def tableOrder (m : ℕ) (τ : ℚ) : ℕ := ⌈(4*(m:ℚ)/τ)^2⌉₊ + 1

theorem tableOrder_bound (m : ℕ) {τ : ℚ} (ht : 0 < τ) :
    4*(m:ℝ)/Real.sqrt (tableOrder m τ) ≤ τ := by
  have ht' : 0 < (τ:ℝ) := by exact_mod_cast ht
  have hN : 0 < tableOrder m τ := Nat.succ_pos _
  rw [div_le_iff₀ (by positivity),mul_comm (τ:ℝ),← div_le_iff₀ ht']
  apply Real.le_sqrt_of_sq_le
  have h : (4*(m:ℚ)/τ)^2 ≤ (tableOrder m τ:ℚ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  exact_mod_cast h

open Lean in
run_cmd do
  for decl in [``tableInfo,``tableInfo_continuity,``tableOrder,``tableOrder_bound] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders

import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.PhysicalRates
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GridInformation

/-! Every enumerated polygon lies in one physical finite auxiliary region. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal ProbabilityTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

theorem grid_sound (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : CanonicalTableReceiver false μ₁) (h₂ : CanonicalTableReceiver true μ₂)
    {I : Type} [Fintype I] [DecidableEq I] {M : Finset ℂ} {L : ℝ} (hL : ∀ i : M, ‖(i:ℂ)‖ ≤ L)
    {b : I → Fin 2 → ℚ} (e : I ≃ M) (he : ∀ i, (e i:ℂ) = tableSymbol (b i))
    {k D : ℕ} {P τ : ℚ} (ht : 0 < τ) {w : Fin k → ℚ} {p : Fin k → I → ℚ}
    (hg : (w,p) ∈ tableGrid I (Fin k) D b P)
    {z : ℝ × ℝ} (hz : z ∈ fadingPoly (tablePoly b τ w p)) :
    z ∈ fadingFiniteUnion μ₁ μ₂ P := by
  obtain ⟨⟨hw,hp⟩,hc⟩ := tableGrid_mem.mp hg
  obtain ⟨hw₀,hw₁⟩ := simplexGrid_valid hw
  have hp₀ := fun j => (simplexGrid_valid (hp j)).1
  have hp₁ := fun j => (simplexGrid_valid (hp j)).2
  let a := fun j => (w j:ℝ)
  let q := fun j i => (p j i:ℝ)
  have ha : ∀ j, 0 ≤ a j := fun j => by unfold a; exact_mod_cast hw₀ j
  have hq : ∀ j i, 0 ≤ q j i := fun j i => by unfold q; exact_mod_cast hp₀ j i
  obtain ⟨ρ,R,hρ,hR,hr,hv⟩ := table_realize hImmse hL e he ha
    (by unfold a;exact_mod_cast hw₁) hq (fun j => by unfold q;exact_mod_cast hp₁ j)
  have hi : Integrable (fun x => ‖x‖^2) (R ∘ₘ ρ) := hr.symm ▸ fadingTableLaw_integrable _ _
  have hc' : (∫ x, ‖x‖^2 ∂(R ∘ₘ ρ)) ≤ P := by
    have hn : ∀ i, 0 ≤ tableMix a q i :=
      fun i => sum_nonneg fun j _ => mul_nonneg (ha j) (hq j i)
    rw [hr,fadingTableLaw_cost hn]
    change ∑ i, tableMix (fun j => (w j:ℝ)) (fun j i => (p j i:ℝ)) i * _ ≤ _
    rw [← tableMix_cast]
    dsimp only; exact_mod_cast hc
  obtain ⟨ha',hb',hc'',hz'⟩ := physical_rates hImmse μ₁ μ₂ h₁ h₂ ρ R hi hc' z
  refine ⟨Fin k,inferInstance,inferInstance,inferInstance,ρ,R,hz'.mpr ?_⟩
  have hA : ∀ (μ : Measure ℂ), inputNats μ (R ∘ₘ ρ) = tableInfo μ (tableMix a q) b :=
    fun μ => by rw [hr];rfl
  have hC (μ : Measure ℂ) [IsProbabilityMeasure μ] (h : Integrable id (μ.map (fun g => ‖g‖^2))) :
      rowNats μ ρ R = ∑ j, a j * tableInfo μ (q j) b := hv μ h
  obtain ⟨h₃,h₄⟩ := gridInformation hImmse μ₁ h₁ b ht hw₀ hw₁ hp₀ hp₁
  obtain ⟨h₅,h₆⟩ := gridInformation hImmse μ₂ h₂ b ht hw₀ hw₁ hp₀ hp₁
  change z ∈ fadingPoly (innerPoly (estimateTotal false b τ w p)
    (estimateTotal true b τ w p - estimateRows true b τ w p) (estimateRows false b τ w p) τ) at hz
  refine innerPoly_sound ha' hb' hc'' ?_ ?_ ?_ hz
  · rw [hA]
    unfold a q; linarith only [(abs_le.mp h₃).1]
  · rw [hA,hC μ₂ h₂.integrable,Rat.cast_sub]
    unfold a q; linarith only [(abs_le.mp h₅).1,(abs_le.mp h₆).2]
  · rw [hC μ₁ h₁.integrable]
    unfold a q; linarith only [(abs_le.mp h₄).1]

open Lean in
run_cmd do
  for decl in [``grid_sound] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders

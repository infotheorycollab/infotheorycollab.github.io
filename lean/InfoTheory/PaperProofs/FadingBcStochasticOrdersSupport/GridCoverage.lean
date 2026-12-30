import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GridApproximation
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GridAlphabet
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GridCoverError
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.ApproximateLaw

/-! Every rate pair in the union has an explicitly enumerated inner polygon within 27τ. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal ProbabilityTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

theorem grid_coverage (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : CanonicalTableReceiver false μ₁) (h₂ : CanonicalTableReceiver true μ₂)
    {P τ : ℚ} (hp : 0 < P) (ht : 0 < τ) {z : ℝ × ℝ} (hz : z ∈ fadingFiniteUnion μ₁ μ₂ P) :
    let L := gridRadius P τ
    let X := rationalAlphabet (gridScale τ) L
    ∃ u ∈ (range (X.card + 2)).biUnion (gridPolys X P L τ),
      ∃ y ∈ fadingPoly u, dist z y ≤ 27*τ := by
  intro L X
  obtain ⟨U,m,s,f,ν,κ,hz⟩ := hz
  have ⟨_,_,hν,hκ,hv,hc,_⟩ := hz
  have hr := (physical_rates hImmse μ₁ μ₂ h₁ h₂ ν κ hv hc z).2.2.2.mp hz
  obtain ⟨R,hR,hs,hc',hclose⟩ := grid_law hImmse ν κ hp ht hv hc
  obtain ⟨hL,hB,e,he⟩ := grid_alphabet hp ht
  let b := fun i : X => i.val
  obtain ⟨k,hk,w,p,hw,hw',hq,hq',hm,hc₁,hc₂⟩ :=
    table_extract hImmse μ₁ μ₂ h₁.integrable h₂.integrable ν R hL (b := b) e he hs
  have hn : ∀ i, 0 ≤ tableMix w p i := fun i => sum_nonneg fun j _ => mul_nonneg (hw j) (hq j i)
  rw [hm,fadingTableLaw_cost hn] at hc'
  obtain ⟨a,q,hg,hest⟩ :=
    grid_approximation (b := b) hImmse hw hw' hq hq' (sq_nonneg L) ht hB hc'
  refine ⟨tablePoly b τ a q,mem_biUnion.mpr ⟨k,mem_range.mpr ?_,?_⟩,?_⟩
  · change k ≤ Fintype.card X + 1 at hk
    rw [Fintype.card_coe] at hk
    exact Nat.lt_succ_of_le hk
  · rw [Fintype.card_coe,Fintype.card_fin] at hg
    exact mem_image.mpr ⟨(a,q),hg,rfl⟩
  · obtain ⟨ha,hc₀⟩ := hclose μ₁ h₁
    obtain ⟨hd,he'⟩ := hclose μ₂ h₂
    rw [hm] at ha hd
    unfold rowNats at hc₀ he'
    rw [hc₁] at hc₀
    rw [hc₂] at he'
    obtain ⟨ha',hc₀'⟩ := hest μ₁ h₁
    obtain ⟨hd',he''⟩ := hest μ₂ h₂
    refine grid_cover_error (b := b) (w := a) (p := q) ht hr ?_ ?_ ?_ ?_ <;>
      rw [show 7*(τ:ℝ) = 2*τ+5*τ by ring]
    · exact (abs_sub_le _ _ _).trans (add_le_add ha ha')
    · exact (abs_sub_le _ _ _).trans (add_le_add hc₀ hc₀')
    · exact (abs_sub_le _ _ _).trans (add_le_add hd hd')
    · exact (abs_sub_le _ _ _).trans (add_le_add he' he'')

open Lean in
run_cmd do
  for decl in [``grid_coverage] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders

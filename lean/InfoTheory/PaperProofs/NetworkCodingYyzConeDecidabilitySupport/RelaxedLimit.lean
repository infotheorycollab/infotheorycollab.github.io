import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.RelaxedLP
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Set
open scoped Pointwise
namespace LP
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ι : Type} [Fintype ι]

theorem relaxed_limit (M : E →L[ℝ] Y) (N : E →L[ℝ] (ι → ℝ)) (b : ι → ℝ)
    (c : E →L[ℝ] ℝ) {A : Set E} (ha : IsCompact A) (hc : Convex ℝ A)
    (hne : (feasible M N b A 0).Nonempty) (F : ℕ → Set E) (δ : ℕ → ℝ)
    (hf : ∀ i, (F i).Finite) (hd : ∀ i, 0 ≤ δ i) (h : ∀ i, Covers A (F i) (δ i))
    (ht : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun i => optimum M N b c (thick (F i) (δ i)) (slack M N (δ i)))
      atTop (𝓝 (optimum M N b c A 0)) := by
  choose z hz he hl using fun i => relaxed_bound M N b c ha hc hne (hf i) (hd i) (h i)
  choose y hy hdist using fun i => (thick_bounds hc (h i)).2 (z i) (hz i).1
  obtain ⟨x,_,hx,hmax⟩ := attained M N b c ha hne
  simp_rw [← he]
  apply tendsto_order.2
  constructor
  · intro r hr
    exact Eventually.of_forall fun i => hr.trans_le (hl i)
  intro r hr
  by_contra hbad
  have hfreq : ∃ᶠ i in atTop, r ≤ c (z i) := by
    rw [Filter.Frequently]
    simpa only [not_le] using hbad
  obtain ⟨φ,hφ,hφr⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨u,hu,ψ,hψ,hs⟩ := ha.tendsto_subseq (x:=y ∘ φ) fun i => hy (φ i)
  let k := φ ∘ ψ
  have ht' : Tendsto (δ ∘ k) atTop (𝓝 0) :=
    ht.comp (hφ.comp hψ).tendsto_atTop
  have hz' : Tendsto (z ∘ k) atTop (𝓝 u) := by
    apply hs.congr_dist
    refine squeeze_zero (fun _ => dist_nonneg)
      (show ∀ i, dist ((y ∘ φ ∘ ψ) i) ((z ∘ k) i) ≤ 2*(δ ∘ k) i from ?_) ?_
    · intro i
      rw [dist_comm,dist_eq_norm]
      exact hdist _
    · simpa using ht'.const_mul 2
  have he' : Tendsto (fun i => slack M N (δ (k i))) atTop (𝓝 0) := by
    simpa [slack,Function.comp_def] using ht'.const_mul (‖M‖+‖N‖)
  have hfu : u ∈ feasible M N b A 0 := by
    refine ⟨hu,le_of_tendsto_of_tendsto' (M.continuous.continuousAt.tendsto.comp hz').norm he'
      (fun i => (hz (k i)).2.1),?_⟩
    intro j
    have hj : Continuous (fun a => N a j) := (continuous_apply j).comp N.continuous
    exact le_of_tendsto_of_tendsto' (hj.continuousAt.tendsto.comp hz') (he'.const_add _)
      (fun i => (hz (k i)).2.2 j)
  have hr' : r ≤ c u := ge_of_tendsto' (c.continuous.continuousAt.tendsto.comp hz')
    (fun i => hφr (ψ i))
  exact (not_le_of_gt hr) (hr'.trans ((hmax u hfu).trans_eq hx))

end LP

open Lean in
run_cmd do
  for n in #[``LP.relaxed_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end

import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.BridgeLimit

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Equiv Real Finset Filter Topology
variable {ι : Type} [Fintype ι]

noncomputable def projected (A : ArrayData ι) (t : ι → ℝ) (j : ℕ) (σ : Shuffle (A.n j)) :=
  ∑ i, t i * deviation (A.x j ∘ σ) (A.k j) (A.w j) (A.s j i)

theorem projected_limit (A : ArrayData ι) {T : ℝ} (hT : 0 < T) {u : ι → ℝ}
    (hw : Tendsto (fun j => timeScale (A.n j) (A.k j) (A.w j)) atTop (𝓝 T))
    (hu : ∀ i, Tendsto (fun j => fraction (A.s j i)) atTop (𝓝 (u i/T))) (t : ι → ℝ) :
    Tendsto (fun j => mean (fun σ => cos (projected A t j σ))) atTop
      (𝓝 (exp (-bridgeVar T u t / 2))) ∧
    Tendsto (fun j => mean (fun σ => sin (projected A t j σ))) atTop (𝓝 0) := by
  let a := fun j => contrast (A.s j) t (A.w j)
  let b := fun j => (∑ i, |t i|)/A.w j
  let v := fun j => variance (A.k j) (a j)
  have hv : Tendsto v atTop (𝓝 (bridgeVar T u t)) := variance_limit A hT hw hu t
  have hb : Tendsto b atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop A.wTop
  have hn : Tendsto (fun j => (A.n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp A.nTop
  have he : Tendsto (fun j => error (A.n j) (b j) (v j)) atTop (𝓝 0) := by
    simpa [error] using (((hb.const_mul 2).mul hv).add
      ((hb.mul hv.sqrt).div_const 2)).add ((hv.const_mul 2).div_atTop hn)
  have h : ∀ᶠ j in atTop,
      |mean (fun σ => cos (projected A t j σ)) - exp (-v j/2)| ≤ error (A.n j) (b j) (v j) ∧
      |mean (fun σ => sin (projected A t j σ))| ≤ error (A.n j) (b j) (v j) := by
    filter_upwards [A.nTop.eventually (eventually_gt_atTop 1),
      A.wTop.eventually (eventually_gt_atTop 0)] with j hn' hp
    have hh (σ : Shuffle (A.n j)) : projected A t j σ = score (a j) (A.x j ∘ σ) :=
      (contrast_score (A.s j) t (A.w j) _ ((Equiv.sum_comp σ (A.x j)).trans (A.weight j))).symm
    simp_rw [hh]
    have hb' : 0 ≤ b j := by unfold b; positivity
    exact characteristic_bound hn' (contrast_sum (by omega) _ _ _) (A.binary j)
      (A.weight j) (A.bounds j).1 (A.bounds j).2 hb' (contrast_bound (by omega) _ _ hp)
  constructor
  · have hz : Tendsto (fun j => mean (fun σ => cos (projected A t j σ)) -
        exp (-v j/2)) atTop (𝓝 0) :=
      squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using h.mono (fun j hj => hj.1)) he
    simpa using hz.add ((hv.neg.div_const 2).rexp)
  · exact squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using h.mono (fun j hj => hj.2)) he

run_cmd do
  let axs ← Lean.collectAxioms ``projected_limit
  let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "projected_limit depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge

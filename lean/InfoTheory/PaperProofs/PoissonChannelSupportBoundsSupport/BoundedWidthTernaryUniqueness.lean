import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.FinitePoissonIdentifiability

/-! # Transfer of the ternary branch weights to every optimum -/

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- All finite peak-only Poisson optimizers have the same support cardinality. -/
theorem ShamaiOptimizer.card_eq {lam A : ℝ} (hlam : 0 < lam)
    (opt ref : ShamaiOptimizer lam A) : opt.k = ref.k := by
  classical
  have hle (first second : ShamaiOptimizer lam A) : first.k ≤ second.k := by
    choose f hf using fun i : Fin first.k => second.atom_weight_eq hlam first i
    have hinj : Function.Injective f := by
      intro i j hij
      apply first.pts_inj
      rw [← (hf i).1, ← (hf j).1, hij]
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hinj
  exact le_antisymm (hle opt ref) (hle ref opt)

/-- On the right of the transition, the certified third atom has the same
location and mass in every optimizer. -/
theorem poissonTernaryBranch_weight_all_optimizers {b a : ℝ} (hb : 0 < b)
    (z : ℝ → ℝ × ℝ × ℝ)
    (href : ∀ᶠ u in 𝓝[>] a, -u < (z u).2.2 ∧ (z u).2.2 < u ∧
      ∃ opt : ShamaiOptimizer (b ^ 2) (2 * b * u + u ^ 2), opt.k = 3 ∧
        ∃ i, opt.pts i = (b + (u + (z u).2.2) / 2) ^ 2 - b ^ 2 ∧ opt.w.pmf i = (z u).2.1) :
    ∀ᶠ u in 𝓝[>] a, -u < (z u).2.2 ∧ (z u).2.2 < u ∧
      ∀ opt : ShamaiOptimizer (b ^ 2) (2 * b * u + u ^ 2), opt.k = 3 ∧
        ∃ i, opt.pts i = (b + (u + (z u).2.2) / 2) ^ 2 - b ^ 2 ∧ opt.w.pmf i = (z u).2.1 := by
  filter_upwards [href] with u hu
  obtain ⟨hl, hr, ref, hk, j, hloc, hw⟩ := hu
  refine ⟨hl, hr, fun opt => ?_⟩
  have hb₂ := sq_pos_of_pos hb
  obtain ⟨i, hi, hwi⟩ := opt.atom_weight_eq hb₂ ref j
  exact ⟨(opt.card_eq hb₂ ref).trans hk, i, hi.trans hloc, hwi.trans hw⟩

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.ShamaiOptimizer.card_eq,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonTernaryBranch_weight_all_optimizers] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"

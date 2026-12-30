import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Improvement
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

open Filter
open scoped Topology


theorem infimum_expansion :
    Tendsto (fun q => (1-2*log 2/(ell q+1)+2*q.val-bottom q)*ell q/q.val) near
      (𝓝 (3*log 2+1)) := by
  have ht := scaled_small (f := fun q =>
    rho (P₂ q)-(1-2*log 2/(ell q+1)+2*q.val-(2*log 2+1)*q.val/ell q))
    280 (fun _ H => (explicit_expansions H).1)
  have h := (optimum_improves.sub ht).add_const (2*log 2+1)
  rw [show log 2 - (0:ℝ) + (2*log 2+1) = 3*log 2+1 by ring] at h
  apply h.congr'
  filter_upwards [eventually_tiny] with q H
  have hl := H.lp
  have hp := H.pos
  field_simp
  ring

theorem near_nontrivial : near.NeBot := by
  let f : ℝ → Weight := fun x => ⟨max 0 (min x 1), le_max_left _ _,
    max_le zero_le_one (min_le_right _ _)⟩
  have h : Tendsto f (𝓝[>] (0:ℝ)) near := by
    apply tendsto_comap_iff.mpr
    apply tendsto_id.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with x hx hy
    change x = max 0 (min x 1)
    rw [min_eq_left (le_of_lt hy),max_eq_right (le_of_lt hx)]
  exact h.neBot

open Lean in
run_cmd do
  for n in #[``infimum_expansion, ``near_nontrivial] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end

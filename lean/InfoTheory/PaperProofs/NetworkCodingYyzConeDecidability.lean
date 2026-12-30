import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertInnerMain
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CloudClosure
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.EightWay
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.NoEdges
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ObjectiveMax
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.PolymatroidExtensions
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Recognition
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.RelaxedLimit
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Shadow
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Sharp
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Uniqueness
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.VamosBounds
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Screening Algorithm

/-- Under the cone-level identity, the upper-cut and lower-cut
algorithms agree on the operational value. -/
theorem capacity_tight (l : Literature) (h : ClosureIdentity) :
    capacity = value outer := by
  rw [value_eq (fun _ hd => l.yyz _ hd)]
  funext g
  by_cases hd : Cert.Nonlocal (CertRec.net g)
  · simp only [value,h g hd]
  simp only [value,if_neg hd]

/-- Theorem 5, including the converse under the stronger identity.
The effective lower enumeration enters only in the last implication. -/
theorem comparison_theorem (l : Literature) :
    (HCL → Weak capacity) ∧ (Weak capacity → Radial.HCG) ∧
    (HCL → Radial.HCG) ∧
    (capacity = value outer → (Weak capacity ↔ Radial.HCG)) ∧
    (ClosureIdentity → (Radial.HCG ↔ HCL) ∧ (Weak capacity ↔ HCL)) := by
  obtain ⟨ha,hb,hc,hd⟩ := cone_sandwich l
  refine ⟨ha,hb,hc,hd,fun he => ?_⟩
  have hn : Radial.HCG ↔ HCL := ⟨hcl_of_inner he Screening.inner,hc⟩
  exact ⟨hn,(hd (capacity_tight l he)).trans hn⟩

open Lean in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let root : Name := `InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if root.isPrefixOf mod then
      for decl in data.constants do
        if decl.isTheorem then
          count := count + 1
          for ax in ← collectAxioms decl.name do
            unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
              throwError "{decl.name} depends on unexpected axiom {ax}"
  unless count > 0 do
    throwError "No network-coding support theorems were imported"
  logInfo m!"Audited {count} support theorems"
  for n in #[``well_posed, ``Cert.part_two, ``CertRec.lower_re, ``Screening.lower, ``box_bound,
      ``System.cap_sources, ``System.uncapped_maximum, ``uncapped_unbounded, ``Dag.part_three,
      ``IC.dag_exact, ``System.eel_dag_exact, ``System.eel_dag_all, ``Dag.no_edges,
      ``complementExtension_polymatroid, ``freeExpansion_polymatroid, ``tighteningOp_norm_eq,
      ``tighteningOp_modular_zero, ``dist_clGammaStar_shift_bounds, ``Gadget.both_networks,
      ``Gadget.Bounds.rate_one, ``CertGadget.prim_col, ``CertGadget.prim_idx,
      ``Sharp.Coloc.sharp, ``Sharp.Index.sharp, ``Sharp.coloc_params, ``Sharp.index_params,
      ``Sharp.coloc_step, ``Sharp.index_step, ``Algorithm.rate_one_obstruction,
      ``Vamos.certified, ``Vamos.numerical_bounds, ``r_mem_entropic, ``rep, ``unique_weights,
      ``center_entropic, ``interiorBall_subset_clGammaStar, ``shadow, ``LP.relaxed_limit,
      ``LP.prim_solve, ``LP.solve_exact, ``Algorithm.eight_way, ``Radial.equivalent,
      ``NaturalMatroid.kt_iff, ``Extremal.nets, ``Algorithm.cone_sandwich, ``Star.direct,
      ``Screening.inner, ``Screening.hcl_of_inner, ``capacity_tight, ``comparison_theorem] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end

import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.FlowObjective
import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.EnvelopeContinuity
import Mathlib.Topology.TietzeExtension

/-! # Attainment of the finite-channel flow and four-node objective maxima -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory
open BroadcastChannelCornerDuality (simplex ofSimplex toVec isCompact_simplex simplex_nonempty
  toVec_mem_simplex ofSimplex_toVec continuous_dmcMIVec dmcMIVec_toVec)

private theorem continuous_simplex_dmc_mi {X Ω : Type*} [Fintype X] [Fintype Ω]
    (ch : DMC X Ω) :
    Continuous (fun v : simplex X => ch.mutualInfo (ofSimplex v.property)) := by
  have h := (continuous_dmcMIVec ch).comp (continuous_subtype_val (p := fun v => v ∈ simplex X))
  exact h.congr fun v => dmcMIVec_toVec ch (ofSimplex v.property)

private theorem continuous_simplex_cav {X : Type*} [Fintype X] [Nonempty X]
    {f : ProbDist X → ℝ} (hf : Continuous (fun v : simplex X => f (ofSimplex v.property))) :
    Continuous (fun v : simplex X => concaveEnv f (ofSimplex v.property)) := by
  classical
  let fC : C(simplex X, ℝ) := ⟨fun v => f (ofSimplex v.property), hf⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (isCompact_simplex X).isClosed fC
  have heq (p : ProbDist X) : f p = g (toVec p) := by
    have h := congr_fun (congr_arg DFunLike.coe hg) ⟨toVec p, toVec_mem_simplex p⟩
    simpa [fC, ofSimplex_toVec] using h.symm
  have hc := BroadcastChannelCornerDuality.continuousOn_concaveEnv g.continuous heq
  exact (hc.comp_continuous continuous_subtype_val (fun v => v.property)).congr fun v => by
    simp only [Function.comp_apply, dif_pos v.property] <;> rfl

private theorem isGreatest_range_of_simplex_continuous {X : Type*} [Fintype X] [Nonempty X]
    {f : ProbDist X → ℝ} (hf : Continuous (fun v : simplex X => f (ofSimplex v.property))) :
    IsGreatest (Set.range f) (sSup (Set.range f)) := by
  classical
  let G := fun v : X → ℝ => if hv : v ∈ simplex X then f (ofSimplex hv) else 0
  have hG : ContinuousOn G (simplex X) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf.congr fun v => by simp [G, Set.domRestrict, v.property]
  obtain ⟨v, hv, hmax⟩ :=
    (isCompact_simplex X).exists_isMaxOn (simplex_nonempty X) hG
  have hupper : ∀ q : ProbDist X, f q ≤ f (ofSimplex hv) := by
    intro q
    have h := hmax (toVec_mem_simplex q)
    simpa [G, toVec_mem_simplex q, hv, ofSimplex_toVec] using h
  have hgreat : IsGreatest (Set.range f) (f (ofSimplex hv)) :=
    ⟨⟨ofSimplex hv, rfl⟩, by rintro _ ⟨q, rfl⟩; exact hupper q⟩
  rwa [hgreat.csSup_eq]

/-- The maximum of the flow objective is attained for any finite family with
a possibly different finite output alphabet at each vertex. -/
theorem finiteChannelFlowObjective_isGreatest {X V : Type*}
    [Fintype X] [Nonempty X] [Fintype V] [DecidableEq V] {uY uZ : V}
    (fp : FlowParams V uY uZ) {Ω : V → Type*} [∀ u, Fintype (Ω u)]
    (ch : ∀ u, DMC X (Ω u)) :
    let obj := fun q : ProbDist X =>
      (∑ u : V, fp.mu u * (ch u).mutualInfo q) +
      ∑ r : Fin 2, ∑ u : V, ∑ v : V,
        ((fp.g r u v + fp.s r u v) * (ch u).mutualInfo q +
          (fp.t r u v - fp.g r u v) * (ch v).mutualInfo q +
          concaveEnv (fun q' => (fp.f r u v - fp.g r u v) *
            ((ch u).mutualInfo q' - (ch v).mutualInfo q') +
            concaveEnv (fun q'' => (fp.f r u v - fp.t r u v) * (ch v).mutualInfo q'' -
              (fp.f r u v + fp.s r u v) * (ch u).mutualInfo q'') q') q)
    IsGreatest (Set.range obj) (sSup (Set.range obj)) := by
  intro obj
  apply isGreatest_range_of_simplex_continuous
  unfold obj
  refine (continuous_finsetSum _ fun u _ => continuous_const.mul (continuous_simplex_dmc_mi (ch u))).add ?_
  refine continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun u _ =>
    continuous_finsetSum _ fun v _ => ?_
  have hu := continuous_simplex_dmc_mi (ch u)
  have hv := continuous_simplex_dmc_mi (ch v)
  exact ((continuous_const.mul hu).add (continuous_const.mul hv)).add
    (continuous_simplex_cav ((continuous_const.mul (hu.sub hv)).add
      (continuous_simplex_cav ((continuous_const.mul hv).sub (continuous_const.mul hu)))))

/-- Attainment when every channel uses the same finite output alphabet. -/
theorem flowObjective_isGreatest {X Ω V : Type*}
    [Fintype X] [Nonempty X] [Fintype Ω] [Fintype V] [DecidableEq V] {uY uZ : V}
    (fp : FlowParams V uY uZ) (ch : V → DMC X Ω) :
    IsGreatest (Set.range (flowObjective fp ch)) (sSup (Set.range (flowObjective fp ch))) :=
  finiteChannelFlowObjective_isGreatest fp (Ω := fun _ => Ω) ch

/-- The exact finite four-node objective also attains its maximum on the input simplex. -/
theorem finiteFGKLam_isGreatest {X Y Z G K : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] [Fintype Z] [Fintype G] [Fintype K]
    (lam : ℝ) (chY : DMC X Y) (chZ : DMC X Z) (chG : DMC X G) (chK : DMC X K) :
    let f := finiteFGKLam chY.mutualInfo chZ.mutualInfo chG.mutualInfo chK.mutualInfo lam
    IsGreatest (Set.range f) (sSup (Set.range f)) := by
  apply isGreatest_range_of_simplex_continuous
  unfold finiteFGKLam
  have hy := continuous_simplex_dmc_mi chY
  have hz := continuous_simplex_dmc_mi chZ
  have hg := continuous_simplex_dmc_mi chG
  have hk := continuous_simplex_dmc_mi chK
  exact ((((continuous_const.mul (hy.add hz)).add
    (continuous_simplex_cav ((continuous_const.mul (hy.sub hg)).add
      (continuous_simplex_cav (hg.sub hy))))).add
    (continuous_simplex_cav ((continuous_const.mul (hz.sub hk)).add
      (continuous_simplex_cav (hk.sub hz))))).add
    (continuous_simplex_cav ((continuous_const.mul hk).sub (continuous_const.mul hg)))).add
    (continuous_simplex_cav ((continuous_const.mul hg).sub (continuous_const.mul hk)))

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.finiteChannelFlowObjective_isGreatest,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.flowObjective_isGreatest,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.finiteFGKLam_isGreatest] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

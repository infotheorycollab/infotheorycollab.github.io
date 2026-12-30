import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli
import Lean.Util.CollectAxioms

/-! Compactness of bounded holomorphic families for locally uniform
convergence, in the form used by the extremal disk map construction. -/

open Complex Filter Metric Set
open scoped Topology UniformConvergence

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

def barrierCompactSubsets (Ω : Set ℂ) : Set (Set ℂ) :=
  {K | K ⊆ Ω ∧ IsCompact K}

private theorem unit_maps_equicontinuousAt {ι : Type*} {F : ι → ℂ → ℂ}
    {Ω : Set ℂ} {x : ℂ} (hx : Ω ∈ 𝓝 x)
    (hd : ∀ i, DifferentiableOn ℂ (F i) Ω)
    (hb : ∀ i z, z ∈ Ω → ‖F i z‖ ≤ 1) : EquicontinuousAt F x := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hx
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  refine ⟨min r (ε*r/4), lt_min hr (by positivity), ?_⟩
  intro y hy i
  have hyr : y ∈ ball x r := (lt_min_iff.mp hy).1
  have hmaps : MapsTo (F i) (ball x r) (closedBall (F i x) 2) := by
    intro z hz
    rw [mem_closedBall]
    have hsum := add_le_add (hb i z (hsub hz)) (hb i x (hsub (mem_ball_self hr)))
    exact (dist_le_norm_add_norm _ _).trans (by norm_num at hsum ⊢; exact hsum)
  rw [dist_comm (F i x) (F i y)]
  calc
    _ ≤ (2/r)*dist y x := Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hd i).mono hsub) hmaps hyr
    _ < (2/r)*(ε*r/4) := mul_lt_mul_of_pos_left (lt_min_iff.mp hy).2 (by positivity)
    _ = ε/2 := by field_simp [hr.ne']; ring
    _ < ε := by linarith

theorem barrier_bounded_holomorphic_family_compact {Ω : Set ℂ} (ho : IsOpen Ω)
    (S : Set (ℂ →ᵤ[barrierCompactSubsets Ω] ℂ))
    (hd : ∀ f ∈ S, DifferentiableOn ℂ (UniformOnFun.toFun _ f) Ω)
    (hb : ∀ f ∈ S, ∀ z ∈ Ω, ‖UniformOnFun.toFun _ f z‖ ≤ 1) :
    IsCompact (closure S) := by
  let K := barrierCompactSubsets Ω
  let F := fun f : ℂ →ᵤ[K] ℂ => UniformOnFun.toFun K f
  have hK : ∀ k ∈ K, IsCompact k := fun _ h => h.2
  apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding hK (F := F) (s := S)
  · exact .id
  · intro k hk x hx
    exact (unit_maps_equicontinuousAt (F := fun f : S => F f)
      (ho.mem_nhds (hk.1 hx)) (fun f => hd f f.property)
      (fun f => hb f f.property)).equicontinuousWithinAt k
  · intro k hk x hx
    refine ⟨closedBall 0 1, isCompact_closedBall _ _, ?_⟩
    intro f hf
    exact mem_closedBall_zero_iff.mpr (hb f hf x (hk.1 hx))

open Lean Elab Command in
run_cmd do
  let n := ``barrier_bounded_holomorphic_family_compact
  let axioms := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless axioms.isEmpty do
    throwError "{n} depends on disallowed axioms {axioms}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

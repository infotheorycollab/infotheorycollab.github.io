import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertInnerCone
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Screening
open Finset StrictLinearIipUndecidability
open Real Filter Topology
open scoped Classical
variable {n k : ℕ} {D : System n} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

namespace Samples

theorem closure_cone (D : System n) : ClosedCone (closure (rays D)) where
  closed := isClosed_closure
  zero := subset_closure (incl zero_table)
  add _ _ hx hy := map_mem_closure₂ (f:=fun a b : Space n => a+b)
    (continuous_fst.add continuous_snd) hx hy fun _ ha _ hb => rays_add ha hb
  scale r hr x hx := by
    have hh : rays D ⊆ (fun y => r • y) ⁻¹' closure (rays D) :=
      fun _ hy => scale hy hr
    exact closure_minimal hh (isClosed_closure.preimage (show Continuous (fun y : Space n => r • y) by fun_prop)) hx

theorem dense {x : Space n} (h : x ∈ D.yyz) : x ∈ closure (rays D) := by
  apply h _ (closure_cone D)
  rintro y ⟨⟨k,P,hP⟩,ha⟩
  obtain rfl : y = subsetEntropyVec P := funext hP
  obtain ⟨Q,hq,had,ht⟩ := table_dense P ha
  exact isClosed_closure.mem_of_tendsto ht (Eventually.of_forall fun j =>
    subset_closure (incl ⟨had j,k,Q j,hq j,rfl⟩))

lemma table_yyz {x : Space n} (h : x ∈ tables D) : x ∈ D.yyz := by
  obtain ⟨ha,k,P,_,rfl⟩ := h
  exact subset_generated _ ⟨⟨k,P,fun _ => rfl⟩,ha⟩

lemma table_poly {x : Space n} (h : x ∈ tables D) : IsPolymatroid n x :=
  D.outer_poly (D.yyz_subset_outer (table_yyz h))

/-- Density of normalized rays, including targets on the upper truncation face. -/
lemma nearby {x : Space n} (h : x ∈ D.yyz) (hx : 0 < x univ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ y ∈ tables D, 0 < y univ ∧ dist x ((x univ / y univ) • y) < ε := by
  let f (y : Space n) := (x univ / y univ) • y
  have hf : ContinuousAt f x :=
    (continuousAt_const.div (continuous_apply _).continuousAt hx.ne').smul continuousAt_id
  have hfx : f x = x := by simp [f,hx.ne']
  have hn : {y : Space n | 0 < y univ} ∩ f ⁻¹' Metric.ball x ε ∈ 𝓝 x :=
    inter_mem ((show ContinuousAt (fun y : Space n => y univ) x from (continuous_apply _).continuousAt).preimage_mem_nhds (Ioi_mem_nhds hx))
      (hf.preimage_mem_nhds (by rw [hfx]; exact Metric.ball_mem_nhds x he))
  obtain ⟨y,⟨hy,hb⟩,m,hm,hm'⟩ := mem_closure_iff_nhds.mp (dense h) _ hn
  have hp : 0 < y univ := hy
  have hj : 0 < (m:ℝ) := by exact_mod_cast hm
  have heq : (x univ / ((m:ℝ) • y) univ) • ((m:ℝ) • y) = f y := by
    rw [Pi.smul_apply,smul_eq_mul,← mul_smul]
    unfold f
    congr 1
    field_simp
  refine ⟨_,hm',mul_pos hj hp,?_⟩
  rw [heq,dist_comm]
  exact Metric.mem_ball.mp hb
end Samples

open Lean in
run_cmd do
  for n in #[``Samples.closure_cone, ``Samples.dense, ``Samples.table_yyz, ``Samples.table_poly, ``Samples.nearby] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Screening
end

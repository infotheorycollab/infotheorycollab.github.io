import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.RadialTests
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.RadialUpper
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.WeakValidity
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open StrictLinearIipUndecidability Finset Metric
namespace Radial
variable {n : ℕ} {B : ℝ}

def Correct (out : Request → List Point) :=
  ∀ a p q k : ℕ, let F := codePoint a '' {v | v ∈ out (a,p,q,k)}
    F.Nonempty ∧ hausdorffDist (truncation (a+1) ((p:ℝ)/(q+1:ℝ))) F ≤ 1/(k+1:ℝ)

theorem limit {out : Request → List Point} (ho : Correct out) (v : Point) :
    AMEM v ↔ ∀ k, passed out v k = true := by
  let a := v.1.1
  let K := truncation (a+1) (budget v)
  have hn : K.Nonempty := ⟨0,almostEntropic_zero _,Nat.cast_nonneg _⟩
  let F (k : ℕ) := codePoint a '' {w | w ∈ probes out v k}
  have he (k : ℕ) : hausdorffDist K (F k) < 1/((k+1:ℕ):ℝ) ∧ hausdorffEDist K (F k) ≠ ⊤ := by
    obtain ⟨hf,hh⟩ := ho a (budget v) 0 (k+1)
    simp only [Nat.cast_zero,zero_add,div_one] at hh
    exact ⟨hh.trans_lt (one_div_lt_one_div_of_lt (by positivity) (by simp)),
      hausdorffEDist_ne_top_of_nonempty_of_bounded hn hf (compact _ _).isBounded
        ((probes out v k).finite_toSet.image _).isBounded⟩
  rw [cap_test]
  constructor
  · exact fun h k => (passed_iff _ _ _).mpr
      (exists_dist_lt_of_hausdorffDist_lt h (he k).1 (he k).2)
  · intro h
    apply (compact _ _).isClosed.closure_subset
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
    have hlt : 1/((k+1:ℕ):ℝ) + 1/((k+1:ℕ):ℝ) < ε := by
      rw [← add_div,div_lt_iff₀ (by positivity),Nat.cast_add,Nat.cast_one]
      linarith only [hε,(div_lt_iff₀ hε).mp hk]
    obtain ⟨y,hy,hxy⟩ := (passed_iff _ _ _).mp (h k)
    obtain ⟨z,hz,hzy⟩ := exists_dist_lt_of_hausdorffDist_lt' hy (he k).1 (he k).2
    exact ⟨z,hz,(dist_triangle _ y z).trans_lt ((add_lt_add hxy
      ((dist_comm _ _).trans_lt hzy)).trans hlt)⟩

theorem core_amem (h : HCG) : CoREPred AMEM := by
  obtain ⟨out,ho,hs⟩ := h
  refine re_iff_stage.mpr ⟨fun v k => !passed out v k,
    Primrec.not.to_comp.comp (computable_test ho),fun v => ?_⟩
  simp [limit (out:=out) hs v]

theorem equivalent : (HCG ↔ CoREPred AMEM) ∧ (HCG ↔ REPred SIIP) := by
  have hs := strict_hierarchy_six_way Cutoff.weak_validity_core
  have he : HCG ↔ REPred SIIP :=
    ⟨fun h => hs.1.mpr (core_amem h),fun h => of_slice (hs.2.2.2.1.mp h)⟩
  exact ⟨he.trans hs.1,he⟩

end Radial

open Lean in
run_cmd do
  for n in #[``Radial.limit, ``Radial.core_amem, ``Radial.equivalent] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end

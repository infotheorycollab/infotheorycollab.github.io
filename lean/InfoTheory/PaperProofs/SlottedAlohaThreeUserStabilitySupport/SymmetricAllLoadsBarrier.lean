import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricAlgebraicNeighborhood
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricBernoulliActualHalfGap

/-! The matched barrier on all three canonical symmetric arrival laws. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

theorem symmetric_all_loads_barrier (law : SymmetricArrivalLaw) (P : Params3)
    (hp : P.p3 = P.p2) (hl : P.lam3 = P.lam2) (h2 : P.lam2 < P.s2) (h3 : P.lam3 < P.s3) :
    let F := alohaSymmetricArrivalFamily law
    let S := alohaCanonicalStationaryQuadrants P F F h2 h3
    let K := symmetricBarrierConstants law P.lam2 P.s2
    ∃ y : ℝ, 1 < y ∧ K.1*y^2+(2*P.p2-1)*K.1*K.2*y-K.2=0 ∧
      (∀ v : ℝ, 0 < v → K.1*v^2+(2*P.p2-1)*K.1*K.2*v-K.2=0 → v=y) ∧
      0 < 1-1/y ∧ 1-1/y < 1 ∧
      S.pi10/S.pi00 ≤ (1-P.p2)*K.1*y ∧
      (1-P.p2)*K.1*y < P.q2Ind/(P.p2-P.q2Ind) ∧
      0 < S.covI2I3 ∧ (0 < P.p1 → S.mu1 < P.mu1Ind) := by
  cases law
  · exact symmetric_poisson_canonical_barrier_and_gap P hp hl h2 h3
  · obtain ⟨y, hy, hroot, hu, hRest⟩ :=
      symmetric_algebraic_actual_comparison .bernoulli P hp hl h2 h3
    have hy0 := zero_lt_one.trans hy
    exact ⟨y, hy, hroot, hu, sub_pos.mpr ((div_lt_one hy0).mpr hy),
      sub_lt_self _ (one_div_pos.mpr hy0), hRest⟩
  · obtain ⟨y, hy, hroot, hu, hRest⟩ :=
      symmetric_algebraic_actual_comparison .geometric P hp hl h2 h3
    have hy0 := zero_lt_one.trans hy
    exact ⟨y, hy, hroot, hu, sub_pos.mpr ((div_lt_one hy0).mpr hy),
      sub_lt_self _ (one_div_pos.mpr hy0), hRest⟩

open Lean Elab Command in
run_cmd do
  let n := ``symmetric_all_loads_barrier
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

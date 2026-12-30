import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricAlgebraicStationaryOblique
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricPoissonKernel

/-! The canonical invariant Poisson queue law satisfies the exact
stationary oblique condition on its actual upper arc. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

open Complex Set

theorem aloha_poisson_canonical_symmetric_oblique (P : Params3) (hp : P.p3 = P.p2)
    (hl : P.lam3 = P.lam2) (hs2 : P.lam2 < P.s2) (hs3 : P.lam3 < P.s3)
    {u : ℝ} (hu : u ∈ Ioo 0 (poissonArcEndpoint P.lam2 P.s2)) :
    let x := poissonArcPoint P.lam2 P.s2 u
    let π := alohaCanonicalStationaryLaw P alohaPoissonFamily alohaPoissonFamily hs2 hs3
    let H := (complexQueuePgf π x 0 - (π (0, 0)).toReal) / (π (0, 0)).toReal
    let v := x⁻¹ - 1
    let κ := v.re / (-v.im)
    H.im + (2 * P.p2 - 1) * κ * H.re = (1 - P.p2) * κ := by
  obtain ⟨hπ, hswap, hm⟩ := canonical_symmetric_stationary_data P alohaPoissonFamily hp hl hs2 hs3
  have hl1 : P.lam2 ≤ 1 := by linarith [P.s2_add_s3_lt_one, P.s3_pos]
  obtain ⟨hx, hi, hφ, hker⟩ := symmetric_poisson_kernel_at_arc P hp hs2 hl1 hu
  exact aloha_symmetric_stationary_oblique P _ _ hπ hswap hp hx hi hφ hker hm

open Lean Elab Command in
run_cmd do
  let n := ``aloha_poisson_canonical_symmetric_oblique
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

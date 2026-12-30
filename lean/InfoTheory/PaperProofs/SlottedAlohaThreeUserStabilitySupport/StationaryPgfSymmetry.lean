import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryComplexPgfEquation
import Lean.Util.CollectAxioms

/-! Coordinate exchange and conjugation of the actual queue PGF. -/

open Complex

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

/-- Exchanging queue labels exchanges the two arguments of the PGF. -/
theorem complex_queue_pgf_swap (π : PMF (ℕ × ℕ)) (x y : ℂ) :
    complexQueuePgf (π.map Prod.swap) x y = complexQueuePgf π y x := by
  classical
  have hs (q : ℕ × ℕ) : π.map Prod.swap q = π q.swap := by
    rw [PMF.map_apply, tsum_eq_single q.swap]
    · simp
    · intro b hb
      have hh : q ≠ b.swap := by
        intro h
        apply hb
        rw [h, Prod.swap_swap]
      simp [hh]
  unfold complexQueuePgf
  simp_rw [hs]
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq (fun q => ((π q).toReal : ℂ)*y^q.1*x^q.2)]
  refine tsum_congr fun q => ?_
  change ((π q.swap).toReal : ℂ) * x^q.1 * y^q.2 =
    ((π q.swap).toReal : ℂ) * y^q.2 * x^q.1
  ring

/-- The real PMF coefficients make the queue PGF commute with complex
conjugation. -/
theorem complex_queue_pgf_conjugate (π : PMF (ℕ × ℕ)) (x y : ℂ) :
    complexQueuePgf π (starRingEnd ℂ x) (starRingEnd ℂ y) =
      starRingEnd ℂ (complexQueuePgf π x y) := by
  unfold complexQueuePgf
  change (∑' q : ℕ × ℕ, ((π q).toReal : ℂ)*(starRingEnd ℂ x)^q.1*(starRingEnd ℂ y)^q.2) =
    RCLike.conjCLE (∑' q : ℕ × ℕ, ((π q).toReal : ℂ)*x^q.1*y^q.2)
  rw [RCLike.conjCLE.map_tsum]
  refine tsum_congr fun q => ?_
  change _ = starRingEnd ℂ (((π q).toReal : ℂ)*x^q.1*y^q.2)
  simp

/-- The two normalized boundary PGFs are conjugate at conjugate
coordinates for a symmetric queue law. -/
theorem complex_queue_boundary_symmetry (π : PMF (ℕ × ℕ)) (hs : π.map Prod.swap = π) (x : ℂ) :
    (complexQueuePgf π 0 (starRingEnd ℂ x)-(π (0,0)).toReal)/(π (0,0)).toReal =
      starRingEnd ℂ ((complexQueuePgf π x 0-(π (0,0)).toReal)/(π (0,0)).toReal) := by
  simp only [map_div₀, map_sub, Complex.conj_ofReal]
  have hswap := complex_queue_pgf_swap π (0 : ℂ) (starRingEnd ℂ x)
  rw [hs] at hswap
  rw [hswap]
  have he := complex_queue_pgf_conjugate π x 0
  rw [map_zero] at he
  rw [he]

open Lean Elab Command in
run_cmd do
  for n in [``complex_queue_pgf_swap, ``complex_queue_pgf_conjugate, ``complex_queue_boundary_symmetry] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Physical
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Risk

/-! Theorem 4(a), finite parameters. The measurement is specified by
orthogonal leakage and clean branches. The clean branch uses the tensor
Fourier isometry followed by classical decoding. The rejection set depends
on the true state only in the risk analysis. -/
noncomputable section
open Matrix Real Finset InfoTheory MeasureTheory
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
open Recovery (Op)
open Window Batch
local instance decGrid (I : Type) [Fintype I] (M : ℕ) : DecidableEq (I → Fin M) := fun a b => Fintype.decidablePiFintype a b
variable {d L q N : ℕ} {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
  {j : Fin d × E} {δ ε ξ : ℝ}

set_option maxHeartbeats 1800000 in
theorem experiment (hl : 70≤L) (hq : 2≤q) (hd : 0<d) (hp : 0<δ) (hh : δ≤1)
    (hn : 0<N) (hm : size L q ≤ N)
    (ht : Tropp I d (spline (show 1≤L by omega) (show 1≤q by omega)).toMeasure)
    (ht' : letI := noise_prob (show 1 ≤ L by omega) (show 1 ≤ q by omega)
           Tropp I d (noise L q))
    (A : Frame d I)
    (hr : ∀ ρ : DensityMatrix d, ρ.mat = ∑ i, (A.B i*ρ.mat).trace.re • A.B i)
    (htail : (d:ℝ)^2*exp (-(2*q)) ≤ δ/8)
    (hop : 2*width L * radius d (δ/4) ≤ ε) (hF : d*(2*width L) ≤ ξ)
    (hs : ParityTransform (point (I:=I → Fin (size L q)) j))
    {m n : ℕ} (C : Approx (fun x => cos (frequency d δ L q*x)) m (δ/96))
    (S : Approx (fun x => sin (frequency d δ L q*x)) n (δ/96)) :
    ∃ F : (Unit → Op (Fin d × E)) → Op (Register d E I L q),
      Circuit Unit (Fin d × E) (6*(n+m)) F ∧
      ∀ u : Oracle d E j,
      ∃ g : (I → ℝ) → ℝ, Integrable g (Measure.pi (fun _ : I => phaseLaw)) ∧
      (∫ φ, g φ ∂Measure.pi (fun _ : I => phaseLaw)) ≤ δ ∧
      ∀ φ : I → ℝ,
        let V := inject (extra (extra (point (I:=I → Fin (size L q)) j)))
        let a := F (fun _ => u.gate)*V*ket (productKet (I:=I) L q)
        let s := reject N A u.state ε ξ φ
        ‖(1-V*Vᴴ)*a‖^2 + ‖detect V (qft φ) s*a‖^2 ≤ g φ := by
  obtain ⟨F,hc,h⟩ := physical (by omega) (by omega) hd hp hh ht A hs C S hn hm
  refine ⟨F,hc,fun u => ?_⟩
  obtain ⟨g,hg,hu,hb⟩ := averaged hl hq hd hn hm hp hh ht' A u.state (hr u.state) htail hop hF
  exact ⟨g,hg,hu,fun φ => (h u φ (reject N A u.state ε ξ φ)).trans (hb φ)⟩
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan

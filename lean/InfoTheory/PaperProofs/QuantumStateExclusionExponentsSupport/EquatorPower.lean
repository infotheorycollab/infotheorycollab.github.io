module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.EntropyGap

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J K X : Type} {A Z : Op J} {B W : Op K}

variable {p : ℝ} {E : Op (Fin 2)}

variable [Fintype X] {M : X → Op (Fin 2)} {s : Option Bool → ℝ}

theorem equator_power (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) (θ : ℝ) (hc : cos θ = 0)
    (hM : M ∈ fullPOVM X (Fin 2)) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (p^t+(1-p)^t)/2 ≤ powerMean (fun x => Q (M x) north)
      (fun x => ratio (Q (M x) north) (obs (polar (1-2*p) θ) (M x))) t := by
  let D := polarData (bloch_radius hp) θ
  let c := (p^t+(1-p)^t)/2
  let z := ((1-p)^t-p^t)/2
  have he : (fun i => D.s i ^ t) = pairValues (c+z) (c-z) := by
    have hh : D.s = pairValues (1-p) p := by
      funext i; fin_cases i <;> simp [D,polarData,pairValues] <;> ring
    rw [hh]
    funext i; fin_cases i <;> simp [pairValues,c,z] <;> ring
  apply le_trans _ (petz_pure D north_unit (polar_pd (bloch_radius hp) θ)
    (polar_eigen (bloch_radius hp) θ) hM ht)
  change c ≤ average (weights (D.Uᴴ *ᵥ north)) (fun i => D.s i ^ t)
  rw [← D.functional_eval,he]
  change c ≤ Q (rotate (frame θ) (diagR (pairValues (c+z) (c-z)))) north
  rw [frame_formula,Q,meridian_quad,Complex.ofReal_re,hc,mul_zero,add_zero]

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end

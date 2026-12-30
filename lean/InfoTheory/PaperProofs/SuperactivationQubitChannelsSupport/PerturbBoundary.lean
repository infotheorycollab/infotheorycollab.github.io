import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.PerturbInterior
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker Topology
open Filter Tie
namespace Perturb


lemma stays {b c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    let ω := rho (fun i => scale b c d * center b c d i)
    let D := rho (fun i => scale b c d * direction b c d i)
    ∀ᶠ δ : ℝ in 𝓝 0, Separable (ω + (δ:ℂ) • D) ∧ (ω + (δ:ℂ) • D).PosDef := by
  have hu := scale_pos hb hc hd
  dsimp only [center,direction]
  rw [even_scale,odd_scale]
  exact interior (mul_pos hu (mul_pos hb hc)) (mul_pos hu (mul_pos (by positivity) hd))
    (norm_mass hb hc hd) _ _

lemma tie_more {x y v : ℝ} {P : Prop} (hv : 0 < v) (hx : x = v) (hy : y = v) (hp : P) :
    0 < x ∧ x = y ∧ P := ⟨hx.symm ▸ hv,hx.trans hy.symm,hp⟩

set_option maxHeartbeats 950000 in
lemma combine (N : Chan Qb Qb Four) {z w : Four → ℝ} {v : ℝ}
    (h₁ : let ω := rho z; IsState ω ∧ ω.PosDef ∧ Separable ω ∧
      trR ω = (2:ℂ)⁻¹ • (1:Single) ∧ trL ω = (2:ℂ)⁻¹ • (1:Single))
    (h₂ : let D := rho w; Dᴴ = D ∧ D.trace = 0 ∧ D ≠ 0 ∧ trR D = 0 ∧ trL D = 0)
    (h₃ : let ω := rho z; let D := rho w; ∀ᶠ δ : ℝ in 𝓝 0, Separable (ω + (δ:ℂ) • D) ∧ (ω + (δ:ℂ) • D).PosDef)
    (hv : 0 < v)
    (h₄ : let ω := rho z; let D := rho w; (N.refOut ω).PosDef ∧ (N.refEnv ω).PosDef ∧
      Block.fisher (N.refOut ω) (N.refOut D) (1/2) = v ∧
      Block.fisher (N.refEnv ω) (N.refEnv D) (1/2) = v) :
    ∃ ω D : Joint, IsState ω ∧ ω.PosDef ∧ Separable ω ∧
      trR ω = (2:ℂ)⁻¹ • (1:Single) ∧ trL ω = (2:ℂ)⁻¹ • (1:Single) ∧
      Dᴴ = D ∧ D.trace = 0 ∧ D ≠ 0 ∧ trR D = 0 ∧ trL D = 0 ∧
      BellDiag ω ∧ BellDiag D ∧ (N.refOut ω).PosDef ∧ (N.refEnv ω).PosDef ∧
      0 < Block.fisher (N.refOut ω) (N.refOut D) (1/2) ∧
      Block.fisher (N.refOut ω) (N.refOut D) (1/2) =
        Block.fisher (N.refEnv ω) (N.refEnv D) (1/2) ∧
      (∀ᶠ δ : ℝ in 𝓝 0, Separable (ω + (δ:ℂ) • D) ∧ (ω + (δ:ℂ) • D).PosDef) := by
  exact ⟨rho z,rho w,h₁.1,h₁.2.1,h₁.2.2.1,h₁.2.2.2.1,h₁.2.2.2.2,
    h₂.1,h₂.2.1,h₂.2.2.1,h₂.2.2.2.1,h₂.2.2.2.2,rho_bell z,rho_bell w,h₄.1,h₄.2.1,
    tie_more hv h₄.2.2.1 h₄.2.2.2 h₃⟩

set_option maxHeartbeats 1200000 in
theorem boundary {p : Four → ℝ} (hp : Weights p)
    (hb : 0 < Real.sqrt (p 1)) (hc : 0 < Real.sqrt (p 2)) (hd : 0 < Real.sqrt (p 3))
    (ha : Real.sqrt (p 0) = Real.sqrt (p 1) + Real.sqrt (p 2) + Real.sqrt (p 3)) :
    ∃ ω D : Joint, IsState ω ∧ ω.PosDef ∧ Separable ω ∧
      trR ω = (2:ℂ)⁻¹ • (1:Single) ∧ trL ω = (2:ℂ)⁻¹ • (1:Single) ∧
      Dᴴ = D ∧ D.trace = 0 ∧ D ≠ 0 ∧ trR D = 0 ∧ trL D = 0 ∧
      BellDiag ω ∧ BellDiag D ∧ ((Pauli p hp).refOut ω).PosDef ∧ ((Pauli p hp).refEnv ω).PosDef ∧
      0 < Block.fisher ((Pauli p hp).refOut ω) ((Pauli p hp).refOut D) (1/2) ∧
      Block.fisher ((Pauli p hp).refOut ω) ((Pauli p hp).refOut D) (1/2) =
        Block.fisher ((Pauli p hp).refEnv ω) ((Pauli p hp).refEnv D) (1/2) ∧
      (∀ᶠ δ : ℝ in 𝓝 0, Separable (ω + (δ:ℂ) • D) ∧ (ω + (δ:ℂ) • D).PosDef) := by
  have he : amp p = amps (Real.sqrt (p 1)) (Real.sqrt (p 2)) (Real.sqrt (p 3)) := by
    funext i
    fin_cases i <;> simp [amp,amps,ha]
  have hu := scale_pos hb hc hd
  have hω := input_properties hb hc hd
  have hD := perturbation_properties hb hc hd
  have hP := paired_scores hp hb hc hd hu he
  exact combine (Pauli p hp) hω hD (stays hb hc hd) (mul_pos hu (q_pos hb hc hd)) hP

open Lean in
run_cmd do
  for n in #[``stays,``tie_more,``combine,``boundary] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end Perturb
end InfoTheory.PaperProofs.SuperactivationQubitChannels
end

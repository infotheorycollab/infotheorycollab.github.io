import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Strong
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Boundary
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Moments
namespace Broadcast
variable {X : Type} [Fintype X] (A B : Layer X) (q : X → ℝ)
abbrev Triple := ℝ × ℝ × ℝ

/-- Distortions use total block units here. -/
def lift (t : Triple) : Point := pack t.1 0 0 t.2.1 t.2.2
def slice : Set Triple := lift ⁻¹' region A B q
def project (p : Point) : Triple := (p 0 + p 1 + p 2,p 3,p 4)

theorem move {p : Point} (hp : p ∈ region A B q) : project p ∈ slice A B q := by
  obtain ⟨s,hs,h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hp
  refine ⟨s,hs,?_,?_,?_,?_,?_,h₅,h₆⟩
  · intro i
    fin_cases i
    · exact add_nonneg (add_nonneg (h₀ 0) (h₀ 1)) (h₀ 2)
    · exact le_rfl
    · exact le_rfl
    · exact h₀ 3
    · exact h₀ 4
  · change _ ≤ p 0 + p 1 + p 2 + 0
    linarith [h₀ 2]
  · change _ ≤ p 0 + p 1 + p 2 + 0
    linarith [h₀ 1]
  · change _ ≤ p 0 + p 1 + p 2 + 0 + 0
    linarith
  · change _ ≤ p 0 + p 1 + p 2 + 0 + 0
    linarith

theorem closed : IsClosed (slice A B q) := by
  apply (region_closed A B q).preimage
  apply continuous_pi
  intro i
  fin_cases i <;> simp [lift,pack] <;> fun_prop

theorem convex : Convex ℝ (slice A B q) := by
  intro x hx y hy a b ha hb he
  have e : lift (a • x + b • y) = a • lift x + b • lift y := by
    ext i
    fin_cases i <;> simp [lift,pack]
  change lift _ ∈ region A B q
  rw [e]
  exact region_convex A B q hx hy ha hb he

theorem upper : IsUpperSet (slice A B q) := by
  intro x y h hx
  apply region_upper A B q (a := lift x) _ hx
  intro i
  fin_cases i
  · exact h.1
  · exact le_rfl
  · exact le_rfl
  · exact h.2.1
  · exact h.2.2

end Broadcast

open Lean in
run_cmd do
  for n in #[``Broadcast.move, ``Broadcast.closed, ``Broadcast.convex, ``Broadcast.upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end

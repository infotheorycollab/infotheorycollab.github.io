import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.MomentHull
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Layers
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Finset
namespace Moments
variable {X : Type} [Fintype X] (A : Layer X)

/-- The true coordinate records entropy, the false coordinate records risk. -/
def privatePoint (r : X → ℝ) : X ⊕ Bool → ℝ :=
  Sum.elim r (fun b => if b then A.H r else A.e r)

def privateHull := convexHull ℝ (privatePoint A '' simplex X)

theorem private_compact : IsCompact (privateHull A) := by
  apply compact
  apply (isCompact_stdSimplex ℝ X).image
  apply continuous_pi
  rintro (x|b)
  · exact continuous_apply x
  · cases b
    · exact A.conte
    · exact A.contH

theorem private_prior {v : X ⊕ Bool → ℝ} (hv : v ∈ privateHull A) :
    prior v ∈ simplex X := by
  obtain ⟨_,w,z,hw,hz,rfl⟩ := finite.mp hv
  have he (i) : prior (z i) ∈ simplex X := by
    obtain ⟨p,hp,h⟩ := hz i
    rw [← h]
    exact hp
  have hh := (convex_stdSimplex ℝ X).sum_mem (fun i _ => hw.1 i)
    hw.2 (fun i _ => he i)
  have eq : prior (∑ i, w i • z i) = ∑ i, w i • prior (z i) := by
    ext x
    simp [prior,sum_apply]
  exact eq.symm ▸ hh

def privateValues {r : X → ℝ} (s : Split r) : Bool → ℝ :=
  fun b => if b then s.avg A.H else s.avg A.e

theorem private_iff {r : X → ℝ} {y : Bool → ℝ} :
    Sum.elim r y ∈ privateHull A ↔ ∃ s : Split r, privateValues A s = y := by
  have hp : ∀ v ∈ privatePoint A '' simplex X, prior v ∈ simplex X := by
    rintro _ ⟨p,h,rfl⟩
    exact h
  unfold privateHull
  rw [disjoint_sum hp]
  constructor
  · rintro ⟨s,f,hf,he⟩
    have eq (i) : privatePoint A (s.r i) = Sum.elim (s.r i) (f i) := by
      obtain ⟨p,_,h⟩ := hf i
      have e : p = s.r i := funext fun x => congrFun h (.inl x)
      exact e ▸ h
    refine ⟨s,?_⟩
    ext b
    rw [← he b]
    cases b
    · change (∑ i, s.w i * A.e (s.r i)) = _
      apply sum_congr rfl; intro i _; exact congrArg (s.w i * ·) (congrFun (eq i) (.inr false))
    · change (∑ i, s.w i * A.H (s.r i)) = _
      apply sum_congr rfl; intro i _; exact congrArg (s.w i * ·) (congrFun (eq i) (.inr true))
  · rintro ⟨s,rfl⟩
    refine ⟨s,fun i b => if b then A.H (s.r i) else A.e (s.r i),
      fun i => ⟨s.r i,s.rows i,rfl⟩,?_⟩
    intro b
    cases b <;> rfl

end Moments

open Lean in
run_cmd do
  for n in #[``Moments.private_compact, ``Moments.private_prior, ``Moments.private_iff] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end

import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Compression
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Splitting
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set
variable {X : Type} [Fintype X] {q : X → ℝ}

namespace Split

/-- Preserve the source and an arbitrary finite list of moments. -/
theorem preserve (s : Split q) {I : Type} [Fintype I] (z : Fin s.n → I → ℝ) :
    ∃ (t : Split q) (e : Fin t.n → Fin s.n), t.n ≤ Fintype.card X + Fintype.card I ∧
      (∀ i, t.r i = s.r (e i)) ∧
      (∀ j, ∑ i, t.w i * z (e i) j = ∑ i, s.w i * z i j) := by
  let v (i : Fin s.n) : X ⊕ I → ℝ := Sum.elim (s.r i) (z i)
  let mass : (X ⊕ I → ℝ) →ₗ[ℝ] ℝ := ∑ x : X, LinearMap.proj (Sum.inl x)
  have hm (i) : mass (v i) = 1 := by
    simpa [mass,LinearMap.sum_apply,v] using (s.rows i).2
  obtain ⟨m,h,k,e,hk,he,_⟩ := Support.compress v (fun _ => 0) s.w mass hm s.weights
  have hq : ∑ i, k i • s.r (e i) = q := by
    ext x
    simpa [Finset.sum_apply,v,s.coordinate] using congrFun he (Sum.inl x)
  let t : Split q := ⟨m,k,s.r ∘ e,hk,fun i => s.rows _,hq⟩
  refine ⟨t,e,by simpa [t] using h,fun _ => rfl,fun j => ?_⟩
  simpa [t,Finset.sum_apply,v] using congrFun he (Sum.inr j)

theorem reduce (s : Split q) (f : (X → ℝ) → ℝ) :
    ∃ t : Split q, t.n ≤ Fintype.card X ∧ t.avg f ≤ s.avg f := by
  let mass : (X → ℝ) →ₗ[ℝ] ℝ := ∑ x : X, LinearMap.proj x
  have hm (i) : mass (s.r i) = 1 := by
    simpa [mass,LinearMap.sum_apply] using (s.rows i).2
  obtain ⟨m,h,k,e,hk,he,hc⟩ := Support.compress s.r (f ∘ s.r) s.w mass hm s.weights
  exact ⟨⟨m,k,s.r ∘ e,hk,fun i => s.rows _,he.trans s.mean⟩,h,hc⟩

end Split

theorem envelope_sparse (f : (X → ℝ) → ℝ) (h : BddBelow (f '' simplex X))
    (hq : q ∈ simplex X) :
    IsGLB {t | ∃ s : Split q, s.n ≤ Fintype.card X ∧ t = s.avg f}
      (lowerConvexEnvelope f q) := by
  obtain ⟨c,hc⟩ := h
  have hb : BddBelow (range (fun s : Split q => s.avg f)) := by
    refine ⟨c,?_⟩
    rintro _ ⟨s,rfl⟩
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (show c ≤ f (s.r i) from hc ⟨_,s.rows i,rfl⟩) (s.weights.1 i))
    rwa [← Finset.sum_mul,s.weights.2,one_mul] at hh
  constructor
  · rintro _ ⟨s,_,rfl⟩
    exact csInf_le hb ⟨s,rfl⟩
  · intro b hlow
    apply le_csInf (range_nonempty_iff_nonempty.mpr ⟨Split.pure hq⟩)
    rintro _ ⟨s,rfl⟩
    obtain ⟨t,ht,he⟩ := s.reduce f
    exact (show b ≤ t.avg f from hlow ⟨t,ht,rfl⟩).trans he

open Lean in
run_cmd do
  for n in #[``Split.preserve, ``Split.reduce, ``envelope_sparse] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end

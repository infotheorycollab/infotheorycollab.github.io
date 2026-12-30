import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Cardinality
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.StructureHull
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Finset
namespace Moments
open InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Structure
variable {J : Type} [Fintype J]

/-- Exact descriptions of a compact convex hull by finite mixtures.
Use an ambient set instead of requiring a particular parametrization. -/
theorem finite {S : Set (J → ℝ)} {x : J → ℝ} :
    x ∈ convexHull ℝ S ↔ ∃ n : ℕ, ∃ (w : Fin n → ℝ) (v : Fin n → J → ℝ),
      w ∈ simplex (Fin n) ∧ (∀ i, v i ∈ S) ∧ (∑ i, w i • v i) = x := by
  constructor
  · intro hx
    have he : range (fun i : S => i.val) = S := Subtype.range_coe
    rw [← he] at hx
    obtain ⟨n,_,w,z,hw,h⟩ := sparse hx
    exact ⟨n,w,fun i => (z i).val,hw,fun i => (z i).property,h⟩
  · rintro ⟨n,w,v,hw,hv,rfl⟩
    exact (convex_convexHull ℝ S).sum_mem (fun i _ => hw.1 i) hw.2
      (fun i _ => subset_convexHull ℝ S (hv i))

theorem compact {S : Set (J → ℝ)} (h : IsCompact S) : IsCompact (convexHull ℝ S) := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp h
  have he : range (fun i : S => i.val) = S := Subtype.range_coe
  rw [← he]
  exact compact_hull continuous_subtype_val

variable {X : Type} [Fintype X]

def prior (v : X ⊕ J → ℝ) : X → ℝ := fun x => v (.inl x)
def stat (v : X ⊕ J → ℝ) : J → ℝ := fun j => v (.inr j)

theorem disjoint_sum {S : Set (X ⊕ J → ℝ)}
    (hs : ∀ v ∈ S, prior v ∈ simplex X)
    {q : X → ℝ} {y : J → ℝ} :
    Sum.elim q y ∈ convexHull ℝ S ↔
    ∃ (s : Split q) (f : Fin s.n → J → ℝ),
      (∀ i, Sum.elim (s.r i) (f i) ∈ S) ∧ ∀ j, ∑ i, s.w i * f i j = y j := by
  rw [finite]
  constructor
  · rintro ⟨n,w,v,hw,hv,he⟩
    have hm : ∑ i, w i • prior (v i) = q := by
      ext x
      simpa [sum_apply,prior] using congrFun he (.inl x)
    refine ⟨⟨n,w,fun i => prior (v i),hw,fun i => hs _ (hv i),hm⟩,
      fun i => stat (v i),fun i => ?_,fun j => ?_⟩
    · have hh : Sum.elim (prior (v i)) (stat (v i)) = v i := by
        ext j
        cases j <;> rfl
      exact hh.symm ▸ hv i
    · simpa [sum_apply,stat] using congrFun he (.inr j)
  · rintro ⟨s,f,hf,he⟩
    refine ⟨s.n,s.w,fun i => Sum.elim (s.r i) (f i),s.weights,hf,?_⟩
    ext j
    cases j with
    | inl x => simpa [sum_apply] using s.coordinate x
    | inr j => simpa [sum_apply] using he j

end Moments

open Lean in
run_cmd do
  for n in #[``Moments.finite, ``Moments.compact, ``Moments.disjoint_sum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end

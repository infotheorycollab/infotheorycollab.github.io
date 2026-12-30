import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupTable

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology Finset
open scoped Classical

namespace Cosets
variable {n : ℕ} (T : Cosets n) (A B : Finset (Fin n))

/-- Joint label of the B-view conditional on the A-view. The range of
the label is independent of the conditioning value. -/
abbrev Residual := {v : T.View B // ∃ g, T.view A g = T.view A 1 ∧ T.view B g = v}

instance residual_nonempty : Nonempty (T.Residual A B) := ⟨⟨_,1,rfl,rfl⟩⟩

def residual (g : T.G) : T.Residual A B :=
  ⟨_, (T.rep A (T.view A g))⁻¹ * g, by
    let r := T.rep A (T.view A g)
    have e : T.view A g = T.view A r := (T.rep_view _ _).symm
    simpa [r] using (T.view_left (A:=A) r⁻¹ g r).mpr e, rfl⟩

lemma residual_eq {g h : T.G} (hv : T.view A g = T.view A h) :
    T.residual A B g = T.residual A B h ↔ T.view B g = T.view B h := by
  rw [Subtype.ext_iff]
  change T.view B ((T.rep A (T.view A g))⁻¹ * g) =
    T.view B ((T.rep A (T.view A h))⁻¹ * h) ↔ _
  rw [hv,T.view_left]

lemma residual_surj : Function.Surjective (fun g => (T.view A g,T.residual A B g)) := by
  rintro ⟨v,⟨_,g,hg,rfl⟩⟩
  let r := T.rep A v
  have he : T.view A (r*g) = v := by
    simpa [r,T.rep_view] using (T.view_left (A:=A) r g 1).mpr hg
  refine ⟨r*g,Prod.ext he (Subtype.ext ?_)⟩
  change T.view B ((T.rep A (T.view A (r*g)))⁻¹ * (r*g)) = T.view B g
  rw [he]
  simp [r]

lemma residual_bits (h : A ⊆ B) : bits (T.Residual A B) = T.rank B - T.rank A := by
  have e := card_transfer (T.view B) (fun g => (T.view A g,T.residual A B g))
    (T.view_onto _) (T.residual_surj _ _) (by
      intro g k
      rw [Prod.mk.injEq]
      constructor
      · intro he
        have hv : T.view A g = T.view A k := T.view_eq.mpr
          (fun i hi => T.view_eq.mp he i (h hi))
        exact ⟨hv,(T.residual_eq _ _ hv).mpr he⟩
      exact fun ⟨hv,hh⟩ => (T.residual_eq _ _ hv).mp hh)
  have eq : T.rank B = bits (T.View A × T.Residual A B) := by
    unfold rank bits
    rw [e]
  rw [eq,bits_prod]
  unfold rank
  ring

end Cosets

open Lean in
run_cmd do
  for n in #[``Cosets.residual_bits] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end

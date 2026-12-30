import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.RateMinimum
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Moments
namespace Broadcast
variable {X : Type} [Fintype X] (A B : Layer X) {q : X → ℝ}
    (s : Split q) (b c : ∀ i, Split (s.r i)) {R D F : ℝ}

theorem from_tree (hr : max (A.common s) (B.common s) + A.priv s b + B.priv s c ≤ R)
    (hD : A.distortion s b ≤ D) (hF : B.distortion s c ≤ F) (hd : 0 ≤ D) (hf : 0 ≤ F) :
    R ∈ rates A B q D F := by
  let t : Tree q := ⟨s,b,c⟩
  have ha := A.common_nonneg s
  have h₁ := A.priv_nonneg s b
  have h₂ := B.priv_nonneg s c
  have hu := le_max_left (A.common s) (B.common s)
  have hv := le_max_right (A.common s) (B.common s)
  have h₀ : 0 ≤ R := by linarith
  change pack R 0 0 D F ∈ region A B q
  refine ⟨profile A B t,(body_iff A B).mpr ⟨t,rfl⟩,(meets_iff A B t _).mpr
    ⟨?_,?_,hD,hF⟩⟩
  · intro i
    fin_cases i <;> simp [pack,h₀,hd,hf]
  · change RateLP.feasible (A.common s + A.priv s b) (B.common s + B.priv s c)
      (max (A.common s) (B.common s) + A.priv s b + B.priv s c) R 0 0
    exact ⟨h₀,le_rfl,le_rfl,by linarith,by linarith,by linarith⟩

theorem common_only (ha : A.common s ≤ R) (hb : B.common s ≤ R)
    (hD : s.avg A.e ≤ D) (hF : s.avg B.e ≤ F) (hd : 0 ≤ D) (hf : 0 ≤ F) :
    R ∈ rates A B q D F := by
  let u := fun i => Split.pure (s.rows i)
  apply from_tree A B s u u _ _ _ hd hf
  · simpa [u,Layer.priv,Split.avg_pure] using max_le ha hb
  · simp only [u,Layer.distortion,Split.avg_pure]; exact hD
  · simp only [u,Layer.distortion,Split.avg_pure]; exact hF

theorem private_only (ha : A.common s ≤ R)
    (hD : s.avg A.e ≤ D) (hF : B.e q ≤ F) (hd : 0 ≤ D) (hf : 0 ≤ F) :
    R ∈ rates A B q D F := by
  apply from_tree A B (Split.pure s.own) (fun _ => s) (fun _ => Split.pure s.own) _ _ _ hd hf
  · simp only [Layer.common,Split.avg_pure,sub_self,max_self,Layer.priv,zero_add]
    change (∑ i : Fin 1, (1:ℝ) * (A.H q - s.avg A.H)) +
      (∑ i : Fin 1, (1:ℝ) * (B.H q - (Split.pure s.own).avg B.H)) ≤ R
    simpa [Layer.common,Split.avg_pure] using ha
  · change (∑ i : Fin 1, (1:ℝ)*s.avg A.e) ≤ D
    simpa using hD
  · change (∑ i : Fin 1, (1:ℝ)*(Split.pure s.own).avg B.e) ≤ F
    simpa [Split.avg_pure] using hF

end Broadcast

open Lean in
run_cmd do
  for n in #[``Broadcast.from_tree, ``Broadcast.common_only, ``Broadcast.private_only] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end

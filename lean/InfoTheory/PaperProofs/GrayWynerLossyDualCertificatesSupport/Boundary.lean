import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Quadrant
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Order.UpperLower
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set

namespace Boundary

private theorem slope {s u a : ℝ} (h : ∀ k : ℝ, 0 ≤ k → u < s+k*a) :
    0 ≤ a := by
  by_contra! ha
  have hh := h (max 0 ((u-s)/a)) (le_max_left _ _)
  have hm := mul_le_mul_of_nonpos_right (le_max_right 0 ((u-s)/a)) ha.le
  rw [div_mul_cancel₀ _ ha.ne] at hm
  linarith

/-- Separation for the Heegard--Berger slice, measured in total distortion
coordinates. Feasibility at the specified distortion pair suffices even if
zero distortion is impossible. -/
theorem separate {E : Set (ℝ × ℝ × ℝ)} {R r D F : ℝ}
    (hc : Convex ℝ E) (hcl : IsClosed E) (hu : IsUpperSet E)
    (hp : (R,D,F) ∈ E) (hr : (r,D,F) ∉ E) (hlt : r < R) :
    ∃ a b t : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ r < t ∧
      ∀ p ∈ E, t + a*D + b*F ≤ p.1 + a*p.2.1 + b*p.2.2 := by
  obtain ⟨f,u,hf,hE⟩ := geometric_hahn_banach_point_closed hc hcl hr
  let c := f (1,0,0)
  let v := f (0,1,0)
  let w := f (0,0,1)
  have lin (x y z : ℝ) : f (x,y,z) = x*c + y*v + z*w := by
    have he : (x,y,z) = x • ((1,0,0) : ℝ × ℝ × ℝ) + y • ((0,1,0) : ℝ × ℝ × ℝ) +
        z • ((0,0,1) : ℝ × ℝ × ℝ) := by simp
    rw [he,map_add,map_add,map_smul,map_smul,map_smul]
    rfl
  rw [lin] at hf
  have ht := hE _ hp
  rw [lin] at ht
  have hc' : 0 < c := by
    by_contra! h
    linarith [mul_le_mul_of_nonpos_right hlt.le h]
  have hv : 0 ≤ v := by
    apply slope (s := R*c+D*v+F*w) (u := u)
    intro k hk
    have h := hE (R,D+k,F) (hu (a := (R,D,F))
      ⟨le_rfl,le_add_of_nonneg_right hk,le_rfl⟩ hp)
    rw [lin] at h
    linarith
  have hw : 0 ≤ w := by
    apply slope (s := R*c+D*v+F*w) (u := u)
    intro k hk
    have h := hE (R,D,F+k) (hu (a := (R,D,F))
      ⟨le_rfl,le_rfl,le_add_of_nonneg_right hk⟩ hp)
    rw [lin] at h
    linarith
  refine ⟨v/c,w/c,(u-D*v-F*w)/c,div_nonneg hv hc'.le,div_nonneg hw hc'.le,
    (lt_div_iff₀ hc').mpr (by linarith),?_⟩
  rintro ⟨x,y,z⟩ h
  have he := hE _ h
  rw [lin] at he
  change (u-D*v-F*w)/c + v/c*D + w/c*F ≤ x + v/c*y + w/c*z
  field_simp
  linarith

/-- Dual formula abstracted over the support function of the rate slice. -/
theorem rate_lub {E : Set (ℝ × ℝ × ℝ)} {R D F : ℝ} {g : ℝ → ℝ → ℝ}
    (hc : Convex ℝ E) (hcl : IsClosed E) (hu : IsUpperSet E)
    (hp : (R,D,F) ∈ E) (hm : ∀ r, (r,D,F) ∈ E → R ≤ r)
    (hg : ∀ a b, 0 ≤ a → 0 ≤ b →
      IsGLB ((fun p : ℝ × ℝ × ℝ => p.1 + a*p.2.1 + b*p.2.2) '' E) (g a b)) :
    IsLUB {t | ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ t = g a b - a*D - b*F} R := by
  constructor
  · rintro _ ⟨a,b,ha,hb,rfl⟩
    have h : g a b ≤ R+a*D+b*F := (hg a b ha hb).1 ⟨_,hp,rfl⟩
    linarith
  · intro r hr
    by_contra! hl
    obtain ⟨a,b,t,ha,hb,ht,h⟩ := separate hc hcl hu hp (fun h => hl.not_ge (hm _ h)) hl
    have h₁ : t+a*D+b*F ≤ g a b := by
      apply (hg a b ha hb).2
      rintro _ ⟨p,hp',rfl⟩
      exact h p hp'
    have h₂ : g a b - a*D - b*F ≤ r := hr ⟨a,b,ha,hb,rfl⟩
    linarith

end Boundary

open Lean in
run_cmd do
  for n in #[``Boundary.separate, ``Boundary.rate_lub] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end

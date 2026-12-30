import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.RivalCost
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

structure AngularMass (F : ℝ → ℝ) : Prop where
  pos : ∀ t, 0 ≤ t → t ≤ π → 0 ≤ F t
  full : F π = 1
  add : ∀ a b, 0 ≤ a → 0 ≤ b → a+b ≤ π → F (a+b) = F a+F b

variable {F : ℝ → ℝ}

theorem AngularMass.mono (h : AngularMass F) {x y : ℝ}
    (hx : 0 ≤ x) (hy : y ≤ π) (hxy : x ≤ y) : F x ≤ F y := by
  have he := h.add x (y-x) hx (by linarith) (by linarith)
  rw [show x+(y-x)=y by ring] at he
  linarith [h.pos (y-x) (by linarith) (by linarith)]

theorem AngularMass.nsmul (h : AngularMass F) (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (hn : n*t ≤ π) : F (n*t) = n*F t := by
  induction n with
  | zero =>
    have he := h.add 0 0 le_rfl le_rfl (by linarith [pi_pos])
    rw [add_zero] at he
    simp only [Nat.cast_zero,zero_mul]
    linarith
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hn ⊢
    rw [h.add _ _ (by positivity) ht hn,ih (by linarith)]
    ring

theorem AngularMass.lower (h : AngularMass F) {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ π) :
    x/π ≤ F x := by
  by_contra! hbad
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(x/π-F x))
  have hd := sub_pos.mpr hbad
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  let k := ⌊(n:ℝ)*(x/π)⌋₊
  have hk : (k:ℝ) ≤ n*(x/π) := Nat.floor_le (by have := pi_pos; positivity)
  have hl : (k:ℝ)*(π/n) ≤ x := by
    rw [← mul_div_assoc,div_le_iff₀ hn']
    rw [← mul_div_assoc,le_div_iff₀ pi_pos] at hk
    linarith
  have he : (n:ℝ)*(π/n) = π := by field_simp
  have hf := h.nsmul n (show 0 ≤ π/n by positivity) he.le
  rw [he,h.full] at hf
  have hg := h.mono (show 0 ≤ (k:ℝ)*(π/n) by positivity) hy hl
  rw [h.nsmul k (by positivity) (hl.trans hy)] at hg
  have hu : (n:ℝ)*(x/π) < k+1 := Nat.lt_floor_add_one _
  rw [div_lt_iff₀ hd] at hn
  linarith only [hn,hu,mul_le_mul_of_nonneg_left hg hn'.le,
    congrArg (fun a : ℝ => (k:ℝ)*a) hf]

theorem AngularMass.formula (h : AngularMass F) {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ π) :
    F x = x/π := by
  refine le_antisymm ?_ (h.lower hx hy)
  have he := h.add x (π-x) hx (by linarith) (by linarith)
  rw [show x+(π-x)=π by ring,h.full] at he
  have hh := h.lower (x:=π-x) (by linarith) (by linarith)
  rw [sub_div,div_self pi_pos.ne'] at hh
  linarith

end
open Lean Elab Command in
run_cmd do
  for result in #[``AngularMass.nsmul,``AngularMass.formula,``AngularMass.mono,
    ``AngularMass.lower] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open scoped InnerProductSpace
open Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem pair_isometry {x y u v : E} (hx : ‖x‖ = ‖u‖) (hy : ‖y‖ = ‖v‖)
    (hxy : ⟪x,y⟫_ℝ = ⟪u,v⟫_ℝ) :
    ∃ f : E ≃ₗᵢ[ℝ] E, f x = u ∧ f y = v := by
  let f := (ℝ ∙ (x-u))ᗮ.reflection
  have hf : f x = u := reflection_sub hx
  let g := (ℝ ∙ (f y-v))ᗮ.reflection
  have hg : g (f y) = v := reflection_sub ((f.norm_map y).trans hy)
  have hu : g u = u := by
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_left,inner_sub_right,sub_eq_zero]
    calc
      _ = ⟪f x,f y⟫_ℝ := by rw [hf]
      _ = _ := (f.inner_map_map x y).trans hxy
  exact ⟨f.trans g,by change g (f x) = u; rw [hf,hu],hg⟩

structure PlanePair (x y : E) : Prop where
  left : ‖x‖ = 1
  right : ‖y‖ = 1
  orth : ⟪x,y⟫_ℝ = 0

def planePoint (x y : E) (t : ℝ) := cos t • x + sin t • y

theorem plane_zero (x y : E) : planePoint x y 0 = x := by simp [planePoint]
theorem plane_pi (x y : E) : planePoint x y π = -x := by simp [planePoint]

theorem plane_inner {x y : E} (h : PlanePair x y) (a b : ℝ) :
    ⟪planePoint x y a,planePoint x y b⟫_ℝ = cos (a-b) := by
  have hy : ⟪y,x⟫_ℝ = 0 := (real_inner_comm _ _).trans h.orth
  simp [planePoint,inner_add_left,inner_add_right,real_inner_smul_left,inner_smul_right,
    real_inner_self_eq_norm_sq,h.left,h.right,h.orth,hy,cos_sub]
  <;> ring

theorem plane_unit {x y : E} (h : PlanePair x y) (t : ℝ) :
    ‖planePoint x y t‖ = 1 := by
  have he := plane_inner h t t
  rw [real_inner_self_eq_norm_sq,sub_self,cos_zero] at he
  nlinarith [norm_nonneg (planePoint x y t)]

theorem plane_split (x y : E) (a b : ℝ) :
    sin (a+b) • planePoint x y a =
      sin b • x + sin a • planePoint x y (a+b) := by
  unfold planePoint
  rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,← add_assoc,← add_smul]
  have hc : sin (a+b) * cos a = sin b + sin a * cos (a+b) := by
    rw [sin_add,cos_add]
    linear_combination sin b * sin_sq_add_cos_sq a
  rw [hc,mul_comm (sin (a+b)) (sin a)]

theorem plane_of_inner {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {t : ℝ} (ht : 0 < t) (ht' : t < π) (he : ⟪x,y⟫_ℝ = cos t) :
    ∃ z, PlanePair x z ∧ planePoint x z t = y := by
  let z := (sin t)⁻¹ • (y - cos t • x)
  have hs := sin_pos_of_pos_of_lt_pi ht ht'
  have hz : ⟪x,z⟫_ℝ = 0 := by
    simp [z,inner_smul_right,inner_sub_right,he,real_inner_self_eq_norm_sq,hx]
  have hp : planePoint x z t = y := by
    rw [planePoint,show sin t • z = y - cos t • x from smul_inv_smul₀ hs.ne' _]
    abel
  have hz' : ‖z‖ = 1 := by
    have hu := congrArg (fun w : E => ⟪w,w⟫_ℝ) hp
    have hh : ⟪z,x⟫_ℝ = 0 := (real_inner_comm _ _).trans hz
    simp only [planePoint,inner_add_left,inner_add_right,real_inner_smul_left,inner_smul_right,
      real_inner_self_eq_norm_sq,hx,hy,hz,hh] at hu
    have h₁ : sin t ^ 2 * (‖z‖^2 - 1) = 0 := by linarith [sin_sq_add_cos_sq t]
    have h₂ := (mul_eq_zero.mp h₁).resolve_left (pow_ne_zero _ hs.ne')
    nlinarith [norm_nonneg z]
  exact ⟨z,⟨hx,hz',hz⟩,hp⟩

end
open Lean Elab Command in
run_cmd do
  for result in #[``pair_isometry,``plane_inner,``plane_unit,``plane_split,``plane_of_inner,
    ``plane_zero,``plane_pi] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

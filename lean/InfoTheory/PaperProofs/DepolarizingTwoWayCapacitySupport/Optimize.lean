import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Capacity
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT

def cubeRoot (x : ℝ) := x ^ ((3:ℝ)⁻¹)
def constant (p : ℝ) := cubeRoot (log 2/(4*p^2))
def optimum (p a : ℝ) := 3*cubeRoot (a*log 2/(4*p^2))
def overlapCost (p a t : ℝ) := 2*t + √(a*log 2/(2*t))/p
def overlapCosts (p a : ℝ) := overlapCost p a '' Set.Ioi 0
variable {p t a : ℝ}

theorem cubeRoot_pow (ha : 0 ≤ a) : cubeRoot a ^ 3 = a := by
  simpa only [cubeRoot,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow ha (by decide : (3:ℕ) ≠ 0)

theorem optimum_scale (p : ℝ) (ha : 0 ≤ a) :
    optimum p a = 3*constant p*cubeRoot a := by
  unfold optimum constant cubeRoot
  rw [mul_div_assoc,Real.mul_rpow ha (by positivity)]
  ring

theorem overlapCost_lower (hp : 0 < p) (ha : 0 ≤ a) (ht : 0 < t) :
    optimum p a ≤ overlapCost p a t := by
  let y := √(a*log 2/(2*t))/p
  have hy : 0 ≤ y := by unfold y;positivity
  have he : (2*t)*y^2 = 4*(a*log 2/(4*p^2)) := by
    unfold y
    rw [div_pow,Real.sq_sqrt (by positivity)]
    field_simp
    <;> ring
  change 3*cubeRoot _ ≤ 2*t+y
  by_contra! hh
  have h₁ := pow_lt_pow_left₀ hh (by positivity) (by decide : (3:ℕ) ≠ 0)
  rw [mul_pow (3:ℝ),cubeRoot_pow (by positivity)] at h₁
  have h₂ : 0 ≤ (2*t-y/2)^2 * (2*t+4*y) := by positivity
  linarith only [h₁,h₂,he]

theorem overlapCost_attained (hp : 0 < p) (ha : 0 < a) :
    ∃ t > 0, overlapCost p a t = optimum p a := by
  let u := cubeRoot (a*log 2/(4*p^2))
  have hu : 0 < u := by unfold u cubeRoot;positivity
  have he : u^3 = a*log 2/(4*p^2) := cubeRoot_pow (by positivity)
  have hs : √(a*log 2/(2*(u/2))) = 2*u*p := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    field_simp at he ⊢
    linarith only [he]
  refine ⟨u/2,by positivity,?_⟩
  change 2*(u/2)+√(a*log 2/(2*(u/2)))/p = 3*u
  rw [hs,mul_div_cancel_right₀ _ hp.ne']
  ring

theorem overlapCost_glb (hp : 0 < p) (ha : 0 ≤ a) : IsGLB (overlapCosts p a) (optimum p a) := by
  constructor
  · rintro x ⟨t,ht,rfl⟩
    exact overlapCost_lower hp ha ht
  intro y hy
  rcases ha.eq_or_lt with h|h
  · subst a
    have hz : optimum p 0 = 0 := by
      simp [optimum,cubeRoot,Real.zero_rpow (by norm_num : (3:ℝ)⁻¹ ≠ 0)]
    rw [hz]
    by_contra! hh
    have hu := hy (show overlapCost p 0 (y/4) ∈ overlapCosts p 0 from ⟨_,by change 0 < y/4;positivity,rfl⟩)
    simp [overlapCost] at hu
    linarith
  obtain ⟨t,ht,he⟩ := overlapCost_attained hp h
  exact hy ⟨t,ht,he⟩

theorem overlapCost_inf (hp : 0 < p) (ha : 0 ≤ a) : sInf (overlapCosts p a) = optimum p a :=
  (overlapCost_glb hp ha).csInf_eq ⟨_,1,show (0:ℝ) < 1 from zero_lt_one,rfl⟩

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.cubeRoot_pow, ``PPT.optimum_scale, ``PPT.overlapCost_lower, ``PPT.overlapCost_attained, ``PPT.overlapCost_glb, ``PPT.overlapCost_inf] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end

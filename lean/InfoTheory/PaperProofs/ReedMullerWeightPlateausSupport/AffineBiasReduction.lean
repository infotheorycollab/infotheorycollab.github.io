import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.AffineTemplateBias
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ReedMullerBiasSet
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.AffineOutputLaw

/-! The affine-fiber reduction behind the level-`d-1` exact coefficient. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open CssStabilizerGvBarriers ReedMullerGeneralDmc

private abbrev Word (m : ℕ) := BitVector m → ZMod 2

theorem affineCoefficient_stabilizer_dual {m n : ℕ}
    (G : Word m) (L : BitVector m →ₗ[ZMod 2] BitVector n) (b : BitVector n)
    {y₀ : BitVector m} (h₀ : L y₀+b = 0) :
    templateStabilizer (affineZTemplate G (fun y => L y+b)) = bitDual (LinearMap.range L) := by
  rw [affineZTemplate_stabilizer]
  ext z
  rw [LinearMap.mem_ker,mem_bitDual_iff]
  constructor
  · intro hz _ hu
    obtain ⟨y,rfl⟩ := LinearMap.mem_range.1 hu
    have h := congrFun hz (y+y₀)
    change z ⬝ᵥ (L (y+y₀)+b) = 0 at h
    rw [map_add,add_assoc,h₀,add_zero,dotProduct_comm] at h
    exact h
  · intro hz
    funext y
    change z ⬝ᵥ (L y+b) = 0
    have hEq : L (y-y₀) = L y+b := by
      calc
        _ = L (y-y₀)+(L y₀+b) := by rw [h₀,add_zero]
        _ = _ := by rw [← add_assoc,map_sub,sub_add_cancel]
    rw [← hEq,dotProduct_comm]
    exact hz _ (LinearMap.mem_range_self L _)

private theorem positive_affine_template_has_zero_fiber {m n : ℕ}
    (G : Word m) (L : BitVector m →ₗ[ZMod 2] BitVector n) (b : BitVector n)
    (hBias : 0 < booleanBias
      (fun p : BitVector m × BitVector n => affineZTemplate G (fun y => L y+b) p.1 p.2)) :
    ∃ y, L y+b = 0 := by
  classical
  by_contra! h
  rw [affineZTemplate_bias] at hBias
  simp only [h,ite_false,Finset.sum_const_zero,zero_div,lt_irrefl] at hBias

/-- With positive signed bias, an affine-in-`z` template can be
restricted to the affine common-zero fiber of its coefficient map.
Its signed bias is multiplied by exactly two to the effective
codimension. Degree at most `d` is preserved on the fiber. -/
theorem affine_template_bias_doubling {m n d : ℕ}
    {G : Word m} (hG : G ∈ reedMullerCode m d)
    (L : BitVector m →ₗ[ZMod 2] BitVector n) (b : BitVector n) {β : ℝ}
    (hβ : 0 < β)
    (hBias : booleanBias
      (fun p : BitVector m × BitVector n => affineZTemplate G (fun y => L y+b) p.1 p.2) = β) :
    (2:ℝ)^(n-Module.finrank (ZMod 2) (templateStabilizer (affineZTemplate G (fun y => L y+b))))*β
      ∈ reedMullerBiasSet d := by
  classical
  obtain ⟨y₀,hy₀⟩ := positive_affine_template_has_zero_fiber G L b (hBias.symm ▸ hβ)
  have hDim : Module.finrank (ZMod 2) (LinearMap.range L) ≤ n := by
    simpa using Submodule.finrank_le (LinearMap.range L)
  rw [affineCoefficient_stabilizer_dual G L b hy₀,bitDual_dim,Nat.sub_sub_self hDim,
    ← hBias,affineZTemplate_scaled_bias G L b hy₀]
  let dim := Module.finrank (ZMod 2) L.ker
  let e : BitVector dim ≃ₗ[ZMod 2] L.ker := (Module.finBasis (ZMod 2) L.ker).equivFun.symm
  let q : BitVector dim →ₗ[ZMod 2] BitVector m := L.ker.subtype.comp e.toLinearMap
  let H : Word dim := fun x => G (q x+y₀)
  have hCode : H ∈ reedMullerCode dim d :=
    reedMullerCode_comp_linear_dimensions (reedMullerCode_comp_translate hG y₀) q
  have hEq : H = fun x => G (y₀+(e x).val) := by
    funext x
    change G ((e x).val+y₀) = _
    rw [add_comm]
  refine ⟨dim,H,hCode,?_⟩
  rw [hEq]
  unfold booleanBias
  dsimp only
  congr 1
  · exact e.toEquiv.sum_comp (fun v : L.ker => signChar (G (y₀ + v.val)))
  · exact_mod_cast Fintype.card_congr e.toEquiv

open Lean in
run_cmd do
  for name in #[``affineCoefficient_stabilizer_dual, ``affine_template_bias_doubling] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus

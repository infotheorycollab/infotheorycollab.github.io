import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.TemplateShift

/-! Fourier averaging over the high-cost variables of an affine-in-z
template and the affine common-zero fiber of its coefficient forms. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Finset
open scoped BigOperators Classical
open CssStabilizerGvBarriers

noncomputable def affineZTemplate {Y : Type*} {n : ℕ}
    (G : Y → ZMod 2) (P : Y → BitVector n) (y : Y) (z : BitVector n) : ZMod 2 :=
  G y + z ⬝ᵥ P y

noncomputable def templateCoefficientMap {Y : Type*} {n : ℕ}
    (P : Y → BitVector n) : BitVector n →ₗ[ZMod 2] (Y → ZMod 2) where
  toFun v := fun y => v ⬝ᵥ P y
  map_add' v w := by ext y; exact add_dotProduct v w (P y)
  map_smul' a v := by ext y; exact smul_dotProduct a v (P y)

theorem affineZTemplate_stabilizer {Y : Type*} {n : ℕ}
    (G : Y → ZMod 2) (P : Y → BitVector n) :
    templateStabilizer (affineZTemplate G P) = LinearMap.ker (templateCoefficientMap P) := by
  ext v
  constructor
  · intro hv
    apply LinearMap.mem_ker.2
    funext y
    have h : affineZTemplate G P y (0+v) = affineZTemplate G P y 0 := hv y 0
    simpa [affineZTemplate, templateCoefficientMap] using h
  · intro hv y z
    have h : v ⬝ᵥ P y = 0 := congrFun (LinearMap.mem_ker.1 hv) y
    simp [affineZTemplate, add_dotProduct, h]

private theorem bitDual_top_eq_bot (n : ℕ) : bitDual (⊤ : BitSubspace n) = ⊥ := by
  ext w
  rw [mem_bitDual_iff, Submodule.mem_bot]
  refine ⟨fun hw => ?_, by rintro rfl; simp⟩
  ext i
  simpa using hw (Pi.single i 1) Submodule.mem_top

theorem affineZTemplate_bias {Y : Type*} [Fintype Y] {n : ℕ}
    (G : Y → ZMod 2) (P : Y → BitVector n) :
    booleanBias (fun p : Y × BitVector n => affineZTemplate G P p.1 p.2) =
      (∑ y, if P y = 0 then signChar (G y) else 0) / Fintype.card Y := by
  classical
  have hcard : Fintype.card (⊤ : BitSubspace n) = Fintype.card (BitVector n) :=
    Fintype.card_congr (Equiv.Set.univ (BitVector n))
  have hsum (x : BitVector n) :
      (∑ z : BitVector n, signChar (z ⬝ᵥ x)) = if x=0 then Fintype.card (BitVector n) else 0 := by
    have h := sum_signChar_dot (⊤ : BitSubspace n) x
    rw [bitDual_top_eq_bot, Submodule.mem_bot, hcard] at h
    let eTop : BitVector n ≃ (⊤ : BitSubspace n) :=
      { toFun := fun v => ⟨v, Submodule.mem_top⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Fintype.sum_equiv eTop (fun z => signChar (z ⬝ᵥ x))
      (fun u : (⊤ : BitSubspace n) => signChar (u.val ⬝ᵥ x)) (fun _ => rfl)).trans
      (by convert h using 1; split_ifs <;> simp)
  have hprod (y : Y) :
      (∑ z : BitVector n, signChar (affineZTemplate G P y z)) =
        (if P y=0 then signChar (G y) else 0) * Fintype.card (BitVector n) := by
    simp only [affineZTemplate, signChar_add, ← Finset.mul_sum, hsum]
    split_ifs <;> ring
  have hv : (Fintype.card (BitVector n):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold booleanBias
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  simp_rw [hprod, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ hv

private def affineZeroFiberEquiv {m n : ℕ}
    (L : BitVector m →ₗ[ZMod 2] BitVector n) (b : BitVector n)
    (y₀ : BitVector m) (h₀ : L y₀ + b = 0) :
    L.ker ≃ {y : BitVector m // L y + b = 0} where
  toFun v := ⟨y₀+v.val, by rw [map_add, LinearMap.mem_ker.1 v.property, add_zero, h₀]⟩
  invFun y := ⟨y.val-y₀, by
    apply LinearMap.mem_ker.2
    rw [map_sub]
    exact sub_eq_zero.2 (add_right_cancel (y.property.trans h₀.symm))⟩
  left_inv v := Subtype.ext (add_sub_cancel_left y₀ v.val)
  right_inv y := Subtype.ext (add_sub_cancel y₀ y.val)

theorem affineZTemplate_scaled_bias {m n : ℕ}
    (G : BitVector m → ZMod 2) (L : BitVector m →ₗ[ZMod 2] BitVector n)
    (b : BitVector n) {y₀ : BitVector m} (h₀ : L y₀ + b = 0) :
    (2:ℝ)^Module.finrank (ZMod 2) (LinearMap.range L) *
      booleanBias (fun p : BitVector m × BitVector n => affineZTemplate G (fun y => L y + b) p.1 p.2)
      = booleanBias (fun v : L.ker => G (y₀+v.val)) := by
  classical
  rw [affineZTemplate_bias]
  have hsum :
      (∑ y, if L y + b = 0 then signChar (G y) else 0) = ∑ v : L.ker, signChar (G (y₀+v.val)) := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun v _ => y₀ + v.val) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro v _
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [map_add, LinearMap.mem_ker.1 v.property, add_zero, h₀]⟩
    · intro u _ v _ huv
      exact Subtype.ext (add_left_cancel huv)
    · intro y hy
      have hy0 := (Finset.mem_filter.1 hy).2
      refine ⟨⟨y - y₀, LinearMap.mem_ker.2 (by rw [map_sub]; exact sub_eq_zero.2 (add_right_cancel (hy0.trans h₀.symm)))⟩,
        Finset.mem_univ _, add_sub_cancel y₀ y⟩
  rw [hsum]
  unfold booleanBias
  have hrank := L.finrank_range_add_finrank_ker
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrank
  have hcard : (Fintype.card L.ker : ℝ) = (2:ℝ)^Module.finrank (ZMod 2) L.ker := by
    exact_mod_cast ((Nat.card_eq_fintype_card (α := L.ker)).symm.trans (bitSubspace_card L.ker))
  rw [show Fintype.card (BitVector m) = 2^m by simp [BitVector,Fintype.card_fun,ZMod.card]]
  push_cast
  have hlen : (2:ℝ)^m = (2:ℝ)^Module.finrank (ZMod 2) (LinearMap.range L) *
      (2:ℝ)^Module.finrank (ZMod 2) L.ker := by
    rw [← pow_add,hrank]
  rw [hlen, hcard]
  have h₁ : (2:ℝ)^Module.finrank (ZMod 2) (LinearMap.range L) ≠ 0 := by positivity
  have h₂ : (2:ℝ)^Module.finrank (ZMod 2) L.ker ≠ 0 := by positivity
  field_simp [h₁,h₂] <;> ring

open Lean in
run_cmd do
  for name in #[``affineZTemplate_stabilizer, ``affineZTemplate_bias, ``affineZTemplate_scaled_bias] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus

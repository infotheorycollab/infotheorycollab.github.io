import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.BiasFactors
import Mathlib.LinearAlgebra.Projection

/-! Translation of a template and faithful substitution modulo its
translation stabilizer. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Finset
open scoped BigOperators
open CssStabilizerGvBarriers

def templateStabilizer {Y : Type*} {n : ℕ} (H : Y → BitVector n → ZMod 2) :
    BitSubspace n where
  carrier := {v | ∀ y z, H y (z+v) = H y z}
  add_mem' := by
    intro u v hu hv y z
    rw [← add_assoc, hv, hu]
  zero_mem' := by
    intro y z
    rw [add_zero]
  smul_mem' := by
    intro a v hv y z
    fin_cases a
    · change H y (z+(0:ZMod 2) • v) = H y z
      rw [zero_smul, add_zero]
    · change H y (z+(1:ZMod 2) • v) = H y z
      rw [one_smul]
      exact hv y z

private theorem mem_templateStabilizer_iff {Y : Type*} {n : ℕ}
    {H : Y → BitVector n → ZMod 2} {v : BitVector n} :
    v ∈ templateStabilizer H ↔ ∀ y z, H y (z+v) = H y z := Iff.rfl

/-- A complement supplies shift coordinates and a compression map whose
kernel consists of the translations that preserve the template. -/
theorem template_shift_coordinates {Y : Type*} {n : ℕ} (H : Y → BitVector n → ZMod 2) :
    let e := n-Module.finrank (ZMod 2) (templateStabilizer H)
    ∃ (T : BitVector e →ₗ[ZMod 2] BitVector n) (M : BitVector n →ₗ[ZMod 2] BitVector e),
      Function.Injective T ∧ Disjoint (LinearMap.range T) (templateStabilizer H) ∧
      LinearMap.ker M = templateStabilizer H := by
  let K := templateStabilizer H
  obtain ⟨V,hV⟩ := K.exists_isCompl
  have hdim := Submodule.finrank_add_eq_of_isCompl hV
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
  have hVdim : Module.finrank (ZMod 2) V = n-Module.finrank (ZMod 2) K := by omega
  let eV := (Module.finBasisOfFinrankEq (ZMod 2) V hVdim).equivFun
  refine ⟨V.subtype.comp eV.symm.toLinearMap, eV.toLinearMap.comp (V.projectionOnto K hV.symm),
    V.subtype_injective.comp eV.symm.injective, ?_, ?_⟩
  · exact hV.disjoint.symm.mono_left (by
      rintro x ⟨v,rfl⟩
      exact (eV.symm v).property)
  · rw [LinearMap.ker_comp_of_ker_eq_bot _ eV.ker, Submodule.ker_projectionOnto]

def shiftedTemplate {Y U : Type*} {n e : ℕ}
    (H : Y → BitVector n → ZMod 2) (T : BitVector e →ₗ[ZMod 2] BitVector n)
    (Q : U → BitVector e) (y : Y) (z : BitVector n) (u : U) : ZMod 2 :=
  H y (z + T (Q u))

theorem shiftedTemplate_injective {Y U : Type*} {n e : ℕ}
    (H : Y → BitVector n → ZMod 2) (T : BitVector e →ₗ[ZMod 2] BitVector n)
    (hT : Function.Injective T)
    (hdis : Disjoint (LinearMap.range T) (templateStabilizer H)) :
    Function.Injective (shiftedTemplate (U := U) H T) := by
  intro Q Q' h
  funext u
  have hstab : T (Q u - Q' u) ∈ templateStabilizer H := by
    rw [mem_templateStabilizer_iff]
    intro y z
    have he := congrFun (congrFun (congrFun h y) (z - T (Q' u))) u
    unfold shiftedTemplate at he
    rw [sub_add_cancel,
      show z - T (Q' u) + T (Q u) = z + (T (Q u) - T (Q' u)) by abel] at he
    simpa only [map_sub] using he
  have hzero := Submodule.disjoint_def.1 hdis _ ⟨_, rfl⟩ hstab
  apply sub_eq_zero.1
  apply hT
  rwa [map_zero]

theorem shiftedTemplate_bias {Y U : Type*} [Fintype Y] [Fintype U]
    [Nonempty Y] [Nonempty U] {n e : ℕ}
    (H : Y → BitVector n → ZMod 2) (T : BitVector e →ₗ[ZMod 2] BitVector n)
    (Q : U → BitVector e) :
    booleanBias (fun x : Y × (BitVector n × U) => shiftedTemplate H T Q x.1 x.2.1 x.2.2) =
      booleanBias (fun x : Y × BitVector n => H x.1 x.2) := by
  have hs (y : Y) (u : U) :
      (∑ z : BitVector n, signChar (shiftedTemplate H T Q y z u)) =
        ∑ z : BitVector n, signChar (H y z) :=
    Equiv.sum_comp (Equiv.addRight (T (Q u))) (fun z => signChar (H y z))
  have he (y : Y) :
      (∑ z : BitVector n, ∑ u : U, signChar (shiftedTemplate H T Q y z u)) =
        (Fintype.card U : ℝ) * ∑ z : BitVector n, signChar (H y z) := by
    rw [Finset.sum_comm]
    simp_rw [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold booleanBias
  simp_rw [Fintype.sum_prod_type, he, ← Finset.mul_sum, Fintype.card_prod, Nat.cast_mul]
  have hY : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hU : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hz : (Fintype.card (BitVector n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp [hY,hU,hz] <;> ring

open Lean in
run_cmd do
  for name in #[``template_shift_coordinates, ``shiftedTemplate_injective, ``shiftedTemplate_bias] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus

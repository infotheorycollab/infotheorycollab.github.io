module
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
open Finset Module LinearMap

variable {F I : Type*} [Field F] [Fintype I]
abbrev Code (F I : Type*) [Field F] := Submodule F (I → F)

def dot (F I : Type*) [Field F] [Fintype I] : LinearMap.BilinForm F (I → F) := dotProductBilin F F

theorem perfect : (dot F I).Nondegenerate := by
  refine ⟨fun x hx => dotProduct_eq_zero x hx,fun y hy => dotProduct_eq_zero y ?_⟩
  intro x
  rw [dotProduct_comm]
  exact hy x

theorem symmetric : (dot F I).IsRefl := by
  intro x y h
  change y ⬝ᵥ x = 0
  rw [dotProduct_comm]
  exact h

def perp (A : Code F I) := (dot F I).orthogonal A

theorem dual_dual (A : Code F I) : perp (perp A) = A :=
  LinearMap.BilinForm.orthogonal_orthogonal perfect symmetric _

theorem dual_dim (A : Code F I) : finrank F (perp A) = Fintype.card I - finrank F A := by
  rw [perp,LinearMap.BilinForm.finrank_orthogonal perfect,finrank_pi]

theorem mem_dual {A : Code F I} {x : I → F} : x ∈ perp A ↔ ∀ y ∈ A, y ⬝ᵥ x = 0 := Iff.rfl

def mono (π : Equiv.Perm I) (r : I → F) (hr : ∀ i, r i ≠ 0) : (I → F) ≃ₗ[F] (I → F) where
  toFun x i := r i * x (π i)
  invFun x i := (r (π.symm i))⁻¹ * x (π.symm i)
  left_inv x := by ext i; simp [hr]
  right_inv x := by ext i; simp [hr]
  map_add' x y := by ext i;simp [mul_add]
  map_smul' c x := by ext i;simp [mul_left_comm]

def scores (A B : Code F I) : Set ℕ :=
  {h | ∃ π : Equiv.Perm I, ∃ r : I → F, ∃ hr : ∀ i, r i ≠ 0,
    h = finrank F (A.map (mono π r hr).toLinearMap ⊓ B : Code F I)}

def best (A B : Code F I) : ℕ := sSup (scores A B)

theorem scoreBound (A B : Code F I) : ∀ h ∈ scores A B, h ≤ finrank F A := by
  rintro h ⟨π,r,hr,rfl⟩
  have hs := Submodule.finrank_mono (inf_le_left : A.map (mono π r hr).toLinearMap ⊓ B ≤ _)
  rwa [← (Submodule.equivMapOfInjective _ (mono π r hr).injective A).finrank_eq] at hs

theorem achieved (A B : Code F I) : best A B ∈ scores A B :=
  Nat.sSup_mem ⟨_,Equiv.refl I,fun _ => 1,fun _ => one_ne_zero,rfl⟩
    ⟨finrank F A,fun h hh => scoreBound A B h hh⟩

theorem ceiling (A B : Code F I) :
    best A B = finrank F A ↔ ∃ π : Equiv.Perm I, ∃ r : I → F, (∀ i, r i ≠ 0) ∧
      ∀ x ∈ A, (fun i => r i * x (π i)) ∈ B := by
  constructor
  · intro he
    obtain ⟨π,r,hr,h⟩ := achieved A B
    let f := (mono π r hr).toLinearMap
    have hi : Function.Injective f := (mono π r hr).injective
    have hsub : A.map f ⊓ B = A.map f := by
      apply Submodule.eq_of_le_of_finrank_le inf_le_left
      rw [← (Submodule.equivMapOfInjective f hi A).finrank_eq,← he]
      exact h.le
    exact ⟨π,r,hr,fun x hx => (inf_eq_left.mp hsub : A.map f ≤ B) ⟨x,hx,rfl⟩⟩
  · rintro ⟨π,r,hr,h⟩
    let f := (mono π r hr).toLinearMap
    have hi : Function.Injective f := (mono π r hr).injective
    have hsub : A.map f ≤ B := by
      rintro _ ⟨x,hx,rfl⟩
      exact h _ hx
    have hs : finrank F A ∈ scores A B := by
      refine ⟨π,r,hr,?_⟩
      rw [inf_eq_left.mpr hsub,← (Submodule.equivMapOfInjective f hi A).finrank_eq]
    exact le_antisymm (scoreBound A B _ (achieved A B))
      (le_csSup (show BddAbove (scores A B) from ⟨finrank F A,fun h hh => scoreBound A B h hh⟩) hs)

end InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative

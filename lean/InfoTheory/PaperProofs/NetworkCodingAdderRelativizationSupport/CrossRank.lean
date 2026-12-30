import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open Module
variable {F : Type} [Field F] {r k t : ℕ}

abbrev Block (F : Type) (r k : ℕ) := Fin r → Fin k → F

def LocalRecovery (Y : Block F r k →ₗ[F] Block F r t) : Prop :=
  ∀ x y i, Y x i = Y y i → x i = y i

def cross (Y : Block F r k →ₗ[F] Block F r t) (j : Fin r) :
    (Fin k → F) →ₗ[F] Block F r t :=
  LinearMap.pi fun i => if i = j then 0 else
    (LinearMap.proj i).comp (Y.comp (LinearMap.single F (fun _ => Fin k → F) j))

theorem LocalRecovery.disjoint {Y : Block F r k →ₗ[F] Block F r t}
    (h : LocalRecovery Y) (j : Fin r) :
    Disjoint (LinearMap.range Y) (LinearMap.range (cross Y j)) := by
  apply Submodule.disjoint_def.mpr
  rintro z ⟨x,rfl⟩ ⟨u,hu⟩
  have hz : x = 0 := by
    funext i
    by_cases hi : i = j
    · apply h
      rw [← hu,map_zero]
      simp [cross,hi]
    have he : Y x i = Y (Pi.single j u) i := by
      rw [← hu]
      simp [cross,hi]
    exact (h _ _ i he).trans (by simp [hi])
  rw [hz,map_zero]

theorem block_dim (F : Type) [Field F] (r k : ℕ) :
    finrank F (Block F r k) = r*k := by
  simp [Block,Module.finrank_pi_fintype]

theorem LocalRecovery.cross_dim {Y : Block F r k →ₗ[F] Block F r t}
    (h : LocalRecovery Y) (j : Fin r) :
    k - r*(t-k) ≤ finrank F (LinearMap.ker (cross Y j)) := by
  have hi : Function.Injective Y := fun x y he => funext fun i => h x y i (congrFun he i)
  have ha := Submodule.finrank_add_finrank_le_of_disjoint (h.disjoint j)
  rw [LinearMap.finrank_range_of_inj hi,block_dim,block_dim] at ha
  have hb := (cross Y j).finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at hb
  rw [Nat.mul_sub]
  omega

open Lean in
run_cmd do
  for n in #[``Block, ``LocalRecovery, ``cross, ``LocalRecovery.disjoint, ``block_dim, ``LocalRecovery.cross_dim] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end

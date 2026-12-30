import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.CrossRank
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open Module
variable {F : Type} [Field F] {r k t : ℕ}

variable {Y : Block F r k →ₗ[F] Block F r t} {d : ℕ}

theorem LocalRecovery.subspace (h : LocalRecovery Y) (hd : d ≤ k - r*(t-k)) (j : Fin r) :
    ∃ a : (Fin d → F) →ₗ[F] (Fin k → F), Function.Injective a ∧
      ∀ u i, i ≠ j → Y (Pi.single j (a u)) i = 0 := by
  have hb : finrank F (Fin d → F) ≤ finrank F (LinearMap.ker (cross Y j)) := by
    rw [Module.finrank_pi,Fintype.card_fin]
    exact hd.trans (h.cross_dim j)
  obtain ⟨a,ha⟩ := finrank_le_iff_exists_linearMap.mp hb
  refine ⟨(LinearMap.ker (cross Y j)).subtype.comp a,fun x y e => ha (Subtype.ext e),?_⟩
  intro u i hi
  have hh := congrFun (LinearMap.mem_ker.mp (a u).property) i
  change Y (Pi.single j (a u).val) i = 0
  simpa [cross,hi] using hh

theorem LocalRecovery.product (h : LocalRecovery Y) (hd : d ≤ k - r*(t-k)) :
    ∃ a : Fin r → (Fin d → F) →ₗ[F] (Fin k → F), (∀ j, Function.Injective (a j)) ∧
      ∀ x : Block F r d, ∀ i,
        Y (fun j => a j (x j)) i = Y (Pi.single i (a i (x i))) i := by
  let a := fun j => (h.subspace hd j).choose
  refine ⟨a,fun j => (h.subspace hd j).choose_spec.1,?_⟩
  intro x i
  let z := fun j => a j (x j)
  have he : (∑ j, Pi.single j (z j) : Block F r k) = z := univ_sum_single z
  change Y z i = Y (Pi.single i (z i)) i
  let f : Block F r k →ₗ[F] (Fin t → F) := (LinearMap.proj i).comp Y
  change f z = f (Pi.single i (z i))
  conv_lhs => rw [← he,map_sum]
  apply sum_eq_single i
  · intro j _ hji
    exact (h.subspace hd j).choose_spec.2 (x j) i hji.symm
  exact fun hi => (hi (mem_univ i)).elim

open Lean in
run_cmd do
  for n in #[``LocalRecovery.subspace, ``LocalRecovery.product] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end

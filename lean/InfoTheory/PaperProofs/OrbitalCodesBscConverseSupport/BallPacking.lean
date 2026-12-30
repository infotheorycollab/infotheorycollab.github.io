import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Fintype.Powerset

/-! Binary Hamming ball packing (used in place of the Elias–Bassalygo bound on the
small-`p` route of Theorem 5): a binary code whose distinct words are at distance more
than `2r` satisfies `|C| · C(B, r) ≤ 2^B`. -/

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open scoped BigOperators

variable {B : ℕ}

/-- Flip the bits of `u` on the set `S`. -/
def flipOn (u : Fin B → Bool) (S : Finset (Fin B)) : Fin B → Bool :=
  fun i => if i ∈ S then !u i else u i

theorem hammingDist_flipOn (u : Fin B → Bool) (S : Finset (Fin B)) :
    hammingDist u (flipOn u S) = S.card := by
  unfold hammingDist
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipOn]
  by_cases hi : i ∈ S <;> simp [hi]

theorem flipOn_injective (u : Fin B → Bool) : Function.Injective (flipOn u) := by
  intro S T h
  ext i
  have := congrFun h i
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all [flipOn]

/-- **Ball packing.** If distinct codewords are at distance more than `2r`, then
`|C| · C(B, r) ≤ 2^B`. -/
theorem card_mul_choose_le (C : Finset (Fin B → Bool)) (r : ℕ)
    (hC : ∀ u ∈ C, ∀ u' ∈ C, u ≠ u' → 2 * r < hammingDist u u') :
    C.card * B.choose r ≤ 2 ^ B := by
  classical
  let sph : (Fin B → Bool) → Finset (Fin B → Bool) :=
    fun u => (Finset.univ.powersetCard r).image (flipOn u)
  have hcard : ∀ u, (sph u).card = B.choose r := by
    intro u
    rw [Finset.card_image_of_injective _ (flipOn_injective u), Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  have hdist : ∀ u, ∀ y ∈ sph u, hammingDist u y = r := by
    intro u y hy
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hy
    rw [hammingDist_flipOn, (Finset.mem_powersetCard.mp hS).2]
  have hdisj : (C : Set (Fin B → Bool)).PairwiseDisjoint sph := by
    intro u hu u' hu' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy hy'
    have h1 := hdist u y hy
    have h2 := hdist u' y hy'
    have h3 := hammingDist_triangle u y u'
    rw [hammingDist_comm y u'] at h3
    have := hC u hu u' hu' hne
    omega
  calc C.card * B.choose r = ∑ u ∈ C, (sph u).card := by
        rw [Finset.sum_congr rfl fun u _ => hcard u, Finset.sum_const, smul_eq_mul]
    _ = (C.biUnion sph).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ : Finset (Fin B → Bool)).card := Finset.card_le_univ _
    _ = 2 ^ B := by simp

end InfoTheory.PaperProofs.OrbitalCodesBscConverse

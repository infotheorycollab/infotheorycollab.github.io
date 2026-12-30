import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Lattice.Fold
import Lean.Util.CollectAxioms

/-! A finite dyadic grid separates exact and cumulative weight cuts. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Finset Set
open scoped BigOperators

noncomputable def dyadicGrid (B : ℕ) : Finset ℝ :=
  (range (2^B+1)).image fun j : ℕ => (j:ℝ) / (2:ℝ)^B

theorem zero_mem_dyadicGrid (B : ℕ) : (0:ℝ) ∈ dyadicGrid B := by
  classical
  unfold dyadicGrid
  exact Finset.mem_image.2 ⟨0,by simp,by simp⟩

theorem exists_positive_grid_gap (B : ℕ) {x : ℝ} (hx : 0 < x) :
    ∃ η > 0, ∀ u ∈ dyadicGrid B, u ≠ x → η ≤ |x-u| := by
  classical
  let D := ((dyadicGrid B).erase x).image (fun u => |x-u|)
  have hD : D.Nonempty := ⟨|x-0|,Finset.mem_image.2 ⟨0,mem_erase.2 ⟨hx.ne,zero_mem_dyadicGrid B⟩,rfl⟩⟩
  let η := D.min' hD
  have hη : 0 < η := by
    obtain ⟨u,hu,he⟩ := Finset.mem_image.1 (D.min'_mem hD)
    change 0 < D.min' hD
    rw [← he]
    exact abs_pos.2 (sub_ne_zero.2 (mem_erase.1 hu).1.symm)
  exact ⟨η,hη,fun u hu hn => D.min'_le _ (Finset.mem_image.2 ⟨u,mem_erase.2 ⟨hn,hu⟩,rfl⟩)⟩

theorem dyadicGrid_mono {B B' : ℕ} (h : B ≤ B') :
    dyadicGrid B ⊆ dyadicGrid B' := by
  classical
  intro u hu
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.1 hu
  have hj' : j ≤ 2^B := by simpa using hj
  have he : 2^B' = 2^B * (2:ℕ)^(B'-B) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  refine Finset.mem_image.2 ⟨j * 2^(B'-B), ?_, ?_⟩
  · apply Finset.mem_range.2
    rw [he]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hj')
  · have he' : (2:ℝ)^B' = (2:ℝ)^B * (2:ℝ)^(B'-B) := by
      rw [← pow_add, Nat.add_sub_of_le h]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, he']
    field_simp <;> ring

theorem dyadic_grid_snap (B : ℕ) {x : ℝ} (hx : 0 < x) :
    ∃ η > 0, ∀ {b : ℕ}, b ≤ B → ∀ u ∈ dyadicGrid b, ∀ w : ℝ,
      |w-u| < η → (w = x → u = x) ∧ (w ≤ x → u ≤ x) := by
  obtain ⟨η,hη,hg⟩ := exists_positive_grid_gap B hx
  refine ⟨η,hη,fun {b} hb u hu w hw => ⟨?_,?_⟩⟩
  · rintro rfl
    by_contra hn
    exact hw.not_ge (hg u (dyadicGrid_mono hb hu) hn)
  · intro hle
    by_contra! hlt
    have hu' := hg u (dyadicGrid_mono hb hu) (ne_of_gt hlt)
    rw [abs_of_neg (sub_neg.2 hlt)] at hu'
    rw [abs_of_neg (sub_neg.2 (hle.trans_lt hlt))] at hw
    linarith

open Lean in
run_cmd do
  for name in #[``zero_mem_dyadicGrid, ``exists_positive_grid_gap, ``dyadicGrid_mono, ``dyadic_grid_snap] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus

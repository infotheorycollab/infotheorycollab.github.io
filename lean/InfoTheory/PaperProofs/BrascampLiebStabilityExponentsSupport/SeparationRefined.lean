import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.PairBounds
import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.DiscreteStability

/-! # The bound on `K_*` from the individual separations

`σ_i` is the least weight of the sets that contain block `i` and miss another given block.
Summing the single-block bounds and dropping the largest term gives
`K_* ≤ ∑_{i ≠ i₀} 1/σ_i`, where `σ_{i₀}` is the smallest of the `σ_i`. -/

noncomputable section
namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents
open Finset InfoTheory

section
variable {J : Type*} [Fintype J] {r : ℕ} (A : J → BlockSet r) (c : J → ℝ)

theorem erase_nonempty' (hr : 2 ≤ r) (i : Fin r) : ((univ : BlockSet r).erase i).Nonempty := by
  rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i)]
  simp; omega

/-- The separation `σ_i` of one block. -/
def blockSep (hr : 2 ≤ r) (i : Fin r) : ℝ :=
  ((univ : BlockSet r).erase i).inf' (erase_nonempty' hr i) fun k => sepWeight A c i k

theorem blockSep_le (hr : 2 ≤ r) {i k : Fin r} (h : k ≠ i) : blockSep A c hr i ≤ sepWeight A c i k :=
  Finset.inf'_le (fun k => sepWeight A c i k) (by simp [h])

theorem blockSep_attained (hr : 2 ≤ r) (i : Fin r) :
    ∃ k, k ≠ i ∧ blockSep A c hr i = sepWeight A c i k := by
  obtain ⟨k, hk, h⟩ := Finset.exists_mem_eq_inf' (erase_nonempty' hr i) fun k => sepWeight A c i k
  exact ⟨k, (Finset.mem_erase.mp hk).1, h⟩

theorem blockSep_ge_separation (hr : 2 ≤ r) (i : Fin r) : separation A c hr ≤ blockSep A c hr i := by
  obtain ⟨k, hk, h⟩ := blockSep_attained A c hr i
  rw [h]; exact separation_le A c hr hk.symm

variable {A c}

/-- **Refined comparison.** If `σ_{i₀}` is the smallest of the block separations, then
`K_* ≤ ∑_{i ≠ i₀} 1/σ_i ≤ (r-1)/σ`. -/
theorem commutingConstant_le_sum_blockSep (hr : 2 ≤ r) (hc : ∀ j, 0 < c j)
    (hbal : ∀ i, ∑ j ∈ incident A i, c j = 1) (hinj : Function.Injective (incident A))
    {i₀ : Fin r} (h0 : ∀ i, blockSep A c hr i₀ ≤ blockSep A c hr i) :
    commutingConstant A c hr ≤ ∑ i ∈ univ.erase i₀, 1 / blockSep A c hr i ∧
      ∑ i ∈ univ.erase i₀, 1 / blockSep A c hr i ≤ ((r : ℝ) - 1) / separation A c hr := by
  have hs := (commutingConstant_bounds hr hc hbal hinj).1
  have hpos : ∀ i, 0 < blockSep A c hr i := fun i => hs.trans_le (blockSep_ge_separation A c hr i)
  constructor
  · obtain ⟨S, hS, h⟩ := commutingConstant_attained A c hr
    rw [← h]
    have hw : ∀ i ∈ S, blockSep A c hr i ≤ touchingWeight A c S - 1 := fun i hi => by
      obtain ⟨k, hk, hki⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) i
      have h1 := one_add_sepWeight_le hc hbal hi hk
      have h2 := blockSep_le A c hr hki
      linarith
    obtain ⟨a, ha⟩ : ∃ a ∈ S, S.erase a ⊆ univ.erase i₀ := by
      by_cases hi : i₀ ∈ S
      · exact ⟨i₀, hi, Finset.erase_subset_erase _ (Finset.subset_univ _)⟩
      · obtain ⟨a, ha⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
        refine ⟨a, ha, fun x hx => Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
        rintro rfl
        exact hi (Finset.mem_erase.mp hx).2
    calc coverageRatio A c S = ∑ i ∈ S.erase a, 1 / (touchingWeight A c S - 1) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem ha.1, nsmul_eq_mul,
            Nat.cast_sub (by omega), Nat.cast_one, mul_one_div, coverageRatio]
      _ ≤ ∑ i ∈ S.erase a, 1 / blockSep A c hr i := Finset.sum_le_sum fun i hi =>
          one_div_le_one_div_of_le (hpos i) (hw i (Finset.mem_erase.mp hi).2)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg ha.2 fun i _ _ =>
          (one_div_pos.mpr (hpos i)).le
  · calc ∑ i ∈ univ.erase i₀, 1 / blockSep A c hr i
        ≤ ∑ _i ∈ (univ : BlockSet r).erase i₀, 1 / separation A c hr := Finset.sum_le_sum fun i _ =>
          one_div_le_one_div_of_le hs (blockSep_ge_separation A c hr i)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one, mul_one_div]

end

/-! ### The loss in the summed bound can be the full factor `r - 1` -/

section Full
variable {r : ℕ} (η : ℝ)

/-- All singletons and the whole set. -/
def fullIncidence : Fin r ⊕ Unit → BlockSet r
  | Sum.inl i => {i}
  | Sum.inr _ => univ

/-- Weight `η` on every singleton and `1 - η` on the whole set. -/
def fullWeight : Fin r ⊕ Unit → ℝ
  | Sum.inl _ => η
  | Sum.inr _ => 1 - η

variable {η} (h0 : 0 < η) (h1 : η < 1)
include h0 h1

theorem fullWeight_pos (j : Fin r ⊕ Unit) : 0 < fullWeight η j := by
  rcases j with i | u
  · exact h0
  · simp only [fullWeight]; linarith

omit h0 h1 in
theorem full_balanced (i : Fin r) : ∑ j ∈ incident (fullIncidence (r := r)) i, fullWeight η j = 1 := by
  unfold incident
  rw [Finset.sum_filter, Fintype.sum_sum_type, Finset.sum_eq_single i]
  · simp [fullIncidence, fullWeight]
  · intro k _ hk
    simp [fullIncidence, hk.symm]
  · simp

omit h0 h1 in
theorem full_injective : Function.Injective (incident (fullIncidence (r := r))) := by
  intro i k h
  have h2 : (Sum.inl i : Fin r ⊕ Unit) ∈ incident fullIncidence k := by
    rw [← h]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self i⟩
  exact (Finset.mem_singleton.mp (Finset.mem_filter.mp h2).2).symm

omit h0 h1 in
theorem full_sepWeight {i k : Fin r} (hk : k ≠ i) : sepWeight fullIncidence (fullWeight η) i k = η := by
  unfold sepWeight
  rw [Fintype.sum_sum_type, Finset.sum_eq_single i]
  · simp [fullIncidence, fullWeight, hk]
  · intro x _ hx
    simp [fullIncidence, hx.symm]
  · simp

omit h0 h1 in
theorem full_touching {S : BlockSet r} (hS : S.Nonempty) :
    touchingWeight fullIncidence (fullWeight η) S = 1 + η * ((S.card : ℝ) - 1) := by
  unfold touchingWeight
  rw [Fintype.sum_sum_type]
  simp only [fullIncidence, fullWeight, hit_singleton, hit_univ hS, Finset.univ_unique,
    Finset.sum_singleton, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  simp
  ring

/-- For the singletons with weight `η` and the whole set with weight `1 - η`, every block has
separation `η` and `K_* = 1/η`, so the bound `∑_{i ≠ i₀} 1/σ_i = (r-1)/η` is `r - 1` times
larger than `K_*`. -/
theorem full_constant (hr : 2 ≤ r) :
    (∀ i, blockSep fullIncidence (fullWeight η) hr i = η) ∧
      separation fullIncidence (fullWeight η) hr = η ∧
      commutingConstant fullIncidence (fullWeight η) hr = 1 / η ∧
      ∀ i₀ : Fin r, ∑ i ∈ univ.erase i₀, 1 / blockSep fullIncidence (fullWeight η) hr i =
        ((r : ℝ) - 1) * commutingConstant fullIncidence (fullWeight η) hr := by
  have e1 : ∀ i, blockSep fullIncidence (fullWeight η) hr i = η := fun i => by
    obtain ⟨k, hk, h⟩ := blockSep_attained fullIncidence (fullWeight η) hr i
    rw [h, full_sepWeight hk]
  have e2 : separation fullIncidence (fullWeight η) hr = η := by
    obtain ⟨i, k, hik, h⟩ := separation_attained fullIncidence (fullWeight η) hr
    rw [h, full_sepWeight hik.symm]
  have e3 : commutingConstant fullIncidence (fullWeight η) hr = 1 / η := by
    obtain ⟨S, hS, h⟩ := commutingConstant_attained fullIncidence (fullWeight η) hr
    have h3 : (2 : ℝ) ≤ S.card := by exact_mod_cast hS
    rw [← h, coverageRatio, full_touching (Finset.card_pos.mp (by omega))]
    have h4 : (S.card : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  refine ⟨e1, e2, e3, fun i₀ => ?_⟩
  simp only [e1, e3]
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]

end Full

/-! ### A three-variable example with a smaller constant -/

/-- For all pairs with weight `1/2`, four times the deficit minus the total correlation is the sum
of the three conditional mutual informations. -/
theorem pairs_three {n : ℕ} (P : ProbDist (Fin 3 → Fin n)) :
    let h := subsetEntropyVec P
    4 * (1 / 2 * (h {0, 1} + h {0, 2} + h {1, 2}) - h univ) -
        (h {0} + h {1} + h {2} - h univ) =
      (h {0, 2} + h {1, 2} - h {2} - h univ) + (h {0, 1} + h {1, 2} - h {1} - h univ) +
        (h {0, 1} + h {0, 2} - h {0} - h univ) := by
  intro h; ring

/-- For the sets `{1,2}, {2,3}, {1}, {3}` with weights `1/2` the constant is `2`, and the
inequality is strong subadditivity: twice the deficit minus the total correlation is
`I(X₁; X₃ | X₂)`. -/
theorem path_three {n : ℕ} (P : ProbDist (Fin 3 → Fin n)) :
    let h := subsetEntropyVec P
    2 * (1 / 2 * (h {0, 1} + h {1, 2} + h {0} + h {2}) - h univ) -
        (h {0} + h {1} + h {2} - h univ) = h {0, 1} + h {1, 2} - h {1} - h univ ∧
      h {0} + h {1} + h {2} - h univ ≤
        2 * (1 / 2 * (h {0, 1} + h {1, 2} + h {0} + h {2}) - h univ) := by
  intro h
  have hs := Known.subsetEntropyVec_submod P {0, 1} {1, 2}
  rw [show ({0, 1} : BlockSet 3) ∪ {1, 2} = univ by decide,
    show ({0, 1} : BlockSet 3) ∩ {1, 2} = {1} by decide] at hs
  constructor
  · ring
  · simp only [h]; linarith

/-- The constant `2` in `path_three` is attained by three copies of one variable. -/
theorem path_three_sharp {n : ℕ} (Q : ProbDist (Fin n)) (b₀ : Fin n) :
    let h := subsetEntropyVec (repeated (univ : BlockSet 3) Q b₀)
    1 / 2 * (h {0, 1} + h {1, 2} + h {0} + h {2}) - h univ = shannonEntropy Q ∧
      h {0} + h {1} + h {2} - h univ = 2 * shannonEntropy Q := by
  intro h
  have e : ∀ T : BlockSet 3, T.Nonempty → h T = shannonEntropy Q := fun T hT => by
    simp only [h, subsetEntropyVec_repeated]
    rw [show hit univ T = 1 by simp [hit, hT], mul_one]
  rw [e {0, 1} ⟨0, by decide⟩, e {1, 2} ⟨1, by decide⟩, e {0} ⟨0, by decide⟩,
    e {2} ⟨2, by decide⟩, e {1} ⟨1, by decide⟩, e univ ⟨0, by decide⟩]
  constructor <;> ring

end InfoTheory.PaperProofs.BrascampLiebStabilityExponents

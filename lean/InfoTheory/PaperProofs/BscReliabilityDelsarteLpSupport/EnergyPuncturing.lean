import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.Defs
import Mathlib.Algebra.BigOperators.Fin

/-!
# Puncturing the pair-distance energy
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Finset

private theorem hammingDist_eq_sum {n : ℕ} (x y : Fin n → Bool) :
    hammingDist x y = ∑ i, if x i ≠ y i then 1 else 0 := by
  simp only [hammingDist, Finset.sum_boole, Nat.cast_id]

private theorem hammingDist_le_length {n : ℕ} (x y : Fin n → Bool) : hammingDist x y ≤ n := by
  unfold hammingDist
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Splitting the coordinates accounts for all discrepancies, so deleting the
suffix removes at most its length. -/
theorem hammingDist_prefix_add_suffix_le {n k : ℕ} (x y : Fin (n + k) → Bool) :
    hammingDist x y ≤ hammingDist (x ∘ Fin.castAdd k) (y ∘ Fin.castAdd k) + k := by
  rw [hammingDist_eq_sum, Fin.sum_univ_add, ← hammingDist_eq_sum, ← hammingDist_eq_sum]
  exact Nat.add_le_add_left (hammingDist_le_length (x ∘ Fin.natAdd n) (y ∘ Fin.natAdd n)) _

/-- A suffix puncture can increase each distance weight by at most the same
factor, independent of the indexed codebook and its size. -/
theorem Sz_puncture_suffix {n k M : ℕ} {z : ℝ} (hz : 0 < z) (hz₁ : z ≤ 1)
    (C : Codebook (n + k) M) :
    Sz z (fun i => C i ∘ Fin.castAdd k) ≤ Sz z C / z ^ k := by
  rw [le_div_iff₀ (pow_pos hz _)]
  unfold Sz
  rw [mul_assoc, Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← pow_add]
  exact pow_le_pow_of_le_one hz.le hz₁ (hammingDist_prefix_add_suffix_le (C p.1) (C p.2))

/-- The minimum over indexed binary codebooks is attained, including at zero
blocklength and zero code size. -/
theorem SzStar_attained (z : ℝ) (n M : ℕ) : ∃ C : Codebook n M, SzStar z n M = Sz z C := by
  classical
  have hCodes : (Finset.univ : Finset (Codebook n M)).Nonempty := ⟨fun _ _ => false, Finset.mem_univ _⟩
  obtain ⟨C, _, hC⟩ := Finset.exists_min_image Finset.univ (Sz z) hCodes
  have hBdd : BddBelow (Set.range (fun D : Codebook n M => Sz z D)) :=
    ⟨Sz z C, by rintro _ ⟨D, rfl⟩; exact hC D (Finset.mem_univ D)⟩
  refine ⟨C, le_antisymm (csInf_le hBdd ⟨C, rfl⟩) ?_⟩
  exact le_csInf ⟨Sz z C, ⟨C, rfl⟩⟩ fun _ ⟨D, hD⟩ => hD ▸ hC D (Finset.mem_univ D)

/-- Puncturing also bounds the attained optimum when the code size stays fixed. -/
theorem SzStar_puncture_suffix {n k M : ℕ} {z : ℝ} (hz : 0 < z) (hz₁ : z ≤ 1) :
    SzStar z n M ≤ SzStar z (n + k) M / z ^ k := by
  obtain ⟨C, hC⟩ := SzStar_attained z (n + k) M
  have hBdd : BddBelow (Set.range (fun D : Codebook n M => Sz z D)) :=
    ⟨0, by rintro _ ⟨D, rfl⟩; unfold Sz; positivity⟩
  rw [hC]
  exact (csInf_le hBdd ⟨fun i => C i ∘ Fin.castAdd k, rfl⟩).trans (Sz_puncture_suffix hz hz₁ C)

/-- Two distinct indices give a uniform positive lower bound on the optimum
when the coefficient is strictly positive. -/
theorem SzStar_lower {n M : ℕ} {z : ℝ} (hz : 0 < z) (hz₁ : z ≤ 1) (hM : 2 ≤ M) :
    z ^ n / (M : ℝ) ≤ SzStar z n M := by
  obtain ⟨C, hC⟩ := SzStar_attained z n M
  rw [hC, Sz, div_eq_mul_inv, one_div, mul_comm (z ^ n)]
  let i : Fin M := ⟨0, by omega⟩
  let j : Fin M := ⟨1, by omega⟩
  have hPair : (i, j) ∈ (Finset.univ : Finset (Fin M × Fin M)).filter (fun p => p.1 < p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change (0 : ℕ) < 1; omega⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (pow_le_pow_of_le_one hz.le hz₁ (hammingDist_le_length (C i) (C j))).trans
    (Finset.single_le_sum (fun p _ => pow_nonneg hz.le _) hPair)

/-- The full pair-energy optimum grows at most linearly with the code size. -/
theorem SzStar_upper {n M : ℕ} {z : ℝ} (hz : 0 ≤ z) (hz₁ : z ≤ 1) (hM : 0 < M) :
    SzStar z n M ≤ (M : ℝ) := by
  obtain ⟨C, hC⟩ := SzStar_attained z n M
  have hM' : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [hC, Sz, one_div_mul_eq_div, div_le_iff₀ hM']
  have h := Finset.sum_le_univ_sum_of_nonneg (s := (Finset.univ : Finset (Fin M × Fin M)).filter
    (fun p => p.1 < p.2)) (f := fun p => z ^ hammingDist (C p.1) (C p.2)) (fun _ => pow_nonneg hz _)
  refine h.trans <| (Finset.sum_le_sum fun _ _ => pow_le_one₀ hz hz₁).trans_eq ?_
  simp [Fintype.card_prod]

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

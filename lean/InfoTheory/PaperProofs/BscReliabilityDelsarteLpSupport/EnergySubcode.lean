import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.EnergyPuncturing
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort

/-!
# Pair-energy averaging over a uniform fixed-size subcode
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Finset

private def increasingPairs {M : ℕ} : Finset (Fin M × Fin M) :=
  Finset.univ.filter fun p => p.1 < p.2

private abbrev containingPair {M : ℕ} (p : Fin M × Fin M) (J : Finset (Fin M)) : Prop :=
  p.1 ∈ J ∧ p.2 ∈ J

/-- Sum over an ordered enumeration of the subset, keeping the smaller index
first in every pair. -/
private theorem subcode_pair_sum {M L : ℕ} (J : Finset (Fin M)) (hJ : J.card = L)
    (f : Fin M × Fin M → ℝ) :
    (∑ p ∈ increasingPairs, f (J.orderEmbOfFin hJ p.1, J.orderEmbOfFin hJ p.2)) =
      ∑ p ∈ (increasingPairs.filter fun p => containingPair p J), f p := by
  let e := J.orderEmbOfFin hJ
  apply Finset.sum_bij (fun p _ => (e p.1, e p.2))
  · intro p hp
    have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.strictMono hp'⟩,
      J.orderEmbOfFin_mem hJ p.1, J.orderEmbOfFin_mem hJ p.2⟩
  · intro p _ q _ hpq
    exact Prod.ext (e.injective (congrArg Prod.fst hpq)) (e.injective (congrArg Prod.snd hpq))
  · intro p hp
    obtain ⟨hp', hp₁, hp₂⟩ := Finset.mem_filter.mp hp
    have hi : p.1 ∈ Set.range e := by rw [J.range_orderEmbOfFin hJ]; exact hp₁
    have hj : p.2 ∈ Set.range e := by rw [J.range_orderEmbOfFin hJ]; exact hp₂
    obtain ⟨i, hi⟩ := hi
    obtain ⟨j, hj⟩ := hj
    have hlt : i < j := e.lt_iff_lt.mp (by rw [hi, hj]; exact (Finset.mem_filter.mp hp').2)
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Prod.ext hi hj⟩
  · intro _ _; rfl

private theorem sum_over_subsets_containing_pair {M L : ℕ} (hL : 2 ≤ L)
    (f : Fin M × Fin M → ℝ) :
    (∑ J ∈ (Finset.univ : Finset (Fin M)).powersetCard L,
        ∑ p ∈ (increasingPairs.filter fun p => containingPair p J), f p) =
      (Nat.choose (M - 2) (L - 2) : ℝ) * ∑ p ∈ increasingPairs, f p := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  let pair : Finset (Fin M) := {p.1, p.2}
  have hPair : pair.card = 2 := Finset.card_pair_eq_two_iff.mpr hp'.ne
  have hSub : pair ⊆ (Finset.univ : Finset (Fin M)) := Finset.subset_univ _
  have hPairL : pair.card ≤ L := hPair.trans_le hL
  have hCount := Finset.card_filter_powersetCard_subset pair (Finset.univ : Finset (Fin M)) L hSub hPairL
  simp only [Finset.card_univ, Fintype.card_fin, hPair] at hCount
  have hContains (J : Finset (Fin M)) : containingPair p J ↔ pair ⊆ J := by
    simp [containingPair, pair, Finset.insert_subset_iff]
  simp only [hContains]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hCount]

private theorem choose_pair_factor {M L : ℕ} (hL : 2 ≤ L) (hM : 2 ≤ M) :
    (M : ℝ) * ((M : ℝ) - 1) * Nat.choose (M - 2) (L - 2) =
      (L : ℝ) * ((L : ℝ) - 1) * Nat.choose M L := by
  have h₁ := Nat.add_one_mul_choose_eq (M - 2) (L - 2)
  have h₂ := Nat.add_one_mul_choose_eq (M - 1) (L - 1)
  rw [show M - 2 + 1 = M - 1 by omega, show L - 2 + 1 = L - 1 by omega] at h₁
  rw [show M - 1 + 1 = M by omega, show L - 1 + 1 = L by omega] at h₂
  have h₁' := congrArg (fun k : ℕ => (k : ℝ)) h₁
  have h₂' := congrArg (fun k : ℕ => (k : ℝ)) h₂
  push_cast [show 1 ≤ M by omega, show 1 ≤ L by omega] at h₁' h₂'
  linear_combination (M : ℝ) * h₁' + ((L : ℝ) - 1) * h₂'

/-- Some size-`L` subcode has at most the exact uniform-subset mean energy,
which is `(L-1)/(M-1)` times the full codebook energy. -/
theorem exists_subcode_Sz_le {n M L : ℕ} (C : Codebook n M) (z : ℝ) (hL : 2 ≤ L) (hLM : L ≤ M) :
    ∃ e : Fin L ↪o Fin M, Sz z (fun i => C (e i)) ≤ (((L : ℝ) - 1) / ((M : ℝ) - 1)) * Sz z C := by
  classical
  let subsets := (Finset.univ : Finset (Fin M)).powersetCard L
  let f (p : Fin M × Fin M) := z ^ hammingDist (C p.1) (C p.2)
  let raw (J : Finset (Fin M)) := ∑ p ∈ (increasingPairs.filter fun p => containingPair p J), f p
  let mean := (Nat.choose (M - 2) (L - 2) : ℝ) / Nat.choose M L * ∑ p ∈ increasingPairs, f p
  have hChoose : (0 : ℝ) < Nat.choose M L := by exact_mod_cast Nat.choose_pos hLM
  have hNe : subsets.Nonempty := (Finset.card_pos.mp (by
    simp only [subsets, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hLM))
  have hSum : (∑ J ∈ subsets, raw J) = ∑ _J ∈ subsets, mean := by
    rw [show (∑ J ∈ subsets, raw J) =
      (Nat.choose (M - 2) (L - 2) : ℝ) * ∑ p ∈ increasingPairs, f p from
        sum_over_subsets_containing_pair hL f]
    simp only [Finset.sum_const, nsmul_eq_mul, subsets, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, mean]
    field_simp [hChoose.ne']
  obtain ⟨J, hJ, hRaw⟩ := Finset.exists_le_of_sum_le hNe hSum.le
  have hCard := (Finset.mem_powersetCard.mp hJ).2
  refine ⟨J.orderEmbOfFin hCard, ?_⟩
  have hFull := choose_pair_factor hL (show 2 ≤ M by omega)
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hM' : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hScale : (1 / (L : ℝ)) * ((Nat.choose (M - 2) (L - 2) : ℝ) / Nat.choose M L) =
      (((L : ℝ) - 1) / ((M : ℝ) - 1)) * (1 / (M : ℝ)) := by
    field_simp [hChoose.ne', (sub_pos.mpr hM').ne']
    linear_combination hFull
  unfold Sz
  change (1 / (L : ℝ)) * (∑ p ∈ increasingPairs, f (J.orderEmbOfFin hCard p.1, J.orderEmbOfFin hCard p.2)) ≤ _
  rw [subcode_pair_sum J hCard f]
  calc
    (1 / (L : ℝ)) * raw J ≤ (1 / (L : ℝ)) * mean := mul_le_mul_of_nonneg_left hRaw (by positivity)
    _ = _ := by dsimp [mean]; rw [← mul_assoc, hScale, mul_assoc]; rfl

/-- For sizes at least two, adding messages cannot decrease the optimal
normalized pair energy. -/
theorem SzStar_mono_size {n L M : ℕ} {z : ℝ} (hz : 0 ≤ z) (hL : 2 ≤ L) (hLM : L ≤ M) :
    SzStar z n L ≤ SzStar z n M := by
  obtain ⟨C, hC⟩ := SzStar_attained z n M
  obtain ⟨e, he⟩ := exists_subcode_Sz_le C z hL hLM
  have hBdd : BddBelow (Set.range (fun D : Codebook n L => Sz z D)) :=
    ⟨0, by rintro _ ⟨D, rfl⟩; unfold Sz; positivity⟩
  have hM : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hLM' : (L : ℝ) ≤ M := by exact_mod_cast hLM
  have hFactor : ((L : ℝ) - 1) / ((M : ℝ) - 1) ≤ 1 :=
    (div_le_iff₀ (sub_pos.mpr hM)).mpr (by linarith)
  rw [hC]
  exact (csInf_le hBdd ⟨fun i => C (e i), rfl⟩).trans <| he.trans <|
    (mul_le_mul_of_nonneg_right hFactor (by unfold Sz; positivity)).trans_eq (one_mul _)

/-- The finite puncturing inequality with potentially different code sizes. -/
theorem SzStar_puncture_and_shrink {n k L M : ℕ} {z : ℝ} (hz : 0 < z) (hz₁ : z ≤ 1)
    (hL : 2 ≤ L) (hLM : L ≤ M) : SzStar z n L ≤ SzStar z (n + k) M / z ^ k :=
  (SzStar_mono_size hz.le hL hLM).trans (SzStar_puncture_suffix hz hz₁)

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

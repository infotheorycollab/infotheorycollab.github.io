import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.Barrier
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.CodeKernelSpectrum
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.KrawtchoukProducts

/-! # Delsarte moments and the energy of an indexed binary code -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Finset

private def distanceIndex {n : ℕ} (x y : Fin n → Bool) : Fin (n + 1) :=
  ⟨hammingDist x y, Nat.lt_succ_of_le (by
    unfold hammingDist
    exact (Finset.card_filter_le _ _).trans_eq (by simp))⟩

/-- The normalized ordered-pair spectrum includes the diagonal and repeated
words, so its zeroth shell can have mass greater than one. -/
def indexedDistanceSpectrum {n M : ℕ} (C : Codebook n M) (i : Fin (n + 1)) : ℝ :=
  (∑ u : Fin M, ∑ v : Fin M, if distanceIndex (C u) (C v) = i then (1 : ℝ) else 0) / M

private theorem indexedDistanceSpectrum_weighted {n M : ℕ} (C : Codebook n M)
    (w : Fin (n + 1) → ℝ) :
    (∑ i, indexedDistanceSpectrum C i * w i) =
      (∑ u : Fin M, ∑ v : Fin M, w (distanceIndex (C u) (C v))) / M := by
  unfold indexedDistanceSpectrum
  simp only [div_mul_eq_mul_div₀, ← sum_div, sum_mul, ite_mul, one_mul, zero_mul]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  simp

private theorem indexedDistanceSpectrum_nonneg {n M : ℕ} (C : Codebook n M)
    (i : Fin (n + 1)) : 0 ≤ indexedDistanceSpectrum C i := by
  unfold indexedDistanceSpectrum
  exact div_nonneg (sum_nonneg fun u _ => sum_nonneg fun v _ => by split_ifs <;> norm_num)
    (Nat.cast_nonneg M)

private theorem indexedDistanceSpectrum_mass {n M : ℕ} (C : Codebook n M) (hM : 0 < M) :
    (∑ i, indexedDistanceSpectrum C i) = (M : ℝ) := by
  have hM' : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  have h := indexedDistanceSpectrum_weighted C (fun _ => 1)
  simp only [mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  simpa [hM'] using h

private theorem indexedDistanceSpectrum_zero_ge_one {n M : ℕ} (C : Codebook n M) (hM : 0 < M) :
    1 ≤ indexedDistanceSpectrum C 0 := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  unfold indexedDistanceSpectrum
  apply (le_div_iff₀ hM').2
  rw [one_mul]
  calc
    (M : ℝ) = ∑ u : Fin M, (1 : ℝ) := by simp
    _ ≤ _ := sum_le_sum fun u _ => by
      have hu : distanceIndex (C u) (C u) = 0 := by
        apply Fin.ext
        simp [distanceIndex, hammingDist]
      have h := single_le_sum (s := (univ : Finset (Fin M)))
        (f := fun v => if distanceIndex (C u) (C v) = 0 then (1 : ℝ) else 0)
        (fun v _ => by split_ifs <;> norm_num) (mem_univ u)
      simpa only [hu, ↓reduceIte] using h

private def toFinTwo {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin 2 :=
  if x i then 1 else 0

private theorem toFinTwo_dist {n : ℕ} (x y : Fin n → Bool) :
    CompoundBscZReliability.hammingDist (toFinTwo x) (toFinTwo y) = hammingDist x y := by
  unfold CompoundBscZReliability.hammingDist hammingDist
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases hx : x i <;> cases hy : y i <;> simp [toFinTwo, hx, hy]

/-- The normalized Krawtchouk moments of a realizable spectrum are
nonnegative. This applies to arbitrary indexed codebooks. -/
theorem indexedDistanceSpectrum_moment_nonneg {n M : ℕ} (C : Codebook n M)
    (j : Fin (n + 1)) : 0 ≤ ∑ i, indexedDistanceSpectrum C i * krawtchoukNorm n j.1 i.1 := by
  rw [indexedDistanceSpectrum_weighted]
  apply div_nonneg _ (Nat.cast_nonneg M)
  unfold krawtchoukNorm
  simp only [← sum_div]
  apply div_nonneg _ (Nat.cast_nonneg (n.choose j))
  let C' : Fin M → Fin n → Fin 2 := fun u => toFinTwo (C u)
  have h (u v : Fin M) : krawtchouk n j (distanceIndex (C u) (C v)).val =
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard j.1,
        CompoundBscZReliability.walshChar S (CompoundBscZReliability.xor2 (C' u) (C' v)) := by
    rw [CompoundBscZReliability.sum_walshChar_eq_krawtchouk,
      CompoundBscZReliability.hammingWeight_xor2, show
        CompoundBscZReliability.hammingDist (C' u) (C' v) = hammingDist (C u) (C v) from
        toFinTwo_dist (C u) (C v)]
    exact krawtchouk_eq_discrete (Nat.le_of_lt_succ (distanceIndex (C u) (C v)).isLt) j
  simp_rw [h]
  simp_rw [sum_comm (s := (univ : Finset (Fin M))) (t := (univ : Finset (Fin n)).powersetCard j.1)]
  exact sum_nonneg fun S _ => CompoundBscZReliability.walshChar_sum_code_nonneg S C'

/-- All off-diagonal distance-zero pairs contribute `(A₀ - 1)/2` to the
indexed energy. The positive-distance shells give the usual Delsarte sum. -/
theorem indexedDistanceSpectrum_energy {n M : ℕ} (C : Codebook n M) (hM : 0 < M) (z : ℝ) :
    Sz z C = (indexedDistanceSpectrum C 0 - 1) / 2 +
      delsarteEnergy z (indexedDistanceSpectrum C) := by
  let A := indexedDistanceSpectrum C
  have hs : (∑ i : Fin (n + 1), A i * z ^ i.1) = 1 + 2 * Sz z C := by
    change (∑ i : Fin (n + 1), indexedDistanceSpectrum C i * z ^ i.1) = _
    rw [indexedDistanceSpectrum_weighted]
    simp only [distanceIndex, code_pair_kernel_sum_eq_energy C hM]
    have hM' : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
    field_simp [hM']
  have hFilter : (univ : Finset (Fin (n + 1))).filter (fun i => 0 < i.1) = univ.erase 0 := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
    rw [Nat.pos_iff_ne_zero]
    exact not_congr ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have hSplit := sum_erase_add (s := (univ : Finset (Fin (n + 1))))
    (f := fun i => A i * z ^ i.1) (mem_univ 0)
  simp only [Fin.val_zero, pow_zero, mul_one] at hSplit
  unfold delsarteEnergy
  rw [hFilter]
  change Sz z C = (A 0 - 1) / 2 + (1 / 2) * ∑ i ∈ univ.erase 0, A i * z ^ i.1
  linarith only [hs, hSplit]

/-- The Delsarte relaxation controls the energy of indexed codebooks, with
the lost factor of two in total mass accounting for possible repeated words. -/
theorem min_half_SD_le_code_energy {n M : ℕ} (C : Codebook n M) (hM : 2 ≤ M)
    {z : ℝ} (hz : 0 ≤ z) : min (1 / 2 : ℝ) (SD n ((M : ℝ) / 2) z) ≤ Sz z C := by
  let A := indexedDistanceSpectrum C
  have hM' : 0 < M := by omega
  have hRelax := repeats_never_beat_delsarte hz (indexedDistanceSpectrum_zero_ge_one C hM') rfl
    (indexedDistanceSpectrum_nonneg C) (indexedDistanceSpectrum_mass C hM')
    (indexedDistanceSpectrum_moment_nonneg C)
  rw [indexedDistanceSpectrum_energy C hM']
  rcases lt_or_ge (A 0) 2 with hα | hα
  · exact (min_le_right _ _).trans (hRelax.2 hα (by exact_mod_cast hM))
  · exact (min_le_left _ _).trans (hRelax.1 hα)

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in [``indexedDistanceSpectrum_moment_nonneg, ``indexedDistanceSpectrum_energy,
      ``min_half_SD_le_code_energy] do
    let extra := (← collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

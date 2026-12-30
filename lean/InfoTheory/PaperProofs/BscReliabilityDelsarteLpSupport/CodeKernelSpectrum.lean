import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.EnergyExponentBounds
import Lean.Util.CollectAxioms

/-! # Walsh expansion of the weighted pair-distance kernel -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Finset Filter Set
open scoped Topology

private def bitSign (b : Bool) : ℝ := if b then -1 else 1

/-- The unnormalized Walsh coefficient of an indexed codebook. All occurrences
of a word contribute to the sum. -/
def codeWalshCoeff {n M : ℕ} (C : Codebook n M) (S : Finset (Fin n)) : ℝ :=
  ∑ u : Fin M, ∏ t ∈ S, bitSign (C u t)

private theorem pair_kernel_prod {n : ℕ} (x y : Fin n → Bool) (z : ℝ) :
    z ^ hammingDist x y = ∏ t : Fin n,
      ((1 + z) / 2 + (1 - z) / 2 * (bitSign (x t) * bitSign (y t))) := by
  unfold hammingDist
  rw [← prod_const]
  calc
    _ = ∏ t : Fin n, if x t ≠ y t then z else 1 := by rw [prod_filter]
    _ = _ := by
      refine prod_congr rfl fun t _ => ?_
      cases hx : x t <;> cases hy : y t <;> simp [bitSign] <;> ring

private theorem pair_kernel_walsh {n : ℕ} (x y : Fin n → Bool) (z : ℝ) :
    z ^ hammingDist x y = ∑ S : Finset (Fin n),
      ((1 + z) / 2) ^ (n - S.card) * ((1 - z) / 2) ^ S.card *
        ((∏ t ∈ S, bitSign (x t)) * ∏ t ∈ S, bitSign (y t)) := by
  rw [pair_kernel_prod]
  simp_rw [add_comm ((1 + z) / 2)]
  rw [Fintype.prod_add]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_compl, Fintype.card_fin]
  ring

/-- Parseval expansion of the weighted ordered pair-distance sum, including the
diagonal and allowing repeated words. -/
theorem code_pair_kernel_walsh_sum {n M : ℕ} (C : Codebook n M) (z : ℝ) :
    (∑ u : Fin M, ∑ v : Fin M, z ^ hammingDist (C u) (C v)) =
      ∑ S : Finset (Fin n), ((1 + z) / 2) ^ (n - S.card) *
        ((1 - z) / 2) ^ S.card * (codeWalshCoeff C S) ^ 2 := by
  simp_rw [pair_kernel_walsh]
  have hSwap (u : Fin M) : (∑ v : Fin M, ∑ S : Finset (Fin n),
      ((1 + z) / 2) ^ (n - S.card) * ((1 - z) / 2) ^ S.card *
        ((∏ t ∈ S, bitSign (C u t)) * ∏ t ∈ S, bitSign (C v t))) =
      ∑ S : Finset (Fin n), ∑ v : Fin M,
        ((1 + z) / 2) ^ (n - S.card) * ((1 - z) / 2) ^ S.card *
          ((∏ t ∈ S, bitSign (C u t)) * ∏ t ∈ S, bitSign (C v t)) :=
    sum_comm
  simp_rw [hSwap]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  simp only [codeWalshCoeff, pow_two, sum_mul, mul_sum, mul_assoc]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

/-- The empty Walsh subset gives the lower bound used for rates above
`aParam z`. -/
theorem code_pair_kernel_walsh_lower {n M : ℕ} (C : Codebook n M) {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ((1 + z) / 2) ^ n * (M : ℝ) ^ 2 ≤
      ∑ u : Fin M, ∑ v : Fin M, z ^ hammingDist (C u) (C v) := by
  rw [code_pair_kernel_walsh_sum]
  have h := single_le_sum (s := (univ : Finset (Finset (Fin n))))
    (f := fun S => ((1 + z) / 2) ^ (n - S.card) * ((1 - z) / 2) ^ S.card *
      (codeWalshCoeff C S) ^ 2)
    (fun S _ => mul_nonneg
      (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)) (sq_nonneg _))
    (mem_univ (∅ : Finset (Fin n)))
  simpa [codeWalshCoeff] using h

/-- The ordered-pair kernel sum equals the diagonal mass plus twice the
unordered-pair sum. -/
theorem code_pair_kernel_sum_eq_energy {n M : ℕ} (C : Codebook n M) (hM : 0 < M) (z : ℝ) :
    (∑ u : Fin M, ∑ v : Fin M, z ^ hammingDist (C u) (C v)) = (M : ℝ) + 2 * M * Sz z C := by
  classical
  let F (p : Fin M × Fin M) := z ^ hammingDist (C p.1) (C p.2)
  let diagonal (p : Fin M × Fin M) := if p.1 = p.2 then F p else 0
  let upper (p : Fin M × Fin M) := if p.1 < p.2 then F p else 0
  let lower (p : Fin M × Fin M) := if p.2 < p.1 then F p else 0
  have hDiag : ∑ p, diagonal p = (M : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp [diagonal, F, hammingDist]
  have hSymm (i j : Fin M) : F (i, j) = F (j, i) := by
    simp [F, hammingDist, ne_comm]
  have hSame : ∑ p, lower p = ∑ p, upper p := by
    apply Fintype.sum_equiv (Equiv.prodComm (Fin M) (Fin M))
    rintro ⟨i, j⟩
    simp [upper, lower, hSymm]
  have hSplit : (∑ p, F p) = (∑ p, diagonal p) + (∑ p, upper p) + ∑ p, lower p := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl ?_
    rintro ⟨i, j⟩ _
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [diagonal, upper, lower, hij, hij.ne, not_lt_of_ge hij.le]
    · simp [diagonal, upper, lower, hij]
    · simp [diagonal, upper, lower, hij, hij.ne', not_lt_of_ge hij.le]
  have hUp : ∑ p, upper p = (M : ℝ) * Sz z C := by
    unfold Sz upper F
    rw [← sum_filter]
    have hMn : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
    field_simp [hMn]
  calc
    _ = ∑ p, F p := (Fintype.sum_prod_type F).symm
    _ = _ := by rw [hSplit, hDiag, hSame, hUp]; ring

/-- Finite energy lower bound from the trivial Walsh coefficient. -/
theorem code_energy_ge_walsh_trivial {n M : ℕ} (C : Codebook n M) (hM : 0 < M)
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (((1 + z) / 2) ^ n * M - 1) / 2 ≤ Sz z C := by
  have h := code_pair_kernel_walsh_lower C hz0 hz1
  rw [code_pair_kernel_sum_eq_energy C hM z] at h
  have hM' : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  apply (mul_le_mul_iff_of_pos_left hM').mp
  nlinarith only [h]

private theorem sum_pair_kernel_words {n : ℕ} (x : Fin n → Bool) (z : ℝ) :
    (∑ y : Fin n → Bool, z ^ hammingDist x y) = (1 + z) ^ n := by
  simp_rw [pair_kernel_prod]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun t b => ((1 + z) / 2 + (1 - z) / 2 * (bitSign (x t) * bitSign b)))]
  have h (t : Fin n) : (∑ b : Bool,
      ((1 + z) / 2 + (1 - z) / 2 * (bitSign (x t) * bitSign b))) = 1 + z := by
    rw [Fintype.univ_bool]
    cases ht : x t <;> simp [bitSign] <;> ring
  simp only [h, prod_const, card_univ, Fintype.card_fin]

/-- The best indexed code has energy at most the uniform-codebook mean.
The inductive proof chooses each next word with at
most the mean contribution against the words already chosen. -/
theorem SzStar_le_uniform_codebook_mean {n M : ℕ} (hM : 0 < M) {z : ℝ} (hz : 0 ≤ z) :
    SzStar z n M ≤ ((M : ℝ) - 1) * ((1 + z) / 2) ^ n / 2 := by
  let a := ((1 + z) / 2) ^ n
  have hExists (m : ℕ) : ∃ C : Codebook n m,
      (∑ u : Fin m, ∑ v : Fin m, z ^ hammingDist (C u) (C v)) ≤ (m : ℝ) + (m : ℝ) * (m - 1) * a := by
    induction m with
    | zero => exact ⟨fun _ _ => false, by simp⟩
    | succ m ih =>
      obtain ⟨C, hC⟩ := ih
      let w (y : Fin n → Bool) := ∑ u : Fin m, z ^ hammingDist (C u) y
      have hMean : (∑ y : Fin n → Bool, w y) = ∑ _y : Fin n → Bool, (m : ℝ) * a := by
        unfold w
        rw [sum_comm]
        simp_rw [sum_pair_kernel_words]
        simp only [sum_const, card_univ, Fintype.card_fin, Fintype.card_pi_const, Fintype.card_bool,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        dsimp only [a]
        rw [div_pow]
        have hTwo : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
        field_simp [hTwo]
      obtain ⟨y, _, hy⟩ := Finset.exists_le_of_sum_le (s := (univ : Finset (Fin n → Bool)))
        univ_nonempty hMean.le
      let C' : Codebook n (m + 1) := Fin.snoc C y
      refine ⟨C', ?_⟩
      have hSymm (u : Fin m) : hammingDist y (C u) = hammingDist (C u) y := by
        simp only [hammingDist, ne_comm]
      have hNew : (∑ u : Fin (m + 1), ∑ v : Fin (m + 1),
          z ^ hammingDist (C' u) (C' v)) =
          (∑ u : Fin m, ∑ v : Fin m, z ^ hammingDist (C u) (C v)) + 2 * w y + 1 := by
        dsimp only [C']
        simp_rw [Fin.sum_univ_castSucc (n := m), Fin.snoc_castSucc, Fin.snoc_last, sum_add_distrib,
          hSymm]
        rw [show hammingDist y y = 0 by simp [hammingDist], pow_zero]
        unfold w
        ring
      rw [hNew, Nat.cast_succ]
      nlinarith only [hC, hy]
  obtain ⟨C, hC⟩ := hExists M
  rw [code_pair_kernel_sum_eq_energy C hM] at hC
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hUpper : Sz z C ≤ ((M : ℝ) - 1) * a / 2 := by
    apply (mul_le_mul_iff_of_pos_left hM').mp
    nlinarith only [hC]
  have hBdd : BddBelow (Set.range (fun D : Codebook n M => Sz z D)) :=
    ⟨0, by rintro _ ⟨D, rfl⟩; unfold Sz; positivity⟩
  exact (csInf_le hBdd ⟨C, rfl⟩).trans hUpper

private theorem code_pair_base_pow {z : ℝ} (hz0 : 0 < z) (n : ℕ) :
    ((1 + z) / 2) ^ n = (2 : ℝ) ^ (-(n : ℝ) * aParam z) := by
  have hPos : 0 < (1 + z) / 2 := by positivity
  have hBase : log2 ((1 + z) / 2) = -aParam z := by
    unfold aParam
    rw [log2_div (by linarith) (by norm_num), log2_two]
    ring
  have h : log2 (((1 + z) / 2) ^ n) = log2 ((2 : ℝ) ^ (-(n : ℝ) * aParam z)) := by
    rw [log2_pow, hBase, log2_rpow (by norm_num), log2_two]
    ring
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (pow_pos hPos _)) (Set.mem_Ioi.mpr (by positivity))
  exact (div_left_inj₀ log2_pos_log2.ne').mp h

/-- The uniform-codebook estimate gives a lower bound on the actual liminf
with the exact ceiling code size. -/
theorem aParam_sub_rate_le_F_minus {z R : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) (hR : 0 < R) :
    aParam z - R ≤ F_minus z R := by
  let f (n : ℕ) := -(1 / (n : ℝ)) * log2 (SzStar z n (Mn n R))
  have hUpper : IsBoundedUnder (· ≤ ·) atTop f :=
    isBoundedUnder_of_eventually_le ((eventually_gt_atTop (0 : ℕ)).mono
      fun _ hn => (normalized_SzStar_bounds hz0 hz1 hR hn).2)
  change aParam z - R ≤ liminf f atTop
  apply le_liminf_of_le hUpper.isCoboundedUnder_ge
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hM := Mn_ge_two hn hR
  have hS : 0 < SzStar z n (Mn n R) := (div_pos (pow_pos hz0 _)
    (Nat.cast_pos.mpr (by omega : 0 < Mn n R))).trans_le (SzStar_lower hz0 hz1 hM)
  have hSize : ((Mn n R : ℝ) - 1) / 2 ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
    have hPos : 0 < (2 : ℝ) ^ ((n : ℝ) * R) := by positivity
    have hCeil := Nat.ceil_lt_add_one hPos.le
    unfold Mn
    linarith
  have hOpt : SzStar z n (Mn n R) ≤ (2 : ℝ) ^ ((n : ℝ) * (R - aParam z)) := by
    calc
      _ ≤ ((Mn n R : ℝ) - 1) * ((1 + z) / 2) ^ n / 2 :=
        SzStar_le_uniform_codebook_mean (by omega) hz0.le
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * R) * ((1 + z) / 2) ^ n := by
        linarith only [mul_le_mul_of_nonneg_right hSize
          (show 0 ≤ ((1 + z) / 2) ^ n by positivity)]
      _ = _ := by
        rw [code_pair_base_pow hz0, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
  have hLog := log2_le_log2 hS hOpt
  rw [log2_rpow (by norm_num), log2_two, mul_one] at hLog
  change aParam z - R ≤ -(1 / (n : ℝ)) * log2 (SzStar z n (Mn n R))
  rw [show -(1 / (n : ℝ)) * log2 (SzStar z n (Mn n R)) =
    -log2 (SzStar z n (Mn n R)) / (n : ℝ) by ring, le_div_iff₀ hn']
  nlinarith only [hLog]

/-- Above the Bhattacharyya threshold, the trivial Walsh coefficient suffices
for the energy converse, with exact ceiling code size. -/
theorem F_plus_le_above_aParam {z R : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hR : aParam z < R) : F_plus z R ≤ aParam z - R := by
  have hR0 := (aParam_pos hz0 hz1).trans hR
  let α := (1 + z) / 2
  have hPower (n : ℕ) : α ^ n = (2 : ℝ) ^ (-(n : ℝ) * aParam z) := code_pair_base_pow hz0 n
  let f (n : ℕ) := -(1 / (n : ℝ)) * log2 (SzStar z n (Mn n R))
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrowth := (hNat.atTop_mul_const (sub_pos.mpr hR)).eventually (eventually_ge_atTop 1)
  have hEventually : ∀ᶠ n in atTop, f n ≤ aParam z - R + 2 / (n : ℝ) := by
    filter_upwards [hGrowth, eventually_gt_atTop (0 : ℕ)] with n hExp hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    let M := Mn n R
    have hM : 0 < M := zero_lt_two.trans_le (Mn_ge_two hn hR0)
    let X := (2 : ℝ) ^ ((n : ℝ) * (R - aParam z))
    have hTwo : 2 ≤ X := by
      calc
        _ = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two hExp
    have hScale : X ≤ α ^ n * (M : ℝ) := by
      dsimp only [X]
      rw [hPower, show (n : ℝ) * (R - aParam z) = -(n : ℝ) * aParam z + (n : ℝ) * R by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
    obtain ⟨C, hC⟩ := SzStar_attained z n M
    have hLower : X / 4 ≤ SzStar z n M := by
      rw [hC]
      have hEnergy := code_energy_ge_walsh_trivial C hM hz0.le hz1.le
      linarith only [hEnergy, hScale, hTwo]
    have hLog := log2_le_log2 (show 0 < X / 4 by unfold X; positivity) hLower
    have hFour : log2 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log2_pow, log2_two]
      norm_num
    rw [log2_div (by unfold X; positivity) (by norm_num), hFour] at hLog
    dsimp only [X] at hLog
    rw [log2_rpow (by norm_num), log2_two, mul_one] at hLog
    change -(1 / (n : ℝ)) * log2 (SzStar z n M) ≤ _
    rw [show -(1 / (n : ℝ)) * log2 (SzStar z n M) =
      -log2 (SzStar z n M) / (n : ℝ) by ring, div_le_iff₀ hn']
    field_simp [hn'.ne']
    linarith
  have hLower : IsBoundedUnder (· ≥ ·) atTop f :=
    isBoundedUnder_of_eventually_ge ((eventually_gt_atTop (0 : ℕ)).mono
      fun _ hn => (normalized_SzStar_bounds hz0 hz1.le hR0 hn).1)
  have hlim : Tendsto (fun n : ℕ => aParam z - R + 2 / (n : ℝ)) atTop (𝓝 (aParam z - R)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := aParam z - R)).add
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  apply le_of_forall_gt_imp_ge_of_dense
  intro t ht
  change limsup f atTop ≤ t
  apply limsup_le_of_le hLower.isCoboundedUnder_le
  filter_upwards [hEventually, hlim.eventually (Iio_mem_nhds ht)] with n hn htn
  exact hn.trans htn.le

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in [``code_pair_kernel_walsh_sum, ``code_energy_ge_walsh_trivial,
      ``SzStar_le_uniform_codebook_mean, ``aParam_sub_rate_le_F_minus, ``F_plus_le_above_aParam] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

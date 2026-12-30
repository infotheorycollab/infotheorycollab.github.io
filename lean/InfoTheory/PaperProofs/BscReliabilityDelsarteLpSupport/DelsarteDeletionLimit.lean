import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.Barrier
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.DelsarteRateBounds
import Lean.Util.CollectAxioms

/-! # Asymptotic energy bound from finite Delsarte deletion -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Filter Set
open scoped Topology

/-- Every feasible hard-distance spectrum has at most the mass of the cube. -/
theorem D_LP_le_cube (n d : ℕ) : D_LP n d ≤ (2 : ℝ) ^ n := by
  unfold D_LP
  apply csSup_le
  · refine ⟨1, _, singleton_delsarteFeasible n, ?_⟩
    intro i hi _
    have hi₀ : i ≠ 0 := fun h => by simp [h] at hi
    simp [hi₀]
  · rintro M ⟨A, hA, _⟩
    exact delsarte_mass_le_two_pow hA

private theorem normalized_deletion_bound {n k : ℕ} (hn : 0 < n)
    {z R δ v : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1) (hR₀ : 0 < R) (hR₁ : R ≤ 1)
    (hk₀ : 1 ≤ k) (hk₁ : k ≤ n) (hkδ : ((k - 1 : ℕ) : ℝ) ≤ (n : ℝ) * δ)
    (hD : log2 (D_LP n k) ≤ (n : ℝ) * v) (hMargin : 1 ≤ (n : ℝ) * (R - v)) :
    -(1 / (n : ℝ)) * log2 (SD n (Mn n R : ℝ) z) ≤ bParam z * δ + v - R + 2 / (n : ℝ) := by
  let M : ℝ := Mn n R
  let D := D_LP n k
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM : 0 < M := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (Mn_ge_two hn hR₀))
  have hD₀ : 0 < D := zero_lt_one.trans_le (one_le_D_LP n k)
  have hLogM : (n : ℝ) * R ≤ log2 M := (log2_Mn_bounds n hR₀.le).1
  have hLogD : log2 D ≤ (n : ℝ) * v := hD
  have hTwo : 2 ≤ M / D := by
    by_contra! h
    have hLog := log2_lt_log2 (div_pos hM hD₀) h
    rw [log2_div hM.ne' hD₀.ne', log2_two] at hLog
    nlinarith only [hLog, hLogM, hLogD, hMargin]
  let B := z ^ (k - 1) * (M / D) / 4
  have hB : 0 < B := by dsimp only [B]; positivity
  have hSD : B ≤ SD n M z := by
    obtain ⟨A₀, hA₀⟩ := delsarteFeasible_ceil hn hR₀ hR₁
    unfold SD
    have hNonempty : {e : ℝ | ∃ A : Fin (n + 1) → ℝ,
        DelsarteFeasible n M A ∧ e = delsarteEnergy z A}.Nonempty :=
      ⟨delsarteEnergy z A₀, A₀, hA₀, rfl⟩
    apply le_csInf hNonempty
    rintro _ ⟨A, hA, rfl⟩
    have hFinite := delsarte_deletion_energy hk₀ hk₁ hz₀ hz₁.le hA
    change (1 / 2 : ℝ) * z ^ (k - 1) * (M / D - 1) ≤ _ at hFinite
    apply le_trans _ hFinite
    dsimp only [B]
    nlinarith only [mul_le_mul_of_nonneg_left hTwo (pow_nonneg hz₀.le (k - 1))]
  have hLogB := log2_le_log2 hB hSD
  have hFour : log2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log2_pow, log2_two]
    norm_num
  dsimp only [B] at hLogB
  rw [log2_div (by positivity) (by norm_num), hFour,
    log2_mul (pow_ne_zero _ hz₀.ne') (div_pos hM hD₀).ne',
    log2_pow, log2_div hM.ne' hD₀.ne'] at hLogB
  have hDist := mul_le_mul_of_nonneg_left hkδ (bParam_pos hz₀ hz₁).le
  change -(1 / (n : ℝ)) * log2 (SD n M z) ≤ _
  rw [show -(1 / (n : ℝ)) * log2 (SD n M z) = -log2 (SD n M z) / (n : ℝ) by ring,
    div_le_iff₀ hn']
  have hTarget : (bParam z * δ + v - R + 2 / (n : ℝ)) * (n : ℝ) =
      (n : ℝ) * (bParam z * δ + v - R) + 2 := by field_simp [hn'.ne']
  rw [hTarget]
  unfold bParam at hDist ⊢
  nlinarith only [hLogB, hLogM, hLogD, hDist]

/-- The exact hard-distance rate bound and finite deletion inequality imply
the printed LP energy upper exponent. -/
theorem FD_plus_le_of_hard_distance_rate {z R δ U : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1)
    (hR₀ : 0 < R) (hR₁ : R ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hGap : U < R)
    (hRate : limsup (fun n : ℕ =>
      (1 / (n : ℝ)) * log2 (D_LP n ⌈δ * (n : ℝ)⌉₊)) atTop ≤ U) :
    FD_plus z R ≤ bParam z * δ + U - R := by
  let f (n : ℕ) := -(1 / (n : ℝ)) * log2 (SD n (Mn n R : ℝ) z)
  let k (n : ℕ) := ⌈δ * (n : ℝ)⌉₊
  let g (n : ℕ) := (1 / (n : ℝ)) * log2 (D_LP n (k n))
  have hfLo : IsBoundedUnder (· ≥ ·) atTop f := by
    apply isBoundedUnder_of_eventually_ge (a := -(R + 1))
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (normalized_SD_lower hn hz₀ hz₁.le hR₀ hR₁).2
  have hgHi : IsBoundedUnder (· ≤ ·) atTop g := by
    apply isBoundedUnder_of_eventually_le (a := 1)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hD := log2_le_log2 (zero_lt_one.trans_le (one_le_D_LP n (k n))) (D_LP_le_cube n (k n))
    rw [log2_pow, log2_two, mul_one] at hD
    change (1 / (n : ℝ)) * log2 (D_LP n (k n)) ≤ 1
    rw [one_div, inv_mul_eq_div, div_le_one hn']
    exact hD
  apply le_of_forall_gt_imp_ge_of_dense
  intro t ht
  let v := U + min ((R - U) / 2) ((t - (bParam z * δ + U - R)) / 2)
  have hUv : U < v := by
    have := lt_min (by linarith : 0 < (R - U) / 2)
      (by linarith : 0 < (t - (bParam z * δ + U - R)) / 2)
    dsimp [v]; linarith
  have hvR : v < R := by
    dsimp [v]; linarith [min_le_left ((R - U) / 2) ((t - (bParam z * δ + U - R)) / 2)]
  have hvT : bParam z * δ + v - R < t := by
    dsimp [v]; linarith [min_le_right ((R - U) / 2) ((t - (bParam z * δ + U - R)) / 2)]
  change limsup f atTop ≤ t
  apply limsup_le_of_le hfLo.isCoboundedUnder_le
  filter_upwards [eventually_lt_of_limsup_lt (hRate.trans_lt hUv) hgHi,
    eventually_gt_atTop (0 : ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually (Iio_mem_nhds (sub_pos.mpr hvR)),
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).eventually (Iio_mem_nhds (sub_pos.mpr hvT))]
    with n hV hn hM hT
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk₀ : 1 ≤ k n := Nat.ceil_pos.mpr (mul_pos hδ₀ hn')
  have hk₁ : k n ≤ n := Nat.ceil_le.mpr (mul_le_of_le_one_left hn'.le hδ₁)
  have hkδ : ((k n - 1 : ℕ) : ℝ) ≤ (n : ℝ) * δ := by
    rw [Nat.cast_sub hk₀, Nat.cast_one]
    have h := Nat.ceil_lt_add_one (show 0 ≤ δ * (n : ℝ) by positivity)
    change (k n : ℝ) < δ * (n : ℝ) + 1 at h
    rw [mul_comm δ] at h
    linarith only [h]
  change (1 / (n : ℝ)) * log2 (D_LP n (k n)) < v at hV
  change 1 / (n : ℝ) < R - v at hM
  change 2 / (n : ℝ) < t - (bParam z * δ + v - R) at hT
  rw [one_div, inv_mul_eq_div] at hV
  have hD := ((div_lt_iff₀ hn').mp hV).le
  have hMargin := ((div_lt_iff₀ hn').mp hM).le
  exact (normalized_deletion_bound hn hz₀ hz₁ hR₀ hR₁ hk₀ hk₁ hkδ
    (by simpa only [mul_comm v] using hD) (by simpa only [mul_comm (R - v)] using hMargin)).trans
    (by linarith only [hT])

/-- Exact-count hard-distance witnesses at rate r force the normalized
hard-distance LP log-mass to have limsup at least r. -/
theorem rate_le_hard_distance_limsup {r : ℝ} (hr : 0 < r) (d : ℕ → ℕ)
    (hWitness : ∀ᶠ n : ℕ in atTop, ∃ A : Fin (n + 1) → ℝ,
      DelsarteFeasible n (Mn n r : ℝ) A ∧
        ∀ i : Fin (n + 1), 0 < i.val → i.val < d n → A i = 0) :
    r ≤ limsup (fun n : ℕ => (1 / (n : ℝ)) * log2 (D_LP n (d n))) atTop := by
  let f (n : ℕ) := (1 / (n : ℝ)) * log2 (D_LP n (d n))
  have hCap : IsBoundedUnder (· ≤ ·) atTop f := by
    apply isBoundedUnder_of_eventually_le (a := 1)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hLog := log2_le_log2 (zero_lt_one.trans_le (one_le_D_LP n (d n))) (D_LP_le_cube n (d n))
    rw [log2_pow, log2_two, mul_one] at hLog
    change (1 / (n : ℝ)) * log2 (D_LP n (d n)) ≤ 1
    rw [one_div, inv_mul_eq_div, div_le_one (Nat.cast_pos.mpr hn)]
    exact hLog
  apply le_limsup_of_frequently_le _ hCap
  apply Eventually.frequently
  filter_upwards [hWitness, eventually_gt_atTop (0 : ℕ)] with n ⟨A, hA, hZero⟩ hn
  have hMass : (Mn n r : ℝ) ≤ D_LP n (d n) :=
    le_csSup (D_LP_bddAbove n (d n)) ⟨A, hA, hZero⟩
  have hM : (0 : ℝ) < Mn n r := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (Mn_ge_two hn hr))
  have hLog := (log2_Mn_bounds n hr.le).1.trans (log2_le_log2 hM hMass)
  change r ≤ (1 / (n : ℝ)) * log2 (D_LP n (d n))
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm]
  exact hLog

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in #[``D_LP_le_cube, ``FD_plus_le_of_hard_distance_rate,
      ``rate_le_hard_distance_limsup] do
    let extra := (← collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

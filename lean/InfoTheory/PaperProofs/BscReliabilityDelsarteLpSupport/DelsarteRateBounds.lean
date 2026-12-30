import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BoxEnergyPrimal
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.RateRounding

/-! # Nonemptiness and basic rate bounds for the unconditional Delsarte program -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Finset Filter Set
open scoped Topology

private lemma krawtchoukNorm_degree_zero (n i : ℕ) : krawtchoukNorm n 0 i = 1 := by
  unfold krawtchoukNorm krawtchouk
  simp [realChoose]

private lemma binomWeight_sum (n : ℕ) :
    ∑ i : Fin (n + 1), binomWeight n i.1 = 1 := by
  let c (k : Fin (n + 1)) : ℝ := if k = 0 then 1 else 0
  have h := normalized_krawtchouk_polynomial_mean c (by simp [c])
  simpa [c, ite_mul, krawtchoukNorm_degree_zero] using h

private lemma binomWeight_basis_mean (n : ℕ) (j : Fin (n + 1)) :
    0 ≤ ∑ i : Fin (n + 1), binomWeight n i.1 * krawtchoukNorm n j.1 i.1 := by
  by_cases hj : j = 0
  · subst j
    simp [krawtchoukNorm_degree_zero, binomWeight_sum]
  · let c (k : Fin (n + 1)) : ℝ := (if k = 0 then 1 else 0) + if k = j then 1 else 0
    have hc : c 0 = 1 := by simp [c, Ne.symm hj]
    have h := normalized_krawtchouk_polynomial_mean c hc
    simp only [c, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.val_zero, krawtchoukNorm_degree_zero,
      mul_add, mul_one, binomWeight_sum] at h
    linarith

/-- The complete cube's binomial spectrum is Delsarte-feasible. -/
theorem delsarteFeasible_binomial (n : ℕ) :
    DelsarteFeasible n ((2 : ℝ) ^ n)
      (fun i : Fin (n + 1) => (2 : ℝ) ^ n * binomWeight n i.1) where
  A0_eq_one := by simp [binomWeight]
  nonneg := fun i => by unfold binomWeight; positivity
  mass_eq := by rw [← mul_sum, binomWeight_sum, mul_one]
  krawtchouk_nonneg := fun j => by
    simp_rw [mul_assoc, ← mul_sum]
    exact mul_nonneg (by positivity) (binomWeight_basis_mean n j)

/-- The real linear program is nonempty at the exact integer message count. -/
theorem delsarteFeasible_ceil {n : ℕ} {R : ℝ} (hn : 0 < n) (hR₀ : 0 < R) (hR₁ : R ≤ 1) :
    ∃ A : Fin (n + 1) → ℝ, DelsarteFeasible n (Mn n R : ℝ) A := by
  have hMass : (Mn n R : ℝ) ≤ (2 : ℝ) ^ n := by
    have h : (2 : ℝ) ^ ((n : ℝ) * R) ≤ ((2 ^ n : ℕ) : ℝ) := by
      push_cast
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_of_le_one_right (Nat.cast_nonneg n) hR₁)
    exact_mod_cast (show Mn n R ≤ 2 ^ n from Nat.ceil_le.mpr h)
  have hOne : (1 : ℝ) ≤ Mn n R := by
    exact_mod_cast (show 1 ≤ Mn n R from (by decide : 1 ≤ 2).trans (Mn_ge_two hn hR₀))
  obtain ⟨A, hA, _, _⟩ := delsarteFeasible_mix_singleton (delsarteFeasible_binomial n) hOne hMass
  exact ⟨A, hA⟩

/-- The optimal linear-program energy is positive and its logarithmic exponent
is bounded below at each positive blocklength. -/
theorem normalized_SD_lower {n : ℕ} {z R : ℝ} (hn : 0 < n)
    (hz₀ : 0 < z) (hz₁ : z ≤ 1) (hR₀ : 0 < R) (hR₁ : R ≤ 1) :
    0 < SD n (Mn n R : ℝ) z ∧
      -(R + 1) ≤ -(1 / (n : ℝ)) * log2 (SD n (Mn n R : ℝ) z) := by
  obtain ⟨A, hA⟩ := delsarteFeasible_ceil hn hR₀ hR₁
  have hTwo : (2 : ℝ) ≤ Mn n R := by exact_mod_cast Mn_ge_two hn hR₀
  have hSD₀ : 0 < SD n (Mn n R : ℝ) z :=
    (div_pos (mul_pos (by linarith) (pow_pos hz₀ n)) (by norm_num)).trans_le
      (SD_ge_mass_mul_pow hz₀ hz₁ ⟨A, hA⟩)
  have hEnergy₀ {B : Fin (n + 1) → ℝ} (hB : DelsarteFeasible n (Mn n R : ℝ) B) :
      0 ≤ delsarteEnergy z B := by
    unfold delsarteEnergy
    exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => mul_nonneg (hB.nonneg i) (by positivity))
  have hEnergy : delsarteEnergy z A ≤ (Mn n R : ℝ) := by
    have hSum : ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => 0 < i.1),
          A i * z ^ i.1 ≤ Mn n R := by
      calc
        _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => 0 < i.1), A i :=
          sum_le_sum fun i _ => mul_le_of_le_one_right (hA.nonneg i) (pow_le_one₀ hz₀.le hz₁)
        _ ≤ ∑ i : Fin (n + 1), A i :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hA.nonneg i)
        _ = _ := hA.mass_eq
    exact (mul_le_of_le_one_left (by linarith : 0 ≤ (Mn n R : ℝ)) (by norm_num :
      (1 / 2 : ℝ) ≤ 1)).trans' (mul_le_mul_of_nonneg_left hSum (by norm_num))
  have hSD : SD n (Mn n R : ℝ) z ≤ Mn n R := by
    have hBdd : BddBelow {s : ℝ | ∃ B, DelsarteFeasible n (Mn n R : ℝ) B ∧
        s = delsarteEnergy z B} := ⟨0, by rintro _ ⟨B, hB, rfl⟩; exact hEnergy₀ hB⟩
    exact (csInf_le hBdd ⟨A, hA, rfl⟩).trans hEnergy
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLog := (log2_le_log2 hSD₀ hSD).trans (log2_Mn_bounds n hR₀.le).2
  refine ⟨hSD₀, ?_⟩
  calc
    -(R + 1) ≤ -(R + 1 / (n : ℝ)) := by
      have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [(div_le_one hn').mpr hn₁]
    _ = -(1 / (n : ℝ)) * ((n : ℝ) * R + 1) := by field_simp [hn'.ne']
    _ ≤ _ := mul_le_mul_of_nonpos_left hLog (neg_nonpos.mpr (by positivity))

theorem normalized_SD_upper {n : ℕ} {z R : ℝ} (hn : 0 < n)
    (hz₀ : 0 < z) (hz₁ : z ≤ 1) (hR₀ : 0 < R) (hR₁ : R ≤ 1) :
    -(1 / (n : ℝ)) * log2 (SD n (Mn n R : ℝ) z) ≤ bParam z + 1 := by
  have hTwo : (2 : ℝ) ≤ Mn n R := by exact_mod_cast Mn_ge_two hn hR₀
  have hLow : z ^ n / 2 ≤ SD n (Mn n R : ℝ) z := by
    apply le_trans _ (SD_ge_mass_mul_pow hz₀ hz₁ (delsarteFeasible_ceil hn hR₀ hR₁))
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) (by linarith)) (by norm_num)
  have hLog := log2_le_log2 (by positivity) hLow
  rw [log2_div (pow_ne_zero _ hz₀.ne') (by norm_num), log2_pow, log2_two] at hLog
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ -(1 / (n : ℝ)) * ((n : ℝ) * log2 z - 1) :=
      mul_le_mul_of_nonpos_left hLog (neg_nonpos.mpr (by positivity))
    _ = bParam z + 1 / (n : ℝ) := by rw [bParam]; field_simp [hn'.ne'] <;> ring
    _ ≤ _ := add_le_add le_rfl ((div_le_one hn').mpr hn₁)

/-- Energy envelopes of exact-mass feasible spectra bound the LP liminf. -/
theorem FD_minus_ge_of_finite_energy_envelopes {z R L : ℝ} (hz₀ : 0 < z) (hz₁ : z ≤ 1)
    (hR₀ : 0 < R) (hR₁ : R ≤ 1) (B : ℕ → ℝ)
    (hFinite : ∀ᶠ n : ℕ in atTop, ∃ A : Fin (n + 1) → ℝ,
      DelsarteFeasible n (Mn n R : ℝ) A ∧ delsarteEnergy z A ≤ B n)
    (hB : Tendsto (fun n : ℕ => -(1 / (n : ℝ)) * log2 (B n)) atTop (𝓝 L)) :
    L ≤ FD_minus z R := by
  let f (n : ℕ) := -(1 / (n : ℝ)) * log2 (SD n (Mn n R : ℝ) z)
  have hUpper : IsBoundedUnder (· ≤ ·) atTop f := by
    apply isBoundedUnder_of_eventually_le (a := bParam z + 1)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact normalized_SD_upper hn hz₀ hz₁ hR₀ hR₁
  apply le_of_forall_lt_imp_le_of_dense
  intro t ht
  change t ≤ liminf f atTop
  apply le_liminf_of_le hUpper.isCoboundedUnder_ge
  filter_upwards [hFinite, eventually_gt_atTop (0 : ℕ), hB.eventually (Ioi_mem_nhds ht)]
    with n ⟨A, hA, hAB⟩ hn htB
  have hSD : SD n (Mn n R : ℝ) z ≤ B n := by
    unfold SD
    have hNonneg : BddBelow {e : ℝ | ∃ A : Fin (n + 1) → ℝ,
        DelsarteFeasible n (Mn n R : ℝ) A ∧ e = delsarteEnergy z A} := by
      refine ⟨0, ?_⟩
      rintro _ ⟨C, hC, rfl⟩
      unfold delsarteEnergy
      exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => mul_nonneg (hC.nonneg i) (by positivity))
    exact (csInf_le hNonneg ⟨A, hA, rfl⟩).trans hAB
  have hLog := log2_le_log2 (normalized_SD_lower hn hz₀ hz₁ hR₀ hR₁).1 hSD
  exact htB.le.trans (mul_le_mul_of_nonpos_left hLog (neg_nonpos.mpr (by positivity)))

/-- A finite dual inequality with the diagonal below half the message count
gives a bound on the normalized log of the actual LP optimum. -/
private theorem normalized_SD_le_of_energy_envelope {n : ℕ} (hn : 0 < n)
    {R z d B : ℝ} (hR₀ : 0 < R) (hR₁ : R ≤ 1) (hB₀ : 0 < B)
    (hDiag : 2 * d ≤ (Mn n R : ℝ))
    (hDual : ∀ {A : Fin (n + 1) → ℝ}, DelsarteFeasible n (Mn n R : ℝ) A →
      (Mn n R : ℝ) ≤ d + 2 * B * delsarteEnergy z A) :
    -(1 / (n : ℝ)) * log2 (SD n (Mn n R : ℝ) z) ≤ log2 B / (n : ℝ) - R + 2 / (n : ℝ) := by
  obtain ⟨A, hA⟩ := delsarteFeasible_ceil hn hR₀ hR₁
  let M : ℝ := Mn n R
  have hM : 0 < M := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (Mn_ge_two hn hR₀))
  change 2 * d ≤ M at hDiag
  have hEnergy : M / (4 * B) ≤ SD n M z := by
    unfold SD
    have hNonempty : {e : ℝ | ∃ C : Fin (n + 1) → ℝ,
        DelsarteFeasible n M C ∧ e = delsarteEnergy z C}.Nonempty :=
      ⟨delsarteEnergy z A, A, hA, rfl⟩
    apply le_csInf hNonempty
    rintro _ ⟨A', hA', rfl⟩
    apply (div_le_iff₀ (by positivity)).mpr
    have hBound : M ≤ d + 2 * B * delsarteEnergy z A' := hDual hA'
    linarith only [hDiag, hBound]
  have hLog := log2_le_log2 (div_pos hM (by positivity)) hEnergy
  have hFour : log2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log2_pow, log2_two]
    norm_num
  rw [log2_div hM.ne' (by positivity), log2_mul (by norm_num) hB₀.ne', hFour] at hLog
  have hLogM : (n : ℝ) * R ≤ log2 M := (log2_Mn_bounds n hR₀.le).1
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  change -(1 / (n : ℝ)) * log2 (SD n M z) ≤ _
  rw [show -(1 / (n : ℝ)) * log2 (SD n M z) = -log2 (SD n M z) / (n : ℝ) by ring,
    div_le_iff₀ hn']
  have hClear : (log2 B / (n : ℝ) - R + 2 / (n : ℝ)) * (n : ℝ) =
      log2 B - (n : ℝ) * R + 2 := by field_simp [hn'.ne']
  rw [hClear]
  linarith only [hLog, hLogM]

/-- A finite dual-energy inequality and a convergent shell exponent give an
upper bound on the actual LP limsup. -/
theorem FD_plus_le_of_finite_energy_envelopes {z R L : ℝ} (hz₀ : 0 < z) (hz₁ : z ≤ 1)
    (hR₀ : 0 < R) (hR₁ : R ≤ 1) (d B : ℕ → ℝ)
    (hFinite : ∀ᶠ n : ℕ in atTop,
      0 < B n ∧ 2 * d n ≤ (Mn n R : ℝ) ∧ ∀ {A : Fin (n + 1) → ℝ},
        DelsarteFeasible n (Mn n R : ℝ) A →
          (Mn n R : ℝ) ≤ d n + 2 * B n * delsarteEnergy z A)
    (hB : Tendsto (fun n : ℕ => log2 (B n) / (n : ℝ)) atTop (𝓝 L)) :
    FD_plus z R ≤ L - R := by
  let f (n : ℕ) := -(1 / (n : ℝ)) * log2 (SD n (Mn n R : ℝ) z)
  have hLower : IsBoundedUnder (· ≥ ·) atTop f := by
    apply isBoundedUnder_of_eventually_ge (a := -(R + 1))
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (normalized_SD_lower hn hz₀ hz₁ hR₀ hR₁).2
  have hComparison : ∀ᶠ n : ℕ in atTop, f n ≤ log2 (B n) / (n : ℝ) - R + 2 / (n : ℝ) := by
    filter_upwards [hFinite, eventually_gt_atTop (0 : ℕ)] with n ⟨hB₀, hDiag, hDual⟩ hn
    exact normalized_SD_le_of_energy_envelope hn hR₀ hR₁ hB₀ hDiag hDual
  have hBound : Tendsto (fun n : ℕ => log2 (B n) / (n : ℝ) - R + 2 / (n : ℝ))
      atTop (𝓝 (L - R)) := by
    simpa only [add_zero] using (hB.sub tendsto_const_nhds).add
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  apply le_of_forall_gt_imp_ge_of_dense
  intro t ht
  change limsup f atTop ≤ t
  apply limsup_le_of_le hLower.isCoboundedUnder_le
  filter_upwards [hComparison, hBound.eventually (Iio_mem_nhds ht)] with n hn hnt
  exact hn.trans hnt.le

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in #[``delsarteFeasible_ceil, ``normalized_SD_lower, ``normalized_SD_upper,
      ``FD_minus_ge_of_finite_energy_envelopes, ``FD_plus_le_of_finite_energy_envelopes] do
    let extra := (← collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

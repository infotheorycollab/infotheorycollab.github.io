import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SamorodnitskySpectra
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.DelsarteSpectrumRescaling
import Lean.Util.CollectAxioms

/-! # Weighted energy of the exact-mass Samorodnitsky spectrum -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Finset Filter Set
open scoped Topology

private theorem middle_choose_bound (n : ℕ) :
    (2 : ℝ) ^ n ≤ ((n : ℝ) + 1) * (n.choose (n / 2) : ℝ) := by
  have hNat : 2 ^ n ≤ (n + 1) * n.choose (n / 2) := by
    rw [← Nat.sum_range_choose n]
    calc
      _ ≤ ∑ _ ∈ range (n + 1), n.choose (n / 2) :=
        sum_le_sum fun i _ => Nat.choose_le_middle i n
      _ = _ := by simp
  exact_mod_cast hNat

private theorem shell_density_bound {n d : ℕ} (hd : 1 ≤ d) (hdm : d ≤ n / 2)
    {M c : ℝ} (hM : 1 < M) (hc : 0 < c)
    {A : Fin (n + 1) → ℝ} (hA : DelsarteFeasible n M A)
    (hShape : ∀ i : Fin (n + 1), 0 < i.val → A i = c * samorodnitskyShell n d i) :
    c / (M - 1) ≤ ((n : ℝ) + 1) / (2 : ℝ) ^ n := by
  let mid : Fin (n + 1) := ⟨n / 2, Nat.lt_succ_of_le (Nat.div_le_self n 2)⟩
  have hmid : 0 < mid.val := hd.trans hdm
  have hmid0 : mid ≠ 0 := fun h => by simp [h] at hmid
  have hMidShell : (n.choose (n / 2) : ℝ) ≤ samorodnitskyShell n d mid := by
    unfold samorodnitskyShell
    change (n.choose (n / 2) : ℝ) ≤
      if n / 2 < d then 0 else (if n / 2 = d then (d : ℝ) + 1 else 1) * (n.choose (n / 2) : ℝ)
    rw [ite_eq_right (not_lt.mpr hdm)]
    split_ifs
    · exact le_mul_of_one_le_left (Nat.cast_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg d))
    · rw [one_mul]
  have hAMid : A mid + A 0 ≤ M := by
    have hPair : ∑ j ∈ ({mid, 0} : Finset (Fin (n + 1))), A j ≤ ∑ j, A j :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hA.nonneg j)
    simpa [hmid0, hA.mass_eq] using hPair
  have hFixed : c * (n.choose (n / 2) : ℝ) ≤ M - 1 := by
    have h := (mul_le_mul_of_nonneg_left hMidShell hc.le).trans_eq (hShape mid hmid).symm
    rw [hA.A0_eq_one] at hAMid
    linarith only [h, hAMid]
  apply (div_le_div_iff₀ (sub_pos.mpr hM) (by positivity)).mpr
  calc
    _ ≤ c * (((n : ℝ) + 1) * (n.choose (n / 2) : ℝ)) :=
      mul_le_mul_of_nonneg_left (middle_choose_bound n) hc.le
    _ = ((n : ℝ) + 1) * (c * (n.choose (n / 2) : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hFixed (by positivity)

private theorem rescaled_shell_cap {n d : ℕ} {M T c : ℝ} (hdN : d ≤ n)
    (hM : 1 < M) (hT : 1 ≤ T) (hc : 0 < c)
    (hRatio : c / (M - 1) ≤ ((n : ℝ) + 1) / (2 : ℝ) ^ n)
    {A : Fin (n + 1) → ℝ}
    (hShape : ∀ i : Fin (n + 1), 0 < i.val → A i = c * samorodnitskyShell n d i)
    (i : Fin (n + 1)) (hi : 0 < i.val) :
    ((T - 1) / (M - 1)) * A i ≤ T * ((n : ℝ) + 1) ^ 2 * binomWeight n i.val := by
  have hShell : samorodnitskyShell n d i ≤ ((n : ℝ) + 1) * (n.choose i.val : ℝ) := by
    unfold samorodnitskyShell
    split_ifs with hBelow hAt
    · positivity
    · have hd : (d : ℝ) ≤ n := by exact_mod_cast hdN
      exact mul_le_mul_of_nonneg_right (add_le_add hd le_rfl) (Nat.cast_nonneg _)
    · simpa only [one_mul] using
        le_mul_of_one_le_left (Nat.cast_nonneg (n.choose i.val))
          (show 1 ≤ (n : ℝ) + 1 from le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hShell0 : 0 ≤ samorodnitskyShell n d i := by
    unfold samorodnitskyShell
    split_ifs <;> positivity
  have hTRatio : (T - 1) * (c / (M - 1)) ≤ T * (((n : ℝ) + 1) / (2 : ℝ) ^ n) :=
    mul_le_mul (sub_le_self _ (by norm_num)) hRatio (by positivity) (zero_le_one.trans hT)
  calc
    _ = (T - 1) * (c / (M - 1)) * samorodnitskyShell n d i := by rw [hShape i hi]; ring
    _ ≤ _ := (mul_le_mul hTRatio hShell hShell0 (by positivity)).trans_eq (by unfold binomWeight; ring)

private theorem rescaled_spectrum_energy {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d) (hdm : d ≤ n / 2)
    {M T c z : ℝ} (hM : 1 < M) (hT : 1 ≤ T) (hc : 0 < c) (hz₀ : 0 < z) (hz₁ : z < 1)
    {A : Fin (n + 1) → ℝ} (hA : DelsarteFeasible n M A)
    (hShape : ∀ i : Fin (n + 1), 0 < i.val → A i = c * samorodnitskyShell n d i) :
    let C : Fin (n + 1) → ℝ := fun i => if i = 0 then 1 else ((T - 1) / (M - 1)) * A i
    delsarteEnergy z C ≤ (1 / 2 : ℝ) * (T * ((n : ℝ) + 1) ^ 2) *
      (2 : ℝ) ^ (-(n : ℝ) * Gz z (max (qParam z) ((d : ℝ) / n))) := by
  intro C
  let d' := (d : ℝ) / n
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdN : d ≤ n := hdm.trans (Nat.div_le_self _ _)
  have hdn : d < n := hdm.trans_lt (Nat.div_lt_self hn (by decide))
  have hd' : d' < 1 := (div_lt_one hn').mpr (Nat.cast_lt.mpr hdn)
  have hScale : (n : ℝ) * d' = d := by dsimp [d']; field_simp
  let b := T * ((n : ℝ) + 1) ^ 2
  let S := (univ : Finset (Fin (n + 1))).filter (fun i => (n : ℝ) * d' ≤ (i.val : ℝ))
  let P := (univ : Finset (Fin (n + 1))).filter (fun i => 0 < i.val)
  have hSub : S ⊆ P := by
    intro i hi
    have hiD := (mem_filter.mp hi).2
    rw [hScale] at hiD
    exact mem_filter.mpr ⟨mem_univ _, hd.trans (Nat.cast_le.mp hiD)⟩
  have hOutside : ∀ i ∈ P, i ∉ S → C i * z ^ i.val = 0 := by
    intro i hiP hiS
    have hi := (mem_filter.mp hiP).2
    have hi₀ : i ≠ 0 := fun h => by simp [h] at hi
    have hiD : i.val < d := by
      by_contra! h
      exact hiS (mem_filter.mpr ⟨mem_univ _, by rw [hScale]; exact_mod_cast h⟩)
    simp [C, hi₀, hShape i hi, samorodnitskyShell, hiD]
  have hCoeff (i : Fin (n + 1)) (hiS : i ∈ S) : C i ≤ b * binomWeight n i.val := by
    have hi := (mem_filter.mp (hSub hiS)).2
    have hi₀ : i ≠ 0 := fun h => by simp [h] at hi
    simpa [C, hi₀, b] using rescaled_shell_cap hdN hM hT hc
      (shell_density_bound hd hdm hM hc hA hShape) hShape i hi
  have hShells := binom_shell_tail_le_rpow_Gz n hz₀ hz₁ hd'
  unfold delsarteEnergy
  rw [← sum_subset hSub hOutside]
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ i ∈ S, b * (binomWeight n i.val * z ^ i.val) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum fun i hi => by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hCoeff i hi) (pow_nonneg hz₀.le _)
    _ = (1 / 2 : ℝ) * b * ∑ i ∈ S, binomWeight n i.val * z ^ i.val := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hShells (by dsimp [b]; positivity)

/-- The binomial tails of the cited witness imply the weighted primal barrier
at every distance on or above the tilting distance. -/
theorem samorodnitsky_weighted_energy_lower (input : SamorodnitskySpectrumInput)
    {z R δ : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2))
    (hR₀ : 0 < R) (hR₁ : R ≤ 1) (hRδ : R < rSamorodnitsky δ) (hq : qParam z ≤ δ) :
    Gz z δ - R ≤ FD_minus z R := by
  obtain ⟨d, hD, hSpecs⟩ := input.spectrum hδ hR₀ hRδ
  let v (n : ℕ) := max (qParam z) ((d n : ℝ) / (n : ℝ))
  let B (n : ℕ) := ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ ((n : ℝ) * (R - Gz z (v n)))
  apply FD_minus_ge_of_finite_energy_envelopes hz₀ hz₁.le hR₀ hR₁ B
  · filter_upwards [hSpecs, eventually_gt_atTop (0 : ℕ)] with n
        ⟨hd, hdm, M, c, A, hMass, hc, hA, hShape⟩ hn
    let T : ℝ := Mn n R
    have hTwo : 2 ≤ T := by
      change (2 : ℝ) ≤ Mn n R
      exact_mod_cast Mn_ge_two hn hR₀
    have hT : 1 ≤ T := by linarith
    have hM : 1 < M := by
      change T ≤ M at hMass
      linarith
    refine ⟨_, delsarteFeasible_scale_offDiagonal hA hM hT hMass, ?_⟩
    refine (rescaled_spectrum_energy hn hd hdm hM hT hc hz₀ hz₁ hA hShape).trans ?_
    have hCeil := Mn_upper (n := n) hR₀.le
    change T ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R) at hCeil
    calc
      _ ≤ ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ ((n : ℝ) * R) *
          (2 : ℝ) ^ (-(n : ℝ) * Gz z (v n)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith only [mul_le_mul_of_nonneg_right hCeil (sq_nonneg ((n : ℝ) + 1))]
      _ = B n := by
        dsimp only [B]
        rw [mul_assoc, ← Real.rpow_add zero_lt_two]
        congr 2
        ring
  · have hV : Tendsto v atTop (𝓝 δ) := by
      simpa only [v, max_eq_right hq] using (tendsto_const_nhds (x := qParam z)).max hD
    have hCont : Continuous (Gz z) :=
      ((continuous_const.mul continuous_id).add continuous_const).sub continuous_h2
    have hSmall := tendsto_log2_succ_over_n.const_mul (2 : ℝ)
    have hLimit : Tendsto (fun n : ℕ => Gz z (v n) - R - 2 * (log2 ((n : ℝ) + 1) / (n : ℝ)))
        atTop (𝓝 (Gz z δ - R)) := by
      simpa only [Function.comp_apply, mul_zero, sub_zero] using
        ((hCont.continuousAt.tendsto.comp hV).sub tendsto_const_nhds).sub hSmall
    refine hLimit.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    dsimp only [B]
    rw [log2_mul (by positivity) (Real.rpow_pos_of_pos (by norm_num) _).ne',
      log2_pow, log2_rpow (by norm_num), log2_two, mul_one]
    field_simp [hn']
    ring

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  let extra := (← collectAxioms ``samorodnitsky_weighted_energy_lower).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "samorodnitsky_weighted_energy_lower depends on disallowed axioms: {extra}"

import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.DelsarteRateBounds
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.Barrier
import Lean.Util.CollectAxioms

/-! # An unconditional binomial-spectrum energy lower exponent -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Finset Filter Set
open scoped Topology

/-- Mixing the full binary cube with the singleton spectrum bounds the
optimal energy at every feasible mass. -/
theorem SD_le_binomial_energy {n : ℕ} (hn : 0 < n) {M z : ℝ}
    (hM₁ : 1 ≤ M) (hM₂ : M ≤ (2 : ℝ) ^ n) (hz : 0 < z) :
    SD n M z ≤ M * (1 + z) ^ n / (2 : ℝ) ^ n := by
  let N : ℝ := (2 : ℝ) ^ n
  let α := (M - 1) / (N - 1)
  let full (i : Fin (n + 1)) := N * binomWeight n i.1
  let single (i : Fin (n + 1)) : ℝ := if i = 0 then 1 else 0
  let A (i : Fin (n + 1)) := α * full i + (1 - α) * single i
  change M ≤ N at hM₂
  have hM₀ : 0 < M := zero_lt_one.trans_le hM₁
  have hN : 2 ≤ N := by
    dsimp only [N]
    exact le_self_pow₀ one_le_two hn.ne'
  have hα₀ : 0 ≤ α := div_nonneg (by linarith) (by linarith)
  have hα₁ : α ≤ 1 := (div_le_one (by linarith : 0 < N - 1)).mpr (by linarith only [hM₂])
  have hFull : DelsarteFeasible n N full := delsarteFeasible_binomial n
  have hSingle : DelsarteFeasible n 1 single := singleton_delsarteFeasible n
  have hA : DelsarteFeasible n M A := {
    A0_eq_one := by simp [A, hFull.A0_eq_one, hSingle.A0_eq_one] <;> ring
    nonneg := fun i => add_nonneg (mul_nonneg hα₀ (hFull.nonneg i))
      (mul_nonneg (sub_nonneg.mpr hα₁) (hSingle.nonneg i))
    mass_eq := by
      simp only [A, sum_add_distrib, ← mul_sum, hFull.mass_eq, hSingle.mass_eq, mul_one]
      dsimp only [α]
      field_simp [show N - 1 ≠ 0 by linarith] <;> ring
    krawtchouk_nonneg := fun j => by
      simp only [A, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
      exact add_nonneg (mul_nonneg hα₀ (hFull.krawtchouk_nonneg j))
        (mul_nonneg (sub_nonneg.mpr hα₁) (hSingle.krawtchouk_nonneg j))
  }
  have hαN : α * N ≤ 2 * M := by
    dsimp only [α]
    rw [div_mul_eq_mul_div₀]
    apply (div_le_iff₀ (show 0 < N - 1 by linarith)).mpr
    nlinarith only [mul_nonneg (show 0 ≤ M by linarith) (show 0 ≤ N - 2 by linarith), hN]
  have hShell (i : Fin (n + 1)) (hi : 0 < i.1) : A i ≤ 2 * M * binomWeight n i.1 := by
    have hi₀ : i ≠ 0 := fun he => by simp [he] at hi
    simp only [A, single, if_neg hi₀, mul_zero, add_zero, full, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hαN (by unfold binomWeight; positivity)
  have hBinomial :
      ∑ i : Fin (n + 1), binomWeight n i.1 * z ^ i.1 ≤ (1 + z) ^ n / N := by
    simpa [N, div_pow] using binom_shell_tail_chernoff n (d := 0) hz le_rfl
  have hEnergy : delsarteEnergy z A ≤ M * (1 + z) ^ n / N := by
    unfold delsarteEnergy
    have hWeighted : ∑ i ∈ (univ : Finset (Fin (n + 1))).filter (fun i => 0 < i.1),
        A i * z ^ i.1 ≤ (2 * M) * ∑ i : Fin (n + 1), binomWeight n i.1 * z ^ i.1 := by
      rw [mul_sum]
      calc
        _ ≤ ∑ i ∈ (univ : Finset (Fin (n + 1))).filter (fun i => 0 < i.1),
            (2 * M) * (binomWeight n i.1 * z ^ i.1) := by
          refine sum_le_sum fun i hi => ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hShell i (mem_filter.mp hi).2) (pow_nonneg hz.le _)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun i _ _ => by unfold binomWeight; positivity)
    calc
      _ ≤ (1 / 2) * ((2 * M) * ∑ i : Fin (n + 1), binomWeight n i.1 * z ^ i.1) :=
        mul_le_mul_of_nonneg_left hWeighted (by norm_num)
      _ ≤ _ := by
        calc
          _ ≤ (1 / 2) * ((2 * M) * ((1 + z) ^ n / N)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBinomial (by linarith)) (by norm_num)
          _ = _ := by ring
  have hBdd : BddBelow {e : ℝ | ∃ B, DelsarteFeasible n M B ∧ e = delsarteEnergy z B} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨B, hB, rfl⟩
    unfold delsarteEnergy
    exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => mul_nonneg (hB.nonneg i) (by positivity))
  exact (csInf_le hBdd ⟨A, hA, rfl⟩).trans hEnergy

/-- The binomial spectrum gives the random-coding energy line as a lower
bound on both actual LP exponents. -/
theorem binomial_lower_Delsarte_exponents {z R : ℝ} (hz₀ : 0 < z) (hz₁ : z ≤ 1)
    (hR₀ : 0 < R) (hR₁ : R ≤ 1) :
    aParam z - R ≤ FD_minus z R ∧ FD_minus z R ≤ FD_plus z R := by
  let f (n : ℕ) := -(1 / (n : ℝ)) * log2 (SD n (Mn n R : ℝ) z)
  have hFinite : ∀ᶠ n : ℕ in atTop, aParam z - R - 1 / (n : ℝ) ≤ f n ∧ f n ≤ bParam z + 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    let M : ℝ := Mn n R
    obtain ⟨A, hA⟩ := delsarteFeasible_ceil hn hR₀ hR₁
    have hM : 2 ≤ M := by
      change (2 : ℝ) ≤ Mn n R
      exact_mod_cast Mn_ge_two hn hR₀
    have hM₀ : 0 < M := by linarith
    have hM₁ : 1 ≤ M := by linarith
    have hCap := SD_le_binomial_energy hn hM₁ (delsarte_mass_le_two_pow hA) hz₀
    have hSD₀ : 0 < SD n M z := (normalized_SD_lower hn hz₀ hz₁ hR₀ hR₁).1
    have hLogU := log2_le_log2 hSD₀ hCap
    rw [log2_div (by positivity) (by positivity), log2_mul hM₀.ne' (by positivity),
      log2_pow, log2_pow, log2_two, mul_one] at hLogU
    have hLogM : log2 M ≤ (n : ℝ) * R + 1 := (log2_Mn_bounds n hR₀.le).2
    have hLog : log2 (SD n M z) ≤ (n : ℝ) * (R - aParam z) + 1 := by
      unfold aParam
      nlinarith only [hLogU, hLogM]
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hSign : -(1 / (n : ℝ)) ≤ 0 := neg_nonpos.mpr (by positivity)
    refine ⟨?_, normalized_SD_upper hn hz₀ hz₁ hR₀ hR₁⟩
    calc
      _ = -(1 / (n : ℝ)) * ((n : ℝ) * (R - aParam z) + 1) := by field_simp [hn'.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonpos_left hLog hSign
  have hBound : Tendsto (fun n : ℕ => aParam z - R - 1 / (n : ℝ)) atTop (𝓝 (aParam z - R)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := aParam z - R)).sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have hUpper := isBoundedUnder_of_eventually_le (hFinite.mono fun _ h => h.2)
  have hLower : IsBoundedUnder (· ≥ ·) atTop f := by
    apply isBoundedUnder_of_eventually_ge (a := aParam z - R - 1)
    filter_upwards [hFinite, hBound.eventually (Ioi_mem_nhds (by linarith :
      aParam z - R - 1 < aParam z - R))] with n hFin hClose
    exact hClose.le.trans hFin.1
  refine ⟨?_, liminf_le_limsup hUpper hLower⟩
  apply le_of_forall_lt_imp_le_of_dense
  intro t ht
  apply le_liminf_of_le hUpper.isCoboundedUnder_ge
  filter_upwards [hFinite, hBound.eventually (Ioi_mem_nhds ht)] with n hFin ht'
  exact ht'.le.trans hFin.1

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in #[``SD_le_binomial_energy, ``binomial_lower_Delsarte_exponents] do
    let extra := (← collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

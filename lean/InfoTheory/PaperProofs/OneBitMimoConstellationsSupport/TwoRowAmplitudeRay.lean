import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowCorrelation

/-! The high-amplitude test point on the sum of the oriented rows. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Filter ProbabilityTheory Real Set
open scoped Topology

variable {n : ℕ}

private theorem row_power_pos {a : Fin n → ℝ} (ha : a ≠ 0) : 0 < inputPower a := by
  have hn : 0 ≤ inputPower a := Finset.sum_nonneg fun i _ => sq_nonneg (a i)
  refine lt_of_le_of_ne hn ?_
  intro hz
  apply ha
  funext i
  exact (Finset.sum_sq_eq_zero_iff Finset.univ a).mp hz.symm i (Finset.mem_univ i)

private theorem rowReadout_scale (a x : Fin n → ℝ) (t : ℝ) :
    rowReadout a (t • x) = t * rowReadout a x := by
  unfold rowReadout
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem rowReadout_sum_pos {a₁ a₂ : Fin n → ℝ} (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0)
    (hdot : 0 ≤ rowReadout a₁ a₂) :
    0 < rowReadout a₁ (a₁ + a₂) ∧ 0 < rowReadout a₂ (a₁ + a₂) := by
  have he₁ : rowReadout a₁ (a₁ + a₂) = inputPower a₁ + rowReadout a₁ a₂ := by
    simp only [rowReadout, inputPower, Pi.add_apply, mul_add, Finset.sum_add_distrib, pow_two]
  have he₂ : rowReadout a₂ (a₁ + a₂) = inputPower a₂ + rowReadout a₁ a₂ := by
    simp only [rowReadout, inputPower, Pi.add_apply, mul_add, Finset.sum_add_distrib, pow_two]
    simp only [add_comm, mul_comm]
  rw [he₁, he₂]
  exact ⟨add_pos_of_pos_of_nonneg (row_power_pos h₁) hdot,
    add_pos_of_pos_of_nonneg (row_power_pos h₂) hdot⟩

theorem tendsto_twoAmplitude_row_sum {a₁ a₂ : Fin n → ℝ} (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0)
    (hdot : 0 ≤ rowReadout a₁ a₂) :
    Tendsto (fun t : ℝ => twoAmplitude a₁ a₂ (t • (a₁ + a₂))) atTop (𝓝 (2 * log 2)) := by
  obtain ⟨hpos₁, hpos₂⟩ := rowReadout_sum_pos h₁ h₂ hdot
  have hrow (a : Fin n → ℝ) (ha : 0 < rowReadout a (a₁ + a₂)) :
      Tendsto (fun t : ℝ => gaussianDivergence (rowReadout a (t • (a₁ + a₂)))) atTop (𝓝 (log 2)) := by
    have hr : Tendsto (fun t : ℝ => rowReadout a (t • (a₁ + a₂))) atTop atTop := by
      simp_rw [rowReadout_scale, mul_comm _ (rowReadout a (a₁ + a₂))]
      exact (tendsto_const_mul_atTop_of_pos ha).mpr tendsto_id
    have hplus : Tendsto (fun t : ℝ => gaussianPlus (rowReadout a (t • (a₁ + a₂)))) atTop (𝓝 1) :=
      (tendsto_cdf_atTop _).comp hr
    have hH := (binEntropy_continuous.continuousAt (x := 1)).tendsto.comp hplus
    have hd := (tendsto_const_nhds (x := log 2)).sub hH
    simpa only [gaussianDivergence, gaussianPlus_neg, binEntropy_one_sub, binEntropy_one, sub_zero, Function.comp_apply] using hd
  simpa only [twoAmplitude, two_mul] using (hrow a₁ hpos₁).add (hrow a₂ hpos₂)

/-- The least positive integral scale meeting the manuscript's amplitude tolerance
exists and gives a test point of positive power. -/
theorem twoAmplitude_least_positive_scale {a₁ a₂ : Fin n → ℝ}
    (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0) (hdot : 0 ≤ rowReadout a₁ a₂)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, IsLeast {j : ℕ | 0 < j ∧
        2 * log 2 - twoAmplitude a₁ a₂ ((j : ℝ) • (a₁ + a₂)) ≤ δ / 2} k ∧
      0 < inputPower ((k : ℝ) • (a₁ + a₂)) := by
  have ht := (tendsto_twoAmplitude_row_sum h₁ h₂ hdot).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := (eventually_atTop.mp (ht.eventually_const_lt (by linarith only [hδ] :
    2 * log 2 - δ / 2 < 2 * log 2)))
  obtain ⟨N, hN⟩ := he
  have hex : ∃ j : ℕ, 0 < j ∧ 2 * log 2 -
      twoAmplitude a₁ a₂ ((j : ℝ) • (a₁ + a₂)) ≤ δ / 2 := by
    refine ⟨N + 1, Nat.succ_pos _, ?_⟩
    have h := hN (N + 1) (Nat.le_succ _)
    simp only [Function.comp_apply] at h
    linarith only [h]
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  refine ⟨k, ⟨hk, fun j hj => Nat.find_min' hex hj⟩, ?_⟩
  have hread := (rowReadout_sum_pos h₁ h₂ hdot).1
  have hx : (k : ℝ) • (a₁ + a₂) ≠ 0 := by
    intro h
    have hkpos : 0 < k := hk.1
    have hprod : 0 < (k : ℝ) * rowReadout a₁ (a₁ + a₂) := mul_pos (by exact_mod_cast hkpos) hread
    rw [← rowReadout_scale, h] at hprod
    simp [rowReadout] at hprod
  exact row_power_pos hx

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``tendsto_twoAmplitude_row_sum, ``twoAmplitude_least_positive_scale] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

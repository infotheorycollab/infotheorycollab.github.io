import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.DiscreteAuxiliaryEntropy
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FiniteAlphabetUpperGap
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.SubcriticalAtomBound

/-! The least auxiliary entropies range over all near-optimal countable
causal strategies, with an extended value for Shannon entropy. -/

noncomputable section

open scoped ENNReal

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- The min-entropy infimum over all discrete strategies at rate at least
capacity minus `ε`, measured in nats. -/
def nearOptimalMinEntropy (q ε : ℝ) : ℝ :=
  sInf {h : ℝ | ∃ D : DiscreteStrategy q, capNats q - ε ≤ D.rate ∧ h = D.minEnt}

/-- The Shannon entropy infimum over the same strategies, with divergent
entropy series assigned the value `∞`. -/
def nearOptimalShannonEntropy (q ε : ℝ) : ℝ≥0∞ :=
  sInf {h : ℝ≥0∞ | ∃ D : DiscreteStrategy q, capNats q - ε ≤ D.rate ∧ h = D.shannonEntropy}

private theorem exists_near_optimal_entropy_upper_witness {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hca : capNats q < aParam q) : ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ,
      0 < ε → ε < Real.exp (-Real.exp 1) → ∃ D : DiscreteStrategy q, capNats q - ε ≤ D.rate ∧
        D.shannonEntropy ≤ ENNReal.ofReal (K * Real.log (Real.log (1 / ε))) := by
  let c := capNats q
  obtain ⟨⟨hc, _⟩, _⟩ := proposition2_attainment_of_exists hq0 hq1 (capNats_attained_flow hq0 hq1)
  obtain ⟨B, hB, hGap⟩ := theorem4_subcritical_finite_alphabet_upper_gap hq0 hq1 hca
  let U := max 0 (Real.log (2 * B))
  let K₀ := (U + 1) / c + 2
  let K := 1 + Real.log K₀
  have hU : 0 ≤ U := le_max_left _ _
  have hK₀ : 1 ≤ K₀ := by
    unfold K₀
    have h := div_nonneg (show 0 ≤ U + 1 by positivity) hc.le
    linarith only [h]
  have hK : 0 < K := by
    have h := Real.log_nonneg hK₀
    unfold K
    positivity
  refine ⟨K, hK, fun ε hε hSmall => ?_⟩
  let L := Real.log (1 / ε)
  have hLog : L = -Real.log ε := by simp only [L, one_div, Real.log_inv]
  have hL : Real.exp 1 < L := by
    have h := Real.log_lt_log hε hSmall
    rw [Real.log_exp] at h
    linarith only [h, hLog]
  have hL₁ : 1 ≤ L := (Real.one_lt_exp_iff.mpr one_pos).le.trans hL.le
  have hL0 : 0 < L := one_pos.trans_le hL₁
  have hLogL : 1 ≤ Real.log L := by
    have h := Real.log_le_log (Real.exp_pos 1) hL.le
    rwa [Real.log_exp] at h
  let y := (U + L) / c
  let m := Nat.ceil y + 1
  have hm : 1 ≤ m := by unfold m; omega
  have hm0 : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy0 : 0 ≤ y := div_nonneg (add_nonneg hU hL0.le) hc.le
  have hYlo : y ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hYhi : (m : ℝ) < y + 2 := by
    have hh := Nat.ceil_lt_add_one hy0
    rw [show (m : ℝ) = (Nat.ceil y : ℝ) + 1 from Nat.cast_add_one _]
    linarith only [hh]
  have hScale : Real.log (2 * B) + L ≤ c * (m : ℝ) := by
    have hZ := (div_le_iff₀ hc).mp hYlo
    have hU' : Real.log (2 * B) ≤ U := le_max_right _ _
    linarith only [hZ, hU']
  have hRateGap : c - capFinite q m ≤ ε / 2 := by
    have hExp : Real.exp (-c * (m : ℝ)) ≤ ε / (2 * B) := by
      have hr : -c * (m : ℝ) ≤ Real.log (ε / (2 * B)) := by
        rw [Real.log_div hε.ne' (mul_pos (by norm_num) hB).ne']
        linarith only [hScale, hLog]
      exact (Real.exp_le_exp.mpr hr).trans_eq (Real.exp_log (div_pos hε (mul_pos (by norm_num) hB)))
    refine (hGap m hm).trans ((mul_le_mul_of_nonneg_left hExp hB.le).trans_eq ?_)
    field_simp [hB.ne'] <;> ring
  obtain ⟨D, hD, hRate⟩ := exists_discreteStrategy_of_lt_capFinite hq0 hq1 hm
    (show c - ε < capFinite q m by linarith only [hRateGap, hε])
  have hCard : (m : ℝ) ≤ K₀ * L := by
    have h := (div_le_div_of_nonneg_right
      (show U + L ≤ (U + 1) * L by nlinarith only [mul_nonneg hU (sub_nonneg.mpr hL₁)]) hc.le)
    have hy : y ≤ ((U + 1) / c) * L := h.trans_eq (by ring)
    have hR := mul_le_mul_of_nonneg_left hL₁ (show (0 : ℝ) ≤ 2 by norm_num)
    unfold K₀
    linarith only [hYhi, hy, hR]
  have hEnt : Real.log (m : ℝ) ≤ K * Real.log L := by
    have h := Real.log_le_log hm0 hCard
    rw [Real.log_mul (one_pos.trans_le hK₀).ne' hL0.ne'] at h
    have hZ := mul_le_mul_of_nonneg_left hLogL (Real.log_nonneg hK₀)
    unfold K
    linarith only [h, hZ]
  exact ⟨D, hRate.le, (D.shannonEntropy_le_log_card hD).trans (ENNReal.ofReal_le_ofReal hEnt)⟩

/-- Equation (34): the two near-optimal auxiliary entropy infima in nats
have two-sided bounds proportional to the iterated logarithm. -/
theorem theorem4_subcritical_entropy_scaling {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hca : capNats q < aParam q) :
    ∃ L U ε₀ : ℝ, 0 < L ∧ 0 < U ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      let x := Real.log (Real.log (1 / ε))
      L * x ≤ nearOptimalMinEntropy q ε ∧ nearOptimalMinEntropy q ε ≤ U * x ∧
      ENNReal.ofReal (L * x) ≤ nearOptimalShannonEntropy q ε ∧
        nearOptimalShannonEntropy q ε ≤ ENNReal.ofReal (U * x) := by
  obtain ⟨⟨hc, _⟩, _⟩ := proposition2_attainment_of_exists hq0 hq1 (capNats_attained_flow hq0 hq1)
  have hStar := sStar_pos hq0 hq1 hc hca
  let s := sStar q / 2
  have hs : 0 < s := half_pos hStar
  obtain ⟨C, ε₁, hC, hε₁, hAtom⟩ := theorem4_subcritical_max_atom hq0 hq1 hca hs
    (by unfold s; linarith only [hStar])
  obtain ⟨U, hU, hUpper⟩ := exists_near_optimal_entropy_upper_witness hq0 hq1 hca
  let t := max 1 (2 * |Real.log C| / s)
  let ε₀ := min ε₁ (Real.exp (-Real.exp t))
  have ht : 1 ≤ t := le_max_left _ _
  have hε₀ : 0 < ε₀ := lt_min hε₁ (Real.exp_pos _)
  refine ⟨s / 2, U, ε₀, half_pos hs, hU, hε₀, fun ε hε hSmall => ?_⟩
  intro x
  have hεexp := hSmall.trans_le (min_le_right ε₁ (Real.exp (-Real.exp t)))
  have hLog : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
  have hExpLog : Real.exp t < Real.log (1 / ε) := by
    have h := Real.log_lt_log hε hεexp
    rw [Real.log_exp] at h
    linarith only [h, hLog]
  have hTx : t < x := by
    have h := Real.log_lt_log (Real.exp_pos t) hExpLog
    rwa [Real.log_exp] at h
  have hx : 0 < x := (zero_lt_one.trans_le ht).trans hTx
  have hεone : ε < 1 := hεexp.trans (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.exp_pos _)))
  have hLower (D : DiscreteStrategy q) (hD : capNats q - ε ≤ D.rate) :
      (s / 2) * x ≤ D.minEnt := by
    have h := D.minEnt_ge_of_atom_bound hC hε hεone
      (hAtom ε D hε (hSmall.trans_le (min_le_left _ _)) hD)
    have htC : 2 * |Real.log C| / s ≤ t := le_max_right _ _
    have hBound := (div_le_iff₀ hs).mp (htC.trans hTx.le)
    change s * x - Real.log C ≤ D.minEnt at h
    linarith only [hBound, le_abs_self (Real.log C), h]
  have hεUpper : ε < Real.exp (-Real.exp 1) := hεexp.trans_le
    (Real.exp_le_exp.mpr (neg_le_neg (Real.exp_le_exp.mpr ht)))
  obtain ⟨D, hD, hEnt⟩ := hUpper ε hε hεUpper
  have hMinUpper : D.minEnt ≤ U * x :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hU.le hx.le)).mp (D.minEnt_le_shannonEntropy.trans hEnt)
  let minSet := {h : ℝ | ∃ Q : DiscreteStrategy q, capNats q - ε ≤ Q.rate ∧ h = Q.minEnt}
  let entSet := {h : ℝ≥0∞ | ∃ Q : DiscreteStrategy q, capNats q - ε ≤ Q.rate ∧ h = Q.shannonEntropy}
  have hMinMem : D.minEnt ∈ minSet := ⟨D, hD, rfl⟩
  have hEntMem : D.shannonEntropy ∈ entSet := ⟨D, hD, rfl⟩
  have hL : ∀ h ∈ minSet, s / 2 * x ≤ h := by
    rintro _ ⟨Q, hQ, rfl⟩
    exact hLower Q hQ
  have hBelow : BddBelow minSet := ⟨_, hL⟩
  change _ ≤ sInf minSet ∧ sInf minSet ≤ _ ∧ _ ≤ sInf entSet ∧ sInf entSet ≤ _
  refine ⟨le_csInf ⟨_, hMinMem⟩ hL, (csInf_le hBelow hMinMem).trans hMinUpper, ?_,
    (sInf_le hEntMem).trans hEnt⟩
  apply le_sInf
  rintro _ ⟨Q, hQ, rfl⟩
  exact (ENNReal.ofReal_le_ofReal (hLower Q hQ)).trans Q.minEnt_le_shannonEntropy

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``theorem4_subcritical_entropy_scaling
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "theorem4_subcritical_entropy_scaling depends on disallowed axioms: {extra}"

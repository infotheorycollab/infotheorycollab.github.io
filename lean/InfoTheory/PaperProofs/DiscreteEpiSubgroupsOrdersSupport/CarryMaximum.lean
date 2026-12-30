import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.CarryInterpolation
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.CarryWindowSaturation
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.TreeCarry
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Window-entropy representation for the Irwin–Hall carry
-/

open MeasureTheory Filter Topology
open scoped BigOperators

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

open GroupPMF

private theorem sum_int_Icc_zero (p : ℤ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.Icc (0 : ℤ) (n : ℤ), p j) = ∑ j ∈ Finset.range (n + 1), p (j : ℤ) := by
  rw [Int.Icc_eq_finset_map, Finset.sum_map]
  simp [Function.Embedding.trans_apply]

private theorem sum_int_Ico_zero (p : ℤ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.Ico (0 : ℤ) (n : ℤ), p j) = ∑ j ∈ Finset.range n, p (j : ℤ) := by
  rw [Int.Ico_eq_finset_map, Finset.sum_map]
  simp [Function.Embedding.trans_apply]

private theorem irwinHall_grid_sum {k : ℕ} (hk : 2 ≤ k) {f : ℝ} (hf : f ≤ 1) (N : ℕ) :
    (∑ j ∈ Finset.range N, irwinHallPDF k ((j : ℝ) + f)) =
      irwinHallCDF (k - 1) ((N : ℝ) - 1 + f) := by
  induction N with
  | zero =>
    have harg : ((0 : ℕ) : ℝ) - 1 + f ≤ 0 := by push_cast; linarith
    rw [irwinHallCDF_eq_zero_of_nonpos _ harg]
    simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hpdf := irwinHallPDF_succ_eq_sub_cdf (k := k - 1) (by omega) ((N : ℝ) + f)
    have hk' : k - 1 + 1 = k := by omega
    rw [hk'] at hpdf
    rw [hpdf]
    have hleft : (N : ℝ) - 1 + f = (N : ℝ) + f - 1 := by ring
    have hright : ((N + 1 : ℕ) : ℝ) - 1 + f = (N : ℝ) + f := by push_cast; ring
    rw [hleft, hright]
    ring

theorem irwinHall_grid_support {k : ℕ} {f : ℝ} (hf₀ : 0 < f) (hf₁ : f < 1) (j : ℤ)
    (hj : j < 0 ∨ ((k - 1 : ℕ) : ℤ) < j) :
    irwinHallPDF k ((j : ℝ) + f) = 0 := by
  rcases hj with hj | hj
  · have hj' : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    exact irwinHallPDF_eq_zero_of_lt_zero k (by linarith)
  · have hj' : (k : ℤ) ≤ j := by omega
    have hj'' : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj'
    exact irwinHallPDF_eq_zero_of_ge k (by linarith)

private theorem irwinHall_grid_mass_one {k : ℕ} (hk : 2 ≤ k) {f : ℝ}
    (hf₀ : 0 < f) (hf₁ : f < 1) :
    (∑ j ∈ Finset.Icc (0 : ℤ) ((k - 1 : ℕ) : ℤ), irwinHallPDF k ((j : ℝ) + f)) = 1 := by
  rw [sum_int_Icc_zero]
  push_cast
  rw [irwinHall_grid_sum hk hf₁.le]
  apply irwinHallCDF_eq_one_of_ge (by omega)
  push_cast
  linarith

private theorem irwinHall_grid_cdf {k : ℕ} (hk : 2 ≤ k) {f : ℝ} (hf₁ : f < 1)
    {z : ℤ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ ((k - 1 : ℕ) : ℤ)) :
    carryWindowCDF (fun j => irwinHallPDF k ((j : ℝ) + f)) ((k - 1 : ℕ) : ℤ) z =
      irwinHallCDF (k - 1) ((z : ℝ) + f) := by
  unfold carryWindowCDF
  rw [← Finset.sum_filter]
  have hs : (Finset.Icc (0 : ℤ) ((k - 1 : ℕ) : ℤ)).filter (fun j => j ≤ z) = Finset.Icc 0 z := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hs, ← Int.toNat_of_nonneg hz₀, sum_int_Icc_zero]
  push_cast
  rw [irwinHall_grid_sum hk hf₁.le]
  congr 1
  push_cast
  ring

/-- At fixed fractional phase, the entropy of a long uniform window is the sum of
binary entropies over the cuts of the conditional carry distribution. -/
theorem irwinHall_carryWindowEntropy_saturates {k L : ℕ} (hk : 2 ≤ k) (hL : k - 1 ≤ L)
    {f : ℝ} (hf₀ : 0 < f) (hf₁ : f < 1) :
    carryWindowEntropy (fun j => irwinHallPDF k ((j : ℝ) + f)) L =
      ∑ j ∈ Finset.range (k - 1), binEnt (irwinHallCDF (k - 1) ((j : ℝ) + f)) := by
  let p (j : ℤ) := irwinHallPDF k ((j : ℝ) + f)
  rw [carryWindowEntropy_saturates p ((k - 1 : ℕ) : ℤ) (irwinHall_grid_support hf₀ hf₁)
    (irwinHall_grid_mass_one hk hf₀ hf₁) L (by exact_mod_cast hL), sum_int_Ico_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : (j : ℤ) ≤ ((k - 1 : ℕ) : ℤ) := by exact_mod_cast (Finset.mem_range.mp hj).le
  dsimp only [p]
  rw [irwinHall_grid_cdf hk hf₁ (Int.natCast_nonneg _) hj']
  push_cast
  unfold binEnt
  rw [entTerm_eq_negMulLog (irwinHallCDF_nonneg _ _),
    entTerm_eq_negMulLog (sub_nonneg.mpr (irwinHallCDF_le_one (by omega) _))]

/-- Conditional-window entropy averaged over the fractional phase. -/
noncomputable def carryWindowProfile (k L : ℕ) : ℝ :=
  ∫ f in Set.Ioo (0 : ℝ) 1, carryWindowEntropy (fun j => irwinHallPDF k ((j : ℝ) + f)) L

theorem integrableOn_carryWindowEntropy {k : ℕ} (hk : 2 ≤ k) (L : ℕ) :
    IntegrableOn (fun f : ℝ => carryWindowEntropy (fun j => irwinHallPDF k ((j : ℝ) + f)) L)
      (Set.Ioo 0 1) volume := by
  let s := Finset.Icc (0 : ℤ) (((k - 1 : ℕ) : ℤ) + (L : ℤ))
  have hterm (z : ℤ) : Continuous (fun f : ℝ =>
      Real.negMulLog (carryWindowMass (fun j => irwinHallPDF k ((j : ℝ) + f)) L z)) := by
    apply Real.continuous_negMulLog.comp
    unfold carryWindowMass
    exact continuous_finsetSum _ fun j _ =>
      (irwinHallPDF_continuous hk).comp (continuous_const.add continuous_id)
  have hcontinuous : Continuous (fun f : ℝ => ∑ z ∈ s,
      Real.negMulLog (carryWindowMass (fun j => irwinHallPDF k ((j : ℝ) + f)) L z)) :=
    continuous_finsetSum _ fun z _ => hterm z
  refine (hcontinuous.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))] with f hf
  symm
  unfold carryWindowEntropy
  refine tsum_eq_sum fun z hz => ?_
  have hmass : carryWindowMass (fun j => irwinHallPDF k ((j : ℝ) + f)) L z = 0 := by
    unfold carryWindowMass
    apply Finset.sum_eq_zero
    intro j hj
    have hj' : (j : ℤ) < (L : ℤ) := by exact_mod_cast Finset.mem_range.mp hj
    have hj₀ : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg _
    apply irwinHall_grid_support hf.1 hf.2
    dsimp only [s] at hz
    simp only [Finset.mem_Icc] at hz
    omega
  rw [hmass, Real.negMulLog_zero]

/-- The averaged window entropy is discretely concave. -/
theorem carryWindowProfile_discreteConcave {k : ℕ} (hk : 2 ≤ k) (L : ℕ) :
    carryWindowProfile k (L + 2) + carryWindowProfile k L ≤ 2 * carryWindowProfile k (L + 1) := by
  unfold carryWindowProfile
  rw [← integral_add (integrableOn_carryWindowEntropy hk (L + 2))
    (integrableOn_carryWindowEntropy hk L), ← integral_const_mul]
  refine setIntegral_mono_on
    ((integrableOn_carryWindowEntropy hk (L + 2)).add (integrableOn_carryWindowEntropy hk L))
    ((integrableOn_carryWindowEntropy hk (L + 1)).const_mul _) measurableSet_Ioo ?_
  intro f hf
  exact carryWindowEntropy_discreteConcave _ _ (fun _ => irwinHallPDF_nonneg _ _)
    (irwinHall_grid_support hf.1 hf.2) L

private theorem irwinHallCDF_continuous (n : ℕ) : Continuous (irwinHallCDF n) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hi := (irwinHallPDF_integrable n).integrableOn (s := Set.Iic (x + 1))
  have hx : x < x + 1 := by linarith
  exact (hi.continuousOn_Iic_primitive_Iic x hx.le).continuousAt (Iic_mem_nhds hx)

private theorem irwinHall_binEnt_continuous {n : ℕ} (hn : 1 ≤ n) :
    Continuous (fun x : ℝ => binEnt (irwinHallCDF n x)) := by
  have hF := irwinHallCDF_continuous n
  have hneg : Continuous (fun x : ℝ => Real.negMulLog (1 - irwinHallCDF n x)) :=
    Real.continuous_negMulLog.comp (continuous_const.sub hF)
  have hb : Continuous (fun x : ℝ =>
      Real.negMulLog (irwinHallCDF n x) + Real.negMulLog (1 - irwinHallCDF n x)) :=
    (Real.continuous_negMulLog.comp hF).add hneg
  refine hb.congr fun x => ?_
  unfold binEnt
  rw [entTerm_eq_negMulLog (irwinHallCDF_nonneg _ _),
    entTerm_eq_negMulLog (sub_nonneg.mpr (irwinHallCDF_le_one hn _))]

private theorem irwinHall_cpe_eq_phase_sum {n : ℕ} (hn : 1 ≤ n) :
    (∫ f in Set.Ioo (0 : ℝ) 1, ∑ j ∈ Finset.range n,
        binEnt (irwinHallCDF n ((j : ℝ) + f))) = cpe (irwinHallCDF n) := by
  let b (x : ℝ) := binEnt (irwinHallCDF n x)
  have hb : Continuous b := irwinHall_binEnt_continuous hn
  change (∫ f in Set.Ioo (0 : ℝ) 1, ∑ j ∈ Finset.range n, b ((j : ℝ) + f)) = ∫ x, b x
  have hi (j : ℕ) (_ : j ∈ Finset.range n) :
      IntegrableOn (fun f : ℝ => b ((j : ℝ) + f)) (Set.Ioo 0 1) volume := by
    have hj : Continuous (fun f : ℝ => b ((j : ℝ) + f)) :=
      hb.comp (continuous_const.add continuous_id)
    exact hj.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  rw [integral_finsetSum _ hi]
  have hshift (j : ℕ) : (∫ f in Set.Ioo (0 : ℝ) 1, b ((j : ℝ) + f)) =
      ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), b x := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simpa [add_zero, Nat.cast_add, Nat.cast_one] using
      (intervalIntegral.integral_comp_add_left (f := b) (a := 0) (b := 1) (j : ℝ))
  simp_rw [hshift]
  have hfold (N : ℕ) : (∑ j ∈ Finset.range N, ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), b x) =
      ∫ x in (0 : ℝ)..(N : ℝ), b x := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, intervalIntegral.integral_add_adjacent_intervals
        (hb.intervalIntegrable (μ := volume) 0 N)
        (hb.intervalIntegrable (μ := volume) N (N + 1 : ℕ))]
  rw [hfold, intervalIntegral.integral_of_le (Nat.cast_nonneg n), ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Set.Ioc (0 : ℝ) (n : ℝ)
  · exact Set.indicator_of_mem hx b
  · rw [Set.indicator_of_notMem hx]
    dsimp only [b]
    by_cases h₀ : x ≤ 0
    · rw [irwinHallCDF_eq_zero_of_nonpos _ h₀]
      simp [binEnt, entTerm]
    · have h₁ : (n : ℝ) ≤ x := by
        by_contra h
        exact hx ⟨lt_of_not_ge h₀, (lt_of_not_ge h).le⟩
      rw [irwinHallCDF_eq_one_of_ge hn h₁]
      simp [binEnt, entTerm]

/-- The averaged sliding-window entropy saturates at the cumulative paired entropy
of the preceding Irwin–Hall law. -/
theorem carryWindowProfile_saturates {k L : ℕ} (hk : 2 ≤ k) (hL : k - 1 ≤ L) :
    carryWindowProfile k L = cpe (irwinHallCDF (k - 1)) := by
  rw [← irwinHall_cpe_eq_phase_sum (by omega : 1 ≤ k - 1)]
  unfold carryWindowProfile
  apply setIntegral_congr_fun measurableSet_Ioo
  intro f hf
  exact irwinHall_carryWindowEntropy_saturates hk hL hf.1 hf.2

/-- Uniform noise on the consecutive integers `0, …, L-1`. -/
noncomputable def uniformCarryInterval (L : ℕ) (hL : 0 < L) : GroupPMF ℤ where
  pmf z := if z ∈ Finset.Ico (0 : ℤ) (L : ℤ) then 1 / (L : ℝ) else 0
  nonneg z := by split_ifs <;> positivity
  summable := summable_of_ne_finset_zero fun z hz => if_neg hz
  tsum_one := by
    rw [tsum_eq_sum (s := Finset.Ico (0 : ℤ) (L : ℤ)) (fun z hz => if_neg hz)]
    calc
      _ = ∑ _ ∈ Finset.Ico (0 : ℤ) (L : ℤ), (1 / (L : ℝ)) :=
        Finset.sum_congr rfl fun _ hz => if_pos hz
      _ = 1 := by
        simp only [Finset.sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast, nsmul_eq_mul,
          mul_one_div]
        exact div_self (by exact_mod_cast hL.ne')

theorem uniformCarryInterval_channel_window {k L : ℕ} (hk : 1 ≤ k) (hL : 0 < L)
    (J : ProbDist (Fin k)) (p : ℤ → ℝ) (hp : ∀ v : Fin k, J.pmf v = p (v : ℤ))
    (hsupport : ∀ z, z < 0 ∨ ((k - 1 : ℕ) : ℤ) < z → p z = 0) :
    (L : ℝ) * treeChannelMI J (fun v : Fin k => shiftPMF (uniformCarryInterval L hL) (v : ℤ)) =
      carryWindowEntropy p L := by
  let inWindow (v : Fin k) (z : ℤ) := z - (L : ℤ) < (v : ℤ) ∧ (v : ℤ) ≤ z
  let u (v : Fin k) (z : ℤ) := if inWindow v z then J.pmf v else 0
  let q (z : ℤ) := carryWindowMass p L z
  let r (v : Fin k) (z : ℤ) := (shiftPMF (uniformCarryInterval L hL) (v : ℤ)).pmf z
  let c (z : ℤ) := -Real.log (q z)
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hrow (v : Fin k) (z : ℤ) :
      r v z = if inWindow v z then 1 / (L : ℝ) else 0 := by
    change (if z - (v : ℤ) ∈ Finset.Ico (0 : ℤ) (L : ℤ) then 1 / (L : ℝ) else 0) = _
    have hcond : z - (v : ℤ) ∈ Finset.Ico (0 : ℤ) (L : ℤ) ↔ inWindow v z := by
      simp only [inWindow, Finset.mem_Ico]
      omega
    simp only [hcond]
  have hsum (z : ℤ) : (∑ v : Fin k, u v z) = q z := by
    rw [show q z = carryWindowMass p L z from rfl,
      carryWindowMass_eq_sum_support p ((k - 1 : ℕ) : ℤ) hsupport, sum_int_Icc_zero]
    rw [show k - 1 + 1 = k by omega, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro v _
    simp only [u, inWindow, hp]
  have hmarginal (z : ℤ) : (∑ v : Fin k, J.pmf v * r v z) = q z / (L : ℝ) := by
    rw [← hsum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro v _
    rw [hrow]
    by_cases hv : inWindow v z <;> simp [u, hv, div_eq_mul_inv]
  have hpnt (v : Fin k) (z : ℤ) :
      J.pmf v * ((L : ℝ) * (if r v z = 0 then 0 else
        r v z * Real.log (r v z / (∑ w : Fin k, J.pmf w * r w z)))) = u v z * c z := by
    rw [hmarginal, hrow]
    by_cases hv : inWindow v z
    · simp only [hv, if_pos, u]
      rw [if_neg (one_div_ne_zero hL'), div_div_div_cancel_right₀ hL']
      simp only [one_div, Real.log_inv, c]
      field_simp [hL'] <;> ring
    · simp [hv, u]
  have hsu (v : Fin k) : Summable (fun z : ℤ => u v z * c z) := by
    refine summable_of_ne_finset_zero (s := Finset.Ico (v : ℤ) ((v : ℤ) + (L : ℤ))) ?_
    intro z hz
    have hv : ¬ inWindow v z := by
      simp only [inWindow, Finset.mem_Ico] at *
      omega
    simp [u, hv]
  calc
    _ = ∑ v : Fin k, ∑' z : ℤ, u v z * c z := by
      unfold treeChannelMI
      change (L : ℝ) * (∑ v : Fin k, J.pmf v * ∑' z : ℤ,
          if r v z = 0 then 0 else
            r v z * Real.log (r v z / (∑ w : Fin k, J.pmf w * r w z))) = _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [mul_left_comm, ← tsum_mul_left, ← tsum_mul_left]
      exact tsum_congr (hpnt v)
    _ = ∑' z : ℤ, ∑ v : Fin k, u v z * c z :=
      (Summable.tsum_finsetSum fun v _ => hsu v).symm
    _ = carryWindowEntropy p L := by
      apply tsum_congr
      intro z
      rw [← Finset.sum_mul, hsum]
      unfold c Real.negMulLog q
      ring

/-- The window profile is the length times the carry-jitter overhead for uniform
unit-step noise. This connects the sliding-window formula to the printed `g_L`. -/
theorem carryWindowProfile_eq_uniform_carryJitterOverhead {k L : ℕ}
    (hk : 1 ≤ k) (hL : 0 < L) :
    carryWindowProfile k L = (L : ℝ) * carryJitterOverhead k hk 1 (uniformCarryInterval L hL) := by
  unfold carryWindowProfile carryJitterOverhead
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro f hf
  dsimp only
  rw [dif_pos (Set.mem_Ioo.mp hf)]
  simp only [Nat.cast_one, one_mul]
  exact (uniformCarryInterval_channel_window hk hL (carryCondDist k hk f hf.1 hf.2)
    (fun j => irwinHallPDF k ((j : ℝ) + f)) (by intro v; simp [carryCondDist])
    (irwinHall_grid_support hf.1 hf.2)).symm

@[simp] theorem carryWindowProfile_zero (k : ℕ) : carryWindowProfile k 0 = 0 := by
  simp [carryWindowProfile, carryWindowEntropy, carryWindowMass]

/-- Interpolation of the uniform-interval carry profile. -/
noncomputable def carryJitterLengthInterpolation (k : ℕ) : ℝ → ℝ :=
  carryLengthInterpolate (carryWindowProfile k)

/-- Candidate extremal overhead at a prescribed shift distance. -/
noncomputable def carryJitterPsi (k : ℕ) : ℝ → ℝ :=
  carryLengthPerspective (carryWindowProfile k)

theorem carryJitterLengthInterpolation_concave {k : ℕ} (hk : 2 ≤ k) :
    ConcaveOn ℝ (Set.Ici 0) (carryJitterLengthInterpolation k) :=
  carryLengthInterpolate_concave _ (carryWindowProfile_discreteConcave hk)

theorem carryJitterPsi_concave {k : ℕ} (hk : 2 ≤ k) :
    ConcaveOn ℝ (Set.Ioi 0) (carryJitterPsi k) :=
  carryLengthPerspective_concave _ (carryWindowProfile_discreteConcave hk)

theorem carryJitterPsi_small_shift {k : ℕ} (hk : 2 ≤ k) {θ : ℝ} (hθ : 0 < θ)
    (hsmall : θ ≤ 1 / ((k - 1 : ℕ) : ℝ)) :
    carryJitterPsi k θ = θ * cpe (irwinHallCDF (k - 1)) := by
  have hm : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
  have hle : ((k - 1 : ℕ) : ℝ) ≤ 1 / θ :=
    (le_div_iff₀ hθ).mpr (by simpa [mul_comm] using (le_div_iff₀ hm).mp hsmall)
  unfold carryJitterPsi carryLengthPerspective
  rw [carryLengthInterpolate_eq_of_constant_tail _ (fun _ h => carryWindowProfile_saturates hk h) hle]

/-- The unit shift distance of a uniform interval is the reciprocal of its length. -/
theorem shiftTV_uniformCarryInterval {L : ℕ} (hL : 0 < L) :
    shiftTV (uniformCarryInterval L hL) 1 = 1 / (L : ℝ) := by
  let W := uniformCarryInterval L hL
  change shiftTV W 1 = _
  rw [← tvDist_shift_eq_shiftTV, tvDist_eq_tsum_pos_sub]
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have h₀ : (0 : ℝ) ≤ 1 / (L : ℝ) := by positivity
  have hpoint (z : ℤ) :
      max (W.pmf z - (shiftPMF W 1).pmf z) 0 = if z = 0 then 1 / (L : ℝ) else 0 := by
    change max ((if z ∈ Finset.Ico (0 : ℤ) (L : ℤ) then 1 / (L : ℝ) else 0) -
      (if z - 1 ∈ Finset.Ico (0 : ℤ) (L : ℤ) then 1 / (L : ℝ) else 0)) 0 = _
    by_cases hz₀ : z = 0
    · subst z
      have hmem : (0 : ℤ) ∈ Finset.Ico 0 (L : ℤ) := Finset.mem_Ico.mpr ⟨le_rfl, hL'⟩
      have hnot : (0 : ℤ) - 1 ∉ Finset.Ico 0 (L : ℤ) := by
        simp [Finset.mem_Ico]
      rw [ite_eq_left hmem, ite_eq_right hnot, sub_zero, max_eq_left h₀, ite_eq_left rfl]
    · rw [ite_eq_right hz₀]
      by_cases hz : z ∈ Finset.Ico (0 : ℤ) (L : ℤ)
      · have hshift : z - 1 ∈ Finset.Ico (0 : ℤ) (L : ℤ) := by
          have ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hz
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        rw [ite_eq_left hz, ite_eq_left hshift, sub_self, max_self]
      · rw [ite_eq_right hz, zero_sub]
        exact max_eq_right (neg_nonpos.mpr (by split_ifs <;> positivity))
  simp_rw [hpoint]
  exact tsum_ite_eq 0 _

/-- Uniform interval laws attain the perspective value at each reciprocal length
for the unit-step carry channel. -/
theorem carryJitterOverhead_uniformCarryInterval_eq_psi {k L : ℕ} (hk : 1 ≤ k) (hL : 0 < L) :
    carryJitterOverhead k hk 1 (uniformCarryInterval L hL) =
      carryJitterPsi k (shiftTV (uniformCarryInterval L hL) 1) := by
  rw [shiftTV_uniformCarryInterval hL]
  unfold carryJitterPsi carryLengthPerspective
  rw [one_div_one_div, carryLengthInterpolate_natCast,
    carryWindowProfile_eq_uniform_carryJitterOverhead hk hL, one_div_mul_eq_div,
    mul_div_cancel_left₀ _ (by exact_mod_cast hL.ne' : (L : ℝ) ≠ 0)]

/-- The already established carry bound gives the perspective upper bound
throughout the linear region. -/
theorem carryJitterOverhead_le_psi_small_shift {k : ℕ} (hk : 2 ≤ k) (r : ℕ) (W : GroupPMF ℤ)
    (hθ : 0 < shiftTV W r) (hsmall : shiftTV W r ≤ 1 / ((k - 1 : ℕ) : ℝ)) :
    carryJitterOverhead k (by omega) r W ≤ carryJitterPsi k (shiftTV W r) := by
  rw [carryJitterPsi_small_shift hk hθ hsmall]
  exact carryJitterOverhead_le_cpe hk r W

run_cmd do
  for result in #[``irwinHall_carryWindowEntropy_saturates, ``carryWindowProfile_discreteConcave,
      ``carryWindowProfile_saturates, ``carryWindowProfile_eq_uniform_carryJitterOverhead,
      ``carryWindowProfile_zero, ``carryJitterLengthInterpolation_concave, ``carryJitterPsi_concave,
      ``carryJitterPsi_small_shift, ``shiftTV_uniformCarryInterval,
      ``carryJitterOverhead_uniformCarryInterval_eq_psi, ``carryJitterOverhead_le_psi_small_shift] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

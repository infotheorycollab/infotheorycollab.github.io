import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.LocalCore
import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Slice

/-! Proposition 3 for strictly positive laws on a slice, and the local quantities it uses. -/

namespace InfoTheory.PaperProofs.BooleanSliceSharpMlsi

open Finset Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- The covariance `K i j` of the occupation indicators of sites `i` and `j`. -/
noncomputable def siteCov (P : ProbDist (SliceOn ι k)) (i j : ι) : ℝ :=
  (∑ s, if i ∈ s.val ∧ j ∈ s.val then P.pmf s else 0) - siteMass P i * siteMass P j

/-- The centered conditional-covariance energy `T` of a slice law. -/
noncomputable def covEnergy (P : ProbDist (SliceOn ι k)) : ℝ :=
  arrayCovEnergy (siteMass P) (siteCov P)

/-- The mean squared marginal deviation `B` of a slice law. -/
noncomputable def marginalVar (P : ProbDist (SliceOn ι k)) : ℝ :=
  (∑ i, (siteMass P i - (k : ℝ) / Fintype.card ι) ^ 2) / Fintype.card ι

theorem sum_siteMass (P : ProbDist (SliceOn ι k)) : ∑ i, siteMass P i = k := by
  unfold siteMass
  rw [Finset.sum_comm]
  have h (s : SliceOn ι k) : (∑ i, if i ∈ s.val then P.pmf s else 0) = k * P.pmf s := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      s.property, nsmul_eq_mul]
  simp_rw [h, ← Finset.mul_sum, P.sum_one, mul_one]

theorem siteCov_symm (P : ProbDist (SliceOn ι k)) (i j : ι) : siteCov P i j = siteCov P j i := by
  unfold siteCov
  simp_rw [and_comm (a := i ∈ _), mul_comm (siteMass P i)]

theorem siteCov_self (P : ProbDist (SliceOn ι k)) (i : ι) :
    siteCov P i i = siteMass P i * (1 - siteMass P i) := by
  unfold siteCov
  simp only [and_self]
  change siteMass P i - _ = _
  ring

theorem sum_siteCov (P : ProbDist (SliceOn ι k)) (i : ι) : ∑ j, siteCov P i j = 0 := by
  unfold siteCov
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_siteMass, Finset.sum_comm]
  have h (s : SliceOn ι k) : (∑ j, if i ∈ s.val ∧ j ∈ s.val then P.pmf s else 0) =
      (if i ∈ s.val then P.pmf s else 0) * k := by
    by_cases hi : i ∈ s.val
    · simp only [hi, true_and, ite_true]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
        s.property, nsmul_eq_mul, mul_comm]
    · simp [hi]
  simp_rw [h, ← Finset.sum_mul]
  exact sub_self _

theorem siteFlux_eq (P : ProbDist (SliceOn ι k)) (i j : ι) :
    siteFlux P i j = siteMass P i * (1 - siteMass P j) - siteCov P i j := by
  have h : siteFlux P i j + (∑ s, if i ∈ s.val ∧ j ∈ s.val then P.pmf s else 0) =
      siteMass P i := by
    unfold siteFlux siteMass
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hi : i ∈ s.val <;> by_cases hj : j ∈ s.val <;> simp [hi, hj]
  unfold siteCov
  linarith

/-- Proposition 3 for a strictly positive law on a nonforced slice over any finite site set. -/
theorem local_slice_inequality_on (hm : 2 ≤ Fintype.card ι) (hk : 0 < k)
    (hkn : k < Fintype.card ι) (P : ProbDist (SliceOn ι k)) (hP : ∀ s, 0 < P.pmf s) :
    dictatorConstant ((k : ℝ) / Fintype.card ι) * marginalKL P ≤
      swapEnergy P +
        68 * marginalKL P / (Fintype.card ι *
          min ((k : ℝ) / Fintype.card ι) (1 - (k : ℝ) / Fintype.card ι)) +
        136 * √2 * √(Fintype.card ι * marginalKL P * covEnergy P /
          min ((k : ℝ) / Fintype.card ι) (1 - (k : ℝ) / Fintype.card ι)) := by
  have hm0 : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hq : (k : ℝ) / Fintype.card ι ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by exact_mod_cast hk) hm0, (div_lt_one hm0).mpr (by exact_mod_cast hkn)⟩
  refine local_core_general (K := siteCov P) hm hq (siteMass_interior hk hkn P hP)
    (siteCov_symm P) (siteCov_self P) (sum_siteCov P) ?_ ?_ ?_
  · rw [sum_siteMass, mul_div_cancel₀ _ hm0.ne']
  · intro i j hij
    rw [← siteFlux_eq]
    exact flux_pos hk hkn P hP hij
  · simp_rw [← siteFlux_eq]
    exact twoSite_projection_sum P hP

/-- Proposition 3 (local clipped-potential slice inequality), as printed. -/
theorem local_slice_inequality {m r : ℕ} (hm : 2 ≤ m) (hr : 0 < r) (hrm : r < m)
    (P : ProbDist (Slice m r)) (hP : ∀ s, 0 < P.pmf s) :
    dictatorConstant ((r : ℝ) / m) * marginalKL P ≤
      swapEnergy P + 68 * marginalKL P / (m * min ((r : ℝ) / m) (1 - (r : ℝ) / m)) +
        136 * √2 * √(m * marginalKL P * covEnergy P / min ((r : ℝ) / m) (1 - (r : ℝ) / m)) := by
  have h := local_slice_inequality_on (by simpa using hm) hr (by simpa using hrm) P hP
  simpa only [Fintype.card_fin] using h

theorem marginalKL_nonneg (hk : 0 < k) (hkn : k < Fintype.card ι) (P : ProbDist (SliceOn ι k))
    (hP : ∀ s, 0 < P.pmf s) : 0 ≤ marginalKL P := by
  have hm0 : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast (hk.trans hkn)
  exact Finset.sum_nonneg fun i _ => binaryKL_nonneg' (siteMass_interior hk hkn P hP i)
    ⟨div_pos (by exact_mod_cast hk) hm0, (div_lt_one hm0).mpr (by exact_mod_cast hkn)⟩

theorem siteMass_mem_Icc (P : ProbDist (SliceOn ι k)) (i : ι) : siteMass P i ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun s _ => by split_ifs; exacts [P.nonneg s, le_rfl]
  · rw [← P.sum_one]
    exact Finset.sum_le_sum fun s _ => by split_ifs; exacts [le_rfl, P.nonneg s]

theorem covEnergy_nonneg (P : ProbDist (SliceOn ι k)) : 0 ≤ covEnergy P :=
  arrayCovEnergy_nonneg (fun i => mul_nonneg (siteMass_mem_Icc P i).1
    (sub_nonneg.mpr (siteMass_mem_Icc P i).2)) _

/-- Pinsker: `B ≤ A / (2m)`. -/
theorem marginalVar_le (hk : 0 < k) (hkn : k < Fintype.card ι) (P : ProbDist (SliceOn ι k))
    (hP : ∀ s, 0 < P.pmf s) : 2 * marginalVar P ≤ marginalKL P / Fintype.card ι := by
  have hm0 : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast (hk.trans hkn)
  unfold marginalVar marginalKL
  rw [mul_div_assoc', Finset.mul_sum]
  gcongr with i
  exact (binaryKL_quadratic_lower (siteMass_interior hk hkn P hP i)
    ⟨div_pos (by exact_mod_cast hk) hm0, (div_lt_one hm0).mpr (by exact_mod_cast hkn)⟩).1

end InfoTheory.PaperProofs.BooleanSliceSharpMlsi

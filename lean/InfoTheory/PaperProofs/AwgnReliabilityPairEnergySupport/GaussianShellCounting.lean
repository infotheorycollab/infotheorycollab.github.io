import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.PaleyZygmund
import Mathlib.MeasureTheory.Integral.Prod

/-! The second-moment lower bound for a union of competitors in one shell. -/

noncomputable section

open MeasureTheory Set Finset

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

/-- For a nonempty family of measurable sets, lower bounds on individual
probabilities and upper bounds on pairwise intersections give the
conditional shell probability used in the cone argument. -/
theorem shell_union_probability_lower {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L : ℕ} (hL : 1 ≤ L)
    (B : Fin L → Set Ω) (hB : ∀ j, MeasurableSet (B j))
    {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 ≤ q₂)
    (hCap : ∀ j, q₁ ≤ μ.real (B j))
    (hPair : ∀ j k, j ≠ k → μ.real (B j ∩ B k) ≤ q₂) :
    (L : ℝ) * q₁ / (1 + ((L : ℝ) - 1) * q₂ / q₁) ≤ μ.real (⋃ j, B j) := by
  classical
  let indicator (j : Fin L) : Ω → ℝ := (B j).indicator 1
  let N (z : Ω) := ∑ j, indicator j z
  let A := (L : ℝ) * q₁
  let C := (L : ℝ) * ((L : ℝ) - 1) * q₂
  let T := ∫ z, N z ∂μ
  have hL' : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hA : 0 < A := mul_pos (by linarith) hq₁
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by positivity) (by linarith)) hq₂
  have hInd (j : Fin L) : Integrable (indicator j) μ := (integrable_const (1 : ℝ)).indicator (hB j)
  have hNm : Measurable N :=
    Finset.measurable_sum _ (fun j _ => measurable_const.indicator (hB j))
  have hN0 (z : Ω) : 0 ≤ N z := Finset.sum_nonneg fun j _ => by
    by_cases hj : z ∈ B j <;> simp [indicator, hj]
  have hN : Integrable N μ := integrable_finsetSum _ (fun j _ => hInd j)
  have hT : T = ∑ j, μ.real (B j) := by
    unfold T N
    rw [integral_finsetSum _ (fun j _ => hInd j)]
    exact Finset.sum_congr rfl fun j _ => integral_indicator_one (hB j)
  have hTge : A ≤ T := by
    calc
      A = ∑ _ : Fin L, q₁ := by simp [A]
      _ ≤ ∑ j, μ.real (B j) := Finset.sum_le_sum fun j _ => hCap j
      _ = T := hT.symm
  let J (j k : Fin L) : Ω → ℝ := (B j ∩ B k).indicator 1
  have hJ (j k : Fin L) : Integrable (J j k) μ :=
    (integrable_const (1 : ℝ)).indicator ((hB j).inter (hB k))
  have hSq (z : Ω) : N z ^ 2 = ∑ j, ∑ k, J j k z := by
    unfold N
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases hj : z ∈ B j <;> by_cases hk : z ∈ B k <;> simp [J, indicator, hj, hk]
  have hN2 : Integrable (fun z => N z ^ 2) μ := by
    simp_rw [hSq]
    exact integrable_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hJ j k))
  have hM2 : (∫ z, N z ^ 2 ∂μ) ≤ T + C := by
    simp_rw [hSq]
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hJ j k))]
    have hInt (j : Fin L) : (∫ z, ∑ k, J j k z ∂μ) = ∑ k, μ.real (B j ∩ B k) := by
      rw [integral_finsetSum _ (fun k _ => hJ j k)]
      exact Finset.sum_congr rfl fun k _ => integral_indicator_one ((hB j).inter (hB k))
    simp_rw [hInt]
    rw [hT]
    have hRow (j : Fin L) : (∑ k, μ.real (B j ∩ B k)) ≤
        μ.real (B j) + ((L : ℝ) - 1) * q₂ := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), Set.inter_self]
      have h := Finset.sum_le_card_nsmul (Finset.univ.erase j)
        (fun k => μ.real (B j ∩ B k)) q₂
        (fun k hk => hPair j k (Finset.mem_erase.mp hk).1.symm)
      simp only [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hL, Nat.cast_one] at h
      linarith only [h]
    calc
      _ ≤ ∑ j, (μ.real (B j) + ((L : ℝ) - 1) * q₂) :=
        Finset.sum_le_sum fun j _ => hRow j
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, C, mul_assoc]
  have hEvent : {z | 0 < N z} = ⋃ j, B j := by
    ext z
    change 0 < N z ↔ z ∈ ⋃ j, B j
    constructor
    · intro h
      by_contra hz
      have hZero : N z = 0 := Finset.sum_eq_zero fun j _ =>
        Set.indicator_of_notMem (fun hj => hz (Set.mem_iUnion.mpr ⟨j, hj⟩)) _
      linarith
    · intro hz
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
      have hOne : indicator j z = 1 := by simp [indicator, hj]
      have hSingle : indicator j z ≤ N z :=
        Finset.single_le_sum (f := fun k => indicator k z)
          (fun k _ => by by_cases hk : z ∈ B k <;> simp [indicator, hk])
          (Finset.mem_univ j)
      linarith
  have hMoment := InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds.paley_zygmund
    hN0 hNm hN hN2 (t := 0) le_rfl (hA.trans_le hTge)
  rw [sub_zero, hEvent] at hMoment
  have hSecond : T ^ 2 ≤ (T + C) * μ.real (⋃ j, B j) :=
    hMoment.trans (mul_le_mul_of_nonneg_right hM2 measureReal_nonneg)
  have hTC : 0 < T + C := by linarith
  have hAC : 0 < A + C := by linarith
  have hMonotone : A ^ 2 / (A + C) ≤ T ^ 2 / (T + C) := by
    rw [div_le_div_iff₀ hAC hTC]
    have hDiff : 0 ≤ (T - A) * (A * T + C * (T + A)) :=
      mul_nonneg (sub_nonneg.mpr hTge) (add_nonneg
        (mul_nonneg hA.le (hA.le.trans hTge))
        (mul_nonneg hC (add_nonneg (hA.le.trans hTge) hA.le)))
    have hIdentity : T ^ 2 * (A + C) - A ^ 2 * (T + C) =
        (T - A) * (A * T + C * (T + A)) := by ring
    rw [← hIdentity] at hDiff
    exact sub_nonneg.mp hDiff
  have hEq : (L : ℝ) * q₁ / (1 + ((L : ℝ) - 1) * q₂ / q₁) = A ^ 2 / (A + C) := by
    have hDen : 0 < 1 + ((L : ℝ) - 1) * q₂ / q₁ :=
      add_pos_of_pos_of_nonneg one_pos
        (div_nonneg (mul_nonneg (sub_nonneg.mpr hL') hq₂) hq₁.le)
    apply (div_eq_div_iff hDen.ne' hAC.ne').mpr
    dsimp [A, C]
    field_simp [hq₁.ne']
  rw [hEq]
  exact hMonotone.trans ((div_le_iff₀ hTC).mpr (by simpa [mul_comm] using hSecond))

/-- Integrate the conditional shell bound over a measurable rectangle
of axial and radial coordinates. -/
theorem shell_union_probability_lower_prod {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {μ : Measure α} {ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {L : ℕ} (hL : 1 ≤ L)
    (A : Set α) (hA : MeasurableSet A) (B : Fin L → Set (α × Ω))
    (hB : ∀ j, MeasurableSet (B j)) {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 ≤ q₂)
    (hCap : ∀ a ∈ A, ∀ j, q₁ ≤ ν.real (Prod.mk a ⁻¹' B j))
    (hPair : ∀ a ∈ A, ∀ j k, j ≠ k → ν.real (Prod.mk a ⁻¹' (B j ∩ B k)) ≤ q₂) :
    μ.real A * ((L : ℝ) * q₁ / (1 + ((L : ℝ) - 1) * q₂ / q₁)) ≤
      (μ.prod ν).real (⋃ j, B j) := by
  let S := ⋃ j, B j
  let q := (L : ℝ) * q₁ / (1 + ((L : ℝ) - 1) * q₂ / q₁)
  let f : α × Ω → ℝ := S.indicator 1
  have hS : MeasurableSet S := MeasurableSet.iUnion hB
  have hf : Integrable f (μ.prod ν) := (integrable_const (1 : ℝ)).indicator hS
  have hg : Integrable (A.indicator fun _ => q) μ := (integrable_const q).indicator hA
  change μ.real A * q ≤ (μ.prod ν).real S
  calc
    μ.real A * q = ∫ a, A.indicator (fun _ => q) a ∂μ := by
      rw [integral_indicator hA, setIntegral_const, smul_eq_mul]
    _ ≤ ∫ a, ∫ b, f (a, b) ∂ν ∂μ := by
      apply integral_mono hg hf.integral_prod_left
      intro a
      change A.indicator (fun _ => q) a ≤
        ∫ b, (Prod.mk a ⁻¹' S).indicator (1 : Ω → ℝ) b ∂ν
      have hp : Measurable (Prod.mk a : Ω → α × Ω) := measurable_const.prodMk measurable_id
      rw [integral_indicator_one (hS.preimage hp)]
      by_cases ha : a ∈ A
      · rw [Set.indicator_of_mem ha]
        have hFiber : Prod.mk a ⁻¹' S = ⋃ j, Prod.mk a ⁻¹' B j := by
          simp [S, Set.preimage_iUnion]
        rw [hFiber]
        exact shell_union_probability_lower hL (fun j => Prod.mk a ⁻¹' B j)
          (fun j => (hB j).preimage hp) hq₁ hq₂ (hCap a ha) (hPair a ha)
      · rw [Set.indicator_of_notMem ha]
        exact measureReal_nonneg
    _ = _ := by rw [← integral_prod f hf, show f = S.indicator 1 from rfl, integral_indicator_one hS]

/-- Once the axial–radial mass and conditional cap bounds are available,
a shell's total pair energy is bounded by its contribution to the error
and the pairwise overlap multiplier. -/
theorem shell_energy_le_of_count {L : ℕ} (hL : 1 ≤ L) {p mass q₁ q₂ C W w : ℝ}
    (hq₁ : 0 < q₁) (hq₂ : 0 ≤ q₂) (hC : 0 ≤ C)
    (hErr : mass * ((L : ℝ) * q₁ / (1 + ((L : ℝ) - 1) * q₂ / q₁)) ≤ p)
    (hTerm : w ≤ C * (mass * q₁)) (hW : W ≤ (L : ℝ) * w) :
    W ≤ C * p * (1 + ((L : ℝ) - 1) * q₂ / q₁) := by
  let factor := 1 + ((L : ℝ) - 1) * q₂ / q₁
  have hL' : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hFactor : 0 < factor := add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (mul_nonneg (sub_nonneg.mpr hL') hq₂) hq₁.le)
  have hBound : mass * ((L : ℝ) * q₁) ≤ p * factor := by
    apply (div_le_iff₀ hFactor).mp
    rw [mul_div_assoc]
    exact hErr
  calc
    _ ≤ (L : ℝ) * (C * (mass * q₁)) :=
      hW.trans (mul_le_mul_of_nonneg_left hTerm (by positivity))
    _ = C * (mass * ((L : ℝ) * q₁)) := by ring
    _ ≤ C * (p * factor) := mul_le_mul_of_nonneg_left hBound hC
    _ = _ := by dsimp [factor]; ring

/-- An additive error of order `1/n` in the cap base changes the
exponential cap estimate by at most a fixed factor when the base is positive. -/
theorem shell_power_le_of_additive_error {u v C n t : ℝ} (hu : 0 ≤ u) (hv : 0 < v)
    (hC : 0 ≤ C) (hn : 0 < n) (ht : 0 ≤ t) (htn : t ≤ n)
    (h : u ≤ v + C / n) : u ^ t ≤ Real.exp (C / v) * v ^ t := by
  have hBase : 0 < v + C / n := add_pos_of_pos_of_nonneg hv (div_nonneg hC hn.le)
  have hRatio : 0 < (v + C / n) / v := div_pos hBase hv
  have hLog :=
    (Real.log_le_sub_one_of_pos hRatio).trans_eq
      (show (v + C / n) / v - 1 = (C / v) / n by field_simp [hv.ne', hn.ne'] <;> ring)
  rw [Real.log_div hBase.ne' hv.ne'] at hLog
  have hScaled := mul_le_mul_of_nonneg_right hLog ht
  have hSmall : (C / v) / n * t ≤ C / v := by
    calc
      _ ≤ (C / v) / n * n :=
        mul_le_mul_of_nonneg_left htn (div_nonneg (div_nonneg hC hv.le) hn.le)
      _ = _ := div_mul_cancel₀ _ hn.ne'
  calc
    _ ≤ (v + C / n) ^ t := Real.rpow_le_rpow hu h ht
    _ ≤ _ := by
      rw [Real.rpow_def_of_pos hBase, Real.rpow_def_of_pos hv, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [hScaled, hSmall, sub_mul (Real.log (v + C / n)) (Real.log v) t]

/-- Extract the positive-part exponential penalty from the shell count.
The coefficient retains the dimension-independent endpoint correction. -/
theorem shell_overlap_multiplier_le {n R L overlap : ℝ} (hn : 0 ≤ n)
    (hOverlap : 0 < overlap) (hL : L ≤ Real.exp (n * R)) :
    1 + L * overlap ^ ((n - 1) / 2) ≤
      (1 + Real.exp (-(Real.log overlap / 2))) *
        Real.exp (n * max (R + Real.log overlap / 2) 0) := by
  have hOne : 1 ≤ Real.exp (n * max (R + Real.log overlap / 2) 0) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg hn (le_max_right _ _))
  calc
    _ ≤ 1 + Real.exp (n * R) * overlap ^ ((n - 1) / 2) :=
      add_le_add (by rfl) (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hOverlap.le _))
    _ = 1 + Real.exp (-(Real.log overlap / 2)) *
        Real.exp (n * (R + Real.log overlap / 2)) := by
      rw [Real.rpow_def_of_pos hOverlap, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by
      rw [add_mul, one_mul]
      exact add_le_add hOne (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) hn))
        (Real.exp_nonneg _))

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

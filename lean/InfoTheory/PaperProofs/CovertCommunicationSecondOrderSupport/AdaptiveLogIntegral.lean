import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AdaptiveReference
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceMoments

/-! Bounds on `∑ z, G_w(z) * |log d(z)|` where `d(z) = min 1 (max (w^(-1/2)) |r g_w(z) - λ|)`
in both the compact-shift regime (for TV and MD) and the shrinking-shift TV regime. -/

open InfoTheory InfoTheory.Bridge Real Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Classical

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {Z : Type*} [Fintype Z]

/-- Adaptive cutoff scale `d(z) = min 1 (max (1 / √w) |r * g - λ|)`. -/
def adaptiveScale (w : ℕ) (r g lam : ℝ) : ℝ :=
  min 1 (max (1 / Real.sqrt w) |r * g - lam|)

theorem adaptiveScale_pos {w : ℕ} (hw : 0 < w) (r g lam : ℝ) :
    0 < adaptiveScale w r g lam := by
  unfold adaptiveScale
  apply lt_min zero_lt_one
  exact lt_of_lt_of_le (one_div_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hw))) (le_max_left _ _)

theorem adaptiveScale_le_one (w : ℕ) (r g lam : ℝ) :
    adaptiveScale w r g lam ≤ 1 :=
  min_le_left _ _

theorem adaptiveScale_ge_inv_sqrt {w : ℕ} (hw : 1 ≤ w) (r g lam : ℝ) :
    1 / Real.sqrt w ≤ adaptiveScale w r g lam := by
  unfold adaptiveScale
  apply le_min
  · exact div_le_one_of_le₀ (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hw)) (Real.sqrt_nonneg _)
  · exact le_max_left _ _

/-- Elementary discrete layer-cake bound: for `x ∈ [exp(-K), 1]`,
`0 ≤ -log x ≤ 1 + ∑ k ∈ range K, if x < exp(-k) then 1 else 0`. -/
theorem neg_log_le_layerCake {x : ℝ} {K : ℕ} (hx0 : Real.exp (-(K : ℝ)) ≤ x) (hx1 : x ≤ 1) :
    |Real.log x| ≤ 1 + ∑ k ∈ Finset.range K, if x < Real.exp (-(k : ℝ)) then (1 : ℝ) else 0 := by
  have hx_pos : 0 < x := (Real.exp_pos _).trans_le hx0
  rw [abs_of_nonpos (Real.log_nonpos hx_pos.le hx1)]
  let j := ⌊-Real.log x⌋₊
  have hj_le : j ≤ K := by
    have hlog_ge : -(K : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx0
    exact Nat.floor_le_of_le (by linarith)
  have hlt_j : -Real.log x < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hcount : (j : ℝ) ≤ ∑ k ∈ Finset.range K, if x < Real.exp (-(k : ℝ)) then (1 : ℝ) else 0 := by
    have hsub : Finset.range j ⊆ Finset.range K := Finset.range_mono hj_le
    calc
      (j : ℝ) = ∑ _ ∈ Finset.range j, (1 : ℝ) := by simp
      _ ≤ ∑ k ∈ Finset.range j, if x < Real.exp (-(k : ℝ)) then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_lt : k < j := Finset.mem_range.mp hk
            have hk_real : (k : ℝ) < -Real.log x :=
              (Nat.cast_lt.mpr hk_lt).trans_le (Nat.floor_le (neg_nonneg.mpr (Real.log_nonpos hx_pos.le hx1)))
            have hx_lt : x < Real.exp (-(k : ℝ)) :=
              (Real.log_lt_iff_lt_exp hx_pos).mp (by linarith)
            rw [if_pos hx_lt]
      _ ≤ ∑ k ∈ Finset.range K, if x < Real.exp (-(k : ℝ)) then (1 : ℝ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> norm_num
  linarith

/-- Discrete layer-cake reduction for `∑ z, G(z) * |log d(z)|`. -/
theorem adaptiveScale_log_sum_le {n : ℕ} (G N : ProbDist (Fin n → Z))
    {w : ℕ} (hw : 1 ≤ w) (r lam : ℝ) :
    let K := ⌊Real.log w / 2⌋₊ + 1
    (∑ z, G.pmf z * |Real.log (adaptiveScale w r (G.pmf z / N.pmf z) lam)|) ≤
      1 + ∑ k ∈ Finset.range K,
        ∑ z, if |r * (G.pmf z / N.pmf z) - lam| < Real.exp (-(k : ℝ)) then G.pmf z else 0 := by
  intro K
  have hw0 : 0 < w := hw
  have hK_ge : Real.log w / 2 ≤ (K : ℝ) := by
    have := Nat.lt_floor_add_one (Real.log w / 2)
    push_cast [K]; linarith
  have hexpK : Real.exp (-(K : ℝ)) ≤ 1 / Real.sqrt w := by
    have h1 : 1 / Real.sqrt w = Real.exp (-(Real.log w / 2)) := by
      rw [Real.exp_neg, ← Real.log_sqrt (Nat.cast_nonneg w),
        Real.exp_log (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hw0)), one_div]
    rw [h1]
    exact Real.exp_le_exp.mpr (by linarith)
  have hpt (z : Fin n → Z) :
      |Real.log (adaptiveScale w r (G.pmf z / N.pmf z) lam)| ≤
      1 + ∑ k ∈ Finset.range K,
        if |r * (G.pmf z / N.pmf z) - lam| < Real.exp (-(k : ℝ)) then (1 : ℝ) else 0 := by
    have hlc := neg_log_le_layerCake
      (hexpK.trans (adaptiveScale_ge_inv_sqrt hw r (G.pmf z / N.pmf z) lam))
      (adaptiveScale_le_one w r (G.pmf z / N.pmf z) lam)
    refine hlc.trans (add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_))
    by_cases h1 : adaptiveScale w r (G.pmf z / N.pmf z) lam < Real.exp (-(k : ℝ))
    · have hexp_le : Real.exp (-(k : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg k))
      have hmax : max (1 / Real.sqrt w) |r * (G.pmf z / N.pmf z) - lam| < Real.exp (-(k : ℝ)) := by
        unfold adaptiveScale at h1
        rcases min_cases (1 : ℝ) (max (1 / Real.sqrt w) |r * (G.pmf z / N.pmf z) - lam|) with
          ⟨heq, _⟩ | ⟨heq, _⟩
        · have h1' : (1 : ℝ) < Real.exp (-(k : ℝ)) := heq ▸ h1
          linarith
        · exact heq ▸ h1
      have habs : |r * (G.pmf z / N.pmf z) - lam| < Real.exp (-(k : ℝ)) :=
        lt_of_le_of_lt (le_max_right _ _) hmax
      rw [if_pos h1, if_pos habs]
    · rw [if_neg h1]
      split_ifs <;> norm_num
  calc
    ∑ z, G.pmf z * |Real.log (adaptiveScale w r (G.pmf z / N.pmf z) lam)|
        ≤ ∑ z, G.pmf z * (1 + ∑ k ∈ Finset.range K,
            if |r * (G.pmf z / N.pmf z) - lam| < Real.exp (-(k : ℝ)) then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (G.nonneg z)
    _ = (∑ z, G.pmf z) + ∑ z, ∑ k ∈ Finset.range K,
            if |r * (G.pmf z / N.pmf z) - lam| < Real.exp (-(k : ℝ)) then G.pmf z else 0 := by
          simp_rw [mul_add, mul_one, Finset.mul_sum, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
    _ = 1 + ∑ k ∈ Finset.range K,
            ∑ z, if |r * (G.pmf z / N.pmf z) - lam| < Real.exp (-(k : ℝ)) then G.pmf z else 0 := by
          rw [G.sum_one, Finset.sum_comm]

/-- Regime 1 (compact `s ∈ [smin, smax]`, `r ∈ [rmin, 1]`, `λ ∈ [lmin, lmax]`):
`∑ z, G_w(z) * |log d(z)| ≤ C` uniformly. -/
theorem adaptiveLog_compact_uniform (Q₀ Q₁ : ProbDist Z) (hQ₀ : ∀ z, 0 < Q₀.pmf z)
    (hne : Q₁ ≠ Q₀) {smin smax rmin lmin lmax : ℝ}
    (hsmin : 0 < smin) (hsmax : smin ≤ smax) (hrmin : 0 < rmin) (hrmin1 : rmin ≤ 1)
    (hlmin : 0 < lmin) (hlmax : lmin ≤ lmax) :
    let χ := chiSqDivergence Q₁ Q₀
    ∃ C > 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ n ≥ N₀, ∀ w : ℕ, 1 ≤ w →
      let s := (w : ℝ) * Real.sqrt χ / Real.sqrt n
      smin ≤ s → s ≤ smax →
      ∀ (hs : ∀ z, |referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) z| ≤ 1 / 2),
        let N := iidDist Q₀ n
        let G := iidDist (referenceMarginal Q₀ (fun _ : Unit => Q₁) hQ₀ n (fun _ => w) hs) n
        ∀ r lam : ℝ, rmin ≤ r → r ≤ 1 → lmin ≤ lam → lam ≤ lmax →
          ∑ z, G.pmf z * |Real.log (adaptiveScale w r (G.pmf z / N.pmf z) lam)| ≤ C := by
  intro χ
  have hχ : 0 < χ := chi_pos_of_ne Q₁ Q₀ hQ₀ hne
  have hsmax_pos : 0 < smax := hsmin.trans_le hsmax
  let U := (|Real.log (lmax / rmin)| + |Real.log (lmin / 1)| + 2) + smax ^ 2 / 2
  have hU : 0 ≤ U := by unfold U; positivity
  obtain ⟨Kbe, hKbe, N₀, hN₀, hCDF⟩ := referenceCDF_uniform petrov_berryEsseen_finite Q₀
    (fun _ : Unit => Q₁) hQ₀ hsmax_pos hU
  let kCut := ⌊max 0 (Real.log (2 / lmin))⌋₊ + 1
  let Cgeom := 4 / (lmin * smin * (1 - Real.exp (-1)))
  let Ctot := 1 + (kCut : ℝ) + Cgeom + 2 * Kbe * (1 + smax / Real.sqrt χ)
  refine ⟨Ctot, by
    have h1 : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    unfold Ctot Cgeom; positivity,
    N₀, hN₀, ?_⟩
  intro n hn w hw s hs1 hs2 hs N G r lam hr1 hr2 hl1 hl2
  have hn_pos : 0 < n := hN₀.trans_le hn
  have hrad : referenceRadius Q₀ (fun _ : Unit => Q₁) n (fun _ => w) = s := by
    have hb := referenceRadius_binary Q₀ Q₁ hQ₀ n w
    have heq : referenceRadius Q₀ (fun _ : Unit => Q₁) n (fun _ => w) =
        referenceRadius Q₀ (fun _ : Fin 1 => Q₁) n (fun _ => w) := by
      simp [referenceRadius, referenceScore]
    rw [heq, hb, Real.sqrt_div hχ.le]
    unfold s χ; ring
  have hs_pos : 0 < s := hsmin.trans_le hs1
  have hr_pos : 0 < r := hrmin.trans_le hr1
  have hlam_pos : 0 < lam := hlmin.trans_le hl1
  obtain ⟨hsmall, hbound⟩ := hCDF n hn (fun _ => w) (hrad.symm ▸ hs_pos) (hrad.symm ▸ hs2)
  have hG_eq : G = iidDist (referenceMarginal Q₀ (fun _ : Unit => Q₁) hQ₀ n (fun _ => w) hsmall) n := by
    rfl
  let K := ⌊Real.log w / 2⌋₊ + 1
  refine (adaptiveScale_log_sum_le G N hw r lam).trans ?_
  let score (z : Fin n → Z) := ∑ j, Real.log (1 + referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) (z j))
  have hterm (k : ℕ) :
      (∑ z, if |r * (G.pmf z / N.pmf z) - lam| < Real.exp (-(k : ℝ)) then G.pmf z else 0) ≤
      (if k < kCut then (1 : ℝ) else 4 * Real.exp (-(k : ℝ)) / (lmin * smin) + 2 * Kbe / Real.sqrt n) := by
    split_ifs with hk
    · calc
        _ ≤ ∑ z, G.pmf z := Finset.sum_le_sum fun z _ => by split_ifs <;> [exact le_rfl; exact G.nonneg z]
        _ = 1 := G.sum_one
    · -- Here `k ≥ kCut`, so `exp(-k) < lmin / 2 ≤ lam / 2`
      have hk_ge : Real.log (2 / lmin) < (k : ℝ) := by
        have h1 : Real.log (2 / lmin) ≤ max 0 (Real.log (2 / lmin)) := le_max_right _ _
        have h2 : max 0 (Real.log (2 / lmin)) < (kCut : ℝ) := by
          push_cast [kCut]; exact Nat.lt_floor_add_one _
        have h3 : (kCut : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (not_lt.mp hk)
        linarith
      have hek_lt : Real.exp (-(k : ℝ)) < lam / 2 := by
        have h1 : Real.exp (-(k : ℝ)) < lmin / 2 := by
          rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (half_pos hlmin)]
          rw [show (lmin / 2)⁻¹ = 2 / lmin by field_simp]
          exact (Real.log_lt_iff_lt_exp (div_pos two_pos hlmin)).mp hk_ge
        linarith
      let δk := Real.exp (-(k : ℝ)) / lam
      have hδk_pos : 0 < δk := div_pos (Real.exp_pos _) hlam_pos
      have hδk_half : δk < 1 / 2 := by
        unfold δk; rw [div_lt_div_iff₀ hlam_pos two_pos]; linarith
      let c := Real.log (lam / r)
      let u₁ := (c - 2 * δk + s ^ 2 / 2) / s
      let u₂ := (c + 2 * δk + s ^ 2 / 2) / s
      have hc_abs : |c| ≤ |Real.log (lmax / rmin)| + |Real.log (lmin / 1)| := by
        have hlo : lmin / 1 ≤ lam / r := by
          rw [div_one]; exact hl1.trans (le_div_self hlam_pos.le hr_pos hr2)
        have hhi : lam / r ≤ lmax / rmin := div_le_div₀ (hlam_pos.le.trans hl2) hl2 hrmin hr1
        have hlog_lo : Real.log (lmin / 1) ≤ c := Real.log_le_log (div_pos hlmin zero_lt_one) hlo
        have hlog_hi : c ≤ Real.log (lmax / rmin) := Real.log_le_log (div_pos hlam_pos hr_pos) hhi
        rw [abs_le]
        constructor <;> linarith [neg_abs_le (Real.log (lmin / 1)), le_abs_self (Real.log (lmax / rmin)),
          abs_nonneg (Real.log (lmax / rmin)), abs_nonneg (Real.log (lmin / 1))]
      have hu1_bound : |u₁| * s ≤ U := by
        rw [← abs_of_pos hs_pos, ← abs_mul]
        have heq : u₁ * s = c - 2 * δk + s ^ 2 / 2 := div_mul_cancel₀ _ hs_pos.ne'
        rw [heq]
        have h1 : |c - 2 * δk + s ^ 2 / 2| ≤ |c| + 2 * δk + s ^ 2 / 2 := by
          have := abs_add_le (c - 2 * δk) (s ^ 2 / 2)
          have := abs_sub c (2 * δk)
          rw [abs_of_pos (by positivity : 0 < 2 * δk), abs_of_pos (by positivity : 0 < s ^ 2 / 2)] at *
          linarith
        have hs2' : s ^ 2 / 2 ≤ smax ^ 2 / 2 := by nlinarith [pow_le_pow_left₀ hs_pos.le hs2 2]
        unfold U; linarith
      have hu2_bound : |u₂| * s ≤ U := by
        rw [← abs_of_pos hs_pos, ← abs_mul]
        have heq : u₂ * s = c + 2 * δk + s ^ 2 / 2 := div_mul_cancel₀ _ hs_pos.ne'
        rw [heq]
        have h1 : |c + 2 * δk + s ^ 2 / 2| ≤ |c| + 2 * δk + s ^ 2 / 2 := by
          have := abs_add_le (c + 2 * δk) (s ^ 2 / 2)
          have := abs_add_le c (2 * δk)
          rw [abs_of_pos (by positivity : 0 < 2 * δk), abs_of_pos (by positivity : 0 < s ^ 2 / 2)] at *
          linarith
        have hs2' : s ^ 2 / 2 ≤ smax ^ 2 / 2 := by nlinarith [pow_le_pow_left₀ hs_pos.le hs2 2]
        unfold U; linarith
      have himp (z : Fin n → Z) (hz : |r * (G.pmf z / N.pmf z) - lam| < Real.exp (-(k : ℝ))) :
          c - 2 * δk < score z ∧ score z < c + 2 * δk := by
        have hlog_eq := referenceLogLikelihood_eq Q₀ (fun _ : Unit => Q₁) hQ₀ n (fun _ => w) hs z
        have h1 : lam * (1 - δk) < r * (G.pmf z / N.pmf z) := by
          have := (abs_lt.mp hz).1
          have heq : lam * (1 - δk) = lam - Real.exp (-(k : ℝ)) := by unfold δk; field_simp [hlam_pos.ne']
          linarith
        have h2 : r * (G.pmf z / N.pmf z) < lam * (1 + δk) := by
          have := (abs_lt.mp hz).2
          have heq : lam * (1 + δk) = lam + Real.exp (-(k : ℝ)) := by unfold δk; field_simp [hlam_pos.ne']
          linarith
        have hlo_ratio : (lam / r) * (1 - δk) < G.pmf z / N.pmf z := by
          rw [div_mul_eq_mul_div, div_lt_iff₀' hr_pos]; exact h1
        have hhi_ratio : G.pmf z / N.pmf z < (lam / r) * (1 + δk) := by
          rw [div_mul_eq_mul_div, lt_div_iff₀' hr_pos]; exact h2
        have hpos_ratio : 0 < G.pmf z / N.pmf z :=
          (mul_pos (div_pos hlam_pos hr_pos) (by linarith)).trans hlo_ratio
        unfold score
        rw [← hlog_eq]
        constructor
        · have hlog1 := Real.log_lt_log (mul_pos (div_pos hlam_pos hr_pos) (by linarith)) hlo_ratio
          rw [Real.log_mul (div_pos hlam_pos hr_pos).ne' (by linarith)] at hlog1
          have hlow : -2 * δk ≤ Real.log (1 - δk) := by
            have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - δk by linarith)
            have hstep : -2 * δk ≤ 1 - (1 - δk)⁻¹ := by
              rw [le_sub_comm, inv_le_iff_one_le_mul₀ (show 0 < 1 - δk by linarith)]
              nlinarith
            linarith
          linarith
        · have hlog2 := Real.log_lt_log hpos_ratio hhi_ratio
          rw [Real.log_mul (div_pos hlam_pos hr_pos).ne' (by linarith)] at hlog2
          have hhiw : Real.log (1 + δk) ≤ δk := by
            linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + δk by linarith)]
          linarith
      have hsub :
          (∑ z, if |r * (G.pmf z / N.pmf z) - lam| < Real.exp (-(k : ℝ)) then G.pmf z else 0) ≤
          scoreCDFLeft G score (c + 2 * δk) - scoreCDFLeft G score (c - 2 * δk) := by
        unfold scoreCDFLeft
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases hz : |r * (G.pmf z / N.pmf z) - lam| < Real.exp (-(k : ℝ))
        · obtain ⟨hlo, hhi⟩ := himp z hz
          rw [if_pos hz, if_pos hhi, if_neg (not_lt.mpr hlo.le), sub_zero]
        · rw [if_neg hz]
          by_cases h1 : score z < c - 2 * δk
          · rw [if_pos (h1.trans (by linarith)), if_pos h1, sub_self]
          · rw [if_neg h1, sub_zero]
            split_ifs <;> [exact G.nonneg z; exact le_rfl]
      refine hsub.trans ?_
      have hb1 := hbound u₁ (by rw [hrad]; exact hu1_bound)
      have hb2 := hbound u₂ (by rw [hrad]; exact hu2_bound)
      rw [hrad] at hb1 hb2
      have heq1 : s * u₁ - s ^ 2 / 2 = c - 2 * δk := by unfold u₁; field_simp [hs_pos.ne']; ring
      have heq2 : s * u₂ - s ^ 2 / 2 = c + 2 * δk := by unfold u₂; field_simp [hs_pos.ne']; ring
      rw [heq1] at hb1; rw [heq2] at hb2
      have hlip : stdNormalCDF (u₂ - s) - stdNormalCDF (u₁ - s) ≤ 4 * δk / s := by
        have h := (abs_le.mp (stdNormalCDF_lip (u₂ - s) (u₁ - s))).2
        have hd : (u₂ - s) - (u₁ - s) = 4 * δk / s := by unfold u₁ u₂; field_simp [hs_pos.ne']; ring
        rw [hd, abs_of_pos (by positivity)] at h
        exact h
      have hbound4 : 4 * δk / s ≤ 4 * Real.exp (-(k : ℝ)) / (lmin * smin) := by
        unfold δk
        rw [← mul_div_assoc, div_div]
        exact div_le_div_of_nonneg_left (by positivity) (mul_pos hlmin hsmin)
          (mul_le_mul hl1 hs1 hsmin.le hlam_pos.le)
      have hG1 : stdNormalCDF (u₁ - s) - Kbe / Real.sqrt n ≤ scoreCDFLeft G score (c - 2 * δk) := by
        have := (abs_le.mp hb1.2.2.2).1; linarith
      have hG2 : scoreCDFLeft G score (c + 2 * δk) ≤ stdNormalCDF (u₂ - s) + Kbe / Real.sqrt n := by
        have := (abs_le.mp hb2.2.2.2).2; linarith
      have h2k : 2 * Kbe / Real.sqrt n = Kbe / Real.sqrt n + Kbe / Real.sqrt n := by ring
      linarith [hG1, hG2, hlip, hbound4, h2k]
  have hsum_split :
      (∑ k ∈ Finset.range K,
        (if k < kCut then (1 : ℝ) else 4 * Real.exp (-(k : ℝ)) / (lmin * smin) + 2 * Kbe / Real.sqrt n)) ≤
      (kCut : ℝ) + Cgeom + (K : ℝ) * (2 * Kbe / Real.sqrt n) := by
    have hpt (k : ℕ) :
        (if k < kCut then (1 : ℝ) else 4 * Real.exp (-(k : ℝ)) / (lmin * smin) + 2 * Kbe / Real.sqrt n) ≤
        (if k < kCut then (1 : ℝ) else 0) + 4 * Real.exp (-(k : ℝ)) / (lmin * smin) + 2 * Kbe / Real.sqrt n := by
      have ha : 0 ≤ 4 * Real.exp (-(k : ℝ)) / (lmin * smin) := by positivity
      have hb : 0 ≤ 2 * Kbe / Real.sqrt n := by positivity
      split_ifs <;> linarith
    calc
      _ ≤ (∑ k ∈ Finset.range K, if k < kCut then (1 : ℝ) else 0) +
          (∑ k ∈ Finset.range K, 4 * Real.exp (-(k : ℝ)) / (lmin * smin)) +
          (∑ _ ∈ Finset.range K, 2 * Kbe / Real.sqrt n) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k _ => hpt k
      _ ≤ (kCut : ℝ) + Cgeom + (K : ℝ) * (2 * Kbe / Real.sqrt n) := by
        apply add_le_add (add_le_add _ _) (by simp)
        · have hsub : (Finset.range K).filter (· < kCut) ⊆ Finset.range kCut :=
            fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range kCut)
        · have hgeom : (∑ k ∈ Finset.range K, Real.exp (-(k : ℝ))) ≤ 1 / (1 - Real.exp (-1)) := by
            have hr_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
            have hr_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr hr_lt
            have hpow (k : ℕ) : Real.exp (-(k : ℝ)) = (Real.exp (-1)) ^ k := by
              rw [← Real.exp_nat_mul]; congr 1; ring
            simp_rw [hpow]
            rw [geom_sum_eq hr_lt.ne]
            have hnum : 1 - (Real.exp (-1)) ^ K ≤ 1 := by linarith [pow_nonneg (Real.exp_pos (-1)).le K]
            have hneg_eq : ((Real.exp (-1)) ^ K - 1) / (Real.exp (-1) - 1) =
                (1 - (Real.exp (-1)) ^ K) / (1 - Real.exp (-1)) := by
              rw [← neg_div_neg_eq, neg_sub, neg_sub]
            rw [hneg_eq]
            exact div_le_div_of_nonneg_right hnum hr_pos.le
          have hfac : (∑ k ∈ Finset.range K, 4 * Real.exp (-(k : ℝ)) / (lmin * smin)) =
              (4 / (lmin * smin)) * ∑ k ∈ Finset.range K, Real.exp (-(k : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [hfac]
          calc
            (4 / (lmin * smin)) * ∑ k ∈ Finset.range K, Real.exp (-(k : ℝ))
                ≤ (4 / (lmin * smin)) * (1 / (1 - Real.exp (-1))) :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
            _ = Cgeom := by unfold Cgeom; field_simp [hlmin.ne', hsmin.ne', (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))).ne']
  have hK_over_sqrt : (K : ℝ) / Real.sqrt n ≤ 1 + smax / Real.sqrt χ := by
    have hlog_le : Real.log w ≤ (w : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hw)]
    have hw_le : (w : ℝ) / Real.sqrt n ≤ smax / Real.sqrt χ := by
      have : (w : ℝ) * Real.sqrt χ / Real.sqrt n ≤ smax := hs2
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)) (Real.sqrt_pos.mpr hχ)]
      exact (div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos))).mp this
    have hK_le : (K : ℝ) ≤ 1 + Real.log w / 2 := by
      have := Nat.floor_le (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hw)) zero_le_two)
      push_cast [K]; linarith
    have h1n : (1 : ℝ) / Real.sqrt n ≤ 1 :=
      div_le_one_of_le₀ (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn_pos)) (Real.sqrt_nonneg _)
    calc
      (K : ℝ) / Real.sqrt n ≤ (1 + (w : ℝ)) / Real.sqrt n := by
        apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
        linarith [Real.log_nonneg (Nat.one_le_cast.mpr hw)]
      _ = 1 / Real.sqrt n + (w : ℝ) / Real.sqrt n := add_div _ _ _
      _ ≤ 1 + smax / Real.sqrt χ := add_le_add h1n hw_le
  have hlast : (K : ℝ) * (2 * Kbe / Real.sqrt n) ≤ 2 * Kbe * (1 + smax / Real.sqrt χ) := by
    rw [show (K : ℝ) * (2 * Kbe / Real.sqrt n) = 2 * Kbe * ((K : ℝ) / Real.sqrt n) by ring]
    exact mul_le_mul_of_nonneg_left hK_over_sqrt (by positivity)
  have hsum_le := (Finset.sum_le_sum fun k _ => hterm k).trans hsum_split
  unfold Ctot
  linarith

/-- Regime 2 (shrinking TV: `λ = 1`, `r ∈ [a, (1+a)/2]`, `s² log w ≤ B`, `s` small):
`∑ z, G_w(z) * |log d(z)| ≤ C` uniformly via Chebyshev on `log g_w` under `G_w`. -/
theorem adaptiveLog_shrinking_tv_uniform (Q₀ Q₁ : ProbDist Z) (hQ₀ : ∀ z, 0 < Q₀.pmf z)
    (hne : Q₁ ≠ Q₀) {a B : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hB : 0 < B) :
    let χ := chiSqDivergence Q₁ Q₀
    ∃ s₀ > 0, ∃ C > 0, ∀ {n w : ℕ}, 0 < n → 1 ≤ w →
      let s := (w : ℝ) * Real.sqrt χ / Real.sqrt n
      s ≤ s₀ → s ^ 2 * Real.log w ≤ B →
      ∀ (hs : ∀ z, |referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) z| ≤ 1 / 2),
        let N := iidDist Q₀ n
        let G := iidDist (referenceMarginal Q₀ (fun _ : Unit => Q₁) hQ₀ n (fun _ => w) hs) n
        ∀ r : ℝ, a ≤ r → r ≤ (1 + a) / 2 →
          ∑ z, G.pmf z * |Real.log (adaptiveScale w r (G.pmf z / N.pmf z) 1)| ≤ C := by
  intro χ
  have hχ : 0 < χ := chi_pos_of_ne Q₁ Q₀ hQ₀ hne
  let c₀ := Real.log (1 + (1 - a) / 4)
  have hc₀ : 0 < c₀ := Real.log_pos (by linarith)
  let s₀ := min 1 (Real.sqrt (c₀ / 6))
  have hs₀ : 0 < s₀ := by unfold s₀; positivity
  let kCut := ⌊max 0 (Real.log (4 / (1 - a)))⌋₊ + 1
  let Ctot := 1 + (kCut : ℝ) + (36 / c₀ ^ 2) * (s₀ ^ 2 + B)
  refine ⟨s₀, hs₀, Ctot, by unfold Ctot; positivity, ?_⟩
  intro n w hn hw s hs_le hslog hs N G r hr1 hr2
  have hs_pos : 0 < s := by unfold s; positivity
  have hr_pos : 0 < r := ha0.trans_le hr1
  have hrad : referenceRadius Q₀ (fun _ : Unit => Q₁) n (fun _ => w) = s := by
    have hb := referenceRadius_binary Q₀ Q₁ hQ₀ n w
    have heq : referenceRadius Q₀ (fun _ : Unit => Q₁) n (fun _ => w) =
        referenceRadius Q₀ (fun _ : Fin 1 => Q₁) n (fun _ => w) := by
      simp [referenceRadius]
    rw [heq, hb, Real.sqrt_div hχ.le]
    unfold s χ; ring
  let K := ⌊Real.log w / 2⌋₊ + 1
  refine (adaptiveScale_log_sum_le G N hw r 1).trans ?_
  -- Chebyshev bound on `G(log g ≥ c₀)` using `referenceLogLikelihood_moments`
  let score (z : Fin n → Z) := ∑ j, Real.log (1 + referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) (z j))
  have hcheb : (∑ z, if c₀ ≤ score z then G.pmf z else 0) ≤ (36 / c₀ ^ 2) * s ^ 2 := by
    have hm := referenceLogLikelihood_moments Q₀ (fun _ : Unit => Q₁) hQ₀ hn (fun _ => w)
      (e := 1 / 2) (by norm_num) (by norm_num) hs
    have hmean_G : finiteMean G score ≤ 3 * s ^ 2 := by
      have h1 := (abs_le.mp hm.2.1).2
      rw [hrad] at h1
      linarith [sq_nonneg s]
    have hvar_G : finiteVariance G score ≤ 9 * s ^ 2 := by
      have h1 := (abs_le.mp hm.2.2.2.1).2
      rw [hrad] at h1
      linarith [sq_nonneg s]
    have hs2_le : s ^ 2 ≤ c₀ / 6 := by
      have h1 : s ≤ Real.sqrt (c₀ / 6) := hs_le.trans (min_le_right _ _)
      have h2 := pow_le_pow_left₀ hs_pos.le h1 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    have hgap : c₀ / 2 ≤ c₀ - finiteMean G score := by linarith
    have hpt (z : Fin n → Z) (hz : c₀ ≤ score z) :
        (c₀ / 2) ^ 2 ≤ (score z - finiteMean G score) ^ 2 := by
      have hdiff : c₀ / 2 ≤ score z - finiteMean G score := by linarith
      exact pow_le_pow_left₀ (by positivity) hdiff 2
    have hsum : (c₀ / 2) ^ 2 * (∑ z, if c₀ ≤ score z then G.pmf z else 0) ≤ finiteVariance G score := by
      rw [Finset.mul_sum]
      unfold finiteVariance finiteMean
      refine Finset.sum_le_sum fun z _ => ?_
      split_ifs with hz
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hpt z hz) (G.nonneg z)
      · rw [mul_zero]; exact mul_nonneg (G.nonneg z) (sq_nonneg _)
    have hdiv : (∑ z, if c₀ ≤ score z then G.pmf z else 0) ≤ 9 * s ^ 2 / (c₀ / 2) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith [hsum, hvar_G]
    exact hdiv.trans_eq (by ring)
  have hterm (k : ℕ) :
      (∑ z, if |r * (G.pmf z / N.pmf z) - 1| < Real.exp (-(k : ℝ)) then G.pmf z else 0) ≤
      (if k < kCut then (1 : ℝ) else (36 / c₀ ^ 2) * s ^ 2) := by
    split_ifs with hk
    · calc
        _ ≤ ∑ z, G.pmf z := Finset.sum_le_sum fun z _ => by split_ifs <;> [exact le_rfl; exact G.nonneg z]
        _ = 1 := G.sum_one
    · have hk_ge : Real.log (4 / (1 - a)) < (k : ℝ) := by
        have h1 : Real.log (4 / (1 - a)) ≤ max 0 (Real.log (4 / (1 - a))) := le_max_right _ _
        have h2 : max 0 (Real.log (4 / (1 - a))) < (kCut : ℝ) := by
          push_cast [kCut]; exact Nat.lt_floor_add_one _
        have h3 : (kCut : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (not_lt.mp hk)
        linarith
      have hek_lt : Real.exp (-(k : ℝ)) < (1 - a) / 4 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by linarith)]
        rw [show ((1 - a) / 4)⁻¹ = 4 / (1 - a) by field_simp]
        exact (Real.log_lt_iff_lt_exp (by positivity)).mp hk_ge
      have hsub :
          (∑ z, if |r * (G.pmf z / N.pmf z) - 1| < Real.exp (-(k : ℝ)) then G.pmf z else 0) ≤
          ∑ z, if c₀ ≤ score z then G.pmf z else 0 := by
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases hz : |r * (G.pmf z / N.pmf z) - 1| < Real.exp (-(k : ℝ))
        · have hgt : 1 - (1 - a) / 4 < r * (G.pmf z / N.pmf z) := by
            linarith [(abs_lt.mp hz).1]
          have hratio : 1 + (1 - a) / 4 ≤ G.pmf z / N.pmf z := by
            have h1 : r * (1 + (1 - a) / 4) ≤ 1 - (1 - a) / 4 := by nlinarith
            nlinarith
          have hlog_ge : c₀ ≤ score z := by
            have hlog_eq := referenceLogLikelihood_eq Q₀ (fun _ : Unit => Q₁) hQ₀ n (fun _ => w) hs z
            unfold score
            rw [← hlog_eq]
            exact Real.log_le_log (by linarith) hratio
          rw [if_pos hz, if_pos hlog_ge]
        · rw [if_neg hz]
          split_ifs <;> [exact G.nonneg z; exact le_rfl]
      exact hsub.trans hcheb
  have hsum_le :
      (∑ k ∈ Finset.range K,
        (if k < kCut then (1 : ℝ) else (36 / c₀ ^ 2) * s ^ 2)) ≤
      (kCut : ℝ) + (K : ℝ) * ((36 / c₀ ^ 2) * s ^ 2) := by
    have hpt (k : ℕ) :
        (if k < kCut then (1 : ℝ) else (36 / c₀ ^ 2) * s ^ 2) ≤
        (if k < kCut then (1 : ℝ) else 0) + (36 / c₀ ^ 2) * s ^ 2 := by
      have hnn : 0 ≤ (36 / c₀ ^ 2) * s ^ 2 := by positivity
      split_ifs <;> linarith
    calc
      _ ≤ (∑ k ∈ Finset.range K, if k < kCut then (1 : ℝ) else 0) +
          (∑ _ ∈ Finset.range K, (36 / c₀ ^ 2) * s ^ 2) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k _ => hpt k
      _ ≤ (kCut : ℝ) + (K : ℝ) * ((36 / c₀ ^ 2) * s ^ 2) := by
        apply add_le_add _ (by simp)
        have hsub : (Finset.range K).filter (· < kCut) ⊆ Finset.range kCut :=
          fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range kCut)
  have hK_le : (K : ℝ) * s ^ 2 ≤ s₀ ^ 2 + B := by
    have hK1 : (K : ℝ) ≤ 1 + Real.log w := by
      have hfl := Nat.floor_le (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hw)) zero_le_two)
      have hnn := Real.log_nonneg (Nat.one_le_cast.mpr hw)
      push_cast [K]; linarith
    have hs2 : s ^ 2 ≤ s₀ ^ 2 := pow_le_pow_left₀ hs_pos.le hs_le 2
    calc
      (K : ℝ) * s ^ 2 ≤ (1 + Real.log w) * s ^ 2 := mul_le_mul_of_nonneg_right hK1 (sq_nonneg s)
      _ = s ^ 2 + s ^ 2 * Real.log w := by ring
      _ ≤ s₀ ^ 2 + B := add_le_add hs2 hslog
  have hlast : (K : ℝ) * ((36 / c₀ ^ 2) * s ^ 2) ≤ (36 / c₀ ^ 2) * (s₀ ^ 2 + B) := by
    rw [show (K : ℝ) * ((36 / c₀ ^ 2) * s ^ 2) = (36 / c₀ ^ 2) * ((K : ℝ) * s ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left hK_le (by positivity)
  have htot := (Finset.sum_le_sum fun k _ => hterm k).trans hsum_le
  unfold Ctot
  linarith

end

open Lean in
run_cmd do
  for decl in [``adaptiveScale_pos, ``adaptiveScale_le_one, ``adaptiveScale_ge_inv_sqrt,
      ``neg_log_le_layerCake, ``adaptiveScale_log_sum_le,
      ``adaptiveLog_compact_uniform, ``adaptiveLog_shrinking_tv_uniform] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

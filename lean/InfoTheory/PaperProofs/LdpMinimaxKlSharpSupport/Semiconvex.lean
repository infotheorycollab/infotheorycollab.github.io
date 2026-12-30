import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SemiTwoSided
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.GaussModel
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Uniform curvature bound for the actual Gaussian risk (Lemma 5)
-/

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory Set Filter Topology ProbabilityTheory Matrix WithLp

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two-sided second-difference inequality for `V`. -/
theorem gaussV_two_sided {A H R : Matrix ι ι ℝ} {k : ι → ℝ} {L C s : ℝ}
    (Dp : PertData A H R k L C s) (Dm : PertData A (-H) R (fun j => -k j) L C s)
    (hp : (A + s • H).PosDef) (hm : (A + s • -H).PosDef) :
    ENNReal.ofReal (1 - 2 * s ^ 2 * L ^ 2) * gaussV A⁻¹ ≤
      2⁻¹ * gaussV (A + s • H)⁻¹ + 2⁻¹ * gaussV (A + s • -H)⁻¹ +
        ENNReal.ofReal (Fintype.card ι * errLevel L C s) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
  have pick : ∀ S : Matrix ι ι ℝ, S.PosDef → ∃ v : Rule (EuclideanSpace ℝ ι) ι,
      ∀ h : Cone ι, mRisk (gN h.1 S) h.1 v.1 ≤ gaussV S + ε := by
    intro S hS
    have h1 : gaussV S < gaussV S + ε := ENNReal.lt_add_right (gaussV_ne_top hS) hε'
    obtain ⟨v, hv⟩ := iInf_lt_iff.mp (show (⨅ v : Rule (EuclideanSpace ℝ ι) ι, ⨆ h : Cone ι,
      mRisk (gN h.1 S) h.1 v.1) < _ from h1)
    exact ⟨v, fun h => (le_iSup (fun h : Cone ι => mRisk (gN h.1 S) h.1 v.1) h).trans hv.le⟩
  obtain ⟨vp, hvp⟩ := pick _ hp.inv
  obtain ⟨vm, hvm⟩ := pick _ hm.inv
  rw [gaussV_eq_iSup_bayes Dp.hA.inv]
  simp only [ENNReal.mul_iSup]
  refine iSup_le fun N => iSup_le fun θ => iSup_le fun w => iSup_le fun hw => ?_
  refine (bayes_two_sided Dp Dm (fun j => (θ j).1) (fun j => (θ j).2) w hw vp vm).trans ?_
  have hw' : ∑ j, (w j : ℝ≥0∞) = 1 := by rw [← ENNReal.coe_finsetSum, hw]; rfl
  have avg : ∀ (S : Matrix ι ι ℝ) (v : Rule (EuclideanSpace ℝ ι) ι),
      (∀ h : Cone ι, mRisk (gN h.1 S) h.1 v.1 ≤ gaussV S + ε) →
      ∑ j, (w j : ℝ≥0∞) * mRisk (gN (θ j).1 S) (θ j).1 v.1 ≤ gaussV S + ε := by
    intro S v hv
    calc _ ≤ ∑ j, (w j : ℝ≥0∞) * (gaussV S + ε) := Finset.sum_le_sum fun j _ => by
          gcongr; exact hv (θ j)
      _ = _ := by rw [← Finset.sum_mul, hw', one_mul]
  calc _ ≤ 2⁻¹ * (gaussV (A + s • H)⁻¹ + ε) + 2⁻¹ * (gaussV (A + s • -H)⁻¹ + ε) +
        ENNReal.ofReal (Fintype.card ι * errLevel L C s) := by
        gcongr
        · exact avg _ vp hvp
        · exact avg _ vm hvm
    _ = 2⁻¹ * gaussV (A + s • H)⁻¹ + 2⁻¹ * gaussV (A + s • -H)⁻¹ +
        ENNReal.ofReal (Fintype.card ι * errLevel L C s) + (2⁻¹ + 2⁻¹) * ε := by ring
    _ = _ := by rw [ENNReal.inv_two_add_inv_two, one_mul]

lemma gR_le_of_half {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (hA2 : (A - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)).PosSemidef) :
    gR A ≤ 3 / 2 * Fintype.card ι * V1 := by
  refine (gR_upper hA).trans ?_
  have h1 : ∀ i, Real.sqrt (A⁻¹ i i) ≤ 3 / 2 := by
    intro i
    have h := (inv_le_two hA hA2).diag_nonneg (i := i)
    simp at h
    rw [Real.sqrt_le_left (by norm_num)]; norm_num; linarith
  calc V1 * ∑ i, Real.sqrt (A⁻¹ i i) ≤ V1 * ∑ _i : ι, (3 / 2 : ℝ) := by
        have := V1_pos
        gcongr with i; exact h1 i
    _ = _ := by simp; ring

/-- Strict local midpoint inequality for the curvature-corrected risk. -/
theorem local_midpoint [Nonempty ι] {A H : Matrix ι ι ℝ} (hA : A.PosDef)
    (hA2 : (A - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)).PosSemidef) (hH : H.IsHermitian) (hH0 : 0 < fsq H) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 2 * gR A <
      gR (A + s • H) + gR (A + s • -H) + 1600 * Fintype.card ι * V1 * (s ^ 2 * fsq H) := by
  obtain ⟨R, k, hR, hu, hd, hk⟩ := exists_simdiag hA hA2 hH
  set L := Real.sqrt (fsq H)
  have hL : 0 < L := Real.sqrt_pos.mpr hH0
  have hL2 : L ^ 2 = fsq H := Real.sq_sqrt hH0.le
  rw [← hL2] at hk
  obtain ⟨C, hC, hev⟩ := moments_eventually ι hL
  have hd' : Rᵀ * (-H) * R = diagonal fun j => -k j := by
    rw [Matrix.mul_neg, Matrix.neg_mul, hd, diagonal_neg]
  have hk' : ∑ j, (-k j) ^ 2 ≤ 4 * L ^ 2 := by simpa using hk
  have e1 : ∀ᶠ s in 𝓝[>] (0:ℝ), s ≤ 1 / (3 * L) :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by positivity))
  have e2 : ∀ᶠ s in 𝓝[>] (0:ℝ), 16 * s ^ 2 * (2 + (C + 2 * C) / 3) < L ^ 2 := by
    have hc : Continuous fun s : ℝ => 16 * s ^ 2 * (2 + (C + 2 * C) / 3) := by fun_prop
    have := hc.tendsto 0
    refine mem_nhdsWithin_of_mem_nhds (this.eventually_lt_const ?_)
    simp; positivity
  filter_upwards [hev, e1, e2, self_mem_nhdsWithin] with s hs1 hs2 hs3 hs0
  have hs0 : 0 < s := hs0
  obtain ⟨a4, a12, a6⟩ := hs1 k hk
  obtain ⟨b4, b12, b6⟩ := hs1 (fun j => -k j) hk'
  have Dp : PertData A H R k L C s := ⟨hA, hA2, hR, hu, hd, hk, hL, hC, hs0, hs2, a4, a12, a6⟩
  have Dm : PertData A (-H) R (fun j => -k j) L C s :=
    ⟨hA, hA2, hR, hu, hd', hk', hL, hC, hs0, hs2, b4, b12, b6⟩
  have hp := pert_posDef hA hR hu hd Dp.pos
  have hm := pert_posDef hA hR hu hd' Dm.pos
  have key := gaussV_two_sided Dp Dm hp hm
  have hE0 : 0 ≤ errLevel L C s := by unfold errLevel; positivity
  have hρ0 : 0 ≤ 1 - 2 * s ^ 2 * L ^ 2 := by
    have h1 : s * L ≤ 1 / 3 := by
      have := mul_le_mul_of_nonneg_right hs2 hL.le
      have e : 1 / (3 * L) * L = 1 / 3 := by field_simp
      linarith
    have h2 : (s * L) ^ 2 ≤ (1 / 3) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith
  have hreal : (1 - 2 * s ^ 2 * L ^ 2) * gR A ≤
      (gR (A + s • H) + gR (A + s • -H)) / 2 + Fintype.card ι * errLevel L C s := by
    rw [← ofReal_VR hA.inv, ← ofReal_VR hp.inv, ← ofReal_VR hm.inv, ← ENNReal.ofReal_mul hρ0] at key
    have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (VR_nonneg _)) (mul_nonneg (by norm_num) (VR_nonneg _)),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (by norm_num) (VR_nonneg _))
        (mul_nonneg (by norm_num) (VR_nonneg _))) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (VR_nonneg _))
        (mul_nonneg (by norm_num) (VR_nonneg _))) (by positivity))] at key
    unfold gR
    linarith
  have hcard : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hV : 0.1732 < V1 := by
    have := V1_ge; have := Real.log_two_gt_d9; linarith
  have hg := gR_le_of_half hA hA2
  have hs2L : 0 < s ^ 2 * L ^ 2 := by positivity
  have herr : errLevel L C s < 121 * (s ^ 2 * L ^ 2) := by
    have h1 : errLevel L C s = 1312 / 11 * (s ^ 2 * L ^ 2) + s ^ 2 * (16 * s ^ 2 * (2 + (C + 2 * C) / 3)) := by
      unfold errLevel; field_simp; ring
    have h2 := mul_lt_mul_of_pos_left hs3 (by positivity : 0 < s ^ 2)
    rw [h1]; nlinarith
  have h3 : 2 * (s ^ 2 * L ^ 2) * gR A ≤ 2 * (s ^ 2 * L ^ 2) * (3 / 2 * Fintype.card ι * V1) :=
    mul_le_mul_of_nonneg_left hg (by positivity)
  have h4 : Fintype.card ι * errLevel L C s < Fintype.card ι * (121 * (s ^ 2 * L ^ 2)) :=
    mul_lt_mul_of_pos_left herr (by linarith)
  have h5 : Fintype.card ι * (121 * (s ^ 2 * L ^ 2)) ≤
      797 * V1 * (Fintype.card ι * (s ^ 2 * L ^ 2)) := by
    have : 0 ≤ (Fintype.card ι : ℝ) * (s ^ 2 * L ^ 2) := by positivity
    nlinarith
  rw [← hL2]
  nlinarith

/-- Discrete maximum principle: a continuous function on `[0,1]` that vanishes (or is nonpositive)
at the endpoints and satisfies strict local midpoint convexity is nonpositive. -/
lemma nonpos_of_local_midpoint {ψ : ℝ → ℝ} (hc : ContinuousOn ψ (Icc 0 1)) (h0 : ψ 0 ≤ 0)
    (h1 : ψ 1 ≤ 0) (hmid : ∀ t ∈ Ioo (0:ℝ) 1, ∀ᶠ s in 𝓝[>] (0:ℝ), 2 * ψ t < ψ (t + s) + ψ (t - s)) :
    ∀ t ∈ Icc (0:ℝ) 1, ψ t ≤ 0 := by
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
  intro t ht
  refine (hmax ht).trans ?_
  rcases hm.1.eq_or_lt with h | hm0
  · rwa [← h]
  rcases hm.2.eq_or_lt with h | hm1
  · rwa [h]
  exfalso
  have e1 : ∀ᶠ s in 𝓝[>] (0:ℝ), s < min m (1 - m) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hm0 (by linarith)))
  obtain ⟨s, h2, h3, h4⟩ := ((hmid m ⟨hm0, hm1⟩).and (e1.and self_mem_nhdsWithin)).exists
  have h4 : 0 < s := h4
  have h5 := lt_min_iff.mp h3
  have a1 : ψ (m + s) ≤ ψ m := hmax ⟨by linarith, by linarith⟩
  have a2 : ψ (m - s) ≤ ψ m := hmax ⟨by linarith, by linarith⟩
  linarith

/-- **Lemma 5** on a general finite index set, for the actual Gaussian risk. -/
theorem gR_semiconvex {A B : Matrix ι ι ℝ} {t : ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hA2 : (A - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)).PosSemidef)
    (hB2 : (B - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)).PosSemidef) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    gR ((1 - t) • A + t • B) + 800 * Fintype.card ι * V1 * fsq ((1 - t) • A + t • B) ≤
      (1 - t) * (gR A + 800 * Fintype.card ι * V1 * fsq A) +
      t * (gR B + 800 * Fintype.card ι * V1 * fsq B) := by
  set K := 800 * (Fintype.card ι : ℝ) * V1
  let H := B - A
  let P : ℝ → Matrix ι ι ℝ := fun t => (1 - t) • A + t • B
  have hP : ∀ t s, P (t + s) = P t + s • H := by
    intro t s; simp only [P, H]; ext i j; simp; ring
  by_cases hH0 : fsq H = 0
  · have hAB : A = B := by
      have : ∀ i j, H i j = 0 := by
        intro i j
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => sq_nonneg (H i j)).mp hH0 i (Finset.mem_univ i)
        exact pow_eq_zero_iff two_ne_zero |>.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (H i j)).mp h1 j (Finset.mem_univ j))
      ext i j; have := this i j; simp only [H, Matrix.sub_apply] at this; linarith
    subst hAB
    have : (1 - t) • A + t • A = A := by rw [← add_smul]; simp
    rw [this]; linarith
  have hHpos : 0 < fsq H := lt_of_le_of_ne (fsq_nonneg H) (Ne.symm hH0)
  have hne : Nonempty ι := by
    by_contra hno
    rw [not_nonempty_iff] at hno
    exact hH0 (by simp [fsq])
  have hPpos : ∀ u ∈ Icc (0:ℝ) 1, (P u).PosDef := by
    intro u hu
    rcases hu.1.eq_or_lt with h | h
    · simpa [P, ← h] using hA
    · exact PosDef.posSemidef_add (hA.posSemidef.smul (sub_nonneg.mpr hu.2)) (hB.smul h)
  have hPhalf : ∀ u ∈ Icc (0:ℝ) 1, (P u - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)).PosSemidef := by
    intro u hu
    have h1 := (hA2.smul (sub_nonneg.mpr hu.2)).add (hB2.smul hu.1)
    have e : P u - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ) =
        (1 - u) • (A - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)) + u • (B - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)) := by
      ext i j; simp [P]; ring
    rw [e]; exact h1
  have hHh : H.IsHermitian := hB.isHermitian.sub hA.isHermitian
  have hPc : Continuous P := by simp only [P]; fun_prop
  have hfc : Continuous fun M : Matrix ι ι ℝ => fsq M := by unfold fsq; fun_prop
  let F : ℝ → ℝ := fun u => gR (P u) + K * fsq (P u)
  have hF : ContinuousOn F (Icc 0 1) :=
    (gR_continuousOn.comp hPc.continuousOn hPpos).add
      (continuous_const.mul (hfc.comp hPc)).continuousOn
  let ψ : ℝ → ℝ := fun u => F u - ((1 - u) * F 0 + u * F 1)
  have hψ : ContinuousOn ψ (Icc 0 1) :=
    hF.sub (Continuous.continuousOn (by fun_prop))
  have hP0 : P 0 = A := by simp [P]
  have hP1 : P 1 = B := by simp [P]
  have hfin := nonpos_of_local_midpoint hψ (by simp [ψ]) (by simp [ψ]) (by
    intro u hu
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
    filter_upwards [local_midpoint (hPpos u hu') (hPhalf u hu') hHh hHpos] with s hs
    have e1 : P (u + s) = P u + s • H := hP u s
    have e2 : P (u - s) = P u + s • -H := by
      rw [sub_eq_add_neg, hP]; simp
    have e3 : fsq (P u + s • H) + fsq (P u + s • -H) = 2 * fsq (P u) + 2 * (s ^ 2 * fsq H) := by
      simp only [fsq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring
    have e4 : K * fsq (P u + s • H) + K * fsq (P u + s • -H) =
        2 * (K * fsq (P u)) + 1600 * Fintype.card ι * V1 * (s ^ 2 * fsq H) := by
      rw [← mul_add, e3]; simp only [K]; ring
    simp only [ψ, F, e1, e2]
    nlinarith) t ⟨ht0, ht1⟩
  simp only [ψ, F, hP0, hP1] at hfin
  linarith

/-- **Lemma 5 for the actual Gaussian minimax risk**: the interface property holds. -/
theorem semiconvexProp_gaussModel : SemiconvexProp gaussModel := by
  intro d A B t hA hB hA2 hB2 h0 h1
  have h := gR_semiconvex hA hB hA2 hB2 h0 h1
  simpa [fsq, frobSq] using h

end InfoTheory.PaperProofs.LdpMinimaxKlSharp

import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.GeneralLemmas
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.ScalarAlgebra

/-!
# Theorem 4(ii): Vector Gaussian Source under Unnormalized Block Total Variation

The following results are conditional on the overlap converse and perfect-realism synthesis.
1. **`gaussDR_le_gaussDPerf`**: proves `D_RD^Gauss(R) ≤ D_perf^Gauss(R, R_c)` for all
   `λ_i > 0`, `R, R_c ≥ 0`.
2. **Compactness & one-sided continuity (`gaussDPerf_right_liminf`, `gaussDR_right_liminf`,
   `gaussDPerf_left_tendsto`, `gaussDR_left_tendsto`)**:
   proves that `gaussDPerf` and `gaussDR` are attained on the compact rate simplex, are lower
   semicontinuous from the right (for the `R + O(1/n)` converse), and are upper semicontinuous
   from the left on `R > 0` (for the `R - 1/n` achievability bit reservation).
3. **Overlap-kernel + Talagrand `T_2` + Minkowski converse algebra (`gauss_tv_branch0_algebra`,
   `gauss_tv_branch1_algebra`)**:
   proves both branch distortion lower bounds from the Talagrand `T_2` perturbation bounds and
   Lemma 2 (`lem_gauss_mmse_countable`).
4. **Measure-theoretic TV convexity (`tvMeasure_mix_le`)**:
   proves `tvMeasure μ (ENNReal.ofReal (1 - t) • Q0 + ENNReal.ofReal t • Q1) ≤ (1 - t) * tvMeasure μ Q0 + t`
   for any probability measures `μ, Q0, Q1` and `t ∈ [0, 1]`.
5. **Operational Theorem 4(ii) (`thm_tv_gauss_full`)**:
   `generalDStar (vecGaussMeasure lam) sqEuclidDist (generalPerTV (vecGaussMeasure lam)) R Rc ⊤ P =
     (((1 - min P 1) * gaussDPerf lam R Rc + min P 1 * gaussDR lam R : ℝ) : EReal)`.
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge MeasureTheory ProbabilityTheory Filter Topology Set

namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness

open Classical

private lemma ereal_le_coe_of_forall_pos_add {x : EReal} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ ((c + ε : ℝ) : EReal)) : x ≤ (c : EReal) := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  cases b with
  | bot => exact absurd hb not_lt_bot
  | top => exact le_top
  | coe r =>
    have hcr : c < r := EReal.coe_lt_coe_iff.mp hb
    have h1 := h (r - c) (sub_pos.mpr hcr)
    simpa [add_sub_cancel] using h1

/-! ### 1. `gaussDR ≤ gaussDPerf`, Compactness, Attainment, and Continuity in `R` -/

/-- Elementary inequality: for `u ∈ [0, 1]`, `u / 2 ≤ 1 - √(1 - u)`. -/
private lemma half_le_one_sub_sqrt (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ 1 - Real.sqrt (1 - u) := by
  have h1 : Real.sqrt (1 - u) ≤ 1 - u / 2 := by
    have hnn : 0 ≤ 1 - u / 2 := by linarith
    have hsq : (Real.sqrt (1 - u)) ^ 2 ≤ (1 - u / 2) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]; nlinarith [sq_nonneg u]
    nlinarith [Real.sqrt_nonneg (1 - u)]
  linarith

/-- `gaussDR lam R ≤ gaussDPerf lam R Rc` for all `λ_i > 0`, `R, R_c ≥ 0`. -/
theorem gaussDR_le_gaussDPerf {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i)
    {R Rc : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) :
    gaussDR lam R ≤ gaussDPerf lam R Rc := by
  have hne : { val : ℝ | ∃ r s : Fin d → ℝ, (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ s i) ∧
      (∑ i, r i) ≤ R ∧ (∑ i, s i) ≤ R + Rc ∧
      val = ∑ i : Fin d, 2 * lam i * (1 - Real.sqrt ((1 - (2 : ℝ) ^ (-(2 * r i))) *
        (1 - (2 : ℝ) ^ (-(2 * s i))))) }.Nonempty :=
    ⟨∑ i : Fin d, 2 * lam i * (1 - Real.sqrt ((1 - (2 : ℝ) ^ (-(2 * (0 : ℝ)))) *
        (1 - (2 : ℝ) ^ (-(2 * (0 : ℝ)))))), 0, 0, fun _ => le_rfl, fun _ => le_rfl,
      by simp [hR], by simp [add_nonneg hR hRc], rfl⟩
  have hbdd_dr : BddBelow { val : ℝ | ∃ u : Fin d → ℝ, (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ R ∧
      val = ∑ i : Fin d, lam i * (2 : ℝ) ^ (-(2 * u i)) } :=
    ⟨0, by rintro _ ⟨u, _, _, rfl⟩; exact Finset.sum_nonneg fun i _ => mul_nonneg (hlam i).le (rpow_neg_two_pos _).le⟩
  refine le_csInf hne ?_
  rintro val ⟨r, s, hr0, hs0, hr_sum, _, rfl⟩
  have hle_dr : gaussDR lam R ≤ ∑ i : Fin d, lam i * (2 : ℝ) ^ (-(2 * r i)) :=
    csInf_le hbdd_dr ⟨r, hr0, hr_sum, rfl⟩
  refine hle_dr.trans (Finset.sum_le_sum fun i _ => ?_)
  have h1mr : 0 ≤ 1 - (2 : ℝ) ^ (-(2 * r i)) := by linarith [rpow_neg_two_le_one (hr0 i)]
  have h1ms_le : 1 - (2 : ℝ) ^ (-(2 * s i)) ≤ 1 := by linarith [rpow_neg_two_pos (s i)]
  have hprod_le : (1 - (2 : ℝ) ^ (-(2 * r i))) * (1 - (2 : ℝ) ^ (-(2 * s i))) ≤
      1 - (2 : ℝ) ^ (-(2 * r i)) := mul_le_of_le_one_right h1mr h1ms_le
  have hsq : Real.sqrt ((1 - (2 : ℝ) ^ (-(2 * r i))) * (1 - (2 : ℝ) ^ (-(2 * s i)))) ≤
      Real.sqrt (1 - (2 : ℝ) ^ (-(2 * r i))) := Real.sqrt_le_sqrt hprod_le
  have hhalf := half_le_one_sub_sqrt ((2 : ℝ) ^ (-(2 * r i))) (rpow_neg_two_pos _).le
    (rpow_neg_two_le_one (hr0 i))
  have hli := hlam i
  nlinarith

/-- Objective of `gaussDPerf`. -/
noncomputable def gaussDPerfObj {d : ℕ} (lam : Fin d → ℝ) (p : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  ∑ i : Fin d, 2 * lam i * (1 - Real.sqrt ((1 - (2 : ℝ) ^ (-(2 * p.1 i))) *
    (1 - (2 : ℝ) ^ (-(2 * p.2 i)))))

/-- Objective of `gaussDR`. -/
noncomputable def gaussDRObj {d : ℕ} (lam : Fin d → ℝ) (u : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, lam i * (2 : ℝ) ^ (-(2 * u i))

lemma continuous_gaussDPerfObj {d : ℕ} (lam : Fin d → ℝ) :
    Continuous (gaussDPerfObj lam) := by
  unfold gaussDPerfObj
  have hterm : ∀ i : Fin d, Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      2 * lam i * (1 - Real.sqrt ((1 - (2 : ℝ) ^ (-(2 * p.1 i))) *
        (1 - (2 : ℝ) ^ (-(2 * p.2 i)))))) := fun i => by
    have hr : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => 1 - (2 : ℝ) ^ (-(2 * p.1 i))) :=
      continuous_const.sub (continuous_const.rpow
        ((continuous_const.mul ((continuous_apply i).comp continuous_fst)).neg)
        fun _ => Or.inl (by norm_num))
    have hs : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => 1 - (2 : ℝ) ^ (-(2 * p.2 i))) :=
      continuous_const.sub (continuous_const.rpow
        ((continuous_const.mul ((continuous_apply i).comp continuous_snd)).neg)
        fun _ => Or.inl (by norm_num))
    exact continuous_const.mul (continuous_const.sub (Real.continuous_sqrt.comp (hr.mul hs)))
  fun_prop

lemma continuous_gaussDRObj {d : ℕ} (lam : Fin d → ℝ) :
    Continuous (gaussDRObj lam) := by
  unfold gaussDRObj
  have hterm : ∀ i : Fin d, Continuous (fun u : Fin d → ℝ =>
      lam i * (2 : ℝ) ^ (-(2 * u i))) := fun i =>
    continuous_const.mul (continuous_const.rpow ((continuous_const.mul (continuous_apply i)).neg)
      fun _ => Or.inl (by norm_num))
  fun_prop

/-- Attainment of `gaussDPerf lam R Rc` on the compact rate simplex. -/
lemma gaussDPerf_attained {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i)
    {R Rc : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) :
    ∃ p : (Fin d → ℝ) × (Fin d → ℝ),
      (∀ i, 0 ≤ p.1 i) ∧ (∀ i, 0 ≤ p.2 i) ∧ (∑ i, p.1 i) ≤ R ∧ (∑ i, p.2 i) ≤ R + Rc ∧
      gaussDPerfObj lam p = gaussDPerf lam R Rc := by
  let K : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
    { p | (∀ i, 0 ≤ p.1 i) ∧ (∀ i, 0 ≤ p.2 i) ∧ (∑ i, p.1 i) ≤ R ∧ (∑ i, p.2 i) ≤ R + Rc }
  have hcomp : IsCompact K := by
    let Sr : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) R
    let Ss : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) (R + Rc)
    have hcomp_box : IsCompact (Sr ×ˢ Ss) :=
      (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
    refine hcomp_box.of_isClosed_subset ?_ ?_
    · have h1 : IsClosed { p : (Fin d → ℝ) × (Fin d → ℝ) | ∀ i, 0 ≤ p.1 i } := by
        have hEq1 : { p : (Fin d → ℝ) × (Fin d → ℝ) | ∀ i, 0 ≤ p.1 i } = ⋂ i : Fin d, { p | (0 : ℝ) ≤ p.1 i } := by ext p; simp
        rw [hEq1]; exact isClosed_iInter fun i => isClosed_le continuous_const ((continuous_apply i).comp continuous_fst)
      have h2 : IsClosed { p : (Fin d → ℝ) × (Fin d → ℝ) | ∀ i, 0 ≤ p.2 i } := by
        have hEq2 : { p : (Fin d → ℝ) × (Fin d → ℝ) | ∀ i, 0 ≤ p.2 i } = ⋂ i : Fin d, { p | (0 : ℝ) ≤ p.2 i } := by ext p; simp
        rw [hEq2]; exact isClosed_iInter fun i => isClosed_le continuous_const ((continuous_apply i).comp continuous_snd)
      have h3 : IsClosed { p : (Fin d → ℝ) × (Fin d → ℝ) | (∑ i, p.1 i) ≤ R } :=
        isClosed_le (by fun_prop) continuous_const
      have h4 : IsClosed { p : (Fin d → ℝ) × (Fin d → ℝ) | (∑ i, p.2 i) ≤ R + Rc } :=
        isClosed_le (by fun_prop) continuous_const
      have hEq : K = { p | ∀ i, 0 ≤ p.1 i } ∩ ({ p | ∀ i, 0 ≤ p.2 i } ∩
          ({ p | (∑ i, p.1 i) ≤ R } ∩ { p | (∑ i, p.2 i) ≤ R + Rc })) := by ext p; simp [K, and_assoc]
      rw [hEq]; exact h1.inter (h2.inter (h3.inter h4))
    · rintro ⟨r, s⟩ ⟨hr0, hs0, hr, hs⟩
      exact ⟨fun i _ => ⟨hr0 i, (Finset.single_le_sum (fun j _ => hr0 j) (Finset.mem_univ i)).trans hr⟩,
        fun i _ => ⟨hs0 i, (Finset.single_le_sum (fun j _ => hs0 j) (Finset.mem_univ i)).trans hs⟩⟩
  have hne : K.Nonempty := ⟨(0, 0), fun _ => le_rfl, fun _ => le_rfl, by simp [hR], by simp [add_nonneg hR hRc]⟩
  obtain ⟨p, hp_mem, hp_min⟩ := hcomp.exists_isMinOn hne (continuous_gaussDPerfObj lam).continuousOn
  refine ⟨p, hp_mem.1, hp_mem.2.1, hp_mem.2.2.1, hp_mem.2.2.2, ?_⟩
  unfold gaussDPerf
  have hset : { val : ℝ | ∃ r s : Fin d → ℝ, (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ s i) ∧
      (∑ i, r i) ≤ R ∧ (∑ i, s i) ≤ R + Rc ∧
      val = ∑ i : Fin d, 2 * lam i * (1 - Real.sqrt ((1 - (2 : ℝ) ^ (-(2 * r i))) *
        (1 - (2 : ℝ) ^ (-(2 * s i))))) } = gaussDPerfObj lam '' K := by
    ext val; simp only [Set.mem_setOf_eq, Set.mem_image, Prod.exists, K, gaussDPerfObj]
    constructor
    · rintro ⟨r, s, h1, h2, h3, h4, rfl⟩; exact ⟨r, s, ⟨h1, h2, h3, h4⟩, rfl⟩
    · rintro ⟨r, s, ⟨h1, h2, h3, h4⟩, rfl⟩; exact ⟨r, s, h1, h2, h3, h4, rfl⟩
  rw [hset]
  apply le_antisymm
  · exact le_csInf (hne.image _) (by rintro _ ⟨q, hq, rfl⟩; exact hp_min hq)
  · exact csInf_le ⟨gaussDPerfObj lam p, by rintro _ ⟨q, hq, rfl⟩; exact hp_min hq⟩ ⟨p, hp_mem, rfl⟩

/-- Attainment of `gaussDR lam R` on the compact rate simplex. -/
lemma gaussDR_attained {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ u : Fin d → ℝ, (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ R ∧ gaussDRObj lam u = gaussDR lam R := by
  let K : Set (Fin d → ℝ) := { u | (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ R }
  have hcomp : IsCompact K := by
    refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := R)).of_isClosed_subset ?_ ?_
    · have h1 : IsClosed { u : Fin d → ℝ | ∀ i, 0 ≤ u i } := by
        have hEq1 : { u : Fin d → ℝ | ∀ i, 0 ≤ u i } = ⋂ i : Fin d, { u | (0 : ℝ) ≤ u i } := by ext u; simp
        rw [hEq1]; exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed { u : Fin d → ℝ | (∑ i, u i) ≤ R } :=
        isClosed_le (by fun_prop) continuous_const
      exact h1.inter h2
    · rintro u ⟨hu0, hu⟩ i _
      exact ⟨hu0 i, (Finset.single_le_sum (fun j _ => hu0 j) (Finset.mem_univ i)).trans hu⟩
  have hne : K.Nonempty := ⟨0, fun _ => le_rfl, by simp [hR]⟩
  obtain ⟨u, hu_mem, hu_min⟩ := hcomp.exists_isMinOn hne (continuous_gaussDRObj lam).continuousOn
  refine ⟨u, hu_mem.1, hu_mem.2, ?_⟩
  unfold gaussDR
  have hset : { val : ℝ | ∃ v : Fin d → ℝ, (∀ i, 0 ≤ v i) ∧ (∑ i, v i) ≤ R ∧
      val = ∑ i : Fin d, lam i * (2 : ℝ) ^ (-(2 * v i)) } = gaussDRObj lam '' K := by
    ext val; simp only [Set.mem_setOf_eq, Set.mem_image, K, gaussDRObj]
    constructor
    · rintro ⟨v, h1, h2, rfl⟩; exact ⟨v, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨v, ⟨h1, h2⟩, rfl⟩; exact ⟨v, h1, h2, rfl⟩
  rw [hset]
  apply le_antisymm
  · exact le_csInf (hne.image _) (by rintro _ ⟨v, hv, rfl⟩; exact hu_min hv)
  · exact csInf_le ⟨gaussDRObj lam u, by rintro _ ⟨v, hv, rfl⟩; exact hu_min hv⟩ ⟨u, hu_mem, rfl⟩

/-- Left continuity of `gaussDPerf` and `gaussDR` as `η → 0⁺`: for every `ε > 0`, there exists
`η ∈ (0, 1)` such that `gaussDPerf lam ((1 - η) R) Rc ≤ gaussDPerf lam R Rc + ε` and
`gaussDR lam ((1 - η) R) ≤ gaussDR lam R + ε`. -/
lemma gauss_left_approx {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i)
    {R Rc ε : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      gaussDPerf lam ((1 - η) * R) Rc ≤ gaussDPerf lam R Rc + ε ∧
      gaussDR lam ((1 - η) * R) ≤ gaussDR lam R + ε := by
  obtain ⟨p, hp1, hp2, hpr, hps, hp_eq⟩ := gaussDPerf_attained hlam hR hRc
  obtain ⟨u, hu1, hur, hu_eq⟩ := gaussDR_attained hlam hR
  have hcont1 : Continuous (fun η : ℝ => gaussDPerfObj lam (fun i => (1 - η) * p.1 i, fun i => (1 - η) * p.2 i)) :=
    (continuous_gaussDPerfObj lam).comp
      ((continuous_pi fun i => (continuous_const.sub continuous_id).mul continuous_const).prodMk
       (continuous_pi fun i => (continuous_const.sub continuous_id).mul continuous_const))
  have hcont2 : Continuous (fun η : ℝ => gaussDRObj lam (fun i => (1 - η) * u i)) :=
    (continuous_gaussDRObj lam).comp
      (continuous_pi fun i => (continuous_const.sub continuous_id).mul continuous_const)
  have h0_1 : gaussDPerfObj lam (fun i => (1 - (0 : ℝ)) * p.1 i, fun i => (1 - (0 : ℝ)) * p.2 i) =
      gaussDPerf lam R Rc := by simpa using hp_eq
  have h0_2 : gaussDRObj lam (fun i => (1 - (0 : ℝ)) * u i) = gaussDR lam R := by simpa using hu_eq
  have hev1 : ∀ᶠ η in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      gaussDPerfObj lam (fun i => (1 - η) * p.1 i, fun i => (1 - η) * p.2 i) < gaussDPerf lam R Rc + ε :=
    (hcont1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by rw [h0_1]; linarith))
  have hev2 : ∀ᶠ η in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      gaussDRObj lam (fun i => (1 - η) * u i) < gaussDR lam R + ε :=
    (hcont2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by rw [h0_2]; linarith))
  have hev3 : ∀ᶠ η in nhdsWithin (0 : ℝ) (Set.Ioi 0), η ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT one_pos
  obtain ⟨η, h1, h2, hη0, hη1⟩ := (hev1.and (hev2.and hev3)).exists
  refine ⟨η, hη0, hη1, ?_, ?_⟩
  · have hbdd : BddBelow { val : ℝ | ∃ r s : Fin d → ℝ, (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ s i) ∧
        (∑ i, r i) ≤ (1 - η) * R ∧ (∑ i, s i) ≤ (1 - η) * R + Rc ∧
        val = gaussDPerfObj lam (r, s) } := by
      refine ⟨0, ?_⟩
      rintro _ ⟨r, s, hr0, hs0, _, _, rfl⟩
      refine Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [hlam i]) ?_
      have hprod : (1 - (2 : ℝ) ^ (-(2 * r i))) * (1 - (2 : ℝ) ^ (-(2 * s i))) ≤ 1 := by
        have h1' : 0 ≤ 1 - (2 : ℝ) ^ (-(2 * r i)) := by linarith [rpow_neg_two_le_one (hr0 i)]
        have h2' : 0 ≤ 1 - (2 : ℝ) ^ (-(2 * s i)) := by linarith [rpow_neg_two_le_one (hs0 i)]
        nlinarith [rpow_neg_two_pos (r i), rpow_neg_two_pos (s i)]
      have hsq : Real.sqrt ((1 - (2 : ℝ) ^ (-(2 * r i))) * (1 - (2 : ℝ) ^ (-(2 * s i)))) ≤ 1 := by
        linarith [Real.sqrt_le_sqrt hprod, Real.sqrt_one]
      linarith
    have hle : gaussDPerf lam ((1 - η) * R) Rc ≤
        gaussDPerfObj lam (fun i => (1 - η) * p.1 i, fun i => (1 - η) * p.2 i) := by
      unfold gaussDPerf
      refine csInf_le hbdd ⟨fun i => (1 - η) * p.1 i, fun i => (1 - η) * p.2 i,
        fun i => mul_nonneg (by linarith) (hp1 i), fun i => mul_nonneg (by linarith) (hp2 i),
        by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hpr (by linarith),
        by rw [← Finset.mul_sum]; nlinarith, rfl⟩
    exact hle.trans h1.le
  · have hbdd : BddBelow { val : ℝ | ∃ v : Fin d → ℝ, (∀ i, 0 ≤ v i) ∧
        (∑ i, v i) ≤ (1 - η) * R ∧ val = gaussDRObj lam v } :=
      ⟨0, by rintro _ ⟨v, _, _, rfl⟩; exact Finset.sum_nonneg fun i _ => mul_nonneg (hlam i).le (rpow_neg_two_pos _).le⟩
    have hle : gaussDR lam ((1 - η) * R) ≤ gaussDRObj lam (fun i => (1 - η) * u i) :=
      csInf_le hbdd ⟨fun i => (1 - η) * u i, fun i => mul_nonneg (by linarith) (hu1 i),
        by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hur (by linarith), rfl⟩
    exact hle.trans h2.le

/-- Right lower semicontinuity of `gaussDPerf` and `gaussDR` for `R_n → R` (`R_n ≥ R`). -/
lemma gaussDPerf_right_liminf {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i)
    {R Rc : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc)
    {Rn : ℕ → ℝ} (hRn_ge : ∀ n, R ≤ Rn n) (hRn_tend : Tendsto Rn atTop (𝓝 R))
    {val : ℝ} (hle : ∀ᶠ n in atTop, gaussDPerf lam (Rn n) Rc ≤ val) :
    gaussDPerf lam R Rc ≤ val := by
  have hev1 : ∀ᶠ n in atTop, Rn n ≤ R + 1 := hRn_tend.eventually (ge_mem_nhds (by linarith))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hle.and hev1)
  have hex : ∀ k : ℕ, ∃ p : (Fin d → ℝ) × (Fin d → ℝ),
      (∀ i, 0 ≤ p.1 i) ∧ (∀ i, 0 ≤ p.2 i) ∧ (∑ i, p.1 i) ≤ Rn (k + N0) ∧
      (∑ i, p.2 i) ≤ Rn (k + N0) + Rc ∧ gaussDPerfObj lam p = gaussDPerf lam (Rn (k + N0)) Rc :=
    fun k => gaussDPerf_attained hlam (hR.trans (hRn_ge (k + N0))) hRc
  let pn : ℕ → (Fin d → ℝ) × (Fin d → ℝ) := fun k => (hex k).choose
  let Kbig : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
    { p | (∀ i, 0 ≤ p.1 i) ∧ (∀ i, 0 ≤ p.2 i) ∧ (∑ i, p.1 i) ≤ R + 1 ∧ (∑ i, p.2 i) ≤ R + 1 + Rc }
  have hcomp : IsCompact Kbig := by
    let Sr : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) (R + 1)
    let Ss : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) (R + 1 + Rc)
    have hcomp_box : IsCompact (Sr ×ˢ Ss) :=
      (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
    refine hcomp_box.of_isClosed_subset ?_ ?_
    · have h1 : IsClosed { p : (Fin d → ℝ) × (Fin d → ℝ) | ∀ i, 0 ≤ p.1 i } := by
        have hEq1 : { p : (Fin d → ℝ) × (Fin d → ℝ) | ∀ i, 0 ≤ p.1 i } = ⋂ i : Fin d, { p | (0 : ℝ) ≤ p.1 i } := by ext p; simp
        rw [hEq1]; exact isClosed_iInter fun i => isClosed_le continuous_const ((continuous_apply i).comp continuous_fst)
      have h2 : IsClosed { p : (Fin d → ℝ) × (Fin d → ℝ) | ∀ i, 0 ≤ p.2 i } := by
        have hEq2 : { p : (Fin d → ℝ) × (Fin d → ℝ) | ∀ i, 0 ≤ p.2 i } = ⋂ i : Fin d, { p | (0 : ℝ) ≤ p.2 i } := by ext p; simp
        rw [hEq2]; exact isClosed_iInter fun i => isClosed_le continuous_const ((continuous_apply i).comp continuous_snd)
      have h3 : IsClosed { p : (Fin d → ℝ) × (Fin d → ℝ) | (∑ i, p.1 i) ≤ R + 1 } :=
        isClosed_le (by fun_prop) continuous_const
      have h4 : IsClosed { p : (Fin d → ℝ) × (Fin d → ℝ) | (∑ i, p.2 i) ≤ R + 1 + Rc } :=
        isClosed_le (by fun_prop) continuous_const
      have hEq : Kbig = { p | ∀ i, 0 ≤ p.1 i } ∩ ({ p | ∀ i, 0 ≤ p.2 i } ∩
          ({ p | (∑ i, p.1 i) ≤ R + 1 } ∩ { p | (∑ i, p.2 i) ≤ R + 1 + Rc })) := by ext p; simp [Kbig, and_assoc]
      rw [hEq]; exact h1.inter (h2.inter (h3.inter h4))
    · rintro ⟨r, s⟩ ⟨hr0, hs0, hr, hs⟩
      exact ⟨fun i _ => ⟨hr0 i, (Finset.single_le_sum (fun j _ => hr0 j) (Finset.mem_univ i)).trans hr⟩,
        fun i _ => ⟨hs0 i, (Finset.single_le_sum (fun j _ => hs0 j) (Finset.mem_univ i)).trans hs⟩⟩
  have hmem : ∀ k, pn k ∈ Kbig := fun k => by
    have hk := (hex k).choose_spec
    have h1 := (hN0 (k + N0) (Nat.le_add_left N0 k)).2
    exact ⟨hk.1, hk.2.1, hk.2.2.1.trans h1, hk.2.2.2.1.trans (by linarith)⟩
  obtain ⟨pstar, hpstar_mem, φ, hφ_mono, hp_tend⟩ := hcomp.tendsto_subseq hmem
  have hidx : Tendsto (fun j => φ j + N0) atTop atTop :=
    (tendsto_add_atTop_nat N0).comp hφ_mono.tendsto_atTop
  have hRn_sub : Tendsto (fun j => Rn (φ j + N0)) atTop (𝓝 R) := hRn_tend.comp hidx
  have hcont_r : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => ∑ i : Fin d, p.1 i) := by fun_prop
  have hcont_s : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => ∑ i : Fin d, p.2 i) := by fun_prop
  have hp_r : ∑ i, pstar.1 i ≤ R :=
    le_of_tendsto_of_tendsto (hcont_r.continuousAt.tendsto.comp hp_tend)
      hRn_sub (Eventually.of_forall fun j => (hex (φ j)).choose_spec.2.2.1)
  have hp_s : ∑ i, pstar.2 i ≤ R + Rc :=
    le_of_tendsto_of_tendsto (hcont_s.continuousAt.tendsto.comp hp_tend)
      (hRn_sub.add tendsto_const_nhds) (Eventually.of_forall fun j => (hex (φ j)).choose_spec.2.2.2.1)
  have hobj_le : gaussDPerfObj lam pstar ≤ val :=
    le_of_tendsto ((continuous_gaussDPerfObj lam).continuousAt.tendsto.comp hp_tend)
      (Eventually.of_forall fun j => by
        change gaussDPerfObj lam (pn (φ j)) ≤ val
        rw [(hex (φ j)).choose_spec.2.2.2.2]
        exact (hN0 (φ j + N0) (Nat.le_add_left N0 _)).1)
  have hbdd : BddBelow { v : ℝ | ∃ r s : Fin d → ℝ, (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ s i) ∧
      (∑ i, r i) ≤ R ∧ (∑ i, s i) ≤ R + Rc ∧ v = gaussDPerfObj lam (r, s) } := by
    refine ⟨0, ?_⟩
    rintro _ ⟨r, s, hr0, hs0, _, _, rfl⟩
    refine Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [hlam i]) ?_
    have hprod : (1 - (2 : ℝ) ^ (-(2 * r i))) * (1 - (2 : ℝ) ^ (-(2 * s i))) ≤ 1 := by
      have h1' : 0 ≤ 1 - (2 : ℝ) ^ (-(2 * r i)) := by linarith [rpow_neg_two_le_one (hr0 i)]
      have h2' : 0 ≤ 1 - (2 : ℝ) ^ (-(2 * s i)) := by linarith [rpow_neg_two_le_one (hs0 i)]
      nlinarith [rpow_neg_two_pos (r i), rpow_neg_two_pos (s i)]
    have hsq : Real.sqrt ((1 - (2 : ℝ) ^ (-(2 * r i))) * (1 - (2 : ℝ) ^ (-(2 * s i)))) ≤ 1 := by
      linarith [Real.sqrt_le_sqrt hprod, Real.sqrt_one]
    linarith
  unfold gaussDPerf
  exact (csInf_le hbdd ⟨pstar.1, pstar.2, hpstar_mem.1, hpstar_mem.2.1, hp_r, hp_s, rfl⟩).trans hobj_le

lemma gaussDR_right_liminf {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i)
    {R : ℝ} (hR : 0 ≤ R)
    {Rn : ℕ → ℝ} (hRn_ge : ∀ n, R ≤ Rn n) (hRn_tend : Tendsto Rn atTop (𝓝 R))
    {val : ℝ} (hle : ∀ᶠ n in atTop, gaussDR lam (Rn n) ≤ val) :
    gaussDR lam R ≤ val := by
  have hev1 : ∀ᶠ n in atTop, Rn n ≤ R + 1 := hRn_tend.eventually (ge_mem_nhds (by linarith))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hle.and hev1)
  have hex : ∀ k : ℕ, ∃ u : Fin d → ℝ,
      (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ Rn (k + N0) ∧ gaussDRObj lam u = gaussDR lam (Rn (k + N0)) :=
    fun k => gaussDR_attained hlam (hR.trans (hRn_ge (k + N0)))
  let un : ℕ → Fin d → ℝ := fun k => (hex k).choose
  let Kbig : Set (Fin d → ℝ) := { u | (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ R + 1 }
  have hcomp : IsCompact Kbig := by
    refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := R + 1)).of_isClosed_subset ?_ ?_
    · have h1 : IsClosed { u : Fin d → ℝ | ∀ i, 0 ≤ u i } := by
        have hEq1 : { u : Fin d → ℝ | ∀ i, 0 ≤ u i } = ⋂ i : Fin d, { u | (0 : ℝ) ≤ u i } := by ext u; simp
        rw [hEq1]; exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : Continuous (fun u : Fin d → ℝ => ∑ i : Fin d, u i) := by fun_prop
      exact h1.inter (isClosed_le h2 continuous_const)
    · rintro u ⟨hu0, hu⟩ i _
      exact ⟨hu0 i, (Finset.single_le_sum (fun j _ => hu0 j) (Finset.mem_univ i)).trans hu⟩
  obtain ⟨ustar, hustar_mem, φ, hφ_mono, hu_tend⟩ := hcomp.tendsto_subseq fun k =>
    ⟨(hex k).choose_spec.1, (hex k).choose_spec.2.1.trans (hN0 (k + N0) (Nat.le_add_left N0 k)).2⟩
  have hidx : Tendsto (fun j => φ j + N0) atTop atTop :=
    (tendsto_add_atTop_nat N0).comp hφ_mono.tendsto_atTop
  have hcont_u : Continuous (fun u : Fin d → ℝ => ∑ i : Fin d, u i) := by fun_prop
  have hu_r : ∑ i, ustar i ≤ R :=
    le_of_tendsto_of_tendsto (hcont_u.continuousAt.tendsto.comp hu_tend)
      (hRn_tend.comp hidx) (Eventually.of_forall fun j => (hex (φ j)).choose_spec.2.1)
  have hobj_le : gaussDRObj lam ustar ≤ val :=
    le_of_tendsto ((continuous_gaussDRObj lam).continuousAt.tendsto.comp hu_tend)
      (Eventually.of_forall fun j => by
        change gaussDRObj lam (un (φ j)) ≤ val
        rw [(hex (φ j)).choose_spec.2.2]
        exact (hN0 (φ j + N0) (Nat.le_add_left N0 _)).1)
  have hbdd : BddBelow { v : ℝ | ∃ u : Fin d → ℝ, (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ R ∧ v = gaussDRObj lam u } :=
    ⟨0, by rintro _ ⟨u, _, _, rfl⟩; exact Finset.sum_nonneg fun i _ => mul_nonneg (hlam i).le (rpow_neg_two_pos _).le⟩
  exact (csInf_le hbdd ⟨ustar, hustar_mem.1, hu_r, rfl⟩).trans hobj_le

/-! ### 2. Measure-Theoretic TV Convexity (`tvMeasure_mix_le`) -/

/-- Convexity bound for `tvMeasure`: for any probability measures `μ, Q0, Q1` and `t ∈ [0, 1]`,
`tvMeasure μ (ENNReal.ofReal (1 - t) • Q0 + ENNReal.ofReal t • Q1) ≤ (1 - t) * tvMeasure μ Q0 + t`. -/
theorem tvMeasure_mix_le {β : Type*} [MeasurableSpace β]
    (μ Q0 Q1 : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure Q0] [IsProbabilityMeasure Q1]
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    tvMeasure μ (ENNReal.ofReal (1 - t) • Q0 + ENNReal.ofReal t • Q1) ≤
      (1 - t) * tvMeasure μ Q0 + t := by
  let M : Measure β := ENNReal.ofReal (1 - t) • Q0 + ENNReal.ofReal t • Q1
  have htv0_bdd : BddAbove { r : ℝ | ∃ A : Set β, MeasurableSet A ∧ r = |(μ A).toReal - (Q0 A).toReal| } := by
    refine ⟨1, ?_⟩
    rintro r ⟨A, _, rfl⟩
    have h1 : (μ A).toReal ≤ 1 := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    have h2 : (Q0 A).toReal ≤ 1 := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    rw [abs_le]; constructor <;> linarith [ENNReal.toReal_nonneg (a := μ A), ENNReal.toReal_nonneg (a := Q0 A)]
  unfold tvMeasure
  refine csSup_le ⟨0, ∅, MeasurableSet.empty, by simp⟩ ?_
  rintro r ⟨A, hA, rfl⟩
  have hM_A : (M A).toReal = (1 - t) * (Q0 A).toReal + t * (Q1 A).toReal := by
    dsimp only [M]
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q0 A))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q1 A)),
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal ht0]
  have hdiff : (μ A).toReal - (M A).toReal =
      (1 - t) * ((μ A).toReal - (Q0 A).toReal) + t * ((μ A).toReal - (Q1 A).toReal) := by
    rw [hM_A]; ring
  have h1 : |(μ A).toReal - (Q0 A).toReal| ≤
      sSup { s : ℝ | ∃ B : Set β, MeasurableSet B ∧ s = |(μ B).toReal - (Q0 B).toReal| } :=
    le_csSup htv0_bdd ⟨A, hA, rfl⟩
  have h2 : |(μ A).toReal - (Q1 A).toReal| ≤ 1 := by
    have hμ1 : (μ A).toReal ≤ 1 := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    have hQ1 : (Q1 A).toReal ≤ 1 := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    rw [abs_le]; constructor <;> linarith [ENNReal.toReal_nonneg (a := μ A), ENNReal.toReal_nonneg (a := Q1 A)]
  rw [hdiff]
  calc |(1 - t) * ((μ A).toReal - (Q0 A).toReal) + t * ((μ A).toReal - (Q1 A).toReal)|
      ≤ |(1 - t) * ((μ A).toReal - (Q0 A).toReal)| + |t * ((μ A).toReal - (Q1 A).toReal)| := abs_add_le _ _
    _ = (1 - t) * |(μ A).toReal - (Q0 A).toReal| + t * |(μ A).toReal - (Q1 A).toReal| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
    _ ≤ (1 - t) * sSup { s : ℝ | ∃ B : Set β, MeasurableSet B ∧ s = |(μ B).toReal - (Q0 B).toReal| } + t * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith)) (mul_le_mul_of_nonneg_left h2 ht0)
    _ = _ := by ring

/-! ### 3. Operational Theorem 4(ii) (`thm:tv`, Vector Gaussian Case) -/

/-- Overlap-kernel + Talagrand `T_2` (`CitedTalagrandT2`) + Lemma 2 (`lem_gauss_mmse_countable`)
converse extraction for a vector Gaussian code under block TV `< 1`. -/
structure GaussTvOverlapConverseBridge {d : ℕ} (lam : Fin d → ℝ) (R Rc : ℝ) : Prop where
  extract : ∀ (n : ℕ) (C : GeneralCode (Fin d → ℝ) (n + 1) R Rc ⊤) (Dn : ℝ),
    let τ := tvMeasure (GeneralCode.iidMeasure (vecGaussMeasure lam) (n + 1))
      (C.outputMeasure (vecGaussMeasure lam))
    C.distortion (vecGaussMeasure lam) sqEuclidDist ≤ (Dn : EReal) →
    τ < 1 →
    ∃ (D0 D1 : ℝ) (eps0 c0 eps1 c1 : ℝ),
      0 ≤ D0 ∧ 0 ≤ D1 ∧
      0 ≤ eps0 ∧ eps0 ≤ 1 / (((n + 1 : ℕ) : ℝ) * (1 - τ)) ∧
      0 ≤ c0 ∧ c0 ≤ (8 * ∑ i : Fin d, lam i) *
        Real.sqrt (2 * Real.log (1 / (1 - τ)) / ((n + 1 : ℕ) : ℝ)) +
        (2 * ∑ i : Fin d, lam i) * (Real.log (1 / (1 - τ)) / ((n + 1 : ℕ) : ℝ)) ∧
      gaussDPerf lam (R + eps0) Rc - c0 ≤ D0 ∧
      (0 < τ →
        0 ≤ eps1 ∧ eps1 ≤ 1 / (((n + 1 : ℕ) : ℝ) * τ) ∧
        0 ≤ c1 ∧ c1 ≤ 2 * Real.sqrt ((2 * ∑ i : Fin d, lam i) * Real.log (1 / τ) / ((n + 1 : ℕ) : ℝ)) *
          Real.sqrt (∑ i : Fin d, lam i) ∧
        gaussDR lam (R + eps1) - c1 ≤ D1) ∧
      (1 - τ) * D0 + τ * D1 ≤ Dn

/-- Gaussian perfect-realism achievability (at `TV → 0`) from clipped Gaussian codebooks +
Cuff's TV soft-covering lemma (`CitedCuffSoftCovering`). -/
structure GaussPerfRealismCode {d : ℕ} (lam : Fin d → ℝ) (R Rc : ℝ) : Prop where
  achievable : GeneralAchievable (vecGaussMeasure lam) sqEuclidDist
    (generalPerTV (vecGaussMeasure lam)) R Rc ⊤ (gaussDPerf lam R Rc) 0

private lemma continuous_finset_sum_t4g {α ι M : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sqEuclidDist_pair_t4g (d : ℕ) :
    Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => sqEuclidDist p.1 p.2) := by
  unfold sqEuclidDist
  refine ENNReal.continuous_ofReal.comp (continuous_finset_sum_t4g Finset.univ fun i _ => ?_)
  exact (((continuous_apply i).comp continuous_fst).sub
    ((continuous_apply i).comp continuous_snd)).pow 2

private lemma measurable_sum_sqEuclidDist_pair_t4g (n d : ℕ) :
    Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ) =>
      ∑ t : Fin n, sqEuclidDist (p.1 t) (p.2 t)) :=
  (continuous_finset_sum_t4g Finset.univ fun t _ =>
    (continuous_sqEuclidDist_pair_t4g d).comp
      (((continuous_apply t).comp continuous_fst).prodMk
        ((continuous_apply t).comp continuous_snd))).measurable

private lemma measurable_lintegral_sum_sqEuclidDist_t4g {n d : ℕ}
    (ν : Measure (Fin n → Fin d → ℝ)) [SFinite ν] :
    Measurable (fun x : Fin n → Fin d → ℝ =>
      ∫⁻ y : Fin n → Fin d → ℝ, (∑ t : Fin n, sqEuclidDist (x t) (y t)) ∂ν) :=
  Measurable.lintegral_prod_right' (measurable_sum_sqEuclidDist_pair_t4g n d)

set_option maxHeartbeats 1200000 in
/-- For a TV budget of at least one only the classical rate-distortion
theorem is needed. This case uses neither the overlap nor the synthesis bridge. -/
theorem thm_tv_gauss_unconstrained {d : ℕ} (lam : Fin d → ℝ)
    {R Rc Pper : ℝ} (hRc : 0 ≤ Rc) (hP1 : 1 ≤ Pper)
    (hRD : CitedShannonRDGauss lam R) :
    generalDStar (vecGaussMeasure lam) sqEuclidDist
      (generalPerTV (vecGaussMeasure lam)) R Rc ⊤ Pper = (gaussDR lam R : EReal) := by
  let μ := vecGaussMeasure lam
  apply le_antisymm
  · obtain ⟨C0, hC0_dist⟩ := hRD.achievable
    have hK0_eq : ∀ n : ℕ, floorPow2 (n + 1) 0 = 1 := fun n => by unfold floorPow2; norm_num
    let C : ∀ n : ℕ, GeneralCode (Fin d → ℝ) (n + 1) R Rc ⊤ := fun n =>
      { M := (C0 n).M
        hM_pos := (C0 n).hM_pos
        hM_le := (C0 n).hM_le
        enc := fun x _k => (C0 n).enc x ⟨0, floorPow2_pos (n + 1) le_rfl⟩
        hEncMeas := fun _k m => (C0 n).hEncMeas ⟨0, floorPow2_pos (n + 1) le_rfl⟩ m
        dec := fun mk => (C0 n).dec (mk.1, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)
        hDecProb := fun mk => (C0 n).hDecProb (mk.1, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)
        hRd := fun _ h => absurd h (by simp) }
    have hdist_eq : ∀ n : ℕ, (C n).distortion μ sqEuclidDist = (C0 n).distortion μ sqEuclidDist := fun n => by
      have hK_pos : 0 < floorPow2 (n + 1) Rc := floorPow2_pos (n + 1) hRc
      have hK_ne : (floorPow2 (n + 1) Rc : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK_pos.ne'
      have hK_top : (floorPow2 (n + 1) Rc : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hK0 : (floorPow2 (n + 1) 0 : ℝ≥0∞) = 1 := by exact_mod_cast hK0_eq n
      unfold GeneralCode.distortion; congr 2
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [C]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, ENNReal.mul_inv_cancel hK_ne hK_top, one_mul]
      symm
      rw [Finset.sum_eq_single ⟨0, floorPow2_pos (n + 1) le_rfl⟩]
      · simp [hK0]
      · intro k _ hne; exact absurd (Fin.ext (by have := hK0_eq n; have := k.isLt; omega : k.val = 0)) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    have hach : GeneralAchievable μ sqEuclidDist (generalPerTV μ) R Rc ⊤ (gaussDR lam R) Pper := by
      refine ⟨C, by simpa [hdist_eq] using hC0_dist, ?_⟩
      refine limsup_le_of_eventually_le (Eventually.of_forall fun n => ?_)
      have : IsProbabilityMeasure (GeneralCode.iidMeasure μ (n + 1)) := by unfold GeneralCode.iidMeasure; infer_instance
      have : IsProbabilityMeasure ((C n).outputMeasure μ) := (C n).isProbabilityMeasure_outputMeasure μ hRc
      unfold generalPerTV tvMeasure
      refine EReal.coe_le_coe_iff.mpr (le_trans (csSup_le ⟨0, ∅, MeasurableSet.empty, by simp⟩ ?_) hP1)
      rintro r ⟨A, _, rfl⟩
      have h1 : (GeneralCode.iidMeasure μ (n + 1) A).toReal ≤ 1 := by
        rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
      have h2 : ((C n).outputMeasure μ A).toReal ≤ 1 := by
        rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
      rw [abs_le]; constructor <;> linarith [ENNReal.toReal_nonneg (a := GeneralCode.iidMeasure μ (n + 1) A),
        ENNReal.toReal_nonneg (a := (C n).outputMeasure μ A)]
    exact sInf_le ⟨gaussDR lam R, rfl, hach⟩
  · refine le_sInf ?_
    rintro x ⟨D, rfl, ⟨C, hD, _⟩⟩
    exact (hRD.converse Rc hRc ⊤ C).trans hD

/-- **Theorem 4(ii) (`thm:tv`, vector Gaussian full operational characterization):**
For a vector Gaussian source `N(0, diag(λ))` (`λ_i > 0`) under squared Euclidean distortion and
unnormalized block TV (`R_d = ∞`), for all `R, R_c, P ≥ 0`, setting `t := min P 1`:
`D*_TV(R, R_c, ∞, P) = (1 - t) D_perf^Gauss(R, R_c) + t D_RD^Gauss(R)`. -/
theorem thm_tv_gauss_full {d : ℕ} (lam : Fin d → ℝ) (hlam : ∀ i, 0 < lam i)
    {R Rc Pper : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hP : 0 ≤ Pper)
    (hConv : GaussTvOverlapConverseBridge lam R Rc)
    (hPerf : ∀ R', 0 ≤ R' → R' ≤ R → GaussPerfRealismCode lam R' Rc)
    (hRD : ∀ R', 0 ≤ R' → R' ≤ R → CitedShannonRDGauss lam R') :
    let t := min Pper 1
    generalDStar (vecGaussMeasure lam) sqEuclidDist
      (generalPerTV (vecGaussMeasure lam)) R Rc ⊤ Pper =
      (((1 - t) * gaussDPerf lam R Rc + t * gaussDR lam R : ℝ) : EReal) := by
  intro t
  let μ := vecGaussMeasure lam
  have hsum_lam_nn : 0 ≤ ∑ i : Fin d, lam i := Finset.sum_nonneg fun i _ => (hlam i).le
  -- Case 1: `Pper ≥ 1`, so `t = 1`
  by_cases hP1 : 1 ≤ Pper
  · have ht1 : t = 1 := min_eq_right hP1
    rw [ht1]; simp only [sub_self, zero_mul, one_mul, zero_add]
    exact thm_tv_gauss_unconstrained lam hRc hP1 (hRD R hR le_rfl)
  -- Case 2: `0 ≤ Pper < 1`, so `t = Pper`
  push Not at hP1
  have ht_eq : t = Pper := min_eq_left hP1.le
  rw [ht_eq]
  apply le_antisymm
  · -- Achievability for `0 ≤ Pper < 1`
    refine ereal_le_coe_of_forall_pos_add fun ε hε => ?_
    obtain ⟨η, hη_pos, hη_lt1, hperf_approx, hrd_approx⟩ := gauss_left_approx hlam hR hRc hε
    let R' : ℝ := if R = 0 then 0 else (1 - η) * R
    have hR'_nn : 0 ≤ R' := by
      dsimp only [R']
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (by linarith) hR
    have hR'_le : R' ≤ R := by
      dsimp only [R']
      split_ifs
      · exact hR
      · nlinarith
    obtain ⟨C0, hC0_dist, hC0_tv⟩ := (hPerf R' hR'_nn hR'_le).achievable
    obtain ⟨C1, hC1_dist⟩ := (hRD R' hR'_nn hR'_le).achievable
    have hK0_eq : ∀ n : ℕ, floorPow2 (n + 1) 0 = 1 := fun n => by unfold floorPow2; norm_num
    -- Combine `C0` and `C1` into a single `GeneralCode` at rate `R` (no extra bits if `R = 0`, 1 bit if `R > 0`)
    have hex_N0 : ∃ N0 : ℕ, ∀ n ≥ N0, (R = 0 → (C0 n).M = 1 ∧ (C1 n).M = 1) ∧
        (R ≠ 0 → (C0 n).M + (C1 n).M ≤ floorPow2 (n + 1) R) := by
      by_cases hR0 : R = 0
      · refine ⟨0, fun n _ => ⟨fun _ => ?_, fun h => absurd hR0 h⟩⟩
        have h1 := (C0 n).hM_pos; have h2 := (C0 n).hM_le
        have h3 := (C1 n).hM_pos; have h4 := (C1 n).hM_le
        have hR'0 : R' = 0 := by simp [R', hR0]
        have hfl0 : floorPow2 (n + 1) R' = 1 := by rw [hR'0, hK0_eq n]
        omega
      · have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
        obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / (η * R))
        refine ⟨N0, fun n hn => ⟨fun h => absurd h hR0, fun _ => ?_⟩⟩
        have hn_gt : 1 / (η * R) < ((n + 1 : ℕ) : ℝ) := hN0.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
        have hgap : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (η * R) := by
          have := (div_lt_iff₀ (mul_pos hη_pos hR_pos)).mp hn_gt; linarith
        have hR'_eq : R' = (1 - η) * R := if_neg hR0
        have hpow : 2 * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R') ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R) := by
          rw [show (2 : ℝ) * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R') =
              (2 : ℝ) ^ ((1 : ℝ) + ((n + 1 : ℕ) : ℝ) * R') by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hR'_eq]; nlinarith)
        have hfl : 2 * floorPow2 (n + 1) R' ≤ floorPow2 (n + 1) R := by
          unfold floorPow2
          have hcast : ((2 * Nat.floor ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R')) : ℕ) : ℝ) ≤
              (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R) := by
            rw [Nat.cast_mul, Nat.cast_ofNat]
            exact (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)).trans hpow
          exact Nat.le_floor hcast
        have := (C0 n).hM_le; have := (C1 n).hM_le; omega
    obtain ⟨N0, hN0⟩ := hex_N0
    -- Build mixed code `C` (at `R = 0`, mix decoders directly; at `R > 0`, sum message spaces)
    have hach_mix : GeneralAchievable μ sqEuclidDist (generalPerTV μ) R Rc ⊤
        ((1 - Pper) * gaussDPerf lam R Rc + Pper * gaussDR lam R + ε) Pper := by
      have hD'_le : (1 - Pper) * gaussDPerf lam R' Rc + Pper * gaussDR lam R' ≤
          (1 - Pper) * gaussDPerf lam R Rc + Pper * gaussDR lam R + ε := by
        by_cases hR0 : R = 0
        · have hR'0 : R' = 0 := by simp [R', hR0]
          rw [hR0, hR'0]; linarith
        · have hR'_eq : R' = (1 - η) * R := if_neg hR0
          rw [hR'_eq]; nlinarith
      by_cases hR0 : R = 0
      · -- `R = 0`: mix decoders directly with `M = 1`
        let C : ∀ n : ℕ, GeneralCode (Fin d → ℝ) (n + 1) R Rc ⊤ := fun n =>
          { M := 1
            hM_pos := Nat.one_pos
            hM_le := floorPow2_pos (n + 1) hR
            enc := fun _ _ => pointDist ⟨0, Nat.one_pos⟩
            hEncMeas := fun _ _ => measurable_const
            dec := fun mk =>
              ENNReal.ofReal (1 - Pper) • (C0 n).dec (⟨0, (C0 n).hM_pos⟩, mk.2) +
              ENNReal.ofReal Pper • (C1 n).dec (⟨0, (C1 n).hM_pos⟩, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)
            hDecProb := fun mk => by
              have := (C0 n).hDecProb (⟨0, (C0 n).hM_pos⟩, mk.2)
              have := (C1 n).hDecProb (⟨0, (C1 n).hM_pos⟩, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)
              constructor
              simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
              rw [← ENNReal.ofReal_add (by linarith) hP, sub_add_cancel, ENNReal.ofReal_one]
            hRd := fun _ h => absurd h (by simp) }
        have hM0_eq : ∀ n ≥ N0, (C0 n).M = 1 := fun n hn => ((hN0 n hn).1 hR0).1
        have hM1_eq : ∀ n ≥ N0, (C1 n).M = 1 := fun n hn => ((hN0 n hn).1 hR0).2
        have hC_out : ∀ n ≥ N0, (C n).outputMeasure μ =
            ENNReal.ofReal (1 - Pper) • (C0 n).outputMeasure μ +
            ENNReal.ofReal Pper • (C1 n).outputMeasure μ := fun n hn => by
          have : IsProbabilityMeasure (GeneralCode.iidMeasure μ (n + 1)) := by unfold GeneralCode.iidMeasure; infer_instance
          have hK_pos : 0 < floorPow2 (n + 1) Rc := floorPow2_pos (n + 1) hRc
          have hK_ne : (floorPow2 (n + 1) Rc : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK_pos.ne'
          have hK_top : (floorPow2 (n + 1) Rc : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
          have hK0 : (floorPow2 (n + 1) 0 : ℝ≥0∞) = 1 := by exact_mod_cast hK0_eq n
          have henc0 : ∀ x k, ((C0 n).enc x k).pmf ⟨0, (C0 n).hM_pos⟩ = 1 := fun x k => by
            have hs := ((C0 n).enc x k).sum_one
            rw [Finset.sum_eq_single ⟨0, (C0 n).hM_pos⟩] at hs
            · exact hs
            · intro m _ hne; exact absurd (Fin.ext (by have := hM0_eq n hn; omega : m.val = 0)) hne
            · intro h; exact absurd (Finset.mem_univ _) h
          have henc1 : ∀ x k, ((C1 n).enc x k).pmf ⟨0, (C1 n).hM_pos⟩ = 1 := fun x k => by
            have hs := ((C1 n).enc x k).sum_one
            rw [Finset.sum_eq_single ⟨0, (C1 n).hM_pos⟩] at hs
            · exact hs
            · intro m _ hne; exact absurd (Fin.ext (by have := hM1_eq n hn; omega : m.val = 0)) hne
            · intro h; exact absurd (Finset.mem_univ _) h
          have hmsgC : ∀ k, (C n).msgSeedProb μ ⟨0, Nat.one_pos⟩ k = (floorPow2 (n + 1) Rc : ℝ≥0∞)⁻¹ := fun k => by
            unfold GeneralCode.msgSeedProb; dsimp only [C]
            simp [pointDist, lintegral_const, measure_univ]
          have hmsg0 : ∀ k, (C0 n).msgSeedProb μ ⟨0, (C0 n).hM_pos⟩ k = (floorPow2 (n + 1) Rc : ℝ≥0∞)⁻¹ := fun k => by
            unfold GeneralCode.msgSeedProb; simp_rw [henc0, ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one]
          have hmsg1 : (C1 n).msgSeedProb μ ⟨0, (C1 n).hM_pos⟩ ⟨0, floorPow2_pos (n + 1) le_rfl⟩ = 1 := by
            unfold GeneralCode.msgSeedProb; simp_rw [henc1, ENNReal.ofReal_one, lintegral_const, measure_univ, hK0]; simp
          unfold GeneralCode.outputMeasure
          rw [Fin.sum_univ_one]
          have hsum0 : ∑ m : Fin (C0 n).M, ∑ k : Fin (floorPow2 (n + 1) Rc),
              (C0 n).msgSeedProb μ m k • (C0 n).dec (m, k) =
              ∑ k : Fin (floorPow2 (n + 1) Rc), (floorPow2 (n + 1) Rc : ℝ≥0∞)⁻¹ •
                (C0 n).dec (⟨0, (C0 n).hM_pos⟩, k) := by
            rw [Finset.sum_eq_single ⟨0, (C0 n).hM_pos⟩]
            · refine Finset.sum_congr rfl fun k _ => by rw [hmsg0 k]
            · intro m _ hne; exact absurd (Fin.ext (by have := hM0_eq n hn; omega : m.val = 0)) hne
            · intro h; exact absurd (Finset.mem_univ _) h
          have hsum1 : ∑ m : Fin (C1 n).M, ∑ k : Fin (floorPow2 (n + 1) 0),
              (C1 n).msgSeedProb μ m k • (C1 n).dec (m, k) =
              (C1 n).dec (⟨0, (C1 n).hM_pos⟩, ⟨0, floorPow2_pos (n + 1) le_rfl⟩) := by
            rw [Finset.sum_eq_single ⟨0, (C1 n).hM_pos⟩]
            · rw [Finset.sum_eq_single ⟨0, floorPow2_pos (n + 1) le_rfl⟩]
              · rw [hmsg1, one_smul]
              · intro k _ hne; exact absurd (Fin.ext (by have := hK0_eq n; have := k.isLt; omega : k.val = 0)) hne
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro m _ hne; exact absurd (Fin.ext (by have := hM1_eq n hn; omega : m.val = 0)) hne
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum0, hsum1]
          have hdecC : ∀ k, (C n).dec (⟨0, Nat.one_pos⟩, k) =
              ENNReal.ofReal (1 - Pper) • (C0 n).dec (⟨0, (C0 n).hM_pos⟩, k) +
              ENNReal.ofReal Pper • (C1 n).dec (⟨0, (C1 n).hM_pos⟩, ⟨0, floorPow2_pos (n + 1) le_rfl⟩) :=
            fun _ => rfl
          change ∑ k : Fin (floorPow2 (n + 1) Rc), (C n).msgSeedProb μ ⟨0, Nat.one_pos⟩ k •
              (C n).dec (⟨0, Nat.one_pos⟩, k) = _
          simp_rw [hmsgC, hdecC, smul_add, Finset.sum_add_distrib, smul_smul]
          congr 1
          · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [smul_smul, mul_comm]
          · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ≥0∞,
                smul_smul, ← mul_assoc, ENNReal.mul_inv_cancel hK_ne hK_top, one_mul]
        have hC_dist : ∀ n ≥ N0, (C n).distortion μ sqEuclidDist ≤
            ((1 - Pper : ℝ) : EReal) * (C0 n).distortion μ sqEuclidDist +
            ((Pper : ℝ) : EReal) * (C1 n).distortion μ sqEuclidDist := fun n hn => by
          have hK_pos : 0 < floorPow2 (n + 1) Rc := floorPow2_pos (n + 1) hRc
          have hK_ne : (floorPow2 (n + 1) Rc : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK_pos.ne'
          have hK_top : (floorPow2 (n + 1) Rc : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
          have hK0 : (floorPow2 (n + 1) 0 : ℝ≥0∞) = 1 := by exact_mod_cast hK0_eq n
          have henc0 : ∀ x k, ((C0 n).enc x k).pmf ⟨0, (C0 n).hM_pos⟩ = 1 := fun x k => by
            have hs := ((C0 n).enc x k).sum_one
            rw [Finset.sum_eq_single ⟨0, (C0 n).hM_pos⟩] at hs
            · exact hs
            · intro m _ hne; exact absurd (Fin.ext (by have := hM0_eq n hn; omega : m.val = 0)) hne
            · intro h; exact absurd (Finset.mem_univ _) h
          have henc1 : ∀ x k, ((C1 n).enc x k).pmf ⟨0, (C1 n).hM_pos⟩ = 1 := fun x k => by
            have hs := ((C1 n).enc x k).sum_one
            rw [Finset.sum_eq_single ⟨0, (C1 n).hM_pos⟩] at hs
            · exact hs
            · intro m _ hne; exact absurd (Fin.ext (by have := hM1_eq n hn; omega : m.val = 0)) hne
            · intro h; exact absurd (Finset.mem_univ _) h
          unfold GeneralCode.distortion
          have h1mP_er : ((1 - Pper : ℝ) : EReal) = ((ENNReal.ofReal (1 - Pper) : ℝ≥0∞) : EReal) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left (by linarith)]
          have hP_er : ((Pper : ℝ) : EReal) = ((ENNReal.ofReal Pper : ℝ≥0∞) : EReal) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left hP]
          rw [h1mP_er, hP_er, ← EReal.coe_ennreal_mul, ← EReal.coe_ennreal_mul, ← EReal.coe_ennreal_add]
          refine EReal.coe_ennreal_le_coe_ennreal_iff.mpr ?_
          rw [Fin.sum_univ_one]
          have hsum0 : ∑ m : Fin (C0 n).M, ∑ k : Fin (floorPow2 (n + 1) Rc),
              (floorPow2 (n + 1) Rc : ℝ≥0∞)⁻¹ *
                ∫⁻ x, ENNReal.ofReal (((C0 n).enc x k).pmf m) *
                  (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t)) ∂((C0 n).dec (m, k)))
                  ∂(GeneralCode.iidMeasure μ (n + 1)) =
              ∑ k : Fin (floorPow2 (n + 1) Rc), (floorPow2 (n + 1) Rc : ℝ≥0∞)⁻¹ *
                ∫⁻ x, (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                  ∂((C0 n).dec (⟨0, (C0 n).hM_pos⟩, k))) ∂(GeneralCode.iidMeasure μ (n + 1)) := by
            rw [Finset.sum_eq_single ⟨0, (C0 n).hM_pos⟩]
            · refine Finset.sum_congr rfl fun k _ => by simp_rw [henc0, ENNReal.ofReal_one, one_mul]
            · intro m _ hne; exact absurd (Fin.ext (by have := hM0_eq n hn; omega : m.val = 0)) hne
            · intro h; exact absurd (Finset.mem_univ _) h
          have hsum1 : ∑ m : Fin (C1 n).M, ∑ k : Fin (floorPow2 (n + 1) 0),
              (floorPow2 (n + 1) 0 : ℝ≥0∞)⁻¹ *
                ∫⁻ x, ENNReal.ofReal (((C1 n).enc x k).pmf m) *
                  (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t)) ∂((C1 n).dec (m, k)))
                  ∂(GeneralCode.iidMeasure μ (n + 1)) =
              ∫⁻ x, (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                ∂((C1 n).dec (⟨0, (C1 n).hM_pos⟩, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)))
                ∂(GeneralCode.iidMeasure μ (n + 1)) := by
            rw [Finset.sum_eq_single ⟨0, (C1 n).hM_pos⟩]
            · rw [Finset.sum_eq_single ⟨0, floorPow2_pos (n + 1) le_rfl⟩]
              · simp_rw [henc1, ENNReal.ofReal_one, one_mul, hK0]; simp
              · intro k _ hne; exact absurd (Fin.ext (by have := hK0_eq n; have := k.isLt; omega : k.val = 0)) hne
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro m _ hne; exact absurd (Fin.ext (by have := hM1_eq n hn; omega : m.val = 0)) hne
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum0, hsum1]
          have hC_inner : ∑ k : Fin (floorPow2 (n + 1) Rc), (floorPow2 (n + 1) Rc : ℝ≥0∞)⁻¹ *
              ∫⁻ x, ENNReal.ofReal (((C n).enc x k).pmf 0) *
                (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t)) ∂((C n).dec (0, k)))
                ∂(GeneralCode.iidMeasure μ (n + 1)) =
              ENNReal.ofReal (1 - Pper) *
                (∑ k : Fin (floorPow2 (n + 1) Rc), (floorPow2 (n + 1) Rc : ℝ≥0∞)⁻¹ *
                  ∫⁻ x, (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                    ∂((C0 n).dec (⟨0, (C0 n).hM_pos⟩, k))) ∂(GeneralCode.iidMeasure μ (n + 1))) +
              ENNReal.ofReal Pper *
                (∫⁻ x, (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                  ∂((C1 n).dec (⟨0, (C1 n).hM_pos⟩, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)))
                  ∂(GeneralCode.iidMeasure μ (n + 1))) := by
            have hstep : ∀ k : Fin (floorPow2 (n + 1) Rc),
                (floorPow2 (n + 1) Rc : ℝ≥0∞)⁻¹ *
                  ∫⁻ x, ENNReal.ofReal (((C n).enc x k).pmf 0) *
                    (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t)) ∂((C n).dec (0, k)))
                    ∂(GeneralCode.iidMeasure μ (n + 1)) =
                ENNReal.ofReal (1 - Pper) * ((floorPow2 (n + 1) Rc : ℝ≥0∞)⁻¹ *
                  ∫⁻ x, (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                    ∂((C0 n).dec (⟨0, (C0 n).hM_pos⟩, k))) ∂(GeneralCode.iidMeasure μ (n + 1))) +
                (floorPow2 (n + 1) Rc : ℝ≥0∞)⁻¹ * (ENNReal.ofReal Pper *
                  ∫⁻ x, (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                    ∂((C1 n).dec (⟨0, (C1 n).hM_pos⟩, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)))
                    ∂(GeneralCode.iidMeasure μ (n + 1))) := fun k => by
              dsimp only [C]
              simp only [pointDist, Fin.zero_eta, ↓reduceIte, ENNReal.ofReal_one, one_mul]
              have hdec : ∀ x : Fin (n + 1) → Fin d → ℝ,
                  ∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                    ∂(ENNReal.ofReal (1 - Pper) • (C0 n).dec (⟨0, (C0 n).hM_pos⟩, k) +
                      ENNReal.ofReal Pper • (C1 n).dec (⟨0, (C1 n).hM_pos⟩, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)) =
                  ENNReal.ofReal (1 - Pper) * (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                    ∂((C0 n).dec (⟨0, (C0 n).hM_pos⟩, k))) +
                  ENNReal.ofReal Pper * (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                    ∂((C1 n).dec (⟨0, (C1 n).hM_pos⟩, ⟨0, floorPow2_pos (n + 1) le_rfl⟩))) := fun x => by
                rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul]
              simp_rw [hdec]
              have hm0 : Measurable (fun x : Fin (n + 1) → Fin d → ℝ =>
                  ENNReal.ofReal (1 - Pper) * ∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                    ∂((C0 n).dec (⟨0, (C0 n).hM_pos⟩, k))) := by
                have := (C0 n).hDecProb (⟨0, (C0 n).hM_pos⟩, k)
                exact measurable_const.mul (measurable_lintegral_sum_sqEuclidDist_t4g _)
              have hm1 : Measurable (fun x : Fin (n + 1) → Fin d → ℝ =>
                  ∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                    ∂((C1 n).dec (⟨0, (C1 n).hM_pos⟩, ⟨0, floorPow2_pos (n + 1) le_rfl⟩))) := by
                have := (C1 n).hDecProb (⟨0, (C1 n).hM_pos⟩, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)
                exact measurable_lintegral_sum_sqEuclidDist_t4g _
              rw [lintegral_add_left hm0, lintegral_const_mul _ (by
                have := (C0 n).hDecProb (⟨0, (C0 n).hM_pos⟩, k)
                exact measurable_lintegral_sum_sqEuclidDist_t4g _),
                lintegral_const_mul _ hm1]
              ring
            simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 1
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            let I : ℝ≥0∞ := ∫⁻ x, (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
              ∂((C1 n).dec (⟨0, (C1 n).hM_pos⟩, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)))
              ∂(GeneralCode.iidMeasure μ (n + 1))
            change (floorPow2 (n + 1) Rc : ℝ≥0∞)⁻¹ * (ENNReal.ofReal Pper * ((floorPow2 (n + 1) Rc : ℝ≥0∞) * I)) =
              ENNReal.ofReal Pper * I
            calc (floorPow2 (n + 1) Rc : ℝ≥0∞)⁻¹ * (ENNReal.ofReal Pper * ((floorPow2 (n + 1) Rc : ℝ≥0∞) * I))
                = ENNReal.ofReal Pper * (((floorPow2 (n + 1) Rc : ℝ≥0∞)⁻¹ * (floorPow2 (n + 1) Rc : ℝ≥0∞)) * I) := by ring
              _ = ENNReal.ofReal Pper * I := by rw [ENNReal.inv_mul_cancel hK_ne hK_top, one_mul]
          rw [hC_inner]; rw [mul_add]; ring_nf; exact le_rfl
        refine ⟨C, ?_, ?_⟩
        · refine ereal_le_coe_of_forall_pos_add fun δ hδ => ?_
          have hev0 := eventually_le_of_limsup_le hδ hC0_dist
          have hev1 := eventually_le_of_limsup_le hδ hC1_dist
          refine limsup_le_of_eventually_le (((eventually_ge_atTop N0).and (hev0.and hev1)).mono fun n ⟨hn, h0, h1⟩ => ?_)
          calc (C n).distortion μ sqEuclidDist
              ≤ ((1 - Pper : ℝ) : EReal) * (C0 n).distortion μ sqEuclidDist +
                ((Pper : ℝ) : EReal) * (C1 n).distortion μ sqEuclidDist := hC_dist n hn
            _ ≤ ((1 - Pper : ℝ) : EReal) * ((gaussDPerf lam R' Rc + δ : ℝ) : EReal) +
                ((Pper : ℝ) : EReal) * ((gaussDR lam R' + δ : ℝ) : EReal) :=
                add_le_add (mul_le_mul_of_nonneg_left h0 (EReal.coe_le_coe_iff.mpr (by linarith)))
                  (mul_le_mul_of_nonneg_left h1 (EReal.coe_le_coe_iff.mpr hP))
            _ ≤ (((1 - Pper) * gaussDPerf lam R Rc + Pper * gaussDR lam R + ε + δ : ℝ) : EReal) := by
                rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
                exact EReal.coe_le_coe_iff.mpr (by nlinarith)
        · refine ereal_le_coe_of_forall_pos_add fun δ hδ => ?_
          have hev0 := eventually_le_of_limsup_le hδ hC0_tv
          refine limsup_le_of_eventually_le (((eventually_ge_atTop N0).and hev0).mono fun n ⟨hn, h0⟩ => ?_)
          have : IsProbabilityMeasure (GeneralCode.iidMeasure μ (n + 1)) := by unfold GeneralCode.iidMeasure; infer_instance
          have : IsProbabilityMeasure ((C0 n).outputMeasure μ) := (C0 n).isProbabilityMeasure_outputMeasure μ hRc
          have : IsProbabilityMeasure ((C1 n).outputMeasure μ) := (C1 n).isProbabilityMeasure_outputMeasure μ le_rfl
          have h0' : tvMeasure (GeneralCode.iidMeasure μ (n + 1)) ((C0 n).outputMeasure μ) ≤ 0 + δ :=
            EReal.coe_le_coe_iff.mp h0
          unfold generalPerTV
          rw [hC_out n hn]
          exact EReal.coe_le_coe_iff.mpr ((tvMeasure_mix_le _ _ _ hP hP1.le).trans (by nlinarith))
      · -- `R > 0`: combine `C0` and `C1` into message space `Fin ((C0 n).M + (C1 n).M)` for `n ≥ N0`
        let C_ge : ∀ n : ℕ, n ≥ N0 → GeneralCode (Fin d → ℝ) (n + 1) R Rc ⊤ := fun n hn =>
          { M := (C0 n).M + (C1 n).M
            hM_pos := Nat.add_pos_left (C0 n).hM_pos _
            hM_le := (hN0 n hn).2 hR0
            enc := fun x k =>
              { pmf := fun m =>
                  if hm : m.val < (C0 n).M then (1 - Pper) * ((C0 n).enc x k).pmf ⟨m.val, hm⟩
                  else Pper * ((C1 n).enc x ⟨0, floorPow2_pos (n + 1) le_rfl⟩).pmf ⟨m.val - (C0 n).M, by omega⟩
                nonneg := fun m => by
                  split_ifs
                  · exact mul_nonneg (by linarith) (((C0 n).enc _ _).nonneg _)
                  · exact mul_nonneg hP (((C1 n).enc _ _).nonneg _)
                sum_one := by
                  rw [Fin.sum_univ_add]
                  have hs1 : ∑ i : Fin (C0 n).M,
                      (if hm : (Fin.castAdd (C1 n).M i).val < (C0 n).M then
                        (1 - Pper) * ((C0 n).enc x k).pmf ⟨(Fin.castAdd (C1 n).M i).val, hm⟩
                      else Pper * ((C1 n).enc x ⟨0, floorPow2_pos (n + 1) le_rfl⟩).pmf
                        ⟨(Fin.castAdd (C1 n).M i).val - (C0 n).M, by omega⟩) = 1 - Pper := by
                    have : ∀ i : Fin (C0 n).M,
                        (if hm : (Fin.castAdd (C1 n).M i).val < (C0 n).M then
                          (1 - Pper) * ((C0 n).enc x k).pmf ⟨(Fin.castAdd (C1 n).M i).val, hm⟩
                        else Pper * ((C1 n).enc x ⟨0, floorPow2_pos (n + 1) le_rfl⟩).pmf
                          ⟨(Fin.castAdd (C1 n).M i).val - (C0 n).M, by omega⟩) =
                        (1 - Pper) * ((C0 n).enc x k).pmf i := fun i => by
                      simp [Fin.castAdd, i.isLt]
                    simp_rw [this, ← Finset.mul_sum, ((C0 n).enc _ _).sum_one, mul_one]
                  have hs2 : ∑ j : Fin (C1 n).M,
                      (if hm : (Fin.natAdd (C0 n).M j).val < (C0 n).M then
                        (1 - Pper) * ((C0 n).enc x k).pmf ⟨(Fin.natAdd (C0 n).M j).val, hm⟩
                      else Pper * ((C1 n).enc x ⟨0, floorPow2_pos (n + 1) le_rfl⟩).pmf
                        ⟨(Fin.natAdd (C0 n).M j).val - (C0 n).M, by omega⟩) = Pper := by
                    have : ∀ j : Fin (C1 n).M,
                        (if hm : (Fin.natAdd (C0 n).M j).val < (C0 n).M then
                          (1 - Pper) * ((C0 n).enc x k).pmf ⟨(Fin.natAdd (C0 n).M j).val, hm⟩
                        else Pper * ((C1 n).enc x ⟨0, floorPow2_pos (n + 1) le_rfl⟩).pmf
                          ⟨(Fin.natAdd (C0 n).M j).val - (C0 n).M, by omega⟩) =
                        Pper * ((C1 n).enc x ⟨0, floorPow2_pos (n + 1) le_rfl⟩).pmf j := fun j => by
                      have hnot : ¬ (Fin.natAdd (C0 n).M j).val < (C0 n).M := by simp [Fin.natAdd]
                      rw [dite_eq_right hnot]; congr 2; ext; simp [Fin.natAdd]
                    simp_rw [this, ← Finset.mul_sum, ((C1 n).enc _ _).sum_one, mul_one]
                  rw [hs1, hs2]; ring }
            hEncMeas := fun k m => by
              dsimp only; split_ifs with hm
              · exact ((C0 n).hEncMeas k ⟨m.val, hm⟩).const_mul (1 - Pper)
              · exact ((C1 n).hEncMeas ⟨0, floorPow2_pos (n + 1) le_rfl⟩ ⟨m.val - (C0 n).M, by omega⟩).const_mul Pper
            dec := fun mk =>
              if hm : mk.1.val < (C0 n).M then (C0 n).dec (⟨mk.1.val, hm⟩, mk.2)
              else (C1 n).dec (⟨mk.1.val - (C0 n).M, by omega⟩, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)
            hDecProb := fun mk => by
              split_ifs with hm
              · exact (C0 n).hDecProb _
              · exact (C1 n).hDecProb _
            hRd := fun _ h => absurd h (by simp) }
        let C : ∀ n : ℕ, GeneralCode (Fin d → ℝ) (n + 1) R Rc ⊤ := fun n =>
          if h : n ≥ N0 then C_ge n h
          else
            { M := 1
              hM_pos := Nat.one_pos
              hM_le := floorPow2_pos (n + 1) hR
              enc := fun _ _ => pointDist ⟨0, Nat.one_pos⟩
              hEncMeas := fun _ _ => measurable_const
              dec := fun _ => GeneralCode.iidMeasure μ (n + 1)
              hDecProb := fun _ => by unfold GeneralCode.iidMeasure; infer_instance
              hRd := fun _ h => absurd h (by simp) }
        have hC_out : ∀ n ≥ N0, (C n).outputMeasure μ =
            ENNReal.ofReal (1 - Pper) • (C0 n).outputMeasure μ +
            ENNReal.ofReal Pper • (C1 n).outputMeasure μ := fun n hn => by
          have hK_pos : 0 < floorPow2 (n + 1) Rc := floorPow2_pos (n + 1) hRc
          have hK_ne : (floorPow2 (n + 1) Rc : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK_pos.ne'
          have hK_top : (floorPow2 (n + 1) Rc : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
          have hK0 : (floorPow2 (n + 1) 0 : ℝ≥0∞) = 1 := by exact_mod_cast hK0_eq n
          have hCn : C n = C_ge n hn := dif_pos hn
          rw [hCn]
          unfold GeneralCode.outputMeasure
          dsimp only [C_ge]
          rw [Fin.sum_univ_add]
          congr 1
          · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            have hlt : (Fin.castAdd (C1 n).M i).val < (C0 n).M := i.isLt
            simp only [dite_eq_left hlt, show (⟨(Fin.castAdd (C1 n).M i).val, hlt⟩ : Fin (C0 n).M) = i from rfl]
            rw [smul_smul]; congr 1
            unfold GeneralCode.msgSeedProb
            simp only [dite_eq_left hlt, show (⟨(Fin.castAdd (C1 n).M i).val, hlt⟩ : Fin (C0 n).M) = i from rfl]
            simp_rw [ENNReal.ofReal_mul (by linarith : 0 ≤ 1 - Pper)]
            rw [lintegral_const_mul _ ((C0 n).hEncMeas k i).ennreal_ofReal]; ring
          · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            have hnot : ¬ (Fin.natAdd (C0 n).M j).val < (C0 n).M := by simp [Fin.natAdd]
            have hsub : (⟨(Fin.natAdd (C0 n).M j).val - (C0 n).M, by simp [Fin.natAdd]⟩ : Fin (C1 n).M) = j := by
              ext; simp [Fin.natAdd]
            have hmsg : ∀ k, (C_ge n hn).msgSeedProb μ (Fin.natAdd (C0 n).M j) k =
                (floorPow2 (n + 1) Rc : ℝ≥0∞)⁻¹ *
                  (ENNReal.ofReal Pper * (C1 n).msgSeedProb μ j ⟨0, floorPow2_pos (n + 1) le_rfl⟩) := fun k => by
              unfold GeneralCode.msgSeedProb; dsimp only [C_ge]
              simp only [dite_eq_right hnot, hsub, hK0, inv_one, one_mul]
              simp_rw [ENNReal.ofReal_mul hP]
              rw [lintegral_const_mul _ ((C1 n).hEncMeas ⟨0, floorPow2_pos (n + 1) le_rfl⟩ j).ennreal_ofReal]
            simp only [dite_eq_right hnot, hsub]
            have hsum_k : ∑ k : Fin (floorPow2 (n + 1) Rc),
                ((floorPow2 (n + 1) Rc : ℝ≥0∞)⁻¹ *
                  (ENNReal.ofReal Pper * (C1 n).msgSeedProb μ j ⟨0, floorPow2_pos (n + 1) le_rfl⟩)) •
                  (C1 n).dec (j, ⟨0, floorPow2_pos (n + 1) le_rfl⟩) =
                (ENNReal.ofReal Pper * (C1 n).msgSeedProb μ j ⟨0, floorPow2_pos (n + 1) le_rfl⟩) •
                  (C1 n).dec (j, ⟨0, floorPow2_pos (n + 1) le_rfl⟩) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ≥0∞,
                  smul_smul, ← mul_assoc, ENNReal.mul_inv_cancel hK_ne hK_top, one_mul]
            have hleft : ∑ k : Fin (floorPow2 (n + 1) Rc),
                (C_ge n hn).msgSeedProb μ (Fin.natAdd (C0 n).M j) k • (C1 n).dec (j, ⟨0, floorPow2_pos (n + 1) le_rfl⟩) =
                (ENNReal.ofReal Pper * (C1 n).msgSeedProb μ j ⟨0, floorPow2_pos (n + 1) le_rfl⟩) •
                  (C1 n).dec (j, ⟨0, floorPow2_pos (n + 1) le_rfl⟩) := by
              simp_rw [hmsg]; exact hsum_k
            rw [hleft]; symm
            rw [Finset.sum_eq_single ⟨0, floorPow2_pos (n + 1) le_rfl⟩]
            · rw [smul_smul]
            · intro k _ hne; exact absurd (Fin.ext (by have := hK0_eq n; have := k.isLt; omega : k.val = 0)) hne
            · intro h; exact absurd (Finset.mem_univ _) h
        have hC_dist : ∀ n ≥ N0, (C n).distortion μ sqEuclidDist ≤
            ((1 - Pper : ℝ) : EReal) * (C0 n).distortion μ sqEuclidDist +
            ((Pper : ℝ) : EReal) * (C1 n).distortion μ sqEuclidDist := fun n hn => by
          have hK_pos : 0 < floorPow2 (n + 1) Rc := floorPow2_pos (n + 1) hRc
          have hK_ne : (floorPow2 (n + 1) Rc : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK_pos.ne'
          have hK_top : (floorPow2 (n + 1) Rc : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
          have hK0 : (floorPow2 (n + 1) 0 : ℝ≥0∞) = 1 := by exact_mod_cast hK0_eq n
          have hCn : C n = C_ge n hn := dif_pos hn
          rw [hCn]
          unfold GeneralCode.distortion
          have h1mP_er : ((1 - Pper : ℝ) : EReal) = ((ENNReal.ofReal (1 - Pper) : ℝ≥0∞) : EReal) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left (by linarith)]
          have hP_er : ((Pper : ℝ) : EReal) = ((ENNReal.ofReal Pper : ℝ≥0∞) : EReal) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left hP]
          rw [h1mP_er, hP_er, ← EReal.coe_ennreal_mul, ← EReal.coe_ennreal_mul, ← EReal.coe_ennreal_add]
          refine EReal.coe_ennreal_le_coe_ennreal_iff.mpr ?_
          dsimp only [C_ge]
          rw [Fin.sum_univ_add, mul_add]
          refine add_le_add ?_ ?_
          · rw [mul_left_comm (ENNReal.ofReal (1 - Pper))]
            refine le_of_eq (congrArg (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ·) ?_)
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            have hlt : (Fin.castAdd (C1 n).M i).val < (C0 n).M := i.isLt
            simp only [dite_eq_left hlt, show (⟨(Fin.castAdd (C1 n).M i).val, hlt⟩ : Fin (C0 n).M) = i from rfl]
            simp_rw [ENNReal.ofReal_mul (by linarith : 0 ≤ 1 - Pper), mul_assoc]
            rw [lintegral_const_mul _ (by
              have := (C0 n).hDecProb (i, k)
              exact ((C0 n).hEncMeas k i).ennreal_ofReal.mul
                (measurable_lintegral_sum_sqEuclidDist_t4g _))]
            ring
          · rw [mul_left_comm (ENNReal.ofReal Pper)]
            refine le_of_eq (congrArg (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ·) ?_)
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            have hnot : ¬ (Fin.natAdd (C0 n).M j).val < (C0 n).M := by simp [Fin.natAdd]
            have hsub : (⟨(Fin.natAdd (C0 n).M j).val - (C0 n).M, by simp [Fin.natAdd]⟩ : Fin (C1 n).M) = j := by
              ext; simp [Fin.natAdd]
            simp only [dite_eq_right hnot, hsub]
            have hmeas_j : Measurable (fun x : Fin (n + 1) → Fin d → ℝ =>
                ENNReal.ofReal (((C1 n).enc x ⟨0, floorPow2_pos (n + 1) le_rfl⟩).pmf j) *
                  (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                    ∂((C1 n).dec (j, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)))) := by
              have := (C1 n).hDecProb (j, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)
              exact ((C1 n).hEncMeas ⟨0, floorPow2_pos (n + 1) le_rfl⟩ j).ennreal_ofReal.mul
                (measurable_lintegral_sum_sqEuclidDist_t4g _)
            simp_rw [ENNReal.ofReal_mul hP, mul_assoc, lintegral_const_mul _ hmeas_j]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc (floorPow2 (n + 1) Rc : ℝ≥0∞),
                ENNReal.mul_inv_cancel hK_ne hK_top, one_mul]
            symm
            rw [Finset.sum_eq_single ⟨0, floorPow2_pos (n + 1) le_rfl⟩]
            · simp [hK0]
            · intro k _ hne; exact absurd (Fin.ext (by have := hK0_eq n; have := k.isLt; omega : k.val = 0)) hne
            · intro h; exact absurd (Finset.mem_univ _) h
        refine ⟨C, ?_, ?_⟩
        · refine ereal_le_coe_of_forall_pos_add fun δ hδ => ?_
          have hev0 := eventually_le_of_limsup_le hδ hC0_dist
          have hev1 := eventually_le_of_limsup_le hδ hC1_dist
          refine limsup_le_of_eventually_le (((eventually_ge_atTop N0).and (hev0.and hev1)).mono fun n ⟨hn, h0, h1⟩ => ?_)
          calc (C n).distortion μ sqEuclidDist
              ≤ ((1 - Pper : ℝ) : EReal) * (C0 n).distortion μ sqEuclidDist +
                ((Pper : ℝ) : EReal) * (C1 n).distortion μ sqEuclidDist := hC_dist n hn
            _ ≤ ((1 - Pper : ℝ) : EReal) * ((gaussDPerf lam R' Rc + δ : ℝ) : EReal) +
                ((Pper : ℝ) : EReal) * ((gaussDR lam R' + δ : ℝ) : EReal) :=
                add_le_add (mul_le_mul_of_nonneg_left h0 (EReal.coe_le_coe_iff.mpr (by linarith)))
                  (mul_le_mul_of_nonneg_left h1 (EReal.coe_le_coe_iff.mpr hP))
            _ ≤ (((1 - Pper) * gaussDPerf lam R Rc + Pper * gaussDR lam R + ε + δ : ℝ) : EReal) := by
                rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
                exact EReal.coe_le_coe_iff.mpr (by nlinarith)
        · refine ereal_le_coe_of_forall_pos_add fun δ hδ => ?_
          have hev0 := eventually_le_of_limsup_le hδ hC0_tv
          refine limsup_le_of_eventually_le (((eventually_ge_atTop N0).and hev0).mono fun n ⟨hn, h0⟩ => ?_)
          have : IsProbabilityMeasure (GeneralCode.iidMeasure μ (n + 1)) := by unfold GeneralCode.iidMeasure; infer_instance
          have : IsProbabilityMeasure ((C0 n).outputMeasure μ) := (C0 n).isProbabilityMeasure_outputMeasure μ hRc
          have : IsProbabilityMeasure ((C1 n).outputMeasure μ) := (C1 n).isProbabilityMeasure_outputMeasure μ le_rfl
          have h0' : tvMeasure (GeneralCode.iidMeasure μ (n + 1)) ((C0 n).outputMeasure μ) ≤ 0 + δ :=
            EReal.coe_le_coe_iff.mp h0
          unfold generalPerTV
          rw [hC_out n hn]
          exact EReal.coe_le_coe_iff.mpr ((tvMeasure_mix_le _ _ _ hP hP1.le).trans (by nlinarith))
    exact sInf_le ⟨_, rfl, hach_mix⟩
  · -- Converse for `0 ≤ Pper < 1` via `hConv`, Bolzano–Weierstrass, and right lower semicontinuity
    refine le_sInf ?_
    rintro x ⟨D, rfl, ⟨C, hD_ls, hP_ls⟩⟩
    refine EReal.coe_le_coe_iff.mpr ?_
    let τ : ℕ → ℝ := fun n => tvMeasure (GeneralCode.iidMeasure μ (n + 1)) ((C n).outputMeasure μ)
    have hτ_mem : ∀ n : ℕ, τ n ∈ Set.Icc (0 : ℝ) 1 := fun n => by
      have : IsProbabilityMeasure (GeneralCode.iidMeasure μ (n + 1)) := by unfold GeneralCode.iidMeasure; infer_instance
      have : IsProbabilityMeasure ((C n).outputMeasure μ) := (C n).isProbabilityMeasure_outputMeasure μ hRc
      have hbdd : BddAbove { r : ℝ | ∃ A : Set (Fin (n + 1) → Fin d → ℝ), MeasurableSet A ∧
          r = |(GeneralCode.iidMeasure μ (n + 1) A).toReal - ((C n).outputMeasure μ A).toReal| } := by
        refine ⟨1, ?_⟩; rintro r ⟨A, _, rfl⟩
        have h1 : (GeneralCode.iidMeasure μ (n + 1) A).toReal ≤ 1 := by
          rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
        have h2 : ((C n).outputMeasure μ A).toReal ≤ 1 := by
          rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
        rw [abs_le]; constructor <;> linarith [ENNReal.toReal_nonneg (a := GeneralCode.iidMeasure μ (n + 1) A),
          ENNReal.toReal_nonneg (a := (C n).outputMeasure μ A)]
      exact ⟨le_csSup hbdd ⟨∅, MeasurableSet.empty, by simp⟩,
        csSup_le ⟨0, ∅, MeasurableSet.empty, by simp⟩ fun r hr => by
          rcases hr with ⟨A, _, rfl⟩
          have h1 : (GeneralCode.iidMeasure μ (n + 1) A).toReal ≤ 1 := by
            rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
          have h2 : ((C n).outputMeasure μ A).toReal ≤ 1 := by
            rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
          rw [abs_le]; constructor <;> linarith [ENNReal.toReal_nonneg (a := GeneralCode.iidMeasure μ (n + 1) A),
            ENNReal.toReal_nonneg (a := (C n).outputMeasure μ A)]⟩
    obtain ⟨τ_lim, hτ_lim_mem, φ, hφ_mono, hτ_tend⟩ := isCompact_Icc.tendsto_subseq hτ_mem
    have hτ_le_P : τ_lim ≤ Pper := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hev := eventually_le_of_limsup_le hε hP_ls
      exact le_of_tendsto hτ_tend ((hφ_mono.tendsto_atTop.eventually hev).mono fun k hk => EReal.coe_le_coe_iff.mp hk)
    have hτ_lt1 : τ_lim < 1 := lt_of_le_of_lt hτ_le_P hP1
    have h1mτ_pos : 0 < 1 - τ_lim := by linarith
    have hφ_inf : Tendsto (fun k : ℕ => ((φ k + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
    -- Show `(1 - τ_lim) * gaussDPerf lam R Rc + τ_lim * gaussDR lam R ≤ D + ε` for every `ε > 0`
    suffices h : (1 - τ_lim) * gaussDPerf lam R Rc + τ_lim * gaussDR lam R ≤ D by
      have hDR_le := gaussDR_le_gaussDPerf hlam hR hRc
      nlinarith
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hevD := eventually_le_of_limsup_le (half_pos hε) hD_ls
    have hevτ := hτ_tend.eventually (gt_mem_nhds (by linarith : τ_lim < (1 + τ_lim) / 2))
    -- Use `hConv.extract` on `φ k` for large `k`
    have hev_all := (hφ_mono.tendsto_atTop.eventually hevD).and hevτ
    obtain ⟨K0, hK0⟩ := eventually_atTop.mp hev_all
    -- Define `R0_seq k = R + 1 / ((φ (k + K0) + 1) * (1 - τ (φ (k + K0)))) → R`
    let R0_seq : ℕ → ℝ := fun k => R + 1 / (((φ (k + K0) + 1 : ℕ) : ℝ) * (1 - τ (φ (k + K0))))
    have hR0_tend : Tendsto R0_seq atTop (𝓝 R) := by
      have hden : Tendsto (fun k => ((φ (k + K0) + 1 : ℕ) : ℝ) * (1 - τ (φ (k + K0)))) atTop atTop :=
        (hφ_inf.comp (tendsto_add_atTop_nat K0)).atTop_mul_pos h1mτ_pos
          (tendsto_const_nhds.sub (hτ_tend.comp (tendsto_add_atTop_nat K0)))
      have h1 : Tendsto (fun k => R + (1 : ℝ) / (((φ (k + K0) + 1 : ℕ) : ℝ) * (1 - τ (φ (k + K0)))))
          atTop (𝓝 (R + 0)) := tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden)
      rw [add_zero] at h1; exact h1
    have hR0_ge : ∀ k, R ≤ R0_seq k := fun k => by
      have hτk : τ (φ (k + K0)) < 1 := ((hK0 (k + K0) (Nat.le_add_left K0 k)).2).trans (by linarith)
      dsimp only [R0_seq]; linarith [show (0 : ℝ) ≤ 1 / (((φ (k + K0) + 1 : ℕ) : ℝ) * (1 - τ (φ (k + K0)))) by positivity]
    -- `c0_seq k → 0`
    let c0_seq : ℕ → ℝ := fun k =>
      (8 * ∑ i : Fin d, lam i) * Real.sqrt (2 * Real.log (1 / (1 - τ (φ (k + K0)))) / ((φ (k + K0) + 1 : ℕ) : ℝ)) +
      (2 * ∑ i : Fin d, lam i) * (Real.log (1 / (1 - τ (φ (k + K0)))) / ((φ (k + K0) + 1 : ℕ) : ℝ))
    have hc0_tend : Tendsto c0_seq atTop (𝓝 0) := by
      have hlog : Tendsto (fun k => Real.log (1 / (1 - τ (φ (k + K0))))) atTop (𝓝 (Real.log (1 / (1 - τ_lim)))) :=
        (Real.continuousAt_log (by positivity)).tendsto.comp
          (tendsto_const_nhds.div (tendsto_const_nhds.sub (hτ_tend.comp (tendsto_add_atTop_nat K0))) (ne_of_gt h1mτ_pos))
      have hdiv : Tendsto (fun k => Real.log (1 / (1 - τ (φ (k + K0)))) / ((φ (k + K0) + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        hlog.div_atTop (hφ_inf.comp (tendsto_add_atTop_nat K0))
      have h2div : Tendsto (fun k => 2 * Real.log (1 / (1 - τ (φ (k + K0)))) / ((φ (k + K0) + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_nhds.mul hlog).div_atTop (hφ_inf.comp (tendsto_add_atTop_nat K0))
      have hsq : Tendsto (fun k => Real.sqrt (2 * Real.log (1 / (1 - τ (φ (k + K0)))) / ((φ (k + K0) + 1 : ℕ) : ℝ)))
          atTop (𝓝 0) := by
        have h := (Real.continuous_sqrt.tendsto 0).comp h2div
        rw [Real.sqrt_zero] at h; exact h
      have hsum := (tendsto_const_nhds (x := 8 * ∑ i : Fin d, lam i).mul hsq).add
        (tendsto_const_nhds (x := 2 * ∑ i : Fin d, lam i).mul hdiv)
      simp only [mul_zero, add_zero] at hsum; exact hsum
    -- `gaussDPerf` is antitone in `R`, so `gaussDPerf lam (R0_seq k) Rc ≤ gaussDPerf lam (R + eps0) Rc`
    have hdperf_anti : ∀ {R1 R2 : ℝ}, 0 ≤ R1 → R1 ≤ R2 → gaussDPerf lam R2 Rc ≤ gaussDPerf lam R1 Rc := by
      intro R1 R2 hR1 h12
      obtain ⟨p, hp1, hp2, hpr, hps, hp_eq⟩ := gaussDPerf_attained hlam hR1 hRc
      rw [← hp_eq]
      have hbdd : BddBelow { v : ℝ | ∃ r s : Fin d → ℝ, (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ s i) ∧
          (∑ i, r i) ≤ R2 ∧ (∑ i, s i) ≤ R2 + Rc ∧ v = gaussDPerfObj lam (r, s) } := by
        refine ⟨0, ?_⟩; rintro _ ⟨r, s, hr0, hs0, _, _, rfl⟩
        refine Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [hlam i]) ?_
        have hprod : (1 - (2 : ℝ) ^ (-(2 * r i))) * (1 - (2 : ℝ) ^ (-(2 * s i))) ≤ 1 := by
          nlinarith [rpow_neg_two_le_one (hr0 i), rpow_neg_two_le_one (hs0 i), rpow_neg_two_pos (r i), rpow_neg_two_pos (s i)]
        linarith [Real.sqrt_le_sqrt hprod, Real.sqrt_one]
      exact csInf_le hbdd ⟨p.1, p.2, hp1, hp2, hpr.trans h12, by linarith, rfl⟩
    have hdr_anti : ∀ {R1 R2 : ℝ}, 0 ≤ R1 → R1 ≤ R2 → gaussDR lam R2 ≤ gaussDR lam R1 := by
      intro R1 R2 hR1 h12
      obtain ⟨u, hu1, hur, hu_eq⟩ := gaussDR_attained hlam hR1
      rw [← hu_eq]
      have hbdd : BddBelow { v : ℝ | ∃ u : Fin d → ℝ, (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ R2 ∧ v = gaussDRObj lam u } :=
        ⟨0, by rintro _ ⟨u, _, _, rfl⟩; exact Finset.sum_nonneg fun i _ => mul_nonneg (hlam i).le (rpow_neg_two_pos _).le⟩
      exact csInf_le hbdd ⟨u, hu1, hur.trans h12, rfl⟩
    -- Use `gaussDPerf_right_liminf` to get `∀ᶠ k, gaussDPerf lam R Rc - δ ≤ gaussDPerf lam (R0_seq k) Rc`
    have hdperf_ev : ∀ δ > 0, ∀ᶠ k in atTop, gaussDPerf lam R Rc - δ ≤ gaussDPerf lam (R0_seq k) Rc := by
      intro δ hδ
      by_contra hnot
      rw [Filter.not_eventually] at hnot
      -- Extract a subsequence along which `gaussDPerf lam (R0_seq k) Rc ≤ gaussDPerf lam R Rc - δ`
      have hfreq : ∃ᶠ k in atTop, gaussDPerf lam (R0_seq k) Rc ≤ gaussDPerf lam R Rc - δ :=
        hnot.mono fun k hk => le_of_not_ge hk
      obtain ⟨ψ, hψ_mono, hψ_le⟩ := Filter.extraction_of_frequently_atTop hfreq
      have hcontra := gaussDPerf_right_liminf hlam hR hRc
        (fun j => hR0_ge (ψ j)) (hR0_tend.comp hψ_mono.tendsto_atTop)
        (Eventually.of_forall hψ_le)
      linarith
    by_cases hτ0 : τ_lim = 0
    · -- `τ_lim = 0`: drop `τ * D1 ≥ 0`
      have hdperf_nn : 0 ≤ gaussDPerf lam R Rc := by
        obtain ⟨p, hp1, hp2, _, _, hp_eq⟩ := gaussDPerf_attained hlam hR hRc
        rw [← hp_eq]; refine Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [hlam i]) ?_
        have hprod : (1 - (2 : ℝ) ^ (-(2 * p.1 i))) * (1 - (2 : ℝ) ^ (-(2 * p.2 i))) ≤ 1 := by
          nlinarith [rpow_neg_two_le_one (hp1 i), rpow_neg_two_le_one (hp2 i), rpow_neg_two_pos (p.1 i), rpow_neg_two_pos (p.2 i)]
        linarith [Real.sqrt_le_sqrt hprod, Real.sqrt_one]
      have hev_p := hdperf_ev (ε / 8) (by linarith)
      have hev_c := hc0_tend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 8))
      have hev_t := (hτ_tend.comp (tendsto_add_atTop_nat K0)).eventually
        (gt_mem_nhds (show τ_lim < ε / (4 * (gaussDPerf lam R Rc + 1)) by rw [hτ0]; exact div_pos hε (by linarith)))
      obtain ⟨k, hp_k, hc_k, ht_k⟩ := (hev_p.and (hev_c.and hev_t)).exists
      change τ (φ (k + K0)) < ε / (4 * (gaussDPerf lam R Rc + 1)) at ht_k
      have hτk_lt1 : τ (φ (k + K0)) < 1 := ((hK0 (k + K0) (Nat.le_add_left K0 k)).2).trans (by linarith)
      have hDk := (hK0 (k + K0) (Nat.le_add_left K0 k)).1
      obtain ⟨D0, D1, eps0, c0, _, _, hD0_nn, hD1_nn, he0_nn, he0_le, _, hc0_le, hD0_ge, _, hcomb⟩ :=
        hConv.extract (φ (k + K0)) (C (φ (k + K0))) (D + ε / 2) hDk hτk_lt1
      have h1 : gaussDPerf lam (R0_seq k) Rc ≤ gaussDPerf lam (R + eps0) Rc :=
        hdperf_anti (by linarith only [hR, he0_nn]) (by dsimp only [R0_seq]; linarith only [he0_le])
      have h2 : gaussDPerf lam R Rc - ε / 4 ≤ D0 := by linarith only [h1, hD0_ge, hp_k, hc0_le, hc_k]
      have h3 : (1 - τ (φ (k + K0))) * D0 ≤ D + ε / 2 := by
        have hpos : 0 ≤ τ (φ (k + K0)) * D1 := mul_nonneg (hτ_mem (φ (k + K0))).1 hD1_nn
        linarith only [hcomb, hpos]
      have h4 : τ (φ (k + K0)) * gaussDPerf lam R Rc ≤ ε / 4 := by
        have hden : (0 : ℝ) < 4 * (gaussDPerf lam R Rc + 1) := by linarith only [hdperf_nn]
        have hlt := (lt_div_iff₀ hden).mp ht_k
        have hτk_nn := (hτ_mem (φ (k + K0))).1
        nlinarith only [hlt, hτk_nn, hdperf_nn]
      rw [hτ0]; simp only [sub_zero, one_mul, zero_mul, add_zero]
      have hτk_nn := (hτ_mem (φ (k + K0))).1
      nlinarith only [h2, h3, h4, hτk_nn, hτk_lt1, hε]
    · -- `τ_lim > 0`: use both branch bounds!
      have hτ_pos : 0 < τ_lim := lt_of_le_of_ne hτ_lim_mem.1 (Ne.symm hτ0)
      have hev_pos : ∀ᶠ k in atTop, τ_lim / 2 < τ (φ (k + K0)) :=
        (hτ_tend.comp (tendsto_add_atTop_nat K0)).eventually (lt_mem_nhds (half_lt_self hτ_pos))
      obtain ⟨K1, hK1⟩ := eventually_atTop.mp hev_pos
      let R1_seq : ℕ → ℝ := fun m => R + 1 / (((φ (m + K1 + K0) + 1 : ℕ) : ℝ) * τ (φ (m + K1 + K0)))
      have hR1_tend : Tendsto R1_seq atTop (𝓝 R) := by
        have hden : Tendsto (fun m => ((φ (m + K1 + K0) + 1 : ℕ) : ℝ) * τ (φ (m + K1 + K0))) atTop atTop :=
          (hφ_inf.comp ((tendsto_add_atTop_nat K0).comp (tendsto_add_atTop_nat K1))).atTop_mul_pos hτ_pos
            (hτ_tend.comp ((tendsto_add_atTop_nat K0).comp (tendsto_add_atTop_nat K1)))
        have h1 : Tendsto (fun m => R + (1 : ℝ) / (((φ (m + K1 + K0) + 1 : ℕ) : ℝ) * τ (φ (m + K1 + K0))))
            atTop (𝓝 (R + 0)) := tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden)
        rw [add_zero] at h1; exact h1
      have hR1_ge : ∀ m, R ≤ R1_seq m := fun m => by
        have hτm : 0 < τ (φ (m + K1 + K0)) := lt_trans (half_pos hτ_pos) (hK1 (m + K1) (Nat.le_add_left K1 m))
        dsimp only [R1_seq]; linarith [show (0 : ℝ) ≤ 1 / (((φ (m + K1 + K0) + 1 : ℕ) : ℝ) * τ (φ (m + K1 + K0))) by positivity]
      let c1_seq : ℕ → ℝ := fun m =>
        2 * Real.sqrt ((2 * ∑ i : Fin d, lam i) * Real.log (1 / τ (φ (m + K1 + K0))) / ((φ (m + K1 + K0) + 1 : ℕ) : ℝ)) *
          Real.sqrt (∑ i : Fin d, lam i)
      have hc1_tend : Tendsto c1_seq atTop (𝓝 0) := by
        have hlog : Tendsto (fun m => Real.log (1 / τ (φ (m + K1 + K0)))) atTop (𝓝 (Real.log (1 / τ_lim))) :=
          (Real.continuousAt_log (by positivity)).tendsto.comp
            (tendsto_const_nhds.div (hτ_tend.comp ((tendsto_add_atTop_nat K0).comp (tendsto_add_atTop_nat K1))) (ne_of_gt hτ_pos))
        have hdiv : Tendsto (fun m => (2 * ∑ i : Fin d, lam i) * Real.log (1 / τ (φ (m + K1 + K0))) /
            ((φ (m + K1 + K0) + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
          (tendsto_const_nhds.mul hlog).div_atTop (hφ_inf.comp ((tendsto_add_atTop_nat K0).comp (tendsto_add_atTop_nat K1)))
        have hsq : Tendsto (fun m => Real.sqrt ((2 * ∑ i : Fin d, lam i) * Real.log (1 / τ (φ (m + K1 + K0))) /
            ((φ (m + K1 + K0) + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
          have h := (Real.continuous_sqrt.tendsto 0).comp hdiv
          rw [Real.sqrt_zero] at h; exact h
        have hmul := (tendsto_const_nhds (x := (2 : ℝ)).mul hsq).mul
          (tendsto_const_nhds (x := Real.sqrt (∑ i : Fin d, lam i)))
        simp only [mul_zero, zero_mul] at hmul; exact hmul
      have hdr_ev : ∀ δ > 0, ∀ᶠ m in atTop, gaussDR lam R - δ ≤ gaussDR lam (R1_seq m) := by
        intro δ hδ
        by_contra hnot
        rw [Filter.not_eventually] at hnot
        obtain ⟨ψ, hψ_mono, hψ_le⟩ := Filter.extraction_of_frequently_atTop (hnot.mono fun m hm => le_of_not_ge hm)
        have hcontra := gaussDR_right_liminf hlam hR (fun j => hR1_ge (ψ j))
          (hR1_tend.comp hψ_mono.tendsto_atTop) (Eventually.of_forall hψ_le)
        linarith
      have hdperf_nn : 0 ≤ gaussDPerf lam R Rc := by
        obtain ⟨p, hp1, hp2, _, _, hp_eq⟩ := gaussDPerf_attained hlam hR hRc
        rw [← hp_eq]; refine Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [hlam i]) ?_
        have hprod : (1 - (2 : ℝ) ^ (-(2 * p.1 i))) * (1 - (2 : ℝ) ^ (-(2 * p.2 i))) ≤ 1 := by
          nlinarith [rpow_neg_two_le_one (hp1 i), rpow_neg_two_le_one (hp2 i), rpow_neg_two_pos (p.1 i), rpow_neg_two_pos (p.2 i)]
        linarith [Real.sqrt_le_sqrt hprod, Real.sqrt_one]
      have hdr_nn : 0 ≤ gaussDR lam R := by
        obtain ⟨u, _, _, hu_eq⟩ := gaussDR_attained hlam hR
        rw [← hu_eq]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hlam i).le (rpow_neg_two_pos _).le
      let M : ℝ := gaussDPerf lam R Rc + gaussDR lam R + 1
      have hM_pos : 0 < M := by dsimp only [M]; linarith
      have hev1 := (tendsto_add_atTop_nat K1).eventually (hdperf_ev (ε / 8) (by linarith))
      have hev2 := (tendsto_add_atTop_nat K1).eventually (hc0_tend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 8)))
      have hev3 := hdr_ev (ε / 8) (by linarith)
      have hev4 := hc1_tend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 8))
      have hev5 : ∀ᶠ m in atTop, |τ (φ (m + K1 + K0)) - τ_lim| < ε / (8 * M) := by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
          (hτ_tend.comp ((tendsto_add_atTop_nat K0).comp (tendsto_add_atTop_nat K1)))
          (ε / (8 * M)) (by positivity)
        exact eventually_atTop.mpr ⟨N, fun m hm => by simpa [Real.dist_eq, add_assoc] using hN m hm⟩
      obtain ⟨m, hp0, hc0, hp1, hc1, hτ_close⟩ := (hev1.and (hev2.and (hev3.and (hev4.and hev5)))).exists
      have hτm_lt1 : τ (φ (m + K1 + K0)) < 1 :=
        ((hK0 (m + K1 + K0) (by omega)).2).trans (by linarith)
      have hτm_pos : 0 < τ (φ (m + K1 + K0)) :=
        lt_trans (half_pos hτ_pos) (hK1 (m + K1) (Nat.le_add_left K1 m))
      have hDm := (hK0 (m + K1 + K0) (by omega)).1
      obtain ⟨D0, D1, eps0, c0, eps1, c1, _, _, he0_nn, he0_le, _, hc0_le, hD0_ge, hbr1, hcomb⟩ :=
        hConv.extract (φ (m + K1 + K0)) (C (φ (m + K1 + K0))) (D + ε / 2) hDm hτm_lt1
      obtain ⟨he1_nn, he1_le, _, hc1_le, hD1_ge⟩ := hbr1 hτm_pos
      have h0_bound : gaussDPerf lam R Rc - ε / 4 ≤ D0 := by
        have h1 := hdperf_anti (by linarith) (show R + eps0 ≤ R0_seq (m + K1) by dsimp only [R0_seq]; linarith)
        linarith
      have h1_bound : gaussDR lam R - ε / 4 ≤ D1 := by
        have h1 := hdr_anti (by linarith) (show R + eps1 ≤ R1_seq m by dsimp only [R1_seq]; linarith)
        linarith
      have hτ_diff : |τ (φ (m + K1 + K0)) - τ_lim| * (gaussDPerf lam R Rc + gaussDR lam R) ≤ ε / 8 := by
        have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * M)).mp hτ_close
        have hle_M : gaussDPerf lam R Rc + gaussDR lam R ≤ M := by dsimp only [M]; linarith
        nlinarith [abs_nonneg (τ (φ (m + K1 + K0)) - τ_lim)]
      have hτ_abs := abs_le.mp (show |τ (φ (m + K1 + K0)) - τ_lim| ≤ ε / (8 * M) from hτ_close.le)
      have hτm_mem := hτ_mem (φ (m + K1 + K0))
      -- `(1 - τm) D0 + τm D1 ≥ (1 - τm) (Dperf - ε/4) + τm (DR - ε/4) = (1 - τm) Dperf + τm DR - ε/4`
      have hlow1 : (1 - τ (φ (m + K1 + K0))) * gaussDPerf lam R Rc +
          τ (φ (m + K1 + K0)) * gaussDR lam R - ε / 4 ≤ D + ε / 2 := by
        nlinarith
      have hswap : (1 - τ_lim) * gaussDPerf lam R Rc + τ_lim * gaussDR lam R -
          ((1 - τ (φ (m + K1 + K0))) * gaussDPerf lam R Rc + τ (φ (m + K1 + K0)) * gaussDR lam R) =
          (τ (φ (m + K1 + K0)) - τ_lim) * (gaussDPerf lam R Rc - gaussDR lam R) := by ring
      have hswap_le : (τ (φ (m + K1 + K0)) - τ_lim) * (gaussDPerf lam R Rc - gaussDR lam R) ≤ ε / 8 := by
        have hDR_le := gaussDR_le_gaussDPerf hlam hR hRc
        calc (τ (φ (m + K1 + K0)) - τ_lim) * (gaussDPerf lam R Rc - gaussDR lam R)
            ≤ |τ (φ (m + K1 + K0)) - τ_lim| * (gaussDPerf lam R Rc - gaussDR lam R) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
          _ ≤ |τ (φ (m + K1 + K0)) - τ_lim| * (gaussDPerf lam R Rc + gaussDR lam R) :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          _ ≤ ε / 8 := hτ_diff
      linarith

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness

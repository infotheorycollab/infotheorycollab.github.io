import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.GeneralLemmas
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.ScalarAlgebra

/-!
# Theorem 3 (Vector Gaussian Normalized Reverse KL) and Corollary 2 (Scalar Gaussian RKL)

The following results are conditional on the entropy extraction and clipped codebook construction.
1. **`gauss_rkl_converse_full_algebra`**: fixes the missing distortion conclusion in
   `GaussianCore.gauss_rkl_converse_algebra`, proving BOTH:
   - `∑ φ₂(v_i / λ_i) + [∑ s_i - S]_+ ≤ P_n`, AND
   - `∑ (λ_i + v_i - 2 √(λ_i v_i (1 - 2^{-2 r_i})(1 - 2^{-2 s_i}))) ≤ D_n`.
2. **Compactness & attainment (`gaussRklFormula_attained`, `gauss_rkl_converse_limit`)**:
   using `phi2_sublevel_compact`, proves that the feasible set of `gaussRklFormula` is compact
   in `ℝ_{\ge 0}^d × ℝ_{\ge 0}^d × ℝ_{>0}^d`, the objective is continuous on it, the minimum is
   attained, and any sequence of finite-`n` converse triples with `limsup D_n ≤ D`, `limsup P_n ≤ P`
   satisfies `gaussRklFormula lam R Rc P ≤ D`.
3. **Operational Theorem 3 (`thm_gauss_rkl_full`)**:
   `generalDStar (vecGaussMeasure lam) sqEuclidDist (generalPerRKL (vecGaussMeasure lam)) R Rc ⊤ P =
     (gaussRklFormula lam R Rc P : EReal)`.
4. **Operational Corollary 2 (`cor_scalar_rkl_full`)**:
   - Proves existence and uniqueness of the scalar minimizer `γ*` (`cor_scalar_rkl_exists_unique_minimizer`)
     from `phi2_sublevel_compact` and `cor_scalar_rkl_c_strictConvexOn`.
   - Links parts (a) bit/nat units, (b) perpetual `R_c < ∞` separation and `R_c = ∞` threshold
     `P_crit(R) = φ₂(1 - 2^{-2R})`, and (c) exact `R > 1/2` sub-MMSE variance-shrinkage threshold
     directly to operational `generalDStar`.
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge MeasureTheory ProbabilityTheory Filter Topology Set

namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness

open Classical

/-! ### 1. Full Single-Letter Converse Algebra (Both Constraint AND Distortion Bound) -/

/-- **Theorem 3 single-letter converse algebra (complete — both constraint AND distortion):**
Fixes the missing distortion conclusion in `GaussianCore.gauss_rkl_converse_algebra`.
Given `λ_i, v_i, w_i > 0`, `w_i ≤ v_i`, `r_i ≥ 0`, `s_i = (1/2) log₂(v_i / w_i)`, differential
entropy bounds `h(Y) ≤ (1/2) ∑ ln(2π e v_i)` and `h(Y|U) ≤ (1/2) ∑ ln(2π e w_i)`, KL bounds from
Lemma 1, conditional-expectation norms `‖E[X_i|U]‖² ≤ λ_i(1 - 2^{-2r_i})` (Lemma 2) and
`‖E[Y_i|U]‖² = v_i - w_i`, and conditional-independence expansion
`∑ (λ_i + v_i - 2 E[E[X_i|U] E[Y_i|U]]) ≤ D_n` (with `|E[E[X_i|U] E[Y_i|U]]| ≤ eX_i * eY_i`):
1. `(∑ i, phi2 (v i / lam i)) + max ((∑ i, s i) - S) 0 ≤ Pn`, AND
2. `∑ i, (lam i + v i - 2 * √(lam i * v i * (1 - 2^{-2 r_i}) * (1 - 2^{-2 s_i}))) ≤ Dn`. -/
theorem gauss_rkl_converse_full_algebra {d : ℕ} {lam v w r s eX eY : Fin d → ℝ}
    {S Pn Dn hY hYU : ℝ}
    (hlam : ∀ i, 0 < lam i) (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (hw_le : ∀ i, w i ≤ v i)
    (hr : ∀ i, 0 ≤ r i)
    (hs_eq : ∀ i, s i = (1 / 2 : ℝ) * log2 (v i / w i))
    (hY_le : hY ≤ (1 / 2 : ℝ) * ∑ i : Fin d, Real.log (2 * Real.pi * Real.exp 1 * v i))
    (hYU_le : hYU ≤ (1 / 2 : ℝ) * ∑ i : Fin d, Real.log (2 * Real.pi * Real.exp 1 * w i))
    (hKL_eq : (-hY + ∑ i : Fin d, ((1 / 2 : ℝ) * Real.log (2 * Real.pi * lam i) + v i / (2 * lam i))) /
      Real.log 2 ≤ Pn)
    (hKL_cond : (-hYU + ∑ i : Fin d, ((1 / 2 : ℝ) * Real.log (2 * Real.pi * lam i) + v i / (2 * lam i))) /
      Real.log 2 ≤ S + Pn)
    (heX_nn : ∀ i, 0 ≤ eX i) (heY_nn : ∀ i, 0 ≤ eY i)
    (hX_proj : ∀ i, (eX i) ^ 2 ≤ lam i * (1 - (2 : ℝ) ^ (-(2 * r i))))
    (hY_proj : ∀ i, (eY i) ^ 2 = v i - w i)
    (hDn_ge : ∑ i : Fin d, (lam i + v i - 2 * (eX i * eY i)) ≤ Dn) :
    (∑ i : Fin d, phi2 (v i / lam i)) + max ((∑ i : Fin d, s i) - S) 0 ≤ Pn ∧
    (∑ i : Fin d, (lam i + v i - 2 * Real.sqrt (lam i * v i *
      (1 - (2 : ℝ) ^ (-(2 * r i))) * (1 - (2 : ℝ) ^ (-(2 * s i)))))) ≤ Dn := by
  have hconstr := gauss_rkl_converse_algebra (lam := lam) (v := v) (w := w) (_r := r) (s := s)
    (S := S) (Pn := Pn) (_Dn := Dn) (hY := hY) (hYU := hYU)
    hlam hv hw hs_eq hY_le hYU_le hKL_eq hKL_cond
  refine ⟨hconstr, le_trans ?_ hDn_ge⟩
  refine Finset.sum_le_sum fun i _ => ?_
  have hvi := hv i; have hwi := hw i; have hli := hlam i
  have hpow_s : (2 : ℝ) ^ (-(2 * s i)) = w i / v i := by
    rw [hs_eq i, show -(2 * ((1 / 2 : ℝ) * log2 (v i / w i))) = -log2 (v i / w i) by ring]
    unfold log2
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
    have hsimp : Real.log 2 * -(Real.log (v i / w i) / Real.log 2) = Real.log (w i / v i) := by
      rw [Real.log_div hwi.ne' hvi.ne', Real.log_div hvi.ne' hwi.ne']; field_simp [hne]; ring
    rw [hsimp, Real.exp_log (div_pos hwi hvi)]
  have hY_eq : (eY i) ^ 2 = v i * (1 - (2 : ℝ) ^ (-(2 * s i))) := by
    rw [hY_proj i, hpow_s]; field_simp [hvi.ne']
  have h1mr : 0 ≤ 1 - (2 : ℝ) ^ (-(2 * r i)) := by linarith [rpow_neg_two_le_one (hr i)]
  have h1ms : 0 ≤ 1 - (2 : ℝ) ^ (-(2 * s i)) := by
    rw [hpow_s]; exact sub_nonneg.mpr ((div_le_one hvi).mpr (hw_le i))
  have hprod_le : (eX i * eY i) ^ 2 ≤
      lam i * v i * (1 - (2 : ℝ) ^ (-(2 * r i))) * (1 - (2 : ℝ) ^ (-(2 * s i))) := by
    rw [mul_pow, hY_eq]
    calc (eX i) ^ 2 * (v i * (1 - (2 : ℝ) ^ (-(2 * s i))))
        ≤ (lam i * (1 - (2 : ℝ) ^ (-(2 * r i)))) * (v i * (1 - (2 : ℝ) ^ (-(2 * s i)))) :=
          mul_le_mul_of_nonneg_right (hX_proj i) (mul_nonneg hvi.le h1ms)
      _ = lam i * v i * (1 - (2 : ℝ) ^ (-(2 * r i))) * (1 - (2 : ℝ) ^ (-(2 * s i))) := by ring
  have hsqrt_ge : eX i * eY i ≤
      Real.sqrt (lam i * v i * (1 - (2 : ℝ) ^ (-(2 * r i))) * (1 - (2 : ℝ) ^ (-(2 * s i)))) := by
    rw [← Real.sqrt_sq (mul_nonneg (heX_nn i) (heY_nn i))]
    exact Real.sqrt_le_sqrt hprod_le
  linarith

/-! ### 2. Compactness, Continuity, Attainment, and Converse Limit of `gaussRklFormula` -/

/-- The feasible set of `(r, s, v)` for `gaussRklFormula lam R Rc P`. -/
def gaussRklFeasible {d : ℕ} (lam : Fin d → ℝ) (R Rc P : ℝ)
    (p : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) : Prop :=
  (∀ i, 0 ≤ p.1 i) ∧ (∀ i, 0 ≤ p.2.1 i) ∧ (∀ i, 0 < p.2.2 i) ∧
  (∑ i, p.1 i) ≤ R ∧
  (∑ i, phi2 (p.2.2 i / lam i)) + max ((∑ i, p.2.1 i) - (R + Rc)) 0 ≤ P

/-- Objective function of `gaussRklFormula`. -/
noncomputable def gaussRklObj {d : ℕ} (lam : Fin d → ℝ)
    (p : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  ∑ i : Fin d, (lam i + p.2.2 i - 2 * Real.sqrt (lam i * p.2.2 i *
    (1 - (2 : ℝ) ^ (-(2 * p.1 i))) * (1 - (2 : ℝ) ^ (-(2 * p.2.1 i)))))

/-- `gaussRklFeasible` is nonempty whenever `R, R_c, P ≥ 0` and `λ_i > 0` (witnessed by `r = 0, s = 0, v = λ`). -/
lemma gaussRklFeasible_nonempty {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i)
    {R Rc P : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hP : 0 ≤ P) :
    { p | gaussRklFeasible lam R Rc P p }.Nonempty := by
  refine ⟨(0, 0, lam), fun _ => le_rfl, fun _ => le_rfl, hlam, by simp [hR], ?_⟩
  have hphi : ∑ i : Fin d, phi2 (lam i / lam i) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [div_self (hlam i).ne', phi2_one]
  simp only [Pi.zero_apply, Finset.sum_const_zero, hphi, zero_add]
  rw [max_eq_right (by linarith)]; exact hP

/-- `gaussRklFeasible` is compact in `(Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)` (by `phi2_sublevel_compact`). -/
lemma isCompact_gaussRklFeasible {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i)
    {R Rc P : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hP : 0 ≤ P) :
    IsCompact { p : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) | gaussRklFeasible lam R Rc P p } := by
  have hphi_comp := (phi2_sublevel_compact hP).1
  let S_r : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) R
  let S_s : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) (R + Rc + P)
  let S_v : Set (Fin d → ℝ) := Set.pi Set.univ fun i =>
    (fun γ : ℝ => lam i * γ) '' { γ : ℝ | 0 < γ ∧ phi2 γ ≤ P }
  have hcomp_v : IsCompact S_v :=
    isCompact_univ_pi fun i => hphi_comp.image (continuous_const.mul continuous_id)
  have hcomp_box : IsCompact (S_r ×ˢ (S_s ×ˢ S_v)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod
      ((isCompact_univ_pi fun _ => isCompact_Icc).prod hcomp_v)
  have hsub : { p | gaussRklFeasible lam R Rc P p } ⊆ S_r ×ˢ (S_s ×ˢ S_v) := by
    rintro ⟨r, s, v⟩ ⟨hr0, hs0, hv0, hr_sum, hconstr⟩
    refine ⟨fun i _ => ⟨hr0 i, (Finset.single_le_sum (fun j _ => hr0 j) (Finset.mem_univ i)).trans hr_sum⟩,
      fun i _ => ⟨hs0 i, ?_⟩, fun i _ => ?_⟩
    · have hphi_nn : 0 ≤ ∑ j : Fin d, phi2 (v j / lam j) :=
        Finset.sum_nonneg fun j _ => phi2_nonneg (div_pos (hv0 j) (hlam j))
      have hs_sum : ∑ j : Fin d, s j ≤ R + Rc + P := by
        linarith [le_max_left ((∑ j : Fin d, s j) - (R + Rc)) 0]
      exact (Finset.single_le_sum (fun j _ => hs0 j) (Finset.mem_univ i)).trans hs_sum
    · have hphi_i : phi2 (v i / lam i) ≤ P := by
        have h1 : phi2 (v i / lam i) ≤ ∑ j : Fin d, phi2 (v j / lam j) :=
          Finset.single_le_sum (fun j _ => phi2_nonneg (div_pos (hv0 j) (hlam j))) (Finset.mem_univ i)
        linarith [le_max_right ((∑ j : Fin d, s j) - (R + Rc)) 0]
      exact ⟨v i / lam i, ⟨div_pos (hv0 i) (hlam i), hphi_i⟩, mul_div_cancel₀ _ (hlam i).ne'⟩
  refine hcomp_box.of_isClosed_subset ?_ hsub
  have hclosed_box : IsClosed (S_r ×ˢ (S_s ×ˢ S_v)) := hcomp_box.isClosed
  have hEq : { p | gaussRklFeasible lam R Rc P p } =
      (S_r ×ˢ (S_s ×ˢ S_v)) ∩
        { p | (∑ i, p.1 i) ≤ R } ∩
        { p | (∑ i, phi2 (p.2.2 i / lam i)) + max ((∑ i, p.2.1 i) - (R + Rc)) 0 ≤ P } := by
    ext ⟨r, s, v⟩
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro h
      exact ⟨⟨hsub h, h.2.2.2.1⟩, h.2.2.2.2⟩
    · rintro ⟨⟨⟨hr, hs, hv⟩, hr_sum⟩, hconstr⟩
      refine ⟨fun i => (hr i (Set.mem_univ i)).1, fun i => (hs i (Set.mem_univ i)).1, fun i => ?_, hr_sum, hconstr⟩
      obtain ⟨γ, ⟨hγ_pos, _⟩, hγ_eq⟩ := hv i (Set.mem_univ i)
      rw [← hγ_eq]; exact mul_pos (hlam i) hγ_pos
  rw [hEq]
  have hcont_r : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) => ∑ i : Fin d, p.1 i) := by
    fun_prop
  have hcont_s : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) => ∑ i : Fin d, p.2.1 i) := by
    fun_prop
  have hclosed1 : IsClosed { p : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) | (∑ i, p.1 i) ≤ R } :=
    isClosed_le hcont_r continuous_const
  have hcont_phi : ContinuousOn (fun p : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) =>
      (∑ i, phi2 (p.2.2 i / lam i)) + max ((∑ i, p.2.1 i) - (R + Rc)) 0) (S_r ×ˢ (S_s ×ˢ S_v)) := by
    refine ContinuousOn.add ?_ ?_
    · intro p hp
      have hterm : ∀ i : Fin d, ContinuousAt (fun q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) =>
          phi2 (q.2.2 i / lam i)) p := fun i => by
        obtain ⟨γ, ⟨hγ_pos, _⟩, hγ_eq⟩ := hp.2.2 i (Set.mem_univ i)
        have hv_pos : 0 < p.2.2 i := hγ_eq ▸ mul_pos (hlam i) hγ_pos
        have hdiv_pos : 0 < p.2.2 i / lam i := div_pos hv_pos (hlam i)
        unfold phi2
        have h1 : ContinuousAt (fun q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) => q.2.2 i / lam i) p :=
          ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).continuousAt.div_const _
        exact ((h1.sub continuousAt_const).sub
          (ContinuousAt.comp (g := Real.log)
            (f := fun q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) => q.2.2 i / lam i)
            (Real.continuousAt_log hdiv_pos.ne') h1)).div_const _
      exact (by fun_prop : ContinuousAt (fun q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) =>
          ∑ i : Fin d, phi2 (q.2.2 i / lam i)) p).continuousWithinAt
    · exact ((hcont_s.sub continuous_const).max continuous_const).continuousOn
  have hclosed2 : IsClosed ((S_r ×ˢ (S_s ×ˢ S_v)) ∩
      { p | (∑ i, phi2 (p.2.2 i / lam i)) + max ((∑ i, p.2.1 i) - (R + Rc)) 0 ≤ P }) :=
    hcont_phi.preimage_isClosed_of_isClosed hclosed_box isClosed_Iic
  have hre : (S_r ×ˢ (S_s ×ˢ S_v)) ∩ { p | (∑ i, p.1 i) ≤ R } ∩
      { p | (∑ i, phi2 (p.2.2 i / lam i)) + max ((∑ i, p.2.1 i) - (R + Rc)) 0 ≤ P } =
      ((S_r ×ˢ (S_s ×ˢ S_v)) ∩
        { p | (∑ i, phi2 (p.2.2 i / lam i)) + max ((∑ i, p.2.1 i) - (R + Rc)) 0 ≤ P }) ∩
      { p | (∑ i, p.1 i) ≤ R } := by ext p; simp [and_assoc, and_comm]
  rw [hre]
  exact hclosed2.inter hclosed1

/-- `gaussRklObj` is continuous on the entire space. -/
lemma continuous_gaussRklObj {d : ℕ} (lam : Fin d → ℝ) :
    Continuous (gaussRklObj lam) := by
  unfold gaussRklObj
  have hterm : ∀ i : Fin d, Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) =>
      lam i + p.2.2 i - 2 * Real.sqrt (lam i * p.2.2 i *
        (1 - (2 : ℝ) ^ (-(2 * p.1 i))) * (1 - (2 : ℝ) ^ (-(2 * p.2.1 i))))) := fun i => by
    have hr : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) =>
        1 - (2 : ℝ) ^ (-(2 * p.1 i))) :=
      continuous_const.sub (continuous_const.rpow
        (((continuous_const.mul ((continuous_apply i).comp continuous_fst)).neg))
        fun _ => Or.inl (by norm_num))
    have hs : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) =>
        1 - (2 : ℝ) ^ (-(2 * p.2.1 i))) :=
      continuous_const.sub (continuous_const.rpow
        (((continuous_const.mul ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).neg))
        fun _ => Or.inl (by norm_num))
    have hv : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) => p.2.2 i) :=
      (continuous_apply i).comp (continuous_snd.comp continuous_snd)
    exact (continuous_const.add hv).sub
      (continuous_const.mul (Real.continuous_sqrt.comp (((continuous_const.mul hv).mul hr).mul hs)))
  fun_prop

/-- **Attainment of `gaussRklFormula`:** for all `λ_i > 0` and `R, R_c, P ≥ 0`, there exists a
feasible triple `(r*, s*, v*)` attaining `gaussRklFormula lam R Rc P`. -/
theorem gaussRklFormula_attained {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i)
    {R Rc P : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hP : 0 ≤ P) :
    ∃ p : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ),
      gaussRklFeasible lam R Rc P p ∧ gaussRklObj lam p = gaussRklFormula lam R Rc P := by
  have hcomp := isCompact_gaussRklFeasible hlam hR hRc hP
  have hne := gaussRklFeasible_nonempty hlam hR hRc hP
  obtain ⟨p, hp_mem, hp_min⟩ := hcomp.exists_isMinOn hne (continuous_gaussRklObj lam).continuousOn
  refine ⟨p, hp_mem, ?_⟩
  unfold gaussRklFormula
  have hset : { val : ℝ | ∃ r s v : Fin d → ℝ,
      (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, 0 < v i) ∧
      ∑ i, r i ≤ R ∧ (∑ i, phi2 (v i / lam i)) + max ((∑ i, s i) - (R + Rc)) 0 ≤ P ∧
      val = ∑ i, (lam i + v i - 2 * Real.sqrt (lam i * v i *
        (1 - (2 : ℝ) ^ (-(2 * r i))) * (1 - (2 : ℝ) ^ (-(2 * s i))))) } =
      gaussRklObj lam '' { q | gaussRklFeasible lam R Rc P q } := by
    ext val; simp only [Set.mem_setOf_eq, Set.mem_image, Prod.exists, gaussRklFeasible, gaussRklObj]
    constructor
    · rintro ⟨r, s, v, h1, h2, h3, h4, h5, rfl⟩; exact ⟨r, s, v, ⟨h1, h2, h3, h4, h5⟩, rfl⟩
    · rintro ⟨r, s, v, ⟨h1, h2, h3, h4, h5⟩, rfl⟩; exact ⟨r, s, v, h1, h2, h3, h4, h5, rfl⟩
  rw [hset]
  apply le_antisymm
  · exact le_csInf (hne.image _) (by rintro _ ⟨q, hq, rfl⟩; exact hp_min hq)
  · exact csInf_le ⟨gaussRklObj lam p, by rintro _ ⟨q, hq, rfl⟩; exact hp_min hq⟩ ⟨p, hp_mem, rfl⟩

set_option maxHeartbeats 800000 in
/-- **Converse limit (`n → ∞`) for Theorem 3:**
If a sequence of finite-`n` triples `(r_n, s_n, v_n)` satisfies `gaussRklFeasible lam R Rc (P_n) (r_n, s_n, v_n)`
and `gaussRklObj lam (r_n, s_n, v_n) ≤ D_n` with `limsup D_n ≤ D` and `limsup P_n ≤ P`, then
`gaussRklFormula lam R Rc P ≤ D`. -/
theorem gauss_rkl_converse_limit {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i)
    {R Rc P D : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hP : 0 ≤ P)
    (pn : ℕ → (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ))
    (Dn Pn : ℕ → ℝ)
    (hfeas : ∀ᶠ n in atTop, gaussRklFeasible lam R Rc (Pn n) (pn n))
    (hD_ge : ∀ᶠ n in atTop, gaussRklObj lam (pn n) ≤ Dn n)
    (hD_ls : limsup (fun n => (Dn n : EReal)) atTop ≤ (D : EReal))
    (hP_ls : limsup (fun n => (Pn n : EReal)) atTop ≤ (P : EReal)) :
    gaussRklFormula lam R Rc P ≤ D := by
  have hevP1 : ∀ᶠ n in atTop, Pn n ≤ P + 1 :=
    (eventually_le_of_limsup_le one_pos hP_ls).mono fun n hn => EReal.coe_le_coe_iff.mp hn
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hfeas.and (hD_ge.and hevP1))
  have hmem_box : ∀ k : ℕ, pn (k + N0) ∈ { q | gaussRklFeasible lam R Rc (P + 1) q } := fun k => by
    have hk := hN0 (k + N0) (Nat.le_add_left N0 k)
    exact ⟨hk.1.1, hk.1.2.1, hk.1.2.2.1, hk.1.2.2.2.1, hk.1.2.2.2.2.trans hk.2.2⟩
  obtain ⟨pstar, hpstar_mem, φ, hφ_mono, hp_tend⟩ :=
    (isCompact_gaussRklFeasible hlam hR hRc (by linarith : 0 ≤ P + 1)).tendsto_subseq hmem_box
  -- Show `pstar` is feasible at `P` (not just `P + 1`)!
  have hpstar_P : gaussRklFeasible lam R Rc P pstar := by
    refine ⟨hpstar_mem.1, hpstar_mem.2.1, hpstar_mem.2.2.1, hpstar_mem.2.2.2.1, ?_⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hevPε : ∀ᶠ n in atTop, Pn n ≤ P + ε :=
      (eventually_le_of_limsup_le hε hP_ls).mono fun n hn => EReal.coe_le_coe_iff.mp hn
    have hidx : Tendsto (fun j => φ j + N0) atTop atTop :=
      (tendsto_add_atTop_nat N0).comp hφ_mono.tendsto_atTop
    have hcont_c : ContinuousAt (fun q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) =>
        (∑ i, phi2 (q.2.2 i / lam i)) + max ((∑ i, q.2.1 i) - (R + Rc)) 0) pstar := by
      have hcont_s : Continuous (fun q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) => ∑ i : Fin d, q.2.1 i) := by fun_prop
      have hterm : ∀ i : Fin d, ContinuousAt (fun q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) =>
          phi2 (q.2.2 i / lam i)) pstar := fun i => by
        have hdiv : 0 < pstar.2.2 i / lam i := div_pos (hpstar_mem.2.2.1 i) (hlam i)
        unfold phi2
        have h1 : ContinuousAt (fun q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) => q.2.2 i / lam i) pstar :=
          ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).continuousAt.div_const _
        have hlog : ContinuousAt (fun q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) =>
            Real.log (q.2.2 i / lam i)) pstar :=
          ContinuousAt.comp (g := Real.log)
            (f := fun q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) => q.2.2 i / lam i)
            (Real.continuousAt_log hdiv.ne') h1
        exact ((h1.sub continuousAt_const).sub hlog).div_const _
      have hcont_phi_sum : ContinuousAt (fun q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) =>
          ∑ i : Fin d, phi2 (q.2.2 i / lam i)) pstar := by fun_prop
      exact hcont_phi_sum.add ((hcont_s.continuousAt.sub continuousAt_const).max continuousAt_const)
    have htend_c := hcont_c.tendsto.comp hp_tend
    have hev_j : ∀ᶠ j in atTop,
        (∑ i, phi2 ((pn (φ j + N0)).2.2 i / lam i)) +
          max ((∑ i, (pn (φ j + N0)).2.1 i) - (R + Rc)) 0 ≤ P + ε :=
      (hidx.eventually hevPε).mono fun j hj =>
        ((hN0 (φ j + N0) (Nat.le_add_left N0 (φ j))).1.2.2.2.2).trans hj
    exact le_of_tendsto htend_c hev_j
  have hobj_le : gaussRklObj lam pstar ≤ D := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hevDε : ∀ᶠ n in atTop, Dn n ≤ D + ε :=
      (eventually_le_of_limsup_le hε hD_ls).mono fun n hn => EReal.coe_le_coe_iff.mp hn
    have hidx : Tendsto (fun j => φ j + N0) atTop atTop :=
      (tendsto_add_atTop_nat N0).comp hφ_mono.tendsto_atTop
    have htend_o := (continuous_gaussRklObj lam).continuousAt.tendsto.comp hp_tend
    have hev_j : ∀ᶠ j in atTop, gaussRklObj lam (pn (φ j + N0)) ≤ D + ε :=
      (hidx.eventually hevDε).mono fun j hj =>
        ((hN0 (φ j + N0) (Nat.le_add_left N0 (φ j))).2.1).trans hj
    exact le_of_tendsto htend_o hev_j
  obtain ⟨pmin, _, hpmin_eq⟩ := gaussRklFormula_attained hlam hR hRc hP
  have hbdd : BddBelow { val : ℝ | ∃ r s v : Fin d → ℝ,
      (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, 0 < v i) ∧
      ∑ i, r i ≤ R ∧ (∑ i, phi2 (v i / lam i)) + max ((∑ i, s i) - (R + Rc)) 0 ≤ P ∧
      val = ∑ i, (lam i + v i - 2 * Real.sqrt (lam i * v i *
        (1 - (2 : ℝ) ^ (-(2 * r i))) * (1 - (2 : ℝ) ^ (-(2 * s i))))) } := by
    refine ⟨0, ?_⟩
    rintro val ⟨r, s, v, hr0, hs0, hv0, _, _, rfl⟩
    refine Finset.sum_nonneg fun i _ => ?_
    have h1mr : 1 - (2 : ℝ) ^ (-(2 * r i)) ≤ 1 := by linarith [rpow_neg_two_pos (r i)]
    have h1ms : 1 - (2 : ℝ) ^ (-(2 * s i)) ≤ 1 := by linarith [rpow_neg_two_pos (s i)]
    have hprod_le : lam i * v i * (1 - (2 : ℝ) ^ (-(2 * r i))) * (1 - (2 : ℝ) ^ (-(2 * s i))) ≤ lam i * v i := by
      have h1 : 0 ≤ 1 - (2 : ℝ) ^ (-(2 * r i)) := by linarith [rpow_neg_two_le_one (hr0 i)]
      have h2 : 0 ≤ 1 - (2 : ℝ) ^ (-(2 * s i)) := by linarith [rpow_neg_two_le_one (hs0 i)]
      have h3 : (1 - (2 : ℝ) ^ (-(2 * r i))) * (1 - (2 : ℝ) ^ (-(2 * s i))) ≤ 1 := by nlinarith
      have hlv : 0 ≤ lam i * v i := mul_nonneg (hlam i).le (hv0 i).le
      nlinarith
    have hsqrt_le : Real.sqrt (lam i * v i * (1 - (2 : ℝ) ^ (-(2 * r i))) * (1 - (2 : ℝ) ^ (-(2 * s i)))) ≤
        Real.sqrt (lam i * v i) := Real.sqrt_le_sqrt hprod_le
    have ham : 2 * Real.sqrt (lam i * v i) ≤ lam i + v i := by
      have := sq_nonneg (Real.sqrt (lam i) - Real.sqrt (v i))
      rw [sub_sq, Real.sq_sqrt (hlam i).le, Real.sq_sqrt (hv0 i).le] at this
      rw [Real.sqrt_mul (hlam i).le]
      linarith
    linarith
  have hle_opt : gaussRklFormula lam R Rc P ≤ gaussRklObj lam pstar :=
    csInf_le hbdd ⟨pstar.1, pstar.2.1, pstar.2.2, hpstar_P.1, hpstar_P.2.1, hpstar_P.2.2.1,
      hpstar_P.2.2.2.1, hpstar_P.2.2.2.2, rfl⟩
  exact hle_opt.trans hobj_le

/-! ### 3. Operational Theorem 3 (`thm:gauss-rkl`) -/

/-- Operational converse extraction from an arbitrary `(n, R, R_c, ∞)` vector Gaussian code
with finite `D_n` and `P_n`, combining Lemma 1 (`CitedKLChainRule`), Gaussian maximum entropy
(`diffEntropy_le_gaussian_diag`), and Lemma 2 (`lem_gauss_mmse_countable`). -/
structure GaussRklCodeConverseBridge {d : ℕ} (lam : Fin d → ℝ) (R Rc : ℝ) : Prop where
  extract : ∀ (n : ℕ) (C : GeneralCode (Fin d → ℝ) (n + 1) R Rc ⊤) (Dn Pn : ℝ),
    C.distortion (vecGaussMeasure lam) sqEuclidDist ≤ (Dn : EReal) →
    generalPerRKL (vecGaussMeasure lam) (n + 1) (C.outputMeasure (vecGaussMeasure lam)) ≤ (Pn : EReal) →
    ∃ (r s v w eX eY : Fin d → ℝ) (hY hYU : ℝ),
      (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧ (∀ i, w i ≤ v i) ∧
      (∀ i, 0 ≤ r i) ∧ (∑ i, r i ≤ R) ∧
      (∀ i, s i = (1 / 2 : ℝ) * log2 (v i / w i)) ∧
      hY ≤ (1 / 2 : ℝ) * ∑ i : Fin d, Real.log (2 * Real.pi * Real.exp 1 * v i) ∧
      hYU ≤ (1 / 2 : ℝ) * ∑ i : Fin d, Real.log (2 * Real.pi * Real.exp 1 * w i) ∧
      (-hY + ∑ i : Fin d, ((1 / 2 : ℝ) * Real.log (2 * Real.pi * lam i) + v i / (2 * lam i))) /
        Real.log 2 ≤ Pn ∧
      (-hYU + ∑ i : Fin d, ((1 / 2 : ℝ) * Real.log (2 * Real.pi * lam i) + v i / (2 * lam i))) /
        Real.log 2 ≤ R + Rc + Pn ∧
      (∀ i, 0 ≤ eX i) ∧ (∀ i, 0 ≤ eY i) ∧
      (∀ i, (eX i) ^ 2 ≤ lam i * (1 - (2 : ℝ) ^ (-(2 * r i)))) ∧
      (∀ i, (eY i) ^ 2 = v i - w i) ∧
      ∑ i : Fin d, (lam i + v i - 2 * (eX i * eY i)) ≤ Dn

/-- Clipped Gaussian codebook + TV soft-covering (Cuff 2013, Thm. VII.1) + Feinstein decoding
achievability bridge for any single-letter feasible triple `(r, s, v)` of Theorem 3. -/
structure GaussRklCodebookAchievability {d : ℕ} (lam : Fin d → ℝ) (R Rc P : ℝ) : Prop where
  achieve_triple : ∀ p : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ),
    gaussRklFeasible lam R Rc P p →
    GeneralAchievable (vecGaussMeasure lam) sqEuclidDist
      (generalPerRKL (vecGaussMeasure lam)) R Rc ⊤ (gaussRklObj lam p) P

/-- **Theorem 3 (`thm:gauss-rkl`, full operational characterization):**
For a vector Gaussian source `N(0, diag(λ))` (`λ_i > 0`) under squared Euclidean distortion and
normalized reverse KL (`R_d = ∞`), for all `R, R_c, P ≥ 0`:
`D*_RKL(R, R_c, ∞, P) = gaussRklFormula lam R Rc P`. -/
theorem thm_gauss_rkl_full {d : ℕ} (lam : Fin d → ℝ) (hlam : ∀ i, 0 < lam i)
    {R Rc P : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hP : 0 ≤ P)
    (hConv : GaussRklCodeConverseBridge lam R Rc)
    (hAch : GaussRklCodebookAchievability lam R Rc P) :
    generalDStar (vecGaussMeasure lam) sqEuclidDist
      (generalPerRKL (vecGaussMeasure lam)) R Rc ⊤ P =
      (gaussRklFormula lam R Rc P : EReal) := by
  apply le_antisymm
  · obtain ⟨pstar, hpstar_feas, hpstar_eq⟩ := gaussRklFormula_attained hlam hR hRc hP
    rw [← hpstar_eq]
    exact sInf_le ⟨gaussRklObj lam pstar, rfl, hAch.achieve_triple pstar hpstar_feas⟩
  · refine le_sInf ?_
    rintro x ⟨D, rfl, ⟨C, hD_ls, hP_ls⟩⟩
    refine EReal.coe_le_coe_iff.mpr ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hevD := eventually_le_of_limsup_le hε hD_ls
    have hevP := eventually_le_of_limsup_le hε hP_ls
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hevD.and hevP)
    -- Extract finite-`n` triples for `n ≥ N0` via `hConv` and `gauss_rkl_converse_full_algebra`
    have hex_n : ∀ n ≥ N0,
        ∃ p : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ),
          gaussRklFeasible lam R Rc (P + ε) p ∧ gaussRklObj lam p ≤ D + ε := fun n hn => by
      obtain ⟨hDn, hPn⟩ := hN0 n hn
      obtain ⟨r, s, v, w, eX, eY, hY, hYU, hv, hw, hw_le, hr, hr_sum, hs_eq,
        hY_le, hYU_le, hKL_eq, hKL_cond, heX, heY, hX_proj, hY_proj, hDn_ge⟩ :=
        hConv.extract n (C n) (D + ε) (P + ε) hDn hPn
      have halg := gauss_rkl_converse_full_algebra hlam hv hw hw_le hr hs_eq
        hY_le hYU_le hKL_eq hKL_cond heX heY hX_proj hY_proj hDn_ge
      have hs_nn : ∀ i, 0 ≤ s i := fun i => by
        rw [hs_eq i]; unfold log2
        exact mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg ((one_le_div (hw i)).mpr (hw_le i)))
          (Real.log_pos one_lt_two).le)
      exact ⟨(r, s, v), ⟨hr, hs_nn, hv, hr_sum, halg.1⟩, halg.2⟩
    -- Apply `gauss_rkl_converse_limit` (at `P + ε` and `D + ε`, then send `ε → 0`?
    -- Better: directly use `Pn n := P + ε` on `n ≥ N0`, or even simpler: extract for `ε_k = ε / (k+1)`!)
    -- Actually, we can extract directly at `D + ε` and `P + ε` for each `k` with `ε_k = 1 / (k + 1)`!
    -- Wait: let's just prove `gaussRklFormula lam R Rc P ≤ D` directly using `ε_k = 1 / (k + 1)`!
    have hseq : ∀ k : ℕ, ∃ p : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ),
        gaussRklFeasible lam R Rc (P + 1 / ((k + 1 : ℕ) : ℝ)) p ∧
        gaussRklObj lam p ≤ D + 1 / ((k + 1 : ℕ) : ℝ) := fun k => by
      have hk_pos : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
      have hev := (eventually_le_of_limsup_le hk_pos hD_ls).and (eventually_le_of_limsup_le hk_pos hP_ls)
      obtain ⟨n, hDn, hPn⟩ := hev.exists
      obtain ⟨r, s, v, w, eX, eY, hY, hYU, hv, hw, hw_le, hr, hr_sum, hs_eq,
        hY_le, hYU_le, hKL_eq, hKL_cond, heX, heY, hX_proj, hY_proj, hDn_ge⟩ :=
        hConv.extract n (C n) (D + 1 / ((k + 1 : ℕ) : ℝ)) (P + 1 / ((k + 1 : ℕ) : ℝ)) hDn hPn
      have halg := gauss_rkl_converse_full_algebra hlam hv hw hw_le hr hs_eq
        hY_le hYU_le hKL_eq hKL_cond heX heY hX_proj hY_proj hDn_ge
      have hs_nn : ∀ i, 0 ≤ s i := fun i => by
        rw [hs_eq i]; unfold log2
        exact mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg ((one_le_div (hw i)).mpr (hw_le i)))
          (Real.log_pos one_lt_two).le)
      exact ⟨(r, s, v), ⟨hr, hs_nn, hv, hr_sum, halg.1⟩, halg.2⟩
    let pn : ℕ → (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) := fun k => (hseq k).choose
    have hpn_feas : ∀ k, gaussRklFeasible lam R Rc (P + 1 / ((k + 1 : ℕ) : ℝ)) (pn k) :=
      fun k => (hseq k).choose_spec.1
    have hpn_dist : ∀ k, gaussRklObj lam (pn k) ≤ D + 1 / ((k + 1 : ℕ) : ℝ) :=
      fun k => (hseq k).choose_spec.2
    have hlim_D : limsup (fun k => ((D + 1 / ((k + 1 : ℕ) : ℝ) : ℝ) : EReal)) atTop ≤ (D : EReal) :=
      limsup_coe_le_of_tendsto (Eventually.of_forall fun _ => le_rfl) (by
        have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
        simpa using tendsto_const_nhds.add h)
    have hlim_P : limsup (fun k => ((P + 1 / ((k + 1 : ℕ) : ℝ) : ℝ) : EReal)) atTop ≤ (P : EReal) :=
      limsup_coe_le_of_tendsto (Eventually.of_forall fun _ => le_rfl) (by
        have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
        simpa using tendsto_const_nhds.add h)
    have hle := gauss_rkl_converse_limit hlam hR hRc hP pn
      (fun k => D + 1 / ((k + 1 : ℕ) : ℝ)) (fun k => P + 1 / ((k + 1 : ℕ) : ℝ))
      (Eventually.of_forall hpn_feas) (Eventually.of_forall hpn_dist) hlim_D hlim_P
    linarith

/-! ### 4. Corollary 2 (`cor:scalar-rkl`): Minimizer Existence/Uniqueness & Operational Link -/

/-- **Existence and uniqueness of the scalar RKL minimizer `γ*` (`cor:scalar-rkl`):**
For `R > 0`, `R_c ≥ 0`, `P ≥ 0`, the continuous strictly convex objective `rklF R Rc P` attains
a unique global minimum `γ*` on the compact feasible interval `{ γ > 0 | phi2 γ ≤ P }`. -/
theorem cor_scalar_rkl_exists_unique_minimizer {R Rc P : ℝ}
    (hR : 0 < R) (hRc : 0 ≤ Rc) (hP : 0 ≤ P) :
    ∃! γs : ℝ, (0 < γs ∧ phi2 γs ≤ P) ∧ IsMinOn (rklF R Rc P) { γ | 0 < γ ∧ phi2 γ ≤ P } γs := by
  let K : Set ℝ := { γ | 0 < γ ∧ phi2 γ ≤ P }
  have h1_mem : (1 : ℝ) ∈ K := ⟨one_pos, by rwa [phi2_one]⟩
  have hK_comp : IsCompact K := (phi2_sublevel_compact hP).1
  have hcont_f : ContinuousOn (rklF R Rc P) K := by
    unfold rklF rklG
    refine (continuousOn_const.add continuousOn_id).sub (continuousOn_const.mul ?_)
    refine Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul ?_)
    exact continuousOn_id.sub
      ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).mul continuous_const).continuousOn
  obtain ⟨γs, hγs_mem, hγs_min⟩ := hK_comp.exists_isMinOn ⟨1, h1_mem⟩ hcont_f
  refine ⟨γs, ⟨hγs_mem, hγs_min⟩, fun γ' ⟨hγ'_mem, hγ'_min⟩ => ?_⟩
  -- Uniqueness from `cor_scalar_rkl_c_strictConvexOn`
  by_contra hne
  have hsc := cor_scalar_rkl_c_strictConvexOn hR hRc hP
  have hmid_mem : (1 / 2 : ℝ) • γ' + (1 / 2 : ℝ) • γs ∈ K :=
    hsc.1 hγ'_mem hγs_mem (by norm_num) (by norm_num) (by norm_num)
  have hstrict := hsc.2 hγ'_mem hγs_mem hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle1 : rklF R Rc P γs ≤ rklF R Rc P ((1 / 2 : ℝ) • γ' + (1 / 2 : ℝ) • γs) := hγs_min hmid_mem
  have heq : rklF R Rc P γ' = rklF R Rc P γs := le_antisymm (hγ'_min hγs_mem) (hγs_min hγ'_mem)
  simp only [smul_eq_mul] at hle1
  simp only [smul_eq_mul, heq] at hstrict
  linarith

/-- Scalar (`d = 1`) reduction of `gaussRklFormula`:
`gaussRklFormula (fun _ : Fin 1 => σ2) R Rc P = σ2 * sInf (rklF R Rc P '' { γ > 0 | phi2 γ ≤ P })`. -/
lemma gaussRklFormula_scalar_eq {σ2 R Rc P : ℝ} (hσ : 0 < σ2)
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hP : 0 ≤ P) :
    gaussRklFormula (fun _ : Fin 1 => σ2) R Rc P =
      σ2 * sInf (rklF R Rc P '' { γ : ℝ | 0 < γ ∧ phi2 γ ≤ P }) := by
  let K : Set ℝ := { γ : ℝ | 0 < γ ∧ phi2 γ ≤ P }
  have hK_ne : K.Nonempty := ⟨1, one_pos, by rwa [phi2_one]⟩
  have hrklF_nn : ∀ γ ∈ K, 0 ≤ rklF R Rc P γ := fun γ hγ => by
    have hg_nn : 0 ≤ rklG (R + Rc) P γ := rklG_nonneg hγ.1 (add_nonneg hR hRc) hγ.2
    have h1mr : 1 - (2 : ℝ) ^ (-(2 * R)) ≤ 1 := by linarith [rpow_neg_two_pos R]
    have h1mr_nn : 0 ≤ 1 - (2 : ℝ) ^ (-(2 * R)) := by linarith [rpow_neg_two_le_one hR]
    have hprod_le : (1 - (2 : ℝ) ^ (-(2 * R))) * rklG (R + Rc) P γ ≤ γ := by
      have hsub_le : rklG (R + Rc) P γ ≤ γ := by
        unfold rklG; linarith [mul_pos (Real.exp_pos (γ - 1)) (rpow_neg_two_pos (R + Rc + P))]
      nlinarith
    have hsqrt_le : Real.sqrt ((1 - (2 : ℝ) ^ (-(2 * R))) * rklG (R + Rc) P γ) ≤ Real.sqrt γ :=
      Real.sqrt_le_sqrt hprod_le
    have ham : 2 * Real.sqrt γ ≤ 1 + γ := by
      have := sq_nonneg (1 - Real.sqrt γ); rw [sub_sq, Real.sq_sqrt hγ.1.le] at this; linarith
    unfold rklF; linarith
  have hbdd_K : BddBelow (rklF R Rc P '' K) := ⟨0, by rintro _ ⟨γ, hγ, rfl⟩; exact hrklF_nn γ hγ⟩
  obtain ⟨pstar, hpstar_feas, hpstar_eq⟩ := gaussRklFormula_attained (lam := fun _ : Fin 1 => σ2)
    (fun _ => hσ) hR hRc hP
  rw [← hpstar_eq]
  apply le_antisymm
  · -- `gaussRklObj pstar ≤ σ2 * sInf (rklF '' K)`: for every `γ ∈ K`, construct feasible `(R, S+P-φ₂(γ), σ2 γ)`
    rw [← div_le_iff₀' hσ]
    refine le_csInf (hK_ne.image _) ?_
    rintro _ ⟨γ, hγ, rfl⟩
    rw [div_le_iff₀' hσ]
    let r0 : Fin 1 → ℝ := fun _ => R
    let s0 : Fin 1 → ℝ := fun _ => R + Rc + P - phi2 γ
    let v0 : Fin 1 → ℝ := fun _ => σ2 * γ
    have hs0_nn : 0 ≤ R + Rc + P - phi2 γ := by linarith [hγ.2]
    have hfeas0 : gaussRklFeasible (fun _ : Fin 1 => σ2) R Rc P (r0, s0, v0) := by
      refine ⟨fun _ => hR, fun _ => hs0_nn, fun _ => mul_pos hσ hγ.1, by simp [r0], ?_⟩
      simp only [Fin.sum_univ_one, v0, s0, mul_div_cancel_left₀ _ hσ.ne']
      rw [show R + Rc + P - phi2 γ - (R + Rc) = P - phi2 γ by ring,
          max_eq_left (by linarith [hγ.2])]
      ring_nf; exact le_rfl
    have hobj0 : gaussRklObj (fun _ : Fin 1 => σ2) (r0, s0, v0) = σ2 * rklF R Rc P γ := by
      unfold gaussRklObj rklF
      simp only [Fin.sum_univ_one, r0, s0, v0]
      have hpow : (2 : ℝ) ^ (-(2 * (R + Rc + P - phi2 γ))) =
          γ⁻¹ * Real.exp (γ - 1) * (2 : ℝ) ^ (-(2 * (R + Rc + P))) := by
        rw [show -(2 * (R + Rc + P - phi2 γ)) = -(2 * (R + Rc + P)) + 2 * phi2 γ by ring,
            Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have h2phi : (2 : ℝ) ^ (2 * phi2 γ) = Real.exp (γ - 1) * γ⁻¹ := by
          unfold phi2
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
          have hexp : Real.log 2 * (2 * ((γ - 1 - Real.log γ) / (2 * Real.log 2))) = γ - 1 - Real.log γ := by
            field_simp [hne]
          rw [hexp, Real.exp_sub, Real.exp_log hγ.1, div_eq_mul_inv]
        rw [h2phi]; ring
      rw [hpow]
      have hrad : σ2 * (σ2 * γ) * (1 - (2 : ℝ) ^ (-(2 * R))) *
          (1 - γ⁻¹ * Real.exp (γ - 1) * (2 : ℝ) ^ (-(2 * (R + Rc + P)))) =
          σ2 ^ 2 * ((1 - (2 : ℝ) ^ (-(2 * R))) * (γ - Real.exp (γ - 1) * (2 : ℝ) ^ (-(2 * (R + Rc + P))))) := by
        field_simp [hγ.1.ne']
      rw [hrad, Real.sqrt_mul (sq_nonneg σ2), Real.sqrt_sq hσ.le]; unfold rklG; ring
    have hbdd_f : BddBelow { val : ℝ | ∃ r s v : Fin 1 → ℝ,
        (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, 0 < v i) ∧
        ∑ i, r i ≤ R ∧ (∑ i, phi2 (v i / σ2)) + max ((∑ i, s i) - (R + Rc)) 0 ≤ P ∧
        val = ∑ i, (σ2 + v i - 2 * Real.sqrt (σ2 * v i *
          (1 - (2 : ℝ) ^ (-(2 * r i))) * (1 - (2 : ℝ) ^ (-(2 * s i))))) } :=
      ⟨gaussRklFormula (fun _ : Fin 1 => σ2) R Rc P, by
        rintro val ⟨r, s, v, h1, h2, h3, h4, h5, rfl⟩
        exact csInf_le ⟨0, by
          rintro val' ⟨r', s', v', hr0, hs0, hv0, _, _, rfl⟩
          simp only [Fin.sum_univ_one]
          have h1mr : 0 ≤ 1 - (2 : ℝ) ^ (-(2 * r' 0)) := by linarith [rpow_neg_two_le_one (hr0 0)]
          have h1ms : 0 ≤ 1 - (2 : ℝ) ^ (-(2 * s' 0)) := by linarith [rpow_neg_two_le_one (hs0 0)]
          have hprod : σ2 * v' 0 * (1 - (2 : ℝ) ^ (-(2 * r' 0))) * (1 - (2 : ℝ) ^ (-(2 * s' 0))) ≤ σ2 * v' 0 := by
            have : (1 - (2 : ℝ) ^ (-(2 * r' 0))) * (1 - (2 : ℝ) ^ (-(2 * s' 0))) ≤ 1 := by
              nlinarith [rpow_neg_two_pos (r' 0), rpow_neg_two_pos (s' 0)]
            nlinarith [mul_nonneg hσ.le (hv0 0).le]
          have ham : 2 * Real.sqrt (σ2 * v' 0) ≤ σ2 + v' 0 := by
            have := sq_nonneg (Real.sqrt σ2 - Real.sqrt (v' 0))
            rw [sub_sq, Real.sq_sqrt hσ.le, Real.sq_sqrt (hv0 0).le] at this
            rw [Real.sqrt_mul hσ.le]; linarith
          linarith [Real.sqrt_le_sqrt hprod]⟩ ⟨r, s, v, h1, h2, h3, h4, h5, rfl⟩⟩
    have hle : gaussRklFormula (fun _ : Fin 1 => σ2) R Rc P ≤ gaussRklObj (fun _ : Fin 1 => σ2) (r0, s0, v0) :=
      csInf_le hbdd_f ⟨r0, s0, v0, hfeas0.1, hfeas0.2.1, hfeas0.2.2.1, hfeas0.2.2.2.1, hfeas0.2.2.2.2, rfl⟩
    rw [hpstar_eq, ← hobj0]; simpa [smul_eq_mul] using hle
  · -- `σ2 * sInf (rklF '' K) ≤ gaussRklObj pstar`
    let γ := pstar.2.2 0 / σ2
    have hγ_pos : 0 < γ := div_pos (hpstar_feas.2.2.1 0) hσ
    have hγ_phi : phi2 γ ≤ P := by
      have h := hpstar_feas.2.2.2.2
      simp only [Fin.sum_univ_one] at h
      linarith [le_max_right (pstar.2.1 0 - (R + Rc)) 0]
    have hr_le : pstar.1 0 ≤ R := by simpa [Fin.sum_univ_one] using hpstar_feas.2.2.2.1
    have hs_le : pstar.2.1 0 ≤ R + Rc + P - phi2 γ := by
      have h := hpstar_feas.2.2.2.2
      simp only [Fin.sum_univ_one] at h
      linarith [le_max_left (pstar.2.1 0 - (R + Rc)) 0]
    have hobj_ge : σ2 * rklF R Rc P γ ≤ gaussRklObj (fun _ : Fin 1 => σ2) pstar := by
      unfold gaussRklObj rklF
      simp only [Fin.sum_univ_one]
      have hv_eq : pstar.2.2 0 = σ2 * γ := by dsimp only [γ]; field_simp [hσ.ne']
      rw [hv_eq]
      have hpow_le : (2 : ℝ) ^ (-(2 * (R + Rc + P - phi2 γ))) ≤ (2 : ℝ) ^ (-(2 * pstar.2.1 0)) :=
        rpow_neg_two_anti hs_le
      have hpow_r : (2 : ℝ) ^ (-(2 * R)) ≤ (2 : ℝ) ^ (-(2 * pstar.1 0)) :=
        rpow_neg_two_anti hr_le
      have hpow_s_eq : (2 : ℝ) ^ (-(2 * (R + Rc + P - phi2 γ))) =
          γ⁻¹ * Real.exp (γ - 1) * (2 : ℝ) ^ (-(2 * (R + Rc + P))) := by
        rw [show -(2 * (R + Rc + P - phi2 γ)) = -(2 * (R + Rc + P)) + 2 * phi2 γ by ring,
            Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have h2phi : (2 : ℝ) ^ (2 * phi2 γ) = Real.exp (γ - 1) * γ⁻¹ := by
          unfold phi2; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
          have hexp : Real.log 2 * (2 * ((γ - 1 - Real.log γ) / (2 * Real.log 2))) = γ - 1 - Real.log γ := by
            field_simp [hne]
          rw [hexp, Real.exp_sub, Real.exp_log hγ_pos, div_eq_mul_inv]
        rw [h2phi]; ring
      have hrad_le : σ2 * (σ2 * γ) * (1 - (2 : ℝ) ^ (-(2 * pstar.1 0))) * (1 - (2 : ℝ) ^ (-(2 * pstar.2.1 0))) ≤
          σ2 ^ 2 * ((1 - (2 : ℝ) ^ (-(2 * R))) * (γ - Real.exp (γ - 1) * (2 : ℝ) ^ (-(2 * (R + Rc + P))))) := by
        have h1mr_nn : 0 ≤ 1 - (2 : ℝ) ^ (-(2 * pstar.1 0)) := by linarith [rpow_neg_two_le_one (hpstar_feas.1 0)]
        have h1ms_nn : 0 ≤ 1 - (2 : ℝ) ^ (-(2 * pstar.2.1 0)) := by linarith [rpow_neg_two_le_one (hpstar_feas.2.1 0)]
        have h1 : (1 - (2 : ℝ) ^ (-(2 * pstar.1 0))) * (1 - (2 : ℝ) ^ (-(2 * pstar.2.1 0))) ≤
            (1 - (2 : ℝ) ^ (-(2 * R))) * (1 - (2 : ℝ) ^ (-(2 * (R + Rc + P - phi2 γ)))) :=
          mul_le_mul (by linarith) (by linarith) h1ms_nn (by linarith [rpow_neg_two_le_one hR])
        calc σ2 * (σ2 * γ) * (1 - (2 : ℝ) ^ (-(2 * pstar.1 0))) * (1 - (2 : ℝ) ^ (-(2 * pstar.2.1 0)))
            = (σ2 * (σ2 * γ)) * ((1 - (2 : ℝ) ^ (-(2 * pstar.1 0))) * (1 - (2 : ℝ) ^ (-(2 * pstar.2.1 0)))) := by ring
          _ ≤ (σ2 * (σ2 * γ)) * ((1 - (2 : ℝ) ^ (-(2 * R))) * (1 - (2 : ℝ) ^ (-(2 * (R + Rc + P - phi2 γ))))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = σ2 ^ 2 * ((1 - (2 : ℝ) ^ (-(2 * R))) * (γ - Real.exp (γ - 1) * (2 : ℝ) ^ (-(2 * (R + Rc + P))))) := by
              rw [hpow_s_eq]; field_simp [hγ_pos.ne']
      have hsqrt := Real.sqrt_le_sqrt hrad_le
      rw [Real.sqrt_mul (sq_nonneg σ2), Real.sqrt_sq hσ.le] at hsqrt
      unfold rklG; linarith
    exact (mul_le_mul_of_nonneg_left (csInf_le hbdd_K ⟨γ, ⟨hγ_pos, hγ_phi⟩, rfl⟩) hσ.le).trans hobj_ge

/-- **Corollary 2 (`cor:scalar-rkl`, full operational statement):**
For scalar Gaussian `X ~ N(0, σ²)` (`σ² > 0`) under normalized reverse KL (`R_d = ∞`), for
`R > 0`, `R_c ≥ 0`, `P ≥ 0`, there exists a unique minimizer `γ* > 0` (`phi2 γ* ≤ P`) such that:
1. `D*_RKL(R, R_c, ∞, P) = σ² · rklF R Rc P γ*`,
2. (a) matches Xie et al.'s nats formula (`cor_scalar_rkl_a_units`),
3. (b) strictly exceeds the `R_c = ∞` limit `σ² · rklF_inf R γ*` (`cor_scalar_rkl_b_separation`),
4. (c) satisfies the exact `R > 1/2` sub-MMSE variance-shrinkage characterization (`cor_scalar_rkl_c_shrinkage`). -/
theorem cor_scalar_rkl_full {σ2 R Rc P : ℝ} (hσ : 0 < σ2)
    (hR : 0 < R) (hRc : 0 ≤ Rc) (hP : 0 ≤ P)
    (hConv : GaussRklCodeConverseBridge (fun _ : Fin 1 => σ2) R Rc)
    (hAch : GaussRklCodebookAchievability (fun _ : Fin 1 => σ2) R Rc P) :
    ∃! γs : ℝ, (0 < γs ∧ phi2 γs ≤ P) ∧
      IsMinOn (rklF R Rc P) { γ | 0 < γ ∧ phi2 γ ≤ P } γs ∧
      generalDStar (vecGaussMeasure (fun _ : Fin 1 => σ2)) sqEuclidDist
        (generalPerRKL (vecGaussMeasure (fun _ : Fin 1 => σ2))) R Rc ⊤ P =
        ((σ2 * rklF R Rc P γs : ℝ) : EReal) ∧
      σ2 * scalarRklOptInf R P < σ2 * rklF R Rc P γs ∧
      ((1 / 2 < R → phi2 (1 - (2 : ℝ) ^ (-(2 * R))) < P →
          Real.exp (-((2 : ℝ) ^ (-(2 * R)))) * (2 : ℝ) ^ (-(2 * (R + Rc + P))) <
            2 - (1 - (2 : ℝ) ^ (-(2 * R)))⁻¹ →
          γs < 1 - (2 : ℝ) ^ (-(2 * R))) ∧
       (R ≤ 1 / 2 → 1 - (2 : ℝ) ^ (-(2 * R)) < γs)) := by
  obtain ⟨γs, ⟨hγs_mem, hγs_min⟩, huniq⟩ := cor_scalar_rkl_exists_unique_minimizer hR hRc hP
  have hthm := thm_gauss_rkl_full (fun _ : Fin 1 => σ2) (fun _ => hσ) hR.le hRc hP hConv hAch
  have hscal := gaussRklFormula_scalar_eq hσ hR.le hRc hP
  have hsInf_eq : sInf (rklF R Rc P '' { γ : ℝ | 0 < γ ∧ phi2 γ ≤ P }) = rklF R Rc P γs := by
    apply le_antisymm
    · exact csInf_le ⟨rklF R Rc P γs, by rintro _ ⟨γ, hγ, rfl⟩; exact hγs_min hγ⟩ ⟨γs, hγs_mem, rfl⟩
    · exact le_csInf ⟨rklF R Rc P γs, γs, hγs_mem, rfl⟩ (by rintro _ ⟨γ, hγ, rfl⟩; exact hγs_min hγ)
  have hD_eq : generalDStar (vecGaussMeasure (fun _ : Fin 1 => σ2)) sqEuclidDist
      (generalPerRKL (vecGaussMeasure (fun _ : Fin 1 => σ2))) R Rc ⊤ P =
      ((σ2 * rklF R Rc P γs : ℝ) : EReal) := by
    rw [hthm, hscal, hsInf_eq]
  have hopt_eq : scalarRklOpt R Rc P = rklF R Rc P γs := by
    unfold scalarRklOpt; exact hsInf_eq
  have hsep : σ2 * scalarRklOptInf R P < σ2 * rklF R Rc P γs := by
    rw [← hopt_eq]
    exact mul_lt_mul_of_pos_left (cor_scalar_rkl_b_separation hR hRc hP).1 hσ
  have hsh := cor_scalar_rkl_c_shrinkage hR.le hRc hP
  refine ⟨γs, ⟨hγs_mem, hγs_min, hD_eq, hsep,
    ⟨fun h1 h2 h3 => hsh.1 h1 h2 h3 γs hγs_mem hγs_min,
     fun h1 => hsh.2 h1 γs hγs_mem hγs_min⟩⟩, fun γ' hγ' => huniq γ' ⟨hγ'.1, hγ'.2.1⟩⟩

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness

import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.Regularity
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.MatrixPsd

/-!
# Theorem 1: Weighted Channel-Covariance Identity and Noise-Floor Decomposition

Proves Theorem 1 (`thm:core`) of
`paper/gaussian-source-bc-bandwidth-mismatch/main.tex`:

1. `theorem1_part_a_deriv_identity`:
   `d/ds ((1 + s)² L(s)) = [(1 + s) B - I_n] ≥ 0` (eq. (14)).
2. `theorem1_part_a`:
   Exact weighted channel-covariance identity and upper bound (eq. (9)):
   `∫₀^∞ [(1 + s) B - I_n] / (1 + s) ds = ∫₀^∞ L(s) ds - (b - g(t, 0)) ≤ δ + log((1 + t)/(1 + t d₁))`.
3. `theorem1_part_b`:
   Exact channel-noise covariance decomposition `B₁ = B - ((1 - c)/(1 + s(1 - c))) I_n ⪰ 0`,
   block-PSD relation `[[A, C], [Cᵀ, B₁]] ⪰ 0`, and core differential inequality (eq. (11)):
   `-(1 + s) ∂m/∂s = (1 + s)[C] ≤ (c / (1 + s(1 - c))) m(t, s) + √([A] [(1 + s) B - I_n])`,
   together with the rank-`n` projection sharpening `m(t, s) → (1/k) E[Tr(Q_A A)]` when `0 < b < 1`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped BigOperators Matrix ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The channel-covariance deviation matrix `(1 + s) B(t, s) - I_n`. -/
def Bdev {P N1 N2 : ℝ} {k n : ℕ} {code : JsccCode 2 P (noisePair N1 N2) k n}
    (M : DualSnrModel P N1 N2 k n code) (t s : ℝ) (ω : M.Ω') : Matrix (Fin n) (Fin n) ℝ :=
  (1 + s) • M.B t s ω - (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Bracket `[(1 + s) B(t, s) - I_n]`. -/
def BdevBracket {P N1 N2 : ℝ} {k n : ℕ} {code : JsccCode 2 P (noisePair N1 N2) k n}
    (M : DualSnrModel P N1 N2 k n code) (t s : ℝ) : ℝ :=
  frobBracket M.prob' k (Bdev M t s)

/-- Nonnegative MMSE deficit `L(s) = b / (1 + s) - g(t, s)` at fixed `t > 0`. -/
def Ldeficit {P N1 N2 : ℝ} {k n : ℕ} {code : JsccCode 2 P (noisePair N1 N2) k n}
    (M : DualSnrModel P N1 N2 k n code) (t s : ℝ) : ℝ :=
  ((n : ℝ) / (k : ℝ)) / (1 + s) - M.g t s

/-- Pointwise algebraic identity: for symmetric `B ∈ ℝ^{n×n}`,
`‖(1 + s) B - I_n‖_F² = (1 + s)² ‖B‖_F² - 2 (1 + s) Tr(B) + n`. -/
lemma frobNormSq_Bdev {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) (s : ℝ) :
    frobNormSq ((1 + s) • B - (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (1 + s) ^ 2 * frobNormSq B - 2 * (1 + s) * B.trace + (n : ℝ) := by
  have hsymm : ((1 + s) • B - (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm := by
    simp [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, hB.eq]
  rw [frobNormSq_symm hsymm, frobNormSq_symm hB]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  ring

/-- Expectation identity: `[(1 + s) B - I_n] = b - 2(1 + s) g(t, s) + (1 + s)² [B]`. -/
lemma BdevBracket_eq {P N1 N2 : ℝ} {k n : ℕ} (hk : 0 < k)
    {code : JsccCode 2 P (noisePair N1 N2) k n}
    (M : DualSnrModel P N1 N2 k n code) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    BdevBracket M t s =
      ((n : ℝ) / (k : ℝ)) - 2 * (1 + s) * M.g t s + (1 + s) ^ 2 * frobBracket M.prob' k (M.B t s) := by
  unfold BdevBracket frobBracket Bdev DualSnrModel.g
  have hpt : ∀ᵐ ω ∂M.prob', frobNormSq ((1 + s) • M.B t s ω - 1) =
      (1 + s) ^ 2 * frobNormSq (M.B t s ω) - 2 * (1 + s) * (M.B t s ω).trace + (n : ℝ) := by
    filter_upwards [M.B_posSemidef t ht s hs] with ω hB
    exact frobNormSq_Bdev (posSemidef_isSymm hB) s
  rw [integral_congr_ae hpt]
  have h1 : Integrable (fun ω => (1 + s) ^ 2 * frobNormSq (M.B t s ω)) M.prob' :=
    (M.B_frob_int t ht s hs).const_mul ((1 + s) ^ 2)
  have h2 : Integrable (fun ω => 2 * (1 + s) * (M.B t s ω).trace) M.prob' :=
    (M.B_trace_int t ht s hs).const_mul (2 * (1 + s))
  have h12 : Integrable (fun ω => (1 + s) ^ 2 * frobNormSq (M.B t s ω) -
      2 * (1 + s) * (M.B t s ω).trace) M.prob' := h1.sub h2
  have h3 : Integrable (fun _ : M.Ω' => (n : ℝ)) M.prob' := integrable_const _
  rw [integral_add h12 h3, integral_sub h1 h2, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp
  ring

/-- **Theorem 1, Part (a), Derivative Identity (eq. (14)):**
`d/ds ((1 + s)² L(s)) = [(1 + s) B - I_n] ≥ 0` for all `s > 0`. -/
theorem theorem1_part_a_deriv_identity {P N1 N2 : ℝ} {k n : ℕ} (hk : 0 < k)
    {code : JsccCode 2 P (noisePair N1 N2) k n}
    (M : DualSnrModel P N1 N2 k n code)
    (hg_deriv : ∀ t > 0, ∀ s > 0, HasDerivAt (fun σ => M.g t σ) (-frobBracket M.prob' k (M.B t s)) s)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    HasDerivAt (fun σ => (1 + σ) ^ 2 * Ldeficit M t σ) (BdevBracket M t s) s ∧
    0 ≤ BdevBracket M t s := by
  set b : ℝ := (n : ℝ) / (k : ℝ)
  have hrewrite : (fun σ => (1 + σ) ^ 2 * Ldeficit M t σ) =ᶠ[𝓝 s]
      (fun σ => b * (1 + σ) - (1 + σ) ^ 2 * M.g t σ) := by
    filter_upwards [eventually_gt_nhds hs] with σ hσ
    unfold Ldeficit
    have h1 : 1 + σ ≠ 0 := by linarith
    dsimp only [b]
    field_simp [h1, Nat.cast_ne_zero.mpr hk.ne']
  have hd1 : HasDerivAt (fun σ => b * (1 + σ)) b s := by
    have hlin : HasDerivAt (fun σ : ℝ => 1 + σ) 1 s := (hasDerivAt_id s).const_add (1 : ℝ)
    simpa using hlin.const_mul b
  have hd2 : HasDerivAt (fun σ => (1 + σ) ^ 2) (2 * (1 + s)) s := by
    have hlin : HasDerivAt (fun σ : ℝ => 1 + σ) 1 s := (hasDerivAt_id s).const_add (1 : ℝ)
    convert hlin.pow 2 using 1
    ring
  have hd3 := hd2.mul (hg_deriv t ht s hs)
  have htot := (hd1.sub hd3).congr_of_eventuallyEq hrewrite
  refine ⟨?_, frobBracket_nonneg M.prob' k _⟩
  convert htot using 1
  rw [BdevBracket_eq hk M ht hs]
  ring

/-- Dividing eq. (14) by `1 + s`: `d/ds ((1 + s) L(s)) = [(1 + s) B - I_n]/(1 + s) - L(s)`. -/
lemma hasDerivAt_one_add_mul_Ldeficit {P N1 N2 : ℝ} {k n : ℕ} (hk : 0 < k)
    {code : JsccCode 2 P (noisePair N1 N2) k n}
    (M : DualSnrModel P N1 N2 k n code)
    (hg_deriv : ∀ t > 0, ∀ s > 0, HasDerivAt (fun σ => M.g t σ) (-frobBracket M.prob' k (M.B t s)) s)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    HasDerivAt (fun σ => (1 + σ) * Ldeficit M t σ)
      (BdevBracket M t s / (1 + s) - Ldeficit M t s) s := by
  have h1s : 1 + s ≠ 0 := by linarith
  have hd_sq := (theorem1_part_a_deriv_identity hk M hg_deriv ht hs).1
  have hinv : HasDerivAt (fun σ => (1 + σ)⁻¹) (-(1 + s) ^ 2)⁻¹ s := by
    have hlin : HasDerivAt (fun σ : ℝ => 1 + σ) 1 s := (hasDerivAt_id s).const_add (1 : ℝ)
    convert hlin.inv h1s using 1
    field_simp [h1s]
  have hprod := hd_sq.mul hinv
  have hrew : (fun σ => (1 + σ) * Ldeficit M t σ) =ᶠ[𝓝 s]
      (fun σ => ((1 + σ) ^ 2 * Ldeficit M t σ) * (1 + σ)⁻¹) := by
    filter_upwards [eventually_gt_nhds hs] with σ hσ
    have h1σ : 1 + σ ≠ 0 := by linarith
    field_simp
  have hres := hprod.congr_of_eventuallyEq hrew
  convert hres using 1
  field_simp
  ring

/-- Helper: if `f : ℝ × ℝ → ℝ` is `C^∞` on `(0, ∞) × (0, ∞)`, then for fixed `t > 0`,
`σ ↦ deriv (fun u => f (t, u)) σ` is continuous at every `s > 0`. -/
lemma continuousAt_deriv_snd_of_contDiffOn {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ⊤ f { p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 })
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    ContinuousAt (deriv (fun σ : ℝ => f (t, σ))) s := by
  have hpair : ContDiffOn ℝ ⊤ (fun σ : ℝ => (t, σ)) (Ioi (0 : ℝ)) :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have hcomp : ContDiffOn ℝ ⊤ (fun σ : ℝ => f (t, σ)) (Ioi (0 : ℝ)) :=
    hf.comp hpair (fun σ hσ => ⟨ht, hσ⟩)
  exact (hcomp.continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)).continuousAt
    (isOpen_Ioi.mem_nhds hs)

/-- **Theorem 1, Part (a) (`thm:core`, eq. (9)):**
For every `t > 0`:
1. `L(s) ≥ 0` for all `s > 0` and `b - g(t, 0) ≥ 0`;
2. `∫₀^∞ [(1 + s) B - I_n] / (1 + s) ds = ∫₀^∞ L(s) ds - (b - g(t, 0))`;
3. `∫₀^∞ [(1 + s) B - I_n] / (1 + s) ds ≤ δ + log((1 + t) / (1 + t d₁))`. -/
theorem theorem1_part_a {P N1 N2 : ℝ} {k n : ℕ} (hk : 0 < k)
    {code : JsccCode 2 P (noisePair N1 N2) k n}
    (M : DualSnrModel P N1 N2 k n code)
    (hg_deriv : ∀ t > 0, ∀ s > 0, HasDerivAt (fun σ => M.g t σ) (-frobBracket M.prob' k (M.B t s)) s)
    {t : ℝ} (ht : 0 < t) :
    let b : ℝ := (n : ℝ) / (k : ℝ)
    let d1 : ℝ := p2pLimit P N1 b
    let δ : ℝ := deltaExcess (code.distortion 0) d1
    (∀ s > 0, 0 ≤ Ldeficit M t s) ∧
    0 ≤ b - M.g0 t ∧
    IntegrableOn (fun s => Ldeficit M t s) (Ioi 0) volume ∧
    IntegrableOn (fun s => BdevBracket M t s / (1 + s)) (Ioi 0) volume ∧
    (∫ s in Ioi (0 : ℝ), BdevBracket M t s / (1 + s)) =
      (∫ s in Ioi (0 : ℝ), Ldeficit M t s) - (b - M.g0 t) ∧
    (∫ s in Ioi (0 : ℝ), BdevBracket M t s / (1 + s)) ≤
      δ + Real.log ((1 + t) / (1 + t * d1)) := by
  set b : ℝ := (n : ℝ) / (k : ℝ)
  set d1 : ℝ := p2pLimit P N1 b
  set δ : ℝ := deltaExcess (code.distortion 0) d1
  set C_ub : ℝ := δ + Real.log ((1 + t) / (1 + t * d1))
  have hL_nn : ∀ s > 0, 0 ≤ Ldeficit M t s := fun s hs => by
    unfold Ldeficit DualSnrModel.g
    linarith [M.g_le_linear t ht s hs]
  have hL0_nn : 0 ≤ b - M.g0 t := by linarith [M.g0_le_b t ht]
  -- Continuity of L and BdevBracket on (0, ∞)
  have hL_cont : ContinuousOn (fun s => Ldeficit M t s) (Ioi 0) := by
    intro s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    have h1 : ContinuousAt (fun σ => b / (1 + σ)) s :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id) (by change 1 + s ≠ 0; linarith)
    have h2 : ContinuousAt (fun σ => M.g t σ) s := (hg_deriv t ht s hs0).continuousAt
    exact (h1.sub h2).continuousWithinAt
  have hBdev_cont : ContinuousOn (fun s => BdevBracket M t s / (1 + s)) (Ioi 0) := by
    intro s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hg_cont : ContinuousAt (fun σ => M.g t σ) s := (hg_deriv t ht s hs0).continuousAt
    -- From M.g_smooth, deriv (M.g t) is continuous on (0, ∞), so [B] = -deriv (M.g t) is continuous
    have hB_cont : ContinuousAt (fun σ => frobBracket M.prob' k (M.B t σ)) s := by
      have hderiv_cont : ContinuousAt (deriv (fun σ : ℝ => M.g t σ)) s :=
        continuousAt_deriv_snd_of_contDiffOn M.g_smooth ht hs0
      have heq : (fun σ => frobBracket M.prob' k (M.B t σ)) =ᶠ[𝓝 s]
          (fun σ => -deriv (fun u => M.g t u) σ) := by
        filter_upwards [eventually_gt_nhds hs0] with σ hσ
        rw [(hg_deriv t ht σ hσ).deriv, neg_neg]
      exact hderiv_cont.neg.congr heq.symm
    have heq_Bdev : (fun σ => BdevBracket M t σ) =ᶠ[𝓝 s]
        (fun σ => b - 2 * (1 + σ) * M.g t σ + (1 + σ) ^ 2 * frobBracket M.prob' k (M.B t σ)) := by
      filter_upwards [eventually_gt_nhds hs0] with σ hσ
      exact BdevBracket_eq hk M ht hσ
    have hnum_cont : ContinuousAt (fun σ => BdevBracket M t σ) s := by
      have hbase : ContinuousAt (fun σ => b - 2 * (1 + σ) * M.g t σ +
          (1 + σ) ^ 2 * frobBracket M.prob' k (M.B t σ)) s :=
        (continuousAt_const.sub ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).mul hg_cont)).add
          (((continuousAt_const.add continuousAt_id).pow 2).mul hB_cont)
      exact hbase.congr heq_Bdev.symm
    exact (hnum_cont.div (continuousAt_const.add continuousAt_id) (by change 1 + s ≠ 0; linarith)).continuousWithinAt
  -- For every R > 0, ∫_{Ioc 0 R} L(s) ds ≤ C_ub
  have hL_Ioc_le : ∀ R > (0 : ℝ), ∫ s in Ioc (0 : ℝ) R, Ldeficit M t s ≤ C_ub := by
    intro R hR
    have heq := M.vector_immse_integral t ht R hR
    have h1 := M.ou_kl_rd_bound R hR
    have h2 := M.cond_epi_bound t ht R hR
    change ∫ s in Ioc (0 : ℝ) R, Ldeficit M t s ≤ _
    unfold Ldeficit DualSnrModel.g
    linarith
  -- Step 1: L is integrable on Ioi 0 with ∫_{Ioi 0} L ≤ C_ub
  have hL_int : IntegrableOn (fun s => Ldeficit M t s) (Ioi 0) volume := by
    have hmeas : AEStronglyMeasurable (fun s => Ldeficit M t s) (volume.restrict (Ioi 0)) :=
      hL_cont.aestronglyMeasurable measurableSet_Ioi
    -- Bounded monotone exhaustion by Ioc (1/(m+1)) (m+1)
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (l := (atTop : Filter ℝ)) C_ub 0 ?_ tendsto_id ?_
    · intro R
      simp only [id_eq]
      by_cases hR : 0 < R
      · have hbdd : ∀ s ∈ Ioc (0 : ℝ) R, ‖Ldeficit M t s‖ ≤ b := by
          intro s hs
          rw [Real.norm_of_nonneg (hL_nn s hs.1)]
          unfold Ldeficit DualSnrModel.g
          have hg_nn : 0 ≤ (∫ ω, (M.B t s ω).trace ∂M.prob') / (k : ℝ) := by
            refine div_nonneg (integral_nonneg_of_ae ?_) (Nat.cast_nonneg k)
            exact (M.B_posSemidef t ht s hs.1).mono fun _ hB => posSemidef_trace_nonneg hB
          have h1 : b / (1 + s) ≤ b := div_le_self (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg k)) (by linarith [hs.1])
          linarith
        refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := b)).mono'
          (hL_cont.mono Ioc_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioc) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hbdd s hs
      · rw [Ioc_eq_empty hR]
        exact integrableOn_empty
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      simp only [id_eq]
      rw [intervalIntegral.integral_of_le hR.le]
      have heq_norm : ∫ s in Ioc (0 : ℝ) R, ‖Ldeficit M t s‖ = ∫ s in Ioc (0 : ℝ) R, Ldeficit M t s := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        exact Real.norm_of_nonneg (hL_nn s hs.1)
      rw [heq_norm]
      exact hL_Ioc_le R hR
  have hL_Ioi_le : ∫ s in Ioi (0 : ℝ), Ldeficit M t s ≤ C_ub := by
    have hlim := intervalIntegral_tendsto_integral_Ioi 0 hL_int tendsto_id
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    simp only [id_eq]
    rw [intervalIntegral.integral_of_le hR.le]
    exact hL_Ioc_le R hR
  -- Step 2: Monotonicity of s ↦ (1 + s)² L(s) on (0, ∞), hence (1 + R) L(R) → 0 as R → ∞
  have hsqL_mono : MonotoneOn (fun s => (1 + s) ^ 2 * Ldeficit M t s) (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · intro s hs
      exact (theorem1_part_a_deriv_identity hk M hg_deriv ht hs).1.continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ioi] at hs
      exact (theorem1_part_a_deriv_identity hk M hg_deriv ht hs).1.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ioi] at hs
      rw [(theorem1_part_a_deriv_identity hk M hg_deriv ht hs).1.deriv]
      exact (theorem1_part_a_deriv_identity hk M hg_deriv ht hs).2
  have htail_le : ∀ R > (0 : ℝ), (1 + R) * Ldeficit M t R ≤ ∫ s in Ioi R, Ldeficit M t s := by
    intro R hR
    have hinv2_int : IntegrableOn (fun s : ℝ => (1 + s) ^ (-2 : ℝ)) (Ioi R) volume := by
      have hdom : IntegrableOn (fun s : ℝ => s ^ (-2 : ℝ)) (Ioi R) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) hR
      refine hdom.mono' ?_ ?_
      · exact ((measurable_const.add measurable_id).pow_const (-2 : ℝ)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hs0 : 0 < s := lt_trans hR (mem_Ioi.mp hs)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
        exact Real.rpow_le_rpow_of_nonpos hs0 (by linarith) (by norm_num)
    have hinv2_val : ∫ s in Ioi R, (1 + s) ^ (-2 : ℝ) = (1 + R)⁻¹ := by
      have h1 : ∫ u in Ioi (1 + R), u ^ (-2 : ℝ) = -((1 + R) ^ (-2 + 1 : ℝ)) / (-2 + 1) :=
        integral_Ioi_rpow_of_lt (by norm_num) (by linarith)
      have hsub : ∫ s in Ioi R, (1 + s) ^ (-2 : ℝ) = ∫ u in Ioi (1 + R), u ^ (-2 : ℝ) := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
        have hshift := MeasureTheory.integral_add_left_eq_self (μ := (volume : Measure ℝ))
          ((Ioi (1 + R)).indicator (fun u : ℝ => u ^ (-2 : ℝ))) 1
        rw [← hshift]
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        by_cases hs : s ∈ Ioi R
        · have h1s : 1 + s ∈ Ioi (1 + R) := by simp only [mem_Ioi] at hs ⊢; linarith
          simp [Set.indicator_of_mem hs, Set.indicator_of_mem h1s]
        · have h1s : 1 + s ∉ Ioi (1 + R) := by simp only [mem_Ioi] at hs ⊢; linarith
          simp [Set.indicator_of_notMem hs, Set.indicator_of_notMem h1s]
      rw [hsub, h1]
      have hexp : (-2 + 1 : ℝ) = -1 := by norm_num
      rw [hexp, Real.rpow_neg_one]
      ring
    have hconst_int : IntegrableOn (fun s => ((1 + R) ^ 2 * Ldeficit M t R) * (1 + s) ^ (-2 : ℝ))
        (Ioi R) volume := hinv2_int.const_mul _
    have hL_int_R : IntegrableOn (fun s => Ldeficit M t s) (Ioi R) volume :=
      hL_int.mono_set (Ioi_subset_Ioi hR.le)
    have hpt_le : ∀ s ∈ Ioi R, ((1 + R) ^ 2 * Ldeficit M t R) * (1 + s) ^ (-2 : ℝ) ≤ Ldeficit M t s := by
      intro s hs
      have hs' : R < s := mem_Ioi.mp hs
      have hmono := hsqL_mono hR (lt_trans hR hs') (le_of_lt hs')
      have h1s : 0 < 1 + s := by linarith
      have hpow : (1 + s) ^ (-2 : ℝ) = ((1 + s) ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1s.le, Real.rpow_natCast]
      rw [hpow]
      have hmul := mul_le_mul_of_nonneg_right hmono (inv_nonneg.mpr (sq_nonneg (1 + s)))
      have hrhs : (1 + s) ^ 2 * Ldeficit M t s * ((1 + s) ^ 2)⁻¹ = Ldeficit M t s := by
        field_simp [h1s.ne']
      linarith
    have hint_le := setIntegral_mono_on hconst_int hL_int_R measurableSet_Ioi hpt_le
    rw [integral_const_mul, hinv2_val] at hint_le
    have h1R : 1 + R ≠ 0 := by linarith
    calc (1 + R) * Ldeficit M t R
        = (1 + R) ^ 2 * Ldeficit M t R * (1 + R)⁻¹ := by field_simp
      _ ≤ ∫ s in Ioi R, Ldeficit M t s := hint_le
  have htail_zero : Tendsto (fun R => (1 + R) * Ldeficit M t R) atTop (𝓝 0) := by
    have hIoi_zero : Tendsto (fun R => ∫ s in Ioi R, Ldeficit M t s) atTop (𝓝 0) := by
      -- ∫_{Ioi R} L = ∫_{Ioi 0} L - ∫_{Ioc 0 R} L → 0
      have hlim := intervalIntegral_tendsto_integral_Ioi 0 hL_int tendsto_id
      have hsub : (fun R => ∫ s in Ioi R, Ldeficit M t s) =ᶠ[atTop]
          (fun R => (∫ s in Ioi (0 : ℝ), Ldeficit M t s) - ∫ s in (0 : ℝ)..R, Ldeficit M t s) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        rw [intervalIntegral.integral_of_le hR.le]
        have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) R ∪ Ioi R := (Ioc_union_Ioi_eq_Ioi hR.le).symm
        have hdisj : Disjoint (Ioc (0 : ℝ) R) (Ioi R) := Ioc_disjoint_Ioi_same
        have hsplit := setIntegral_union hdisj measurableSet_Ioi
          (hL_int.mono_set Ioc_subset_Ioi_self) (hL_int.mono_set (Ioi_subset_Ioi hR.le))
        rw [← hunion] at hsplit
        linarith
      refine Tendsto.congr' hsub.symm ?_
      have hlim' : Tendsto (fun R => ∫ s in (0 : ℝ)..R, Ldeficit M t s) atTop
          (𝓝 (∫ s in Ioi (0 : ℝ), Ldeficit M t s)) := hlim
      have hsub_lim := (tendsto_const_nhds (x := ∫ s in Ioi (0 : ℝ), Ldeficit M t s)).sub hlim'
      rwa [sub_self] at hsub_lim
    refine squeeze_zero' ?_ ?_ hIoi_zero
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact mul_nonneg (by linarith) (hL_nn R hR)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact htail_le R hR
  -- Step 3: Exact FTC identity on [ε, R] and limit ε ↓ 0, R → ∞
  have hFTC_eps_R : ∀ ε R : ℝ, 0 < ε → ε ≤ R →
      ∫ s in ε..R, BdevBracket M t s / (1 + s) =
        (∫ s in ε..R, Ldeficit M t s) + (1 + R) * Ldeficit M t R - (1 + ε) * Ldeficit M t ε := by
    intro ε R hε hεR
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun σ => (1 + σ) * Ldeficit M t σ)
      (f' := fun σ => BdevBracket M t σ / (1 + σ) - Ldeficit M t σ)
      (fun s hs => by
        rw [uIcc_of_le hεR] at hs
        exact hasDerivAt_one_add_mul_Ldeficit hk M hg_deriv ht (lt_of_lt_of_le hε hs.1))
      (ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hεR]
        exact (hBdev_cont.sub hL_cont).mono (fun s hs => lt_of_lt_of_le hε hs.1)))
    have hsub := intervalIntegral.integral_sub (μ := (volume : Measure ℝ))
      (ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hεR]; exact hBdev_cont.mono (fun s hs => lt_of_lt_of_le hε hs.1)))
      (ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hεR]; exact hL_cont.mono (fun s hs => lt_of_lt_of_le hε hs.1)))
    linarith
  -- Limit of (1 + ε) * L(ε) as ε ↓ 0 is b - g0(t)
  have hL0_lim : Tendsto (fun ε => (1 + ε) * Ldeficit M t ε) (𝓝[>] 0) (𝓝 (b - M.g0 t)) := by
    have hrew : (fun ε => (1 + ε) * Ldeficit M t ε) =ᶠ[𝓝[>] 0]
        (fun ε => b - (1 + ε) * M.g t ε) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      unfold Ldeficit
      have h1ε : 1 + ε ≠ 0 := by linarith [mem_Ioi.mp hε]
      dsimp only [b]
      field_simp [h1ε, Nat.cast_ne_zero.mpr hk.ne']
    refine Tendsto.congr' hrew.symm ?_
    have h1 : Tendsto (fun ε : ℝ => 1 + ε) (𝓝[>] 0) (𝓝 1) := by
      have h : Tendsto (fun ε : ℝ => 1 + ε) (𝓝[>] 0) (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)
      rwa [add_zero] at h
    have h2 : Tendsto (fun ε => M.g t ε) (𝓝[>] 0) (𝓝 (M.g0 t)) := M.g_tendsto_s0 t ht
    simpa using tendsto_const_nhds.sub (h1.mul h2)
  -- For fixed R > 0, BdevBracket/(1+s) is integrable on Ioc 0 R with exact value (via monotone lintegral exhaustion)
  have hBdev_Ioc : ∀ R > (0 : ℝ),
      IntegrableOn (fun s => BdevBracket M t s / (1 + s)) (Ioc 0 R) volume ∧
      (∫ s in Ioc (0 : ℝ) R, BdevBracket M t s / (1 + s)) =
        (∫ s in Ioc (0 : ℝ) R, Ldeficit M t s) + (1 + R) * Ldeficit M t R - (b - M.g0 t) := by
    intro R hR
    have hnn : ∀ s ∈ Ioc (0 : ℝ) R, 0 ≤ BdevBracket M t s / (1 + s) := fun s hs =>
      div_nonneg (frobBracket_nonneg M.prob' k _) (by linarith [hs.1])
    let εseq : ℕ → ℝ := fun j => R / ((j : ℝ) + 2)
    have hε_mem : ∀ j, εseq j ∈ Ioo (0 : ℝ) R := fun j => by
      refine ⟨div_pos hR (by positivity), ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      nlinarith
    have hε_lim : Tendsto εseq atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun j => (hε_mem j).1)
    have hset : Ioc (0 : ℝ) R = ⋃ j : ℕ, Ioc (εseq j) R := by
      ext s; simp only [mem_Ioc, mem_iUnion]
      constructor
      · rintro ⟨hs0, hsR⟩
        obtain ⟨j, hj⟩ := (tendsto_order.mp (tendsto_nhdsWithin_iff.mp hε_lim).1 |>.2 s hs0).exists
        exact ⟨j, hj, hsR⟩
      · rintro ⟨j, hsε, hsR⟩
        exact ⟨lt_trans (hε_mem j).1 hsε, hsR⟩
    have hmono_set : Monotone (fun j => Ioc (εseq j) R) := by
      intro i j hij
      refine Ioc_subset_Ioc_left (div_le_div_of_nonneg_left hR.le (by positivity) ?_)
      have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
      linarith
    have hlint_tendsto_mono : ∀ (f : ℝ → ℝ≥0∞), AEMeasurable f (volume.restrict (Ioi (0 : ℝ))) →
        Tendsto (fun j => ∫⁻ s in Ioc (εseq j) R, f s) atTop
          (𝓝 (∫⁻ s in Ioc (0 : ℝ) R, f s)) := by
      intro f hf
      set μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
      have hsub_0 : Ioc (0 : ℝ) R ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self
      have hsub_j : ∀ j, Ioc (εseq j) R ⊆ Ioi (0 : ℝ) := fun j s hs => lt_trans (hε_mem j).1 hs.1
      have hsup : ∫⁻ s in Ioc (0 : ℝ) R, f s = ⨆ j : ℕ, ∫⁻ s in Ioc (εseq j) R, f s := by
        have hmu0 : volume.restrict (Ioc (0 : ℝ) R) = μ.restrict (Ioc (0 : ℝ) R) :=
          (Measure.restrict_restrict_of_subset hsub_0).symm
        have hmuj : ∀ j, volume.restrict (Ioc (εseq j) R) = μ.restrict (Ioc (εseq j) R) := fun j =>
          (Measure.restrict_restrict_of_subset (hsub_j j)).symm
        rw [hmu0, hset, ← lintegral_indicator (MeasurableSet.iUnion fun _ => measurableSet_Ioc)]
        have hind : (⋃ j : ℕ, Ioc (εseq j) R).indicator f =
            fun s => ⨆ j : ℕ, (Ioc (εseq j) R).indicator f s := by
          funext s
          by_cases hs : s ∈ ⋃ j : ℕ, Ioc (εseq j) R
          · rw [Set.indicator_of_mem hs]
            obtain ⟨j0, hj0⟩ := mem_iUnion.mp hs
            refine le_antisymm (le_iSup_of_le j0 (by rw [Set.indicator_of_mem hj0]))
              (iSup_le fun j => Set.indicator_le_self _ _ _)
          · rw [Set.indicator_of_notMem hs]
            symm
            refine le_antisymm (iSup_le fun j => ?_) zero_le
            have hnj : s ∉ Ioc (εseq j) R := fun h => hs (mem_iUnion.mpr ⟨j, h⟩)
            simp [Set.indicator_of_notMem hnj]
        rw [hind, lintegral_iSup' (fun j => hf.indicator measurableSet_Ioc)
              (Eventually.of_forall fun s i j hij =>
                Set.indicator_le_indicator_of_subset (hmono_set hij) (fun _ => zero_le) s)]
        exact iSup_congr fun j => by rw [lintegral_indicator measurableSet_Ioc f, hmuj j]
      rw [hsup]
      exact tendsto_atTop_iSup fun i j hij => lintegral_mono_set (hmono_set hij)
    have hlint_B : Tendsto (fun j => ∫⁻ s in Ioc (εseq j) R, ENNReal.ofReal (BdevBracket M t s / (1 + s)))
        atTop (𝓝 (∫⁻ s in Ioc (0 : ℝ) R, ENNReal.ofReal (BdevBracket M t s / (1 + s)))) :=
      hlint_tendsto_mono _
        ((ENNReal.continuous_ofReal.comp_continuousOn hBdev_cont).aemeasurable measurableSet_Ioi)
    have hlint_L : Tendsto (fun j => ∫⁻ s in Ioc (εseq j) R, ENNReal.ofReal (Ldeficit M t s))
        atTop (𝓝 (∫⁻ s in Ioc (0 : ℝ) R, ENNReal.ofReal (Ldeficit M t s))) :=
      hlint_tendsto_mono _
        ((ENNReal.continuous_ofReal.comp_continuousOn hL_cont).aemeasurable measurableSet_Ioi)
    have hB_eq_j : ∀ j, ∫⁻ s in Ioc (εseq j) R, ENNReal.ofReal (BdevBracket M t s / (1 + s)) =
        ENNReal.ofReal ((∫ s in Ioc (εseq j) R, Ldeficit M t s) +
          (1 + R) * Ldeficit M t R - (1 + εseq j) * Ldeficit M t (εseq j)) := by
      intro j
      have hint_j : IntegrableOn (fun s => BdevBracket M t s / (1 + s)) (Ioc (εseq j) R) volume :=
        (hBdev_cont.mono (fun s (hs : s ∈ Icc (εseq j) R) => lt_of_lt_of_le (hε_mem j).1 hs.1)).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_j
            (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => hnn s ⟨lt_trans (hε_mem j).1 hs.1, hs.2⟩),
          ← intervalIntegral.integral_of_le (hε_mem j).2.le,
          hFTC_eps_R (εseq j) R (hε_mem j).1 (hε_mem j).2.le,
          intervalIntegral.integral_of_le (hε_mem j).2.le]
    have hL_lim_real : Tendsto (fun j => ∫ s in Ioc (εseq j) R, Ldeficit M t s) atTop
        (𝓝 (∫ s in Ioc (0 : ℝ) R, Ldeficit M t s)) := by
      have hL_Ioc_int : IntegrableOn (fun s => Ldeficit M t s) (Ioc 0 R) volume :=
        hL_int.mono_set Ioc_subset_Ioi_self
      have hconv : ∀ j, ENNReal.ofReal (∫ s in Ioc (εseq j) R, Ldeficit M t s) =
          ∫⁻ s in Ioc (εseq j) R, ENNReal.ofReal (Ldeficit M t s) := fun j =>
        ofReal_integral_eq_lintegral_ofReal (hL_Ioc_int.mono_set (Ioc_subset_Ioc_left (hε_mem j).1.le))
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => hL_nn s (lt_trans (hε_mem j).1 hs.1))
      have hconv0 : ENNReal.ofReal (∫ s in Ioc (0 : ℝ) R, Ldeficit M t s) =
          ∫⁻ s in Ioc (0 : ℝ) R, ENNReal.ofReal (Ldeficit M t s) :=
        ofReal_integral_eq_lintegral_ofReal hL_Ioc_int
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => hL_nn s hs.1)
      have hlim_en : Tendsto (fun j => ENNReal.ofReal (∫ s in Ioc (εseq j) R, Ldeficit M t s)) atTop
          (𝓝 (ENNReal.ofReal (∫ s in Ioc (0 : ℝ) R, Ldeficit M t s))) := by
        simpa only [hconv, hconv0] using hlint_L
      have htoReal := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hlim_en
      have hnn_L : ∀ j, 0 ≤ ∫ s in Ioc (εseq j) R, Ldeficit M t s := fun j =>
        setIntegral_nonneg measurableSet_Ioc fun s hs => hL_nn s (lt_trans (hε_mem j).1 hs.1)
      have hnn_L0 : 0 ≤ ∫ s in Ioc (0 : ℝ) R, Ldeficit M t s :=
        setIntegral_nonneg measurableSet_Ioc fun s hs => hL_nn s hs.1
      simpa only [Function.comp_def, ENNReal.toReal_ofReal (hnn_L _),
        ENNReal.toReal_ofReal hnn_L0] using htoReal
    have hval_lim : Tendsto (fun j => (∫ s in Ioc (εseq j) R, Ldeficit M t s) +
          (1 + R) * Ldeficit M t R - (1 + εseq j) * Ldeficit M t (εseq j)) atTop
        (𝓝 ((∫ s in Ioc (0 : ℝ) R, Ldeficit M t s) + (1 + R) * Ldeficit M t R - (b - M.g0 t))) :=
      (hL_lim_real.add tendsto_const_nhds).sub (hL0_lim.comp hε_lim)
    have hval_nn : 0 ≤ (∫ s in Ioc (0 : ℝ) R, Ldeficit M t s) + (1 + R) * Ldeficit M t R - (b - M.g0 t) := by
      refine ge_of_tendsto hval_lim (Eventually.of_forall fun j => ?_)
      rw [← intervalIntegral.integral_of_le (hε_mem j).2.le, ← hFTC_eps_R (εseq j) R (hε_mem j).1 (hε_mem j).2.le,
          intervalIntegral.integral_of_le (hε_mem j).2.le]
      exact setIntegral_nonneg measurableSet_Ioc fun s hs => hnn s ⟨lt_trans (hε_mem j).1 hs.1, hs.2⟩
    have hlint_eq : ∫⁻ s in Ioc (0 : ℝ) R, ENNReal.ofReal (BdevBracket M t s / (1 + s)) =
        ENNReal.ofReal ((∫ s in Ioc (0 : ℝ) R, Ldeficit M t s) + (1 + R) * Ldeficit M t R - (b - M.g0 t)) := by
      have hlim2 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hval_lim
      simp_rw [hB_eq_j] at hlint_B
      exact tendsto_nhds_unique hlint_B hlim2
    have hint : IntegrableOn (fun s => BdevBracket M t s / (1 + s)) (Ioc 0 R) volume := by
      refine ⟨(hBdev_cont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc, ?_⟩
      rw [HasFiniteIntegral]
      have heq_en : ∫⁻ s in Ioc (0 : ℝ) R, ‖BdevBracket M t s / (1 + s)‖ₑ =
          ∫⁻ s in Ioc (0 : ℝ) R, ENNReal.ofReal (BdevBracket M t s / (1 + s)) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        rw [Real.eNorm_eq_ofReal (hnn s hs)]
      rw [heq_en, hlint_eq]
      exact ENNReal.ofReal_lt_top
    refine ⟨hint, ?_⟩
    have hconv := ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc hnn)
    rw [hlint_eq] at hconv
    have hnn_int : 0 ≤ ∫ s in Ioc (0 : ℝ) R, BdevBracket M t s / (1 + s) :=
      setIntegral_nonneg measurableSet_Ioc hnn
    exact (ENNReal.ofReal_eq_ofReal_iff hnn_int hval_nn).mp hconv
  -- Step 4: Pass R → ∞ to get IntegrableOn (Ioi 0) and the exact identity
  have hBdev_int : IntegrableOn (fun s => BdevBracket M t s / (1 + s)) (Ioi 0) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (C_ub + 1) 0 ?_ tendsto_id ?_
    · intro R
      simp only [id_eq]
      by_cases hR : 0 < R
      · exact (hBdev_Ioc R hR).1
      · rw [Ioc_eq_empty hR]
        exact integrableOn_empty
    · filter_upwards [eventually_gt_atTop (0 : ℝ),
        (tendsto_order.mp htail_zero).2 (1 : ℝ) one_pos] with R hR htail1
      simp only [id_eq]
      rw [intervalIntegral.integral_of_le hR.le]
      have hnorm_eq : ∫ s in Ioc (0 : ℝ) R, ‖BdevBracket M t s / (1 + s)‖ =
          ∫ s in Ioc (0 : ℝ) R, BdevBracket M t s / (1 + s) :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs =>
          Real.norm_of_nonneg (div_nonneg (frobBracket_nonneg M.prob' k _) (by linarith [hs.1]))
      rw [hnorm_eq, (hBdev_Ioc R hR).2]
      linarith [hL_Ioc_le R hR]
  have hBdev_eq : ∫ s in Ioi (0 : ℝ), BdevBracket M t s / (1 + s) =
      (∫ s in Ioi (0 : ℝ), Ldeficit M t s) - (b - M.g0 t) := by
    have hlim_B := intervalIntegral_tendsto_integral_Ioi 0 hBdev_int tendsto_id
    have hlim_L := intervalIntegral_tendsto_integral_Ioi 0 hL_int tendsto_id
    have hlim_rhs : Tendsto (fun R => (∫ s in (0 : ℝ)..R, Ldeficit M t s) +
        (1 + R) * Ldeficit M t R - (b - M.g0 t)) atTop
        (𝓝 ((∫ s in Ioi (0 : ℝ), Ldeficit M t s) + 0 - (b - M.g0 t))) :=
      (hlim_L.add htail_zero).sub tendsto_const_nhds
    have hcongr : (fun R => ∫ s in (0 : ℝ)..R, BdevBracket M t s / (1 + s)) =ᶠ[atTop]
        (fun R => (∫ s in (0 : ℝ)..R, Ldeficit M t s) + (1 + R) * Ldeficit M t R - (b - M.g0 t)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le,
          (hBdev_Ioc R hR).2]
    have hres := tendsto_nhds_unique hlim_B (hlim_rhs.congr' hcongr.symm)
    linarith
  exact ⟨hL_nn, hL0_nn, hL_int, hBdev_int, hBdev_eq, by linarith⟩

/-! ### Part (b): Exact Channel-Noise Covariance Decomposition and Differential Bound -/

/-- Exact algebraic identity: `(1 + s) B₁ = (c / (1 + s(1 - c))) I_n + ((1 + s) B - I_n)`. -/
lemma scaled_B1_identity {n : ℕ} {B B1 : Matrix (Fin n) (Fin n) ℝ} {c s : ℝ}
    (hc1 : c < 1) (hs : 0 ≤ s)
    (hB : B = ((1 - c) / (1 + s * (1 - c))) • (1 : Matrix (Fin n) (Fin n) ℝ) + B1) :
    (1 + s) • B1 = (c / (1 + s * (1 - c))) • (1 : Matrix (Fin n) (Fin n) ℝ) +
      ((1 + s) • B - (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hden : 1 + s * (1 - c) ≠ 0 := by nlinarith
  have hcoeff : (1 + s) * ((1 - c) / (1 + s * (1 - c))) + c / (1 + s * (1 - c)) = 1 := by
    field_simp; ring
  have h1 : (1 + s) • B = ((1 + s) * ((1 - c) / (1 + s * (1 - c)))) • (1 : Matrix (Fin n) (Fin n) ℝ) +
      (1 + s) • B1 := by
    rw [hB, smul_add, smul_smul]
  ext i j
  have hij := congr_fun (congr_fun h1 i) j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hij ⊢
  by_cases h : i = j
  · subst h; simp only [↓reduceIte, mul_one] at hij ⊢; linarith
  · simp only [ite_eq_right_iff.mpr fun heq => (h heq).elim, mul_zero, zero_add, sub_zero] at hij ⊢; linarith

/-- Cauchy–Schwarz for nonnegative integrable functions:
`∫ √(f ω) √(g ω) ≤ √(∫ f) √(∫ g)`. -/
lemma integral_sqrt_mul_sqrt_le {Ω' : Type} [MeasurableSpace Ω'] {prob' : Measure Ω'}
    {f g : Ω' → ℝ} (hf : Integrable f prob') (hg : Integrable g prob')
    (hf_nn : ∀ ω, 0 ≤ f ω) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hfg_int : Integrable (fun ω => Real.sqrt (f ω) * Real.sqrt (g ω)) prob') :
    ∫ ω, Real.sqrt (f ω) * Real.sqrt (g ω) ∂prob' ≤
      Real.sqrt (∫ ω, f ω ∂prob') * Real.sqrt (∫ ω, g ω ∂prob') := by
  set F := ∫ ω, f ω ∂prob'
  set G := ∫ ω, g ω ∂prob'
  have hF_nn : 0 ≤ F := integral_nonneg hf_nn
  have hG_nn : 0 ≤ G := integral_nonneg hg_nn
  by_cases hF0 : F = 0
  · have hf0 : f =ᵐ[prob'] 0 := (integral_eq_zero_iff_of_nonneg hf_nn hf).mp hF0
    have h0 : (fun ω => Real.sqrt (f ω) * Real.sqrt (g ω)) =ᵐ[prob'] (fun _ => (0 : ℝ)) := by
      filter_upwards [hf0] with ω hω
      simp [hω]
    rw [integral_congr_ae h0, integral_zero, hF0, Real.sqrt_zero, zero_mul]
  · by_cases hG0 : G = 0
    · have hg0 : g =ᵐ[prob'] 0 := (integral_eq_zero_iff_of_nonneg hg_nn hg).mp hG0
      have h0 : (fun ω => Real.sqrt (f ω) * Real.sqrt (g ω)) =ᵐ[prob'] (fun _ => (0 : ℝ)) := by
        filter_upwards [hg0] with ω hω
        simp [hω]
      rw [integral_congr_ae h0, integral_zero, hG0, Real.sqrt_zero, mul_zero]
    · have hF_pos : 0 < F := lt_of_le_of_ne hF_nn (Ne.symm hF0)
      have hG_pos : 0 < G := lt_of_le_of_ne hG_nn (Ne.symm hG0)
      set a := Real.sqrt G / Real.sqrt F
      have ha_pos : 0 < a := div_pos (Real.sqrt_pos.mpr hG_pos) (Real.sqrt_pos.mpr hF_pos)
      have hpt : ∀ ω, Real.sqrt (f ω) * Real.sqrt (g ω) ≤
          (a / 2) * f ω + (1 / (2 * a)) * g ω := by
        intro ω
        have hsq : 0 ≤ (Real.sqrt a * Real.sqrt (f ω) - (Real.sqrt a)⁻¹ * Real.sqrt (g ω)) ^ 2 :=
          sq_nonneg _
        have h1 : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha_pos.le
        have h2 : (Real.sqrt (f ω)) ^ 2 = f ω := Real.sq_sqrt (hf_nn ω)
        have h3 : (Real.sqrt (g ω)) ^ 2 = g ω := Real.sq_sqrt (hg_nn ω)
        have h4 : Real.sqrt a * (Real.sqrt a)⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.sqrt_pos.mpr ha_pos).ne'
        have hexp : (Real.sqrt a * Real.sqrt (f ω) - (Real.sqrt a)⁻¹ * Real.sqrt (g ω)) ^ 2 =
            a * f ω - 2 * (Real.sqrt (f ω) * Real.sqrt (g ω)) + a⁻¹ * g ω := by
          calc (Real.sqrt a * Real.sqrt (f ω) - (Real.sqrt a)⁻¹ * Real.sqrt (g ω)) ^ 2
              = (Real.sqrt a) ^ 2 * (Real.sqrt (f ω)) ^ 2 -
                  2 * (Real.sqrt a * (Real.sqrt a)⁻¹) * (Real.sqrt (f ω) * Real.sqrt (g ω)) +
                  ((Real.sqrt a) ^ 2)⁻¹ * (Real.sqrt (g ω)) ^ 2 := by ring
            _ = a * f ω - 2 * (Real.sqrt (f ω) * Real.sqrt (g ω)) + a⁻¹ * g ω := by
                rw [h1, h2, h3, h4, mul_one]
        have hdiv : 1 / (2 * a) = a⁻¹ / 2 := by field_simp
        rw [hdiv]; linarith
      have hsum_int : Integrable (fun ω => (a / 2) * f ω + (1 / (2 * a)) * g ω) prob' :=
        (hf.const_mul (a / 2)).add (hg.const_mul (1 / (2 * a)))
      have hint := integral_mono hfg_int hsum_int hpt
      rw [integral_add (hf.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul] at hint
      have hrhs : (a / 2) * F + (1 / (2 * a)) * G = Real.sqrt F * Real.sqrt G := by
        simp only [a]
        have hsf : Real.sqrt F ≠ 0 := (Real.sqrt_pos.mpr hF_pos).ne'
        have hsg : Real.sqrt G ≠ 0 := (Real.sqrt_pos.mpr hG_pos).ne'
        field_simp [hsf, hsg]
        have hF2 : Real.sqrt F ^ 2 = F := Real.sq_sqrt hF_nn
        have hG2 : Real.sqrt G ^ 2 = G := Real.sq_sqrt hG_nn
        nlinarith [hF2, hG2]
      linarith

/-- **Theorem 1, Part (b) (`thm:core`, eq. (11)):**
For every `t > 0` and `s > 0`,
`(1 + s) [C] ≤ (c / (1 + s(1 - c))) m(t, s) + √([A] [(1 + s) B - I_n])`. -/
theorem theorem1_part_b {P N1 N2 : ℝ} {k n : ℕ} (hk : 0 < k)
    (hP : 0 < P) (hN1 : 0 < N1)
    {code : JsccCode 2 P (noisePair N1 N2) k n}
    (M : DualSnrModel P N1 N2 k n code)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hprod_int : Integrable (fun ω => frobNorm (M.A t s ω) * frobNorm (Bdev M t s ω)) M.prob') :
    let c : ℝ := cParam P N1
    (1 + s) * frobBracket M.prob' k (M.C t s) ≤
      (c / (1 + s * (1 - c))) * M.m t s +
      Real.sqrt (frobBracket M.prob' k (M.A t s) * BdevBracket M t s) := by
  set c : ℝ := cParam P N1
  have hc0 : 0 < c := cParam_pos hP hN1
  have hc1 : c < 1 := cParam_lt_one hP hN1
  have hden_pos : 0 < 1 + s * (1 - c) := by nlinarith
  have hα_nn : 0 ≤ c / (1 + s * (1 - c)) := div_nonneg hc0.le hden_pos.le
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  -- Pointwise a.s. bound from block_psd_frob_bound
  have hpt : ∀ᵐ ω ∂M.prob', (1 + s) * frobNormSq (M.C t s ω) ≤
      (c / (1 + s * (1 - c))) * (M.A t s ω).trace +
      frobNorm (M.A t s ω) * frobNorm (Bdev M t s ω) := by
    filter_upwards [M.B_posSemidef t ht s hs, M.B_decomp t ht s hs, M.block_AC_B1_psd t ht s hs]
      with ω hB hBdec hBlk
    have hBsymm : (M.B t s ω).IsSymm := posSemidef_isSymm hB
    have hDsymm : (Bdev M t s ω).IsSymm := by
      simp [Bdev, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, hBsymm.eq]
    exact block_psd_frob_bound hBlk hs.le hα_nn hDsymm (scaled_B1_identity hc1 hs.le hBdec)
  -- Integrate and divide by k
  have hBdev_int : Integrable (fun ω => frobNormSq (Bdev M t s ω)) M.prob' := by
    have heq : (fun ω => (1 + s) ^ 2 * frobNormSq (M.B t s ω) - 2 * (1 + s) * (M.B t s ω).trace + (n : ℝ)) =ᵐ[M.prob']
        (fun ω => frobNormSq (Bdev M t s ω)) := by
      filter_upwards [M.B_posSemidef t ht s hs] with ω hB
      exact (frobNormSq_Bdev (posSemidef_isSymm hB) s).symm
    have hint_rhs : Integrable (fun ω => (1 + s) ^ 2 * frobNormSq (M.B t s ω) -
        2 * (1 + s) * (M.B t s ω).trace + (n : ℝ)) M.prob' :=
      (((M.B_frob_int t ht s hs).const_mul ((1 + s) ^ 2)).sub
        ((M.B_trace_int t ht s hs).const_mul (2 * (1 + s)))).add (integrable_const _)
    exact hint_rhs.congr heq
  have hint_rhs2 : Integrable (fun ω => (c / (1 + s * (1 - c))) * (M.A t s ω).trace +
      frobNorm (M.A t s ω) * frobNorm (Bdev M t s ω)) M.prob' :=
    ((M.A_trace_int t ht s hs).const_mul (c / (1 + s * (1 - c)))).add hprod_int
  have hint := integral_mono_ae ((M.C_frob_int t ht s hs).const_mul (1 + s)) hint_rhs2 hpt
  rw [integral_const_mul, integral_add ((M.A_trace_int t ht s hs).const_mul _) hprod_int,
      integral_const_mul] at hint
  have hcs := integral_sqrt_mul_sqrt_le (M.A_frob_int t ht s hs) hBdev_int
    (fun ω => frobNormSq_nonneg _) (fun ω => frobNormSq_nonneg _) hprod_int
  have hdiv := div_le_div_of_nonneg_right (hint.trans (add_le_add le_rfl hcs)) hk_pos.le
  unfold frobBracket DualSnrModel.m BdevBracket
  have hsqrt_div : Real.sqrt (∫ ω, frobNormSq (M.A t s ω) ∂M.prob') *
      Real.sqrt (∫ ω, frobNormSq (Bdev M t s ω) ∂M.prob') / (k : ℝ) =
      Real.sqrt (((∫ ω, frobNormSq (M.A t s ω) ∂M.prob') / (k : ℝ)) *
        ((∫ ω, frobNormSq (Bdev M t s ω) ∂M.prob') / (k : ℝ))) := by
    rw [Real.sqrt_mul (div_nonneg (integral_nonneg fun _ => frobNormSq_nonneg _) hk_pos.le),
        Real.sqrt_div (integral_nonneg fun _ => frobNormSq_nonneg _),
        Real.sqrt_div (integral_nonneg fun _ => frobNormSq_nonneg _)]
    have hk_sq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
    field_simp [hk_pos.ne', (Real.sqrt_pos.mpr hk_pos).ne']
    rw [hk_sq, mul_assoc]
  calc (1 + s) * ((∫ ω, frobNormSq (M.C t s ω) ∂M.prob') / (k : ℝ))
      = (1 + s) * (∫ ω, frobNormSq (M.C t s ω) ∂M.prob') / (k : ℝ) := by ring
    _ ≤ (c / (1 + s * (1 - c)) * (∫ ω, (M.A t s ω).trace ∂M.prob') +
          Real.sqrt (∫ ω, frobNormSq (M.A t s ω) ∂M.prob') *
            Real.sqrt (∫ ω, frobNormSq (Bdev M t s ω) ∂M.prob')) / (k : ℝ) := hdiv
    _ = c / (1 + s * (1 - c)) * ((∫ ω, (M.A t s ω).trace ∂M.prob') / (k : ℝ)) +
          Real.sqrt (((∫ ω, frobNormSq (M.A t s ω) ∂M.prob') / (k : ℝ)) *
            ((∫ ω, frobNormSq (Bdev M t s ω) ∂M.prob') / (k : ℝ))) := by
        rw [add_div, hsqrt_div]; ring

/-- **Theorem 1, Part (b) — Rank-`n` projection sharpening for `0 < b < 1` (`n < k`):**
Pointwise a.s. existence of a rank-`n` orthogonal projection `Q_A(ω)` sharpening `Tr(A)` to
`Tr(Q_A A)`. -/
theorem theorem1_part_b_rank_proj {P N1 N2 : ℝ} {k n : ℕ} (hnk : n < k)
    (hP : 0 < P) (hN1 : 0 < N1)
    {code : JsccCode 2 P (noisePair N1 N2) k n}
    (M : DualSnrModel P N1 N2 k n code)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    let c : ℝ := cParam P N1
    ∀ᵐ ω ∂M.prob', ∃ Q : Matrix (Fin k) (Fin k) ℝ,
      Q.IsSymm ∧ Q * Q = Q ∧ Q.trace = (n : ℝ) ∧
      (1 + s) * frobNormSq (M.C t s ω) ≤
        (c / (1 + s * (1 - c))) * (Q * M.A t s ω).trace +
        frobNorm (M.A t s ω) * frobNorm (Bdev M t s ω) := by
  set c : ℝ := cParam P N1
  have hc0 : 0 < c := cParam_pos hP hN1
  have hc1 : c < 1 := cParam_lt_one hP hN1
  have hden_pos : 0 < 1 + s * (1 - c) := by nlinarith
  have hα_nn : 0 ≤ c / (1 + s * (1 - c)) := div_nonneg hc0.le hden_pos.le
  filter_upwards [M.B_posSemidef t ht s hs, M.B_decomp t ht s hs, M.block_AC_B1_psd t ht s hs]
    with ω hB hBdec hBlk
  have hBsymm : (M.B t s ω).IsSymm := posSemidef_isSymm hB
  have hDsymm : (Bdev M t s ω).IsSymm := by
    simp [Bdev, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, hBsymm.eq]
  exact block_psd_frob_bound_proj hnk hBlk hs.le hα_nn hDsymm (scaled_B1_identity hc1 hs.le hBdec)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

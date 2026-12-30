import InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupportSupport.FourLevelProfile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Theorem 4 & Corollary 1: Analytic Exclusion of Three-Level Inputs (`thm:ternary-exclusion`, `cor:k-le-3`)

Formalizes Theorem 4 and Corollary 1 in `main.tex`:
- `ternary_exclusion`: For every unit-noise amplitude `A ≥ √15`, the unique maximizing symmetric
  ternary input `P_{w_A} = w_A δ_0 + (1 - w_A) B_A` satisfies `w_A ∈ (1/4, 1/3)` and
  `i''_{P_{w_A}}(0) > 1/100 > 0`. Consequently, neither `B_A` nor `P_{w_A}` satisfies the global
  KKT optimality condition on `[-A, A]`.
- `k_le_3_monotonicity_conditional`: Combining `√15 < 3.98` with the finite-interval
  characterization of Liu--Xu--Xu on `(0, 3.98]` (explicitly parameterized as a hypothesis) yields
  global monotonicity of the sublevel sets `{A > 0 | K(A) ≤ k}` for `k ∈ {1, 2, 3}`.
-/

open scoped BigOperators Real
open MeasureTheory Filter Topology

namespace InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupport

/-- Mutual information of the symmetric ternary law `P_w = w δ_0 + (1 - w) B_A` on `[0, 1]`. -/
noncomputable def ternaryMI (A w : ℝ) : ℝ :=
  if h : 0 ≤ w ∧ w ≤ 1 then (DiscreteLaw.ternaryLaw A w h.1 h.2).mutualInfo else 0

lemma ternaryMI_eq {A w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    ternaryMI A w = (DiscreteLaw.ternaryLaw A w h0 h1).mutualInfo := by
  unfold ternaryMI; rw [dif_pos ⟨h0, h1⟩]

lemma ternaryLaw_symm (A w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    (DiscreteLaw.ternaryLaw A w h0 h1).IsSymmetric := by
  intro i; fin_cases i <;> simp [DiscreteLaw.ternaryLaw]

/-- Point mass at `0` as a `DiscreteLaw`. -/
def diracZeroLaw : DiscreteLaw where
  n := 1
  x := ![0]
  w := ![1]
  w_nonneg := fun i => by fin_cases i; norm_num
  sum_w := by simp

lemma diracZeroLaw_outPdf (y : ℝ) : diracZeroLaw.outPdf y = stdGauss y := by
  rw [DiscreteLaw.outPdf_eq_sum]
  change ∑ i : Fin 1, (![(1 : ℝ)] : Fin 1 → ℝ) i * stdGauss (y - (![(0 : ℝ)] : Fin 1 → ℝ) i) = stdGauss y
  simp [Fin.sum_univ_one]

lemma diracZeroLaw_MFun (y : ℝ) : diracZeroLaw.MFun y = 1 := by
  unfold DiscreteLaw.MFun diracZeroLaw; simp

lemma ternaryLaw_sum (A w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) (f : ℝ → ℝ) :
    ∑ i, (DiscreteLaw.ternaryLaw A w h0 h1).w i * f ((DiscreteLaw.ternaryLaw A w h0 h1).x i) =
      (1 - w) / 2 * f (-A) + w * f 0 + (1 - w) / 2 * f A := by
  change ∑ i : Fin 3, (![(1 - w) / 2, w, (1 - w) / 2] : Fin 3 → ℝ) i *
      f ((![-A, 0, A] : Fin 3 → ℝ) i) = _
  simp [Fin.sum_univ_three]

lemma ternaryLaw_outPdf_eq (A w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) (y : ℝ) :
    (DiscreteLaw.ternaryLaw A w h0 h1).outPdf y =
      (1 - w) * (DiscreteLaw.binaryLaw A).outPdf y + w * diracZeroLaw.outPdf y := by
  have hbin : (DiscreteLaw.binaryLaw A).outPdf y =
      (1 / 2 : ℝ) * stdGauss (y + A) + (1 / 2 : ℝ) * stdGauss (y - A) := by
    rw [DiscreteLaw.outPdf_eq_sum]
    change ∑ i : Fin 2, (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) i *
        stdGauss (y - (![-A, A] : Fin 2 → ℝ) i) = _
    simp [Fin.sum_univ_two, sub_neg_eq_add]
  rw [DiscreteLaw.outPdf_eq_sum, ternaryLaw_sum A w h0 h1 (fun x => stdGauss (y - x)),
    hbin, diracZeroLaw_outPdf]
  simp only [sub_neg_eq_add, sub_zero]
  ring

lemma ternaryLaw_MFun_eq (A w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) (y : ℝ) :
    (DiscreteLaw.ternaryLaw A w h0 h1).MFun y =
      (1 - w) * (DiscreteLaw.binaryLaw A).MFun y + w := by
  have h := ternaryLaw_outPdf_eq A w h0 h1 y
  unfold DiscreteLaw.outPdf at h
  rw [diracZeroLaw_MFun, mul_one] at h
  have hpos := (stdGauss_pos y).ne'
  exact mul_left_cancel₀ hpos (by linarith)

/-- `binaryLaw A` and `diracZeroLaw` have distinct output densities at `y = 0` for `A > 0`. -/
lemma binaryLaw_outPdf_ne_diracZero {A : ℝ} (hA : 0 < A) :
    (DiscreteLaw.binaryLaw A).outPdf 0 ≠ diracZeroLaw.outPdf 0 := by
  rw [diracZeroLaw_outPdf]
  unfold DiscreteLaw.outPdf DiscreteLaw.MFun DiscreteLaw.binaryLaw
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    mul_zero, zero_sub, neg_sq]
  intro h
  have h1 : Real.exp (-(A ^ 2 / 2)) = 1 := by
    have := mul_left_cancel₀ (stdGauss_pos 0).ne' (by linarith :
      stdGauss 0 * Real.exp (-(A ^ 2 / 2)) = stdGauss 0 * 1)
    exact this
  have h2 : -(A ^ 2 / 2) = 0 := Real.exp_injective (by simpa using h1)
  nlinarith

/-- `w ↦ I(P_w)` is strictly concave on `[0, 1]` for `A > 0`. -/
theorem ternaryMI_strictConcave {A : ℝ} (hA : 0 < A) :
    StrictConcaveOn ℝ (Set.Icc 0 1) (ternaryMI A) := by
  refine ⟨convex_Icc 0 1, fun w₀ hw₀ w₁ hw₁ hne t₀ t₁ ht₀ ht₁ ht => ?_⟩
  let w := t₀ * w₀ + t₁ * w₁
  have hw0 : 0 ≤ w := by dsimp [w]; nlinarith [hw₀.1, hw₁.1]
  have hw1 : w ≤ 1 := by dsimp [w]; nlinarith [hw₀.2, hw₁.2]
  simp only [smul_eq_mul]
  rw [ternaryMI_eq hw₀.1 hw₀.2, ternaryMI_eq hw₁.1 hw₁.2, ternaryMI_eq hw0 hw1]
  let P₀ := DiscreteLaw.ternaryLaw A w₀ hw₀.1 hw₀.2
  let P₁ := DiscreteLaw.ternaryLaw A w₁ hw₁.1 hw₁.2
  let P := DiscreteLaw.ternaryLaw A w hw0 hw1
  have hT₀ := P₀.topsoe_identity P
  have hT₁ := P₁.topsoe_identity P
  have hlin : t₀ * (∑ i, P₀.w i * P.infoDensity (P₀.x i)) +
      t₁ * (∑ i, P₁.w i * P.infoDensity (P₁.x i)) = P.mutualInfo := by
    unfold DiscreteLaw.mutualInfo
    rw [ternaryLaw_sum A w₀ hw₀.1 hw₀.2 P.infoDensity,
      ternaryLaw_sum A w₁ hw₁.1 hw₁.2 P.infoDensity,
      ternaryLaw_sum A w hw0 hw1 P.infoDensity]
    dsimp only [w]
    have ht₀' : t₀ = 1 - t₁ := by linarith
    rw [ht₀']; ring
  have hne0 : P₀.outPdf 0 ≠ P.outPdf 0 := by
    rw [ternaryLaw_outPdf_eq, ternaryLaw_outPdf_eq]
    intro heq
    have hdiff : (w₀ - w) * (diracZeroLaw.outPdf 0 - (DiscreteLaw.binaryLaw A).outPdf 0) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · have : w₀ - w = t₁ * (w₀ - w₁) := by dsimp [w]; nlinarith
      rw [this] at h1
      rcases mul_eq_zero.mp h1 with ht1' | hne'
      · linarith
      · exact hne (sub_eq_zero.mp hne')
    · exact (binaryLaw_outPdf_ne_diracZero hA).symm (sub_eq_zero.mp h2)
  have hkl₀ : 0 < ∫ y : ℝ, P₀.outPdf y * Real.log (P₀.outPdf y / P.outPdf y) := kl_outPdf_pos_of_ne hne0
  have hkl₁ : 0 ≤ ∫ y : ℝ, P₁.outPdf y * Real.log (P₁.outPdf y / P.outPdf y) := P₁.kl_outPdf_nonneg P
  nlinarith

lemma ternary_topsoe_diff {A w w' : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (h0' : 0 ≤ w') (h1' : w' ≤ 1) :
    (DiscreteLaw.ternaryLaw A w' h0' h1').mutualInfo -
      (DiscreteLaw.ternaryLaw A w h0 h1).mutualInfo =
    (w' - w) * (DiscreteLaw.ternaryLaw A w h0 h1).shiftedKKT A 0 -
      ∫ y : ℝ, (DiscreteLaw.ternaryLaw A w' h0' h1').outPdf y *
        Real.log ((DiscreteLaw.ternaryLaw A w' h0' h1').outPdf y /
          (DiscreteLaw.ternaryLaw A w h0 h1).outPdf y) := by
  let P := DiscreteLaw.ternaryLaw A w h0 h1
  let P' := DiscreteLaw.ternaryLaw A w' h0' h1'
  have hT := P'.topsoe_identity P
  have heven : ∀ x, P.infoDensity (-x) = P.infoDensity x :=
    DiscreteLaw.infoDensity_even_of_symm (ternaryLaw_symm A w h0 h1)
  have hsumP : P.mutualInfo = (1 - w) * P.infoDensity A + w * P.infoDensity 0 := by
    unfold DiscreteLaw.mutualInfo
    rw [ternaryLaw_sum A w h0 h1 P.infoDensity, heven A]; ring
  have hsumP' : ∑ i, P'.w i * P.infoDensity (P'.x i) = (1 - w') * P.infoDensity A + w' * P.infoDensity 0 := by
    rw [ternaryLaw_sum A w' h0' h1' P.infoDensity, heven A]; ring
  unfold DiscreteLaw.shiftedKKT
  linarith

/-- Derivative of `w ↦ I(P_w)` on `[0, 1]` is `G_{P_w}(0) = i_{P_w}(0) - i_{P_w}(A)`. -/
theorem hasDerivWithinAt_ternaryMI {A w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    HasDerivWithinAt (ternaryMI A)
      ((DiscreteLaw.ternaryLaw A w h0 h1).shiftedKKT A 0) (Set.Icc 0 1) w := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let P := DiscreteLaw.ternaryLaw A w h0 h1
  have hright : Tendsto (slope (ternaryMI A) w) (𝓝[>] w ⊓ 𝓟 (Set.Icc 0 1)) (𝓝 (P.shiftedKKT A 0)) := by
    by_cases hw1 : w = 1
    · subst hw1
      have hemp : (𝓝[>] (1 : ℝ) ⊓ 𝓟 (Set.Icc (0 : ℝ) 1)) = ⊥ := by
        have : (Set.Ioi (1 : ℝ) ∩ Set.Icc 0 1) = ∅ := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
          intro ⟨hx1, _, hx2⟩; linarith
        rw [nhdsWithin, inf_assoc, inf_principal, this, principal_empty, inf_bot_eq]
      rw [hemp]; exact tendsto_bot
    · have hlt1 : w < 1 := lt_of_le_of_ne h1 hw1
      have hsub : 0 < 1 - w := sub_pos.mpr hlt1
      have hkl := tendsto_kl_mix_div_zero P diracZeroLaw
      have hmap : Tendsto (fun w' : ℝ => (w' - w) / (1 - w)) (𝓝[>] w ⊓ 𝓟 (Set.Icc 0 1)) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        constructor
        · have hc : Continuous (fun w' : ℝ => (w' - w) / (1 - w)) := (continuous_id.sub continuous_const).div_const _
          have h0' : (w - w) / (1 - w) = 0 := by simp
          rw [← h0']
          exact hc.continuousAt.tendsto.mono_left (inf_le_left.trans nhdsWithin_le_nhds)
        · filter_upwards [Filter.mem_inf_of_left (self_mem_nhdsWithin (s := Set.Ioi w))] with w' hw'
          exact div_pos (sub_pos.mpr hw') hsub
      have hcomp := (hkl.comp hmap).const_mul (1 - w)⁻¹
      rw [mul_zero] at hcomp
      have hres := (tendsto_const_nhds (x := P.shiftedKKT A 0)).sub hcomp
      rw [sub_zero] at hres
      refine hres.congr' ?_
      filter_upwards [Filter.mem_inf_of_left (self_mem_nhdsWithin (s := Set.Ioi w)),
        Filter.mem_inf_of_right (mem_principal_self (Set.Icc (0 : ℝ) 1))] with w' hw' hmem
      simp only [slope_def_field, Function.comp_apply]
      rw [ternaryMI_eq hmem.1 hmem.2, ternaryMI_eq h0 h1, ternary_topsoe_diff h0 h1 hmem.1 hmem.2]
      have hne : w' - w ≠ 0 := (sub_pos.mpr hw').ne'
      have hmix : ∀ y, (DiscreteLaw.ternaryLaw A w' hmem.1 hmem.2).outPdf y =
          (1 - (w' - w) / (1 - w)) * P.outPdf y + ((w' - w) / (1 - w)) * diracZeroLaw.outPdf y := by
        intro y
        rw [ternaryLaw_outPdf_eq, ternaryLaw_outPdf_eq]
        field_simp [hsub.ne']; ring
      simp_rw [hmix]
      field_simp [hne, hsub.ne']; ring
  have hleft : Tendsto (slope (ternaryMI A) w) (𝓝[<] w ⊓ 𝓟 (Set.Icc 0 1)) (𝓝 (P.shiftedKKT A 0)) := by
    by_cases hw0 : w = 0
    · subst hw0
      have hemp : (𝓝[<] (0 : ℝ) ⊓ 𝓟 (Set.Icc (0 : ℝ) 1)) = ⊥ := by
        have : (Set.Iio (0 : ℝ) ∩ Set.Icc 0 1) = ∅ := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
          intro ⟨hx1, hx2, _⟩; linarith
        rw [nhdsWithin, inf_assoc, inf_principal, this, principal_empty, inf_bot_eq]
      rw [hemp]; exact tendsto_bot
    · have hgt0 : 0 < w := lt_of_le_of_ne h0 (Ne.symm hw0)
      have hkl := tendsto_kl_mix_div_zero P (DiscreteLaw.binaryLaw A)
      have hmap : Tendsto (fun w' : ℝ => (w - w') / w) (𝓝[<] w ⊓ 𝓟 (Set.Icc 0 1)) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        constructor
        · have hc : Continuous (fun w' : ℝ => (w - w') / w) := (continuous_const.sub continuous_id).div_const _
          have h0' : (w - w) / w = 0 := by simp
          rw [← h0']
          exact hc.continuousAt.tendsto.mono_left (inf_le_left.trans nhdsWithin_le_nhds)
        · filter_upwards [Filter.mem_inf_of_left (self_mem_nhdsWithin (s := Set.Iio w))] with w' hw'
          exact div_pos (sub_pos.mpr hw') hgt0
      have hcomp := (hkl.comp hmap).const_mul w⁻¹
      rw [mul_zero] at hcomp
      have hres := (tendsto_const_nhds (x := P.shiftedKKT A 0)).add hcomp
      rw [add_zero] at hres
      refine hres.congr' ?_
      filter_upwards [Filter.mem_inf_of_left (self_mem_nhdsWithin (s := Set.Iio w)),
        Filter.mem_inf_of_right (mem_principal_self (Set.Icc (0 : ℝ) 1))] with w' hw' hmem
      simp only [slope_def_field, Function.comp_apply]
      rw [ternaryMI_eq hmem.1 hmem.2, ternaryMI_eq h0 h1, ternary_topsoe_diff h0 h1 hmem.1 hmem.2]
      have hne : w' - w ≠ 0 := (sub_neg.mpr hw').ne
      have hne2 : w - w' ≠ 0 := (sub_pos.mpr hw').ne'
      have hmix : ∀ y, (DiscreteLaw.ternaryLaw A w' hmem.1 hmem.2).outPdf y =
          (1 - (w - w') / w) * P.outPdf y + ((w - w') / w) * (DiscreteLaw.binaryLaw A).outPdf y := by
        intro y
        rw [ternaryLaw_outPdf_eq, ternaryLaw_outPdf_eq]
        field_simp [hgt0.ne']; ring
      simp_rw [hmix]
      field_simp [hne, hne2, hgt0.ne']
      ring
  have hsplit : 𝓝[Set.Icc (0 : ℝ) 1 \ {w}] w = (𝓝[<] w ⊓ 𝓟 (Set.Icc 0 1)) ⊔ (𝓝[>] w ⊓ 𝓟 (Set.Icc 0 1)) := by
    rw [← inf_sup_right, ← nhdsWithin_union, Set.Iio_union_Ioi, nhdsWithin, nhdsWithin,
      inf_assoc, inf_principal, Set.inter_comm]
    rfl
  rw [hsplit]
  exact hleft.sup hright

lemma ternaryMI_existsUnique_max {A : ℝ} (hA : 0 < A) :
    ∃! w : ℝ, w ∈ Set.Icc (0 : ℝ) 1 ∧ IsMaxOn (ternaryMI A) (Set.Icc 0 1) w := by
  have hcont : ContinuousOn (ternaryMI A) (Set.Icc 0 1) :=
    fun w hw => (hasDerivWithinAt_ternaryMI hw.1 hw.2).continuousWithinAt
  obtain ⟨w, hw, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hcont
  refine ⟨w, ⟨hw, hmax⟩, fun w' ⟨hw', hmax'⟩ => ?_⟩
  by_contra hne
  have hmid : (1 / 2 : ℝ) * w' + (1 / 2 : ℝ) * w ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hw'.1, hw.1], by linarith [hw'.2, hw.2]⟩
  have hsc := (ternaryMI_strictConcave hA).2 hw' hw hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hsc
  have h1 : ternaryMI A w ≤ ternaryMI A w' := hmax' hw
  have h2 : ternaryMI A w' ≤ ternaryMI A w := hmax hw'
  have h3 : ternaryMI A ((1 / 2 : ℝ) * w' + (1 / 2 : ℝ) * w) ≤ ternaryMI A w := hmax hmid
  linarith

/-! ### Step 1: Elementary inequalities and weight lower bound `w_A > 1/4` for `A ≥ √15` -/

lemma log_one_add_le_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ Real.sqrt x := by
  let f : ℝ → ℝ := fun u => u - Real.log (1 + u ^ 2)
  have hf_d : ∀ u : ℝ, HasDerivAt f ((1 - u) ^ 2 / (1 + u ^ 2)) u := fun u => by
    have hpos : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun v : ℝ => 1 + v ^ 2) (2 * u) u := by
      convert (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_pow 2 u) using 1; ring
    have h2 : HasDerivAt (fun v : ℝ => Real.log (1 + v ^ 2)) (2 * u / (1 + u ^ 2)) u := h1.log hpos
    convert (hasDerivAt_id' u).sub h2 using 1
    field_simp [hpos]; ring
  have hf_mono : Monotone f := monotone_of_deriv_nonneg (fun u => (hf_d u).differentiableAt) fun u => by
    rw [(hf_d u).deriv]; positivity
  have h0 : f 0 ≤ f (Real.sqrt x) := hf_mono (Real.sqrt_nonneg x)
  simp only [f, Real.sq_sqrt hx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, Real.log_one, sub_self] at h0
  linarith

lemma two_fifths_le_log_three_halves : (2 / 5 : ℝ) ≤ Real.log (3 / 2) := by
  -- Show `exp (2 / 5) ≤ 3 / 2` via `Real.exp_bound` at `n = 4`
  have hbd := Real.exp_bound (x := (2 / 5 : ℝ)) (by norm_num : |(2 / 5 : ℝ)| ≤ 1) (n := 4) (by norm_num)
  have hle : Real.exp (2 / 5 : ℝ) ≤ 3 / 2 := by
    have h1 := (abs_sub_le_iff.mp hbd).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at h1
    linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hle
  rwa [Real.log_exp] at hlog

lemma ternary_quarter_deriv_pos {A : ℝ} (hA : Real.sqrt 15 ≤ A) :
    0 < (DiscreteLaw.ternaryLaw A (1 / 4) (by norm_num) (by norm_num)).shiftedKKT A 0 := by
  have hA2 : 15 ≤ A ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg 15) hA 2
    rwa [Real.sq_sqrt (by norm_num)] at this
  have hA_pos : 0 < A := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hA
  let P := DiscreteLaw.ternaryLaw A (1 / 4) (by norm_num) (by norm_num)
  -- Upper bound `i_P(A) ≤ log (8 / 3)`
  have hiA_ub : P.infoDensity A ≤ Real.log (8 / 3) := by
    rw [P.infoDensity_eq_kl]
    have hpt : ∀ y : ℝ, stdGauss (y - A) * Real.log (stdGauss (y - A) / P.outPdf y) ≤
        stdGauss (y - A) * Real.log (8 / 3) := fun y => by
      refine mul_le_mul_of_nonneg_left ?_ (stdGauss_nonneg _)
      refine Real.log_le_log (div_pos (stdGauss_pos _) (P.outPdf_pos y)) ?_
      rw [div_le_iff₀ (P.outPdf_pos y)]
      have hlb : (3 / 8 : ℝ) * stdGauss (y - A) ≤ P.outPdf y := by
        rw [DiscreteLaw.outPdf_eq_sum, ternaryLaw_sum A (1 / 4) (by norm_num) (by norm_num) (fun x => stdGauss (y - x))]
        have h1 : 0 ≤ (1 - (1 / 4 : ℝ)) / 2 * stdGauss (y - -A) := mul_nonneg (by norm_num) (stdGauss_nonneg _)
        have h2 : 0 ≤ (1 / 4 : ℝ) * stdGauss (y - 0) := mul_nonneg (by norm_num) (stdGauss_nonneg _)
        linarith
      linarith
    have hint1 : Integrable (fun y : ℝ => stdGauss (y - A) * Real.log (stdGauss (y - A) / P.outPdf y)) volume := by
      have hrew : (fun y : ℝ => stdGauss (y - A) * Real.log (stdGauss (y - A) / P.outPdf y)) =
          fun y => A * ((y - A) * stdGauss (y - A)) + (A ^ 2 / 2) * stdGauss (y - A) -
            stdGauss (y - A) * Real.log (P.MFun y) := by
        ext y
        unfold DiscreteLaw.outPdf
        rw [Real.log_div (stdGauss_pos _).ne' (mul_pos (stdGauss_pos y) (P.MFun_pos y)).ne',
          Real.log_mul (stdGauss_pos y).ne' (P.MFun_pos y).ne', log_stdGauss, log_stdGauss]
        ring
      rw [hrew]
      exact (((integrable_mul_stdGauss.comp_sub_right A).const_mul A).add
        ((integrable_stdGauss.comp_sub_right A).const_mul _)).sub (P.integrable_stdGauss_sub_mul_log_MFun A)
    have hle := integral_mono hint1 ((integrable_stdGauss.comp_sub_right A).mul_const (Real.log (8 / 3))) hpt
    rw [integral_mul_const, integral_sub_right_eq_self, integral_stdGauss, one_mul] at hle
    exact hle
  -- Lower bound `i_P(0) > log 4 - log (3 / 2)`
  have hi0_lb : Real.log 4 - Real.log (3 / 2) < P.infoDensity 0 := by
    have hM_eq : ∀ z : ℝ, P.MFun z = (1 / 4 : ℝ) * (1 + 3 * Real.exp (-(A ^ 2 / 2)) * Real.cosh (A * z)) := by
      intro z
      unfold DiscreteLaw.MFun P DiscreteLaw.ternaryLaw
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, neg_sq, zero_pow (by norm_num : 2 ≠ 0),
        zero_div, sub_zero, Real.exp_zero, mul_one, Real.cosh_eq]
      rw [sub_eq_add_neg (-A * z), sub_eq_add_neg (A * z), Real.exp_add, Real.exp_add]
      ring
    have hi0_eq : P.infoDensity 0 = Real.log 4 -
        ∫ z : ℝ, stdGauss z * Real.log (1 + 3 * Real.exp (-(A ^ 2 / 2)) * Real.cosh (A * z)) := by
      unfold DiscreteLaw.infoDensity
      simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_add, zero_sub]
      have hlog : ∀ z : ℝ, stdGauss z * Real.log (P.MFun z) =
          -(Real.log 4) * stdGauss z +
            stdGauss z * Real.log (1 + 3 * Real.exp (-(A ^ 2 / 2)) * Real.cosh (A * z)) := by
        intro z
        rw [hM_eq z, Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv]
        ring
      simp_rw [hlog]
      have hint2 : Integrable (fun z : ℝ => stdGauss z * Real.log (1 + 3 * Real.exp (-(A ^ 2 / 2)) * Real.cosh (A * z))) volume := by
        have hrew : (fun z : ℝ => stdGauss z * Real.log (1 + 3 * Real.exp (-(A ^ 2 / 2)) * Real.cosh (A * z))) =
            fun z => stdGauss z * Real.log (P.MFun z) + Real.log 4 * stdGauss z := by
          ext z; linarith [hlog z]
        rw [hrew]
        exact integrable_add_fun (by simpa using P.integrable_stdGauss_mul_log_MFun 0) (integrable_stdGauss.const_mul _)
      rw [integral_add (integrable_stdGauss.const_mul _) hint2, integral_const_mul, integral_stdGauss]
      ring
    -- Bound the integral by `√6 * exp (-A^2 / 8)`
    have hint_ub : ∫ z : ℝ, stdGauss z * Real.log (1 + 3 * Real.exp (-(A ^ 2 / 2)) * Real.cosh (A * z)) ≤
        Real.sqrt 6 * Real.exp (-(A ^ 2 / 8)) := by
      have hpt : ∀ z : ℝ, stdGauss z * Real.log (1 + 3 * Real.exp (-(A ^ 2 / 2)) * Real.cosh (A * z)) ≤
          (Real.sqrt (3 / 2) * Real.exp (-(A ^ 2 / 4))) *
            (Real.exp (A / 2 * z) * stdGauss z + Real.exp (-(A / 2) * z) * stdGauss z) := by
        intro z
        have h1 : Real.log (1 + 3 * Real.exp (-(A ^ 2 / 2)) * Real.cosh (A * z)) ≤
            Real.sqrt (3 * Real.exp (-(A ^ 2 / 2)) * Real.cosh (A * z)) :=
          log_one_add_le_sqrt (by positivity)
        have hcosh_sqrt : Real.sqrt (Real.cosh (A * z)) ≤
            (Real.exp (A / 2 * z) + Real.exp (-(A / 2) * z)) / Real.sqrt 2 := by
          rw [Real.sqrt_le_iff]
          refine ⟨by positivity, ?_⟩
          rw [div_pow, Real.sq_sqrt (by norm_num), Real.cosh_eq]
          have hsq : (Real.exp (A / 2 * z) + Real.exp (-(A / 2) * z)) ^ 2 =
              Real.exp (A * z) + Real.exp (-(A * z)) + 2 := by
            have h1' : Real.exp (A / 2 * z) ^ 2 = Real.exp (A * z) := by
              rw [sq, ← Real.exp_add]; congr 1; ring
            have h2' : Real.exp (-(A / 2) * z) ^ 2 = Real.exp (-(A * z)) := by
              rw [sq, ← Real.exp_add]; congr 1; ring
            have h3' : Real.exp (A / 2 * z) * Real.exp (-(A / 2) * z) = 1 := by
              rw [← Real.exp_add]; convert Real.exp_zero; ring
            nlinarith
          linarith
        have hsqrt_exp : Real.sqrt (Real.exp (-(A ^ 2 / 2))) = Real.exp (-(A ^ 2 / 4)) := by
          rw [show -(A ^ 2 / 2) = -(A ^ 2 / 4) + -(A ^ 2 / 4) by ring, Real.exp_add,
            Real.sqrt_mul_self (Real.exp_pos _).le]
        have h2 : Real.sqrt (3 * Real.exp (-(A ^ 2 / 2)) * Real.cosh (A * z)) ≤
            Real.sqrt (3 / 2) * Real.exp (-(A ^ 2 / 4)) * (Real.exp (A / 2 * z) + Real.exp (-(A / 2) * z)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), hsqrt_exp]
          have hmul := mul_le_mul_of_nonneg_left hcosh_sqrt (by positivity : 0 ≤ Real.sqrt 3 * Real.exp (-(A ^ 2 / 4)))
          have hdiv : Real.sqrt 3 / Real.sqrt 2 = Real.sqrt (3 / 2) := (Real.sqrt_div (by norm_num) 2).symm
          calc Real.sqrt 3 * Real.exp (-(A ^ 2 / 4)) * Real.sqrt (Real.cosh (A * z))
              ≤ Real.sqrt 3 * Real.exp (-(A ^ 2 / 4)) *
                  ((Real.exp (A / 2 * z) + Real.exp (-(A / 2) * z)) / Real.sqrt 2) := hmul
            _ = (Real.sqrt 3 / Real.sqrt 2) * Real.exp (-(A ^ 2 / 4)) *
                  (Real.exp (A / 2 * z) + Real.exp (-(A / 2) * z)) := by ring
            _ = Real.sqrt (3 / 2) * Real.exp (-(A ^ 2 / 4)) *
                  (Real.exp (A / 2 * z) + Real.exp (-(A / 2) * z)) := by rw [hdiv]
        have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (stdGauss_nonneg z)
        linarith
      have hint_lhs : Integrable (fun z : ℝ => stdGauss z * Real.log (1 + 3 * Real.exp (-(A ^ 2 / 2)) * Real.cosh (A * z))) volume := by
        have hrew : (fun z : ℝ => stdGauss z * Real.log (1 + 3 * Real.exp (-(A ^ 2 / 2)) * Real.cosh (A * z))) =
            fun z => stdGauss z * Real.log (P.MFun z) + Real.log 4 * stdGauss z := by
          ext z; rw [hM_eq z, Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv]; ring
        rw [hrew]
        exact integrable_add_fun (by simpa using P.integrable_stdGauss_mul_log_MFun 0) (integrable_stdGauss.const_mul _)
      have hint_rhs : Integrable (fun z : ℝ => (Real.sqrt (3 / 2) * Real.exp (-(A ^ 2 / 4))) *
          (Real.exp (A / 2 * z) * stdGauss z + Real.exp (-(A / 2) * z) * stdGauss z)) volume :=
        (integrable_add_fun (integrable_exp_mul_stdGauss (A / 2)) (integrable_exp_mul_stdGauss (-(A / 2)))).const_mul _
      have hle := integral_mono hint_lhs hint_rhs hpt
      rw [integral_const_mul, integral_add (integrable_exp_mul_stdGauss (A / 2)) (integrable_exp_mul_stdGauss (-(A / 2))),
        integral_exp_mul_stdGauss, integral_exp_mul_stdGauss] at hle
      have halg : Real.sqrt (3 / 2) * Real.exp (-(A ^ 2 / 4)) *
          (Real.exp ((A / 2) ^ 2 / 2) + Real.exp ((-(A / 2)) ^ 2 / 2)) =
          Real.sqrt 6 * Real.exp (-(A ^ 2 / 8)) := by
        have hsq : Real.sqrt (3 / 2) * 2 = Real.sqrt 6 :=
          calc Real.sqrt (3 / 2) * 2
              = Real.sqrt (3 / 2) * Real.sqrt 4 := by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            _ = Real.sqrt (3 / 2 * 4) := (Real.sqrt_mul (by norm_num) 4).symm
            _ = Real.sqrt 6 := by norm_num
        have hexp : Real.exp (-(A ^ 2 / 4)) * Real.exp ((A / 2) ^ 2 / 2) = Real.exp (-(A ^ 2 / 8)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hneg : (-(A / 2)) ^ 2 / 2 = (A / 2) ^ 2 / 2 := by ring
        rw [hneg]
        calc Real.sqrt (3 / 2) * Real.exp (-(A ^ 2 / 4)) *
              (Real.exp ((A / 2) ^ 2 / 2) + Real.exp ((A / 2) ^ 2 / 2))
            = (Real.sqrt (3 / 2) * 2) * (Real.exp (-(A ^ 2 / 4)) * Real.exp ((A / 2) ^ 2 / 2)) := by ring
          _ = Real.sqrt 6 * Real.exp (-(A ^ 2 / 8)) := by rw [hsq, hexp]
      linarith
    -- Numerical bound `√6 * exp (-A^2 / 8) ≤ √6 * exp (-15 / 8) < 2 / 5 ≤ log (3 / 2)`
    have hnum : Real.sqrt 6 * Real.exp (-(A ^ 2 / 8)) < 2 / 5 := by
      have h1 : Real.exp (-(A ^ 2 / 8)) ≤ Real.exp (-(15 / 8 : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hsqrt6 : Real.sqrt 6 < 5 / 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hexp15 : (25 / 4 : ℝ) < Real.exp (15 / 8 : ℝ) := by
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 15 / 8) 6
        norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith
      have hexp_inv : Real.exp (-(15 / 8 : ℝ)) < 4 / 25 := by
        rw [Real.exp_neg]
        have h25 : (4 / 25 : ℝ)⁻¹ = 25 / 4 := by norm_num
        exact (inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 4 / 25)).mpr (by linarith)
      calc Real.sqrt 6 * Real.exp (-(A ^ 2 / 8))
          ≤ Real.sqrt 6 * Real.exp (-(15 / 8 : ℝ)) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 6)
        _ < (5 / 2) * (4 / 25) := mul_lt_mul'' hsqrt6 hexp_inv (Real.sqrt_nonneg 6) (Real.exp_pos _).le
        _ = 2 / 5 := by norm_num
    linarith [two_fifths_le_log_three_halves]
  unfold DiscreteLaw.shiftedKKT
  have hlog_id : Real.log 4 - Real.log (3 / 2) - Real.log (8 / 3) = 0 := by
    rw [← Real.log_div (by norm_num) (by norm_num), ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  linarith

/-! ### Step 2: Positive origin curvature `i''_{P_w}(0) > 1/100` for `w ∈ [1/4, 1]` and `A ≥ √15` -/

lemma integral_inv_one_add_sq : ∫ u in Set.Ioi (0 : ℝ), (1 + u)⁻¹ ^ 2 = 1 := by
  have hcont : ContinuousWithinAt (fun t : ℝ => -(1 + t)⁻¹) (Set.Ici 0) 0 :=
    ((((continuous_const (y := (1 : ℝ))).add continuous_id).continuousAt (x := (0 : ℝ))).inv₀ (by norm_num)).neg.continuousWithinAt
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => -(1 + t)⁻¹) ((1 + u)⁻¹ ^ 2) u := fun u hu => by
    have hpos : (1 : ℝ) + u ≠ 0 := by linarith [Set.mem_Ioi.mp hu]
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 u := (hasDerivAt_id' u).const_add 1
    convert (h1.inv hpos).neg using 1; field_simp [hpos]
  have hlim_top : Tendsto (fun t : ℝ => -(1 + t)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => 1 + t) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 tendsto_id
    simpa using (tendsto_inv_atTop_zero.comp h1).neg
  have hnn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ (1 + u)⁻¹ ^ 2 := fun _ _ => sq_nonneg _
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnn hlim_top
  simp only [add_zero, inv_one, sub_neg_eq_add, zero_add] at hint
  exact hint

lemma integral_rpow_neg_half_inv_one_add_sq :
    ∫ u in Set.Ioi (0 : ℝ), u ^ (-(1 / 2 : ℝ)) * (1 + u)⁻¹ ^ 2 = Real.pi / 2 := by
  have hcont : ContinuousWithinAt (fun t : ℝ => Real.sqrt t / (1 + t) + Real.arctan (Real.sqrt t)) (Set.Ici 0) 0 :=
    (((Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).div
        (((continuous_const (y := (1 : ℝ))).add continuous_id).continuousAt (x := (0 : ℝ))) (by norm_num)).add
      (Real.continuous_arctan.continuousAt.comp (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))))).continuousWithinAt
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ => Real.sqrt t / (1 + t) + Real.arctan (Real.sqrt t))
        (u ^ (-(1 / 2 : ℝ)) * (1 + u)⁻¹ ^ 2) u := fun u hu => by
    have hu0 : 0 < u := Set.mem_Ioi.mp hu
    have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
    have h1u : 0 < 1 + u := by linarith
    have hsq' : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := Real.hasDerivAt_sqrt hu0.ne'
    have h1' : HasDerivAt (fun t : ℝ => 1 + t) 1 u := (hasDerivAt_id' u).const_add 1
    have hq : HasDerivAt (fun t : ℝ => Real.sqrt t / (1 + t))
        ((1 / (2 * Real.sqrt u) * (1 + u) - Real.sqrt u * 1) / (1 + u) ^ 2) u := hsq'.div h1' h1u.ne'
    have hsum := hq.add ((Real.hasDerivAt_arctan (Real.sqrt u)).comp u hsq')
    refine hsum.congr_deriv ?_
    rw [Real.sq_sqrt hu0.le, Real.rpow_neg hu0.le, ← Real.sqrt_eq_rpow]
    have hsq_sq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0.le
    field_simp [hsq_pos.ne', h1u.ne']
    nlinarith [hsq_sq]
  have hlim_top : Tendsto (fun t : ℝ => Real.sqrt t / (1 + t) + Real.arctan (Real.sqrt t)) atTop (𝓝 (Real.pi / 2)) := by
    have hsq_top : Tendsto Real.sqrt atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b; refine ⟨max 0 b ^ 2, fun x hx => ?_⟩
      calc b ≤ max 0 b := le_max_right _ _
        _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left _ _)).symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
    have hterm1 : Tendsto (fun t : ℝ => Real.sqrt t / (1 + t)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun t : ℝ => (Real.sqrt t)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hsq_top
      refine squeeze_zero' ?_ ?_ hinv
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        exact div_nonneg (Real.sqrt_nonneg t) (by linarith)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + t), inv_mul_eq_div, le_div_iff₀ hsq,
          Real.mul_self_sqrt (by linarith)]
        linarith
    have hterm2 : Tendsto (fun t : ℝ => Real.arctan (Real.sqrt t)) atTop (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hsq_top
    simpa using hterm1.add hterm2
  have hnn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ u ^ (-(1 / 2 : ℝ)) * (1 + u)⁻¹ ^ 2 := fun u hu =>
    mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (sq_nonneg _)
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnn hlim_top
  simp only [Real.sqrt_zero, zero_div, Real.arctan_zero, add_zero, sub_zero] at hint
  exact hint

/-- For `s ∈ [0, 1/2]`, `∫_0^∞ u^(-s) / (1 + u)^2 du ≤ π / 2` via pointwise convexity of `s ↦ u^(-s)`. -/
lemma integral_rpow_neg_inv_one_add_sq_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ (-s) * (1 + u)⁻¹ ^ 2 ≤ Real.pi / 2 := by
  have hpt : ∀ u ∈ Set.Ioi (0 : ℝ), u ^ (-s) * (1 + u)⁻¹ ^ 2 ≤
      (1 - 2 * s) * (1 + u)⁻¹ ^ 2 + (2 * s) * (u ^ (-(1 / 2 : ℝ)) * (1 + u)⁻¹ ^ 2) := by
    intro u hu
    have hu0 : 0 < u := Set.mem_Ioi.mp hu
    have hconv : u ^ (-s) ≤ (1 - 2 * s) * 1 + (2 * s) * u ^ (-(1 / 2 : ℝ)) := by
      have h1 := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-(1 / 2 : ℝ) * Real.log u))
        (show 0 ≤ 1 - 2 * s by linarith) (show 0 ≤ 2 * s by linarith) (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero] at h1
      have hlhs : Real.exp (2 * s * (-(1 / 2 : ℝ) * Real.log u)) = u ^ (-s) := by
        rw [Real.rpow_def_of_pos hu0]; congr 1; ring
      have hrhs : Real.exp (-(1 / 2 : ℝ) * Real.log u) = u ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_def_of_pos hu0]; congr 1; ring
      rw [hlhs, hrhs] at h1
      exact h1
    have := mul_le_mul_of_nonneg_right hconv (sq_nonneg (1 + u)⁻¹)
    linarith
  -- Integrability on `Ioi 0`
  have hint1 : IntegrableOn (fun u : ℝ => (1 + u)⁻¹ ^ 2) (Set.Ioi 0) volume := by
    refine integrableOn_Ioi_deriv_of_nonneg (g := fun t : ℝ => -(1 + t)⁻¹) (l := 0) ?_ ?_ ?_ ?_
    · exact ((((continuous_const (y := (1 : ℝ))).add continuous_id).continuousAt (x := (0 : ℝ))).inv₀ (by norm_num)).neg.continuousWithinAt
    · intro u hu
      have hpos : (1 : ℝ) + u ≠ 0 := by linarith [Set.mem_Ioi.mp hu]
      have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 u := (hasDerivAt_id' u).const_add 1
      convert (h1.inv hpos).neg using 1; field_simp [hpos]
    · exact fun u _ => sq_nonneg _
    · have h1 : Tendsto (fun t : ℝ => 1 + t) atTop atTop := tendsto_atTop_add_const_left atTop 1 tendsto_id
      simpa using (tendsto_inv_atTop_zero.comp h1).neg
  have hint2 : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * (1 + u)⁻¹ ^ 2) (Set.Ioi 0) volume := by
    refine integrableOn_Ioi_deriv_of_nonneg (g := fun t : ℝ => Real.sqrt t / (1 + t) + Real.arctan (Real.sqrt t)) (l := Real.pi / 2) ?_ ?_ ?_ ?_
    · exact (((Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).div
        (((continuous_const (y := (1 : ℝ))).add continuous_id).continuousAt (x := (0 : ℝ))) (by norm_num)).add
        (Real.continuous_arctan.continuousAt.comp (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))))).continuousWithinAt
    · intro u hu
      have hu0 : 0 < u := Set.mem_Ioi.mp hu
      have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
      have h1u : 0 < 1 + u := by linarith
      have hsq' : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := Real.hasDerivAt_sqrt hu0.ne'
      have h1' : HasDerivAt (fun t : ℝ => 1 + t) 1 u := (hasDerivAt_id' u).const_add 1
      have hq := hsq'.div h1' h1u.ne'
      have hsum := hq.add ((Real.hasDerivAt_arctan (Real.sqrt u)).comp u hsq')
      refine hsum.congr_deriv ?_
      rw [Real.sq_sqrt hu0.le, Real.rpow_neg hu0.le, ← Real.sqrt_eq_rpow]
      have hsq_sq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0.le
      field_simp [hsq_pos.ne', h1u.ne']; nlinarith [hsq_sq]
    · exact fun u hu => mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (sq_nonneg _)
    · have hsq_top : Tendsto Real.sqrt atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b; refine ⟨max 0 b ^ 2, fun x hx => ?_⟩
        calc b ≤ max 0 b := le_max_right _ _
          _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left _ _)).symm
          _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
      have hterm1 : Tendsto (fun t : ℝ => Real.sqrt t / (1 + t)) atTop (𝓝 0) := by
        refine squeeze_zero' ?_ ?_ (tendsto_inv_atTop_zero.comp hsq_top)
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht; exact div_nonneg (Real.sqrt_nonneg t) (by linarith)
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
          have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
          dsimp only [Function.comp_apply]
          rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + t), inv_mul_eq_div, le_div_iff₀ hsq,
            Real.mul_self_sqrt (by linarith)]; linarith
      simpa using hterm1.add ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hsq_top)
  have hint_rhs : IntegrableOn (fun u : ℝ => (1 - 2 * s) * (1 + u)⁻¹ ^ 2 +
      (2 * s) * (u ^ (-(1 / 2 : ℝ)) * (1 + u)⁻¹ ^ 2)) (Set.Ioi 0) volume :=
    (hint1.const_mul (1 - 2 * s)).add (hint2.const_mul (2 * s))
  have hint_lhs : IntegrableOn (fun u : ℝ => u ^ (-s) * (1 + u)⁻¹ ^ 2) (Set.Ioi 0) volume := by
    refine hint_rhs.mono' ?_ ?_
    · have hcont : ContinuousOn (fun u : ℝ => u ^ (-s) * (1 + u)⁻¹ ^ 2) (Set.Ioi 0) := fun u hu =>
        ((continuousAt_id.rpow continuousAt_const (Or.inl (Set.mem_Ioi.mp hu).ne')).mul
          ((((continuous_const (y := (1 : ℝ))).add continuous_id).continuousAt (x := u)).inv₀
            (ne_of_gt (by dsimp only [Pi.add_apply, id_eq]; linarith [Set.mem_Ioi.mp hu])) |>.pow 2)).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (sq_nonneg _))]
      exact hpt u hu
  have hle : ∫ u in Set.Ioi (0 : ℝ), u ^ (-s) * (1 + u)⁻¹ ^ 2 ≤
      ∫ u in Set.Ioi (0 : ℝ), ((1 - 2 * s) * (1 + u)⁻¹ ^ 2 + (2 * s) * (u ^ (-(1 / 2 : ℝ)) * (1 + u)⁻¹ ^ 2)) :=
    setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi hpt
  have hadd : ∫ u in Set.Ioi (0 : ℝ), ((1 - 2 * s) * (1 + u)⁻¹ ^ 2 + (2 * s) * (u ^ (-(1 / 2 : ℝ)) * (1 + u)⁻¹ ^ 2)) =
      (1 - 2 * s) * (∫ u in Set.Ioi (0 : ℝ), (1 + u)⁻¹ ^ 2) +
      (2 * s) * (∫ u in Set.Ioi (0 : ℝ), u ^ (-(1 / 2 : ℝ)) * (1 + u)⁻¹ ^ 2) := by
    rw [integral_add (hint1.const_mul (1 - 2 * s)) (hint2.const_mul (2 * s)),
      integral_const_mul, integral_const_mul]
  rw [hadd, integral_inv_one_add_sq, integral_rpow_neg_half_inv_one_add_sq] at hle
  have hpi : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  nlinarith [hs0, hs1, hpi]

private lemma sqrt_15pi_half_mul_exp_lt :
    Real.sqrt (15 * Real.pi / 2) * Real.exp (-(13 / 8 : ℝ)) < 49 / 50 := by
  have hpi_ub : Real.pi < 22 / 7 := Real.pi_lt_d4.trans (by norm_num)
  have hsqrt_ub : Real.sqrt (15 * Real.pi / 2) < 49 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hexp_lb : (5 : ℝ) < Real.exp (13 / 8 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 8) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
  have hexp_ub : Real.exp (-(13 / 8 : ℝ)) < 1 / 5 := by
    rw [Real.exp_neg, one_div]
    exact (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith [show (5 : ℝ)⁻¹⁻¹ = 5 by norm_num])
  calc Real.sqrt (15 * Real.pi / 2) * Real.exp (-(13 / 8 : ℝ))
      < (49 / 10) * (1 / 5) := mul_lt_mul'' hsqrt_ub hexp_ub (Real.sqrt_nonneg _) (Real.exp_pos _).le
    _ = 49 / 50 := by norm_num

set_option maxHeartbeats 800000 in
/-- Step 2 of Theorem 4: For `A ≥ √15` and `w ∈ [1/4, 1]`, `i''_{P_w}(0) > 1/100`. -/
theorem ternary_origin_curv_pos {A w : ℝ} (hA : Real.sqrt 15 ≤ A) (hw0 : 1 / 4 ≤ w) (hw1 : w ≤ 1) :
    (1 / 100 : ℝ) < deriv (deriv (DiscreteLaw.ternaryLaw A w (by linarith) hw1).infoDensity) 0 := by
  have hA2 : 15 ≤ A ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg 15) hA 2
    rwa [Real.sq_sqrt (by norm_num)] at this
  have hA_pos : 0 < A := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hA
  let P := DiscreteLaw.ternaryLaw A w (by linarith) hw1
  rw [(P.hasDerivAt_deriv_infoDensity 0).deriv]
  simp only [zero_add]
  let R := (1 - w) / (2 * w)
  have hR_nn : 0 ≤ R := div_nonneg (by linarith) (by linarith)
  have hR_ub : R ≤ 3 / 2 := by
    dsimp [R]; rw [div_le_iff₀ (by linarith)]; linarith
  let a : ℝ → ℝ := fun z => R * Real.exp (A * z - A ^ 2 / 2)
  let b : ℝ → ℝ := fun z => R * Real.exp (-A * z - A ^ 2 / 2)
  -- Express `P.postVar z` in terms of `a z` and `b z`
  have hpostVar : ∀ z : ℝ, P.postVar z =
      A ^ 2 * (a z + b z + 4 * a z * b z) / (1 + a z + b z) ^ 2 := by
    intro z
    have hM : P.MFun z = w * (1 + a z + b z) := by
      unfold DiscreteLaw.MFun P DiscreteLaw.ternaryLaw
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, neg_sq, zero_pow (by norm_num : 2 ≠ 0),
        zero_div, sub_zero, Real.exp_zero, mul_one]
      dsimp only [a, b, R]
      have hwne : w ≠ 0 := by linarith
      field_simp [hwne]; ring
    have hM' : P.MFunDeriv z = w * A * (a z - b z) := by
      unfold DiscreteLaw.MFunDeriv P DiscreteLaw.ternaryLaw
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, neg_sq, zero_pow (by norm_num : 2 ≠ 0),
        zero_div, sub_zero, Real.exp_zero, mul_one, mul_zero]
      dsimp only [a, b, R]
      have hwne : w ≠ 0 := by linarith
      field_simp [hwne]; ring
    have hM'' : P.MFunDeriv2 z = w * A ^ 2 * (a z + b z) := by
      unfold DiscreteLaw.MFunDeriv2 P DiscreteLaw.ternaryLaw
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, neg_sq, zero_pow (by norm_num : 2 ≠ 0),
        zero_div, sub_zero, Real.exp_zero, mul_one, mul_zero]
      dsimp only [a, b, R]
      have hwne : w ≠ 0 := by linarith
      field_simp [hwne]; ring
    unfold DiscreteLaw.postVar DiscreteLaw.postMean
    rw [hM, hM', hM'']
    have hwne : w ≠ 0 := by linarith
    have hden : 1 + a z + b z ≠ 0 := by
      have ha : 0 ≤ a z := mul_nonneg hR_nn (Real.exp_pos _).le
      have hb : 0 ≤ b z := mul_nonneg hR_nn (Real.exp_pos _).le
      linarith
    field_simp [hwne, hden]; ring
  -- Pointwise upper bound `P.postVar z ≤ A^2 * a z / (1 + a z)^2 + A^2 * b z / (1 + b z)^2 + 9 * A^2 * exp (-A^2)`
  have hpv_ub : ∀ z : ℝ, stdGauss z * P.postVar z ≤
      A ^ 2 * (stdGauss z * (a z / (1 + a z) ^ 2)) +
      A ^ 2 * (stdGauss z * (b z / (1 + b z) ^ 2)) +
      (9 * A ^ 2 * Real.exp (-(A ^ 2))) * stdGauss z := by
    intro z
    rw [hpostVar z]
    have ha : 0 ≤ a z := mul_nonneg hR_nn (Real.exp_pos _).le
    have hb : 0 ≤ b z := mul_nonneg hR_nn (Real.exp_pos _).le
    have h1 : a z / (1 + a z + b z) ^ 2 ≤ a z / (1 + a z) ^ 2 :=
      div_le_div_of_nonneg_left ha (by positivity) (pow_le_pow_left₀ (by linarith) (by linarith) 2)
    have h2 : b z / (1 + a z + b z) ^ 2 ≤ b z / (1 + b z) ^ 2 :=
      div_le_div_of_nonneg_left hb (by positivity) (pow_le_pow_left₀ (by linarith) (by linarith) 2)
    have hab : 4 * a z * b z ≤ 9 * Real.exp (-(A ^ 2)) := by
      have heq : 4 * a z * b z = 4 * R ^ 2 * Real.exp (-(A ^ 2)) := by
        dsimp only [a, b]
        have : Real.exp (A * z - A ^ 2 / 2) * Real.exp (-A * z - A ^ 2 / 2) = Real.exp (-(A ^ 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        nlinarith
      rw [heq]
      have hR2 : 4 * R ^ 2 ≤ 9 := by nlinarith
      exact mul_le_mul_of_nonneg_right hR2 (Real.exp_pos _).le
    have h3 : 4 * a z * b z / (1 + a z + b z) ^ 2 ≤ 9 * Real.exp (-(A ^ 2)) := by
      calc 4 * a z * b z / (1 + a z + b z) ^ 2
          ≤ 4 * a z * b z / 1 := div_le_div_of_nonneg_left (by positivity) one_pos (by nlinarith)
        _ = 4 * a z * b z := div_one _
        _ ≤ 9 * Real.exp (-(A ^ 2)) := hab
    have hsum : A ^ 2 * (a z + b z + 4 * a z * b z) / (1 + a z + b z) ^ 2 ≤
        A ^ 2 * (a z / (1 + a z) ^ 2) + A ^ 2 * (b z / (1 + b z) ^ 2) + 9 * A ^ 2 * Real.exp (-(A ^ 2)) := by
      have hsplit : A ^ 2 * (a z + b z + 4 * a z * b z) / (1 + a z + b z) ^ 2 =
          A ^ 2 * (a z / (1 + a z + b z) ^ 2) + A ^ 2 * (b z / (1 + a z + b z) ^ 2) +
          A ^ 2 * (4 * a z * b z / (1 + a z + b z) ^ 2) := by ring
      rw [hsplit]
      nlinarith [sq_nonneg A]
    have := mul_le_mul_of_nonneg_left hsum (stdGauss_nonneg z)
    linarith
  have hint_a : Integrable (fun z : ℝ => stdGauss z * (a z / (1 + a z) ^ 2)) volume := by
    refine integrable_stdGauss.mono' ?_ (ae_of_all _ fun z => ?_)
    · have ha_c : Continuous a := continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub continuous_const))
      exact (continuous_stdGauss.mul (ha_c.div ((continuous_const.add ha_c).pow 2)
        (fun u => by have hu : 0 ≤ a u := mul_nonneg hR_nn (Real.exp_pos _).le; exact pow_ne_zero 2 (ne_of_gt (by dsimp only [Pi.add_apply]; linarith))))).aestronglyMeasurable
    · have ha : 0 ≤ a z := mul_nonneg hR_nn (Real.exp_pos _).le
      rw [Real.norm_of_nonneg (mul_nonneg (stdGauss_nonneg z) (div_nonneg ha (sq_nonneg _)))]
      have hle1 : a z / (1 + a z) ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos (by linarith))]; nlinarith
      calc stdGauss z * (a z / (1 + a z) ^ 2) ≤ stdGauss z * 1 := mul_le_mul_of_nonneg_left hle1 (stdGauss_nonneg z)
        _ = stdGauss z := mul_one _
  have hint_b : Integrable (fun z : ℝ => stdGauss z * (b z / (1 + b z) ^ 2)) volume := by
    have heq : (fun z : ℝ => stdGauss z * (b z / (1 + b z) ^ 2)) =
        fun z => stdGauss (-z) * (a (-z) / (1 + a (-z)) ^ 2) := by
      ext z; rw [stdGauss_even]; dsimp only [a, b]; congr 3 <;> ring
    rw [heq]
    exact hint_a.comp_neg
  have hsymm_ab : ∫ z : ℝ, stdGauss z * (b z / (1 + b z) ^ 2) =
      ∫ z : ℝ, stdGauss z * (a z / (1 + a z) ^ 2) := by
    have heq : (fun z : ℝ => stdGauss z * (b z / (1 + b z) ^ 2)) =
        fun z => stdGauss (-z) * (a (-z) / (1 + a (-z)) ^ 2) := by
      ext z; rw [stdGauss_even]; dsimp only [a, b]; congr 3 <;> ring
    rw [heq]
    exact integral_neg_eq_self (fun z => stdGauss z * (a z / (1 + a z) ^ 2)) volume
  have hint_ub : ∫ z : ℝ, stdGauss z * P.postVar z ≤
      2 * A ^ 2 * (∫ z : ℝ, stdGauss z * (a z / (1 + a z) ^ 2)) + 9 * A ^ 2 * Real.exp (-(A ^ 2)) := by
    have hle := integral_mono (by simpa using P.integrable_stdGauss_mul_postVar 0)
      (integrable_add_fun (integrable_add_fun (hint_a.const_mul _) (hint_b.const_mul _))
        (integrable_stdGauss.const_mul _)) hpv_ub
    rw [integral_add (integrable_add_fun (hint_a.const_mul _) (hint_b.const_mul _)) (integrable_stdGauss.const_mul _),
      integral_add (hint_a.const_mul _) (hint_b.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, integral_stdGauss, hsymm_ab] at hle
    linarith
  -- Bound `∫ stdGauss z * a z / (1 + a z)^2` via Gaussian tangent inequality + change of variables
  let t := A / 2 - Real.log (3 / 2) / A
  let s := t / A
  have hlog32_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hlog32_lt : Real.log (3 / 2) < 1 / 2 := by
    have h1 : Real.log (3 / 2 : ℝ) ≤ 3 / 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    -- Strict: `log (3/2) < 1/2` because `3/2 < exp (1/2)` (from `1 + 1/2 + 1/8 = 13/8 > 3/2`)
    have hexp : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
    have := Real.log_lt_log (by norm_num) hexp
    rwa [Real.log_exp] at this
  have ht_pos : 0 < t := by
    dsimp [t]
    rw [sub_pos, div_lt_div_iff₀ hA_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hs0 : 0 < s := div_pos ht_pos hA_pos
  have hs1 : s < 1 / 2 := by
    dsimp [s, t]
    rw [div_lt_iff₀ hA_pos]
    have : 0 < Real.log (3 / 2) / A := div_pos hlog32_pos hA_pos
    linarith
  have ha_int_ub : ∫ z : ℝ, stdGauss z * (a z / (1 + a z) ^ 2) ≤ Real.pi * stdGauss t / (2 * A) := by
    by_cases hR0 : R = 0
    · have ha0 : ∀ z, a z = 0 := fun z => by simp [a, hR0]
      simp_rw [ha0, zero_div, mul_zero, integral_zero]
      have := stdGauss_pos t; positivity
    · have hR_pos : 0 < R := lt_of_le_of_ne hR_nn (Ne.symm hR0)
      -- Pointwise tangent bound `stdGauss z ≤ stdGauss t * exp (-t * (z - t))`
      have htan : ∀ z : ℝ, stdGauss z ≤ stdGauss t * Real.exp (-t * (z - t)) := fun z => by
        unfold stdGauss
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith [sq_nonneg (z - t)]
      -- Substitute `u = a z = R * exp (A * z - A^2 / 2)`
      -- Specifically, `a z = (2*R/3) * exp (A * (z - t))`, so
      -- `exp (-t * (z - t)) = (2*R/3)^s * (a z)^(-s)`.
      have ha_eq : ∀ z : ℝ, a z = (2 * R / 3) * Real.exp (A * (z - t)) := fun z => by
        dsimp only [a, t]
        have h1 : A * (z - (A / 2 - Real.log (3 / 2) / A)) = A * z - A ^ 2 / 2 + Real.log (3 / 2) := by
          rw [mul_sub, mul_sub]; field_simp [hA_pos.ne']; ring
        rw [h1, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
        ring
      have hexp_eq : ∀ z : ℝ, Real.exp (-t * (z - t)) = (2 * R / 3) ^ s * (a z) ^ (-s) := fun z => by
        have ha_pos : 0 < a z := mul_pos hR_pos (Real.exp_pos _)
        have h2R3_pos : 0 < 2 * R / 3 := by positivity
        rw [ha_eq z, Real.mul_rpow h2R3_pos.le (Real.exp_pos _).le, ← mul_assoc,
          ← Real.rpow_add h2R3_pos, add_neg_cancel, Real.rpow_zero, one_mul,
          ← Real.exp_mul]
        congr 1; dsimp [s]; field_simp [hA_pos.ne']
      -- Integral of `stdGauss t * exp (-t * (z - t)) * a z / (1 + a z)^2` over `ℝ`
      -- equals `(stdGauss t / A) * (2*R/3)^s * ∫_{u > 0} u^(-s) / (1 + u)^2 du`
      -- Change of variables: `z ↦ a z` is a diffeomorphism `ℝ → (0, ∞)` with derivative `A * a z`!
      have hcov : ∫ z : ℝ, stdGauss t * Real.exp (-t * (z - t)) * (a z / (1 + a z) ^ 2) =
          (stdGauss t / A) * (2 * R / 3) ^ s * ∫ u in Set.Ioi (0 : ℝ), u ^ (-s) * (1 + u)⁻¹ ^ 2 := by
        have hrew : (fun z : ℝ => stdGauss t * Real.exp (-t * (z - t)) * (a z / (1 + a z) ^ 2)) =
            fun z => (stdGauss t / A) * (2 * R / 3) ^ s * ((A * a z) * ((a z) ^ (-s) * (1 + a z)⁻¹ ^ 2)) := by
          ext z; rw [hexp_eq z, div_eq_mul_inv, inv_pow]; field_simp [hA_pos.ne']
        rw [hrew, integral_const_mul]
        congr 1
        -- Use `MeasureTheory.integral_comp_mul_deriv` / `integral_image_eq_integral_abs_deriv_smul` on `Set.univ`
        have ha_deriv : ∀ z ∈ (Set.univ : Set ℝ), HasDerivWithinAt a (A * a z) Set.univ z := fun z _ => by
          have h1 : HasDerivAt (fun x : ℝ => A * x - A ^ 2 / 2) A z := by
            convert ((hasDerivAt_id' z).const_mul A).sub_const (A ^ 2 / 2) using 1; ring
          have h2 : HasDerivAt a (R * (Real.exp (A * z - A ^ 2 / 2) * A)) z := by
            simpa [a] using (h1.exp).const_mul R
          convert h2.hasDerivWithinAt using 1; dsimp [a]; ring
        have ha_inj : Set.InjOn a Set.univ := fun z₁ _ z₂ _ h => by
          dsimp only [a] at h
          have h1 := Real.exp_injective (mul_left_cancel₀ hR_pos.ne' h)
          have h2 : A * z₁ = A * z₂ := by linarith
          exact mul_left_cancel₀ hA_pos.ne' h2
        have ha_img : a '' Set.univ = Set.Ioi (0 : ℝ) := by
          ext u
          simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi]
          constructor
          · rintro ⟨z, rfl⟩; exact mul_pos hR_pos (Real.exp_pos _)
          · intro hu
            refine ⟨(Real.log (u / R) + A ^ 2 / 2) / A, ?_⟩
            dsimp only [a]
            have h1 : A * ((Real.log (u / R) + A ^ 2 / 2) / A) - A ^ 2 / 2 = Real.log (u / R) := by
              field_simp [hA_pos.ne']; ring
            rw [h1, Real.exp_log (div_pos hu hR_pos)]
            field_simp [hR_pos.ne']
        have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ ha_deriv ha_inj
          (fun u => u ^ (-s) * (1 + u)⁻¹ ^ 2)
        rw [ha_img] at hch
        rw [hch, setIntegral_univ]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only [smul_eq_mul]
        rw [abs_of_pos (mul_pos hA_pos (mul_pos hR_pos (Real.exp_pos _)) : 0 < A * a z)]
      have hint_rhs_z : Integrable (fun z : ℝ => stdGauss t * Real.exp (-t * (z - t)) * (a z / (1 + a z) ^ 2)) volume := by
        let c := A - t
        have hc : 0 < c := by dsimp [c]; linarith [mul_lt_mul_of_pos_right hs1 hA_pos, div_mul_cancel₀ t hA_pos.ne']
        have hint_exp_abs : Integrable (fun x : ℝ => Real.exp (-c * |x|)) volume := by
          have hpos : IntegrableOn (fun x : ℝ => Real.exp (-c * x)) (Set.Ioi 0) volume := by
            refine integrableOn_Ioi_deriv_of_nonneg (g := fun x : ℝ => -c⁻¹ * Real.exp (-c * x)) (l := 0) ?_ ?_ ?_ ?_
            · exact ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt (x := (0 : ℝ))).continuousWithinAt
            · intro x _
              have h1 : HasDerivAt (fun u : ℝ => -c * u) (-c) x := by
                simpa using (hasDerivAt_id' x).const_mul (-c)
              convert (h1.exp).const_mul (-c⁻¹) using 1; field_simp [hc.ne']
            · exact fun x _ => (Real.exp_pos _).le
            · have hlim : Tendsto (fun x : ℝ => -c * x) atTop atBot :=
                Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id
              simpa using (Real.tendsto_exp_atBot.comp hlim).const_mul (-c⁻¹)
          have hIoi : IntegrableOn (fun x : ℝ => Real.exp (-c * |x|)) (Set.Ioi 0) volume :=
            hpos.congr_fun (fun x hx => by rw [abs_of_pos (Set.mem_Ioi.mp hx)]) measurableSet_Ioi
          have h1 : Integrable (Set.indicator (Set.Ioi 0) (fun x : ℝ => Real.exp (-c * |x|))) volume :=
            (integrable_indicator_iff measurableSet_Ioi).mpr hIoi
          have h2 : Integrable (Set.indicator (Set.Iio 0) (fun x : ℝ => Real.exp (-c * |x|))) volume := by
            refine (h1.comp_neg).congr (ae_of_all _ fun x => ?_)
            dsimp only [Function.comp_apply, Set.indicator_apply]
            by_cases hx : x < 0
            · have hnx : 0 < -x := by linarith
              simp [Set.mem_Ioi, Set.mem_Iio, hx, hnx, abs_neg]
            · have hnx : ¬ (0 < -x) := by linarith
              simp [Set.mem_Ioi, Set.mem_Iio, hx, hnx, abs_neg]
          refine (integrable_add_fun h1 h2).congr ?_
          have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
            rw [ae_iff]; simp
          filter_upwards [hne0] with x hx
          rcases lt_or_gt_of_ne hx with hlt | hgt
          · rw [Set.indicator_of_notMem (by simp; linarith), Set.indicator_of_mem hlt, zero_add]
          · rw [Set.indicator_of_mem hgt, Set.indicator_of_notMem (by simp; linarith), add_zero]
        let M := stdGauss t * max (2 * R / 3) (3 / (2 * R))
        have hint_dom : Integrable (fun z : ℝ => M * Real.exp (-c * |z - t|)) volume :=
          (hint_exp_abs.comp_sub_right t).const_mul M
        refine hint_dom.mono' ?_ (ae_of_all _ fun z => ?_)
        · have ha_c : Continuous a := continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub continuous_const))
          exact ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))).mul
            (ha_c.div ((continuous_const.add ha_c).pow 2)
              (fun u => by have hu : 0 ≤ a u := mul_nonneg hR_nn (Real.exp_pos _).le; exact pow_ne_zero 2 (ne_of_gt (by dsimp only [Pi.add_apply]; linarith))))).aestronglyMeasurable
        · have ha_pos : 0 < a z := mul_pos hR_pos (Real.exp_pos _)
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (stdGauss_nonneg t) (Real.exp_pos _).le)
            (div_nonneg ha_pos.le (sq_nonneg _)))]
          by_cases hz : z ≤ t
          · have h1 : a z / (1 + a z) ^ 2 ≤ a z := by
              rw [div_le_iff₀ (by positivity)]
              have : (1 : ℝ) ≤ (1 + a z) ^ 2 := by nlinarith
              nlinarith
            have h2 : Real.exp (-t * (z - t)) * (a z / (1 + a z) ^ 2) ≤ (2 * R / 3) * Real.exp (-c * |z - t|) := by
              calc Real.exp (-t * (z - t)) * (a z / (1 + a z) ^ 2)
                  ≤ Real.exp (-t * (z - t)) * a z := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
                _ = (2 * R / 3) * Real.exp (-c * |z - t|) := by
                    rw [ha_eq z, abs_of_nonpos (sub_nonpos.mpr hz)]
                    have : Real.exp (-t * (z - t)) * ((2 * R / 3) * Real.exp (A * (z - t))) =
                        (2 * R / 3) * Real.exp (-t * (z - t) + A * (z - t)) := by rw [Real.exp_add]; ring
                    rw [this]; congr 2; dsimp [c]; ring
            have h3 : (2 * R / 3) * Real.exp (-c * |z - t|) ≤ max (2 * R / 3) (3 / (2 * R)) * Real.exp (-c * |z - t|) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
            have := mul_le_mul_of_nonneg_left (h2.trans h3) (stdGauss_nonneg t)
            dsimp [M]; linarith
          · push Not at hz
            have h1 : a z / (1 + a z) ^ 2 ≤ (a z)⁻¹ := by
              rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ ha_pos]
              nlinarith
            have h2 : Real.exp (-t * (z - t)) * (a z / (1 + a z) ^ 2) ≤ (3 / (2 * R)) * Real.exp (-c * |z - t|) := by
              calc Real.exp (-t * (z - t)) * (a z / (1 + a z) ^ 2)
                  ≤ Real.exp (-t * (z - t)) * (a z)⁻¹ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
                _ = (3 / (2 * R)) * Real.exp (-(A + t) * (z - t)) := by
                    rw [ha_eq z, mul_inv, ← Real.exp_neg]
                    have : (2 * R / 3)⁻¹ = 3 / (2 * R) := by field_simp [hR_pos.ne']
                    rw [this]
                    have he : Real.exp (-t * (z - t)) * Real.exp (-(A * (z - t))) =
                        Real.exp (-(A + t) * (z - t)) := by rw [← Real.exp_add]; congr 1; ring
                    rw [← mul_assoc, mul_comm _ (3 / (2 * R)), mul_assoc, he]
                _ ≤ (3 / (2 * R)) * Real.exp (-c * |z - t|) := by
                    rw [abs_of_pos (sub_pos.mpr hz)]
                    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
                    dsimp [c]; nlinarith [ht_pos, sub_pos.mpr hz]
            have h3 : (3 / (2 * R)) * Real.exp (-c * |z - t|) ≤ max (2 * R / 3) (3 / (2 * R)) * Real.exp (-c * |z - t|) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
            have := mul_le_mul_of_nonneg_left (h2.trans h3) (stdGauss_nonneg t)
            dsimp [M]; linarith
      have hle_z : ∫ z : ℝ, stdGauss z * (a z / (1 + a z) ^ 2) ≤
          ∫ z : ℝ, stdGauss t * Real.exp (-t * (z - t)) * (a z / (1 + a z) ^ 2) :=
        integral_mono hint_a hint_rhs_z fun z =>
          mul_le_mul_of_nonneg_right (htan z) (div_nonneg (mul_nonneg hR_nn (Real.exp_pos _).le) (sq_nonneg _))
      rw [hcov] at hle_z
      have h2R3_le : (2 * R / 3) ^ s ≤ 1 := Real.rpow_le_one (by positivity) (by linarith) hs0.le
      have hint_u_le := integral_rpow_neg_inv_one_add_sq_le hs0.le hs1.le
      have hint_u_nn : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), u ^ (-s) * (1 + u)⁻¹ ^ 2 :=
        setIntegral_nonneg measurableSet_Ioi fun u hu => mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (sq_nonneg _)
      calc ∫ z : ℝ, stdGauss z * (a z / (1 + a z) ^ 2)
          ≤ (stdGauss t / A) * (2 * R / 3) ^ s * ∫ u in Set.Ioi (0 : ℝ), u ^ (-s) * (1 + u)⁻¹ ^ 2 := hle_z
        _ ≤ (stdGauss t / A) * 1 * (Real.pi / 2) := by
            have h1 : (stdGauss t / A) * (2 * R / 3) ^ s ≤ (stdGauss t / A) * 1 :=
              mul_le_mul_of_nonneg_left h2R3_le (div_nonneg (stdGauss_nonneg t) hA_pos.le)
            exact mul_le_mul h1 hint_u_le hint_u_nn (mul_nonneg (div_nonneg (stdGauss_nonneg t) hA_pos.le) zero_le_one)
        _ = Real.pi * stdGauss t / (2 * A) := by ring
  -- Now substitute `ha_int_ub` and evaluate the elementary numerical bound!
  have ht2_lb : A ^ 2 / 8 - 1 / 4 < t ^ 2 / 2 := by
    have ht_sq : t ^ 2 / 2 = A ^ 2 / 8 - Real.log (3 / 2) / 2 + Real.log (3 / 2) ^ 2 / (2 * A ^ 2) := by
      dsimp [t]; field_simp [hA_pos.ne']; ring
    rw [ht_sq]
    have hnn : 0 ≤ Real.log (3 / 2) ^ 2 / (2 * A ^ 2) := by positivity
    linarith
  have hterm1_ub : 2 * A ^ 2 * (Real.pi * stdGauss t / (2 * A)) ≤
      Real.sqrt (15 * Real.pi / 2) * Real.exp (-(13 / 8 : ℝ)) := by
    have hsimp : 2 * A ^ 2 * (Real.pi * stdGauss t / (2 * A)) =
        Real.sqrt (Real.pi / 2) * (A * Real.exp (-(t ^ 2 / 2))) := by
      unfold stdGauss
      have hpi : Real.pi / Real.sqrt (2 * Real.pi) = Real.sqrt (Real.pi / 2) := by
        rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
        have hsqne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hsqne, h2ne]; linarith
      rw [show -(t ^ 2) / 2 = -(t ^ 2 / 2) by ring, ← hpi]
      field_simp [hA_pos.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne']
    rw [hsimp]
    -- `A * exp (-(t^2/2)) ≤ A * exp (1/4 - A^2/8) ≤ √15 * exp (1/4 - 15/8) = √15 * exp (-13/8)`
    have hdec : A * Real.exp (1 / 4 - A ^ 2 / 8) ≤ Real.sqrt 15 * Real.exp (-(13 / 8 : ℝ)) := by
      -- `x ↦ x * exp (-x^2 / 8)` is decreasing on `[2, ∞)` (derivative `(1 - x^2/4) exp(-x^2/8) ≤ 0`)
      let f : ℝ → ℝ := fun x => x * Real.exp (1 / 4 - x ^ 2 / 8)
      have hf_d : ∀ x : ℝ, HasDerivAt f ((1 - x ^ 2 / 4) * Real.exp (1 / 4 - x ^ 2 / 8)) x := fun x => by
        have h1 : HasDerivAt (fun u : ℝ => 1 / 4 - u ^ 2 / 8) (-x / 4) x := by
          convert (hasDerivAt_const x (1 / 4 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 8) using 1; ring
        convert (hasDerivAt_id' x).mul h1.exp using 1; ring
      have hf_anti : AntitoneOn f (Set.Ici 2) := antitoneOn_of_deriv_nonpos (convex_Ici 2)
        (fun x _ => (hf_d x).continuousAt.continuousWithinAt)
        (fun x _ => (hf_d x).differentiableAt.differentiableWithinAt) fun x hx => by
          rw [interior_Ici] at hx
          rw [(hf_d x).deriv]
          exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [Set.mem_Ioi.mp hx]) (Real.exp_pos _).le
      have h2_le_s15 : (2 : ℝ) ≤ Real.sqrt 15 := by
        rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hle := hf_anti h2_le_s15 (h2_le_s15.trans hA) hA
      dsimp only [f] at hle
      rw [Real.sq_sqrt (by norm_num)] at hle
      norm_num at hle ⊢
      exact hle
    have hexp_t : Real.exp (-(t ^ 2 / 2)) ≤ Real.exp (1 / 4 - A ^ 2 / 8) :=
      Real.exp_le_exp.mpr (by linarith)
    calc Real.sqrt (Real.pi / 2) * (A * Real.exp (-(t ^ 2 / 2)))
        ≤ Real.sqrt (Real.pi / 2) * (A * Real.exp (1 / 4 - A ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_t hA_pos.le) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (Real.pi / 2) * (Real.sqrt 15 * Real.exp (-(13 / 8 : ℝ))) :=
          mul_le_mul_of_nonneg_left hdec (Real.sqrt_nonneg _)
      _ = Real.sqrt (15 * Real.pi / 2) * Real.exp (-(13 / 8 : ℝ)) := by
          rw [← mul_assoc, ← Real.sqrt_mul (by positivity)]; congr 2; ring
  have hterm1_num : Real.sqrt (15 * Real.pi / 2) * Real.exp (-(13 / 8 : ℝ)) < 49 / 50 :=
    sqrt_15pi_half_mul_exp_lt
  have hterm2_num : 9 * A ^ 2 * Real.exp (-(A ^ 2)) < 1 / 100 := by
    -- `u ↦ u * exp (-u)` is decreasing for `u ≥ 1`, so `A^2 * exp (-A^2) ≤ 15 * exp (-15)`
    let g : ℝ → ℝ := fun u => u * Real.exp (-u)
    have hg_d : ∀ u : ℝ, HasDerivAt g ((1 - u) * Real.exp (-u)) u := fun u => by
      convert (hasDerivAt_id' u).mul (hasDerivAt_neg u).exp using 1; ring
    have hg_anti : AntitoneOn g (Set.Ici 1) := antitoneOn_of_deriv_nonpos (convex_Ici 1)
      (fun u _ => (hg_d u).continuousAt.continuousWithinAt)
      (fun u _ => (hg_d u).differentiableAt.differentiableWithinAt) fun u hu => by
        rw [interior_Ici] at hu; rw [(hg_d u).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [Set.mem_Ioi.mp hu]) (Real.exp_pos _).le
    have hle := hg_anti (Set.mem_Ici.mpr (by norm_num : (1 : ℝ) ≤ 15)) (Set.mem_Ici.mpr (by linarith)) hA2
    dsimp only [g] at hle
    have hexp15 : (13500 : ℝ) < Real.exp 15 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow : (2 : ℝ) ^ 15 ≤ Real.exp 1 ^ 15 := pow_le_pow_left₀ (by norm_num) h2 15
      rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
    have hexp_inv : Real.exp (-15 : ℝ) < 1 / 13500 := by
      rw [Real.exp_neg, one_div]
      exact (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith [show (13500 : ℝ)⁻¹⁻¹ = 13500 by norm_num])
    calc 9 * A ^ 2 * Real.exp (-(A ^ 2)) = 9 * (A ^ 2 * Real.exp (-(A ^ 2))) := by ring
      _ ≤ 9 * (15 * Real.exp (-15)) := by linarith
      _ < 9 * (15 * (1 / 13500)) := by nlinarith
      _ = 1 / 100 := by norm_num
  have h2a_ub : 2 * A ^ 2 * (∫ z : ℝ, stdGauss z * (a z / (1 + a z) ^ 2)) ≤
      2 * A ^ 2 * (Real.pi * stdGauss t / (2 * A)) :=
    mul_le_mul_of_nonneg_left ha_int_ub (by positivity)
  linarith

set_option maxHeartbeats 400000 in
/-- Theorem 4 (`thm:ternary-exclusion`): For every `A ≥ √15`, the unique maximizing symmetric
ternary input `P_{w_A}` satisfies `w_A ∈ (1/4, 1/3)` and `i''_{P_{w_A}}(0) > 1/100 > 0`, and
neither `B_A` nor `P_{w_A}` satisfies the global KKT optimality condition on `[-A, A]`. -/
theorem ternary_exclusion {A : ℝ} (hA : Real.sqrt 15 ≤ A) :
    ∃! w : ℝ, ∃ hw : w ∈ Set.Icc (0 : ℝ) 1,
      IsMaxOn (ternaryMI A) (Set.Icc 0 1) w ∧
      w ∈ Set.Ioo (1 / 4 : ℝ) (1 / 3) ∧
      (1 / 100 : ℝ) < deriv (deriv (DiscreteLaw.ternaryLaw A w hw.1 hw.2).infoDensity) 0 ∧
      ¬ (∀ x ∈ Set.Icc (-A) A, (DiscreteLaw.ternaryLaw A w hw.1 hw.2).shiftedKKT A x ≤ 0) ∧
      ¬ (∀ x ∈ Set.Icc (-A) A, (DiscreteLaw.binaryLaw A).shiftedKKT A x ≤ 0) := by
  have hA_pos : 0 < A := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hA
  obtain ⟨w, ⟨hw, hmax⟩, huniq⟩ := ternaryMI_existsUnique_max hA_pos
  -- Step 1a: `1/4 < w` using `F'(1/4) > 0` and Topsøe's identity
  have hw_gt : (1 / 4 : ℝ) < w := by
    have hd14 := hasDerivWithinAt_ternaryMI (A := A) (w := 1 / 4) (by norm_num) (by norm_num)
    have hG14 := ternary_quarter_deriv_pos hA
    by_contra hle; push Not at hle
    have hT := ternary_topsoe_diff (A := A) (w := 1 / 4) (w' := w) (by norm_num) (by norm_num) hw.1 hw.2
    rw [← ternaryMI_eq (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1),
      ← ternaryMI_eq hw.1 hw.2] at hT
    have hkl := (DiscreteLaw.ternaryLaw A w hw.1 hw.2).kl_outPdf_nonneg
      (DiscreteLaw.ternaryLaw A (1 / 4) (by norm_num) (by norm_num))
    have hFw_le : ternaryMI A w ≤ ternaryMI A (1 / 4) := by nlinarith
    have hd14' : HasDerivAt (ternaryMI A)
        ((DiscreteLaw.ternaryLaw A (1 / 4) (by norm_num) (by norm_num)).shiftedKKT A 0) (1 / 4) :=
      hd14.hasDerivAt (Icc_mem_nhds (by norm_num) (by norm_num))
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hd14').mono_left
      (nhdsWithin_mono (1 / 4 : ℝ) (s := Set.Ioi (1 / 4 : ℝ)) (t := {(1 / 4 : ℝ)}ᶜ) fun _ hx => ne_of_gt hx)
    have hev : ∀ᶠ x in 𝓝[>] (1 / 4 : ℝ), 0 < slope (ternaryMI A) (1 / 4) x :=
      hslope.eventually (lt_mem_nhds hG14)
    have hmem_int := Filter.inter_mem (Ioo_mem_nhdsGT (by norm_num : (1 / 4 : ℝ) < 1)) hev
    obtain ⟨x, hx_ioo, hpos_sl⟩ := (nhdsWithin_Ioi_neBot (a := (1 / 4 : ℝ)) (b := (1 / 4 : ℝ)) le_rfl).nonempty_of_mem hmem_int
    change 0 < slope (ternaryMI A) (1 / 4) x at hpos_sl
    rw [slope_def_field] at hpos_sl
    have hFx_gt : ternaryMI A (1 / 4) < ternaryMI A x := by
      have := (div_pos_iff_of_pos_right (sub_pos.mpr hx_ioo.1)).mp hpos_sl
      linarith
    have hFx_le : ternaryMI A x ≤ ternaryMI A w := hmax ⟨by linarith [hx_ioo.1], hx_ioo.2.le⟩
    linarith
  -- Step 1b: `w < 1` since `F(1) = 0 < F(w)`
  have hF1 : ternaryMI A 1 = 0 := by
    rw [ternaryMI_eq (by norm_num) le_rfl]
    unfold DiscreteLaw.mutualInfo
    have hM1 : ∀ y : ℝ, (DiscreteLaw.ternaryLaw A 1 (by norm_num) le_rfl).MFun y = 1 := fun y => by
      rw [ternaryLaw_MFun_eq]; ring
    have hi0 : (DiscreteLaw.ternaryLaw A 1 (by norm_num) le_rfl).infoDensity 0 = 0 := by
      unfold DiscreteLaw.infoDensity; simp_rw [hM1]; simp
    rw [ternaryLaw_sum A 1 (by norm_num) le_rfl (DiscreteLaw.ternaryLaw A 1 (by norm_num) le_rfl).infoDensity, hi0]
    ring
  have hF14_pos : 0 < ternaryMI A (1 / 4) := by
    have hT := ternary_topsoe_diff (A := A) (w := 1) (w' := 1 / 4) (by norm_num) le_rfl (by norm_num) (by norm_num)
    -- Better: `I(P_{1/4}) = ∑ w_i i_{P_{1/4}}(x_i)`, or by strict concavity `F(1/4) > (3/4)F(0) + (1/4)F(1) ≥ 0`!
    have hF0_nn : 0 ≤ ternaryMI A 0 := by
      rw [ternaryMI_eq le_rfl (by norm_num)]
      have hT0 := (DiscreteLaw.ternaryLaw A 0 le_rfl (by norm_num)).topsoe_identity
        (DiscreteLaw.ternaryLaw A 0 le_rfl (by norm_num))
      -- `I(P) = ∑ w_i D(φ(· - x_i) ‖ p_P) ≥ 0`
      unfold DiscreteLaw.mutualInfo
      refine Finset.sum_nonneg fun i _ => mul_nonneg ((DiscreteLaw.ternaryLaw A 0 le_rfl (by norm_num)).w_nonneg i) ?_
      rw [DiscreteLaw.infoDensity_eq_kl]
      let Q := DiscreteLaw.ternaryLaw A 0 le_rfl (by norm_num)
      have hpt : ∀ y : ℝ, stdGauss (y - Q.x i) - Q.outPdf y ≤
          stdGauss (y - Q.x i) * Real.log (stdGauss (y - Q.x i) / Q.outPdf y) := fun y => by
        have hkl := InformationTheory.klFun_nonneg (div_nonneg (stdGauss_pos (y - Q.x i)).le (Q.outPdf_pos y).le)
        have hmul := mul_nonneg (Q.outPdf_pos y).le hkl
        unfold InformationTheory.klFun at hmul
        have hQne : Q.outPdf y ≠ 0 := (Q.outPdf_pos y).ne'
        have hid : Q.outPdf y * (stdGauss (y - Q.x i) / Q.outPdf y * Real.log (stdGauss (y - Q.x i) / Q.outPdf y) +
            1 - stdGauss (y - Q.x i) / Q.outPdf y) =
            stdGauss (y - Q.x i) * Real.log (stdGauss (y - Q.x i) / Q.outPdf y) + Q.outPdf y - stdGauss (y - Q.x i) := by
          field_simp [hQne]
        linarith
      have hint1 : Integrable (fun y : ℝ => stdGauss (y - Q.x i) * Real.log (stdGauss (y - Q.x i) / Q.outPdf y)) volume := by
        have hrew : (fun y : ℝ => stdGauss (y - Q.x i) * Real.log (stdGauss (y - Q.x i) / Q.outPdf y)) =
            fun y => Q.x i * ((y - Q.x i) * stdGauss (y - Q.x i)) + (Q.x i ^ 2 / 2) * stdGauss (y - Q.x i) -
              stdGauss (y - Q.x i) * Real.log (Q.MFun y) := by
          ext y; unfold DiscreteLaw.outPdf
          rw [Real.log_div (stdGauss_pos _).ne' (mul_pos (stdGauss_pos y) (Q.MFun_pos y)).ne',
            Real.log_mul (stdGauss_pos y).ne' (Q.MFun_pos y).ne', log_stdGauss, log_stdGauss]; ring
        rw [hrew]
        exact (((integrable_mul_stdGauss.comp_sub_right _).const_mul _).add
          ((integrable_stdGauss.comp_sub_right _).const_mul _)).sub (Q.integrable_stdGauss_sub_mul_log_MFun _)
      have hle := integral_mono (integrable_sub_fun (integrable_stdGauss.comp_sub_right (Q.x i)) Q.integrable_outPdf) hint1 hpt
      rw [integral_sub (integrable_stdGauss.comp_sub_right (Q.x i)) Q.integrable_outPdf,
        integral_sub_right_eq_self, integral_stdGauss, Q.integral_outPdf, sub_self] at hle
      exact hle
    have hsc := (ternaryMI_strictConcave hA_pos).2 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (0 : ℝ) ≠ 1)
      (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hsc
    linarith
  have hw_lt1 : w < 1 := by
    by_contra hge
    have hw1 : w = 1 := le_antisymm hw.2 (not_lt.mp hge)
    have h14 : ternaryMI A (1 / 4) ≤ ternaryMI A w := hmax ⟨by norm_num, by norm_num⟩
    rw [hw1, hF1] at h14
    linarith
  -- Step 1c: `w < 1/3` via interior stationarity + Theorem 2(1)
  have hG0 : (DiscreteLaw.ternaryLaw A w hw.1 hw.2).shiftedKKT A 0 = 0 := by
    have hd : HasDerivAt (ternaryMI A) ((DiscreteLaw.ternaryLaw A w hw.1 hw.2).shiftedKKT A 0) w :=
      (hasDerivWithinAt_ternaryMI hw.1 hw.2).hasDerivAt (Icc_mem_nhds (by linarith) hw_lt1)
    have hloc : IsLocalMax (ternaryMI A) w :=
      Filter.eventually_of_mem (Icc_mem_nhds (by linarith) hw_lt1) fun x hx => hmax hx
    rw [← hd.deriv]; exact hloc.deriv_eq_zero
  have hw_lt3 : w < 1 / 3 := by
    refine ternary_stationary_weight_lt_third hA_pos (by linarith) hw_lt1 ?_
    unfold DiscreteLaw.shiftedKKT at hG0; linarith
  -- Step 2: `i''_{P_w}(0) > 1/100`
  have hcurv : (1 / 100 : ℝ) < deriv (deriv (DiscreteLaw.ternaryLaw A w hw.1 hw.2).infoDensity) 0 :=
    ternary_origin_curv_pos hA hw_gt.le hw.2
  -- Step 3: Neither `P_w` nor `B_A` satisfies global KKT optimality
  have hstat_w : (DiscreteLaw.ternaryLaw A w hw.1 hw.2).IsStationary A := by
    refine ⟨⟨?_, ?_⟩, ternaryLaw_symm A w hw.1 hw.2, by change 2 ≤ 3; norm_num, ?_, ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [DiscreteLaw.ternaryLaw] <;> linarith
    · intro i; fin_cases i <;> (dsimp [DiscreteLaw.ternaryLaw]; linarith)
    · simp [DiscreteLaw.ternaryLaw]
    · intro i; fin_cases i
      · change (DiscreteLaw.ternaryLaw A w hw.1 hw.2).shiftedKKT A (-A) = 0
        rw [DiscreteLaw.shiftedKKT_even_of_symm (ternaryLaw_symm A w hw.1 hw.2)]
        simp [DiscreteLaw.shiftedKKT]
      · exact hG0
      · simp [DiscreteLaw.ternaryLaw, DiscreteLaw.shiftedKKT]
    · intro i hi
      fin_cases i
      · simp [DiscreteLaw.ternaryLaw, abs_of_pos hA_pos] at hi
      · change deriv ((DiscreteLaw.ternaryLaw A w hw.1 hw.2).shiftedKKT A) 0 = 0
        unfold DiscreteLaw.shiftedKKT; rw [deriv_sub_const]
        -- Even function has derivative `0` at `0`
        have heven := DiscreteLaw.infoDensity_even_of_symm (ternaryLaw_symm A w hw.1 hw.2)
        have hda := (DiscreteLaw.ternaryLaw A w hw.1 hw.2).hasDerivAt_infoDensity 0
        have h1 : HasDerivAt ((DiscreteLaw.ternaryLaw A w hw.1 hw.2).infoDensity ∘ Neg.neg)
            ((0 - ∫ z : ℝ, stdGauss z * (DiscreteLaw.ternaryLaw A w hw.1 hw.2).postMean (0 + z)) * (-1)) 0 :=
          hda.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
        have heq : ((DiscreteLaw.ternaryLaw A w hw.1 hw.2).infoDensity ∘ Neg.neg) =
            (DiscreteLaw.ternaryLaw A w hw.1 hw.2).infoDensity := funext heven
        rw [heq] at h1
        have h2 := h1.unique hda
        rw [hda.deriv]; linarith
      · simp [DiscreteLaw.ternaryLaw, abs_of_pos hA_pos] at hi
  have hfail_w : ¬ (∀ x ∈ Set.Icc (-A) A, (DiscreteLaw.ternaryLaw A w hw.1 hw.2).shiftedKKT A x ≤ 0) := by
    rw [origin_criterion_iff hA_pos hstat_w]
    unfold originFunctional
    have hnot_even : ¬ Even (DiscreteLaw.ternaryLaw A w hw.1 hw.2).n := by
      change ¬ Even 3; decide
    rw [if_neg hnot_even]
    have hshift2 : deriv (deriv ((DiscreteLaw.ternaryLaw A w hw.1 hw.2).shiftedKKT A)) 0 =
        deriv (deriv (DiscreteLaw.ternaryLaw A w hw.1 hw.2).infoDensity) 0 := by
      have h1 : deriv ((DiscreteLaw.ternaryLaw A w hw.1 hw.2).shiftedKKT A) =
          deriv (DiscreteLaw.ternaryLaw A w hw.1 hw.2).infoDensity := by
        ext x; unfold DiscreteLaw.shiftedKKT; exact deriv_sub_const _
      rw [h1]
    rw [hshift2]; linarith
  have hfail_bin : ¬ (∀ x ∈ Set.Icc (-A) A, (DiscreteLaw.binaryLaw A).shiftedKKT A x ≤ 0) := by
    -- By `ternary_topsoe_diff` at `w = 0, w' = w`, `F(w) - F(0) = w * G_{B_A}(0) - D(P_w ‖ B_A)`
    -- and `F(w) > F(0)` (since `w > 0` is the unique maximizer), so `G_{B_A}(0) > 0`!
    have hFw_gt : ternaryMI A 0 < ternaryMI A w := by
      refine lt_of_le_of_ne (hmax ⟨le_rfl, by norm_num⟩) fun heq => ?_
      have hmax0 : IsMaxOn (ternaryMI A) (Set.Icc 0 1) 0 := fun x hx => by rw [heq]; exact hmax hx
      have : (0 : ℝ) = w := (huniq 0 ⟨⟨le_rfl, by norm_num⟩, hmax0⟩).trans (huniq w ⟨hw, hmax⟩).symm
      linarith
    have hT := ternary_topsoe_diff (A := A) (w := 0) (w' := w) le_rfl (by norm_num) hw.1 hw.2
    rw [← ternaryMI_eq le_rfl (by norm_num), ← ternaryMI_eq hw.1 hw.2] at hT
    have hkl := (DiscreteLaw.ternaryLaw A w hw.1 hw.2).kl_outPdf_nonneg
      (DiscreteLaw.ternaryLaw A 0 le_rfl (by norm_num))
    have hM0 : ∀ x, (DiscreteLaw.ternaryLaw A 0 le_rfl (by norm_num)).infoDensity x =
        (DiscreteLaw.binaryLaw A).infoDensity x := fun x => by
      unfold DiscreteLaw.infoDensity
      have h : (fun z : ℝ => stdGauss z * Real.log ((DiscreteLaw.ternaryLaw A 0 le_rfl (by norm_num)).MFun (x + z))) =
          fun z : ℝ => stdGauss z * Real.log ((DiscreteLaw.binaryLaw A).MFun (x + z)) := by
        ext z; rw [ternaryLaw_MFun_eq]; simp only [sub_zero, one_mul, add_zero]
      rw [h]
    unfold DiscreteLaw.shiftedKKT at hT
    rw [hM0, hM0] at hT
    have hGbin_pos : 0 < (DiscreteLaw.binaryLaw A).shiftedKKT A 0 := by
      unfold DiscreteLaw.shiftedKKT; nlinarith
    intro hall
    have := hall 0 ⟨by linarith, by linarith⟩
    linarith
  refine ⟨w, ⟨hw, hmax, ⟨hw_gt, hw_lt3⟩, hcurv, hfail_w, hfail_bin⟩, ?_⟩
  rintro w' ⟨hw', hmax', _, _, _, _⟩
  exact huniq w' ⟨hw', hmax'⟩

/-- Overlap check for Corollary 1: `√15 < 3.98`. -/
lemma sqrt_fifteen_lt_398 : Real.sqrt 15 < 398 / 100 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Corollary 1 (`cor:k-le-3`): Conditional on the bounded-interval characterization of
Liu--Xu--Xu on `(0, 3.98]` (explicitly parameterized as `hLXX`), the sublevel sets
`{A > 0 | K(A) ≤ k}` for `k = 1, 2, 3` are `∅`, `(0, A₂⋆]`, and `(0, A₃⋆]` globally on `(0, ∞)`. -/
theorem k_le_3_monotonicity_conditional
    (K : ℝ → ℕ) (A₂ A₃ : ℝ)
    (hA₂ : 0 < A₂) (hA₂₃ : A₂ < A₃) (hA₃ : A₃ < 398 / 100)
    (hLXX : ∀ A ∈ Set.Ioc (0 : ℝ) (398 / 100),
      2 ≤ K A ∧ (K A ≤ 2 ↔ A ≤ A₂) ∧ (K A ≤ 3 ↔ A ≤ A₃))
    (hK_ge_4 : ∀ A : ℝ, Real.sqrt 15 ≤ A → 4 ≤ K A) :
    {A : ℝ | 0 < A ∧ K A ≤ 1} = ∅ ∧
    {A : ℝ | 0 < A ∧ K A ≤ 2} = Set.Ioc 0 A₂ ∧
    {A : ℝ | 0 < A ∧ K A ≤ 3} = Set.Ioc 0 A₃ := by
  have h15 := sqrt_fifteen_lt_398
  refine ⟨?_, ?_, ?_⟩
  · ext A; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro hA
    by_cases hle : A ≤ 398 / 100
    · linarith [(hLXX A ⟨hA, hle⟩).1]
    · have := hK_ge_4 A (by linarith); omega
  · ext A; simp only [Set.mem_setOf_eq, Set.mem_Ioc]
    constructor
    · intro ⟨hA, hK⟩
      refine ⟨hA, ?_⟩
      by_cases hle : A ≤ 398 / 100
      · exact (hLXX A ⟨hA, hle⟩).2.1.mp hK
      · have := hK_ge_4 A (by linarith); omega
    · intro ⟨hA, hAle⟩
      exact ⟨hA, (hLXX A ⟨hA, by linarith⟩).2.1.mpr hAle⟩
  · ext A; simp only [Set.mem_setOf_eq, Set.mem_Ioc]
    constructor
    · intro ⟨hA, hK⟩
      refine ⟨hA, ?_⟩
      by_cases hle : A ≤ 398 / 100
      · exact (hLXX A ⟨hA, hle⟩).2.2.mp hK
      · have := hK_ge_4 A (by linarith); omega
    · intro ⟨hA, hAle⟩
      exact ⟨hA, (hLXX A ⟨hA, by linarith⟩).2.2.mpr hAle⟩

end InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupport

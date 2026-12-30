import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.PrelimStruct
import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.SupportingLine
import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.PartitionDuality

/-!
# Section IV: Critical-Rate Extremality, High-Rate Exactness, and Unconditional GV Equivalence

Formalizes **Theorem 3** (`thm:gv_equiv`):
- **Part (1)** (`thm3_critical_rate_ordering`, `thm3_Er_eq_az_sub_R`, `thm3_high_rate_exact`):
  - `R_crit(W) = t_W^* < C(W)` and
    `(1/2) a_z < (1 - z) / (2 (1 + z) ln 2) < R_crit(BSC(p)) ≤ R_crit(W) ≤ (1 - z) / (1 + z) = R_crit(BEC(z))`.
  - `E_r(W, R) = a_z - R` on `[0, R_crit(W)]`.
  - `E_-(W, R) = E_+(W, R) = E_r(W, R) = E_sp(W, R)` on `[R_crit(W), C(W))`.
- **Part (2)** (`thm3_sW_lt_Rcrit`, `thm3_same_branch_gap_bound`):
  - `0 < s_W < R_crit(W)`.
  - Same-branch gap bound in both limit conventions `σ ∈ {-, +}`.
- **Part (3)** (`thm3_gv_equivalence`):
  - Unconditional equivalence between binary-input DMC reliability conjecture, BSC reliability conjecture,
    and asymptotic binary Gilbert–Varshamov tightness in both `liminf` and `limsup` conventions.
-/

noncomputable section

namespace InfoTheory.PaperProofs.DmcLowRateErrorExponent

open scoped BigOperators
open InfoTheory Finset Real
open InfoTheory.PaperProofs.DmcBinaryExpurgationSingleLetter

/-! ### Auxiliary Concavity of `φ(v) = h₂((1 - √(1 - v)) / 2)` on `[0, 1]` -/

/-- Auxiliary function `φ(v) = h₂((1 - √(1 - v)) / 2)` on `[0, 1]`. -/
def phiV (v : ℝ) : ℝ := binaryEntropy ((1 - Real.sqrt (1 - v)) / 2)

lemma phiV_zero : phiV 0 = 0 := by
  unfold phiV; norm_num [binaryEntropy_zero]

lemma phiV_one : phiV 1 = 1 := by
  unfold phiV; norm_num [binaryEntropy_half]

lemma phiV_eval_alpha {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    phiV (4 * α * (1 - α)) = binaryEntropy α := by
  unfold phiV
  have hsq : 1 - 4 * α * (1 - α) = (1 - 2 * α) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq_eq_abs]
  by_cases h : 0 ≤ 1 - 2 * α
  · rw [abs_of_nonneg h]; congr 1; ring
  · rw [abs_of_neg (not_le.mp h), ← binaryEntropy_symm]; congr 1; ring

/-- `artanh_aux t = (1/2) * log ((1 + t) / (1 - t))` satisfies `t < artanh_aux t` for `t ∈ (0, 1)`,
    and `t ↦ artanh_aux t / t` is strictly increasing on `(0, 1)`. -/
def artanhAux (t : ℝ) : ℝ := (1 / 2) * Real.log ((1 + t) / (1 - t))

lemma hasDerivAt_artanhAux {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    HasDerivAt artanhAux (1 / (1 - t ^ 2)) t := by
  unfold artanhAux
  have h1p : 1 + t ≠ 0 := by linarith
  have h1m : 1 - t ≠ 0 := by linarith
  have hdiv : HasDerivAt (fun x => (1 + x) / (1 - x)) ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t :=
    ((hasDerivAt_id t).const_add 1).div ((hasDerivAt_id t).const_sub 1) h1m
  have hlog := (hdiv.log (div_ne_zero h1p h1m)).const_mul (1 / 2)
  refine hlog.congr_deriv ?_
  field_simp [h1p, h1m, show 1 - t ^ 2 ≠ 0 by nlinarith]
  ring

lemma artanhAux_gt_self {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : t < artanhAux t := by
  have h0 : artanhAux 0 - 0 = 0 := by unfold artanhAux; norm_num
  suffices h : 0 < artanhAux t - t by linarith
  rw [← h0]
  have hcont : ContinuousOn (fun x => artanhAux x - x) (Set.Icc 0 t) := fun x hx =>
    ((hasDerivAt_artanhAux (by linarith [hx.1]) (by linarith [hx.2])).sub (hasDerivAt_id x)).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) hcont ?_ ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0
  intro x hx
  rw [interior_Icc] at hx
  have hd : HasDerivAt (fun u => artanhAux u - u) (1 / (1 - x ^ 2) - 1) x :=
    (hasDerivAt_artanhAux (by linarith [hx.1]) (by linarith [hx.2])).sub (hasDerivAt_id x)
  rw [hd.deriv]
  have h1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h2 : 1 / (1 - x ^ 2) - 1 = x ^ 2 / (1 - x ^ 2) := by field_simp [ne_of_gt h1]; ring
  rw [h2]
  exact div_pos (sq_pos_of_pos hx.1) h1

lemma artanhAux_div_strictMono : StrictMonoOn (fun t => artanhAux t / t) (Set.Ioo 0 1) := by
  have hcont : ContinuousOn (fun t => artanhAux t / t) (Set.Ioo 0 1) := fun x hx =>
    ((hasDerivAt_artanhAux (by linarith [hx.1]) hx.2).div (hasDerivAt_id x) (ne_of_gt hx.1)).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) hcont ?_
  intro x hx
  rw [interior_Ioo] at hx
  have hd0 : HasDerivAt (fun t => artanhAux t / t) ((1 / (1 - x ^ 2) * x - artanhAux x * 1) / x ^ 2) x :=
    (hasDerivAt_artanhAux (by linarith [hx.1]) hx.2).div (hasDerivAt_id x) (ne_of_gt hx.1)
  rw [hd0.deriv]
  -- Numerator is `x / (1 - x^2) - artanhAux x`, which is `> 0` on `(0, 1)`!
  have hnum_pos : 0 < x / (1 - x ^ 2) - artanhAux x := by
    have h0 : (0 : ℝ) / (1 - 0 ^ 2) - artanhAux 0 = 0 := by unfold artanhAux; norm_num
    rw [← h0]
    have hd : ∀ u ∈ Set.Icc (0 : ℝ) x,
        HasDerivAt (fun y => y / (1 - y ^ 2) - artanhAux y) (2 * u ^ 2 / (1 - u ^ 2) ^ 2) u := by
      intro u hu
      have h1u : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2, hx.2]
      have hden : HasDerivAt (fun y => 1 - y ^ 2) (-(2 * u)) u := by
        have h := ((hasDerivAt_pow 2 u).const_sub 1)
        refine h.congr_deriv ?_; ring
      have hq := (hasDerivAt_id u).div hden h1u
      have ha := hasDerivAt_artanhAux (t := u) (by linarith [hu.1]) (by linarith [hu.2, hx.2])
      refine (hq.sub ha).congr_deriv ?_
      simp only [id]; field_simp [h1u]; ring
    have hc : ContinuousOn (fun y => y / (1 - y ^ 2) - artanhAux y) (Set.Icc 0 x) :=
      fun u hu => (hd u hu).continuousAt.continuousWithinAt
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) hc ?_ ⟨le_rfl, hx.1.le⟩ ⟨hx.1.le, le_rfl⟩ hx.1
    intro u hu
    rw [interior_Icc] at hu
    rw [(hd u ⟨hu.1.le, hu.2.le⟩).deriv]
    have hu0 : 0 < u := hu.1
    have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2, hx.2]
    exact div_pos (mul_pos zero_lt_two (sq_pos_of_pos hu0)) (sq_pos_of_pos h1u)
  have hrew : (1 / (1 - x ^ 2) * x - artanhAux x * 1) / x ^ 2 =
      (x / (1 - x ^ 2) - artanhAux x) / x ^ 2 := by ring
  rw [hrew]
  exact div_pos hnum_pos (sq_pos_of_pos hx.1)

lemma phiV_concaveOn : ConcaveOn ℝ (Set.Icc 0 1) phiV := by
  have hcont : ContinuousOn phiV (Set.Icc 0 1) := by
    unfold phiV
    refine continuousOn_binaryEntropy.comp ?_ ?_
    · exact ((continuousOn_const.sub ((continuousOn_const.sub continuousOn_id).sqrt)).div_const 2)
    · intro v hv
      have hs0 : 0 ≤ Real.sqrt (1 - v) := Real.sqrt_nonneg _
      have hs1 : Real.sqrt (1 - v) ≤ 1 := by rw [Real.sqrt_le_one]; linarith [hv.1]
      exact ⟨by linarith, by linarith⟩
  have hderiv : ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt phiV (artanhAux (Real.sqrt (1 - v)) / (2 * Real.log 2 * Real.sqrt (1 - v))) v := by
    intro v hv
    set t := Real.sqrt (1 - v)
    have ht0 : 0 < t := Real.sqrt_pos.mpr (by linarith [hv.2])
    have ht1 : t < 1 := by rw [Real.sqrt_lt' one_pos]; norm_num; linarith [hv.1]
    have hinner : HasDerivAt (fun x => (1 - Real.sqrt (1 - x)) / 2) (1 / (4 * t)) v := by
      have h1 : HasDerivAt (fun x => 1 - x) (-1) v := (hasDerivAt_id v).const_sub 1
      have h2 : HasDerivAt (fun x => Real.sqrt (1 - x)) (-1 / (2 * t)) v := by
        have h := h1.sqrt (by linarith [hv.2] : 1 - v ≠ 0)
        refine h.congr_deriv ?_; ring
      have h3 := (h2.const_sub 1).div_const 2
      refine h3.congr_deriv ?_; ring
    have hbe0 : HasDerivAt binaryEntropy (log2 ((1 - (1 - t) / 2) / ((1 - t) / 2))) ((1 - t) / 2) :=
      hasDerivAt_binaryEntropy (by linarith) (by linarith)
    have hcomp : HasDerivAt (fun x => binaryEntropy ((1 - Real.sqrt (1 - x)) / 2))
        (log2 ((1 - (1 - t) / 2) / ((1 - t) / 2)) * (1 / (4 * t))) v := by
      simpa [Function.comp_def] using hbe0.comp v hinner
    unfold phiV
    refine hcomp.congr_deriv ?_
    unfold log2 artanhAux
    have hfrac : (1 - (1 - t) / 2) / ((1 - t) / 2) = (1 + t) / (1 - t) := by
      field_simp [show 1 - t ≠ 0 by linarith]; ring
    rw [hfrac]
    have hln2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
    field_simp [hln2, ne_of_gt ht0]; ring
  have hanti : AntitoneOn (deriv phiV) (interior (Set.Icc (0 : ℝ) 1)) := by
    intro v₁ hv₁ v₂ hv₂ hlt
    rcases eq_or_lt_of_le hlt with rfl | hlt
    · exact le_rfl
    rw [interior_Icc] at hv₁ hv₂
    rw [(hderiv v₁ hv₁).deriv, (hderiv v₂ hv₂).deriv]
    set t₁ := Real.sqrt (1 - v₁)
    set t₂ := Real.sqrt (1 - v₂)
    have ht1_mem : t₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.sqrt_pos.mpr (by linarith [hv₁.2]), by rw [Real.sqrt_lt' one_pos]; norm_num; linarith [hv₁.1]⟩
    have ht2_mem : t₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.sqrt_pos.mpr (by linarith [hv₂.2]), by rw [Real.sqrt_lt' one_pos]; norm_num; linarith [hv₂.1]⟩
    have ht_lt : t₂ < t₁ := Real.sqrt_lt_sqrt (by linarith [hv₂.2]) (by linarith)
    have hmono := artanhAux_div_strictMono ht2_mem ht1_mem ht_lt
    have hrew1 : artanhAux t₁ / (2 * Real.log 2 * t₁) = (artanhAux t₁ / t₁) / (2 * Real.log 2) := by ring
    have hrew2 : artanhAux t₂ / (2 * Real.log 2 * t₂) = (artanhAux t₂ / t₂) / (2 * Real.log 2) := by ring
    rw [hrew1, hrew2]
    exact (div_lt_div_of_pos_right hmono (mul_pos zero_lt_two (Real.log_pos one_lt_two))).le
  refine hanti.concaveOn_of_deriv (convex_Icc 0 1) hcont ?_
  intro v hv
  rw [interior_Icc] at hv
  exact (hderiv v hv).differentiableAt.differentiableWithinAt

/-- Lower bound `u / (2 ln 2) < 1 - φ(1 - u)` for `u ∈ (0, 1)`. -/
lemma u_div_two_ln2_lt_one_sub_phiV {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    u / (2 * Real.log 2) < 1 - phiV (1 - u) := by
  set t := Real.sqrt u
  have ht0 : 0 < t := Real.sqrt_pos.mpr hu0
  have ht1 : t < 1 := by rw [Real.sqrt_lt' one_pos]; norm_num; exact hu1
  have ht2 : t ^ 2 = u := Real.sq_sqrt hu0.le
  have hphi_eq : phiV (1 - u) = binaryEntropy ((1 - t) / 2) := by
    unfold phiV; rw [sub_sub_cancel]
  rw [hphi_eq, ← ht2]
  -- `f(x) = 1 - h₂((1 - x)/2) - x² / (2 ln 2)` has `f(0) = 0` and `f'(x) = (artanhAux x - x) / ln 2 > 0`
  set f : ℝ → ℝ := fun x => 1 - binaryEntropy ((1 - x) / 2) - x ^ 2 / (2 * Real.log 2)
  have hf0 : f 0 = 0 := by unfold f; norm_num [binaryEntropy_half]
  suffices h : 0 < f t by unfold f at h; linarith
  rw [← hf0]
  have hd : ∀ x ∈ Set.Ioo (0 : ℝ) t, HasDerivAt f ((artanhAux x - x) / Real.log 2) x := by
    intro x hx
    have hx1 : x < 1 := lt_trans hx.2 ht1
    have hlin : HasDerivAt (fun y => (1 - y) / 2) (-(1 / 2)) x := by
      have h := ((hasDerivAt_id x).const_sub 1).div_const 2
      refine h.congr_deriv ?_; ring
    have hbe0 : HasDerivAt binaryEntropy (log2 ((1 - (1 - x) / 2) / ((1 - x) / 2))) ((1 - x) / 2) :=
      hasDerivAt_binaryEntropy (by linarith) (by linarith [hx.1])
    have hbe : HasDerivAt (fun y => binaryEntropy ((1 - y) / 2))
        (log2 ((1 - (1 - x) / 2) / ((1 - x) / 2)) * -(1 / 2)) x := by
      simpa [Function.comp_def] using hbe0.comp x hlin
    have hsq : HasDerivAt (fun y => y ^ 2 / (2 * Real.log 2)) (x / Real.log 2) x := by
      have h := (hasDerivAt_pow 2 x).div_const (2 * Real.log 2)
      refine h.congr_deriv ?_
      have hln2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
      field_simp [hln2]; ring
    have htot := (hbe.const_sub 1).sub hsq
    unfold f
    refine htot.congr_deriv ?_
    unfold log2 artanhAux
    have hfrac : (1 - (1 - x) / 2) / ((1 - x) / 2) = (1 + x) / (1 - x) := by
      field_simp [show 1 - x ≠ 0 by linarith]; ring
    rw [hfrac]
    have hln2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
    field_simp [hln2]
  have hcont : ContinuousOn f (Set.Icc 0 t) := by
    unfold f
    refine (continuousOn_const.sub (continuousOn_binaryEntropy.comp
      (f := fun x : ℝ => (1 - x) / 2)
      ((continuousOn_const.sub continuousOn_id).div_const 2) (fun x hx => by
        show (1 - x) / 2 ∈ Set.Icc (0 : ℝ) 1
        exact ⟨by linarith [hx.2], by linarith [hx.1]⟩))).sub
      ((continuousOn_id.pow 2).div_const _)
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) hcont ?_ ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0
  intro x hx
  rw [interior_Icc] at hx
  rw [(hd x hx).deriv]
  exact div_pos (sub_pos.mpr (artanhAux_gt_self hx.1 (lt_trans hx.2 ht1))) (Real.log_pos one_lt_two)

/-! ### Exact `tWStar` Values for `BSC(p)` and `BEC(z)` -/

lemma bhatt_bsc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bhatt (bsc p hp0 hp1) = 2 * Real.sqrt (p * (1 - p)) := by
  unfold bhatt bsc
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
  rw [mul_comm (1 - p) p]; ring

lemma bhatt_bec {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    bhatt (bec z hz0 hz1) = z := by
  unfold bhatt bec
  simp only [Fintype.sum_option, Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
    mul_zero, zero_mul, Real.sqrt_zero, add_zero, zero_add]
  exact Real.sqrt_mul_self hz0

lemma tWStar_bec {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    tWStar (bec z hz0.le hz1.le) = (1 - z) / (1 + z) := by
  unfold tWStar QYStar alphaPost
  rw [bhatt_bec hz0.le hz1.le]
  simp only [Fintype.sum_option, Fintype.sum_bool, bec, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
    Real.sqrt_zero, add_zero, zero_add]
  have hz_ne : Real.sqrt z + Real.sqrt z ≠ 0 := by have := Real.sqrt_pos.mpr hz0; linarith
  have h1z_ne : Real.sqrt (1 - z) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  simp only [hz_ne, h1z_ne, ↓reduceIte]
  have hhalf : Real.sqrt z / (Real.sqrt z + Real.sqrt z) = 1 / 2 := by
    have hs : Real.sqrt z ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hz0)
    field_simp [hs]; ring
  rw [hhalf, div_self h1z_ne, zero_div, binaryEntropy_half, binaryEntropy_one, binaryEntropy_zero]
  have hsq : (Real.sqrt z + Real.sqrt z) ^ 2 = 4 * z := by
    have : (Real.sqrt z + Real.sqrt z) ^ 2 = 4 * (Real.sqrt z) ^ 2 := by ring
    rw [this, Real.sq_sqrt hz0.le]
  rw [hsq]
  have h1z : 1 + z ≠ 0 := by linarith
  field_simp [h1z]; ring

lemma tWStar_bsc {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    tWStar (bsc p hp0.le (by linarith)) = 1 - phiV (1 - (1 - bhatt (bsc p hp0.le (by linarith))) / (1 + bhatt (bsc p hp0.le (by linarith)))) := by
  set W := bsc p hp0.le (by linarith)
  have h1mp : 0 < 1 - p := by linarith
  have hα_const : ∀ y : Bool, 4 * alphaPost W y * (1 - alphaPost W y) =
      2 * bhatt W / (1 + bhatt W) := by
    intro y
    have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
    have hs1p : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr h1mp
    have hsum_ne : Real.sqrt (1 - p) + Real.sqrt p ≠ 0 := by linarith
    have hsum_ne' : Real.sqrt p + Real.sqrt (1 - p) ≠ 0 := by linarith
    have hz : bhatt W = 2 * Real.sqrt (p * (1 - p)) := bhatt_bsc hp0.le (by linarith)
    have h1z : 1 + bhatt W = (Real.sqrt p + Real.sqrt (1 - p)) ^ 2 := by
      rw [hz, add_sq, Real.sq_sqrt hp0.le, Real.sq_sqrt h1mp.le, mul_assoc, ← Real.sqrt_mul hp0.le]
      ring
    rw [h1z, hz, Real.sqrt_mul hp0.le]
    unfold alphaPost W bsc
    cases y
    · simp only [↓reduceIte, Bool.true_eq_false, hsum_ne]
      field_simp [hsum_ne, hsum_ne']; ring
    · simp only [↓reduceIte, Bool.false_eq_true, hsum_ne']
      field_simp [hsum_ne']; ring
  unfold tWStar
  congr 1
  have h1 : 1 - (1 - bhatt W) / (1 + bhatt W) = 2 * bhatt W / (1 + bhatt W) := by
    have : 1 + bhatt W ≠ 0 := by have := bhatt_nonneg W; linarith
    field_simp [this]; ring
  rw [h1]
  have hpt : ∀ y : Bool, QYStar W y * binaryEntropy (alphaPost W y) =
      QYStar W y * phiV (2 * bhatt W / (1 + bhatt W)) := fun y => by
    have hα := alphaPost_mem_Icc W y
    rw [← phiV_eval_alpha hα.1 hα.2, hα_const y]
  simp_rw [hpt, ← Finset.sum_mul, QYStar_sum_one W, one_mul]

/-! ### Theorem 3(1): Critical-Rate Extremality and High-Rate Exactness -/

/-- **Theorem 3(1) (Critical-rate extremality chain):** -/
theorem thm3_critical_rate_ordering {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (hW : DistinctOverlapping W) (hGal : GallagerAchievabilityInput W) :
    let z := bhatt W
    let p := pMatched z
    have hp0 : 0 < p := by
      unfold p pMatched
      have h1 : Real.sqrt (1 - z ^ 2) < 1 := by
        rw [Real.sqrt_lt' one_pos]; nlinarith [hW.1, hW.2]
      linarith
    have hp1 : p < 1 / 2 := by
      unfold p pMatched
      have h1 : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hW.1, hW.2])
      linarith
    tWStar W < W.capacity ∧
    (1 / 2) * aParam z < (1 - z) / (2 * (1 + z) * Real.log 2) ∧
    (1 - z) / (2 * (1 + z) * Real.log 2) < tWStar (bsc p hp0.le (by linarith)) ∧
    tWStar (bsc p hp0.le (by linarith)) ≤ tWStar W ∧
    tWStar W ≤ (1 - z) / (1 + z) ∧
    (1 - z) / (1 + z) = tWStar (bec z hW.1.le hW.2.le) := by
  intro z p hp0 hp1
  -- `bhatt (bsc p) = z`
  have hbhatt_p : bhatt (bsc p hp0.le (by linarith)) = z := by
    rw [bhatt_bsc hp0.le (by linarith)]
    unfold p pMatched
    have h1 : (1 - Real.sqrt (1 - z ^ 2)) / 2 * (1 - (1 - Real.sqrt (1 - z ^ 2)) / 2) = z ^ 2 / 4 := by
      have hsq : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by nlinarith [hW.1, hW.2])
      nlinarith
    rw [h1, Real.sqrt_div (sq_nonneg z), Real.sqrt_sq hW.1.le]
    have h4 : Real.sqrt 4 = 2 := by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    rw [h4]; ring
  set u := (1 - z) / (1 + z)
  have hu0 : 0 < u := div_pos (by linarith [hW.2]) (by linarith [hW.1])
  have hu1 : u < 1 := (div_lt_one (by linarith [hW.1])).mpr (by linarith [hW.1])
  -- 1. `tWStar W < a_z ≤ C(W)` from strictness of Theorem 1 at `ρ = 0`
  have ht_lt_C : tWStar W < W.capacity := by
    have h0 := thm_supporting_line_strict W hW le_rfl zero_ne_one
    rw [AW_zero] at h0
    linarith [hGal.az_le_capacity]
  -- 2. `(1/2) a_z < u / (2 ln 2)` via `ln(1 + u) < u`
  have h1_lt : (1 / 2) * aParam z < u / (2 * Real.log 2) := by
    have ha_eq : aParam z = Real.log (1 + u) / Real.log 2 := by
      unfold aParam log2 u
      have h1 : 1 + (1 - z) / (1 + z) = 2 / (1 + z) := by field_simp [show 1 + z ≠ 0 by linarith [hW.1]]; ring
      rw [h1, Real.log_div two_ne_zero (show 1 + z ≠ 0 by linarith [hW.1]), sub_div,
          div_self (ne_of_gt (Real.log_pos one_lt_two))]
    rw [ha_eq]
    have hln : Real.log (1 + u) < u := by
      have h := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + u) (by linarith : 1 + u ≠ 1)
      linarith
    have hln2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have : (1 / 2) * (Real.log (1 + u) / Real.log 2) = Real.log (1 + u) / (2 * Real.log 2) := by ring
    rw [this]
    exact div_lt_div_of_pos_right hln (by linarith)
  -- 3. `u / (2 ln 2) < tWStar (bsc p) = 1 - phiV (1 - u)`
  have h2_lt : u / (2 * Real.log 2) < tWStar (bsc p hp0.le (by linarith)) := by
    rw [tWStar_bsc hp0 hp1, hbhatt_p]
    exact u_div_two_ln2_lt_one_sub_phiV hu0 hu1
  -- 4 & 5. `1 - phiV (1 - u) ≤ tWStar W ≤ u` by concavity of `phiV` on `[0, 1]`
  have hmean_v : ∑ y : β, QYStar W y * (4 * alphaPost W y * (1 - alphaPost W y)) = 1 - u := by
    rw [QYStar_four_alpha_one_sub_alpha_mean W]
    unfold u z; field_simp [show 1 + bhatt W ≠ 0 by linarith [hW.1]]; ring
  have hmem_v : ∀ y : β, 4 * alphaPost W y * (1 - alphaPost W y) ∈ Set.Icc (0 : ℝ) 1 := fun y => by
    have hα := alphaPost_mem_Icc W y
    exact ⟨by nlinarith, by nlinarith [sq_nonneg (2 * alphaPost W y - 1)]⟩
  have hjen_hi : ∑ y : β, QYStar W y * binaryEntropy (alphaPost W y) ≤ phiV (1 - u) := by
    have hrew : ∑ y : β, QYStar W y * binaryEntropy (alphaPost W y) =
        ∑ y : β, QYStar W y * phiV (4 * alphaPost W y * (1 - alphaPost W y)) :=
      Finset.sum_congr rfl fun y _ => by rw [phiV_eval_alpha (alphaPost_mem_Icc W y).1 (alphaPost_mem_Icc W y).2]
    rw [hrew, ← hmean_v]
    simpa [smul_eq_mul] using phiV_concaveOn.le_map_sum (t := Finset.univ) (w := QYStar W)
      (p := fun y => 4 * alphaPost W y * (1 - alphaPost W y))
      (fun y _ => QYStar_nonneg W y) (QYStar_sum_one W) (fun y _ => hmem_v y)
  have hjen_lo : 1 - u ≤ ∑ y : β, QYStar W y * binaryEntropy (alphaPost W y) := by
    have hpt : ∀ y : β, 4 * alphaPost W y * (1 - alphaPost W y) ≤ binaryEntropy (alphaPost W y) := by
      intro y
      have hα := alphaPost_mem_Icc W y
      rw [← phiV_eval_alpha hα.1 hα.2]
      set v := 4 * alphaPost W y * (1 - alphaPost W y)
      have hv := hmem_v y
      have hc := phiV_concaveOn.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        (show 0 ≤ 1 - v by linarith [hv.2]) hv.1 (by ring : (1 - v) + v = 1)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, phiV_zero, phiV_one] at hc
      exact hc
    rw [← hmean_v]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpt y) (QYStar_nonneg W y)
  have h3_le : tWStar (bsc p hp0.le (by linarith)) ≤ tWStar W := by
    rw [tWStar_bsc hp0 hp1, hbhatt_p]; unfold tWStar; linarith
  have h4_le : tWStar W ≤ u := by unfold tWStar; linarith
  have h5_eq : u = tWStar (bec z hW.1.le hW.2.le) := (tWStar_bec hW.1 hW.2).symm
  have hu_rew : u / (2 * Real.log 2) = (1 - z) / (2 * (1 + z) * Real.log 2) := by
    unfold u; rw [div_div]; ring
  rw [← hu_rew]
  exact ⟨ht_lt_C, h1_lt, h2_lt, h3_le, h4_le, h5_eq⟩

/-- **Theorem 3(1) (`E_r(W, R) = a_z - R` on `[0, R_crit(W)]`):** -/
theorem thm3_Er_eq_az_sub_R {β : Type*} [Fintype β] (W : DMC Bool β)
    (hW : DistinctOverlapping W) {R : ℝ} (hR0 : 0 ≤ R) (hRcrit : R ≤ tWStar W) :
    randomCodingExponent W R = aParam (bhatt W) - R := by
  have hupper : ∀ (ρ : ℝ) (P : ProbDist Bool), 0 ≤ ρ → ρ ≤ 1 →
      gallagerE0 W ρ P - ρ * R ≤ aParam (bhatt W) - R := by
    intro ρ P hρ0 hρ1
    have h1 := gallagerE0_le_supportingMid W hW hρ0 P
    have h2 := (thm_supporting_line_bounds W hW hρ0).2
    nlinarith
  unfold randomCodingExponent
  apply le_antisymm
  · refine csSup_le ⟨aParam (bhatt W) - R, 1, ProbDist.uniform, zero_le_one, le_rfl, ?_⟩ ?_
    · change aParam (bhatt W) - R = gallagerE0 W 1 ProbDist.uniform - 1 * R
      rw [gallagerE0_one_uniform W, one_mul]
    · rintro v ⟨ρ, P, hρ0, hρ1, rfl⟩
      exact hupper ρ P hρ0 hρ1
  · refine le_csSup ⟨aParam (bhatt W) - R, ?_⟩ ⟨1, ProbDist.uniform, zero_le_one, le_rfl, ?_⟩
    · rintro v ⟨ρ, P, hρ0, hρ1, rfl⟩; exact hupper ρ P hρ0 hρ1
    · change aParam (bhatt W) - R = gallagerE0 W 1 ProbDist.uniform - 1 * R
      rw [gallagerE0_one_uniform W, one_mul]

/-- The list converse bounds each achievable limsup exponent. -/
lemma E_plus_admissible_bdd {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (hList : PrefixListConverseInput W)
    {r : ℝ} (hr0 : 0 < r) (hrC : r < W.capacity) :
    BddAbove { E : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) } := by
  refine ⟨spherePackingExponent W r, fun E hE => ?_⟩
  by_contra hgt
  push Not at hgt
  set ε := (E - spherePackingExponent W r) / 3
  have hε0 : 0 < ε := by unfold ε; linarith
  obtain ⟨δ, H₀, hδ0, hlb⟩ := hList.prefix_list_lb r ε hr0 hrC hε0
  obtain ⟨n, hn, hmin_le⟩ := hE ε hε0 (max H₀ 1)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnH : H₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r))
  have hM_ge : (2 : ℝ) ^ ((n : ℝ) * (r - δ)) ≤ (M : ℝ) / (1 : ℝ) := by
    rw [div_one]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)).trans
      (Nat.le_ceil ((2 : ℝ) ^ ((n : ℝ) * r)))
  have hmin_ge : (2 : ℝ) ^ (-(n : ℝ) * (spherePackingExponent W r + ε)) ≤ dmcMinError W n M := by
    unfold dmcMinError
    have hMpos : 1 ≤ M := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos zero_lt_two _)
    refine le_csInf ⟨_, fun _ _ => false, fun _ => ⟨0, by omega⟩, rfl⟩ ?_
    rintro e ⟨enc, dec, rfl⟩
    have hlist := hlb n M 1 enc hnH le_rfl (by simpa using hM_ge)
    have havg_ge : dmcListMinError W n M 1 enc ≤ dmcAvgError W n M enc dec := by
      unfold dmcListMinError
      refine csInf_le ⟨0, fun e1 ⟨d1, _, he1⟩ => he1 ▸ by
        unfold dmcListAvgError; split_ifs
        · exact le_rfl
        · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun y _ => by
            split_ifs <;> [exact le_rfl; exact (W.power n).nonneg _ _])⟩
        ⟨fun y => {dec y}, fun y => by simp, ?_⟩
      unfold dmcAvgError dmcListAvgError; split_ifs
      · rfl
      · congr 1; refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => by
          simp [Finset.mem_singleton, ne_comm]
    exact hlist.trans havg_ge
  have hexp := (Real.rpow_le_rpow_left_iff one_lt_two).mp (hmin_ge.trans hmin_le)
  have hlt_exp : spherePackingExponent W r + ε < E - ε := by unfold ε; linarith
  nlinarith

private lemma codeMinError_le_one {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (n M : ℕ) (hM : 0 < M) : dmcMinError W n M ≤ 1 := by
  let enc : Fin M → Fin n → Bool := fun _ _ => false
  let dec : (Fin n → β) → Fin M := fun _ => ⟨0, hM⟩
  have hbdd : BddBelow {e : ℝ | ∃ (f : Fin M → Fin n → Bool) (g : (Fin n → β) → Fin M),
      e = dmcAvgError W n M f g} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨f, g, rfl⟩
    exact dmcAvgError_nonneg W n M f g
  have hmin : dmcMinError W n M ≤ dmcAvgError W n M enc dec :=
    csInf_le hbdd ⟨enc, dec, rfl⟩
  refine hmin.trans ?_
  unfold dmcAvgError
  rw [if_neg hM.ne']
  have hsum : (∑ m : Fin M, ∑ y : Fin n → β,
      if dec y ≠ m then (W.power n).trans (enc m) y else 0) ≤ (M : ℝ) := by
    calc
      _ ≤ ∑ m : Fin M, ∑ y : Fin n → β, (W.power n).trans (enc m) y :=
        Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun y _ => by
          split_ifs
          · exact le_rfl
          · exact (W.power n).nonneg (enc m) y
      _ = _ := by simp only [(W.power n).sum_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
    (one_div_mul_cancel (Nat.cast_ne_zero.mpr hM.ne'))

private lemma zero_admissible_exponent {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (r : ℝ) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r))) ≤
      (2 : ℝ) ^ (-(n : ℝ) * (0 - ε)) :=
  (codeMinError_le_one W n _ (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos zero_lt_two _))).trans
    (Real.one_le_rpow one_le_two (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))

/-- The liminf admissible exponents are a subset of the limsup admissible exponents. -/
lemma E_minus_admissible_bdd {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (hList : PrefixListConverseInput W)
    {r : ℝ} (hr0 : 0 < r) (hrC : r < W.capacity) :
    BddAbove { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) } := by
  refine (E_plus_admissible_bdd W hList hr0 hrC).mono ?_
  intro E hE ε hε N
  obtain ⟨N₀, hN₀⟩ := hE ε hε
  exact ⟨max N N₀, le_max_left _ _, hN₀ (max N N₀) (le_max_right _ _)⟩

private lemma zero_mem_E_minus {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (r : ℝ) :
    (0 : ℝ) ∈ {E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε))} :=
  fun ε hε => ⟨0, fun n _ => zero_admissible_exponent W r hε n⟩

lemma E_minus_nonnegative {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (hList : PrefixListConverseInput W)
    {r : ℝ} (hr0 : 0 < r) (hrC : r < W.capacity) : 0 ≤ E_minus W r := by
  unfold E_minus reliabilityFunction
  exact le_csSup (E_minus_admissible_bdd W hList hr0 hrC)
    (zero_mem_E_minus W r)

/-- Helper: `E_-(W, r) ≤ E_+(W, r)` whenever `PrefixListConverseInput W` holds. -/
lemma lem_E_minus_le_E_plus {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (hList : PrefixListConverseInput W)
    {r : ℝ} (hr0 : 0 < r) (hrC : r < W.capacity) :
    E_minus W r ≤ E_plus W r := by
  unfold E_minus reliabilityFunction E_plus
  refine csSup_le_csSup (E_plus_admissible_bdd W hList hr0 hrC)
    ⟨0, zero_mem_E_minus W r⟩ ?_
  intro E hE ε hε N
  obtain ⟨N₀, hN₀⟩ := hE ε hε
  exact ⟨max N N₀, le_max_left _ _, hN₀ (max N N₀) (le_max_right _ _)⟩

/-- **Theorem 3(1) (High-rate exactness on `[R_crit(W), C(W))`):**
    `E_sp(W, R) = E_r(W, R)` and `E_-(W, R) = E_+(W, R) = E_r(W, R) = E_sp(W, R)`. -/
theorem thm3_high_rate_exact {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (hW : DistinctOverlapping W)
    (hGal : GallagerAchievabilityInput W) (hList : PrefixListConverseInput W)
    {R : ℝ} (hRcrit : tWStar W ≤ R) (hRC : R < W.capacity) :
    let hR0 : 0 < R := by
      have hord := thm3_critical_rate_ordering W hW hGal
      have hz0 : 0 < bhatt W := hW.1
      have hz1 : bhatt W < 1 := hW.2
      have ha0 : 0 < aParam (bhatt W) := by
        unfold aParam
        have hlt : log2 (1 + bhatt W) < log2 2 := log2_lt_log2 (by linarith) (by linarith)
        rw [log2_two] at hlt; linarith
      linarith [hord.2.1, hord.2.2.1, hord.2.2.2.1]
    spherePackingExponent W R = randomCodingExponent W R ∧
    E_minus W R = randomCodingExponent W R ∧
    E_plus W R = randomCodingExponent W R := by
  intro hR0
  have ht0 : 0 < tWStar W := by
    have hord := thm3_critical_rate_ordering W hW hGal
    have hz0 : 0 < bhatt W := hW.1
    have hz1 : bhatt W < 1 := hW.2
    have ha0 : 0 < aParam (bhatt W) := by
      unfold aParam
      have hlt : log2 (1 + bhatt W) < log2 2 := log2_lt_log2 (by linarith) (by linarith)
      rw [log2_two] at hlt; linarith
    linarith [hord.2.1, hord.2.2.1, hord.2.2.2.1]
  -- Show `E_sp(W, R) = E_r(W, R)`
  have hEr_bdd : BddAbove { v : ℝ | ∃ (ρ : ℝ) (P : ProbDist Bool), 0 ≤ ρ ∧ ρ ≤ 1 ∧ v = gallagerE0 W ρ P - ρ * R } := by
    refine ⟨aParam (bhatt W), ?_⟩
    rintro v ⟨ρ, P, hρ0, hρ1, rfl⟩
    have h1 := (gallagerE0_le_supportingMid W hW hρ0 P).trans (thm_supporting_line_bounds W hW hρ0).2
    have h2 : (ρ - 1) * tWStar W ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) ht0.le
    nlinarith
  have hEsp_eq_Er : spherePackingExponent W R = randomCodingExponent W R := by
    apply le_antisymm
    · unfold spherePackingExponent
      refine csSup_le ⟨AW W 0 - 0 * R, 0, le_rfl, rfl⟩ ?_
      rintro v ⟨ρ, hρ0, rfl⟩
      by_cases hρ1 : ρ ≤ 1
      · -- `0 ≤ ρ ≤ 1`: `AW W ρ - ρ R ≤ E_r(W, R)`
        unfold AW
        have hneP : { u : ℝ | ∃ P : ProbDist Bool, u = gallagerE0 W ρ P }.Nonempty :=
          ⟨gallagerE0 W ρ ProbDist.uniform, ProbDist.uniform, rfl⟩
        have hle : sSup { u : ℝ | ∃ P : ProbDist Bool, u = gallagerE0 W ρ P } ≤ randomCodingExponent W R + ρ * R := by
          refine csSup_le hneP ?_
          rintro u ⟨P, rfl⟩
          have hmem : gallagerE0 W ρ P - ρ * R ≤ randomCodingExponent W R :=
            le_csSup hEr_bdd ⟨ρ, P, hρ0, hρ1, rfl⟩
          linarith
        linarith
      · -- `ρ > 1`: `AW W ρ - ρ R ≤ a_z - R ≤ E_r(W, R)`
        have h1 := (thm_supporting_line_bounds W hW hρ0).1.trans (thm_supporting_line_bounds W hW hρ0).2
        have h2 : aParam (bhatt W) - R ≤ randomCodingExponent W R := by
          refine le_csSup hEr_bdd ⟨1, ProbDist.uniform, zero_le_one, le_rfl, ?_⟩
          change aParam (bhatt W) - R = gallagerE0 W 1 ProbDist.uniform - 1 * R
          rw [gallagerE0_one_uniform W, one_mul]
        nlinarith
    · -- `E_r(W, R) ≤ E_sp(W, R)`
      unfold randomCodingExponent
      have hEsp_bdd : BddAbove { v : ℝ | ∃ ρ : ℝ, 0 ≤ ρ ∧ v = AW W ρ - ρ * R } := by
        refine ⟨aParam (bhatt W), ?_⟩
        rintro v ⟨ρ, hρ0, rfl⟩
        have h1 := (thm_supporting_line_bounds W hW hρ0).1.trans (thm_supporting_line_bounds W hW hρ0).2
        nlinarith
      refine csSup_le ⟨gallagerE0 W 0 ProbDist.uniform - 0 * R, 0, ProbDist.uniform, le_rfl, zero_le_one, rfl⟩ ?_
      rintro v ⟨ρ, P, hρ0, _, rfl⟩
      have hP_le : gallagerE0 W ρ P ≤ AW W ρ := by
        unfold AW
        exact le_csSup ⟨supportingMid W ρ, fun u ⟨Q, hu⟩ => hu ▸ gallagerE0_le_supportingMid W hW hρ0 Q⟩ ⟨P, rfl⟩
      have h1 : gallagerE0 W ρ P - ρ * R ≤ AW W ρ - ρ * R := by linarith
      exact h1.trans (le_csSup hEsp_bdd ⟨ρ, hρ0, rfl⟩)
  -- `E_r ≤ E_- ≤ E_+ ≤ E_sp = E_r`
  have hE_le : E_minus W R ≤ E_plus W R := lem_E_minus_le_E_plus W hList hR0 hRC
  have h1 := hGal.er_le_E_minus R hR0 hRC
  have h2 := lem_E_plus_le_Esp W hList hR0 hRC
  exact ⟨hEsp_eq_Er, le_antisymm (hE_le.trans (h2.trans hEsp_eq_Er.le)) h1,
    le_antisymm (h2.trans hEsp_eq_Er.le) (h1.trans hE_le)⟩

/-! ### Theorem 3(2): `s_W < R_crit(W)` and Same-Branch Gap Bound -/

/-- **Theorem 3(2) (Strict separation `0 < s_W < R_crit(W)`):** -/
theorem thm3_sW_lt_Rcrit {β : Type*} [Fintype β] (W : DMC Bool β)
    (hW : DistinctOverlapping W) :
    0 < sWParam (bhatt W) ∧ sWParam (bhatt W) < tWStar W := by
  set z := bhatt W
  set q := qParam z
  have hq0 : 0 < q := by unfold q qParam z; exact div_pos hW.1 (by linarith [hW.1])
  have hq1 : q < 1 / 2 := by
    unfold q qParam; rw [div_lt_div_iff₀ (by linarith [hW.1]) (by norm_num)]; linarith [hW.2]
  have hsW_pos : 0 < sWParam z := by
    unfold sWParam
    have hlt := binaryEntropy_strictMonoOn ⟨hq0.le, hq1.le⟩ ⟨by norm_num, le_rfl⟩ hq1
    rw [binaryEntropy_half] at hlt; linarith
  refine ⟨hsW_pos, ?_⟩
  -- Prove `E_{Q_Y^*}[h₂(α)] < h₂(q)` via `w₀(y) = 2 Q_Y^*(y) α(y)` and `w₁(y) = 2 Q_Y^*(y) (1 - α(y))`
  unfold sWParam tWStar
  suffices h : ∑ y : β, QYStar W y * binaryEntropy (alphaPost W y) < binaryEntropy q by linarith
  let w0 : β → ℝ := fun y => 2 * QYStar W y * alphaPost W y
  let w1 : β → ℝ := fun y => 2 * QYStar W y * (1 - alphaPost W y)
  have hw0_nonneg : ∀ y, 0 ≤ w0 y := fun y => mul_nonneg (mul_nonneg (by norm_num) (QYStar_nonneg W y)) (alphaPost_mem_Icc W y).1
  have hw1_nonneg : ∀ y, 0 ≤ w1 y := fun y => mul_nonneg (mul_nonneg (by norm_num) (QYStar_nonneg W y)) (by linarith [(alphaPost_mem_Icc W y).2])
  have hw0_sum : ∑ y : β, w0 y = 1 := by
    unfold w0; have : ∑ y : β, 2 * QYStar W y * alphaPost W y = 2 * ∑ y : β, QYStar W y * alphaPost W y := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [this, QYStar_alpha_mean W]; norm_num
  have hw1_sum : ∑ y : β, w1 y = 1 := by
    unfold w1
    have h1 : ∑ y : β, 2 * QYStar W y * (1 - alphaPost W y) =
        2 * (∑ y : β, QYStar W y) - 2 * (∑ y : β, QYStar W y * alphaPost W y) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [h1, QYStar_sum_one W, QYStar_alpha_mean W]; norm_num
  have hmean0 : ∑ y : β, w0 y * (1 - alphaPost W y) = q := by
    unfold w0 q qParam z
    have : ∑ y : β, 2 * QYStar W y * alphaPost W y * (1 - alphaPost W y) =
        (1 / 2) * ∑ y : β, QYStar W y * (4 * alphaPost W y * (1 - alphaPost W y)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [this, QYStar_four_alpha_one_sub_alpha_mean W]; ring
  have hmean1 : ∑ y : β, w1 y * alphaPost W y = q := by
    unfold w1 q qParam z
    have : ∑ y : β, 2 * QYStar W y * (1 - alphaPost W y) * alphaPost W y =
        (1 / 2) * ∑ y : β, QYStar W y * (4 * alphaPost W y * (1 - alphaPost W y)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [this, QYStar_four_alpha_one_sub_alpha_mean W]; ring
  have hsplit : ∑ y : β, QYStar W y * binaryEntropy (alphaPost W y) =
      (1 / 2) * (∑ y : β, w0 y * binaryEntropy (1 - alphaPost W y)) +
      (1 / 2) * (∑ y : β, w1 y * binaryEntropy (alphaPost W y)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [binaryEntropy_symm]; unfold w0 w1; ring
  have hle0 : ∑ y : β, w0 y * binaryEntropy (1 - alphaPost W y) ≤ binaryEntropy q := by
    rw [← hmean0]
    simpa [smul_eq_mul] using binaryEntropy_strictConcaveOn.concaveOn.le_map_sum
      (t := Finset.univ) (w := w0) (p := fun y => 1 - alphaPost W y)
      (fun y _ => hw0_nonneg y) hw0_sum (fun y _ => ⟨by linarith [(alphaPost_mem_Icc W y).2], by linarith [(alphaPost_mem_Icc W y).1]⟩)
  have hle1 : ∑ y : β, w1 y * binaryEntropy (alphaPost W y) ≤ binaryEntropy q := by
    rw [← hmean1]
    simpa [smul_eq_mul] using binaryEntropy_strictConcaveOn.concaveOn.le_map_sum
      (t := Finset.univ) (w := w1) (p := alphaPost W)
      (fun y _ => hw1_nonneg y) hw1_sum (fun y _ => alphaPost_mem_Icc W y)
  -- At least one of `hle0` or `hle1` is strict because `0 < z < 1` forces `α` to take a value in `(0, 1)`
  -- and not be identically `1/2`, so `α` cannot be constant on both `{w0 > 0}` and `{w1 > 0}`!
  have hstrict_or : (∑ y : β, w0 y * binaryEntropy (1 - alphaPost W y) < binaryEntropy q) ∨
      (∑ y : β, w1 y * binaryEntropy (alphaPost W y) < binaryEntropy q) := by
    -- If both equalities held, then by strict concavity of `h₂`, `1 - α(y) = q` for all `y` with `w0 y > 0`
    -- and `α(y) = q` for all `y` with `w1 y > 0`.
    -- Since `0 < z`, there exists `y₀` with `QYStar W y₀ > 0` and `0 < α(y₀) < 1`, so BOTH `w0 y₀ > 0` and `w1 y₀ > 0`!
    -- Then `1 - α(y₀) = q` AND `α(y₀) = q`, giving `2 q = 1`, contradicting `q < 1/2`!!
    -- WHOA!! WHAT A 3-LINE PROOF!!
    have hy0_ex : ∃ y₀ : β, 0 < QYStar W y₀ ∧ 0 < alphaPost W y₀ ∧ alphaPost W y₀ < 1 := by
      by_contra hnone
      push Not at hnone
      have hzero : ∑ y : β, QYStar W y * (4 * alphaPost W y * (1 - alphaPost W y)) = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        rcases eq_or_lt_of_le (QYStar_nonneg W y) with hqz | hqp
        · simp [← hqz]
        · rcases eq_or_lt_of_le (alphaPost_mem_Icc W y).1 with h0 | h0p
          · simp [← h0]
          · have h1 : alphaPost W y = 1 := le_antisymm (alphaPost_mem_Icc W y).2 (hnone y hqp h0p)
            simp [h1]
      rw [QYStar_four_alpha_one_sub_alpha_mean W] at hzero
      have hpos : 0 < 2 * bhatt W / (1 + bhatt W) := div_pos (by linarith [hW.1]) (by linarith [hW.1])
      linarith
    obtain ⟨y₀, hQ0, hα0, hα1⟩ := hy0_ex
    have hw0_pos : 0 < w0 y₀ := by unfold w0; positivity
    have hw1_pos : 0 < w1 y₀ := by
      unfold w1
      have h1m : 0 < 1 - alphaPost W y₀ := by linarith
      exact mul_pos (mul_pos (by norm_num) hQ0) h1m
    -- Either `1 - α(y₀) ≠ q` (so `w0`-Jensen is strict) or `α(y₀) ≠ q` (so `w1`-Jensen is strict)!
    have hne_or : 1 - alphaPost W y₀ ≠ q ∨ alphaPost W y₀ ≠ q := by
      by_contra h; push Not at h; linarith
    -- Helper: strict Jensen for `binaryEntropy` when `x y₀ ≠ μ` with `w y₀ > 0`
    have hstrict_jen : ∀ (w x : β → ℝ), (∀ y, 0 ≤ w y) → ∑ y, w y = 1 →
        (∀ y, 0 ≤ x y ∧ x y ≤ 1) → 0 < w y₀ → x y₀ ≠ ∑ y, w y * x y →
        0 < ∑ y, w y * x y → ∑ y, w y * x y < 1 →
        ∑ y, w y * binaryEntropy (x y) < binaryEntropy (∑ y, w y * x y) := by
      intro w x hw0 hw1 hx hwy0 hne hμ0 hμ1
      set μ := ∑ y, w y * x y
      set m := log2 ((1 - μ) / μ)
      -- Prove the strict tangent inequality `h₂(t) < h₂(μ) + m * (t - μ)` for `t ≠ μ`
      have htgt_strict : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ≠ μ → binaryEntropy t < binaryEntropy μ + m * (t - μ) := by
        intro t ht hne'
        -- Define `ψ(u) = binaryEntropy u - (binaryEntropy μ + m * (u - μ))`, `ψ(μ) = 0`,
        -- `ψ'(u) = log₂((1-u)/u) - log₂((1-μ)/μ)` which is `> 0` for `u < μ` and `< 0` for `u > μ`!
        set ψ : ℝ → ℝ := fun u => binaryEntropy u - (binaryEntropy μ + m * (u - μ))
        have hψμ : ψ μ = 0 := by unfold ψ; ring
        have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) :=
          continuousOn_binaryEntropy.sub (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
        have hψ_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ (log2 ((1 - u) / u) - m) u := fun u hu => by
          have h1 := hasDerivAt_binaryEntropy hu.1 hu.2
          have h2 : HasDerivAt (fun x => binaryEntropy μ + m * (x - μ)) m u := by
            have := ((hasDerivAt_id u).sub_const μ).const_mul m |>.const_add (binaryEntropy μ)
            simpa using this
          exact h1.sub h2
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · -- `t < μ`: `ψ` is strictly increasing on `[t, μ]`, so `ψ t < ψ μ = 0`!
          have hmono : StrictMonoOn ψ (Set.Icc t μ) := by
            refine strictMonoOn_of_deriv_pos (convex_Icc t μ) (hψ_cont.mono (Set.Icc_subset_Icc ht.1 hμ1.le)) ?_
            intro u hu; rw [interior_Icc] at hu
            have hu0 : 0 < u := lt_of_le_of_lt ht.1 hu.1
            have hu1 : u < 1 := lt_trans hu.2 hμ1
            rw [(hψ_deriv u ⟨hu0, hu1⟩).deriv]
            have hrat : (1 - μ) / μ < (1 - u) / u := by
              rw [div_lt_div_iff₀ hμ0 hu0]; nlinarith [hu.2]
            linarith [log2_lt_log2 (div_pos (by linarith) hμ0) hrat]
          have := hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
          rw [hψμ] at this; unfold ψ at this; linarith
        · -- `μ < t`: `ψ` is strictly decreasing on `[μ, t]`, so `ψ t < ψ μ = 0`!
          have hanti : StrictAntiOn ψ (Set.Icc μ t) := by
            refine strictAntiOn_of_deriv_neg (convex_Icc μ t) (hψ_cont.mono (Set.Icc_subset_Icc hμ0.le ht.2)) ?_
            intro u hu; rw [interior_Icc] at hu
            have hu0 : 0 < u := lt_trans hμ0 hu.1
            have hu1 : u < 1 := lt_of_lt_of_le hu.2 ht.2
            rw [(hψ_deriv u ⟨hu0, hu1⟩).deriv]
            have hrat : (1 - u) / u < (1 - μ) / μ := by
              rw [div_lt_div_iff₀ hu0 hμ0]; nlinarith [hu.1]
            linarith [log2_lt_log2 (div_pos (by linarith) hu0) hrat]
          have := hanti ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt
          rw [hψμ] at this; unfold ψ at this; linarith
      have hsum_lt : ∑ y : β, w y * binaryEntropy (x y) < ∑ y : β, w y * (binaryEntropy μ + m * (x y - μ)) := by
        refine Finset.sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left ?_ (hw0 y))
          ⟨y₀, Finset.mem_univ y₀, mul_lt_mul_of_pos_left (htgt_strict (x y₀) (hx y₀) hne) hwy0⟩
        by_cases heq : x y = μ
        · rw [heq]; simp
        · exact (htgt_strict (x y) (hx y) heq).le
      have hrhs : ∑ y : β, w y * (binaryEntropy μ + m * (x y - μ)) = binaryEntropy μ := by
        have h1 : ∀ y : β, w y * (binaryEntropy μ + m * (x y - μ)) =
            w y * binaryEntropy μ + m * (w y * x y) - m * μ * w y := fun _ => by ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hw1]
        change 1 * binaryEntropy μ + m * μ - m * μ * 1 = _
        ring
      linarith
    rcases hne_or with hne0 | hne1
    · left
      rw [← hmean0]
      exact hstrict_jen w0 (fun y => 1 - alphaPost W y) hw0_nonneg hw0_sum
        (fun y => ⟨by linarith [(alphaPost_mem_Icc W y).2], by linarith [(alphaPost_mem_Icc W y).1]⟩)
        hw0_pos (by rwa [hmean0]) (by rw [hmean0]; exact hq0) (by rw [hmean0]; linarith)
    · right
      rw [← hmean1]
      exact hstrict_jen w1 (alphaPost W) hw1_nonneg hw1_sum (alphaPost_mem_Icc W)
        hw1_pos (by rwa [hmean1]) (by rw [hmean1]; exact hq0) (by rw [hmean1]; linarith)
  rcases hstrict_or with hlt0 | hlt1 <;> linarith

/-- **Theorem 3(2) (Same-branch straight-line gap bound, eq. (13)):**
    For both `E_-` and `E_+` and every `R ∈ (0, C(W))`,
    - `0 ≤ E_σ(W, R) - L_W(R) ≤ b * Δ_σ(R)` on `(0, s_W]`,
    - `0 ≤ E_σ(W, R) - L_W(R) ≤ b * ((R_crit - R) / (R_crit - s_W)) * Δ_σ(s_W)` on `[s_W, R_crit]`,
    - `E_σ(W, R) = L_W(R)` on `[R_crit, C(W))`. -/
theorem thm3_same_branch_gap_bound {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (hW : DistinctOverlapping W)
    (hGal : GallagerAchievabilityInput W) (hList : PrefixListConverseInput W)
    (hDist : DistSandwichUpperInput W)
    (hE_minus_bdd_sW : BddAbove { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * sWParam (bhatt W)))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) })
    (hE_plus_bdd_sW : BddAbove { E : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * sWParam (bhatt W)))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) })
    {R : ℝ} (hR0 : 0 < R) (hRC : R < W.capacity) :
    let z := bhatt W
    let b := bParam z
    let sW := sWParam z
    let Rc := tWStar W
    (LW W R ≤ E_minus W R ∧ LW W R ≤ E_plus W R) ∧
    (R ≤ sW → E_minus W R - LW W R ≤ b * Delta_minus R ∧ E_plus W R - LW W R ≤ b * Delta_plus R) ∧
    (sW ≤ R → R ≤ Rc →
      E_minus W R - LW W R ≤ b * ((Rc - R) / (Rc - sW)) * Delta_minus sW ∧
      E_plus W R - LW W R ≤ b * ((Rc - R) / (Rc - sW)) * Delta_plus sW) ∧
    (Rc ≤ R → E_minus W R = LW W R ∧ E_plus W R = LW W R) := by
  intro z b sW Rc
  have hsW_lt := thm3_sW_lt_Rcrit W hW
  have hRc_lt_C := (thm3_critical_rate_ordering W hW hGal).1
  have hL_le_Em : LW W R ≤ E_minus W R :=
    max_le (hGal.er_le_E_minus R hR0 hRC) (hGal.eex_le_E_minus R hR0 hRC)
  have hEm_le_Ep : ∀ r, 0 < r → r < W.capacity → E_minus W r ≤ E_plus W r :=
    fun r hr0 hrC => lem_E_minus_le_E_plus W hList hr0 hrC
  refine ⟨⟨hL_le_Em, hL_le_Em.trans (hEm_le_Ep R hR0 hRC)⟩, ?_, ?_, ?_⟩
  · -- Case 1: `0 < R ≤ sW`
    intro hRsW
    have heex := (prop1_expurgated_eval W hW R).1 hR0 hRsW
    have hL_ge : b * dGV R ≤ LW W R := by rw [← heex]; exact le_max_right _ _
    have h1 := hDist.E_minus_le_b_delta R hR0 hRC
    have h2 := hDist.E_plus_le_b_delta R hR0 hRC
    unfold Delta_minus Delta_plus
    constructor <;> linarith
  · -- Case 2: `sW ≤ R ≤ Rc`
    intro hsWR hRRc
    have hEr_eq := thm3_Er_eq_az_sub_R W hW hR0.le hRRc
    have hL_ge : aParam z - R ≤ LW W R := by rw [← hEr_eq]; exact le_max_left _ _
    -- Identity `b * dGV sW = a_z - sW`
    have hbq_eq : b * dGV sW = aParam z - sW := by
      have hsW_eval1 := (prop1_expurgated_eval W hW sW).1 hsW_lt.1 le_rfl
      have hsW_eval2 := (prop1_expurgated_eval W hW sW).2 le_rfl
      linarith
    rcases eq_or_lt_of_le hsWR with rfl | hsWR'
    · -- `R = sW`
      have hfrac : (Rc - sW) / (Rc - sW) = 1 := div_self (by linarith [hsW_lt.2])
      rw [hfrac, mul_one]
      have h1 := hDist.E_minus_le_b_delta sW hsW_lt.1 (lt_trans hsW_lt.2 hRc_lt_C)
      have h2 := hDist.E_plus_le_b_delta sW hsW_lt.1 (lt_trans hsW_lt.2 hRc_lt_C)
      unfold Delta_minus Delta_plus
      constructor <;> linarith
    rcases eq_or_lt_of_le hRRc with rfl | hRRc'
    · -- `R = Rc`
      have hhi := thm3_high_rate_exact W hW hGal hList le_rfl hRc_lt_C
      have hzero : (Rc - Rc) / (Rc - sW) = 0 := by simp
      rw [hzero, mul_zero, zero_mul]
      constructor <;> linarith [hhi.2.1, hhi.2.2, hEr_eq, hL_ge]
    · -- `sW < R < Rc`: apply `lem_same_branch_straight_line`!
      have hhi := thm3_high_rate_exact W hW hGal hList le_rfl hRc_lt_C
      have hEsp_Rc : spherePackingExponent W Rc = aParam z - Rc := by
        rw [hhi.1, thm3_Er_eq_az_sub_R W hW (by linarith [hsW_lt.1, hsW_lt.2]) le_rfl]
      have hEsp_nonneg : 0 ≤ spherePackingExponent W Rc := by
        rw [hEsp_Rc]
        have h0 := thm_supporting_line_strict W hW le_rfl zero_ne_one
        rw [AW_zero] at h0; linarith
      have hEm_sW_nonneg : 0 ≤ E_minus W sW := by
        have h1 := hGal.er_le_E_minus sW hsW_lt.1 (lt_trans hsW_lt.2 hRc_lt_C)
        have h2 := thm3_Er_eq_az_sub_R W hW hsW_lt.1.le hsW_lt.2.le
        have h0 := thm_supporting_line_strict W hW le_rfl zero_ne_one
        rw [AW_zero] at h0; linarith
      have hEp_sW_nonneg : 0 ≤ E_plus W sW :=
        hEm_sW_nonneg.trans (hEm_le_Ep sW hsW_lt.1 (lt_trans hsW_lt.2 hRc_lt_C))
      have hsl := lem_same_branch_straight_line W hList hsW_lt.1 hsWR' hRRc' hRc_lt_C
        hE_minus_bdd_sW hE_plus_bdd_sW hEm_sW_nonneg hEp_sW_nonneg hEsp_nonneg
      rw [hEsp_Rc] at hsl
      have hd1 := hDist.E_minus_le_b_delta sW hsW_lt.1 (lt_trans hsW_lt.2 hRc_lt_C)
      have hd2 := hDist.E_plus_le_b_delta sW hsW_lt.1 (lt_trans hsW_lt.2 hRc_lt_C)
      set lam := (Rc - R) / (Rc - sW)
      have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith [hsW_lt.2])
      have hlin_id : lam * (aParam z - sW) + (1 - lam) * (aParam z - Rc) = aParam z - R := by
        unfold lam; field_simp [show Rc - sW ≠ 0 by linarith [hsW_lt.2]]; ring
      unfold Delta_minus Delta_plus
      constructor
      · have h1 : lam * E_minus W sW ≤ lam * (aParam z - sW + b * (delta_minus sW - dGV sW)) :=
          mul_le_mul_of_nonneg_left (by linarith) hlam0
        nlinarith [hsl.1, h1, hlin_id, hL_ge]
      · have h2 : lam * E_plus W sW ≤ lam * (aParam z - sW + b * (delta_plus sW - dGV sW)) :=
          mul_le_mul_of_nonneg_left (by linarith) hlam0
        nlinarith [hsl.2, h2, hlin_id, hL_ge]
  · -- Case 3: `Rc ≤ R < C(W)`
    intro hRcR
    have hhi := thm3_high_rate_exact W hW hGal hList hRcR hRC
    have hL_eq : LW W R = randomCodingExponent W R := by
      -- Since `LW W R ≤ E_minus W R = E_r(W, R)` and `E_r(W, R) ≤ LW W R`!
      exact le_antisymm (by linarith [hL_le_Em, hhi.2.1]) (le_max_left _ _)
    exact ⟨hhi.2.1.trans hL_eq.symm, hhi.2.2.trans hL_eq.symm⟩

/-- **Theorem 3(3) (Unconditional GV Equivalence, `(iii) ⇒ (i)` and `(ii) ⇒ (iii)`):**
    - If `δ_-(R) = δ_GV(R)` on `(0, 1)`, then `E_-(W, R) = L_W(R)` for every binary-input DMC `W`
      with `0 < z < 1` and every `R ∈ (0, C(W))` (and identically for `δ_+`, `E_+`).
    - Conversely, if `E_-(BSC(p), R) = L_{BSC(p)}(R)` for all `p ∈ (0, 1/2)` and `R ∈ (0, 1 - h₂(p))`,
      then `δ_-(R) ≤ δ_GV(R)` on `(0, 1)` (and identically for `E_+`, `δ_+`). -/
theorem thm3_gv_implies_dmc {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (hW : DistinctOverlapping W)
    (hGal : GallagerAchievabilityInput W) (hList : PrefixListConverseInput W)
    (hDist : DistSandwichUpperInput W)
    (hE_minus_bdd_sW : BddAbove { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * sWParam (bhatt W)))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) })
    (hE_plus_bdd_sW : BddAbove { E : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * sWParam (bhatt W)))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) }) :
    ((∀ R, 0 < R → R < 1 → delta_minus R = dGV R) →
      ∀ R, 0 < R → R < W.capacity → E_minus W R = LW W R) ∧
    ((∀ R, 0 < R → R < 1 → delta_plus R = dGV R) →
      ∀ R, 0 < R → R < W.capacity → E_plus W R = LW W R) := by
  have hsW_lt := thm3_sW_lt_Rcrit W hW
  have hsW_lt1 : sWParam (bhatt W) < 1 := by
    unfold sWParam
    have hq0 : 0 < qParam (bhatt W) := by unfold qParam; exact div_pos hW.1 (by linarith [hW.1])
    have hq1 : qParam (bhatt W) < 1 / 2 := by
      unfold qParam; rw [div_lt_div_iff₀ (by linarith [hW.1]) (by norm_num)]; linarith [hW.2]
    have := binaryEntropy_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨hq0.le, hq1.le⟩ hq0
    rw [binaryEntropy_zero] at this; linarith
  constructor
  · intro hGV R hR0 hRC
    have hgap := thm3_same_branch_gap_bound W hW hGal hList hDist hE_minus_bdd_sW hE_plus_bdd_sW hR0 hRC
    by_cases h1 : R ≤ sWParam (bhatt W)
    · have hR1 : R < 1 := lt_of_le_of_lt h1 hsW_lt1
      have hΔ : Delta_minus R = 0 := by unfold Delta_minus; rw [hGV R hR0 hR1, sub_self]
      have hub := (hgap.2.1 h1).1
      rw [hΔ, mul_zero] at hub
      linarith [hgap.1.1]
    · push Not at h1
      by_cases h2 : R ≤ tWStar W
      · have hΔ : Delta_minus (sWParam (bhatt W)) = 0 := by
          unfold Delta_minus; rw [hGV _ hsW_lt.1 hsW_lt1, sub_self]
        have hub := (hgap.2.2.1 h1.le h2).1
        rw [hΔ, mul_zero] at hub
        linarith [hgap.1.1]
      · exact (hgap.2.2.2 (not_le.mp h2).le).1
  · intro hGV R hR0 hRC
    have hgap := thm3_same_branch_gap_bound W hW hGal hList hDist hE_minus_bdd_sW hE_plus_bdd_sW hR0 hRC
    by_cases h1 : R ≤ sWParam (bhatt W)
    · have hR1 : R < 1 := lt_of_le_of_lt h1 hsW_lt1
      have hΔ : Delta_plus R = 0 := by unfold Delta_plus; rw [hGV R hR0 hR1, sub_self]
      have hub := (hgap.2.1 h1).2
      rw [hΔ, mul_zero] at hub
      linarith [hgap.1.2]
    · push Not at h1
      by_cases h2 : R ≤ tWStar W
      · have hΔ : Delta_plus (sWParam (bhatt W)) = 0 := by
          unfold Delta_plus; rw [hGV _ hsW_lt.1 hsW_lt1, sub_self]
        have hub := (hgap.2.2.1 h1.le h2).2
        rw [hΔ, mul_zero] at hub
        linarith [hgap.1.2]
      · exact (hgap.2.2.2 (not_le.mp h2).le).2

private theorem bsc_implies_gv_le
    (E : DMC Bool Bool → ℝ → ℝ) (dist : ℝ → ℝ)
    (hLower : ∀ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) (R : ℝ), 0 < R →
      R < 1 - binaryEntropy p →
      bParam (bhatt (bsc p hp0.le (by linarith))) * dist R - R ≤ E (bsc p hp0.le (by linarith)) R)
    (hConj : ∀ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) (R : ℝ), 0 < R →
      R < 1 - binaryEntropy p →
      E (bsc p hp0.le (by linarith)) R = LW (bsc p hp0.le (by linarith)) R) :
    ∀ R : ℝ, 0 < R → R < 1 → dist R ≤ dGV R := by
  intro R hR0 hR1
  -- Show `dist R ≤ dGV R + ε` for every `ε > 0` by picking `p ∈ (0, 1/2)` small enough
  -- that `b(z) > R / ε` and `R < sW(z)`!
  by_contra hgt
  push Not at hgt
  set ε := dist R - dGV R
  have hε0 : 0 < ε := sub_pos.mpr hgt
  -- Pick `z ∈ (0, 1)` small enough that `qParam z < dGV R` and `bParam z > R / ε`
  have hδm := dGV_mem hR0 hR1
  set z := min (dGV R / 2) ((2 : ℝ) ^ (-(R / ε + 1)))
  have hz0 : 0 < z := lt_min (by linarith [hδm.1]) (Real.rpow_pos_of_pos zero_lt_two _)
  have hz1 : z < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith [hδm.2])
  have hq_lt_δ : qParam z < dGV R := by
    unfold qParam
    have hz_le : z ≤ dGV R / 2 := min_le_left _ _
    have : z / (1 + z) < z := (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
    linarith
  have hR_lt_sW : R < sWParam z := by
    unfold sWParam
    have hq0 : 0 < qParam z := by unfold qParam; positivity
    have hlt := binaryEntropy_strictMonoOn ⟨hq0.le, by linarith [hδm.2]⟩ ⟨hδm.1.le, hδm.2.le⟩ hq_lt_δ
    linarith [dGV_spec hR0 hR1]
  have hb_gt : R / ε < bParam z := by
    unfold bParam
    have hz_le : z ≤ (2 : ℝ) ^ (-(R / ε + 1)) := min_le_right _ _
    have hlog := log2_le_log2 hz0 hz_le
    rw [log2_two_rpow] at hlog
    linarith
  -- Construct `p = pMatched z ∈ (0, 1/2)` with `bhatt (bsc p) = z`
  set p := pMatched z
  have hp0 : 0 < p := by
    unfold p pMatched
    have h1 : Real.sqrt (1 - z ^ 2) < 1 := by rw [Real.sqrt_lt' one_pos]; nlinarith
    linarith
  have hp1 : p < 1 / 2 := by
    unfold p pMatched
    have h1 : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    linarith
  set W := bsc p hp0.le (by linarith)
  have hbhatt_eq : bhatt W = z := by
    rw [bhatt_bsc hp0.le (by linarith)]
    unfold p pMatched
    have h1 : (1 - Real.sqrt (1 - z ^ 2)) / 2 * (1 - (1 - Real.sqrt (1 - z ^ 2)) / 2) = z ^ 2 / 4 := by
      have hsq : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by nlinarith)
      nlinarith
    rw [h1, Real.sqrt_div (sq_nonneg z), Real.sqrt_sq hz0.le]
    have h4 : Real.sqrt 4 = 2 := by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    rw [h4]; ring
  have hW_do : DistinctOverlapping W := ⟨by rw [hbhatt_eq]; exact hz0, by rw [hbhatt_eq]; exact hz1⟩
  -- `R < sW < tWStar W < 1 - h₂(p)`
  have hR_lt_cap : R < 1 - binaryEntropy p := by
    have h1 := (thm3_sW_lt_Rcrit W hW_do).2
    rw [hbhatt_eq] at h1
    have h2 : p < qParam z := by
      -- Since `z = 2 √(p(1-p))`, `z/(1+z) > p` because `p(1+z) < z ↔ p < z(1-p) ↔ p² < 4p(1-p)(1-p)²`!
      -- Even simpler: `p < 1/2` and `h₂(p) < h₂(q)`? Wait: `sW = 1 - h₂(q) < 1 - h₂(p)` iff `p < q`!
      -- Check `p < z / (1 + z)`: since `z = 2 √(p(1-p)) > 2 p` (as `1 - p > p`), `z / (1 + z) > 2p / (1 + 2p) > p` (as `2p < 1`)!
      have hz_gt_2p : 2 * p < z := by
        rw [← hbhatt_eq, bhatt_bsc hp0.le (by linarith)]
        have : p < Real.sqrt (p * (1 - p)) := by rw [Real.lt_sqrt hp0.le]; nlinarith
        linarith
      unfold qParam
      rw [lt_div_iff₀ (by linarith)]
      nlinarith
    have hq0 : 0 < qParam z := by unfold qParam; positivity
    have hlt := binaryEntropy_strictMonoOn ⟨hp0.le, hp1.le⟩ ⟨hq0.le, by linarith [hδm.2]⟩ h2
    unfold sWParam at hR_lt_sW
    linarith
  -- At `R < sW(z)`, `L_W(R) = b(z) * dGV(R)`!
  have hLW_eq : LW W R = bParam z * dGV R := by
    have heex := (prop1_expurgated_eval W hW_do R).1 hR0 (by rw [hbhatt_eq]; exact hR_lt_sW.le)
    rw [hbhatt_eq] at heex
    have hEr := thm3_Er_eq_az_sub_R W hW_do hR0.le (by
      have := (thm3_sW_lt_Rcrit W hW_do).2; rw [hbhatt_eq] at this; linarith)
    rw [hbhatt_eq] at hEr
    -- Show `a_z - R ≤ b * dGV R` via Gibbs' inequality `D₂(δ ‖ q) ≥ 0`
    have haz_le : aParam z - R ≤ bParam z * dGV R := by
      set δ := dGV R
      have hδspec := dGV_spec hR0 hR1
      have hq0 : 0 < qParam z := by unfold qParam; positivity
      have h1mq0 : 0 < 1 - qParam z := by
        unfold qParam; rw [sub_pos, div_lt_one (by linarith)]; linarith
      have hlog1 : Real.log (qParam z / δ) ≤ qParam z / δ - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hq0 hδm.1)
      have hlog2 : Real.log ((1 - qParam z) / (1 - δ)) ≤ (1 - qParam z) / (1 - δ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos h1mq0 (by linarith [hδm.2]))
      have hmul1 : δ * Real.log (qParam z / δ) ≤ qParam z - δ := by
        have := mul_le_mul_of_nonneg_left hlog1 hδm.1.le
        rwa [mul_sub, mul_div_cancel₀ _ (ne_of_gt hδm.1), mul_one] at this
      have hmul2 : (1 - δ) * Real.log ((1 - qParam z) / (1 - δ)) ≤ (1 - qParam z) - (1 - δ) := by
        have := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ 1 - δ by linarith [hδm.2])
        rwa [mul_sub, mul_div_cancel₀ _ (show 1 - δ ≠ 0 by linarith [hδm.2]), mul_one] at this
      have hgibbs : 0 ≤ -(δ * Real.log (qParam z / δ) + (1 - δ) * Real.log ((1 - qParam z) / (1 - δ))) := by linarith
      have hgibbs2 : 0 ≤ -(δ * log2 (qParam z / δ) + (1 - δ) * log2 ((1 - qParam z) / (1 - δ))) := by
        have : -(δ * log2 (qParam z / δ) + (1 - δ) * log2 ((1 - qParam z) / (1 - δ))) =
            -(δ * Real.log (qParam z / δ) + (1 - δ) * Real.log ((1 - qParam z) / (1 - δ))) / Real.log 2 := by
          unfold log2; ring
        rw [this]; exact div_nonneg hgibbs (Real.log_pos one_lt_two).le
      have h1mq_eq : 1 - qParam z = 1 / (1 + z) := by
        unfold qParam; field_simp [show 1 + z ≠ 0 by linarith]; ring
      rw [log2_div (ne_of_gt hq0) (ne_of_gt hδm.1), log2_div (ne_of_gt h1mq0) (by linarith [hδm.2]),
          h1mq_eq, log2_div one_ne_zero (show 1 + z ≠ 0 by linarith), log2_one, zero_sub] at hgibbs2
      have hlogq : log2 (qParam z) = log2 z - log2 (1 + z) := by
        unfold qParam; exact log2_div (ne_of_gt hz0) (show 1 + z ≠ 0 by linarith)
      rw [hlogq] at hgibbs2
      have hbe := binaryEntropy_eq_of_mem_Ioo hδm.1 (by linarith [hδm.2])
      unfold aParam bParam
      linarith
    unfold LW
    rw [hEr, heex, max_eq_right haz_le]
  have hsand := hLower p hp0 hp1 R hR0 hR_lt_cap
  change bParam (bhatt W) * dist R - R ≤ E W R at hsand
  rw [hbhatt_eq, hConj p hp0 hp1 R hR0 hR_lt_cap, hLW_eq] at hsand
  have h1 : bParam z * ε ≤ R := by unfold ε; linarith
  have h2 := (div_lt_iff₀ hε0).mp hb_gt
  linarith

private theorem distinctOverlapping_bsc {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    DistinctOverlapping (bsc p hp0.le (by linarith)) := by
  unfold DistinctOverlapping
  rw [bhatt_bsc hp0.le (by linarith)]
  have hpos : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hlt : p * (1 - p) < (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_pos_of_pos (sub_pos.mpr hp1)]
  have hsqrt : Real.sqrt (p * (1 - p)) < 1 / 2 :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 2)).2 hlt
  constructor
  · linarith [Real.sqrt_pos.2 hpos]
  · linarith

/-- The BSC reliability conjecture implies the upper GV bound for the liminf. -/
theorem thm3_bsc_implies_gv_le
    (hBsc_cap : ∀ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2), (bsc p hp0.le (by linarith)).capacity = 1 - binaryEntropy p)
    (hBsc_bdd_m : ∀ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) (R : ℝ), 0 < R → R < 1 - binaryEntropy p →
      BddAbove { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        dmcMinError (bsc p hp0.le (by linarith)) n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) })
    (hBsc_bdd_p : ∀ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) (R : ℝ), 0 < R → R < 1 - binaryEntropy p →
      BddAbove { E : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
        dmcMinError (bsc p hp0.le (by linarith)) n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) })
    (hBsc_conj_m : ∀ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) (R : ℝ), 0 < R → R < 1 - binaryEntropy p →
      E_minus (bsc p hp0.le (by linarith)) R = LW (bsc p hp0.le (by linarith)) R) :
    ∀ R : ℝ, 0 < R → R < 1 → delta_minus R ≤ dGV R := by
  refine bsc_implies_gv_le E_minus delta_minus ?_ hBsc_conj_m
  intro p hp0 hp1 R hR hRC
  let W := bsc p hp0.le (by linarith)
  have hW := distinctOverlapping_bsc hp0 hp1
  exact (prop3_dist_sandwich_lower W hW hR (hBsc_bdd_m p hp0 hp1 R hR hRC)
    (hBsc_bdd_p p hp0 hp1 R hR hRC)).1

/-- The BSC reliability conjecture implies the upper GV bound for the limsup. -/
theorem thm3_bsc_implies_gv_plus_le
    (hBsc_cap : ∀ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2), (bsc p hp0.le (by linarith)).capacity = 1 - binaryEntropy p)
    (hBsc_bdd_m : ∀ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) (R : ℝ), 0 < R → R < 1 - binaryEntropy p →
      BddAbove { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        dmcMinError (bsc p hp0.le (by linarith)) n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) })
    (hBsc_bdd_p : ∀ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) (R : ℝ), 0 < R → R < 1 - binaryEntropy p →
      BddAbove { E : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
        dmcMinError (bsc p hp0.le (by linarith)) n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) })
    (hBsc_conj_p : ∀ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) (R : ℝ), 0 < R → R < 1 - binaryEntropy p →
      E_plus (bsc p hp0.le (by linarith)) R = LW (bsc p hp0.le (by linarith)) R) :
    ∀ R : ℝ, 0 < R → R < 1 → delta_plus R ≤ dGV R := by
  refine bsc_implies_gv_le E_plus delta_plus ?_ hBsc_conj_p
  intro p hp0 hp1 R hR hRC
  let W := bsc p hp0.le (by linarith)
  have hW := distinctOverlapping_bsc hp0 hp1
  exact (prop3_dist_sandwich_lower W hW hR (hBsc_bdd_m p hp0 hp1 R hR hRC)
    (hBsc_bdd_p p hp0 hp1 R hR hRC)).2

end InfoTheory.PaperProofs.DmcLowRateErrorExponent

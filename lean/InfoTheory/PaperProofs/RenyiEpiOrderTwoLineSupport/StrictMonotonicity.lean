import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.ConvCont

/-!
# Lemma 3: Strict Monotonicity of Convolutions

Formalizes Lemma 3 (`lem:strict`) of the paper:
Let `q` be a symmetric decreasing density with `‖q‖₂ < ∞` and finite positive radius
`ρ = radius q ∈ (0, ∞)`. Then:
- `conv q q` is continuous, symmetric decreasing, and strictly decreasing on `[0, 2ρ)`.
- `tripleConv q = conv q (conv q q)` is continuous, symmetric decreasing, and strictly
  decreasing on `[0, 3ρ)`.
-/

namespace InfoTheory.PaperProofs.RenyiEpiOrderTwoLine

open MeasureTheory Set

noncomputable section

/-- Overlap length `o(a, b, x) = |(-a, a) ∩ (x - b, x + b)|` for `a, b, x ≥ 0`. -/
def overlap (a b x : ℝ) : ℝ :=
  max 0 (min a (x + b) - max (-a) (x - b))

lemma overlap_nonneg (a b x : ℝ) : 0 ≤ overlap a b x := le_max_left _ _

lemma overlap_mono {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hxy : x ≤ y) :
    overlap a b y ≤ overlap a b x := by
  unfold overlap
  apply max_le_max_left 0
  have h1 : min a (y + b) - max (-a) (y - b) ≤ min a (x + b) - max (-a) (x - b) := by
    -- Case split on the four branches of min and max
    rcases le_total a (y + b) with hmy | hmy <;>
    rcases le_total (-a) (y - b) with hMy | hMy <;>
    rcases le_total a (x + b) with hmx | hmx <;>
    rcases le_total (-a) (x - b) with hMx | hMx <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hmy, hMy, hmx, hMx] <;>
    linarith
  exact h1

lemma overlap_add_le {a b x y δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hδ : 0 < δ) (hxy : x + δ ≤ y)
    (hdiff : |a - b| + δ ≤ y) (hsum : x + δ ≤ a + b)
    (ha2 : δ ≤ 2 * a) (hb2 : δ ≤ 2 * b) :
    overlap a b y + δ ≤ overlap a b x := by
  unfold overlap
  have hdiff' : |a - b| ≤ y - δ := by linarith
  rw [abs_le] at hdiff'
  have h1 : δ ≤ min a (x + b) - max (-a) (x - b) := by
    rcases le_total a (x + b) with hmx | hmx <;>
    rcases le_total (-a) (x - b) with hMx | hMx <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hmx, hMx] <;>
    linarith
  have h2 : (min a (y + b) - max (-a) (y - b)) + δ ≤ min a (x + b) - max (-a) (x - b) := by
    rcases le_total a (y + b) with hmy | hmy <;>
    rcases le_total (-a) (y - b) with hMy | hMy <;>
    rcases le_total a (x + b) with hmx | hmx <;>
    rcases le_total (-a) (x - b) with hMx | hMx <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hmy, hMy, hmx, hMx] <;>
    linarith
  rw [max_eq_right (hδ.le.trans h1)]
  rcases le_total 0 (min a (y + b) - max (-a) (y - b)) with hy | hy
  · rw [max_eq_right hy]; exact h2
  · rw [max_eq_left hy]; linarith

/-- Radius of the superlevel set `{q > t}` for `t > 0`. -/
def levelRadius (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup {x : ℝ | 0 ≤ x ∧ t < q x}

lemma levelRadius_nonneg (q : ℝ → ℝ) (t : ℝ) : 0 ≤ levelRadius q t := by
  unfold levelRadius
  by_cases hne : ({x : ℝ | 0 ≤ x ∧ t < q x}).Nonempty
  · by_cases hbdd : BddAbove {x : ℝ | 0 ≤ x ∧ t < q x}
    · rcases hne with ⟨x, hx⟩
      exact hx.1.trans (le_csSup hbdd hx)
    · rw [Real.sSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

lemma levelRadius_le_radius {q : ℝ → ℝ} (hbdd : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < q x})
    {t : ℝ} (ht : 0 < t) : levelRadius q t ≤ radius q := by
  unfold levelRadius radius
  by_cases hne : ({x : ℝ | 0 ≤ x ∧ t < q x}).Nonempty
  · exact csSup_le_csSup hbdd hne (fun x hx => ⟨hx.1, ht.trans hx.2⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact levelRadius_nonneg q 0

lemma levelRadius_antitone {q : ℝ → ℝ} (hbdd : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < q x})
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : levelRadius q t ≤ levelRadius q s := by
  unfold levelRadius
  by_cases hne : ({x : ℝ | 0 ≤ x ∧ t < q x}).Nonempty
  · rcases hbdd with ⟨M, hM⟩
    have hbdd_s : BddAbove {x : ℝ | 0 ≤ x ∧ s < q x} := ⟨M, fun x hx => hM ⟨hx.1, hs.trans hx.2⟩⟩
    exact csSup_le_csSup hbdd_s hne (fun x hx => ⟨hx.1, hst.trans_lt hx.2⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact levelRadius_nonneg q s

lemma superlevel_sandwich {q : ℝ → ℝ} (hq_sd : IsSymmDecrOffZero q)
    (hbdd : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < q x}) {t : ℝ} (ht : 0 < t) :
    Ioo (-levelRadius q t) (levelRadius q t) \ {0} ⊆ {x : ℝ | t < q x} ∧
    {x : ℝ | t < q x} ⊆ Icc (-levelRadius q t) (levelRadius q t) := by
  rcases hbdd with ⟨M, hM⟩
  have hbdd_t : BddAbove {x : ℝ | 0 ≤ x ∧ t < q x} := ⟨M, fun x hx => hM ⟨hx.1, ht.trans hx.2⟩⟩
  constructor
  · intro x hx
    have hlt : |x| < levelRadius q t := abs_lt.mpr hx.1
    have hne : ({y : ℝ | 0 ≤ y ∧ t < q y}).Nonempty := by
      by_contra h
      have h0 : levelRadius q t = 0 := by
        unfold levelRadius; rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]
      linarith [abs_nonneg x]
    obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup hne hlt
    have hq_eq : q x = q |x| := by
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0]
      · rw [abs_of_neg hx0, hq_sd.1 x]
    rw [Set.mem_setOf_eq, hq_eq]
    exact hy.2.trans_le (hq_sd.2 (abs_pos.mpr (show x ≠ 0 from hx.2)) ((abs_nonneg x).trans_lt hxy) hxy.le)
  · intro x hx
    have hq_abs : t < q |x| := by
      rcases le_or_gt 0 x with hx0 | hx0
      · rwa [abs_of_nonneg hx0]
      · rw [abs_of_neg hx0, hq_sd.1 x]; exact hx
    have hle : |x| ≤ levelRadius q t := le_csSup hbdd_t ⟨abs_nonneg x, hq_abs⟩
    exact abs_le.mp hle

/-- If `A` is sandwiched between `Ioo (-a) a` and `Icc (-a) a` (and similarly `B`),
then `∫⁻ u, A.indicator 1 u * B.indicator 1 (x - u) = ENNReal.ofReal (overlap a b x)`. -/
lemma lintegral_ind_sandwich_conv {a b x : ℝ} {A B : Set ℝ}
    (hA1 : Ioo (-a) a \ {0} ⊆ A) (hA2 : A ⊆ Icc (-a) a)
    (hB1 : Ioo (-b) b \ {0} ⊆ B) (hB2 : B ⊆ Icc (-b) b) :
    ∫⁻ u : ℝ, A.indicator (1 : ℝ → ENNReal) u * B.indicator (1 : ℝ → ENNReal) (x - u) =
      ENNReal.ofReal (overlap a b x) := by
  have hae : (fun u : ℝ => A.indicator (1 : ℝ → ENNReal) u * B.indicator (1 : ℝ → ENNReal) (x - u)) =ᵐ[volume]
      (Ioo (max (-a) (x - b)) (min a (x + b))).indicator (1 : ℝ → ENNReal) := by
    have hnull : volume ({-a, a, x - b, x + b} : Set ℝ) = 0 :=
      (Set.toFinite _).measure_zero volume
    have hcompl : ∀ᵐ u ∂volume, u ∉ ({-a, a, x - b, x + b} : Set ℝ) := by
      rw [ae_iff]; convert hnull using 2; ext u; simp; tauto
    have hzero : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by simp [ae_iff]
    have hx : ∀ᵐ u : ℝ ∂volume, u ≠ x := by simp [ae_iff]
    filter_upwards [hcompl, hzero, hx] with u hu hu0 hux
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
    rcases hu with ⟨hu1, hu2, hu3, hu4⟩
    by_cases hmem : u ∈ Ioo (max (-a) (x - b)) (min a (x + b))
    · have h1 : u ∈ Ioo (-a) a := ⟨(le_max_left _ _).trans_lt hmem.1, hmem.2.trans_le (min_le_left _ _)⟩
      have h2 : x - u ∈ Ioo (-b) b := by
        have hlt1 : x - b < u := (le_max_right _ _).trans_lt hmem.1
        have hlt2 : u < x + b := hmem.2.trans_le (min_le_right _ _)
        exact ⟨by linarith, by linarith⟩
      simp [Set.indicator_of_mem hmem, Set.indicator_of_mem (hA1 ⟨h1, hu0⟩), Set.indicator_of_mem (hB1 ⟨h2, sub_ne_zero.mpr (Ne.symm hux)⟩)]
    · simp only [Set.indicator_of_notMem hmem]
      by_cases hA : u ∈ A
      · have hAcc := hA2 hA
        have hB : x - u ∉ B := by
          intro hBm
          have hBcc := hB2 hBm
          apply hmem
          refine ⟨max_lt (lt_of_le_of_ne hAcc.1 (Ne.symm hu1)) ?_,
                  lt_min (lt_of_le_of_ne hAcc.2 hu2) ?_⟩
          · exact lt_of_le_of_ne (by linarith [hBcc.2]) (Ne.symm hu3)
          · exact lt_of_le_of_ne (by linarith [hBcc.1]) hu4
        simp [Set.indicator_of_notMem hB]
      · simp [Set.indicator_of_notMem hA]
  rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioo]
  simp only [Pi.one_apply, lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioo]
  unfold overlap
  by_cases hpos : 0 ≤ min a (x + b) - max (-a) (x - b)
  · rw [max_eq_right hpos]
  · push Not at hpos
    rw [max_eq_left hpos.le, ENNReal.ofReal_of_nonpos hpos.le, ENNReal.ofReal_zero]

/-- Layer-cake identity for `conv p q x` in `ENNReal`. -/
lemma ofReal_conv_eq_lintegral_overlap {p q : ℝ → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp_sd : IsSymmDecrOffZero p) (hp_l2 : HasFiniteL2 p)
    (hp_bdd : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < p x})
    (hq_nn : ∀ x, 0 ≤ q x) (hq_sd : IsSymmDecrOffZero q) (hq_l2 : HasFiniteL2 q)
    (hq_bdd : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < q x}) (x : ℝ) :
    ENNReal.ofReal (conv p q x) =
      ∫⁻ lam in Ioi (0 : ℝ), ∫⁻ mu in Ioi (0 : ℝ),
        ENNReal.ofReal (overlap (levelRadius p lam) (levelRadius q mu) x) := by
  have hint : Integrable (fun u => p u * q (x - u)) volume :=
    integrable_fun_mul hp_l2 (hasFiniteL2_comp_sub_left hq_l2 x)
  have h1 : ENNReal.ofReal (conv p q x) =
      ∫⁻ u : ℝ, ENNReal.ofReal (p u) * ENNReal.ofReal (q (x - u)) := by
    unfold conv
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun u => mul_nonneg (hp_nn u) (hq_nn (x - u)))]
    refine lintegral_congr (fun u => ENNReal.ofReal_mul (hp_nn u))
  rw [h1]
  have hlayer : ∀ a : ℝ, 0 ≤ a →
      ENNReal.ofReal a = ∫⁻ t in Ioi (0 : ℝ), (Iio a).indicator (1 : ℝ → ENNReal) t := by
    intro a ha
    rw [lintegral_indicator measurableSet_Iio]
    simp only [Pi.one_apply, lintegral_one, Measure.restrict_apply_univ]
    rw [Measure.restrict_apply measurableSet_Iio]
    have hinter : Iio a ∩ Ioi (0 : ℝ) = Ioo 0 a := by ext t; simp [and_comm]
    rw [hinter, Real.volume_Ioo, sub_zero]
  have hexpand : ∀ u : ℝ,
      ENNReal.ofReal (p u) * ENNReal.ofReal (q (x - u)) =
      ∫⁻ lam in Ioi (0 : ℝ), ∫⁻ mu in Ioi (0 : ℝ),
        ({y : ℝ | lam < p y}).indicator (1 : ℝ → ENNReal) u *
        ({y : ℝ | mu < q y}).indicator (1 : ℝ → ENNReal) (x - u) := by
    intro u
    rw [hlayer (p u) (hp_nn u), hlayer (q (x - u)) (hq_nn (x - u))]
    rw [← lintegral_mul_const _ (measurable_one.indicator measurableSet_Iio)]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun lam _ => ?_)
    rw [← lintegral_const_mul _ (measurable_one.indicator measurableSet_Iio)]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun mu _ => ?_)
    by_cases hp : lam < p u <;> by_cases hq : mu < q (x - u) <;>
    simp [hp, hq]
  simp_rw [hexpand]
  -- Swap integrals via Tonelli (measurability of the 3-variable indicator)
  have hpm : Measurable p := hp_sd.measurable
  have hqm : Measurable q := hq_sd.measurable
  have hmeas_F : Measurable (fun z : ℝ × (ℝ × ℝ) =>
      ({y : ℝ | z.2.1 < p y}).indicator (1 : ℝ → ENNReal) z.1 *
      ({y : ℝ | z.2.2 < q y}).indicator (1 : ℝ → ENNReal) (x - z.1)) := by
    have h1 : MeasurableSet {z : ℝ × (ℝ × ℝ) | z.2.1 < p z.1} :=
      measurableSet_lt (measurable_fst.comp measurable_snd) (hpm.comp measurable_fst)
    have h2 : MeasurableSet {z : ℝ × (ℝ × ℝ) | z.2.2 < q (x - z.1)} :=
      measurableSet_lt (measurable_snd.comp measurable_snd) (hqm.comp (measurable_const.sub measurable_fst))
    have heq : (fun z : ℝ × (ℝ × ℝ) =>
        ({y : ℝ | z.2.1 < p y}).indicator (1 : ℝ → ENNReal) z.1 *
        ({y : ℝ | z.2.2 < q y}).indicator (1 : ℝ → ENNReal) (x - z.1)) =
        fun z => ({z : ℝ × (ℝ × ℝ) | z.2.1 < p z.1}.indicator (1 : ℝ × (ℝ × ℝ) → ENNReal) z) *
                 ({z : ℝ × (ℝ × ℝ) | z.2.2 < q (x - z.1)}.indicator (1 : ℝ × (ℝ × ℝ) → ENNReal) z) := by
      ext z; by_cases ha : z.2.1 < p z.1 <;> by_cases hb : z.2.2 < q (x - z.1) <;> simp [ha, hb]
    rw [heq]
    exact (measurable_const.indicator h1).mul (measurable_const.indicator h2)
  -- Swap `u` past `(lam, mu)` using `lintegral_prod` and `lintegral_lintegral_swap`
  have hswap : ∫⁻ u : ℝ, ∫⁻ lam in Ioi (0 : ℝ), ∫⁻ mu in Ioi (0 : ℝ),
        ({y : ℝ | lam < p y}).indicator (1 : ℝ → ENNReal) u *
        ({y : ℝ | mu < q y}).indicator (1 : ℝ → ENNReal) (x - u) =
      ∫⁻ lam in Ioi (0 : ℝ), ∫⁻ mu in Ioi (0 : ℝ), ∫⁻ u : ℝ,
        ({y : ℝ | lam < p y}).indicator (1 : ℝ → ENNReal) u *
        ({y : ℝ | mu < q y}).indicator (1 : ℝ → ENNReal) (x - u) := by
    have hA : ∀ u : ℝ,
        ∫⁻ lam in Ioi (0 : ℝ), ∫⁻ mu in Ioi (0 : ℝ),
          ({y : ℝ | lam < p y}).indicator (1 : ℝ → ENNReal) u *
          ({y : ℝ | mu < q y}).indicator (1 : ℝ → ENNReal) (x - u) =
        ∫⁻ lm : ℝ × ℝ,
          ({y : ℝ | lm.1 < p y}).indicator (1 : ℝ → ENNReal) u *
          ({y : ℝ | lm.2 < q y}).indicator (1 : ℝ → ENNReal) (x - u)
          ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      intro u
      exact (lintegral_prod _ (hmeas_F.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
    simp_rw [hA]
    rw [lintegral_lintegral_swap hmeas_F.aemeasurable]
    exact lintegral_prod _ (by
      exact (Measurable.lintegral_prod_left' hmeas_F).aemeasurable)
  rw [hswap]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun lam hlam => ?_)
  refine setLIntegral_congr_fun measurableSet_Ioi (fun mu hmu => ?_)
  have hsp := superlevel_sandwich hp_sd hp_bdd hlam
  have hsq := superlevel_sandwich hq_sd hq_bdd hmu
  exact lintegral_ind_sandwich_conv hsp.1 hsp.2 hsq.1 hsq.2

/-- Convolution of two symmetric decreasing `L²` functions with bounded support is symmetric decreasing. -/
lemma conv_isSymmDecr_offZero {p q : ℝ → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp_sd : IsSymmDecrOffZero p) (hp_l2 : HasFiniteL2 p)
    (hp_bdd : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < p x})
    (hq_nn : ∀ x, 0 ≤ q x) (hq_sd : IsSymmDecrOffZero q) (hq_l2 : HasFiniteL2 q)
    (hq_bdd : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < q x}) :
    IsSymmDecr (conv p q) := by
  constructor
  · intro x; unfold conv
    have := integral_neg_eq_self (fun z => p z * q (-x - z)) volume
    rw [← this]; congr 1; ext z
    rw [hp_sd.1 z, show -x - -z = -(x - z) by ring, hq_sd.1 (x - z)]
  · intro x hx y hy hxy
    have hnn_x : 0 ≤ conv p q x := integral_nonneg (fun z => mul_nonneg (hp_nn z) (hq_nn (x - z)))
    have hnn_y : 0 ≤ conv p q y := integral_nonneg (fun z => mul_nonneg (hp_nn z) (hq_nn (y - z)))
    rw [← ENNReal.ofReal_le_ofReal_iff hnn_x,
        ofReal_conv_eq_lintegral_overlap hp_nn hp_sd hp_l2 hp_bdd hq_nn hq_sd hq_l2 hq_bdd y,
        ofReal_conv_eq_lintegral_overlap hp_nn hp_sd hp_l2 hp_bdd hq_nn hq_sd hq_l2 hq_bdd x]
    refine lintegral_mono (fun lam => ?_)
    refine lintegral_mono (fun mu => ?_)
    exact ENNReal.ofReal_le_ofReal (overlap_mono (levelRadius_nonneg p lam) (levelRadius_nonneg q mu) hx hxy)

lemma conv_isSymmDecr {p q : ℝ → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp_sd : IsSymmDecr p) (hp_l2 : HasFiniteL2 p)
    (hp_bdd : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < p x})
    (hq_nn : ∀ x, 0 ≤ q x) (hq_sd : IsSymmDecr q) (hq_l2 : HasFiniteL2 q)
    (hq_bdd : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < q x}) :
    IsSymmDecr (conv p q) :=
  conv_isSymmDecr_offZero hp_nn hp_sd.offZero hp_l2 hp_bdd hq_nn hq_sd.offZero hq_l2 hq_bdd

/-- Strict decrease of `conv p q` from `x` to `y` when there is a positive-measure rectangle
`Ioo l₁ l₂ ×ˢ Ioo m₁ m₂ ⊆ Ioi 0 ×ˢ Ioi 0` with a uniform gap `δ > 0`. -/
lemma conv_lt_of_overlap_rect {p q : ℝ → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp_sd : IsSymmDecrOffZero p) (hp_l2 : HasFiniteL2 p)
    (hp_bdd : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < p x})
    (hq_nn : ∀ x, 0 ≤ q x) (hq_sd : IsSymmDecrOffZero q) (hq_l2 : HasFiniteL2 q)
    (hq_bdd : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < q x})
    {x y δ : ℝ} (hx : 0 ≤ x) (hδ : 0 < δ) (hxy : x + δ ≤ y)
    {l₁ l₂ m₁ m₂ : ℝ} (hl₁ : 0 ≤ l₁) (hl : l₁ < l₂) (hm₁ : 0 ≤ m₁) (hm : m₁ < m₂)
    (hrect : ∀ lam ∈ Ioo l₁ l₂, ∀ mu ∈ Ioo m₁ m₂,
      |levelRadius p lam - levelRadius q mu| + δ ≤ y ∧
      x + δ ≤ levelRadius p lam + levelRadius q mu ∧
      δ ≤ 2 * levelRadius p lam ∧ δ ≤ 2 * levelRadius q mu) :
    conv p q y < conv p q x := by
  have hnn_x : 0 ≤ conv p q x := integral_nonneg (fun z => mul_nonneg (hp_nn z) (hq_nn (x - z)))
  have hnn_y : 0 ≤ conv p q y := integral_nonneg (fun z => mul_nonneg (hp_nn z) (hq_nn (y - z)))
  rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnn_y,
      ofReal_conv_eq_lintegral_overlap hp_nn hp_sd hp_l2 hp_bdd hq_nn hq_sd hq_l2 hq_bdd y,
      ofReal_conv_eq_lintegral_overlap hp_nn hp_sd hp_l2 hp_bdd hq_nn hq_sd hq_l2 hq_bdd x]
  let Fy : ℝ → ENNReal := fun lam =>
    ∫⁻ mu in Ioi (0 : ℝ), ENNReal.ofReal (overlap (levelRadius p lam) (levelRadius q mu) y)
  let Fx : ℝ → ENNReal := fun lam =>
    ∫⁻ mu in Ioi (0 : ℝ), ENNReal.ofReal (overlap (levelRadius p lam) (levelRadius q mu) x)
  have hF_le : ∀ lam, Fy lam ≤ Fx lam := fun lam =>
    lintegral_mono (fun mu => ENNReal.ofReal_le_ofReal
      (overlap_mono (levelRadius_nonneg p lam) (levelRadius_nonneg q mu) hx (by linarith)))
  have hFx_fin : ∫⁻ lam in Ioi (0 : ℝ), Fx lam ≠ ⊤ := by
    rw [← ofReal_conv_eq_lintegral_overlap hp_nn hp_sd hp_l2 hp_bdd hq_nn hq_sd hq_l2 hq_bdd x]
    exact ENNReal.ofReal_ne_top
  have hsub_l : Ioo l₁ l₂ ⊆ Ioi (0 : ℝ) := fun lam hlam => hl₁.trans_lt hlam.1
  have hsub_m : Ioo m₁ m₂ ⊆ Ioi (0 : ℝ) := fun mu hmu => hm₁.trans_lt hmu.1
  -- For every `lam ∈ Ioo l₁ l₂`, `Fy lam + ENNReal.ofReal δ * ENNReal.ofReal (m₂ - m₁) ≤ Fx lam`
  have hF_gap : ∀ lam ∈ Ioo l₁ l₂,
      Fy lam + ENNReal.ofReal δ * ENNReal.ofReal (m₂ - m₁) ≤ Fx lam := by
    intro lam hlam
    have hsy : Fy lam = (∫⁻ mu in Ioo m₁ m₂,
        ENNReal.ofReal (overlap (levelRadius p lam) (levelRadius q mu) y)) +
        ∫⁻ mu in Ioi (0 : ℝ) \ Ioo m₁ m₂,
        ENNReal.ofReal (overlap (levelRadius p lam) (levelRadius q mu) y) := by
      unfold Fy
      rw [← lintegral_union (measurableSet_Ioi.diff measurableSet_Ioo) disjoint_sdiff_self_right,
          union_diff_cancel hsub_m]
    have hsx : Fx lam = (∫⁻ mu in Ioo m₁ m₂,
        ENNReal.ofReal (overlap (levelRadius p lam) (levelRadius q mu) x)) +
        ∫⁻ mu in Ioi (0 : ℝ) \ Ioo m₁ m₂,
        ENNReal.ofReal (overlap (levelRadius p lam) (levelRadius q mu) x) := by
      unfold Fx
      rw [← lintegral_union (measurableSet_Ioi.diff measurableSet_Ioo) disjoint_sdiff_self_right,
          union_diff_cancel hsub_m]
    rw [hsy, hsx]
    have hr_le : ∫⁻ mu in Ioi (0 : ℝ) \ Ioo m₁ m₂,
          ENNReal.ofReal (overlap (levelRadius p lam) (levelRadius q mu) y) ≤
        ∫⁻ mu in Ioi (0 : ℝ) \ Ioo m₁ m₂,
          ENNReal.ofReal (overlap (levelRadius p lam) (levelRadius q mu) x) :=
      lintegral_mono (fun mu => ENNReal.ofReal_le_ofReal
        (overlap_mono (levelRadius_nonneg p lam) (levelRadius_nonneg q mu) hx (by linarith)))
    have hrect_le : (∫⁻ mu in Ioo m₁ m₂,
          ENNReal.ofReal (overlap (levelRadius p lam) (levelRadius q mu) y)) +
          ENNReal.ofReal δ * ENNReal.ofReal (m₂ - m₁) ≤
        ∫⁻ mu in Ioo m₁ m₂,
          ENNReal.ofReal (overlap (levelRadius p lam) (levelRadius q mu) x) := by
      have hconst : ENNReal.ofReal δ * ENNReal.ofReal (m₂ - m₁) =
          ∫⁻ _mu in Ioo m₁ m₂, ENNReal.ofReal δ := by
        rw [setLIntegral_const, Real.volume_Ioo]
      rw [hconst, ← lintegral_add_right _ measurable_const]
      refine setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall fun mu hmu => ?_)
      rw [← ENNReal.ofReal_add (overlap_nonneg _ _ _) hδ.le]
      have hr := hrect lam hlam mu hmu
      exact ENNReal.ofReal_le_ofReal
        (overlap_add_le (levelRadius_nonneg p lam) (levelRadius_nonneg q mu)
          hx hδ hxy hr.1 hr.2.1 hr.2.2.1 hr.2.2.2)
    calc (∫⁻ mu in Ioo m₁ m₂, ENNReal.ofReal (overlap (levelRadius p lam) (levelRadius q mu) y)) +
          (∫⁻ mu in Ioi (0 : ℝ) \ Ioo m₁ m₂, ENNReal.ofReal (overlap (levelRadius p lam) (levelRadius q mu) y)) +
          ENNReal.ofReal δ * ENNReal.ofReal (m₂ - m₁)
        = ((∫⁻ mu in Ioo m₁ m₂, ENNReal.ofReal (overlap (levelRadius p lam) (levelRadius q mu) y)) +
            ENNReal.ofReal δ * ENNReal.ofReal (m₂ - m₁)) +
          (∫⁻ mu in Ioi (0 : ℝ) \ Ioo m₁ m₂, ENNReal.ofReal (overlap (levelRadius p lam) (levelRadius q mu) y)) := by
          ac_rfl
      _ ≤ (∫⁻ mu in Ioo m₁ m₂, ENNReal.ofReal (overlap (levelRadius p lam) (levelRadius q mu) x)) +
          (∫⁻ mu in Ioi (0 : ℝ) \ Ioo m₁ m₂, ENNReal.ofReal (overlap (levelRadius p lam) (levelRadius q mu) x)) :=
          add_le_add hrect_le hr_le
  -- Now integrate over `Ioo l₁ l₂` and `Ioi 0 \ Ioo l₁ l₂`
  have hsplit_Fy : ∫⁻ lam in Ioi (0 : ℝ), Fy lam =
      (∫⁻ lam in Ioo l₁ l₂, Fy lam) + ∫⁻ lam in Ioi (0 : ℝ) \ Ioo l₁ l₂, Fy lam := by
    rw [← lintegral_union (measurableSet_Ioi.diff measurableSet_Ioo) disjoint_sdiff_self_right,
        union_diff_cancel hsub_l]
  have hsplit_Fx : ∫⁻ lam in Ioi (0 : ℝ), Fx lam =
      (∫⁻ lam in Ioo l₁ l₂, Fx lam) + ∫⁻ lam in Ioi (0 : ℝ) \ Ioo l₁ l₂, Fx lam := by
    rw [← lintegral_union (measurableSet_Ioi.diff measurableSet_Ioo) disjoint_sdiff_self_right,
        union_diff_cancel hsub_l]
  have hgap_l : (∫⁻ lam in Ioo l₁ l₂, Fy lam) +
      (ENNReal.ofReal δ * ENNReal.ofReal (m₂ - m₁)) * ENNReal.ofReal (l₂ - l₁) ≤
      ∫⁻ lam in Ioo l₁ l₂, Fx lam := by
    have hconst : (ENNReal.ofReal δ * ENNReal.ofReal (m₂ - m₁)) * ENNReal.ofReal (l₂ - l₁) =
        ∫⁻ _lam in Ioo l₁ l₂, ENNReal.ofReal δ * ENNReal.ofReal (m₂ - m₁) := by
      rw [setLIntegral_const, Real.volume_Ioo]
    rw [hconst, ← lintegral_add_right _ measurable_const]
    exact setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall hF_gap)
  have htotal : (∫⁻ lam in Ioi (0 : ℝ), Fy lam) +
      (ENNReal.ofReal δ * ENNReal.ofReal (m₂ - m₁)) * ENNReal.ofReal (l₂ - l₁) ≤
      ∫⁻ lam in Ioi (0 : ℝ), Fx lam := by
    rw [hsplit_Fy, hsplit_Fx]
    calc (∫⁻ lam in Ioo l₁ l₂, Fy lam) + (∫⁻ lam in Ioi (0 : ℝ) \ Ioo l₁ l₂, Fy lam) +
          (ENNReal.ofReal δ * ENNReal.ofReal (m₂ - m₁)) * ENNReal.ofReal (l₂ - l₁)
        = ((∫⁻ lam in Ioo l₁ l₂, Fy lam) +
            (ENNReal.ofReal δ * ENNReal.ofReal (m₂ - m₁)) * ENNReal.ofReal (l₂ - l₁)) +
          (∫⁻ lam in Ioi (0 : ℝ) \ Ioo l₁ l₂, Fy lam) := by ac_rfl
      _ ≤ (∫⁻ lam in Ioo l₁ l₂, Fx lam) + (∫⁻ lam in Ioi (0 : ℝ) \ Ioo l₁ l₂, Fx lam) :=
          add_le_add hgap_l (lintegral_mono hF_le)
  have hc_pos : 0 < (ENNReal.ofReal δ * ENNReal.ofReal (m₂ - m₁)) * ENNReal.ofReal (l₂ - l₁) := by
    refine ENNReal.mul_pos (ENNReal.mul_pos ?_ ?_).ne' ?_
    · exact (ENNReal.ofReal_pos.mpr hδ).ne'
    · exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hm)).ne'
    · exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hl)).ne'
  have hFy_fin : ∫⁻ lam in Ioi (0 : ℝ), Fy lam ≠ ⊤ :=
    ne_top_of_le_ne_top hFx_fin (lintegral_mono hF_le)
  exact (ENNReal.lt_add_right hFy_fin hc_pos.ne').trans_le htotal

/-- For any `r < radius q`, there exists `t₀ > 0` such that `r < levelRadius q t` for all `t ∈ (0, t₀)`. -/
lemma exists_levelRadius_gt {q : ℝ → ℝ}
    (hbdd : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < q x})
    (hρ : 0 < radius q) {r : ℝ} (hr : r < radius q) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, r < levelRadius q t := by
  have hne : ({x : ℝ | 0 ≤ x ∧ 0 < q x}).Nonempty := by
    by_contra h
    have h0 : radius q = 0 := by
      unfold radius; rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]
    linarith
  obtain ⟨x₀, hx₀, hrx₀⟩ := exists_lt_of_lt_csSup hne hr
  refine ⟨q x₀, hx₀.2, fun t ht => ?_⟩
  rcases hbdd with ⟨M, hM⟩
  have hbdd_t : BddAbove {x : ℝ | 0 ≤ x ∧ t < q x} := ⟨M, fun x hx => hM ⟨hx.1, ht.1.trans hx.2⟩⟩
  exact hrx₀.trans_le (le_csSup hbdd_t ⟨hx₀.1, ht.2⟩)

/-- **Lemma 3 (part 1)**: For a symmetric decreasing density `q ∈ L²(ℝ)` with finite positive
radius `ρ = radius q`, `conv q q` is continuous, symmetric decreasing, and strictly decreasing
on `[0, 2ρ)`. -/
theorem lemma3_conv_strict_decr {q : ℝ → ℝ}
    (hq : IsDensity q) (hq2 : HasFiniteL2 q) (hq_sd : IsSymmDecrOffZero q)
    (hρ_pos : 0 < radius q) (hbdd : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < q x}) :
    Continuous (conv q q) ∧ IsSymmDecr (conv q q) ∧
    ∀ x y, 0 ≤ x → x < y → y < 2 * radius q → conv q q y < conv q q x := by
  refine ⟨continuous_conv_of_hasFiniteL2 hq2 hq2,
          conv_isSymmDecr_offZero hq.2.1 hq_sd hq2 hbdd hq.2.1 hq_sd hq2 hbdd, ?_⟩
  intro x y hx hxy hy
  set ρ := radius q
  let r₀ := (max (max (x / 2) (ρ - y / 2)) (ρ / 2) + ρ) / 2
  have hr₀_lt : r₀ < ρ := by
    have h1 : x / 2 < ρ := by linarith
    have h2 : ρ - y / 2 < ρ := by linarith
    have h3 : ρ / 2 < ρ := by linarith
    have hmax : max (max (x / 2) (ρ - y / 2)) (ρ / 2) < ρ :=
      max_lt (max_lt h1 h2) h3
    dsimp [r₀]; linarith
  have hr₀_gt1 : x / 2 < r₀ := by
    have := le_max_left (x / 2) (ρ - y / 2)
    have := le_max_left (max (x / 2) (ρ - y / 2)) (ρ / 2)
    dsimp [r₀]; linarith
  have hr₀_gt2 : ρ - y / 2 < r₀ := by
    have := le_max_right (x / 2) (ρ - y / 2)
    have := le_max_left (max (x / 2) (ρ - y / 2)) (ρ / 2)
    dsimp [r₀]; linarith
  have hr₀_gt3 : ρ / 2 < r₀ := by
    have := le_max_right (max (x / 2) (ρ - y / 2)) (ρ / 2)
    dsimp [r₀]; linarith
  obtain ⟨t₀, ht₀, ht₀_spec⟩ := exists_levelRadius_gt hbdd hρ_pos hr₀_lt
  let δ := min (y - x) (min (y / 2) (min (2 * r₀ - x) ρ)) / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    have h1 : 0 < y - x := by linarith
    have h2 : 0 < y / 2 := by linarith
    have h3 : 0 < 2 * r₀ - x := by linarith
    have hmin : 0 < min (y - x) (min (y / 2) (min (2 * r₀ - x) ρ)) :=
      lt_min h1 (lt_min h2 (lt_min h3 hρ_pos))
    linarith
  have hδ1 : δ ≤ y - x := by
    have := min_le_left (y - x) (min (y / 2) (min (2 * r₀ - x) ρ))
    dsimp [δ]; linarith
  have hδ2 : δ ≤ y / 2 := by
    have h1 := min_le_right (y - x) (min (y / 2) (min (2 * r₀ - x) ρ))
    have h2 := min_le_left (y / 2) (min (2 * r₀ - x) ρ)
    dsimp [δ]; linarith
  have hδ3 : δ ≤ 2 * r₀ - x := by
    have h1 := min_le_right (y - x) (min (y / 2) (min (2 * r₀ - x) ρ))
    have h2 := min_le_right (y / 2) (min (2 * r₀ - x) ρ)
    have h3 := min_le_left (2 * r₀ - x) ρ
    dsimp [δ]; linarith
  have hδ4 : δ ≤ ρ := by
    have h1 := min_le_right (y - x) (min (y / 2) (min (2 * r₀ - x) ρ))
    have h2 := min_le_right (y / 2) (min (2 * r₀ - x) ρ)
    have h3 := min_le_right (2 * r₀ - x) ρ
    dsimp [δ]; linarith
  refine conv_lt_of_overlap_rect hq.2.1 hq_sd hq2 hbdd hq.2.1 hq_sd hq2 hbdd
    hx hδ (by linarith) le_rfl ht₀ le_rfl ht₀ (fun lam hlam mu hmu => ?_)
  have ha_lo : r₀ < levelRadius q lam := ht₀_spec lam hlam
  have ha_hi : levelRadius q lam ≤ ρ := levelRadius_le_radius hbdd hlam.1
  have hb_lo : r₀ < levelRadius q mu := ht₀_spec mu hmu
  have hb_hi : levelRadius q mu ≤ ρ := levelRadius_le_radius hbdd hmu.1
  refine ⟨?_, by linarith, by linarith, by linarith⟩
  have hab : |levelRadius q lam - levelRadius q mu| ≤ y - δ := by
    rw [abs_le]; constructor <;> linarith
  linarith

/-- **Lemma 3 (part 2)**: For a symmetric decreasing density `q ∈ L²(ℝ)` with finite positive
radius `ρ = radius q`, `tripleConv q = conv q (conv q q)` is continuous, symmetric decreasing,
and strictly decreasing on `[0, 3ρ)`. -/
theorem lemma3_tripleConv_strict_decr {q : ℝ → ℝ}
    (hq : IsDensity q) (hq2 : HasFiniteL2 q) (hq_sd : IsSymmDecrOffZero q)
    (hρ_pos : 0 < radius q) (hbdd : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < q x}) :
    Continuous (tripleConv q) ∧ IsSymmDecr (tripleConv q) ∧
    ∀ x y, 0 ≤ x → x < y → y < 3 * radius q → tripleConv q y < tripleConv q x := by
  set g := conv q q
  set ρ := radius q
  have hg_l2 : HasFiniteL2 g := hasFiniteL2_conv hq.2.2.1 hq2
  have hg_nn : ∀ z, 0 ≤ g z := fun z => integral_nonneg (fun u => mul_nonneg (hq.2.1 u) (hq.2.1 (z - u)))
  obtain ⟨hg_cont, hg_sd, hg_strict⟩ := lemma3_conv_strict_decr hq hq2 hq_sd hρ_pos hbdd
  have hq_zero : ∀ z, ρ < |z| → q z = 0 := by
    intro z hz
    by_contra hne
    have hpos : 0 < q z := lt_of_le_of_ne (hq.2.1 z) (Ne.symm hne)
    have hpos_abs : 0 < q |z| := by
      rcases le_or_gt 0 z with hz0 | hz0
      · rwa [abs_of_nonneg hz0]
      · rw [abs_of_neg hz0, hq_sd.1 z]; exact hpos
    have hle : |z| ≤ ρ := le_csSup hbdd ⟨abs_nonneg z, hpos_abs⟩
    linarith
  have hg_zero : ∀ z, 2 * ρ < |z| → g z = 0 := by
    intro z hz
    unfold g conv
    apply integral_eq_zero_of_ae
    refine Filter.Eventually.of_forall fun u => ?_
    by_cases hu : ρ < |u|
    · simp [hq_zero u hu]
    · push Not at hu
      have htri : |z| ≤ |u| + |z - u| := by
        have := abs_add_le u (z - u); simpa [add_sub_cancel] using this
      simp [hq_zero (z - u) (by linarith)]
  have hg_bdd : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < g x} := by
    refine ⟨2 * ρ, fun z hz => ?_⟩
    by_contra hgt; push Not at hgt
    have h0 := hg_zero z (by rwa [abs_of_nonneg hz.1])
    linarith [hz.2]
  have htriple_eq : tripleConv q = conv q g := conv_comm (conv q q) q
  rw [htriple_eq]
  refine ⟨continuous_conv_of_hasFiniteL2 hq2 hg_l2,
          conv_isSymmDecr_offZero hq.2.1 hq_sd hq2 hbdd hg_nn hg_sd.offZero hg_l2 hg_bdd, ?_⟩
  intro x y hx hxy hy
  -- Pick `r₁ < r₂` inside `(max (x - ρ) (max (ρ - y) 0), min (2 * ρ) (ρ + y))`
  let lo := max (x - ρ) (max (ρ - y) 0)
  let hi := min (2 * ρ) (ρ + y)
  have hlo_lt_hi : lo < hi := by
    dsimp [lo, hi]
    apply max_lt
    · exact lt_min (by linarith) (by linarith)
    · apply max_lt
      · exact lt_min (by linarith) (by linarith)
      · exact lt_min (by linarith) (by linarith)
  let r₁ := (2 * lo + hi) / 3
  let r₂ := (lo + 2 * hi) / 3
  have hr₁_gt_lo : lo < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt_r₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₂_lt_hi : r₂ < hi := by dsimp [r₂]; linarith
  have hr₁_pos : 0 < r₁ := (le_max_right _ _ |>.trans (le_max_right _ _)).trans_lt hr₁_gt_lo
  have hr₂_lt_2ρ : r₂ < 2 * ρ := hr₂_lt_hi.trans_le (min_le_left _ _)
  have hg_lt : g r₂ < g r₁ := hg_strict r₁ r₂ hr₁_pos.le hr₁_lt_r₂ hr₂_lt_2ρ
  have hg_r₂_nn : 0 ≤ g r₂ := hg_nn r₂
  -- For every `mu ∈ (g r₂, g r₁)`, `r₁ ≤ levelRadius g mu ≤ r₂`!
  have hlevel_g : ∀ mu ∈ Ioo (g r₂) (g r₁), r₁ ≤ levelRadius g mu ∧ levelRadius g mu ≤ r₂ := by
    intro mu hmu
    rcases hg_bdd with ⟨M, hM⟩
    have hbdd_m : BddAbove {z : ℝ | 0 ≤ z ∧ mu < g z} :=
      ⟨M, fun z hz => hM ⟨hz.1, (hg_r₂_nn.trans_lt hmu.1).trans hz.2⟩⟩
    constructor
    · exact le_csSup hbdd_m ⟨hr₁_pos.le, hmu.2⟩
    · unfold levelRadius
      by_cases hne : ({z : ℝ | 0 ≤ z ∧ mu < g z}).Nonempty
      · refine csSup_le hne (fun z hz => ?_)
        by_contra hgt; push Not at hgt
        have hle' : g z ≤ g r₂ := hg_sd.2 (by linarith : 0 ≤ r₂) hz.1 hgt.le
        linarith [hmu.1, hz.2]
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
        linarith
  -- Choose uniform gap `η > 0`
  have h_xr : x - ρ < r₁ := (le_max_left _ _).trans_lt hr₁_gt_lo
  have h_ρy : ρ - y < r₁ := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hr₁_gt_lo
  have h_r₂y : r₂ < ρ + y := hr₂_lt_hi.trans_le (min_le_right _ _)
  let η := min (r₁ - (x - ρ)) (min (r₁ - (ρ - y)) (min ((ρ + y) - r₂) (min (y - x) (min ρ (2 * r₁))))) / 3
  have hη : 0 < η := by
    dsimp [η]
    have hmin : 0 < min (r₁ - (x - ρ)) (min (r₁ - (ρ - y)) (min ((ρ + y) - r₂) (min (y - x) (min ρ (2 * r₁))))) :=
      lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (lt_min hρ_pos (by linarith)))))
    linarith
  have hη_all : 3 * η ≤ r₁ - (x - ρ) ∧ 3 * η ≤ r₁ - (ρ - y) ∧ 3 * η ≤ (ρ + y) - r₂ ∧
      3 * η ≤ y - x ∧ 3 * η ≤ ρ ∧ 3 * η ≤ 2 * r₁ := by
    have h3 : 3 * η = min (r₁ - (x - ρ)) (min (r₁ - (ρ - y)) (min ((ρ + y) - r₂) (min (y - x) (min ρ (2 * r₁))))) := by
      dsimp [η]; ring
    rw [h3]
    simp only [le_min_iff, min_le_iff]
    refine ⟨Or.inl le_rfl, Or.inr (Or.inl le_rfl), Or.inr (Or.inr (Or.inl le_rfl)),
            Or.inr (Or.inr (Or.inr (Or.inl le_rfl))),
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inl le_rfl)))),
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr le_rfl))))⟩
  rcases hη_all with ⟨hη1, hη2, hη3, hη4, hη5, hη6⟩
  obtain ⟨t₀, ht₀, ht₀_spec⟩ := exists_levelRadius_gt hbdd hρ_pos (show ρ - η < ρ by linarith)
  refine conv_lt_of_overlap_rect hq.2.1 hq_sd hq2 hbdd hg_nn hg_sd.offZero hg_l2 hg_bdd
    hx hη (by linarith) le_rfl ht₀ hg_r₂_nn hg_lt (fun lam hlam mu hmu => ?_)
  have ha_lo : ρ - η < levelRadius q lam := ht₀_spec lam hlam
  have ha_hi : levelRadius q lam ≤ ρ := levelRadius_le_radius hbdd hlam.1
  obtain ⟨hb_lo, hb_hi⟩ := hlevel_g mu hmu
  refine ⟨?_, by linarith, by linarith, by linarith⟩
  have hab : |levelRadius q lam - levelRadius g mu| ≤ y - η := by
    rw [abs_le]; constructor <;> linarith
  linarith

end

end InfoTheory.PaperProofs.RenyiEpiOrderTwoLine

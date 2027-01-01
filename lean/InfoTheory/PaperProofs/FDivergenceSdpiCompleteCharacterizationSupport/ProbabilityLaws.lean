import InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterizationSupport.ChannelReductions

/-!
# Midpoint probability laws and two-point splitting

The first result evaluates the extended divergence on a pair of densities with midpoint
coordinate in the closed interval. The finite splitting identity then expresses any
centered, signed, finite midpoint law as mixtures of its two-point restrictions.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.ProbabilityLaws

/-- The Radon–Nikodym midpoint divergence on the measures with densities
`1 + X` and `1 - X` relative to the same base law. This includes the singular endpoints. -/
theorem fDiv_withDensity_midpoint {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SigmaFinite μ] (F : FPlus) (X : Ω → ℝ) (hX : Measurable X)
    (hbound : ∀ᵐ x ∂μ, X x ∈ Icc (-1 : ℝ) 1) :
    fDiv F (μ.withDensity (fun x => ENNReal.ofReal (1 + X x)))
      (μ.withDensity (fun x => ENNReal.ofReal (1 - X x))) =
      ENNReal.ofReal (2 * F.f''1) * ∫⁻ x, F.gbarExt (X x) ∂μ := by
  let p : Ω → ℝ≥0∞ := fun x => ENNReal.ofReal (1 + X x)
  let q : Ω → ℝ≥0∞ := fun x => ENNReal.ofReal (1 - X x)
  have hp : Measurable p := (measurable_const.add hX).ennreal_ofReal
  have hq : Measurable q := (measurable_const.sub hX).ennreal_ofReal
  change fDiv F (μ.withDensity p) (μ.withDensity q) = _
  have hpHalf : Measurable ((1 / 2 : ℝ≥0∞) • p) := by
    exact measurable_const.mul hp
  have havg : (1 / 2 : ℝ≥0∞) • μ.withDensity p + (1 / 2 : ℝ≥0∞) • μ.withDensity q = μ := by
    rw [← withDensity_smul _ hp, ← withDensity_smul _ hq,
      ← withDensity_add_left hpHalf]
    conv_rhs => rw [← withDensity_one (μ := μ)]
    apply withDensity_congr_ae
    filter_upwards [hbound] with x hx
    have hpx : 0 ≤ 1 + X x := by linarith [hx.1]
    have hqx : 0 ≤ 1 - X x := by linarith [hx.2]
    change (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (1 + X x) +
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (1 - X x) = 1
    rw [← mul_add, ← ENNReal.ofReal_add hpx hqx]
    rw [show (1 + X x) + (1 - X x) = 2 by ring]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)
  unfold fDiv
  rw [havg]
  dsimp only
  congr 1
  apply lintegral_congr_ae
  filter_upwards [Measure.rnDeriv_withDensity μ hp, Measure.rnDeriv_withDensity μ hq, hbound] with x hpx hqx hx
  rw [hpx, hqx]
  change F.gbarExt (((ENNReal.ofReal (1 + X x)).toReal -
      (ENNReal.ofReal (1 - X x)).toReal) / 2) = _
  rw [ENNReal.toReal_ofReal (by linarith [hx.1]),
    ENNReal.toReal_ofReal (by linarith [hx.2])]
  congr 1
  ring

/-- Exact finite midpoint decomposition across the negative and positive nodes.
The two indexed families describe the negative and positive parts of the law.
Any separate mass at zero contributes its own unchanged term. -/
theorem two_point_split {I J : Type*} [Fintype I] [Fintype J] (a : I → ℝ) (b : J → ℝ)
    (mNeg : I → ℝ) (mPos : J → ℝ) {c : ℝ} (hc : 0 < c)
    (ha : ∀ i, a i < 0) (hb : ∀ j, 0 < b j)
    (hNeg : ∑ i, mNeg i * (-a i) = c) (hPos : ∑ j, mPos j * b j = c)
    (g : ℝ → ℝ) :
    ∑ i, ∑ j, (mNeg i * mPos j * ((b j - a i) / c)) *
      ((b j / (b j - a i)) * g (a i) + ((-a i) / (b j - a i)) * g (b j)) =
      (∑ i, mNeg i * g (a i)) + ∑ j, mPos j * g (b j) := by
  have hterm (i : I) (j : J) :
      (mNeg i * mPos j * ((b j - a i) / c)) *
        ((b j / (b j - a i)) * g (a i) + ((-a i) / (b j - a i)) * g (b j)) =
      ((mNeg i * g (a i)) / c) * (mPos j * b j) +
        (mNeg i * (-a i)) * ((mPos j * g (b j)) / c) := by
    have hgap : b j - a i ≠ 0 := ne_of_gt (sub_pos.mpr ((ha i).trans (hb j)))
    field_simp [hgap, ne_of_gt hc]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => (mNeg i * (-a i)) * (mPos j * g (b j) / c))]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hNeg, hPos]
  rw [Finset.sum_mul]
  simp only [div_mul_cancel₀ _ (ne_of_gt hc), mul_div_cancel₀ _ (ne_of_gt hc)]

/-- On a finite alphabet with interior midpoint nodes, the measure-theoretic divergence
equals the real weighted sum used in the loss identity. -/
theorem fDiv_withDensity_midpoint_fintype {Ω : Type*} [MeasurableSpace Ω]
    [Fintype Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : FPlus) (X : Ω → ℝ) (hbound : ∀ x, X x ∈ Ioo (-1 : ℝ) 1) :
    (fDiv F (μ.withDensity (fun x => ENNReal.ofReal (1 + X x)))
      (μ.withDensity (fun x => ENNReal.ofReal (1 - X x)))).toReal =
      (2 * F.f''1) * ∑ x, (μ {x}).toReal * F.gbar (X x) := by
  have hX : Measurable X := Measurable.of_discrete
  have hbound' : ∀ᵐ x ∂μ, X x ∈ Icc (-1 : ℝ) 1 :=
    ae_of_all _ fun x => Ioo_subset_Icc_self (hbound x)
  rw [fDiv_withDensity_midpoint μ F X hX hbound', ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith [F.f''1_pos]), lintegral_fintype, ENNReal.toReal_sum]
  · congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [ENNReal.toReal_mul]
    have hxNeg : X x ≠ -1 := ne_of_gt (hbound x).1
    have hxPos : X x ≠ 1 := ne_of_lt (hbound x).2
    simp [FPlus.gbarExt, hxNeg, hxPos, ENNReal.toReal_ofReal (F.gbar_nonneg (hbound x)), mul_comm]
  · intro x _
    have hxNeg : X x ≠ -1 := ne_of_gt (hbound x).1
    have hxPos : X x ≠ 1 := ne_of_lt (hbound x).2
    exact ENNReal.mul_ne_top (by simp [FPlus.gbarExt, hxNeg, hxPos]) (measure_ne_top μ {x})

/-- The finite loss identity for the actual measure-theoretic divergence, expressed in
input and output midpoint laws. The closed-interval posterior identification for a given
kernel is a separate step. -/
theorem finite_midpoint_divergence_loss (F : FPlus) {m : ℕ} {a b : ℝ}
    (ha1 : -1 < a) (ha0 : a < 0) (hb0 : 0 < b) (hb1 : b < 1)
    (μ : Measure (Fin 2)) [IsFiniteMeasure μ] (ν : Measure (Fin m)) [IsFiniteMeasure ν]
    (hmLeft : (μ {0}).toReal = b / (b - a))
    (hmRight : (μ {1}).toReal = -a / (b - a))
    (z : Fin m → ℝ) (hz : ∀ y, z y ∈ Icc a b)
    (hw : ∑ y, (ν {y}).toReal = 1)
    (hmean : ∑ y, (ν {y}).toReal * z y = 0) :
    let x : Fin 2 → ℝ := ![a, b]
    let P := μ.withDensity (fun i => ENNReal.ofReal (1 + x i))
    let Q := μ.withDensity (fun i => ENNReal.ofReal (1 - x i))
    let P' := ν.withDensity (fun y => ENNReal.ofReal (1 + z y))
    let Q' := ν.withDensity (fun y => ENNReal.ofReal (1 - z y))
    1 - (fDiv F P' Q' / fDiv F P Q).toReal =
      ∑ y, (ν {y}).toReal * (((z y - a) * (b - z y) / (-a * b)) *
        (divDiff2 F.gbar a (z y) b / divDiff2 F.gbar a 0 b)) := by
  let x : Fin 2 → ℝ := ![a, b]
  have hx : ∀ i, x i ∈ Ioo (-1 : ℝ) 1 := by
    intro i
    fin_cases i
    · change a ∈ Ioo (-1 : ℝ) 1
      exact ⟨ha1, by linarith⟩
    · change b ∈ Ioo (-1 : ℝ) 1
      exact ⟨by linarith, hb1⟩
  have hz' (y : Fin m) : z y ∈ Ioo (-1 : ℝ) 1 :=
    ⟨ha1.trans_le (hz y).1, (hz y).2.trans_lt hb1⟩
  dsimp only
  rw [ENNReal.toReal_div, fDiv_withDensity_midpoint_fintype ν F z hz',
    fDiv_withDensity_midpoint_fintype μ F x hx, Fin.sum_univ_two, hmLeft, hmRight,
    mul_div_mul_left _ _ (by linarith [F.f''1_pos] : 2 * F.f''1 ≠ 0)]
  exact (ChannelReductions.lemma1_loss_identity F ha1 ha0 hb0 hb1
    (fun y => (ν {y}).toReal) z hw hmean hz).2

/-- Interior divided difference for the tilted Pearson midpoint generator. -/
theorem tilted_divDiff2 {a z b t : ℝ} (haz : a < z) (hzb : z < b)
    (ha : 0 < 1 + t * a) (hz : 0 < 1 + t * z) (hb : 0 < 1 + t * b) :
    divDiff2 (fun x => x ^ 2 / (1 + t * x)) a z b =
      1 / ((1 + t * a) * (1 + t * z) * (1 + t * b)) := by
  have ha' : 1 + a * t ≠ 0 := by simpa [mul_comm] using ne_of_gt ha
  have hz' : 1 + z * t ≠ 0 := by simpa [mul_comm] using ne_of_gt hz
  have hb' : 1 + b * t ≠ 0 := by simpa [mul_comm] using ne_of_gt hb
  unfold divDiff2
  field_simp [ne_of_gt ha, ne_of_gt hz, ne_of_gt hb, ha', hz', hb',
    ne_of_gt (sub_pos.mpr haz), ne_of_gt (sub_pos.mpr hzb),
    ne_of_gt (sub_pos.mpr (haz.trans hzb))]
  ring

/-- A finite posterior law has a minimizing tilt on the closed interval. The kernel at
either endpoint posterior is zero for every tilt, including the limiting tilts. -/
theorem finite_tilt_minimizer {m : ℕ} {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (w z : Fin m → ℝ) (hz : ∀ i, z i ∈ Icc a b) :
    let loss : ℝ → ℝ := fun t =>
      ∑ i, w i * (((z i - a) * (b - z i) / (-a * b)) / (1 + t * z i))
    ∃ t ∈ Icc (-1 / b) (-1 / a), IsMinOn loss (Icc (-1 / b) (-1 / a)) t := by
  let T := Icc (-1 / b) (-1 / a)
  have hzero : 0 ∈ T := ⟨(div_neg_of_neg_of_pos (by norm_num) hb).le,
    (div_pos_of_neg_of_neg (by norm_num) ha).le⟩
  apply isCompact_Icc.exists_isMinOn ⟨0, hzero⟩
  refine continuousOn_finsetSum _ fun i _ => ?_
  rcases (hz i).1.eq_or_lt with hzi | haz
  · simp [← hzi, continuousOn_const]
  rcases (hz i).2.eq_or_lt with hzi | hzb
  · simp [hzi, continuousOn_const]
  refine continuousOn_const.mul (continuousOn_const.div ?_ ?_)
  · exact continuousOn_const.add (continuousOn_id.mul continuousOn_const)
  · intro t ht
    change 1 + t * z i ≠ (0 : ℝ)
    have hta : 0 ≤ 1 + t * a := by
      linarith [(le_div_iff_of_neg ha).mp ht.2]
    have htb : 0 ≤ 1 + t * b := by
      linarith [(div_le_iff₀ hb).mp ht.1]
    rcases lt_trichotomy t 0 with htneg | rfl | htpos
    · exact ne_of_gt (by linarith [mul_lt_mul_of_neg_left hzb htneg])
    · norm_num
    · exact ne_of_gt (by linarith [mul_lt_mul_of_pos_left haz htpos])

/-- Finite midpoint output law for two channel rows, including output letters absent
from both rows. The two factorization identities give the output masses of the input
laws with relative densities `1 + x` and `1 - x` at the midpoint nodes. -/
theorem finite_binary_output_law {m : ℕ} {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (u v : Fin m → ℝ) (hu : ∀ y, 0 ≤ u y) (hv : ∀ y, 0 ≤ v y)
    (huSum : ∑ y, u y = 1) (hvSum : ∑ y, v y = 1) :
    let l := b / (b - a)
    let r := -a / (b - a)
    let w := fun y => l * u y + r * v y
    let z := fun y => (a * (l * u y) + b * (r * v y)) / w y
    (∀ y, 0 ≤ w y ∧ z y ∈ Icc a b) ∧
      (∑ y, w y = 1) ∧ (∑ y, w y * z y = 0) ∧
      ∀ y, w y * (1 + z y) = (1 + a) * (l * u y) + (1 + b) * (r * v y) ∧
        w y * (1 - z y) = (1 - a) * (l * u y) + (1 - b) * (r * v y) := by
  dsimp only
  let l := b / (b - a)
  let r := -a / (b - a)
  let w : Fin m → ℝ := fun y => l * u y + r * v y
  let z : Fin m → ℝ := fun y => (a * (l * u y) + b * (r * v y)) / w y
  change (∀ y, 0 ≤ w y ∧ z y ∈ Icc a b) ∧
    (∑ y, w y = 1) ∧ (∑ y, w y * z y = 0) ∧
    ∀ y, w y * (1 + z y) = (1 + a) * (l * u y) + (1 + b) * (r * v y) ∧
      w y * (1 - z y) = (1 - a) * (l * u y) + (1 - b) * (r * v y)
  have hd : 0 < b - a := sub_pos.mpr (ha.trans hb)
  have hl : 0 < l := div_pos hb hd
  have hr : 0 < r := div_pos (neg_pos.mpr ha) hd
  have hwu (y) : 0 ≤ l * u y := mul_nonneg hl.le (hu y)
  have hwv (y) : 0 ≤ r * v y := mul_nonneg hr.le (hv y)
  have hw (y) : 0 ≤ w y := add_nonneg (hwu y) (hwv y)
  have hzero (y) (hy : w y = 0) : l * u y = 0 ∧ r * v y = 0 := by
    dsimp [w] at hy
    constructor <;> linarith [hwu y, hwv y]
  have hwz (y) : w y * z y = a * (l * u y) + b * (r * v y) := by
    by_cases hy : w y = 0
    · simp [hy, (hzero y hy).1, (hzero y hy).2]
    · exact mul_div_cancel₀ _ hy
  have hmass : l + r = 1 := by
    dsimp [l, r]
    field_simp [hd.ne']
    ring
  have hcenter : a * l + b * r = 0 := by
    dsimp [l, r]
    field_simp [hd.ne']
    ring
  refine ⟨fun y => ⟨hw y, ?_⟩, ?_, ?_, fun y => ?_⟩
  · rcases (hw y).eq_or_lt with hy | hy
    · have hz0 : z y = 0 := by simp [z, ← hy]
      rw [hz0]
      exact ⟨ha.le, hb.le⟩
    · constructor
      · exact (le_div_iff₀ hy).2 (by dsimp only [w]; nlinarith [mul_nonneg hd.le (hwv y)])
      · exact (div_le_iff₀ hy).2 (by dsimp only [w]; nlinarith [mul_nonneg hd.le (hwu y)])
  · simpa [w, Finset.sum_add_distrib, ← Finset.mul_sum, huSum, hvSum] using hmass
  · simp_rw [hwz, Finset.sum_add_distrib, ← Finset.mul_sum, huSum, hvSum, mul_one, hcenter]
  · constructor
    · rw [mul_add, mul_one, hwz]
      dsimp only [w]
      ring
    · rw [mul_sub, mul_one, hwz]
      dsimp only [w]
      ring

private theorem withDensity_apply_singleton {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (ξ : Measure Ω) (g : Ω → ℝ≥0∞) (y : Ω) :
    ξ.withDensity g {y} = g y * ξ {y} := by
  rw [withDensity_apply _ (measurableSet_singleton y), lintegral_singleton]

/-- The printed `f`-loss identity for a finite-output binary Markov kernel, with
both input laws represented relative to their interior binary midpoint. -/
theorem binary_kernel_divergence_loss (F : FPlus) {m : ℕ} {a b : ℝ}
    (ha1 : -1 < a) (ha0 : a < 0) (hb0 : 0 < b) (hb1 : b < 1)
    (μ : Measure (Fin 2)) [IsProbabilityMeasure μ]
    (hmLeft : (μ {0}).toReal = b / (b - a))
    (hmRight : (μ {1}).toReal = -a / (b - a))
    (W : ProbabilityTheory.Kernel (Fin 2) (Fin m)) [ProbabilityTheory.IsMarkovKernel W] :
    let x : Fin 2 → ℝ := ![a, b]
    let ν := μ.bind W
    let u : Fin m → ℝ := fun y => ((W 0) {y}).toReal
    let v : Fin m → ℝ := fun y => ((W 1) {y}).toReal
    let z := fun y =>
      (a * (b / (b - a) * u y) + b * (-a / (b - a) * v y)) / (ν {y}).toReal
    let P := μ.withDensity (fun i => ENNReal.ofReal (1 + x i))
    let Q := μ.withDensity (fun i => ENNReal.ofReal (1 - x i))
    1 - (fDiv F (P.bind W) (Q.bind W) / fDiv F P Q).toReal =
      ∑ y, (ν {y}).toReal * (((z y - a) * (b - z y) / (-a * b)) *
        (divDiff2 F.gbar a (z y) b / divDiff2 F.gbar a 0 b)) := by
  let x : Fin 2 → ℝ := ![a, b]
  let ν := μ.bind W
  let u : Fin m → ℝ := fun y => ((W 0) {y}).toReal
  let v : Fin m → ℝ := fun y => ((W 1) {y}).toReal
  let l := b / (b - a)
  let r := -a / (b - a)
  let z := fun y => (a * (l * u y) + b * (r * v y)) / (ν {y}).toReal
  have hbind (ξ : Measure (Fin 2)) (y : Fin m) :
      (ξ.bind W) {y} = W 0 {y} * ξ {0} + W 1 {y} * ξ {1} := by
    rw [Measure.bind_apply (measurableSet_singleton y) W.measurable.aemeasurable,
      lintegral_fintype, Fin.sum_univ_two]
  have hbindReal (ξ : Measure (Fin 2)) [IsFiniteMeasure ξ] (y : Fin m) :
      ((ξ.bind W) {y}).toReal = u y * (ξ {0}).toReal + v y * (ξ {1}).toReal := by
    rw [hbind, ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul,
      ENNReal.toReal_mul]
  have hw (y) : (ν {y}).toReal = l * u y + r * v y := by
    rw [hbindReal μ y, hmLeft, hmRight, mul_comm (u y), mul_comm (v y)]
  have hrow (i : Fin 2) : ∑ y : Fin m, ((W i) {y}).toReal = 1 := by
    change ∑ y ∈ Finset.univ, (W i).real {y} = 1
    simp
  have hlaw := finite_binary_output_law ha0 hb0 u v (fun y => ENNReal.toReal_nonneg)
    (fun y => ENNReal.toReal_nonneg) (hrow 0) (hrow 1)
  dsimp only at hlaw
  have hz (y) : z y ∈ Icc a b := by
    dsimp only [z]
    rw [hw]
    exact (hlaw.1 y).2
  have hmass : ∑ y, (ν {y}).toReal = 1 := by
    simpa only [hw] using hlaw.2.1
  have hmean : ∑ y, (ν {y}).toReal * z y = 0 := by
    simpa only [z, hw] using hlaw.2.2.1
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_bind W.measurable.aemeasurable (ae_of_all _ fun _ => inferInstance)
  have hpush (s : ℝ) (hs : s = 1 ∨ s = -1) :
      (μ.withDensity (fun i => ENNReal.ofReal (1 + s * x i))).bind W =
      ν.withDensity (fun y => ENNReal.ofReal (1 + s * z y)) := by
    apply Measure.ext_of_singleton
    intro y
    simp only [hbind, withDensity_apply_singleton]
    apply (ENNReal.toReal_eq_toReal_iff'
      (ENNReal.add_ne_top.mpr ⟨
        ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
        ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))⟩)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp
    have hza : -1 < z y := ha1.trans_le (hz y).1
    have hzb : z y < 1 := (hz y).2.trans_lt hb1
    rw [ENNReal.toReal_add
      (ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)))
      (ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)))]
    simp only [ENNReal.toReal_mul]
    change u y * ((ENNReal.ofReal (1 + s * a)).toReal * (μ {0}).toReal) +
      v y * ((ENNReal.ofReal (1 + s * b)).toReal * (μ {1}).toReal) =
      (ENNReal.ofReal (1 + s * z y)).toReal * (ν {y}).toReal
    rw [hmLeft, hmRight]
    rcases hs with rfl | rfl
    · simp only [one_mul, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 + a),
        ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 + b),
        ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 + z y)]
      have h := (hlaw.2.2.2 y).1
      dsimp only [z]
      rw [hw]
      convert h.symm using 1 <;> ring
    · simp only [neg_one_mul, ← sub_eq_add_neg, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - a),
        ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - b),
        ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - z y)]
      have h := (hlaw.2.2.2 y).2
      dsimp only [z]
      rw [hw]
      convert h.symm using 1 <;> ring
  dsimp only
  rw [show (μ.withDensity (fun i => ENNReal.ofReal (1 + x i))).bind W =
      ν.withDensity (fun y => ENNReal.ofReal (1 + z y)) by simpa using hpush 1 (Or.inl rfl),
    show (μ.withDensity (fun i => ENNReal.ofReal (1 - x i))).bind W =
      ν.withDensity (fun y => ENNReal.ofReal (1 - z y)) by
      simpa [sub_eq_add_neg] using hpush (-1) (Or.inr rfl)]
  exact finite_midpoint_divergence_loss F ha1 ha0 hb0 hb1 μ ν hmLeft hmRight z hz hmass hmean

end InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.ProbabilityLaws

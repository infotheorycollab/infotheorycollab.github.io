import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Hellinger
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Deterministic error budget of Theorem 3(b) with the same tomography
tolerance as in the query reduction. We dominate both integrals by simpler
power functions, avoiding the logarithmic terms. -/
noncomputable section
open scoped ComplexOrder MatrixOrder
open MeasureTheory Real InfoTheory InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity
variable {d : ℕ}

def truncated (ρ σ : DensityMatrix d) (κ ε : ℝ) :=
  (∫ t in (1 : ℝ)..κ, hockey ρ σ t / t) +
    ∫ u in (1 : ℝ)..(4/ε), hockey σ ρ u / u^2

lemma effect_le_hockey (ρ σ : DensityMatrix d) (t : ℝ) (M : Effect d) :
    prob ρ M - t * prob σ M ≤ hockey ρ σ t := by
  apply le_csSup _ (Set.mem_range_self M)
  refine ⟨1 + |t|,?_⟩
  rintro _ ⟨i,rfl⟩
  have hm := mul_le_mul_of_nonneg_right (neg_le_abs t) (prob_range σ i).1
  have hi := mul_le_of_le_one_right (abs_nonneg t) (prob_range σ i).2
  linarith only [hm,hi,(prob_range ρ i).2]

lemma hockey_lip (ρ σ : DensityMatrix d) (t u : ℝ) :
    hockey ρ σ t - hockey ρ σ u ≤ |t - u| := by
  let Z : Effect d := ⟨0, Matrix.PosSemidef.zero, by simpa using
    (Matrix.PosSemidef.one : (1 : Matrix (Fin d) (Fin d) ℂ).PosSemidef)⟩
  apply sub_le_iff_le_add.mpr
  refine csSup_le ⟨_,Z,rfl⟩ ?_
  rintro _ ⟨M,rfl⟩
  have h₁ := mul_le_mul_of_nonneg_right (neg_le_abs (t-u)) (prob_range σ M).1
  have h₂ := mul_le_of_le_one_right (abs_nonneg (t-u)) (prob_range σ M).2
  linarith only [h₁,h₂,effect_le_hockey ρ σ u M]

lemma hockey_continuous (ρ σ : DensityMatrix d) : Continuous (hockey ρ σ) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro t u
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  exact abs_sub_le_iff.mpr ⟨hockey_lip ρ σ t u, (hockey_lip ρ σ u t).trans_eq
    (abs_sub_comm _ _)⟩

lemma power_bound (ρ σ a b : DensityMatrix d) {η t : ℝ} (ht : 1 ≤ t)
    (hρ : 1 - rootFidelity a ρ ≤ η) (hσ : 1 - rootFidelity b σ ≤ η) :
    |hockey a b t - hockey ρ σ t| ≤ 3 * √(2*η) * √t + 2*η*t := by
  have hp := zero_lt_one.trans_le ht
  have hs : 1 ≤ √t := by simpa using sqrt_le_sqrt ht
  have h₁ := sqrt_le_sqrt (mul_le_mul_of_nonneg_left hρ (by norm_num : (0:ℝ) ≤ 2))
  have h₂ := mul_le_mul_of_nonneg_left hσ (by positivity : 0 ≤ 2*t)
  have h₃ := sqrt_le_sqrt h₂
  rw [show 2*t*η = t*(2*η) by ring, sqrt_mul hp.le] at h₃
  linarith only [matrix_stability ρ σ a b hp,h₁,h₂,h₃,
    mul_le_mul_of_nonneg_left hs (sqrt_nonneg (2*η))]

lemma weighted_integral_bound {b : ℝ} (hb : 1 ≤ b) (f g h H : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc 1 b)) (hg : ContinuousOn g (Set.Icc 1 b))
    (hh : ContinuousOn h (Set.Icc 1 b))
    (hd : ∀ t, 1 ≤ t → HasDerivAt H (h t) t)
    (he : ∀ t, 1 ≤ t → |f t - g t| ≤ h t) :
    |(∫ t in (1 : ℝ)..b, f t) - ∫ t in (1 : ℝ)..b, g t| ≤ H b - H 1 := by
  rw [← Set.uIcc_of_le hb] at hf hg hh
  have hhi : IntervalIntegrable h volume 1 b := hh.intervalIntegrable
  have hd' : ∀ t ∈ Set.uIcc 1 b, HasDerivAt H (h t) t := by
    rw [Set.uIcc_of_le hb]
    exact fun t ht => hd t ht.1
  rw [← intervalIntegral.integral_sub hf.intervalIntegrable hg.intervalIntegrable,
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt hd' hhi, ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le hb (Filter.Eventually.of_forall
    fun t ht => by simpa only [Real.norm_eq_abs] using he t ht.1.le) hhi

lemma forward_error (ρ σ a b : DensityMatrix d) {η k : ℝ} (hk : 1 ≤ k)
    (hρ : 1 - rootFidelity a ρ ≤ η) (hσ : 1 - rootFidelity b σ ≤ η) :
    |(∫ t in (1 : ℝ)..k, hockey a b t / t) - ∫ t in (1 : ℝ)..k, hockey ρ σ t / t| ≤
      6 * √(2*η) * (√k - 1) + 2*η*k := by
  let c := √(2*η)
  have hn := (sub_nonneg.mpr (rootFidelity_le_one a ρ)).trans hρ
  have hnz : ∀ t ∈ Set.Icc 1 k, t ≠ (0 : ℝ) :=
    fun _ ht => (zero_lt_one.trans_le ht.1).ne'
  refine (weighted_integral_bound hk _ _ (fun t => 3*c/√t + 2*η)
    (fun t => 6*c*√t + 2*η*t)
    ((hockey_continuous a b).continuousOn.div continuousOn_id hnz)
    ((hockey_continuous ρ σ).continuousOn.div continuousOn_id hnz) ?_ ?_ ?_).trans ?_
  · refine (continuousOn_const.div Real.continuous_sqrt.continuousOn
      ?_).add continuousOn_const
    exact fun _ ht => (sqrt_pos_of_pos (zero_lt_one.trans_le ht.1)).ne'
  · intro t ht
    have hp := zero_lt_one.trans_le ht
    have hp' := sqrt_pos_of_pos hp
    convert ((Real.hasDerivAt_sqrt hp.ne').const_mul (6*c)).add
      ((hasDerivAt_id' t).const_mul (2*η)) using 1
    field_simp; ring
  · intro t ht
    have hp := zero_lt_one.trans_le ht
    have hs := sqrt_pos_of_pos hp
    simp only [Pi.div_apply,id_eq]
    rw [← sub_div, abs_div, abs_of_pos hp]
    apply (div_le_div_of_nonneg_right (power_bound ρ σ a b ht hρ hσ) hp.le).trans
    change (3*c*√t+2*η*t)/t ≤ _
    apply le_of_eq
    field_simp
    nlinarith only [congrArg (fun x => 3*c*x) (sq_sqrt hp.le)]
  · unfold c; rw [sqrt_one]; linarith

lemma reverse_error (ρ σ a b : DensityMatrix d) {η k : ℝ} (hk : 1 ≤ k)
    (hρ : 1 - rootFidelity a ρ ≤ η) (hσ : 1 - rootFidelity b σ ≤ η) :
    |(∫ t in (1 : ℝ)..k, hockey a b t / t^2) - ∫ t in (1 : ℝ)..k, hockey ρ σ t / t^2| ≤
      6 * √(2*η) + 2*η*k := by
  let c := √(2*η)
  have hn := (sub_nonneg.mpr (rootFidelity_le_one a ρ)).trans hρ
  have hnz : ∀ t ∈ Set.Icc 1 k, t^2 ≠ (0 : ℝ) :=
    fun _ ht => pow_ne_zero _ (zero_lt_one.trans_le ht.1).ne'
  refine (weighted_integral_bound hk _ _ (fun t => 3*c/(t*√t) + 2*η)
    (fun t => -(6*c)/√t + 2*η*t)
    ((hockey_continuous a b).continuousOn.div (continuousOn_id.pow 2) hnz)
    ((hockey_continuous ρ σ).continuousOn.div (continuousOn_id.pow 2) hnz) ?_ ?_ ?_).trans ?_
  · refine (continuousOn_const.div (continuousOn_id.mul Real.continuous_sqrt.continuousOn)
      ?_).add continuousOn_const
    exact fun _ ht => mul_ne_zero (zero_lt_one.trans_le ht.1).ne'
      (sqrt_pos_of_pos (zero_lt_one.trans_le ht.1)).ne'
  · intro t ht
    have hp := zero_lt_one.trans_le ht
    have hs := sqrt_pos_of_pos hp
    convert ((hasDerivAt_const t (-(6*c))).div (Real.hasDerivAt_sqrt hp.ne') hs.ne').add
      ((hasDerivAt_id' t).const_mul (2*η)) using 1
    rw [sq_sqrt hp.le]; field_simp; ring
  · intro t ht
    have hp := zero_lt_one.trans_le ht
    have hs := sqrt_pos_of_pos hp
    simp only [Pi.div_apply,Pi.pow_apply,id_eq]
    rw [← sub_div, abs_div, abs_of_pos (sq_pos_of_pos hp)]
    apply (div_le_div_of_nonneg_right (power_bound ρ σ a b ht hρ hσ) (sq_nonneg _)).trans
    change (3*c*√t+2*η*t)/t^2 ≤ _
    rw [add_div]
    apply add_le_add
    · apply le_of_eq
      field_simp
      nlinarith only [congrArg (fun x => 3*c*x) (sq_sqrt hp.le)]
    · field_simp
      nlinarith [mul_nonneg hn (sub_nonneg.mpr ht)]
  · unfold c; rw [sqrt_one, div_one, neg_div]
    linarith only [hn, show 0 ≤ 6 * √(2*η) / √k by positivity]

theorem plugin_error (ρ σ a b : DensityMatrix d) {κ ε D : ℝ}
    (hk : 1 ≤ κ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hρ : 1 - rootFidelity a ρ ≤ ε^2/(400*κ))
    (hσ : 1 - rootFidelity b σ ≤ ε^2/(400*κ))
    (tail : |truncated ρ σ κ ε - D| ≤ ε/4) :
    |truncated a b κ ε - D| < 7/10 * ε := by
  let η := ε^2/(400*κ)
  have hk' := zero_lt_one.trans_le hk
  have hn : 0 ≤ η := by unfold η; positivity
  have he : 1 ≤ 4/ε := (le_div_iff₀ hε).mpr (by linarith)
  have hf := forward_error ρ σ a b hk hρ hσ
  have hr := reverse_error σ ρ b a he hσ hρ
  have hsum : |truncated a b κ ε - truncated ρ σ κ ε| ≤
      6 * √(2*η) * √κ + 2*η*κ + 2*η*(4/ε) := by
    unfold truncated
    rw [add_sub_add_comm]
    apply (abs_add_le _ _).trans
    apply (add_le_add hf hr).trans
    unfold η; linarith
  have hprod : η*κ = ε^2/400 := by unfold η; field_simp
  have hc : 6 * √(2*η) * √κ < 17/40 * ε := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt (by positivity : 0 ≤ 2*η),sq_sqrt hk'.le]
    nlinarith only [hprod, sq_pos_of_pos hε]
  have hs : 2*η*(4/ε) ≤ ε/50 := by
    rw [← mul_div_assoc,div_le_iff₀ hε]
    nlinarith only [hprod,mul_nonneg hn (sub_nonneg.mpr hk)]
  apply (abs_sub_le _ (truncated ρ σ κ ε) _).trans_lt
  nlinarith only [hsum,tail,hs,hc,hprod,mul_nonneg hε.le (sub_nonneg.mpr hε')]


def mesh (b : ℝ) (n : ℕ) := (b-1) / n

def leftSum (f : ℝ → ℝ) (b : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, mesh b n * f (1 + i * mesh b n)

lemma left_sum_error {b : ℝ} {n : ℕ} (hb : 1 ≤ b) (hn : 0 < (n : ℝ))
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ici 1))
    (hm : AntitoneOn f (Set.Ici 1)) (hr : ∀ t, 1 ≤ t → f t ∈ Set.Icc (0 : ℝ) 1) :
    |leftSum f b n - ∫ t in (1 : ℝ)..b, f t| ≤ mesh b n := by
  let h := mesh b n
  let u : ℕ → ℝ := fun i => 1 + i*h
  have hh : 0 ≤ h := div_nonneg (sub_nonneg.mpr hb) hn.le
  have hu (i : ℕ) : 1 ≤ u i := le_add_of_nonneg_right (by positivity)
  have hd (i : ℕ) : u (i+1) - u i = h := by unfold u; push_cast; ring
  have hi {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) : IntervalIntegrable f volume x y :=
    ContinuousOn.intervalIntegrable (hf.mono (by
      rw [Set.uIcc_of_le hy]
      exact fun _ ht => hx.trans ht.1))
  have hlocal (n : ℕ) :
      (∑ i ∈ Finset.range n, h*f (u i)) - (∫ t in (1 : ℝ)..u n, f t)
        ∈ Set.Icc (0 : ℝ) (h*(f 1-f (u n))) := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      have hle : u n ≤ u (n+1) := sub_nonneg.mp ((hd n).symm ▸ hh)
      have hInt := hi (hu n) hle
      have h₁ : (∫ t in u n..u (n+1), f t) ≤ ∫ _t in u n..u (n+1), f (u n) :=
        intervalIntegral.integral_mono_on hle hInt intervalIntegrable_const
          (fun _ ht => hm (hu n) ((hu n).trans ht.1) ht.1)
      have h₂ : (∫ _t in u n..u (n+1), f (u (n+1))) ≤ ∫ t in u n..u (n+1), f t :=
        intervalIntegral.integral_mono_on hle intervalIntegrable_const hInt
          (fun _ ht => hm ((hu n).trans ht.1) (hu _) ht.2)
      rw [intervalIntegral.integral_const, smul_eq_mul,hd] at h₁ h₂
      rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals
        (hi le_rfl (hu n)) hInt]
      exact ⟨by linarith only [ih.1,h₁], by linarith only [ih.2,h₂]⟩
  have he : u n = b := by
    unfold u h mesh
    field_simp
    ring
  have hs := hlocal n
  rw [he] at hs
  change |(∑ i ∈ Finset.range n, h*f (u i)) - (∫ t in (1 : ℝ)..b, f t)| ≤ h
  rw [abs_of_nonneg hs.1]
  exact hs.2.trans (mul_le_of_le_one_right hh (by linarith only [(hr 1 le_rfl).2,(hr b hb).1]))

lemma hockey_range (ρ σ : DensityMatrix d) {t : ℝ} (ht : 1 ≤ t) :
    hockey ρ σ t ∈ Set.Icc (0 : ℝ) 1 := by
  let Z : Effect d := ⟨0, Matrix.PosSemidef.zero, by simpa using
    (Matrix.PosSemidef.one : (1 : Matrix (Fin d) (Fin d) ℂ).PosSemidef)⟩
  constructor
  · simpa [Z,prob] using effect_le_hockey ρ σ t Z
  · refine csSup_le ⟨_,Z,rfl⟩ ?_
    rintro _ ⟨M,rfl⟩
    exact (sub_le_self _ (mul_nonneg (zero_le_one.trans ht) (prob_range σ M).1)).trans
      (prob_range ρ M).2

lemma hockey_anti (ρ σ : DensityMatrix d) {t u : ℝ} (h : t ≤ u) :
    hockey ρ σ u ≤ hockey ρ σ t := by
  let Z : Effect d := ⟨0, Matrix.PosSemidef.zero, by simpa using
    (Matrix.PosSemidef.one : (1 : Matrix (Fin d) (Fin d) ℂ).PosSemidef)⟩
  refine csSup_le ⟨_,Z,rfl⟩ ?_
  rintro _ ⟨M,rfl⟩
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right h (prob_range σ M).1) _).trans
    (effect_le_hockey ρ σ t M)

lemma hockey_quadrature (ρ σ : DensityMatrix d) (k : ℕ) {b : ℝ} {n : ℕ}
    (hb : 1 ≤ b) (hn : 0 < (n : ℝ)) :
    |leftSum (fun t => hockey ρ σ t / t^k) b n -
      (∫ t in (1 : ℝ)..b, hockey ρ σ t / t^k)| ≤ mesh b n := by
  apply left_sum_error hb hn
  · exact (hockey_continuous ρ σ).continuousOn.div (continuousOn_id.pow k)
      (fun _ ht => pow_ne_zero _ (zero_lt_one.trans_le ht).ne')
  · intro t ht u hu h
    exact div_le_div₀ (hockey_range ρ σ ht).1 (hockey_anti ρ σ h)
      (pow_pos (zero_lt_one.trans_le ht) k) (pow_le_pow_left₀ (zero_le_one.trans ht) h k)
  · intro t ht
    have hs := hockey_range ρ σ ht
    have hp := pow_pos (zero_lt_one.trans_le ht) k
    exact ⟨div_nonneg hs.1 hp.le, (div_le_one hp).mpr (hs.2.trans (one_le_pow₀ ht))⟩

def estimate (ρ σ : DensityMatrix d) (κ ε : ℝ) (n m : ℕ) :=
  leftSum (fun t => hockey ρ σ t / t^1) κ n +
  leftSum (fun t => hockey σ ρ t / t^2) (4/ε) m

theorem estimate_error (ρ σ a b : DensityMatrix d) {κ ε D : ℝ}
    (hk : 1 ≤ κ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hρ : 1 - rootFidelity a ρ ≤ ε^2/(400*κ))
    (hσ : 1 - rootFidelity b σ ≤ ε^2/(400*κ))
    (tail : |truncated ρ σ κ ε - D| ≤ ε/4) {n m : ℕ}
    (hn : 10 * κ / ε ≤ (n : ℝ)) (hm : 40 / ε^2 ≤ (m : ℝ)) :
    |estimate a b κ ε n m - D| < 9/10 * ε := by
  have hk' := zero_lt_one.trans_le hk
  have hn' := (show 0 < 10 * κ / ε by positivity).trans_le hn
  have hm' := (show 0 < 40 / ε^2 by positivity).trans_le hm
  have he : 1 ≤ 4/ε := (le_div_iff₀ hε).mpr (by linarith)
  have hn₀ : mesh κ n ≤ ε/10 := (div_le_iff₀ hn').mpr
    (by linarith only [(div_le_iff₀ hε).mp hn])
  have hm₀ : mesh (4/ε) m ≤ ε/10 := by
    apply (div_le_iff₀ hm').mpr
    apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hε).mpr
    nlinarith only [(div_le_iff₀ (sq_pos_of_pos hε)).mp hm,hε]
  have hf := (hockey_quadrature a b 1 hk hn').trans hn₀
  simp only [pow_one] at hf
  have hr := (hockey_quadrature b a 2 he hm').trans hm₀
  have hq : |estimate a b κ ε n m - truncated a b κ ε| ≤ ε/10 + ε/10 := by
    unfold estimate truncated
    simp only [pow_one]
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add hf hr)
  apply (abs_sub_le _ (truncated a b κ ε) _).trans_lt
  linarith only [hq, plugin_error ρ σ a b hk hε hε' hρ hσ tail]



lemma positive_effect {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    ∃ F : Effect d, F.val * H = H⁺ := by
  let f : ℝ → ℝ := fun x => if 0 < x then 1 else 0
  have h₁ : 0 ≤ cfc f H := cfc_nonneg (fun x _ => by unfold f; split <;> norm_num)
  have h₂ : cfc f H ≤ 1 := cfc_le_one _ _ (fun x _ => by unfold f; split <;> norm_num)
  refine ⟨⟨cfc f H,Matrix.nonneg_iff_posSemidef.mp h₁,Matrix.le_iff.mp h₂⟩,?_⟩
  change cfc f H * H = H⁺
  have he : (fun x : ℝ => f x * x) = (·⁺ : ℝ → ℝ) := by
    funext x
    unfold f
    split
    · rename_i h
      simp [posPart_def,max_eq_left h.le]
    · rename_i h
      simp [posPart_def,max_eq_right (le_of_not_gt h)]
  have hc : ContinuousOn f (spectrum ℝ H) := H.finite_real_spectrum.continuousOn f
  rw [CFC.posPart_def,cfcₙ_eq_cfc,← he,cfc_mul f (fun x => x) H hc continuousOn_id,
    cfc_id' ℝ H hH.isSelfAdjoint]

lemma hockey_trace (ρ σ : DensityMatrix d) (t : ℝ) :
    hockey ρ σ t = ((ρ.mat - (t:ℂ) • σ.mat)⁺).trace.re := by
  let H := ρ.mat - (t:ℂ) • σ.mat
  have hh : H.IsHermitian := ρ.posSemidef.isHermitian.sub (by
    rw [Matrix.IsHermitian,Matrix.conjTranspose_smul,σ.posSemidef.isHermitian.eq,Complex.star_def,
      Complex.conj_ofReal])
  obtain ⟨F,hF⟩ := positive_effect hh
  have he (M : Effect d) : prob ρ M - t * prob σ M = (M.val * H).trace.re := by
    unfold H prob
    rw [Matrix.mul_sub, Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,
      Complex.sub_re,Complex.re_ofReal_mul]
  apply le_antisymm
  · refine csSup_le ⟨_,F,rfl⟩ ?_
    rintro _ ⟨M,rfl⟩
    have h₁ := (posSemidef_mul_trace_nonneg M.property.2
      (Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg H))).1
    have h₂ := (posSemidef_mul_trace_nonneg M.property.1
      (Matrix.le_iff.mp (CFC.le_posPart hh.isSelfAdjoint))).1
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,Complex.sub_re] at h₁
    rw [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re] at h₂
    change prob ρ M - t * prob σ M ≤ (H⁺).trace.re
    rw [he]
    change _ ≤ (H⁺).trace.re
    linarith only [h₁,h₂]
  · have h := effect_le_hockey ρ σ t F
    rw [he,hF] at h
    exact h

theorem positive_part_stability (ρ σ a b : DensityMatrix d) {t : ℝ} (ht : 0 < t) :
    |((a.mat - (t:ℂ) • b.mat)⁺).trace.re - ((ρ.mat - (t:ℂ) • σ.mat)⁺).trace.re| ≤
      √(2 * (1 - rootFidelity a ρ)) + 2 * √(2*t*(1 - rootFidelity b σ)) +
        2*t*(1 - rootFidelity b σ) := by
  rw [← hockey_trace, ← hockey_trace]
  exact matrix_stability ρ σ a b ht


/-- The classical postprocessing step of 3(b). Both true states can vary
with the trial, as in random support compression. They have the same
target D. The truncated representation is the external input. No
independence of the two tomography estimates is assumed. -/
theorem plugin_failure {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ρ σ a b : Ω → DensityMatrix d) {κ ε D : ℝ}
    (hk : 1 ≤ κ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (tail : ∀ w, |truncated (ρ w) (σ w) κ ε - D| ≤ ε/4) {n m : ℕ}
    (hn : 10 * κ / ε ≤ (n : ℝ)) (hm : 40 / ε^2 ≤ (m : ℝ))
    (out : Ω → ℝ) (rounding : ∀ w, |out w - estimate (a w) (b w) κ ε n m| ≤ ε/10) :
    μ.real {w | ε < |out w - D|} ≤
      μ.real {w | ε^2/(400*κ) < 1 - rootFidelity (a w) (ρ w)} +
      μ.real {w | ε^2/(400*κ) < 1 - rootFidelity (b w) (σ w)} := by
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro w hw
  change ε < |out w - D| at hw
  by_contra h
  rw [Set.mem_union,not_or] at h
  have he := estimate_error (ρ w) (σ w) (a w) (b w) hk hε hε'
    (le_of_not_gt h.1) (le_of_not_gt h.2) (tail w) hn hm
  linarith only [he,hw,rounding w,abs_sub_le (out w) (estimate (a w) (b w) κ ε n m) D]

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity

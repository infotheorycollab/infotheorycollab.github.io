import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.OutDensity

/-! # Optimality conditions

Sufficiency with uniqueness, and necessity, for an arbitrary set of input values. -/

noncomputable section
namespace InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

/-- A law is the unique optimizer over a feasible set. -/
def IsUniqueOptimal (S : Set ℝ) (m : ℝ) (P : Measure ℝ) : Prop :=
  Feasible S m P ∧ info P = capacityOn S m ∧
    ∀ Q, Feasible S m Q → info Q = capacityOn S m → Q = P

lemma lintegral_affine_le {S : Set ℝ} (hS : S ⊆ Ici 0) {m a l : ℝ} {Q : Measure ℝ}
    (hQ : Feasible S m Q) (ha : 0 ≤ a) (hl : 0 ≤ l) :
    ∫⁻ x, ENNReal.ofReal (a + l * x) ∂Q ≤ ENNReal.ofReal (a + l * m) := by
  have := hQ.prob
  have hi : Integrable (fun x => a + l * x) Q :=
    (integrable_const a).add (hQ.integrable.const_mul l)
  have h0 : 0 ≤ᵐ[Q] fun x => a + l * x := by
    filter_upwards [hQ.mem] with x hx
    have h1 : 0 ≤ x := hS hx
    have h2 := mul_nonneg hl h1
    simp only [Pi.zero_apply]
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hi h0]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_add (integrable_const a) (hQ.integrable.const_mul l), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  have := mul_le_mul_of_nonneg_left hQ.mean hl
  linarith

lemma info_add_le_of_affine {S : Set ℝ} (hS : S ⊆ Ici 0) {m a l : ℝ} {P Q : Measure ℝ}
    [IsProbabilityMeasure P] (hQ : Feasible S m Q) (ha : 0 ≤ a) (hl : 0 ≤ l)
    (h : ∀ x ∈ S, divergence (dens P) x ≤ a + l * x) :
    info Q + klDiv (output Q) (output P) ≤ ENNReal.ofReal (a + l * m) := by
  have := hQ.prob
  rw [info_add_klDiv_output Q (output P)]
  refine le_trans (lintegral_mono_ae (hQ.mem.mono fun x hx => ?_)) (lintegral_affine_le hS hQ ha hl)
  rw [klDiv_output P x]
  exact ENNReal.ofReal_le_ofReal (h x hx)

/-- **Sufficiency and uniqueness.** -/
theorem unique_optimal_of_affine {S : Set ℝ} (hS : S ⊆ Ici 0) {m a l : ℝ} {P : Measure ℝ}
    (hP : Feasible S m P) (ha : 0 ≤ a) (hl : 0 ≤ l)
    (h : ∀ x ∈ S, divergence (dens P) x ≤ a + l * x)
    (hI : info P = ENNReal.ofReal (a + l * m)) : IsUniqueOptimal S m P := by
  have := hP.prob
  have hcap : capacityOn S m = info P := by
    refine le_antisymm (iSup₂_le fun Q hQ => ?_) (info_le_capacityOn hP)
    rw [hI]
    exact le_self_add.trans (info_add_le_of_affine hS hQ ha hl h)
  refine ⟨hP, hcap.symm, fun Q hQ hQe => ?_⟩
  have := hQ.prob
  have h1 := info_add_le_of_affine (P := P) hS hQ ha hl h
  rw [← hI, hQe, hcap] at h1
  have hfin : info P ≠ ∞ := by rw [hI]; exact ENNReal.ofReal_ne_top
  have h2 : klDiv (output Q) (output P) = 0 := by
    by_contra hne
    exact absurd h1 (not_le.mpr (ENNReal.lt_add_right hfin hne))
  exact output_injective (klDiv_eq_zero_iff.mp h2)

/-- Time sharing between two input laws. -/
def share (t : ℝ) (P Q : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - t) • P + ENNReal.ofReal t • Q

section Share
variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {t : ℝ}

lemma share_prob (h0 : 0 ≤ t) (h1 : t ≤ 1) : IsProbabilityMeasure (share t P Q) := by
  constructor
  simp only [share, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) h0]
  simp

lemma share_lintegral (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂(share t P Q) =
      ENNReal.ofReal (1 - t) * ∫⁻ x, f x ∂P + ENNReal.ofReal t * ∫⁻ x, f x ∂Q := by
  simp only [share, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma share_integrable {f : ℝ → ℝ} (hf : Integrable f P) (hg : Integrable f Q) :
    Integrable f (share t P Q) :=
  (hf.smul_measure ENNReal.ofReal_ne_top).add_measure (hg.smul_measure ENNReal.ofReal_ne_top)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma share_integral (h0 : 0 ≤ t) (h1 : t ≤ 1) {f : ℝ → ℝ} (hf : Integrable f P)
    (hg : Integrable f Q) :
    ∫ x, f x ∂(share t P Q) = (1 - t) * ∫ x, f x ∂P + t * ∫ x, f x ∂Q := by
  unfold share
  rw [integral_add_measure (hf.smul_measure ENNReal.ofReal_ne_top)
    (hg.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal h0]
  simp

lemma share_dens (h0 : 0 ≤ t) (h1 : t ≤ 1) (y : ℝ) :
    dens (share t P Q) y = (1 - t) * dens P y + t * dens Q y :=
  share_integral h0 h1 (dens_integrable P y) (dens_integrable Q y)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma share_feasible {S : Set ℝ} {m m' : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hP : Feasible S m P)
    (hQ : Feasible S m' Q) : Feasible S ((1 - t) * m + t * m') (share t P Q) := by
  have := hP.prob
  have := hQ.prob
  refine ⟨share_prob h0 h1, ?_, share_integrable hP.integrable hQ.integrable, ?_⟩
  · unfold share
    rw [ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure hP.mem _, Measure.ae_smul_measure hQ.mem _⟩
  · rw [share_integral h0 h1 hP.integrable hQ.integrable]
    have h2 := mul_le_mul_of_nonneg_left hP.mean (show 0 ≤ 1 - t by linarith)
    have h3 := mul_le_mul_of_nonneg_left hQ.mean h0
    linarith

/-- Information of a time-shared input. -/
lemma share_info_ge (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ENNReal.ofReal (1 - t) * info P +
      ENNReal.ofReal t * ∫⁻ x, klDiv (gaussianReal x 1) (output (share t P Q)) ∂Q ≤
        info (share t P Q) := by
  have := share_prob (P := P) (Q := Q) h0 h1
  rw [info_eq_lintegral (share t P Q), share_lintegral]
  gcongr
  rw [← info_add_klDiv_output P (output (share t P Q))]
  exact le_self_add

end Share

/-- As the time share vanishes the divergence to the shared output converges. -/
lemma tendsto_divergence_share (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (x : ℝ) :
    Tendsto (fun n : ℕ => divergence (dens (share (1 / ((n : ℝ) + 2)) P Q)) x) atTop
      (𝓝 (divergence (dens P) x)) := by
  have ht0 : ∀ n : ℕ, 0 ≤ 1 / ((n : ℝ) + 2) := fun n => by positivity
  have ht1 : ∀ n : ℕ, 1 / ((n : ℝ) + 2) ≤ 1 / 2 := fun n =>
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have htl : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  obtain ⟨K, hK0, hK⟩ := log_dens_bound P
  let G := fun z : ℝ => |Real.log (normalPdf z)| +
    (|Real.log peakDensity| + Real.log 2 + (K + x ^ 2 + 2 * x * z + 1 * z ^ 2))
  have hG : Integrable G noise := integrable_log_normalPdf.abs.add
    ((integrable_const _).add (integrable_noise_quad _ _ _))
  refine tendsto_integral_of_dominated_convergence G (fun n => ?_) hG (fun n => ?_)
    (ae_of_all _ fun z => ?_)
  · have := share_prob (P := P) (Q := Q) (ht0 n) (by linarith [ht1 n])
    exact (integrable_log_normalPdf.sub (log_dens_integrable _ x)).aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    have := share_prob (P := P) (Q := Q) (ht0 n) (by linarith [ht1 n])
    set t := 1 / ((n : ℝ) + 2)
    have hp := dens_pos P (x + z)
    have hq := dens_pos Q (x + z)
    have hlow : dens P (x + z) / 2 ≤ dens (share t P Q) (x + z) := by
      rw [share_dens (ht0 n) (by linarith [ht1 n])]
      nlinarith [ht0 n, ht1 n, mul_nonneg (ht0 n) hq.le]
    have h1 := Real.log_le_log (by positivity) hlow
    rw [Real.log_div hp.ne' two_ne_zero] at h1
    have h2 := Real.log_le_log (dens_pos (share t P Q) (x + z)) (dens_le _ (x + z))
    have h3 := abs_le.mp (hK (x + z))
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add_right ?_ _)
    rw [abs_le]
    constructor
    · nlinarith [abs_nonneg (Real.log peakDensity)]
    · nlinarith [le_abs_self (Real.log peakDensity), sq_nonneg (x + z)]
  · refine tendsto_const_nhds.sub (Tendsto.log ?_ (dens_pos P _).ne')
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub htl).mul_const (dens P (x + z)) |>.add
      (htl.mul_const (dens Q (x + z)))
    simp only [sub_zero, one_mul, zero_mul, add_zero] at h
    refine h.congr fun n => ?_
    rw [share_dens (ht0 n) (by linarith [ht1 n])]

/-- **Necessity.** The information density of an optimal law, averaged over any feasible law,
is at most the capacity. -/
theorem kkt_necessary {S : Set ℝ} {m : ℝ} {P Q : Measure ℝ} (hP : Feasible S m P)
    (hQ : Feasible S m Q) (hopt : capacityOn S m ≤ info P) (hfin : info P ≠ ∞) :
    ∫⁻ x, ENNReal.ofReal (divergence (dens P) x) ∂Q ≤ info P := by
  have := hP.prob
  have := hQ.prob
  let t := fun n : ℕ => 1 / ((n : ℝ) + 2)
  have ht0 : ∀ n : ℕ, 0 < t n := fun n => by positivity
  have ht1 : ∀ n : ℕ, t n ≤ 1 / 2 := fun n =>
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hb : ∀ n, ∫⁻ x, klDiv (gaussianReal x 1) (output (share (t n) P Q)) ∂Q ≤ info P := by
    intro n
    have h1 : t n ≤ 1 := by linarith [ht1 n]
    have hf : Feasible S m (share (t n) P Q) := by
      have := share_feasible (ht0 n).le h1 hP hQ
      convert this using 1; ring
    have h2 := (share_info_ge (P := P) (Q := Q) (ht0 n).le h1).trans
      ((info_le_capacityOn hf).trans hopt)
    have h3 : info P = ENNReal.ofReal (1 - t n) * info P + ENNReal.ofReal (t n) * info P := by
      rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (ht0 n).le]; simp
    have h4 : ENNReal.ofReal (1 - t n) * info P ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
    have h5 : ENNReal.ofReal (t n) *
        ∫⁻ x, klDiv (gaussianReal x 1) (output (share (t n) P Q)) ∂Q ≤
          ENNReal.ofReal (t n) * info P := by
      rw [← ENNReal.add_le_add_iff_left h4]
      exact h2.trans h3.le
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (ht0 n)).ne'
      ENNReal.ofReal_ne_top).mp h5
  have hmeas : ∀ n, Measurable fun x => klDiv (gaussianReal x 1) (output (share (t n) P Q)) := by
    intro n
    have := share_prob (P := P) (Q := Q) (ht0 n).le (by linarith [ht1 n])
    exact GaussianDhtAffineBridge.measurable_conditional_kl channel
      (Kernel.const ℝ (output (share (t n) P Q)))
  calc ∫⁻ x, ENNReal.ofReal (divergence (dens P) x) ∂Q
      = ∫⁻ x, liminf (fun n => klDiv (gaussianReal x 1) (output (share (t n) P Q))) atTop ∂Q := by
        refine lintegral_congr fun x => ?_
        symm
        refine Tendsto.liminf_eq ?_
        have h := (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_divergence_share P Q x)
        refine h.congr fun n => ?_
        have := share_prob (P := P) (Q := Q) (ht0 n).le (by linarith [ht1 n])
        exact (klDiv_output (share (t n) P Q) x).symm
    _ ≤ liminf (fun n => ∫⁻ x, klDiv (gaussianReal x 1) (output (share (t n) P Q)) ∂Q) atTop :=
        lintegral_liminf_le hmeas
    _ ≤ _ := by
        refine (liminf_le_liminf (Eventually.of_forall hb)).trans ?_
        simp

end InfoTheory.PaperProofs.OpticalIntensityPeakPlateau

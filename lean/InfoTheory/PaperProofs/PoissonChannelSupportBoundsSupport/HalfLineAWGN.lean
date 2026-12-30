import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.HalfLineAWGNFixedWidth
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.HalfLineContact
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.HalfLineKKTModel

/-! The Gaussian-channel clauses of the universal half-line theorem. -/

open scoped BigOperators BoundedContinuousFunction Classical ENNReal Topology
open Filter MeasureTheory Set
open Metric

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

-- The cited Poisson existence theorem supplies an optimizer at every admissible pair.
variable (poisson : ∀ {lam₀ A : ℝ}, 0 ≤ lam₀ → 0 < A → Nonempty (ShamaiOptimizer lam₀ A))

private def largeDarkRoot (n : ℕ) : ℝ := (n : ℝ) + 1

private theorem largeDarkRoot_pos (n : ℕ) : 0 < largeDarkRoot n := by
  unfold largeDarkRoot
  positivity

private theorem largeDarkRoot_tendsto : Tendsto largeDarkRoot atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

private noncomputable def fixedWidthOpt {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ShamaiOptimizer ((largeDarkRoot n) ^ 2) (2 * a * largeDarkRoot n + a ^ 2) :=
  (poisson (lam₀ := (largeDarkRoot n) ^ 2) (A := 2 * a * largeDarkRoot n + a ^ 2)
    (sq_nonneg _) (by positivity [largeDarkRoot_pos n])).some

private theorem inward_count_bounds {b a : ℝ} (hb : 0 < b) (ha : 0 < a)
    (opt : ShamaiOptimizer (b ^ 2) (2 * a * b + a ^ 2)) (i : Fin opt.k) :
    let x := peakCoord (2 * a * b + a ^ 2 + b ^ 2) (opt.pts i + b ^ 2)
    let y := a - intensityToCentered b a (opt.pts i)
    0 ≤ x ∧ x ≤ y ∧ (0 < y → 0 < x) := by
  let B := 2 * a * b + a ^ 2 + b ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hrad : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  have hu : 0 ≤ opt.pts i + b ^ 2 := add_nonneg (opt.pts_mem i).1 (sq_nonneg b)
  have huB : opt.pts i + b ^ 2 ≤ B := add_le_add (opt.pts_mem i).2 le_rfl
  dsimp only
  rw [inwardCentered_eq_root hb.le ha]
  have hdiff := (inward_root_coord_difference hB hu huB).1
  refine ⟨div_nonneg (sub_nonneg.mpr huB) hrad.le, sub_nonneg.mp hdiff, fun hpos => ?_⟩
  have hlt : opt.pts i + b ^ 2 < B := by
    refine lt_of_le_of_ne huB (fun he => ?_)
    rw [he, sub_self, mul_zero] at hpos
    exact (lt_irrefl 0) hpos
  exact div_pos (sub_pos.mpr hlt) hrad

private theorem positive_peakMeasure_of_point {lam₀ A : ℝ}
    (opt : ShamaiOptimizer lam₀ A) (i : Fin opt.k)
    {U : Set ℝ} (hU : MeasurableSet U)
    (hi : peakCoord (A + lam₀) (opt.pts i + lam₀) ∈ U) : 0 < peakMeasure opt U := by
  rw [peakMeasure_apply_set opt hU]
  have hweight : 0 < ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) :=
    ENNReal.ofReal_pos.mpr (mul_pos (Real.exp_pos _) (opt.w_pos i))
  refine hweight.trans_le ?_
  exact Finset.single_le_sum
    (f := fun j : Fin opt.k => ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf j))
    (fun _ _ => bot_le) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

private theorem awgnPeakMeasure_Iio_zero {a : ℝ} {P : ProbabilityMeasure ℝ}
    (hPsupp : (P : Measure ℝ) (Icc (-a) a)ᶜ = 0) : awgnPeakMeasure a P (Iio 0) = 0 := by
  have hg : Measurable (fun t : ℝ => a - t) := measurable_const.sub measurable_id
  rw [awgnPeakMeasure, smul_apply, smul_eq_mul, awgnInwardPrior,
    P.map_apply' hg.aemeasurable measurableSet_Iio]
  have hsub : (fun t : ℝ => a - t) ⁻¹' Iio 0 ⊆ (Icc (-a) a)ᶜ := by
    intro t ht ht'
    exact (not_lt_of_ge (sub_nonneg.mpr ht'.2)) ht
  rw [measure_mono_null hsub hPsupp, mul_zero]

include poisson in
private theorem fixedWidth_awgn_isolation {a δ S₀ : ℝ} (ha : 0 < a) (hS : S₀ ≤ 2 * a)
    (hiso : ∀ {lam₀ A : ℝ}, 0 ≤ lam₀ → 0 < A →
      S₀ ≤ 2 * (Real.sqrt (A + lam₀) - Real.sqrt lam₀) →
      ∀ opt : ShamaiOptimizer lam₀ A, peakMeasure opt (Ioo 0 δ) = 0)
    {P : ProbabilityMeasure ℝ} (hPsupp : (P : Measure ℝ) (Icc (-a) a)ᶜ = 0)
    (hPkkt : ∀ t ∈ Icc (-a) a, awgnKKTGap P t ≤ 0) :
    awgnPeakMeasure a P (Ioo 0 δ) = 0 := by
  have hprior : (awgnInwardPrior a P : Measure ℝ) (Ioo 0 δ) = 0 := by
    by_contra hne
    have hpos := bot_lt_iff_ne_bot.mpr hne
    let opt := fixedWidthOpt poisson ha
    have hconv :=
      awgnInwardPrior_tendsto_fixed_width ha largeDarkRoot_pos largeDarkRoot_tendsto opt hPsupp hPkkt
    obtain ⟨n, hn⟩ := (eventually_pos_open_of_probability_tendsto hconv isOpen_Ioo hpos).exists
    obtain ⟨i, hi⟩ := inwardPrior_exists_atom (opt n) measurableSet_Ioo hn
    obtain ⟨_, hxy, hposx⟩ := inward_count_bounds (largeDarkRoot_pos n) ha (opt n) i
    have hi' := positive_peakMeasure_of_point (opt n) i measurableSet_Ioo
      ⟨hposx hi.1, hxy.trans_lt hi.2⟩
    have hwidth : S₀ ≤ 2 * (Real.sqrt (2 * a * largeDarkRoot n + a ^ 2 + (largeDarkRoot n) ^ 2) -
        Real.sqrt ((largeDarkRoot n) ^ 2)) := by
      rwa [fixedWidth_root_width (largeDarkRoot_pos n).le ha]
    exact hi'.ne' (hiso (sq_nonneg _) (by positivity [largeDarkRoot_pos n]) hwidth (opt n))
  rw [awgnPeakMeasure, smul_apply, smul_eq_mul, hprior, mul_zero]

include poisson in
/-- The capacity-scaled Gaussian optimizers converge vaguely to the same
half-line solution as the Poisson optimizers. The full width is `2 * a n`. -/
theorem theorem4_awgn_vague {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hat : Tendsto a atTop atTop)
    (P : ℕ → ProbabilityMeasure ℝ)
    (hPsupp : ∀ n, (P n : Measure ℝ) (Icc (-(a n)) (a n))ᶜ = 0)
    (hPkkt : ∀ n, ∀ t ∈ Icc (-(a n)) (a n), awgnKKTGap (P n) t ≤ 0)
    (sol : HalfLineKKTSol) {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun n => ∫ x, f x ∂awgnPeakMeasure (a n) (P n)) atTop
      (𝓝 (∫ x, f x ∂sol.μ)) := by
  let opt := fun n => fixedWidthOpt poisson (ha n)
  apply tendsto_of_fixed_width_approximations
    (g := fun n k => ∫ x, f x ∂rootPeakMeasure (opt n k))
  · intro n
    exact rootPeakMeasure_tendsto_awgn_peak_fixed_width (ha n) largeDarkRoot_pos
      largeDarkRoot_tendsto (opt n) (hPsupp n) (hPkkt n) hf hc
  · intro k
    let b := fun n => largeDarkRoot (k n)
    have hb (n : ℕ) : 0 < b n := largeDarkRoot_pos _
    have hlam (n : ℕ) : 0 ≤ (b n) ^ 2 := sq_nonneg _
    have hA (n : ℕ) : 0 < 2 * a n * b n + (a n) ^ 2 := by positivity [ha n, hb n]
    have hwidth : Tendsto (fun n => 2 * (Real.sqrt (2 * a n * b n + (a n) ^ 2 + (b n) ^ 2) -
        Real.sqrt ((b n) ^ 2))) atTop atTop := by
      refine ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr hat).congr (fun n => ?_)
      exact (fixedWidth_root_width (hb n).le (ha n)).symm
    have hS := peak_scale_tendsto_of_root_width hlam hA hwidth
    obtain ⟨sol', huniq, _, _, ht, _⟩ :=
      theorem4_edge_limit_complete.1 hlam hA hS (fun n => opt n (k n))
    simpa only [← huniq sol] using
      rootPeakMeasure_tendsto_compact_test hlam hA hS (fun n => opt n (k n)) ht hf hc

include poisson in
/-- The Gaussian optimizer's scaled endpoint mass tends to the limiting endpoint atom. -/
theorem theorem4_awgn_endpoint_mass {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hat : Tendsto a atTop atTop)
    (P : ℕ → ProbabilityMeasure ℝ)
    (hPsupp : ∀ n, (P n : Measure ℝ) (Icc (-(a n)) (a n))ᶜ = 0)
    (hPkkt : ∀ n, ∀ t ∈ Icc (-(a n)) (a n), awgnKKTGap (P n) t ≤ 0)
    (sol : HalfLineKKTSol) (hFneg : (1 / 2 : ℝ) < sol.gap (-1)) :
    Tendsto (fun n => (awgnPeakMeasure (a n) (P n)).real ({0} : Set ℝ)) atTop
      (𝓝 (sol.μ.real {0})) := by
  obtain ⟨δ₁, S₀, hδ₁, _, hiso⟩ := theorem4_poisson_uniform_isolation
  have hsupp : sol.μ.supportᶜ ∈ 𝓝[≠] (0 : ℝ) := sol.support_isolated (by linarith) 0
  obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.mem_nhdsWithin_iff.mp hsupp
  let δ := min δ₁ δ₂
  have hlim_no : sol.μ (Ioo 0 δ) = 0 := by
    apply measure_mono_null _ Measure.measure_compl_support
    intro x hx
    apply hδ₂_sub
    exact ⟨by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact hx.2.trans_le (min_le_right _ _), by simpa using hx.1.ne'⟩
  have hnoatom : ∀ᶠ n in atTop,
      awgnPeakMeasure (a n) (P n) (Iio 0) = 0 ∧
      awgnPeakMeasure (a n) (P n) (Ioo 0 δ) = 0 := by
    filter_upwards [hat.eventually_ge_atTop (S₀ / 2)] with n hSn
    have hwidth : S₀ ≤ 2 * a n := by linarith only [hSn]
    exact ⟨awgnPeakMeasure_Iio_zero (hPsupp n),
      measure_mono_null (Ioo_subset_Ioo_right (min_le_left _ _))
        (fixedWidth_awgn_isolation poisson (ha n) hwidth hiso (hPsupp n) (hPkkt n))⟩
  apply tendsto_endpoint_mass_of_vague_isolation (lt_min hδ₁ hδ₂) hnoatom
    ⟨sol.supp_nonneg, hlim_no⟩
  intro f hf hc
  exact theorem4_awgn_vague poisson ha hat P hPsupp hPkkt sol hf hc

private theorem tendsto_real_atTop_of_sequences {g : ℝ → ℝ} {L : ℝ}
    (hseq : ∀ T : ℕ → ℝ, (∀ n, 0 < T n) → Tendsto T atTop atTop →
      Tendsto (fun n => g (T n)) atTop (𝓝 L)) :
    Tendsto g atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  by_contra! h
  obtain ⟨ε, hε, hbad⟩ := h
  choose T hT hfar using fun n : ℕ => hbad (largeDarkRoot n)
  have hTpos (n : ℕ) : 0 < T n := (largeDarkRoot_pos n).trans_le (hT n)
  have hTt := tendsto_atTop_mono hT largeDarkRoot_tendsto
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hseq T hTpos hTt) ε hε
  exact (hfar N).not_gt (hN N le_rfl)

include poisson in
/-- The Gaussian clauses as stated with real widths tending to infinity.
The optimizer family `P T` uses centered input on `[-T/2,T/2]`; its
reflection into `[0,T]` is the inward input law in the theorem. -/
theorem theorem4_awgn_edge_convergence {μ : Measure ℝ} (hμ : HalfLineGaussianKKT μ)
    (hμneg : (1 / 2 : ℝ) < halfLineGaussianGap μ (-1)) (P : ℝ → ProbabilityMeasure ℝ)
    (hPsupp : ∀ T, 0 < T → (P T : Measure ℝ) (Icc (-(T / 2)) (T / 2))ᶜ = 0)
    (hPkkt : ∀ T, 0 < T → ∀ t ∈ Icc (-(T / 2)) (T / 2), awgnKKTGap (P T) t ≤ 0) :
    (∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun T => ∫ x, f x ∂awgnPeakMeasure (T / 2) (P T)) atTop
        (𝓝 (∫ x, f x ∂μ))) ∧
    Tendsto (fun T => Real.exp (awgnCap (P T)) *
        (awgnInwardPrior (T / 2) (P T) : Measure ℝ).real ({0} : Set ℝ)) atTop
      (𝓝 (μ.real {0})) := by
  let sol := hμ.toSolution
  have hFneg : (1 / 2 : ℝ) < sol.gap (-1) := by
    rw [sol.gap_eq_halfLineGaussianGap]
    exact hμneg
  constructor
  · intro f hf hc
    apply tendsto_real_atTop_of_sequences
    intro T hT hTt
    have ha (n : ℕ) : 0 < T n / 2 := by positivity [hT n]
    exact theorem4_awgn_vague poisson ha (hTt.atTop_div_const (by norm_num)) (fun n => P (T n))
      (fun n => hPsupp (T n) (hT n)) (fun n => hPkkt (T n) (hT n)) sol hf hc
  · apply tendsto_real_atTop_of_sequences
    intro T hT hTt
    have ha (n : ℕ) : 0 < T n / 2 := by positivity [hT n]
    have ht := theorem4_awgn_endpoint_mass poisson ha (hTt.atTop_div_const (by norm_num))
      (fun n => P (T n))
      (fun n => hPsupp (T n) (hT n)) (fun n => hPkkt (T n) (hT n)) sol hFneg
    refine ht.congr ?_
    intro n
    rw [awgnPeakMeasure, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rfl

private theorem fixedWidth_inward_card_le_count_card {b a r : ℝ} (hb : 0 < b) (ha : 0 < a)
    (opt : ShamaiOptimizer (b ^ 2) (2 * a * b + a ^ 2)) :
    let y := fun i => a - intensityToCentered b a (opt.pts i)
    let x := fun i => peakCoord (2 * a * b + a ^ 2 + b ^ 2) (opt.pts i + b ^ 2)
    ((Finset.univ.image y).filter (fun t => t ∈ Iio r)).card ≤
      ((Finset.univ.image x).filter (fun t => t ∈ Icc 0 r)).card := by
  let y := fun i => a - intensityToCentered b a (opt.pts i)
  let x := fun i => peakCoord (2 * a * b + a ^ 2 + b ^ 2) (opt.pts i + b ^ 2)
  change ((Finset.univ.image y).filter _).card ≤ ((Finset.univ.image x).filter _).card
  let s := Finset.univ.filter (fun i => y i ∈ Iio r)
  have hroot : ((Finset.univ.image y).filter (fun t => t ∈ Iio r)) = s.image y := by
    ext t
    simp only [s, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, hi⟩
  have hinj : Function.Injective x := by
    intro i j hij
    apply opt.pts_inj
    have hrad : Real.sqrt (2 * a * b + a ^ 2 + b ^ 2) ≠ 0 := by
      rw [fixedWidth_peak_sqrt hb.le ha]
      positivity
    dsimp only [x, peakCoord] at hij
    have h := (div_left_inj₀ hrad).mp hij
    linarith
  have hsub : s.image x ⊆ (Finset.univ.image x).filter (fun t => t ∈ Icc 0 r) := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    have hy : y i < r := (Finset.mem_filter.mp hi).2
    obtain ⟨hx, hxy, _⟩ := inward_count_bounds hb ha opt i
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
      ⟨hx, (hxy.trans_lt hy).le⟩⟩
  rw [hroot]
  exact Finset.card_image_le.trans ((Finset.card_image_of_injective s hinj).ge.trans
    (Finset.card_le_card hsub))

include poisson in
/-- At sufficiently large Gaussian widths the Poisson constant also bounds
every finite set of Gaussian atoms in any fixed peak layer. -/
private theorem awgn_peak_layer_finset_count :
    ∃ C S₀ : ℝ, 0 < C ∧ 0 < S₀ ∧
      ∀ {a R : ℝ}, 0 < a → S₀ ≤ 2 * a → 0 ≤ R →
        ∀ P : ProbabilityMeasure ℝ,
          (P : Measure ℝ) (Icc (-a) a)ᶜ = 0 →
          (∀ t ∈ Icc (-a) a, awgnKKTGap P t ≤ 0) →
          ∀ s : Finset ℝ,
            (∀ x ∈ s, x ∈ Icc 0 R ∧ 0 < (awgnInwardPrior a P : Measure ℝ) {x}) →
            (s.card : ℝ) ≤ C * (1 + R ^ 2) := by
  obtain ⟨C, S₀, hC, hS₀, hcount⟩ := theorem4_poisson_peak_layer_count
  refine ⟨C, S₀, hC, hS₀, fun {a R} ha hS hR P hPsupp hPkkt s hs => ?_⟩
  let opt := fixedWidthOpt poisson ha
  let S (n : ℕ) := Finset.univ.image
    (fun i => a - intensityToCentered (largeDarkRoot n) a ((opt n).pts i))
  have hconv :=
    awgnInwardPrior_tendsto_fixed_width ha largeDarkRoot_pos largeDarkRoot_tendsto opt hPsupp hPkkt
  have hsurvive (U : Set ℝ) (hU : IsOpen U) (hpos : 0 < (awgnInwardPrior a P : Measure ℝ) U) :
      ∀ᶠ n in atTop, ∃ x ∈ S n, x ∈ U := by
    filter_upwards [eventually_pos_open_of_probability_tendsto hconv hU hpos] with n hn
    obtain ⟨i, hi⟩ := inwardPrior_exists_atom (opt n) hU.measurableSet hn
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩
  have hbound (r : ℝ) (hr : R < r) : (s.card : ℝ) ≤ C * (1 + r ^ 2) := by
    have hle := eventually_card_le_of_open_atom_survival (S := S) isOpen_Iio hsurvive s
      (fun x hx => ⟨(hs x hx).1.2.trans_lt hr, (hs x hx).2⟩)
    obtain ⟨n, hn, hb₁⟩ := (hle.and (largeDarkRoot_tendsto.eventually_ge_atTop (16 * r))).exists
    have hrt := fixedWidth_peak_sqrt (largeDarkRoot_pos n).le ha
    have hrmax : r ≤ Real.sqrt (2 * a * largeDarkRoot n + a ^ 2 + (largeDarkRoot n) ^ 2) / 16 := by
      rw [hrt]
      linarith
    have hlo := fixedWidth_inward_card_le_count_card (r := r) (largeDarkRoot_pos n) ha (opt n)
    have hu := hcount (sq_nonneg (largeDarkRoot n)) (by positivity [largeDarkRoot_pos n])
      (hR.trans hr.le) hrmax (by rwa [fixedWidth_root_width (largeDarkRoot_pos n).le ha]) (opt n)
    have hcard := hn.trans hlo
    exact ((Nat.cast_le (α := ℝ)).mpr hcard).trans hu
  have hrad : Tendsto (fun n : ℕ => R + 1 / ((n : ℝ) + 1)) atTop (𝓝 R) := by
    have hconst : Tendsto (fun _ : ℕ => R) atTop (𝓝 R) := tendsto_const_nhds
    simpa only [add_zero] using hconst.add tendsto_one_div_add_atTop_nhds_zero_nat
  apply ge_of_tendsto' (tendsto_const_nhds.mul (tendsto_const_nhds.add (hrad.pow 2)))
  intro n
  exact hbound _ (lt_add_of_pos_right _ (by positivity))


include poisson in
/-- All Gaussian atoms in a compact peak layer form a finite set with the
bound in Theorem 4(3). -/
theorem theorem4_awgn_peak_layer_count :
    ∃ C S₀ : ℝ, 0 < C ∧ 0 < S₀ ∧
      ∀ {a R : ℝ}, 0 < a → S₀ ≤ 2 * a → 0 ≤ R →
        ∀ P : ProbabilityMeasure ℝ,
          (P : Measure ℝ) (Icc (-a) a)ᶜ = 0 →
          (∀ t ∈ Icc (-a) a, awgnKKTGap P t ≤ 0) →
          let atoms := {x | x ∈ Icc 0 R ∧ 0 < (awgnInwardPrior a P : Measure ℝ) {x}}
          atoms.Finite ∧ (atoms.ncard : ℝ) ≤ C * (1 + R ^ 2) := by
  obtain ⟨C, S₀, hC, hS₀, hcount⟩ := awgn_peak_layer_finset_count poisson
  refine ⟨C, S₀, hC, hS₀, fun {a R} ha hS hR P hPsupp hPkkt => ?_⟩
  let atoms := {x | x ∈ Icc 0 R ∧ 0 < (awgnInwardPrior a P : Measure ℝ) {x}}
  have hbound (s : Finset ℝ) (hs : (s : Set ℝ) ⊆ atoms) :
      (s.card : ℝ) ≤ C * (1 + R ^ 2) :=
    hcount ha hS hR P hPsupp hPkkt s (fun x hx => hs hx)
  have hfinite : atoms.Finite := by
    by_contra hnot
    obtain ⟨N, hN⟩ := exists_nat_gt (C * (1 + R ^ 2))
    obtain ⟨s, hs, hsN⟩ := Set.Infinite.exists_subset_card_eq hnot N
    exact (hN.not_ge) (hsN ▸ hbound s hs)
  change atoms.Finite ∧ (atoms.ncard : ℝ) ≤ C * (1 + R ^ 2)
  exact ⟨hfinite, by
    rw [Set.ncard_eq_toFinset_card atoms hfinite]
    exact hbound hfinite.toFinset (by simp)⟩

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

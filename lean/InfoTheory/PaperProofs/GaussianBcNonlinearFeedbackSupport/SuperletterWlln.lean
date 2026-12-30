import InfoTheory.Problems.GaussianBcFeedbackSumCapacity
import InfoTheory.Known.Certificates.GaussianBcFeedbackSumCapacity
import Mathlib.MeasureTheory.Integral.Prod

/-!
# WLLN on Finite Product Spaces and Block-Slice Measure Preservation

Provides the two measure-theoretic ingredients for Lemma 3 (`SuperletterCoding`):
1. `wlln_pi_lower_tail`: Weak Law of Large Numbers (lower tail) for `L¹` i.i.d. random variables
   on `Measure.pi (fun _ : Fin N => ν)`, proved via truncation + dominated convergence +
   Markov + Chebyshev (zero infinite-product overhead).
2. `measurePreserving_allSlices` and `measurePreserving_sliceBlock`: slicing `BcBlock ℓ` into
   `N` disjoint blocks of length `n` (`N * n ≤ ℓ`) preserves the Gaussian broadcast noise measure.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport

open InfoTheory InfoTheory.Problems.GaussianBcFeedbackSumCapacity
open InfoTheory.Known.Certificates.GaussianBcFeedbackSumCapacity

/-! ### Part 1: Pairwise independence and WLLN on `Measure.pi` -/

section Wlln

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]

private lemma integrable_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) ν) : Integrable (fun x => ∑ i ∈ s, f i x) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integrable_zero α ℝ ν
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ x, (∑ i ∈ s, f i x) ∂ν = ∑ i ∈ s, ∫ x, f i x ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Evaluation at a single coordinate `i : Fin N` is measure-preserving on `Measure.pi`. -/
lemma measurePreserving_eval_pi {N : ℕ} (i : Fin N) :
    MeasurePreserving (fun ω : Fin N → α => ω i) (Measure.pi (fun _ : Fin N => ν)) ν :=
  MeasureTheory.measurePreserving_eval (fun _ : Fin N => ν) i

/-- Evaluation at two distinct coordinates `i ≠ j` is measure-preserving into `ν.prod ν`. -/
lemma measurePreserving_pair_pi {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    MeasurePreserving (fun ω : Fin N → α => (ω i, ω j))
      (Measure.pi (fun _ : Fin N => ν)) (ν.prod ν) := by
  refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), ?_⟩
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (hs.prod ht)]
  let f : Fin N → Set α := fun k => if k = i then s else if k = j then t else Set.univ
  have hpre : (fun ω : Fin N → α => (ω i, ω j)) ⁻¹' (s ×ˢ t) = Set.univ.pi f := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left, f]
    constructor
    · rintro ⟨hi, hj⟩ k
      split_ifs with h1 h2
      · rwa [h1]
      · rwa [h2]
      · trivial
    · intro h
      refine ⟨?_, ?_⟩
      · simpa using h i
      · have := h j
        simp only [hij.symm, ↓reduceIte] at this
        exact this
  rw [hpre, Measure.pi_pi]
  have hprod : ∏ k : Fin N, ν (f k) = ν s * ν t := by
    have hsplit : ∏ k : Fin N, ν (f k) =
        ∏ k ∈ ({i, j} : Finset (Fin N)), ν (f k) := by
      symm
      refine Finset.prod_subset (Finset.subset_univ _) fun k _ hk => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [f, hk.1, hk.2]
    rw [hsplit, Finset.prod_pair hij]
    simp [f, hij.symm]
  exact hprod

/-- For bounded measurable `h` with zero mean on `ν`, `E[(∑_j h(ω_j))²] = N * E[h²]`. -/
lemma integral_sq_sum_pi_zero_mean {N : ℕ} {h : α → ℝ} (hm : Measurable h)
    (hbdd : ∃ C : ℝ, ∀ x, |h x| ≤ C) (hmean : ∫ x, h x ∂ν = 0) :
    ∫ ω, (∑ j : Fin N, h (ω j)) ^ 2 ∂(Measure.pi (fun _ : Fin N => ν)) =
      (N : ℝ) * ∫ x, h x ^ 2 ∂ν := by
  obtain ⟨C, hC⟩ := hbdd
  have hne : Nonempty α := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h0 : ν Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr hne, measure_empty]
    simp at h0
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC (Classical.arbitrary α))
  set μN := Measure.pi (fun _ : Fin N => ν)
  have hint_prod : ∀ i j : Fin N, Integrable (fun ω : Fin N → α => h (ω i) * h (ω j)) μN := by
    intro i j
    refine (integrable_const (C * C)).mono'
      (((hm.comp (measurable_pi_apply i)).mul (hm.comp (measurable_pi_apply j))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hC (ω i)) (hC (ω j)) (abs_nonneg _) hC0
  have hsq_expand : (fun ω : Fin N → α => (∑ j : Fin N, h (ω j)) ^ 2) =
      fun ω => ∑ i : Fin N, ∑ j : Fin N, h (ω i) * h (ω j) := by
    funext ω; rw [sq, Finset.sum_mul_sum]
  rw [hsq_expand, integral_finset_sum' _ (fun i _ => integrable_finset_sum' _ (fun j _ => hint_prod i j))]
  have hinner : ∀ i : Fin N,
      ∫ ω, ∑ j : Fin N, h (ω i) * h (ω j) ∂μN = ∫ x, h x ^ 2 ∂ν := by
    intro i
    rw [integral_finset_sum' _ (fun j _ => hint_prod i j)]
    rw [Finset.sum_eq_single i]
    · have hmp := measurePreserving_eval_pi (ν := ν) (N := N) i
      have hmeas2 : AEStronglyMeasurable (fun x => h x ^ 2) ν := (hm.pow_const 2).aestronglyMeasurable
      have hcomp : ∫ ω, h (ω i) ^ 2 ∂μN = ∫ x, h x ^ 2 ∂ν := by
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hmeas2)]
      simpa only [sq] using hcomp
    · intro j _ hji
      have hmp := measurePreserving_pair_pi (ν := ν) (N := N) hji.symm
      have hmeas2 : AEStronglyMeasurable (fun p : α × α => h p.1 * h p.2) (ν.prod ν) :=
        ((hm.comp measurable_fst).mul (hm.comp measurable_snd)).aestronglyMeasurable
      have hcomp : ∫ ω, h (ω i) * h (ω j) ∂μN = ∫ p : α × α, h p.1 * h p.2 ∂(ν.prod ν) := by
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hmeas2)]
      rw [hcomp, integral_prod_mul, hmean, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp [hinner]

/-- **Weak Law of Large Numbers (lower tail)** on `Measure.pi (fun _ : Fin N => ν)`:
    for any measurable `Integrable g ν` and `θ < ∫ x, g x ∂ν`,
    `P(∑_{j < N} g(ω_j) ≤ N θ) → 0` as `N → ∞`. -/
theorem wlln_pi_lower_tail {g : α → ℝ} (hg_meas : Measurable g) (hg_int : Integrable g ν)
    {θ : ℝ} (hθ : θ < ∫ x, g x ∂ν) :
    ∀ δ > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (Measure.pi (fun _ : Fin N => ν)) {ω : Fin N → α | ∑ j : Fin N, g (ω j) ≤ (N : ℝ) * θ} ≤
        ENNReal.ofReal δ := by
  intro δ hδ
  set μ := ∫ x, g x ∂ν
  set ε := (μ - θ) / 2 with hε_def
  have hε : 0 < ε := by linarith
  -- Truncate g at level M : ℕ so that E|g - g_M| < min (ε / 4) (δ * ε / 8)
  let trunc : ℕ → α → ℝ := fun M x => max (-(M : ℝ)) (min (M : ℝ) (g x))
  have htrunc_meas : ∀ M, Measurable (trunc M) := fun M =>
    measurable_const.max (measurable_const.min hg_meas)
  have htrunc_le : ∀ M x, |trunc M x| ≤ |g x| := by
    intro M x
    simp only [trunc, abs_le]
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    constructor
    · refine le_max_iff.mpr ?_
      by_cases h : -(M : ℝ) ≤ g x
      · right; exact le_min (by linarith [abs_nonneg (g x)]) (neg_abs_le (g x))
      · left; linarith [neg_abs_le (g x)]
    · exact max_le (by linarith [abs_nonneg (g x)]) (le_trans (min_le_right _ _) (le_abs_self (g x)))
  have hdiff_bound : ∀ M x, ‖|g x - trunc M x|‖ ≤ 2 * |g x| := by
    intro M x
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    linarith [abs_sub (g x) (trunc M x), htrunc_le M x]
  have hdiff_lim : ∀ x, Filter.Tendsto (fun M : ℕ => |g x - trunc M x|) Filter.atTop (nhds 0) := by
    intro x
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt |g x|
    refine tendsto_atTop_of_eventually_const (i₀ := M₀) fun M hM => ?_
    have hgx : |g x| ≤ (M : ℝ) := le_trans hM₀.le (Nat.cast_le.mpr hM)
    have h1 : g x ≤ (M : ℝ) := le_trans (le_abs_self _) hgx
    have h2 : -(M : ℝ) ≤ g x := by linarith [neg_abs_le (g x)]
    simp [trunc, min_eq_right h1, max_eq_right h2]
  have htend : Filter.Tendsto (fun M : ℕ => ∫ x, |g x - trunc M x| ∂ν) Filter.atTop (nhds 0) := by
    have := tendsto_integral_of_dominated_convergence (fun x => 2 * |g x|)
      (fun M => (continuous_abs.measurable.comp (hg_meas.sub (htrunc_meas M))).aestronglyMeasurable)
      (hg_int.abs.const_mul 2)
      (fun M => Filter.Eventually.of_forall (hdiff_bound M))
      (Filter.Eventually.of_forall hdiff_lim)
    simpa using this
  set η := min (ε / 4) (δ * ε / 8) with hη_def
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨M, hM⟩ := htend η hη
  have hM_lt : ∫ x, |g x - trunc M x| ∂ν < η := by
    have := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x => abs_nonneg _)] at this
    exact this
  -- Let gM = trunc M, mM = E[gM], h = gM - mM
  set gM := trunc M
  have hgM_meas : Measurable gM := htrunc_meas M
  have hgM_bdd : ∀ x, |gM x| ≤ (M : ℝ) := by
    intro x
    simp only [gM, trunc, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩
  have hgM_int : Integrable gM ν :=
    (integrable_const (M : ℝ)).mono' hgM_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hgM_bdd x)
  set mM := ∫ x, gM x ∂ν
  have hmM_close : μ - mM < ε / 4 := by
    have hsub : μ - mM = ∫ x, (g x - gM x) ∂ν := (integral_sub hg_int hgM_int).symm
    have hle : ∫ x, (g x - gM x) ∂ν ≤ ∫ x, |g x - gM x| ∂ν :=
      integral_mono (hg_int.sub hgM_int) (hg_int.sub hgM_int).abs (fun x => le_abs_self _)
    have : η ≤ ε / 4 := min_le_left _ _
    linarith
  let h : α → ℝ := fun x => gM x - mM
  have hh_meas : Measurable h := hgM_meas.sub measurable_const
  have hh_bdd : ∃ C : ℝ, ∀ x, |h x| ≤ C := by
    refine ⟨(M : ℝ) + |mM|, fun x => ?_⟩
    linarith [abs_sub (gM x) mM, hgM_bdd x]
  have hh_mean : ∫ x, h x ∂ν = 0 := by
    simp only [h, integral_sub hgM_int (integrable_const mM), integral_const, probReal_univ,
      one_smul]
    exact sub_self _
  set v := ∫ x, h x ^ 2 ∂ν
  have hv0 : 0 ≤ v := integral_nonneg fun x => sq_nonneg _
  -- Choose N₀ so that v / (N * (ε/2)^2) ≤ δ/2
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (8 * v / (δ * ε ^ 2))
  refine ⟨max 1 N₀, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set μN := Measure.pi (fun _ : Fin N => ν)
  -- Split event into tail1 (truncation error ≥ N * ε / 2) and tail2 (|∑ h| ≥ N * ε / 2)
  let E1 : Set (Fin N → α) := {ω | (N : ℝ) * (ε / 2) ≤ ∑ j : Fin N, |g (ω j) - gM (ω j)|}
  let E2 : Set (Fin N → α) := {ω | ((N : ℝ) * (ε / 2)) ^ 2 ≤ (∑ j : Fin N, h (ω j)) ^ 2}
  have hsub : {ω : Fin N → α | ∑ j : Fin N, g (ω j) ≤ (N : ℝ) * θ} ⊆ E1 ∪ E2 := by
    intro ω hω
    by_cases h1 : (N : ℝ) * (ε / 2) ≤ ∑ j : Fin N, |g (ω j) - gM (ω j)|
    · exact Or.inl h1
    · right
      push Not at h1
      have hdiff_le : ∑ j : Fin N, gM (ω j) - ∑ j : Fin N, g (ω j) ≤
          ∑ j : Fin N, |g (ω j) - gM (ω j)| := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have := neg_le_abs (g (ω j) - gM (ω j))
        linarith
      have hsum_h : ∑ j : Fin N, h (ω j) = (∑ j : Fin N, gM (ω j)) - (N : ℝ) * mM := by
        simp [h, Finset.sum_sub_distrib]
      have hω' : ∑ j : Fin N, g (ω j) ≤ (N : ℝ) * θ := hω
      have hneg : ∑ j : Fin N, h (ω j) ≤ -((N : ℝ) * (ε / 2)) := by
        have hgap : θ + ε / 2 - mM ≤ -(ε / 2) := by linarith
        nlinarith
      have hsq : ((N : ℝ) * (ε / 2)) ^ 2 ≤ (∑ j : Fin N, h (ω j)) ^ 2 := by
        nlinarith [mul_nonneg hNpos.le (by positivity : (0 : ℝ) ≤ ε / 2)]
      exact hsq
  -- Bound μN E1 via Markov
  have hE1 : μN E1 ≤ ENNReal.ofReal (δ / 2) := by
    have hdiff_base : Integrable (fun x => |g x - gM x|) ν := (hg_int.sub hgM_int).abs
    have hdiff_int : ∀ j : Fin N, Integrable (fun ω : Fin N → α => |g (ω j) - gM (ω j)|) μN := by
      intro j
      have hmp := measurePreserving_eval_pi (ν := ν) (N := N) j
      refine ⟨(continuous_abs.measurable.comp ((hg_meas.sub hgM_meas).comp hmp.measurable)).aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have hmeas_enn : Measurable (fun x => ‖|g x - gM x|‖ₑ) :=
        (continuous_abs.measurable.comp (hg_meas.sub hgM_meas)).enorm
      have hl := hmp.lintegral_comp hmeas_enn
      change ∫⁻ ω, ‖|g (ω j) - gM (ω j)|‖ₑ ∂μN < ⊤
      rw [hl]
      exact hdiff_base.2
    have hsum_int : Integrable (fun ω : Fin N → α => ∑ j : Fin N, |g (ω j) - gM (ω j)|) μN :=
      integrable_finset_sum' _ fun j _ => hdiff_int j
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (μ := μN) (f := fun ω : Fin N → α => ∑ j : Fin N, |g (ω j) - gM (ω j)|)
      (Filter.Eventually.of_forall fun ω => Finset.sum_nonneg fun j _ => abs_nonneg _)
      hsum_int ((N : ℝ) * (ε / 2))
    have hint_eq : ∫ ω, (∑ j : Fin N, |g (ω j) - gM (ω j)|) ∂μN =
        (N : ℝ) * ∫ x, |g x - gM x| ∂ν := by
      rw [integral_finset_sum' _ fun j _ => hdiff_int j]
      have hterm : ∀ j : Fin N,
          ∫ ω, |g (ω j) - gM (ω j)| ∂μN = ∫ x, |g x - gM x| ∂ν := by
        intro j
        have hmp := measurePreserving_eval_pi (ν := ν) (N := N) j
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
          (hmp.map_eq.symm ▸ hdiff_base.aestronglyMeasurable)]
      simp [hterm]
    rw [hint_eq] at hmarkov
    have hreal : μN.real E1 ≤ δ / 2 := by
      have hden : 0 < (N : ℝ) * (ε / 2) := by positivity
      have hη2 : η ≤ δ * ε / 8 := min_le_right _ _
      have hmul : (N : ℝ) * (ε / 2) * μN.real E1 ≤ (N : ℝ) * (ε / 2) * (δ / 2) := by
        calc (N : ℝ) * (ε / 2) * μN.real E1 ≤ (N : ℝ) * ∫ x, |g x - gM x| ∂ν := hmarkov
          _ ≤ (N : ℝ) * (δ * ε / 8) := by nlinarith
          _ ≤ (N : ℝ) * (ε / 2) * (δ / 2) := by nlinarith
      exact le_of_mul_le_mul_left hmul hden
    rw [← ENNReal.ofReal_toReal (measure_ne_top μN E1)]
    exact ENNReal.ofReal_le_ofReal hreal
  -- Bound μN E2 via Chebyshev
  have hE2 : μN E2 ≤ ENNReal.ofReal (δ / 2) := by
    obtain ⟨C, hC⟩ := hh_bdd
    have hne : Nonempty α := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have h0 : ν Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr hne, measure_empty]
      simp at h0
    have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC (Classical.arbitrary α))
    have hsq_int : Integrable (fun ω : Fin N → α => (∑ j : Fin N, h (ω j)) ^ 2) μN := by
      refine (integrable_const (((N : ℝ) * C) ^ 2)).mono'
        (((Finset.measurable_sum _ fun j _ => hh_meas.comp (measurable_pi_apply j)).pow_const 2).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have habs : |∑ j : Fin N, h (ω j)| ≤ (N : ℝ) * C := by
        calc |∑ j : Fin N, h (ω j)| ≤ ∑ j : Fin N, |h (ω j)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin N, C := Finset.sum_le_sum fun j _ => hC (ω j)
          _ = (N : ℝ) * C := by simp
      nlinarith [abs_nonneg (∑ j : Fin N, h (ω j)), sq_abs (∑ j : Fin N, h (ω j))]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (μ := μN) (f := fun ω : Fin N → α => (∑ j : Fin N, h (ω j)) ^ 2)
      (Filter.Eventually.of_forall fun ω => sq_nonneg _)
      hsq_int (((N : ℝ) * (ε / 2)) ^ 2)
    rw [integral_sq_sum_pi_zero_mean hh_meas ⟨C, hC⟩ hh_mean] at hmarkov
    have hreal : μN.real E2 ≤ δ / 2 := by
      have hden : 0 < ((N : ℝ) * (ε / 2)) ^ 2 := by positivity
      have hNge : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hN)
      have h8v : 8 * v ≤ (N : ℝ) * (δ * ε ^ 2) := by
        have hlt : 8 * v / (δ * ε ^ 2) < (N : ℝ) := lt_of_lt_of_le hN₀ hNge
        rw [div_lt_iff₀ (by positivity : 0 < δ * ε ^ 2)] at hlt
        linarith
      have hmul : ((N : ℝ) * (ε / 2)) ^ 2 * μN.real E2 ≤ ((N : ℝ) * (ε / 2)) ^ 2 * (δ / 2) := by
        calc ((N : ℝ) * (ε / 2)) ^ 2 * μN.real E2 ≤ (N : ℝ) * v := hmarkov
          _ ≤ ((N : ℝ) * (ε / 2)) ^ 2 * (δ / 2) := by nlinarith
      exact le_of_mul_le_mul_left hmul hden
    rw [← ENNReal.ofReal_toReal (measure_ne_top μN E2)]
    exact ENNReal.ofReal_le_ofReal hreal
  calc μN {ω : Fin N → α | ∑ j : Fin N, g (ω j) ≤ (N : ℝ) * θ}
      ≤ μN (E1 ∪ E2) := measure_mono hsub
    _ ≤ μN E1 + μN E2 := measure_union_le E1 E2
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hE1 hE2
    _ = ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      ring_nf

end Wlln

/-! ### Part 2: Disjoint block slicing preserves `BcFeedbackCode.noise` -/

section Slicing

/-- Index embedding `(j, r) ↦ j * n + r` from `Fin N × Fin n` into `Fin ℓ`. -/
def blockIdx {ℓ n N : ℕ} (hNn : N * n ≤ ℓ) (j : Fin N) (r : Fin n) : Fin ℓ :=
  ⟨j.val * n + r.val, by
    have h1 : (j.val + 1) * n ≤ N * n := Nat.mul_le_mul_right n j.isLt
    have h2 : j.val * n + r.val < (j.val + 1) * n := by
      rw [Nat.add_mul, one_mul]; omega
    omega⟩

lemma blockIdx_injective {ℓ n N : ℕ} (hNn : N * n ≤ ℓ) :
    Function.Injective (fun p : Fin N × Fin n => blockIdx hNn p.1 p.2) := by
  rintro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ h
  simp only [blockIdx, Fin.mk.injEq] at h
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro hz; exact absurd r₁.isLt (by omega))
  have hj : j₁.val = j₂.val := by
    have hdiv := congrArg (· / n) h
    rw [mul_comm j₁.val n, mul_comm j₂.val n, Nat.mul_add_div hn, Nat.mul_add_div hn,
      Nat.div_eq_of_lt r₁.isLt, Nat.div_eq_of_lt r₂.isLt, add_zero, add_zero] at hdiv
    exact hdiv
  have hr : r₁.val = r₂.val := by rw [hj] at h; omega
  exact Prod.ext (Fin.ext hj) (Fin.ext hr)

/-- Slice `j` of a single-receiver vector `y : Fin ℓ → ℝ`. -/
def sliceVec {ℓ n N : ℕ} (hNn : N * n ≤ ℓ) (j : Fin N) (y : Fin ℓ → ℝ) : Fin n → ℝ :=
  fun r => y (blockIdx hNn j r)

/-- Slice `j` of a two-receiver block `y : BcBlock ℓ`. -/
def sliceBlock {ℓ n N : ℕ} (hNn : N * n ≤ ℓ) (j : Fin N) (y : BcBlock ℓ) : BcBlock n :=
  (sliceVec hNn j y.1, sliceVec hNn j y.2)

/-- All `N` disjoint slices of `y : BcBlock ℓ`. -/
def allSlices {ℓ n N : ℕ} (hNn : N * n ≤ ℓ) (y : BcBlock ℓ) : Fin N → BcBlock n :=
  fun j => sliceBlock hNn j y

lemma measurable_sliceVec {ℓ n N : ℕ} (hNn : N * n ≤ ℓ) (j : Fin N) :
    Measurable (sliceVec hNn j) :=
  measurable_pi_iff.mpr fun r => measurable_pi_apply (blockIdx hNn j r)

lemma measurable_sliceBlock {ℓ n N : ℕ} (hNn : N * n ≤ ℓ) (j : Fin N) :
    Measurable (sliceBlock hNn j) :=
  ((measurable_sliceVec hNn j).comp measurable_fst).prodMk
    ((measurable_sliceVec hNn j).comp measurable_snd)

lemma measurable_allSlices {ℓ n N : ℕ} (hNn : N * n ≤ ℓ) :
    Measurable (allSlices hNn) :=
  measurable_pi_iff.mpr fun j => measurable_sliceBlock hNn j

/-- Precomposition with an injective map between finite types preserves i.i.d. product measure. -/
lemma measurePreserving_pi_precomp {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : ι → κ} (hf : Function.Injective f) :
    MeasurePreserving (fun x : κ → α => fun i => x (f i))
      (Measure.pi (fun _ : κ => μ)) (Measure.pi (fun _ : ι => μ)) := by
  refine ⟨measurable_pi_iff.mpr fun i => measurable_pi_apply (f i), ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_pi_iff.mpr fun i => measurable_pi_apply (f i))
    (MeasurableSet.univ_pi hs)]
  classical
  let t : κ → Set α := fun k => if h : ∃ i, f i = k then s h.choose else Set.univ
  have hpre : (fun x : κ → α => fun i => x (f i)) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, t]
    constructor
    · intro hx k
      split_ifs with h
      · simpa [h.choose_spec] using hx h.choose
      · trivial
    · intro hx i
      have hi := hx (f i)
      have hex : ∃ i', f i' = f i := ⟨i, rfl⟩
      rw [dif_pos hex] at hi
      rwa [hf hex.choose_spec] at hi
  rw [hpre, Measure.pi_pi]
  have hprod : ∏ k : κ, μ (t k) = ∏ i : ι, μ (s i) := by
    have hsub : ∏ k : κ, μ (t k) = ∏ k ∈ Finset.univ.image f, μ (t k) := by
      symm
      refine Finset.prod_subset (Finset.subset_univ _) fun k _ hk => ?_
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hk
      simp [t, hk]
    rw [hsub, Finset.prod_image (fun a _ b _ h => hf h)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hex : ∃ i', f i' = f i := ⟨i, rfl⟩
    simp only [t, dif_pos hex]
    rw [hf hex.choose_spec]
  exact hprod

/-- Currying `(Fin N × Fin n → ℝ) → (Fin N → Fin n → ℝ)` preserves `Measure.pi`. -/
lemma measurePreserving_curry_pi (N n : ℕ) {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] :
    MeasurePreserving (fun x : Fin N × Fin n → α => fun j r => x (j, r))
      (Measure.pi (fun _ : Fin N × Fin n => μ))
      (Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin n => μ))) := by
  have hm : Measurable (fun x : Fin N × Fin n → α => fun j r => x (j, r)) :=
    measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun r => measurable_pi_apply (j, r)
  refine ⟨hm, ?_⟩
  -- Use MeasurableEquiv.curry symmetry: pushforward of `Measure.pi` under `uncurry` equals `Measure.pi`
  let e := MeasurableEquiv.curry (Fin N) (Fin n) α
  have hinv : MeasurePreserving e.symm
      (Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin n => μ)))
      (Measure.pi (fun _ : Fin N × Fin n => μ)) := by
    refine ⟨e.symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e.symm ⁻¹' Set.univ.pi s = Set.univ.pi (fun j => Set.univ.pi (fun r => s (j, r))) := by
      ext y; simp [e, Set.mem_pi, Prod.forall]
    rw [hpre, Measure.pi_pi]
    simp only [Measure.pi_pi]
    rw [Fintype.prod_prod_type]
  have hmap := congrArg (Measure.map e) hinv.map_eq
  rw [Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id] at hmap
  exact hmap.symm

/-- Single-receiver slicing preserves `awgnNoise`. -/
lemma measurePreserving_allSliceVec {ℓ n N : ℕ} (hNn : N * n ≤ ℓ) :
    MeasurePreserving (fun y : Fin ℓ → ℝ => fun j : Fin N => sliceVec hNn j y)
      (awgnNoise ℓ 1) (Measure.pi (fun _ : Fin N => awgnNoise n 1)) := by
  have h1 := measurePreserving_pi_precomp (μ := gaussianReal 0 1) (blockIdx_injective hNn)
  have h2 := measurePreserving_curry_pi N n (μ := gaussianReal 0 1)
  exact h2.comp h1

/-- Swapping product and pi: `(Fin N → α) × (Fin N → β) → (Fin N → α × β)` preserves product measures. -/
lemma measurePreserving_prod_pi {N : ℕ} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : (Fin N → α) × (Fin N → β) => fun j => (p.1 j, p.2 j))
      ((Measure.pi (fun _ : Fin N => μ)).prod (Measure.pi (fun _ : Fin N => ν)))
      (Measure.pi (fun _ : Fin N => μ.prod ν)) := by
  induction N with
  | zero =>
    refine ⟨measurable_pi_iff.mpr fun j => Fin.elim0 j, ?_⟩
    ext s _
    classical
    have huniv : ∀ (f : (Fin 0 → α) × (Fin 0 → β) → (Fin 0 → α × β)),
        f ⁻¹' s = if (fun j => Fin.elim0 j) ∈ s then Set.univ else ∅ := by
      intro f
      ext x
      simp only [Set.mem_preimage]
      split_ifs with h
      · simp only [Set.mem_univ, iff_true]
        convert h
      · simp only [Set.mem_empty_iff_false, iff_false]
        intro hx; apply h; convert hx
    rw [Measure.map_apply (measurable_pi_iff.mpr fun j => Fin.elim0 j) ‹_›, huniv]
    split_ifs with h
    · have hs : s = Set.univ := by
        ext x; simp only [Set.mem_univ, iff_true]; convert h
      rw [hs, measure_univ, measure_univ]
    · have hs : s = ∅ := by
        ext x; simp only [Set.mem_empty_iff_false, iff_false]
        intro hx; apply h; convert hx
      rw [hs, measure_empty, measure_empty]
  | succ N ih =>
    have h1 : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => α) 0)
        (Measure.pi (fun _ : Fin (N + 1) => μ))
        (μ.prod (Measure.pi (fun _ : Fin N => μ))) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => μ) 0
    have h2 : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => β) 0)
        (Measure.pi (fun _ : Fin (N + 1) => ν))
        (ν.prod (Measure.pi (fun _ : Fin N => ν))) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => ν) 0
    have h3 : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => α × β) 0).symm
        ((μ.prod ν).prod (Measure.pi (fun _ : Fin N => μ.prod ν)))
        (Measure.pi (fun _ : Fin (N + 1) => μ.prod ν)) :=
      (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => μ.prod ν) 0).symm
    have hswap : MeasurePreserving
        (fun q : (α × (Fin N → α)) × (β × (Fin N → β)) => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
        ((μ.prod (Measure.pi (fun _ : Fin N => μ))).prod (ν.prod (Measure.pi (fun _ : Fin N => ν))))
        ((μ.prod ν).prod ((Measure.pi (fun _ : Fin N => μ)).prod (Measure.pi (fun _ : Fin N => ν)))) := by
      have ha1 := MeasureTheory.measurePreserving_prodAssoc μ (Measure.pi (fun _ : Fin N => μ))
        (ν.prod (Measure.pi (fun _ : Fin N => ν)))
      have ha2 := (MeasureTheory.measurePreserving_prodAssoc (Measure.pi (fun _ : Fin N => μ)) ν
        (Measure.pi (fun _ : Fin N => ν))).symm
      have hs := (Measure.measurePreserving_swap (μ := Measure.pi (fun _ : Fin N => μ)) (ν := ν)).prod
        (MeasurePreserving.id (Measure.pi (fun _ : Fin N => ν)))
      have ha3 := MeasureTheory.measurePreserving_prodAssoc ν (Measure.pi (fun _ : Fin N => μ))
        (Measure.pi (fun _ : Fin N => ν))
      have hinner := (MeasurePreserving.id μ).prod (ha3.comp (hs.comp ha2))
      have ha4 := (MeasureTheory.measurePreserving_prodAssoc μ ν
        ((Measure.pi (fun _ : Fin N => μ)).prod (Measure.pi (fun _ : Fin N => ν)))).symm
      exact ha4.comp (hinner.comp ha1)
    have hmid : MeasurePreserving
        (Prod.map id (fun p : (Fin N → α) × (Fin N → β) => fun j => (p.1 j, p.2 j)))
        ((μ.prod ν).prod ((Measure.pi (fun _ : Fin N => μ)).prod (Measure.pi (fun _ : Fin N => ν))))
        ((μ.prod ν).prod (Measure.pi (fun _ : Fin N => μ.prod ν))) :=
      (MeasurePreserving.id (μ.prod ν)).prod ih
    have hcomp := h3.comp (hmid.comp (hswap.comp (h1.prod h2)))
    convert hcomp using 1
    funext ⟨x, y⟩ j
    refine Fin.cases ?_ ?_ j
    · simp [MeasurableEquiv.piFinSuccAbove, Fin.cons]
    · intro k; simp [MeasurableEquiv.piFinSuccAbove, Fin.cons]; exact ⟨rfl, rfl⟩

/-- **Main slicing lemma**: `allSlices` preserves `BcFeedbackCode.noise`. -/
lemma measurePreserving_allSlices {ℓ n N : ℕ} (hNn : N * n ≤ ℓ) :
    MeasurePreserving (allSlices hNn)
      (BcFeedbackCode.noise ℓ) (Measure.pi (fun _ : Fin N => BcFeedbackCode.noise n)) := by
  have h1 := (measurePreserving_allSliceVec hNn).prod (measurePreserving_allSliceVec hNn)
  have h2 := measurePreserving_prod_pi (N := N) (μ := awgnNoise n 1) (ν := awgnNoise n 1)
  exact h2.comp h1

/-- Each individual slice `j` preserves `BcFeedbackCode.noise`. -/
lemma measurePreserving_sliceBlock {ℓ n N : ℕ} (hNn : N * n ≤ ℓ) (j : Fin N) :
    MeasurePreserving (sliceBlock hNn j) (BcFeedbackCode.noise ℓ) (BcFeedbackCode.noise n) := by
  have := noise_isProb n
  exact (measurePreserving_eval_pi j).comp (measurePreserving_allSlices hNn)

end Slicing

end InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport

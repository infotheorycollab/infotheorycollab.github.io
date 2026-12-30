import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.RateBoundGlue
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Lemma 2 & Theorem 3(a): Universal Permutation-to-Product $W_2$ Coupling and Unconditional Orbit Barrier

This module formalizes Lemma 2 and Theorem 3(a) of
`paper/spherical-code-entropy-barriers/main.tex`:

- **Lemma 2 (`lemma_2_perm_w2_coupling` & `lemma_2_signed_perm_w2_coupling`):**
  For every `n ≥ 1` and every unit vector `a ∈ S^{n-1}`,
  `W_2²(P_a, Law(Z_a)) ≤ 4 √2 ‖a‖_∞`, and the identical bound holds for signed-permutation
  orbits `P̃_a` and symmetrized i.i.d. vectors `Z̃_a`.
- **Theorem 3(a) (`theorem_3a_unconditional_perm_orbit_barrier` &
  `theorem_3a_signed_perm_orbit_barrier`):**
  Uniform unconditional barrier `limsup_{n→∞} sup_{a ∈ S^{n-1}} (-n⁻¹ log p_s(P_a)) ≤ I(s)`
  (and identically for signed-permutation orbits `P̃_a`), proved by heavy/light index splitting
  and matching heavy coordinates directly.
-/

namespace InfoTheory.PaperProofs.SphericalCodeEntropyBarriers

open MeasureTheory MeasureTheory.Measure InformationTheory ProbabilityTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Finite Uniform Probability Measures and Orbit Laws -/

/-- Uniform probability measure on a finite nonempty type with discrete measurable space. -/
noncomputable def unifFinProb (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α] : Measure α :=
  ((Fintype.card α : ℝ≥0∞)⁻¹) • Measure.count

theorem isProbabilityMeasure_unifFinProb (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    IsProbabilityMeasure (unifFinProb α) := by
  refine ⟨?_⟩
  unfold unifFinProb
  rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  have hpos : (Fintype.card α : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have htop : (Fintype.card α : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  exact ENNReal.inv_mul_cancel hpos htop

theorem integral_unifFinProb {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (f : α → ℝ) :
    (∫ x, f x ∂(unifFinProb α)) = (Fintype.card α : ℝ)⁻¹ * ∑ x : α, f x := by
  have := isProbabilityMeasure_unifFinProb α
  rw [integral_fintype Integrable.of_finite]
  simp only [unifFinProb, measureReal_def, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.mul_sum]

theorem unifFinProb_map_apply {α β : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β]
    (f : α → β) {s : Set β} (hs : MeasurableSet s) [DecidablePred (fun x => f x ∈ s)] :
    ((unifFinProb α).map f) s =
      ((Fintype.card α : ℝ≥0∞)⁻¹) * ((Finset.univ.filter fun x => f x ∈ s).card : ℝ≥0∞) := by
  rw [Measure.map_apply (measurable_of_countable f) hs]
  unfold unifFinProb
  rw [smul_apply, smul_eq_mul, Measure.count_apply ((measurable_of_countable f) hs)]
  congr 1
  rw [show (f ⁻¹' s) = ↑(Finset.univ.filter fun x => f x ∈ s) by ext x; simp,
    Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]

/-- Uniform distribution `P_a` on the permutation orbit of `a ∈ Euc n`. -/
noncomputable def permOrbitLaw {n : ℕ} (a : Euc n) : Measure (Euc n) :=
  letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  (unifFinProb (Equiv.Perm (Fin n))).map (fun σ => WithLp.toLp 2 (fun i => a (σ i)))

/-- i.i.d. empirical-coordinate product law `Law(Z_a)` of `a ∈ Euc n` (`n ≥ 1`). -/
noncomputable def iidEmpLaw {n : ℕ} (hn : 0 < n) (a : Euc n) : Measure (Euc n) :=
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  letI : MeasurableSpace (Fin n) := ⊤
  (unifFinProb (Fin n → Fin n)).map (fun f => WithLp.toLp 2 (fun i => a (f i)))

/-- Signed-permutation orbit law `P̃_a` of `a ∈ Euc n`. -/
noncomputable def signedPermOrbitLaw {n : ℕ} (a : Euc n) : Measure (Euc n) :=
  letI : MeasurableSpace (Fin n → Bool) := ⊤
  letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  (unifFinProb ((Fin n → Bool) × Equiv.Perm (Fin n))).map
    (fun p => WithLp.toLp 2 (fun i => (if p.1 i then (1 : ℝ) else -1) * a (p.2 i)))

/-- Symmetrized i.i.d. empirical-coordinate law `Law(Z̃_a)` of `a ∈ Euc n` (`n ≥ 1`). -/
noncomputable def signedIidEmpLaw {n : ℕ} (hn : 0 < n) (a : Euc n) : Measure (Euc n) :=
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  letI : MeasurableSpace (Fin n → Bool) := ⊤
  letI : MeasurableSpace (Fin n) := ⊤
  (unifFinProb ((Fin n → Bool) × (Fin n → Fin n))).map
    (fun p => WithLp.toLp 2 (fun i => (if p.1 i then (1 : ℝ) else -1) * a (p.2 i)))

/-- Coordinate `ℓ_∞` norm `‖a‖_∞ = max_i |a_i|` for `a ∈ Euc n` (`n ≥ 1`). -/
def linfNorm {n : ℕ} (hn : 0 < n) (a : Euc n) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => |a i|)

theorem abs_le_linfNorm {n : ℕ} (hn : 0 < n) (a : Euc n) (i : Fin n) :
    |a i| ≤ linfNorm hn a :=
  Finset.le_sup' (fun j => |a j|) (Finset.mem_univ i)

theorem linfNorm_nonneg {n : ℕ} (hn : 0 < n) (a : Euc n) : 0 ≤ linfNorm hn a :=
  (abs_nonneg (a ⟨0, hn⟩)).trans (abs_le_linfNorm hn a ⟨0, hn⟩)

/-! ### 2. Signed-Square Map and Sorted Empirical-CDF $L^1$ Identity -/

/-- Strictly increasing signed-square map `ψ(u) = sign(u) u²`. -/
noncomputable def signedSq (u : ℝ) : ℝ :=
  if 0 ≤ u then u ^ 2 else -(u ^ 2)

theorem signedSq_mono : Monotone signedSq := by
  intro x y hxy
  unfold signedSq
  split_ifs with hx hy hy
  · exact pow_le_pow_left₀ hx hxy 2
  · exfalso; linarith
  · nlinarith [sq_nonneg x, sq_nonneg y]
  · push Not at hx hy
    have h1 : -y ≤ -x := by linarith
    have h2 := pow_le_pow_left₀ (by linarith : 0 ≤ -y) h1 2
    nlinarith

theorem sq_sub_le_two_abs_signedSq_sub (x y : ℝ) :
    (x - y) ^ 2 ≤ 2 * |signedSq x - signedSq y| := by
  unfold signedSq
  split_ifs with hx hy hy
  · have h1 : (x - y) ^ 2 ≤ |x ^ 2 - y ^ 2| := by
      have hfac : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
      rw [hfac, abs_mul]
      have hle : |x - y| ≤ |x + y| := by
        rw [abs_of_nonneg (by linarith : 0 ≤ x + y)]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      calc (x - y) ^ 2 = |x - y| * |x - y| := by rw [← sq, sq_abs]
        _ ≤ |x - y| * |x + y| := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    linarith [abs_nonneg (x ^ 2 - y ^ 2)]
  · rw [sub_neg_eq_add, abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (x + y)]
  · rw [show -(x ^ 2) - y ^ 2 = -(x ^ 2 + y ^ 2) by ring, abs_neg, abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (x + y)]
  · push Not at hx hy
    have h1 : (x - y) ^ 2 ≤ |y ^ 2 - x ^ 2| := by
      have hfac : y ^ 2 - x ^ 2 = (y - x) * (y + x) := by ring
      rw [hfac, abs_mul]
      have hle : |y - x| ≤ |y + x| := by
        rw [abs_of_nonpos (by linarith : y + x ≤ 0)]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      calc (x - y) ^ 2 = |y - x| * |y - x| := by rw [← sq, sq_abs]; ring
        _ ≤ |y - x| * |y + x| := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    rw [show -(x ^ 2) - -(y ^ 2) = y ^ 2 - x ^ 2 by ring]
    linarith [abs_nonneg (y ^ 2 - x ^ 2)]

theorem signedSq_mem_Icc {u M : ℝ} (h : |u| ≤ M) : signedSq u ∈ Set.Icc (-(M ^ 2)) (M ^ 2) := by
  have hsq : u ^ 2 ≤ M ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg u) h 2
    simpa [sq_abs] using this
  unfold signedSq
  split_ifs <;> constructor <;> linarith [sq_nonneg u, sq_nonneg M]

/-- For `x, y ∈ [-A, A]`, `|x - y| = ∫_{-A}^{A} |1_{x ≤ t} - 1_{y ≤ t}| dt`. -/
private theorem abs_sub_eq_intervalIntegral_ind {A x y : ℝ} (hA : 0 ≤ A)
    (hx : x ∈ Set.Icc (-A) A) (hy : y ∈ Set.Icc (-A) A) :
    |x - y| = ∫ t in (-A)..A, |(if x ≤ t then (1 : ℝ) else 0) - (if y ≤ t then 1 else 0)| := by
  wlog hxy : x ≤ y generalizing x y
  · push Not at hxy
    rw [abs_sub_comm, this hy hx hxy.le]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [abs_sub_comm]
  rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
  have hpt : ∀ t : ℝ, |(if x ≤ t then (1 : ℝ) else 0) - (if y ≤ t then 1 else 0)| =
      (Set.Ico x y).indicator (fun _ => (1 : ℝ)) t := by
    intro t
    by_cases h1 : x ≤ t
    · by_cases h2 : y ≤ t
      · have hnot : t ∉ Set.Ico x y := fun h => not_lt.mpr h2 h.2
        simp [h1, h2, Set.indicator_of_notMem hnot]
      · push Not at h2
        have hmem : t ∈ Set.Ico x y := ⟨h1, h2⟩
        simp [h1, not_le.mpr h2, Set.indicator_of_mem hmem]
    · have h2 : ¬ y ≤ t := fun h => h1 (hxy.trans h)
      have hnot : t ∉ Set.Ico x y := fun h => h1 h.1
      simp [h1, h2, Set.indicator_of_notMem hnot]
  simp_rw [hpt]
  rw [intervalIntegral.integral_of_le (by linarith : -A ≤ A)]
  have hsub : Set.Ico x y ⊆ Set.Ioc (-A) A ∪ { -A } := by
    intro t ht
    by_cases hta : t = -A
    · exact Or.inr hta
    · left
      exact ⟨lt_of_le_of_ne (hx.1.trans ht.1) (Ne.symm hta), ht.2.le.trans hy.2⟩
  have hae : (Set.Ico x y).indicator (fun _ => (1 : ℝ)) =ᵐ[volume.restrict (Set.Ioc (-A) A)]
      (Set.Ico x y ∩ Set.Ioc (-A) A).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    by_cases h : t ∈ Set.Ico x y
    · simp [Set.indicator, h, ht]
    · simp [Set.indicator, h]
  rw [integral_congr_ae hae, integral_indicator (measurableSet_Ico.inter measurableSet_Ioc),
    Measure.restrict_restrict (measurableSet_Ico.inter measurableSet_Ioc),
    Set.inter_assoc, Set.inter_self, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  have hset_ae : (Set.Ico x y ∩ Set.Ioc (-A) A : Set ℝ) =ᵐ[volume] Set.Ico x y := by
    have hdiff : (Set.Ico x y \ (Set.Ico x y ∩ Set.Ioc (-A) A)) ⊆ {-A} := by
      intro t ⟨ht1, ht2⟩
      simp only [Set.mem_singleton_iff]
      by_contra hne
      apply ht2
      exact ⟨ht1, lt_of_le_of_ne (hx.1.trans ht1.1) (Ne.symm hne), ht1.2.le.trans hy.2⟩
    have hnull : volume (Set.Ico x y \ (Set.Ico x y ∩ Set.Ioc (-A) A)) = 0 :=
      measure_mono_null hdiff volume_singleton
    have hnull2 : volume ((Set.Ico x y ∩ Set.Ioc (-A) A) \ Set.Ico x y) = 0 := by
      have : (Set.Ico x y ∩ Set.Ioc (-A) A) \ Set.Ico x y = ∅ := Set.diff_eq_empty.mpr Set.inter_subset_left
      rw [this, measure_empty]
    exact ae_eq_set.mpr ⟨hnull2, hnull⟩
  rw [measure_congr hset_ae, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)]

/-- Sorted $L^1$ empirical-CDF identity: for any two monotone sequences `b, w : Fin n → ℝ`
in `[-A, A]`, `∑ k, |b k - w k| = ∫_{-A}^{A} |#{k : b k ≤ t} - #{k : w k ≤ t}| dt`. -/
theorem sum_abs_sorted_eq_integral_cdf_diff {n : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (b w : Fin n → ℝ) (hb : Monotone b) (hw : Monotone w)
    (hb_mem : ∀ k, b k ∈ Set.Icc (-A) A) (hw_mem : ∀ k, w k ∈ Set.Icc (-A) A) :
    ∑ k : Fin n, |b k - w k| =
      ∫ t in (-A)..A, |((Finset.univ.filter fun k => b k ≤ t).card : ℝ) -
        ((Finset.univ.filter fun k => w k ≤ t).card : ℝ)| := by
  have hint : ∀ k : Fin n, IntervalIntegrable
      (fun t => |(if b k ≤ t then (1 : ℝ) else 0) - (if w k ≤ t then 1 else 0)|) volume (-A) A := by
    intro k
    have hmeas : Measurable (fun t : ℝ => |(if b k ≤ t then (1 : ℝ) else 0) - (if w k ≤ t then 1 else 0)|) :=
      continuous_abs.measurable.comp
        ((measurable_const.ite (measurableSet_Ici (a := b k)) measurable_const).sub
          (measurable_const.ite (measurableSet_Ici (a := w k)) measurable_const))
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (2 : ℝ)))
      hmeas.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    split_ifs <;> norm_num
  calc ∑ k : Fin n, |b k - w k|
      = ∑ k : Fin n, ∫ t in (-A)..A, |(if b k ≤ t then (1 : ℝ) else 0) - (if w k ≤ t then 1 else 0)| :=
        Finset.sum_congr rfl fun k _ => abs_sub_eq_intervalIntegral_ind hA (hb_mem k) (hw_mem k)
    _ = ∫ t in (-A)..A, ∑ k : Fin n, |(if b k ≤ t then (1 : ℝ) else 0) - (if w k ≤ t then 1 else 0)| :=
        (intervalIntegral.integral_finsetSum fun k _ => hint k).symm
    _ = ∫ t in (-A)..A, |((Finset.univ.filter fun k => b k ≤ t).card : ℝ) -
          ((Finset.univ.filter fun k => w k ≤ t).card : ℝ)| := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        have hsame_sign : (∀ k : Fin n, (if b k ≤ t then (1 : ℝ) else 0) - (if w k ≤ t then 1 else 0) ≥ 0) ∨
            (∀ k : Fin n, (if b k ≤ t then (1 : ℝ) else 0) - (if w k ≤ t then 1 else 0) ≤ 0) := by
          by_contra hboth
          push Not at hboth
          obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := hboth
          have h1 : ¬ b k₁ ≤ t ∧ w k₁ ≤ t := by
            by_cases hb1 : b k₁ ≤ t <;> by_cases hw1 : w k₁ ≤ t <;> simp [hb1, hw1] at hk₁ ⊢ <;> linarith
          have h2 : b k₂ ≤ t ∧ ¬ w k₂ ≤ t := by
            by_cases hb2 : b k₂ ≤ t <;> by_cases hw2 : w k₂ ≤ t <;> simp [hb2, hw2] at hk₂ ⊢ <;> linarith
          have hlt1 : k₂ < k₁ := by
            by_contra hge; push Not at hge
            exact h1.1 ((hb hge).trans h2.1)
          have hlt2 : k₁ < k₂ := by
            by_contra hge; push Not at hge
            exact h2.2 ((hw hge).trans h1.2)
          exact lt_asymm hlt1 hlt2
        have hsum_eq : ∑ k : Fin n, ((if b k ≤ t then (1 : ℝ) else 0) - (if w k ≤ t then 1 else 0)) =
            ((Finset.univ.filter fun k => b k ≤ t).card : ℝ) -
              ((Finset.univ.filter fun k => w k ≤ t).card : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
        rcases hsame_sign with hpos | hneg
        · rw [← hsum_eq, abs_of_nonneg (Finset.sum_nonneg fun k _ => hpos k)]
          exact Finset.sum_congr rfl fun k _ => abs_of_nonneg (hpos k)
        · rw [← hsum_eq, abs_of_nonpos (Finset.sum_nonpos fun k _ => hneg k), ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ => abs_of_nonpos (hneg k)

/-! ### 3. Binomial Variance Identity for i.i.d. Sampling from `Fin n` -/

/-- For any predicate `P` on `Fin n` with `c = #{k | P k}`, the variance of the empirical count
`#{i | P (f i)}` under uniform `f : Fin n → Fin n` equals `c * (1 - c / n)`. -/
theorem avg_sq_count_sub_eq_var {n : ℕ} (hn : 0 < n) (P : Fin n → Prop) [DecidablePred P] :
    let c : ℝ := ((Finset.univ.filter P).card : ℝ)
    ((Fintype.card (Fin n → Fin n) : ℝ)⁻¹) *
      ∑ f : Fin n → Fin n, (((Finset.univ.filter fun i => P (f i)).card : ℝ) - c) ^ 2 =
      c * (1 - c / (n : ℝ)) := by
  intro c
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let p : ℝ := c / (n : ℝ)
  let X : Fin n → (Fin n → Fin n) → ℝ := fun i f => if P (f i) then 1 else 0
  have hdev : ∀ f : Fin n → Fin n,
      (((Finset.univ.filter fun i => P (f i)).card : ℝ) - c) = ∑ i : Fin n, (X i f - p) := by
    intro f
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, show (n : ℝ) * p = c by dsimp [p]; exact mul_div_cancel₀ c hn'.ne']
    congr 1
    simp [X, Finset.sum_boole]
  simp_rw [hdev]
  have hexp : ∀ f : Fin n → Fin n,
      (∑ i : Fin n, (X i f - p)) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (X i f - p) * (X j f - p) := by
    intro f; rw [sq, Finset.sum_mul_sum]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∑ i : Fin n, ∑ f : Fin n → Fin n, ∑ j : Fin n, (X i f - p) * (X j f - p) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ f : Fin n → Fin n, (X i f - p) * (X j f - p) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  -- Evaluate each (i, j) term directly by factoring out coordinate j from (Fin n → Fin n)!
  have hmean_sum : ∑ k : Fin n, ((if P k then (1 : ℝ) else 0) - p) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, show (n : ℝ) * p = c by dsimp [p]; exact mul_div_cancel₀ c hn'.ne']
    simp [c]
  have hterm : ∀ i j : Fin n,
      ((Fintype.card (Fin n → Fin n) : ℝ)⁻¹) * ∑ f : Fin n → Fin n, (X i f - p) * (X j f - p) =
        if i = j then p * (1 - p) else 0 := by
    intro i j
    let eCoord : (Fin n → Fin n) ≃ Fin n × ({k : Fin n // k ≠ j} → Fin n) :=
      { toFun := fun f => (f j, fun k => f k.1)
        invFun := fun q k => if hk : k = j then q.1 else q.2 ⟨k, hk⟩
        left_inv := fun f => by ext k; by_cases hk : k = j <;> simp [hk]
        right_inv := fun q => by
          apply Prod.ext
          · simp
          · ext ⟨k, hk⟩; simp [hk] }
    have hcard_eq : (Fintype.card (Fin n → Fin n) : ℝ) =
        (n : ℝ) * (Fintype.card ({k : Fin n // k ≠ j} → Fin n) : ℝ) := by
      have hc := Fintype.card_congr eCoord
      rw [Fintype.card_prod, Fintype.card_fin] at hc
      exact_mod_cast hc
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hreidx : ∑ f : Fin n → Fin n, (X i f - p) * (X i f - p) =
          ∑ q : Fin n × ({k : Fin n // k ≠ i} → Fin n),
            ((if P q.1 then (1 : ℝ) else 0) - p) ^ 2 := by
        refine Fintype.sum_equiv eCoord _ _ fun f => ?_
        dsimp [eCoord, X]; ring
      rw [hreidx, Fintype.sum_prod_type]
      have hconst : ∀ x : Fin n,
          ∑ _y : {k : Fin n // k ≠ i} → Fin n, ((if P x then (1 : ℝ) else 0) - p) ^ 2 =
          (Fintype.card ({k : Fin n // k ≠ i} → Fin n) : ℝ) * ((if P x then (1 : ℝ) else 0) - p) ^ 2 :=
        fun x => by simp [Finset.sum_const, nsmul_eq_mul]
      simp_rw [hconst]
      rw [← Finset.mul_sum]
      have hsq_pt : ∀ k : Fin n, ((if P k then (1 : ℝ) else 0) - p) ^ 2 =
          (1 - 2 * p) * (if P k then (1 : ℝ) else 0) + p ^ 2 := by
        intro k; split_ifs <;> ring
      simp_rw [hsq_pt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hnp : (n : ℝ) * p = c := by dsimp [p]; exact mul_div_cancel₀ c hn'.ne'
      have hrest_pos : (0 : ℝ) < (Fintype.card ({k : Fin n // k ≠ i} → Fin n) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      rw [hcard_eq, mul_inv]
      have hcancel : (n : ℝ)⁻¹ * (Fintype.card ({k : Fin n // k ≠ i} → Fin n) : ℝ)⁻¹ *
          ((Fintype.card ({k : Fin n // k ≠ i} → Fin n) : ℝ) * ((1 - 2 * p) * c + (n : ℝ) * p ^ 2)) =
          (n : ℝ)⁻¹ * ((1 - 2 * p) * c + (n : ℝ) * p ^ 2) := by
        field_simp [hrest_pos.ne']
      rw [hcancel, ← hnp]; field_simp [hn'.ne']; ring
    · rw [if_neg hij]
      have hreidx : ∑ f : Fin n → Fin n, (X i f - p) * (X j f - p) =
          ∑ q : Fin n × ({k : Fin n // k ≠ j} → Fin n),
            ((if P (q.2 ⟨i, hij⟩) then (1 : ℝ) else 0) - p) * ((if P q.1 then (1 : ℝ) else 0) - p) := by
        refine Fintype.sum_equiv eCoord _ _ fun f => ?_
        simp [eCoord, X]
      rw [hreidx, Fintype.sum_prod_type_right]
      have hinner0 : ∀ g : {k : Fin n // k ≠ j} → Fin n,
          ∑ a : Fin n, ((if P (g ⟨i, hij⟩) then (1 : ℝ) else 0) - p) * ((if P a then (1 : ℝ) else 0) - p) = 0 := by
        intro g
        rw [← Finset.mul_sum, hmean_sum, mul_zero]
      simp [hinner0]
  have hsum_inner : ∀ i : Fin n,
      ((Fintype.card (Fin n → Fin n) : ℝ)⁻¹) *
        ∑ j : Fin n, ∑ f : Fin n → Fin n, (X i f - p) * (X j f - p) = p * (1 - p) := by
    intro i
    rw [Finset.mul_sum]
    simp_rw [hterm i]
    simp
  simp_rw [hsum_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp [p]; field_simp [hn'.ne']

/-! ### 4. Lemma 2: Universal Permutation-to-Product $W_2$ Coupling -/

/-- Elementary improper integral `∫_0^{M²} (√t)⁻¹ dt = 2 M` for `M ≥ 0`. -/
private theorem integral_inv_sqrt_Ioc {M : ℝ} (hM : 0 ≤ M) :
    (∫ t in Set.Ioc (0 : ℝ) (M ^ 2), (Real.sqrt t)⁻¹) = 2 * M := by
  rw [← intervalIntegral.integral_of_le (sq_nonneg M)]
  have hcongr : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) (M ^ 2) → (Real.sqrt t)⁻¹ = t ^ (-(1 / 2 : ℝ)) := by
    filter_upwards with t ht
    rw [Set.uIoc_of_le (sq_nonneg M)] at ht
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.1.le]
  rw [intervalIntegral.integral_congr_ae hcongr,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
  have hpow : (M ^ 2) ^ (-(1 / 2 : ℝ) + 1) = M := by
    rw [show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq hM]
  have hzero : (0 : ℝ) ^ (-(1 / 2 : ℝ) + 1) = 0 := by
    rw [show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num, Real.zero_rpow (by norm_num)]
  rw [hpow, hzero]; ring

/-- **Lemma 2 (Universal Permutation-to-Product $W_2$ Coupling — Unsigned):**
For every `n ≥ 1` and every unit vector `a ∈ S^{n-1}`,
`W_2²(P_a, Law(Z_a)) ≤ 4 √2 ‖a‖_∞`. -/
theorem lemma_2_perm_w2_coupling {n : ℕ} (hn : 0 < n) (a : Euc n) (ha : ‖a‖ = 1) :
    HasW2SqLe (permOrbitLaw a) (iidEmpLaw hn a) (4 * Real.sqrt 2 * linfNorm hn a) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  letI : MeasurableSpace (Fin n) := ⊤
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set M : ℝ := linfNorm hn a
  have hM0 : 0 ≤ M := linfNorm_nonneg hn a
  let τa : Equiv.Perm (Fin n) := Tuple.sort (fun i => a i)
  let aSorted : Fin n → ℝ := fun k => a (τa k)
  have haSorted_mono : Monotone aSorted := Tuple.monotone_sort (fun i => a i)
  let τf : (Fin n → Fin n) → Equiv.Perm (Fin n) := fun f => Tuple.sort (fun i => a (f i))
  let Xfn : Equiv.Perm (Fin n) → Euc n := fun σ => WithLp.toLp 2 (fun i => a (τa (σ i)))
  let Zfn : Equiv.Perm (Fin n) × (Fin n → Fin n) → Euc n :=
    fun p => WithLp.toLp 2 (fun i => a (p.2 (τf p.2 (p.1 i))))
  let μΩ : Measure (Equiv.Perm (Fin n) × (Fin n → Fin n)) :=
    unifFinProb (Equiv.Perm (Fin n) × (Fin n → Fin n))
  haveI : IsProbabilityMeasure μΩ := isProbabilityMeasure_unifFinProb _
  let φ : Equiv.Perm (Fin n) × (Fin n → Fin n) → Euc n × Euc n := fun p => (Xfn p.1, Zfn p)
  have hφm : Measurable φ := measurable_of_countable _
  let γ : Measure (Euc n × Euc n) := μΩ.map φ
  have : IsProbabilityMeasure γ := ⟨by rw [Measure.map_apply hφm MeasurableSet.univ]; exact measure_univ⟩
  -- Marginals of γ
  have hfst : γ.map Prod.fst = permOrbitLaw a := by
    dsimp [γ, permOrbitLaw]
    rw [Measure.map_map measurable_fst hφm]
    ext s hs
    classical
    rw [unifFinProb_map_apply _ hs, unifFinProb_map_apply _ hs]
    have hcard_prod : (Fintype.card (Equiv.Perm (Fin n) × (Fin n → Fin n)) : ℝ≥0∞) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) * (Fintype.card (Fin n → Fin n) : ℝ≥0∞) := by
      rw [Fintype.card_prod, Nat.cast_mul]
    rw [hcard_prod, ENNReal.mul_inv (Or.inl (by exact_mod_cast Fintype.card_pos.ne'))
      (Or.inl (ENNReal.natCast_ne_top _))]
    have hcard_eq : (Finset.univ.filter fun p : Equiv.Perm (Fin n) × (Fin n → Fin n) => (Prod.fst ∘ φ) p ∈ s).card =
        Fintype.card (Fin n → Fin n) *
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => WithLp.toLp 2 (fun i => a (σ i)) ∈ s).card := by
      have h1 : (Finset.univ.filter fun p : Equiv.Perm (Fin n) × (Fin n → Fin n) => (Prod.fst ∘ φ) p ∈ s).card =
          ∑ σ : Equiv.Perm (Fin n), ∑ _f : Fin n → Fin n, if Xfn σ ∈ s then (1 : ℕ) else 0 := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        rfl
      rw [h1]
      simp_rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum]
      congr 1
      rw [Finset.card_filter]
      refine Fintype.sum_equiv (Equiv.mulLeft τa) _ _ fun σ => ?_
      simp only [Xfn, Equiv.Perm.mul_apply]
      by_cases h : (WithLp.toLp 2 fun i => a (τa (σ i))) ∈ s <;> simp [h]
    rw [hcard_eq, Nat.cast_mul]
    have hpos : (Fintype.card (Fin n → Fin n) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    have htop : (Fintype.card (Fin n → Fin n) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [mul_assoc, ← mul_assoc _ (Fintype.card (Fin n → Fin n) : ℝ≥0∞),
      ENNReal.inv_mul_cancel hpos htop, one_mul]
  have hsnd : γ.map Prod.snd = iidEmpLaw hn a := by
    dsimp [γ, iidEmpLaw]
    rw [Measure.map_map measurable_snd hφm]
    ext s hs
    classical
    rw [unifFinProb_map_apply _ hs, unifFinProb_map_apply _ hs]
    have hcard_prod : (Fintype.card (Equiv.Perm (Fin n) × (Fin n → Fin n)) : ℝ≥0∞) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) * (Fintype.card (Fin n → Fin n) : ℝ≥0∞) := by
      rw [Fintype.card_prod, Nat.cast_mul]
    rw [hcard_prod, ENNReal.mul_inv (Or.inl (by exact_mod_cast Fintype.card_pos.ne'))
      (Or.inl (ENNReal.natCast_ne_top _))]
    have hcard_eq : (Finset.univ.filter fun p : Equiv.Perm (Fin n) × (Fin n → Fin n) => (Prod.snd ∘ φ) p ∈ s).card =
        Fintype.card (Equiv.Perm (Fin n)) *
          (Finset.univ.filter fun f : Fin n → Fin n => WithLp.toLp 2 (fun i => a (f i)) ∈ s).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      have h1 : ∀ f : Fin n → Fin n,
          ∑ σ : Equiv.Perm (Fin n), (if Zfn (σ, f) ∈ s then (1 : ℕ) else 0) =
          ∑ σ : Equiv.Perm (Fin n), (if WithLp.toLp 2 (fun i => a ((f ∘ σ) i)) ∈ s then (1 : ℕ) else 0) := by
        intro f
        refine Fintype.sum_equiv (Equiv.mulLeft (τf f)) _ _ fun σ => ?_
        simp only [Zfn, Function.comp_def, Equiv.Perm.mul_apply]
        by_cases h : (WithLp.toLp 2 fun i => a (f (τf f (σ i)))) ∈ s <;> simp [h]
      change ∑ f : Fin n → Fin n, ∑ σ : Equiv.Perm (Fin n), (if Zfn (σ, f) ∈ s then (1 : ℕ) else 0) = _
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : ∀ σ : Equiv.Perm (Fin n),
          ∑ f : Fin n → Fin n, (if WithLp.toLp 2 (fun i => a ((f ∘ σ) i)) ∈ s then (1 : ℕ) else 0) =
          ∑ f : Fin n → Fin n, (if WithLp.toLp 2 (fun i => a (f i)) ∈ s then (1 : ℕ) else 0) := by
        intro σ
        let eσ : (Fin n → Fin n) ≃ (Fin n → Fin n) :=
          { toFun := fun f => f ∘ σ
            invFun := fun f => f ∘ σ.symm
            left_inv := fun f => by ext i; simp
            right_inv := fun f => by ext i; simp }
        exact Fintype.sum_equiv eσ _ _ fun _ => rfl
      simp_rw [h2, Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.card_filter]
    rw [hcard_eq, Nat.cast_mul]
    have hpos : (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    have htop : (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [mul_comm ((Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹), mul_assoc,
      ← mul_assoc _ (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞),
      ENNReal.inv_mul_cancel hpos htop, one_mul]
  -- Distance bound: E‖X - Z‖² ≤ 4 √2 M
  have hInt_γ : Integrable (fun w : Euc n × Euc n => ‖w.1 - w.2‖ ^ 2) γ :=
    (integrable_map_measure (by fun_prop : Continuous (fun w : Euc n × Euc n => ‖w.1 - w.2‖ ^ 2)).aestronglyMeasurable
      hφm.aemeasurable).mpr Integrable.of_finite
  have hLe : (∫ w : Euc n × Euc n, ‖w.1 - w.2‖ ^ 2 ∂γ) ≤ 4 * Real.sqrt 2 * M := by
    dsimp [γ]
    rw [integral_map hφm.aemeasurable
      (by fun_prop : Continuous (fun w : Euc n × Euc n => ‖w.1 - w.2‖ ^ 2)).aestronglyMeasurable,
      integral_unifFinProb]
    -- Pointwise ‖X(σ) - Z(σ, f)‖² = ∑ k, (aSorted k - a(f(τf f k)))² (independent of σ!)
    have hdist_eq : ∀ (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin n),
        ‖Xfn σ - Zfn (σ, f)‖ ^ 2 = ∑ k : Fin n, (aSorted k - a (f (τf f k))) ^ 2 := by
      intro σ f
      rw [EuclideanSpace.norm_sq_eq]
      have hsub : ∀ i : Fin n, ‖(Xfn σ - Zfn (σ, f)) i‖ ^ 2 = (aSorted (σ i) - a (f (τf f (σ i)))) ^ 2 := by
        intro i
        rw [Real.norm_eq_abs, sq_abs]
        rfl
      simp_rw [hsub]
      exact Fintype.sum_equiv σ _ _ fun _ => rfl
    dsimp [φ]
    rw [Fintype.sum_prod_type]
    have hsum_σ : ∀ σ : Equiv.Perm (Fin n),
        ∑ f : Fin n → Fin n, ‖Xfn σ - Zfn (σ, f)‖ ^ 2 =
        ∑ f : Fin n → Fin n, ∑ k : Fin n, (aSorted k - a (f (τf f k))) ^ 2 :=
      fun σ => Finset.sum_congr rfl fun f _ => hdist_eq σ f
    simp_rw [hsum_σ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_prod, Nat.cast_mul, mul_inv]
    have hcard_perm_ne : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_pos.ne'
    have hcancel : (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ *
        ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ f : Fin n → Fin n, ∑ k : Fin n, (aSorted k - a (f (τf f k))) ^ 2) =
        (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ f : Fin n → Fin n, ∑ k : Fin n, (aSorted k - a (f (τf f k))) ^ 2 := by
      field_simp [hcard_perm_ne]
    rw [hcancel]
    -- Step 1: apply signedSq bound + sorted L¹ identity
    let b : Fin n → ℝ := fun k => signedSq (aSorted k)
    let w : (Fin n → Fin n) → Fin n → ℝ := fun f k => signedSq (a (f (τf f k)))
    have hb_mono : Monotone b := signedSq_mono.comp haSorted_mono
    have hw_mono : ∀ f, Monotone (w f) := fun f => signedSq_mono.comp (Tuple.monotone_sort (fun i => a (f i)))
    have hstep1 : ∀ f : Fin n → Fin n,
        ∑ k : Fin n, (aSorted k - a (f (τf f k))) ^ 2 ≤
        2 * ∫ t in (-(M ^ 2))..(M ^ 2),
          |((Finset.univ.filter fun k => signedSq (a k) ≤ t).card : ℝ) -
            ((Finset.univ.filter fun i => signedSq (a (f i)) ≤ t).card : ℝ)| := by
      intro f
      have h1 : ∑ k : Fin n, (aSorted k - a (f (τf f k))) ^ 2 ≤
          2 * ∑ k : Fin n, |b k - w f k| := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ => sq_sub_le_two_abs_signedSq_sub _ _
      have h2 := sum_abs_sorted_eq_integral_cdf_diff (sq_nonneg M) b (w f) hb_mono (hw_mono f)
        (fun k => signedSq_mem_Icc (abs_le_linfNorm hn a (τa k)))
        (fun k => signedSq_mem_Icc (abs_le_linfNorm hn a (f (τf f k))))
      have hcard_b : ∀ t : ℝ, (Finset.univ.filter fun k => b k ≤ t).card =
          (Finset.univ.filter fun k => signedSq (a k) ≤ t).card := fun t =>
        Finset.card_bij (fun k _ => τa k)
          (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ _ _ h => τa.injective h)
          (fun k hk => ⟨τa.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [b, aSorted] using (Finset.mem_filter.mp hk).2⟩, by simp⟩)
      have hcard_w : ∀ t : ℝ, (Finset.univ.filter fun k => w f k ≤ t).card =
          (Finset.univ.filter fun i => signedSq (a (f i)) ≤ t).card := fun t =>
        Finset.card_bij (fun k _ => τf f k)
          (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ _ _ h => (τf f).injective h)
          (fun i hi => ⟨(τf f).symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [w] using (Finset.mem_filter.mp hi).2⟩, by simp⟩)
      simp_rw [hcard_b, hcard_w] at h2
      linarith
    -- Swap finite average over f with integral over t ∈ [-M², M²]
    let g : (Fin n → Fin n) → ℝ → ℝ := fun f t =>
      |((Finset.univ.filter fun k => signedSq (a k) ≤ t).card : ℝ) -
        ((Finset.univ.filter fun i => signedSq (a (f i)) ≤ t).card : ℝ)|
    have hg_int : ∀ f : Fin n → Fin n, IntervalIntegrable (g f) volume (-(M ^ 2)) (M ^ 2) := by
      intro f
      have hmeas : Measurable (g f) := by
        have h1 : Measurable (fun t : ℝ => ((Finset.univ.filter fun k => signedSq (a k) ≤ t).card : ℝ)) := by
          have : (fun t : ℝ => ((Finset.univ.filter fun k => signedSq (a k) ≤ t).card : ℝ)) =
              fun t => ∑ k : Fin n, if signedSq (a k) ≤ t then (1 : ℝ) else 0 := by
            ext t; simp [Finset.sum_boole]
          rw [this]
          exact Finset.measurable_sum _ fun k _ => measurable_const.ite measurableSet_Ici measurable_const
        have h2 : Measurable (fun t : ℝ => ((Finset.univ.filter fun i => signedSq (a (f i)) ≤ t).card : ℝ)) := by
          have : (fun t : ℝ => ((Finset.univ.filter fun i => signedSq (a (f i)) ≤ t).card : ℝ)) =
              fun t => ∑ i : Fin n, if signedSq (a (f i)) ≤ t then (1 : ℝ) else 0 := by
            ext t; simp [Finset.sum_boole]
          rw [this]
          exact Finset.measurable_sum _ fun i _ => measurable_const.ite measurableSet_Ici measurable_const
        exact continuous_abs.measurable.comp (h1.sub h2)
      refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (2 * (n : ℝ))))
        hmeas.aestronglyMeasurable ?_
      filter_upwards with t
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      have hc1 : ((Finset.univ.filter fun k => signedSq (a k) ≤ t).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      have hc2 : ((Finset.univ.filter fun i => signedSq (a (f i)) ≤ t).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]; linarith)
    have havg_le : (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ *
        ∑ f : Fin n → Fin n, ∑ k : Fin n, (aSorted k - a (f (τf f k))) ^ 2 ≤
        2 * ∫ t in (-(M ^ 2))..(M ^ 2),
          ((Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ f : Fin n → Fin n, g f t) := by
      have h1 : ∑ f : Fin n → Fin n, ∑ k : Fin n, (aSorted k - a (f (τf f k))) ^ 2 ≤
          2 * ∫ t in (-(M ^ 2))..(M ^ 2), ∑ f : Fin n → Fin n, g f t := by
        calc ∑ f : Fin n → Fin n, ∑ k : Fin n, (aSorted k - a (f (τf f k))) ^ 2
            ≤ ∑ f : Fin n → Fin n, (2 * ∫ t in (-(M ^ 2))..(M ^ 2), g f t) :=
              Finset.sum_le_sum fun f _ => hstep1 f
          _ = 2 * ∑ f : Fin n → Fin n, ∫ t in (-(M ^ 2))..(M ^ 2), g f t := (Finset.mul_sum _ _ _).symm
          _ = 2 * ∫ t in (-(M ^ 2))..(M ^ 2), ∑ f : Fin n → Fin n, g f t := by
              rw [intervalIntegral.integral_finsetSum fun f _ => hg_int f]
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (Fintype.card (Fin n → Fin n) : ℝ)⁻¹)
      rw [← mul_assoc, mul_comm ((Fintype.card (Fin n → Fin n) : ℝ)⁻¹) 2, mul_assoc,
        ← intervalIntegral.integral_const_mul] at hmul
      exact hmul
    -- Pointwise Cauchy-Schwarz + Binomial variance + Markov bound
    set Spos : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin n => 0 < a k), (a k) ^ 2
    set Sneg : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin n => a k < 0), (a k) ^ 2
    have hSpos0 : 0 ≤ Spos := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hSneg0 : 0 ≤ Sneg := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hSsum : Spos + Sneg = 1 := by
      have hnorm : ∑ k : Fin n, (a k) ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq a
        simp only [ha, one_pow, Real.norm_eq_abs, sq_abs] at this
        exact this.symm
      rw [← hnorm]
      dsimp [Spos, Sneg]
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases lt_trichotomy (a k) 0 with hlt | heq | hgt
      · simp [hlt, not_lt.mpr hlt.le]
      · simp [heq]
      · simp [hgt, not_lt.mpr hgt.le]
    have hcs_avg : ∀ t : ℝ,
        (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ f : Fin n → Fin n, g f t ≤
        Real.sqrt (((Finset.univ.filter fun k => signedSq (a k) ≤ t).card : ℝ) *
          (1 - ((Finset.univ.filter fun k => signedSq (a k) ≤ t).card : ℝ) / (n : ℝ))) := by
      intro t
      have hvar := avg_sq_count_sub_eq_var hn (fun k => signedSq (a k) ≤ t)
      have hsq : ((Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ f : Fin n → Fin n, g f t) ^ 2 ≤
          (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ f : Fin n → Fin n, (g f t) ^ 2 := by
        set N : ℝ := (Fintype.card (Fin n → Fin n) : ℝ)
        have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
        have h0 : 0 ≤ ∑ f : Fin n → Fin n, ∑ f' : Fin n → Fin n, (g f t - g f' t) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hexp : ∑ f : Fin n → Fin n, ∑ f' : Fin n → Fin n, (g f t - g f' t) ^ 2 =
            2 * (N * ∑ f, (g f t) ^ 2 - (∑ f, g f t) ^ 2) := by
          have h1 : ∀ f, ∑ f', (g f t - g f' t) ^ 2 =
              N * (g f t) ^ 2 - 2 * g f t * (∑ f', g f' t) + ∑ f', (g f' t) ^ 2 := fun f => by
            simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
            ring
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← Finset.mul_sum]; ring
        have hle : (∑ f, g f t) ^ 2 ≤ N * ∑ f, (g f t) ^ 2 := by linarith
        rw [mul_pow, inv_pow]
        have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ (N ^ 2)⁻¹ by positivity)
        have hrhs : (N ^ 2)⁻¹ * (N * ∑ f, (g f t) ^ 2) = N⁻¹ * ∑ f, (g f t) ^ 2 := by
          field_simp [hN.ne']
        linarith
      have hgeq : ∑ f : Fin n → Fin n, (g f t) ^ 2 =
          ∑ f : Fin n → Fin n, (((Finset.univ.filter fun i => signedSq (a (f i)) ≤ t).card : ℝ) -
            ((Finset.univ.filter fun k => signedSq (a k) ≤ t).card : ℝ)) ^ 2 := by
        refine Finset.sum_congr rfl fun f _ => ?_
        dsimp [g]; rw [sq_abs]; ring
      rw [hgeq, hvar] at hsq
      have hlhs0 : 0 ≤ (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ f : Fin n → Fin n, g f t := by
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      exact Real.le_sqrt_of_sq_le hsq
    -- Split integral at 0: ∫_{-M²}^{M²} = ∫_{-M²}^0 + ∫_0^{M²}
    have hInt_avg : IntervalIntegrable (fun t => (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ f : Fin n → Fin n, g f t)
        volume (-(M ^ 2)) (M ^ 2) := by
      have hsum : IntervalIntegrable (fun t => ∑ f : Fin n → Fin n, g f t) volume (-(M ^ 2)) (M ^ 2) := by
        convert IntervalIntegrable.sum (Finset.univ : Finset (Fin n → Fin n)) (fun f _ => hg_int f) using 1
        ext t; simp
      exact hsum.const_mul _
    have hInt_pos : IntervalIntegrable (fun t => (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ f : Fin n → Fin n, g f t)
        volume 0 (M ^ 2) :=
      hInt_avg.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [sq_nonneg M], sq_nonneg M⟩))
        (Set.right_mem_uIcc))
    have hInt_neg : IntervalIntegrable (fun t => (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ f : Fin n → Fin n, g f t)
        volume (-(M ^ 2)) 0 :=
      hInt_avg.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [sq_nonneg M], sq_nonneg M⟩)))
    have hsplit : (∫ t in (-(M ^ 2))..(M ^ 2), (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ f, g f t) =
        (∫ t in (-(M ^ 2))..0, (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ f, g f t) +
        (∫ t in 0..(M ^ 2), (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ f, g f t) :=
      (intervalIntegral.integral_add_adjacent_intervals hInt_neg hInt_pos).symm
    -- Upper bound on [0, M²]
    have hPos_bound : (∫ t in (0 : ℝ)..(M ^ 2), (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ f, g f t) ≤
        2 * M * Real.sqrt Spos := by
      have hdom_int : IntervalIntegrable (fun t : ℝ => Real.sqrt Spos * (Real.sqrt t)⁻¹) volume 0 (M ^ 2) := by
        have h1 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 (M ^ 2) :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        have h2 : IntervalIntegrable (fun t : ℝ => (Real.sqrt t)⁻¹) volume 0 (M ^ 2) := by
          refine h1.congr_ae ?_
          change ∀ᵐ t ∂volume.restrict (Set.uIoc 0 (M ^ 2)), t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹
          rw [ae_restrict_iff' measurableSet_uIoc]
          filter_upwards with t ht
          rw [Set.uIoc_of_le (sq_nonneg M)] at ht
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.1.le]
        exact h2.const_mul (Real.sqrt Spos)
      have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
        rw [ae_iff]; simp only [not_not]; exact volume_singleton
      have hle := intervalIntegral.integral_mono_ae_restrict (sq_nonneg M) hInt_pos hdom_int (by
        change ∀ᵐ t ∂volume.restrict (Set.Icc 0 (M ^ 2)), _ ≤ _
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hne0] with t ht0ne ⟨htge, _⟩
        have ht0 : 0 < t := lt_of_le_of_ne htge (Ne.symm ht0ne)
        refine (hcs_avg t).trans ?_
        set c : ℝ := ((Finset.univ.filter fun k => signedSq (a k) ≤ t).card : ℝ)
        have hc0 : 0 ≤ c := Nat.cast_nonneg _
        have hcn : c ≤ (n : ℝ) := by
          dsimp [c]; exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        have hmarkov : (n : ℝ) - c ≤ Spos / t := by
          have hcomp : (Finset.univ.filter fun k : Fin n => ¬ signedSq (a k) ≤ t).card +
              (Finset.univ.filter fun k : Fin n => signedSq (a k) ≤ t).card = n := by
            have := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin n))) (p := fun k => signedSq (a k) ≤ t)
            simpa [add_comm] using this
          have hsub : (Finset.univ.filter fun k : Fin n => ¬ signedSq (a k) ≤ t) ⊆
              Finset.univ.filter (fun k : Fin n => 0 < a k) := by
            intro k hk
            have hgt : t < signedSq (a k) := not_le.mp (Finset.mem_filter.mp hk).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_contra hle0; push Not at hle0
            unfold signedSq at hgt
            split_ifs at hgt with hge0
            · have : a k = 0 := le_antisymm hle0 hge0; simp [this] at hgt; linarith
            · nlinarith [sq_nonneg (a k)]
          have hsum_t : ((Finset.univ.filter fun k : Fin n => ¬ signedSq (a k) ≤ t).card : ℝ) * t ≤ Spos := by
            calc ((Finset.univ.filter fun k : Fin n => ¬ signedSq (a k) ≤ t).card : ℝ) * t
                = ∑ _k ∈ Finset.univ.filter (fun k : Fin n => ¬ signedSq (a k) ≤ t), t := by simp
              _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ signedSq (a k) ≤ t), (a k) ^ 2 := by
                  refine Finset.sum_le_sum fun k hk => ?_
                  have hgt : t < signedSq (a k) := not_le.mp (Finset.mem_filter.mp hk).2
                  have hpos : 0 < a k := (Finset.mem_filter.mp (hsub hk)).2
                  unfold signedSq at hgt; simp [hpos.le] at hgt; linarith
              _ ≤ Spos := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
          have hnc : (n : ℝ) - c = ((Finset.univ.filter fun k : Fin n => ¬ signedSq (a k) ≤ t).card : ℝ) := by
            have hcast : ((Finset.univ.filter fun k : Fin n => ¬ signedSq (a k) ≤ t).card : ℝ) + c = (n : ℝ) := by
              dsimp [c]; exact_mod_cast hcomp
            linarith
          rw [hnc, le_div_iff₀ ht0]; exact hsum_t
        have hvar_le : c * (1 - c / (n : ℝ)) ≤ Spos / t := by
          have hcn1 : c / (n : ℝ) ≤ 1 := (div_le_one hn').mpr hcn
          have heq : c * (1 - c / (n : ℝ)) = (c / (n : ℝ)) * ((n : ℝ) - c) := by field_simp [hn'.ne']
          rw [heq]
          exact (mul_le_of_le_one_left (by linarith) hcn1).trans hmarkov
        calc Real.sqrt (c * (1 - c / (n : ℝ)))
            ≤ Real.sqrt (Spos / t) := Real.sqrt_le_sqrt hvar_le
          _ = Real.sqrt Spos * (Real.sqrt t)⁻¹ := by rw [Real.sqrt_div hSpos0, div_eq_mul_inv])
      have hval : (∫ t in (0 : ℝ)..(M ^ 2), Real.sqrt Spos * (Real.sqrt t)⁻¹) = 2 * M * Real.sqrt Spos := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (sq_nonneg M),
          integral_inv_sqrt_Ioc hM0]
        ring
      linarith
    -- Upper bound on [-M², 0]
    have hNeg_bound : (∫ t in (-(M ^ 2))..(0 : ℝ), (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ f, g f t) ≤
        2 * M * Real.sqrt Sneg := by
      have hdom_int : IntervalIntegrable (fun t : ℝ => Real.sqrt Sneg * (Real.sqrt (-t))⁻¹) volume (-(M ^ 2)) 0 := by
        have h1 : IntervalIntegrable (fun u : ℝ => (Real.sqrt u)⁻¹) volume 0 (M ^ 2) := by
          have h0 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume 0 (M ^ 2) :=
            intervalIntegral.intervalIntegrable_rpow' (by norm_num)
          refine h0.congr_ae ?_
          change ∀ᵐ u ∂volume.restrict (Set.uIoc 0 (M ^ 2)), u ^ (-(1 / 2 : ℝ)) = (Real.sqrt u)⁻¹
          rw [ae_restrict_iff' measurableSet_uIoc]
          filter_upwards with u hu
          rw [Set.uIoc_of_le (sq_nonneg M)] at hu
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hu.1.le]
        have h2 : IntervalIntegrable (fun t : ℝ => (Real.sqrt (-t))⁻¹) volume (-(M ^ 2)) 0 := by
          simpa using (h1.comp_sub_left 0).symm
        exact h2.const_mul (Real.sqrt Sneg)
      have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
        rw [ae_iff]; simp only [not_not]; exact volume_singleton
      have hle := intervalIntegral.integral_mono_ae_restrict (by linarith [sq_nonneg M]) hInt_neg hdom_int (by
        change ∀ᵐ t ∂volume.restrict (Set.Icc (-(M ^ 2)) 0), _ ≤ _
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hne0] with t ht0 ⟨_, htle⟩
        have ht_neg : t < 0 := lt_of_le_of_ne htle ht0
        refine (hcs_avg t).trans ?_
        set c : ℝ := ((Finset.univ.filter fun k => signedSq (a k) ≤ t).card : ℝ)
        have hc0 : 0 ≤ c := Nat.cast_nonneg _
        have hcn : c ≤ (n : ℝ) := by
          dsimp [c]; exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        have hmarkov : c ≤ Sneg / (-t) := by
          have hsub : (Finset.univ.filter fun k : Fin n => signedSq (a k) ≤ t) ⊆
              Finset.univ.filter (fun k : Fin n => a k < 0) := by
            intro k hk
            have hle_t : signedSq (a k) ≤ t := (Finset.mem_filter.mp hk).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_contra hge0; push Not at hge0
            unfold signedSq at hle_t; simp [hge0] at hle_t; nlinarith [sq_nonneg (a k)]
          have hsum_t : c * (-t) ≤ Sneg := by
            calc c * (-t)
                = ∑ _k ∈ Finset.univ.filter (fun k : Fin n => signedSq (a k) ≤ t), (-t) := by simp [c]
              _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n => signedSq (a k) ≤ t), (a k) ^ 2 := by
                  refine Finset.sum_le_sum fun k hk => ?_
                  have hle_t : signedSq (a k) ≤ t := (Finset.mem_filter.mp hk).2
                  have hneg : a k < 0 := (Finset.mem_filter.mp (hsub hk)).2
                  unfold signedSq at hle_t; simp [not_le.mpr hneg] at hle_t; linarith
              _ ≤ Sneg := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
          rw [le_div_iff₀ (by linarith : 0 < -t)]; exact hsum_t
        have hvar_le : c * (1 - c / (n : ℝ)) ≤ Sneg / (-t) := by
          have h1 : 1 - c / (n : ℝ) ≤ 1 := by linarith [div_nonneg hc0 hn'.le]
          exact (mul_le_of_le_one_right hc0 h1).trans hmarkov
        calc Real.sqrt (c * (1 - c / (n : ℝ)))
            ≤ Real.sqrt (Sneg / (-t)) := Real.sqrt_le_sqrt hvar_le
          _ = Real.sqrt Sneg * (Real.sqrt (-t))⁻¹ := by rw [Real.sqrt_div hSneg0, div_eq_mul_inv])
      have hval : (∫ t in (-(M ^ 2))..(0 : ℝ), Real.sqrt Sneg * (Real.sqrt (-t))⁻¹) = 2 * M * Real.sqrt Sneg := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg (f := fun u => (Real.sqrt u)⁻¹)]
        simp only [neg_zero, neg_neg]
        rw [intervalIntegral.integral_of_le (sq_nonneg M), integral_inv_sqrt_Ioc hM0]
        ring
      linarith
    have hsqrt_sum : Real.sqrt Spos + Real.sqrt Sneg ≤ Real.sqrt 2 := by
      have hsq : (Real.sqrt Spos + Real.sqrt Sneg) ^ 2 ≤ 2 := by
        have h1 := sq_nonneg (Real.sqrt Spos - Real.sqrt Sneg)
        rw [add_sq, Real.sq_sqrt hSpos0, Real.sq_sqrt hSneg0]
        nlinarith [Real.sq_sqrt hSpos0, Real.sq_sqrt hSneg0]
      exact Real.le_sqrt_of_sq_le hsq
    calc (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ f : Fin n → Fin n, ∑ k : Fin n, (aSorted k - a (f (τf f k))) ^ 2
        ≤ 2 * (2 * M * Real.sqrt Sneg + 2 * M * Real.sqrt Spos) := by linarith [havg_le, hsplit, hPos_bound, hNeg_bound]
      _ = 4 * M * (Real.sqrt Spos + Real.sqrt Sneg) := by ring
      _ ≤ 4 * M * Real.sqrt 2 := mul_le_mul_of_nonneg_left hsqrt_sum (by positivity)
      _ = 4 * Real.sqrt 2 * M := by ring
  exact ⟨γ, ⟨inferInstance, hfst, hsnd⟩, hInt_γ, hLe⟩

/-- **Lemma 2 (Universal Permutation-to-Product $W_2$ Coupling — Signed):**
Multiplying both sides of the unsigned coupling coordinatewise by an independent Rademacher
sign vector preserves Euclidean distance identically and yields
`W_2²(P̃_a, Law(Z̃_a)) ≤ 4 √2 ‖a‖_∞`. -/
theorem lemma_2_signed_perm_w2_coupling {n : ℕ} (hn : 0 < n) (a : Euc n) (ha : ‖a‖ = 1) :
    HasW2SqLe (signedPermOrbitLaw a) (signedIidEmpLaw hn a) (4 * Real.sqrt 2 * linfNorm hn a) := by
  obtain ⟨γ, ⟨hProbγ, hfst, hsnd⟩, hInt, hLe⟩ := lemma_2_perm_w2_coupling hn a ha
  have := hProbγ
  letI : MeasurableSpace (Fin n → Bool) := ⊤
  let uSign : Measure (Fin n → Bool) := unifFinProb (Fin n → Bool)
  haveI : IsProbabilityMeasure uSign := isProbabilityMeasure_unifFinProb _
  let signMul : (Fin n → Bool) → Euc n → Euc n :=
    fun ε x => WithLp.toLp 2 (fun i => (if ε i then (1 : ℝ) else -1) * x i)
  have hsm : Measurable (fun p : (Fin n → Bool) × Euc n => signMul p.1 p.2) := by
    intro s hs
    have hpre : (fun p : (Fin n → Bool) × Euc n => signMul p.1 p.2) ⁻¹' s =
        ⋃ ε : Fin n → Bool, ({ε} : Set (Fin n → Bool)) ×ˢ (signMul ε ⁻¹' s) := by
      ext ⟨ε, x⟩
      simp
    rw [hpre]
    refine MeasurableSet.iUnion fun ε => ?_
    have hcont : Continuous (fun x : Euc n => signMul ε x) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
        (continuous_pi fun i => continuous_const.mul (PiLp.continuous_apply 2 _ i))
    have hε : MeasurableSet ({ε} : Set (Fin n → Bool)) := trivial
    exact hε.prod (hcont.measurable hs)
  let φ : (Fin n → Bool) × (Euc n × Euc n) → Euc n × Euc n :=
    fun p => (signMul p.1 p.2.1, signMul p.1 p.2.2)
  have hφm : Measurable φ :=
    (hsm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (hsm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  let γs : Measure (Euc n × Euc n) := (uSign.prod γ).map φ
  have : IsProbabilityMeasure γs := ⟨by rw [Measure.map_apply hφm MeasurableSet.univ]; exact measure_univ⟩
  have hfst_s : γs.map Prod.fst = signedPermOrbitLaw a := by
    dsimp [γs, φ]
    rw [Measure.map_map measurable_fst hφm]
    change (uSign.prod γ).map (fun p : (Fin n → Bool) × (Euc n × Euc n) => signMul p.1 p.2.1) = _
    have hcomp : (fun p : (Fin n → Bool) × (Euc n × Euc n) => signMul p.1 p.2.1) =
        (fun p : (Fin n → Bool) × Euc n => signMul p.1 p.2) ∘ Prod.map id Prod.fst := rfl
    rw [hcomp, ← Measure.map_map hsm (measurable_id.prodMap measurable_fst),
      ← Measure.map_prod_map uSign γ measurable_id measurable_fst, Measure.map_id, hfst]
    letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    dsimp [permOrbitLaw, signedPermOrbitLaw]
    have hprod_unif : uSign.prod (unifFinProb (Equiv.Perm (Fin n))) =
        unifFinProb ((Fin n → Bool) × Equiv.Perm (Fin n)) := by
      refine Measure.ext_of_singleton fun p => ?_
      rw [show ({p} : Set _) = {p.1} ×ˢ {p.2} by ext q; simp [Prod.ext_iff], Measure.prod_prod]
      simp [uSign, unifFinProb, Fintype.card_prod, ENNReal.mul_inv]
    rw [← Measure.map_id (μ := uSign), Measure.map_prod_map uSign (unifFinProb _) measurable_id (measurable_of_countable _),
      hprod_unif, Measure.map_map hsm (measurable_id.prodMap (measurable_of_countable _))]
    congr 1
  have hsnd_s : γs.map Prod.snd = signedIidEmpLaw hn a := by
    dsimp [γs, φ]
    rw [Measure.map_map measurable_snd hφm]
    change (uSign.prod γ).map (fun p : (Fin n → Bool) × (Euc n × Euc n) => signMul p.1 p.2.2) = _
    have hcomp : (fun p : (Fin n → Bool) × (Euc n × Euc n) => signMul p.1 p.2.2) =
        (fun p : (Fin n → Bool) × Euc n => signMul p.1 p.2) ∘ Prod.map id Prod.snd := rfl
    rw [hcomp, ← Measure.map_map hsm (measurable_id.prodMap measurable_snd),
      ← Measure.map_prod_map uSign γ measurable_id measurable_snd, Measure.map_id, hsnd]
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    letI : MeasurableSpace (Fin n) := ⊤
    dsimp [iidEmpLaw, signedIidEmpLaw]
    have hprod_unif : uSign.prod (unifFinProb (Fin n → Fin n)) =
        unifFinProb ((Fin n → Bool) × (Fin n → Fin n)) := by
      refine Measure.ext_of_singleton fun p => ?_
      rw [show ({p} : Set _) = {p.1} ×ˢ {p.2} by ext q; simp [Prod.ext_iff], Measure.prod_prod]
      simp [uSign, unifFinProb, Fintype.card_prod, ENNReal.mul_inv]
    rw [← Measure.map_id (μ := uSign), Measure.map_prod_map uSign (unifFinProb _) measurable_id (measurable_of_countable _),
      hprod_unif, Measure.map_map hsm (measurable_id.prodMap (measurable_of_countable _))]
    congr 1
  have hnorm_eq : ∀ (ε : Fin n → Bool) (x y : Euc n),
      ‖signMul ε x - signMul ε y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    intro ε x y
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [signMul, Real.norm_eq_abs, sq_abs]
    change ((if ε i then (1 : ℝ) else -1) * x i - (if ε i then (1 : ℝ) else -1) * y i) ^ 2 = (x i - y i) ^ 2
    cases hε : ε i
    · simp only [hε, Bool.false_eq_true, ↓reduceIte]; ring
    · simp only [hε, ↓reduceIte]; ring
  have hInt_prod : Integrable (fun p : (Fin n → Bool) × (Euc n × Euc n) => ‖signMul p.1 p.2.1 - signMul p.1 p.2.2‖ ^ 2)
      (uSign.prod γ) := by
    simp_rw [hnorm_eq]
    exact hInt.comp_snd uSign
  have hInt_s : Integrable (fun w : Euc n × Euc n => ‖w.1 - w.2‖ ^ 2) γs :=
    (integrable_map_measure (by fun_prop : Continuous (fun w : Euc n × Euc n => ‖w.1 - w.2‖ ^ 2)).aestronglyMeasurable
      hφm.aemeasurable).mpr hInt_prod
  have hLe_s : (∫ w : Euc n × Euc n, ‖w.1 - w.2‖ ^ 2 ∂γs) ≤ 4 * Real.sqrt 2 * linfNorm hn a := by
    dsimp [γs]
    have hfun : (fun p : (Fin n → Bool) × (Euc n × Euc n) => ‖(φ p).1 - (φ p).2‖ ^ 2) =
        fun p => ‖p.2.1 - p.2.2‖ ^ 2 := by
      ext p; exact hnorm_eq p.1 p.2.1 p.2.2
    rw [integral_map hφm.aemeasurable
      (by fun_prop : Continuous (fun w : Euc n × Euc n => ‖w.1 - w.2‖ ^ 2)).aestronglyMeasurable,
      hfun, integral_prod _ (hInt.comp_snd uSign)]
    dsimp only
    rw [integral_const, probReal_univ, one_smul]
    exact hLe
  exact ⟨γs, ⟨inferInstance, hfst_s, hsnd_s⟩, hInt_s, hLe_s⟩

/-! ### 5. Theorem 3(a): Unconditional Permutation-Orbit & Signed-Permutation-Orbit Barriers -/

/-- Single-summand coupling input for 1D empirical-coordinate laws (provided by Theorem 1). -/
def EmpCoordCouplingProp : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (a : Euc n) (r : ℝ), 0 < r → r < 1 →
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    letI : MeasurableSpace (Fin n) := ⊤
    let μ := (∑ i : Fin n, a i) / (n : ℝ)
    ∀ j : Fin n,
      let μj : Measure (Euc n) := (unifFinProb (Fin n)).map (fun k => EuclideanSpace.single j (a k - μ))
      ∃ Q : Measure (Euc n × Euc n),
        IsCoupling μj μj Q ∧
        (∫ z : Euc n × Euc n, ⟪z.1, z.2⟫_ℝ ∂Q) = r * ∫ x : Euc n, ‖x‖ ^ 2 ∂μj ∧
        klDiv Q (μj.prod μj) ≤ ENNReal.ofReal ((1 : ℝ) * gaussianRate r)

/-- Single-summand coupling input for 1D symmetrized empirical-coordinate laws (provided by Theorem 1). -/
def SignedEmpCoordCouplingProp : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (a : Euc n) (r : ℝ), 0 < r → r < 1 →
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    letI : MeasurableSpace (Bool × Fin n) := ⊤
    ∀ j : Fin n,
      let μj : Measure (Euc n) :=
        (unifFinProb (Bool × Fin n)).map (fun p => EuclideanSpace.single j ((if p.1 then (1 : ℝ) else -1) * a p.2))
      ∃ Q : Measure (Euc n × Euc n),
        IsCoupling μj μj Q ∧
        (∫ z : Euc n × Euc n, ⟪z.1, z.2⟫_ℝ ∂Q) = r * ∫ x : Euc n, ‖x‖ ^ 2 ∂μj ∧
        klDiv Q (μj.prod μj) ≤ ENNReal.ofReal ((1 : ℝ) * gaussianRate r)

/-- Heavy-matching lower bound on `p_s(P_a)`:
for any subset `H ⊆ Fin n` of size `L = H.card < n` with `α = ∑_{i ∈ H} a_i²`:
- If `1 - α < (1 - s) / 2`, then `p_s(P_a) ≥ n^(-L)`.
- If `1 - α ≥ (1 - s) / 2`, then for the normalized light vector `b̂ ∈ S^{n-L-1}`,
  `p_s(P_a) ≥ n^(-L) * p_s(P_{b̂})`. -/
private theorem permOrbit_heavy_split {n : ℕ} (hn : 0 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (a : Euc n) (ha : ‖a‖ = 1) (H : Finset (Fin n)) (hHlt : H.card < n) :
    let α : ℝ := ∑ i ∈ H, (a i) ^ 2
    let n' : ℕ := n - H.card
    (1 - α < (1 - s) / 2 →
      ((n : ℝ) ^ H.card)⁻¹ ≤ ((permOrbitLaw a).prod (permOrbitLaw a) (conflict s)).toReal) ∧
    (∀ (hrem : (1 - s) / 2 ≤ 1 - α),
      ∃ b : Euc n', ‖b‖ = 1 ∧
        (∀ k : Fin n', ∃ i ∈ Hᶜ, b k = a i / Real.sqrt (1 - α)) ∧
        ((n : ℝ) ^ H.card)⁻¹ * ((permOrbitLaw b).prod (permOrbitLaw b) (conflict s)).toReal ≤
          ((permOrbitLaw a).prod (permOrbitLaw a) (conflict s)).toReal) := by
  intro α n'
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnorm_sum : ∑ i : Fin n, (a i) ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq a
    simp only [ha, one_pow, Real.norm_eq_abs, sq_abs] at this
    exact this.symm
  have hcomp_sum : ∑ i ∈ Hᶜ, (a i) ^ 2 = 1 - α := by
    have h1 := Finset.sum_add_sum_compl H (fun i : Fin n => (a i) ^ 2)
    linarith
  have hHc_card : Hᶜ.card = n' := by
    rw [Finset.card_compl, Fintype.card_fin]
  -- Evaluate p_s(P_a) as finite average over (π, σ) ∈ S_n × S_n
  letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let fPerm : Equiv.Perm (Fin n) → Euc n := fun σ => WithLp.toLp 2 (fun i => a (σ i))
  have hp_eq : ((permOrbitLaw a).prod (permOrbitLaw a) (conflict s)).toReal =
      ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) ^ 2)⁻¹ *
        ((Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
          s < ⟪fPerm p.1, fPerm p.2⟫_ℝ).card : ℝ) := by
    dsimp [permOrbitLaw]
    rw [Measure.map_prod_map (unifFinProb _) (unifFinProb _) (measurable_of_countable _) (measurable_of_countable _)]
    have hprod_u : (unifFinProb (Equiv.Perm (Fin n))).prod (unifFinProb (Equiv.Perm (Fin n))) =
        unifFinProb (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) := by
      refine Measure.ext_of_singleton fun p => ?_
      rw [show ({p} : Set _) = {p.1} ×ˢ {p.2} by ext q; simp [Prod.ext_iff], Measure.prod_prod]
      simp [unifFinProb, Fintype.card_prod, ENNReal.mul_inv]
    rw [hprod_u]
    classical
    have hconf : MeasurableSet (conflict s : Set (Euc n × Euc n)) :=
      (continuous_inner : Continuous (fun z : Euc n × Euc n => ⟪z.1, z.2⟫_ℝ)).measurable measurableSet_Ioi
    change ((unifFinProb _).map (Prod.map fPerm fPerm) (conflict s)).toReal = _
    rw [unifFinProb_map_apply (Prod.map fPerm fPerm) hconf]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      Fintype.card_prod, Nat.cast_mul, ← sq]
    rfl
  -- Counting: for each p1, the permutations σ agreeing with p1 on p1⁻¹(H) are in bijection with Perm(Fin n')!
  let eHc : Fin n' ≃ {i : Fin n // i ∈ Hᶜ} :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe]; rfl : Fintype.card {i : Fin n // i ∈ Hᶜ} = n')).symm
  -- Given τ ∈ Perm(Fin n'), lift it to a permutation of Fin n fixing H pointwise
  let liftPerm : Equiv.Perm (Fin n') → Equiv.Perm (Fin n) := fun τ =>
    { toFun := fun i => if hi : i ∈ Hᶜ then (eHc (τ (eHc.symm ⟨i, hi⟩))).1 else i
      invFun := fun i => if hi : i ∈ Hᶜ then (eHc (τ.symm (eHc.symm ⟨i, hi⟩))).1 else i
      left_inv := fun i => by
        by_cases hi : i ∈ Hᶜ
        · simp [hi, (eHc (τ (eHc.symm ⟨i, hi⟩))).2]
        · simp [hi]
      right_inv := fun i => by
        by_cases hi : i ∈ Hᶜ
        · simp [hi, (eHc (τ.symm (eHc.symm ⟨i, hi⟩))).2]
        · simp [hi] }
  have hlift_inj : Function.Injective liftPerm := by
    intro τ₁ τ₂ heq
    refine Equiv.ext fun k => ?_
    have h := congrArg (fun σ : Equiv.Perm (Fin n) => σ (eHc k).1) heq
    dsimp [liftPerm] at h
    simp only [(eHc k).2, ↓reduceDIte, Equiv.symm_apply_apply] at h
    exact eHc.injective (Subtype.ext h)
  -- For any p1 ∈ Perm(Fin n) and τ ∈ Perm(Fin n'), ⟪fPerm p1, fPerm (liftPerm τ * p1)⟫
  -- equals α + ∑ k : Fin n', a(eHc k) * a(eHc (τ k))!
  have hinner_lift : ∀ (p1 : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin n')),
      ⟪fPerm p1, fPerm (liftPerm τ * p1)⟫_ℝ =
        α + ∑ k : Fin n', a (eHc k).1 * a (eHc (τ k)).1 := by
    intro p1 τ
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [fPerm, star_trivial, Equiv.Perm.mul_apply]
    have hreidx : ∑ i : Fin n, a (liftPerm τ (p1 i)) * a (p1 i) =
        ∑ j : Fin n, a j * a (liftPerm τ j) :=
      Fintype.sum_equiv p1 _ _ fun i => mul_comm _ _
    rw [hreidx, ← Finset.sum_add_sum_compl H]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ∉ Hᶜ := by simpa using hj
      dsimp [liftPerm]; simp [hj', sq]
    · have hsub : ∑ j ∈ Hᶜ, a j * a (liftPerm τ j) =
          ∑ x : {j : Fin n // j ∈ Hᶜ}, a x.1 * a (liftPerm τ x.1) :=
        Finset.sum_subtype Hᶜ (fun _ => Iff.rfl) (fun j => a j * a (liftPerm τ j))
      rw [hsub]
      refine (Fintype.sum_equiv eHc (fun k => a (eHc k).1 * a (eHc (τ k)).1)
        (fun x => a x.1 * a (liftPerm τ x.1)) fun k => ?_).symm
      dsimp [liftPerm]; simp [(eHc k).2]
  -- Factorial bound: n'! / n! ≥ n^(-H.card)
  have hfact_bound : ((n : ℝ) ^ H.card)⁻¹ ≤ (n'.factorial : ℝ) / (n.factorial : ℝ) := by
    have hmul : n.factorial ≤ n'.factorial * n ^ H.card := by
      have hrec : ∀ (L : ℕ), L ≤ n → n.factorial ≤ (n - L).factorial * n ^ L := by
        intro L
        induction L with
        | zero => intro _; simp
        | succ L ih =>
          intro hL
          have h1 := ih (by omega)
          have hsub : n - L = (n - (L + 1)) + 1 := by omega
          rw [hsub, Nat.factorial_succ] at h1
          have hle : n - (L + 1) + 1 ≤ n := by omega
          calc n.factorial ≤ (n - (L + 1) + 1) * (n - (L + 1)).factorial * n ^ L := h1
            _ ≤ n * (n - (L + 1)).factorial * n ^ L :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)
            _ = (n - (L + 1)).factorial * n ^ (L + 1) := by ring
      exact hrec H.card hHlt.le
    have hcast : (n.factorial : ℝ) ≤ (n'.factorial : ℝ) * (n : ℝ) ^ H.card := by exact_mod_cast hmul
    have hfpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hpowpos : (0 : ℝ) < (n : ℝ) ^ H.card := by positivity
    rw [inv_eq_one_div, div_le_div_iff₀ hpowpos hfpos]
    linarith
  constructor
  · -- Case 1: 1 - α < (1 - s) / 2
    intro hsmall
    rw [hp_eq]
    -- Every pair (p1, liftPerm τ * p1) is in conflict s!
    have hin_conf : ∀ (p1 : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin n')),
        s < ⟪fPerm p1, fPerm (liftPerm τ * p1)⟫_ℝ := by
      intro p1 τ
      rw [hinner_lift p1 τ]
      have hcs : |∑ k : Fin n', a (eHc k).1 * a (eHc (τ k)).1| ≤ 1 - α := by
        have htri : |∑ k : Fin n', a (eHc k).1 * a (eHc (τ k)).1| ≤
            ∑ k : Fin n', |a (eHc k).1 * a (eHc (τ k)).1| := Finset.abs_sum_le_sum_abs _ _
        have h2ab : ∑ k : Fin n', |a (eHc k).1 * a (eHc (τ k)).1| ≤
            (1 / 2 : ℝ) * (∑ k : Fin n', (a (eHc k).1) ^ 2 + ∑ k : Fin n', (a (eHc (τ k)).1) ^ 2) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          nlinarith [sq_nonneg (|a (eHc k).1| - |a (eHc (τ k)).1|), sq_abs (a (eHc k).1), sq_abs (a (eHc (τ k)).1)]
        have hsum1 : ∑ k : Fin n', (a (eHc k).1) ^ 2 = 1 - α := by
          rw [← hcomp_sum]
          exact (Fintype.sum_equiv eHc _ _ fun _ => rfl).trans
            (Finset.sum_subtype Hᶜ (fun _ => Iff.rfl) (fun j => (a j) ^ 2)).symm
        have hsum2 : ∑ k : Fin n', (a (eHc (τ k)).1) ^ 2 = 1 - α := by
          rw [← hsum1]; exact Fintype.sum_equiv τ _ _ fun _ => rfl
        linarith
      have hlo := (abs_le.mp hcs).1
      linarith
    -- Count pairs via injection (π, τ) ↦ (π, liftPerm τ * π)
    have hcard_ge : Fintype.card (Equiv.Perm (Fin n)) * Fintype.card (Equiv.Perm (Fin n')) ≤
        (Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
          s < ⟪fPerm p.1, fPerm p.2⟫_ℝ).card := by
      have h := Finset.card_le_card_of_injOn
        (f := fun q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n') => (q.1, liftPerm q.2 * q.1))
        (s := (Finset.univ : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n'))))
        (t := Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
          s < ⟪fPerm p.1, fPerm p.2⟫_ℝ)
        (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin_conf q.1 q.2⟩)
        (fun q₁ _ q₂ _ heq => by
          obtain ⟨h1, h2⟩ := Prod.mk.inj heq
          rw [h1] at h2
          exact Prod.ext h1 (hlift_inj (mul_right_cancel h2)))
      simpa [Fintype.card_prod] using h
    have hcard_real : (n.factorial : ℝ) * (n'.factorial : ℝ) ≤
        ((Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
          s < ⟪fPerm p.1, fPerm p.2⟫_ℝ).card : ℝ) := by
      have hcast : ((Fintype.card (Equiv.Perm (Fin n)) * Fintype.card (Equiv.Perm (Fin n')) : ℕ) : ℝ) ≤
          ((Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
            s < ⟪fPerm p.1, fPerm p.2⟫_ℝ).card : ℝ) := by exact_mod_cast hcard_ge
      simpa [Fintype.card_perm, Fintype.card_fin] using hcast
    have hcard_perm : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (n.factorial : ℝ) := by
      simp [Fintype.card_perm, Fintype.card_fin]
    rw [hcard_perm]
    have hfpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    calc ((n : ℝ) ^ H.card)⁻¹
        ≤ (n'.factorial : ℝ) / (n.factorial : ℝ) := hfact_bound
      _ = ((n.factorial : ℝ) ^ 2)⁻¹ * ((n.factorial : ℝ) * (n'.factorial : ℝ)) := by
          field_simp [hfpos.ne']
      _ ≤ ((n.factorial : ℝ) ^ 2)⁻¹ * _ := mul_le_mul_of_nonneg_left hcard_real (by positivity)
  · -- Case 2: 1 - α ≥ (1 - s) / 2 > 0
    intro hrem
    have hrem_pos : 0 < 1 - α := by linarith
    let b : Euc n' := WithLp.toLp 2 (fun k : Fin n' => a (eHc k).1 / Real.sqrt (1 - α))
    have hb_norm : ‖b‖ = 1 := by
      have hsq : ‖b‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [b, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hrem_pos.le]
        rw [← Finset.sum_div]
        have hsum1 : ∑ k : Fin n', (a (eHc k).1) ^ 2 = 1 - α := by
          rw [← hcomp_sum]
          exact (Fintype.sum_equiv eHc _ _ fun _ => rfl).trans
            (Finset.sum_subtype Hᶜ (fun _ => Iff.rfl) (fun j => (a j) ^ 2)).symm
        rw [hsum1, div_self hrem_pos.ne']
      nlinarith [norm_nonneg b]
    refine ⟨b, hb_norm, fun k => ⟨(eHc k).1, (eHc k).2, rfl⟩, ?_⟩
    -- Express p_s(P_b) as count over Perm(Fin n') × Perm(Fin n')
    letI : MeasurableSpace (Equiv.Perm (Fin n')) := ⊤
    let gPerm : Equiv.Perm (Fin n') → Euc n' := fun σ => WithLp.toLp 2 (fun k => b (σ k))
    have hpb_eq : ((permOrbitLaw b).prod (permOrbitLaw b) (conflict s)).toReal =
        ((Fintype.card (Equiv.Perm (Fin n')) : ℝ) ^ 2)⁻¹ *
          ((Finset.univ.filter fun p : Equiv.Perm (Fin n') × Equiv.Perm (Fin n') =>
            s < ⟪gPerm p.1, gPerm p.2⟫_ℝ).card : ℝ) := by
      dsimp [permOrbitLaw]
      rw [Measure.map_prod_map (unifFinProb _) (unifFinProb _) (measurable_of_countable _) (measurable_of_countable _)]
      have hprod_u : (unifFinProb (Equiv.Perm (Fin n'))).prod (unifFinProb (Equiv.Perm (Fin n'))) =
          unifFinProb (Equiv.Perm (Fin n') × Equiv.Perm (Fin n')) := by
        refine Measure.ext_of_singleton fun p => ?_
        rw [show ({p} : Set _) = {p.1} ×ˢ {p.2} by ext q; simp [Prod.ext_iff], Measure.prod_prod]
        simp [unifFinProb, Fintype.card_prod, ENNReal.mul_inv]
      rw [hprod_u]
      classical
      have hconf : MeasurableSet (conflict s : Set (Euc n' × Euc n')) :=
        (continuous_inner : Continuous (fun z : Euc n' × Euc n' => ⟪z.1, z.2⟫_ℝ)).measurable measurableSet_Ioi
      change ((unifFinProb _).map (Prod.map gPerm gPerm) (conflict s)).toReal = _
      rw [unifFinProb_map_apply (Prod.map gPerm gPerm) hconf]
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
        Fintype.card_prod, Nat.cast_mul, ← sq]
      rfl
    -- Count: number of (σ₁, σ₂) ∈ S_{n'}² with ⟪gPerm σ₁, gPerm σ₂⟫ > s equals
    -- n'! * #{τ ∈ S_{n'} | ⟪b, gPerm τ⟫ > s}!
    let goodTau : Finset (Equiv.Perm (Fin n')) :=
      Finset.univ.filter fun τ => s < ⟪b, gPerm τ⟫_ℝ
    have hcount_b : (Finset.univ.filter fun p : Equiv.Perm (Fin n') × Equiv.Perm (Fin n') =>
        s < ⟪gPerm p.1, gPerm p.2⟫_ℝ).card = Fintype.card (Equiv.Perm (Fin n')) * goodTau.card := by
      have hbij : (Finset.univ.filter fun p : Equiv.Perm (Fin n') × Equiv.Perm (Fin n') =>
          s < ⟪gPerm p.1, gPerm p.2⟫_ℝ).card =
          ((Finset.univ : Finset (Equiv.Perm (Fin n'))) ×ˢ goodTau).card := by
        refine Finset.card_bij (fun p _ => (p.1, p.2 * p.1⁻¹)) ?_ ?_ ?_
        · intro p hp
          have hlt := (Finset.mem_filter.mp hp).2
          refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have heq : ⟪b, gPerm (p.2 * p.1⁻¹)⟫_ℝ = ⟪gPerm p.1, gPerm p.2⟫_ℝ := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
              dotProduct, dotProduct]
            simp only [gPerm, star_trivial, Equiv.Perm.mul_apply]
            exact (Fintype.sum_equiv p.1 _ _ fun k => by simp).symm
          linarith
        · intro p₁ _ p₂ _ heq
          obtain ⟨h1, h2⟩ := Prod.mk.inj heq
          rw [h1] at h2
          exact Prod.ext h1 (mul_right_cancel h2)
        · intro q hq
          refine ⟨(q.1, q.2 * q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          have hlt := (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2
          have heq : ⟪gPerm q.1, gPerm (q.2 * q.1)⟫_ℝ = ⟪b, gPerm q.2⟫_ℝ := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
              dotProduct, dotProduct]
            simp only [gPerm, star_trivial, Equiv.Perm.mul_apply]
            exact Fintype.sum_equiv q.1 _ _ fun k => rfl
          linarith
      rw [hbij, Finset.card_product, Finset.card_univ]
    -- Every (π, τ) with τ ∈ goodTau maps injectively to a conflict pair (π, liftPerm τ * π) in S_n²!
    have hcount_a : Fintype.card (Equiv.Perm (Fin n)) * goodTau.card ≤
        (Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
          s < ⟪fPerm p.1, fPerm p.2⟫_ℝ).card := by
      have h := Finset.card_le_card_of_injOn
        (f := fun q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n') => (q.1, liftPerm q.2 * q.1))
        (s := (Finset.univ : Finset (Equiv.Perm (Fin n))) ×ˢ goodTau)
        (t := Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
          s < ⟪fPerm p.1, fPerm p.2⟫_ℝ)
        (fun q hq => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hlt := (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2
          rw [hinner_lift q.1 q.2]
          have hscale : ∑ k : Fin n', a (eHc k).1 * a (eHc (q.2 k)).1 = (1 - α) * ⟪b, gPerm q.2⟫_ℝ := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [b, gPerm, star_trivial]
            have hsq : Real.sqrt (1 - α) ^ 2 = 1 - α := Real.sq_sqrt hrem_pos.le
            field_simp [Real.sqrt_pos.mpr hrem_pos |>.ne']
            rw [hsq]
          rw [hscale]
          have hα0 : 0 ≤ α := Finset.sum_nonneg fun _ _ => sq_nonneg _
          nlinarith [hα0, hrem_pos, hs1, hlt])
        (fun q₁ _ q₂ _ heq => by
          obtain ⟨h1, h2⟩ := Prod.mk.inj heq
          rw [h1] at h2
          exact Prod.ext h1 (hlift_inj (mul_right_cancel h2)))
      simpa [Finset.card_product, Finset.card_univ] using h
    rw [hp_eq, hpb_eq, hcount_b]
    push_cast
    have hcn : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (n.factorial : ℝ) := by
      simp [Fintype.card_perm, Fintype.card_fin]
    have hcn' : (Fintype.card (Equiv.Perm (Fin n')) : ℝ) = (n'.factorial : ℝ) := by
      simp [Fintype.card_perm, Fintype.card_fin]
    rw [hcn, hcn']
    have hfpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hf'pos : (0 : ℝ) < (n'.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n'
    have hca_real : (n.factorial : ℝ) * (goodTau.card : ℝ) ≤
        ((Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
          s < ⟪fPerm p.1, fPerm p.2⟫_ℝ).card : ℝ) := by
      have hcast : ((Fintype.card (Equiv.Perm (Fin n)) * goodTau.card : ℕ) : ℝ) ≤
          ((Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
            s < ⟪fPerm p.1, fPerm p.2⟫_ℝ).card : ℝ) := by exact_mod_cast hcount_a
      simpa [hcn] using hcast
    calc ((n : ℝ) ^ H.card)⁻¹ * (((n'.factorial : ℝ) ^ 2)⁻¹ * ((n'.factorial : ℝ) * (goodTau.card : ℝ)))
        = ((n : ℝ) ^ H.card)⁻¹ * ((goodTau.card : ℝ) / (n'.factorial : ℝ)) := by
            congr 1; field_simp [hf'pos.ne']
      _ ≤ ((n'.factorial : ℝ) / (n.factorial : ℝ)) * ((goodTau.card : ℝ) / (n'.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right hfact_bound (by positivity)
      _ = ((n.factorial : ℝ) ^ 2)⁻¹ * ((n.factorial : ℝ) * (goodTau.card : ℝ)) := by
            field_simp [hfpos.ne', hf'pos.ne']
      _ ≤ ((n.factorial : ℝ) ^ 2)⁻¹ * _ := mul_le_mul_of_nonneg_left hca_real (by positivity)

set_option maxHeartbeats 400000 in
/-- **Theorem 3(a) (Unconditional Uniform Permutation-Orbit Barrier):**
For every `s ∈ (0, 1)`, uniformly over all `a ∈ S^{n-1}`,
`limsup_{n→∞} sup_{a ∈ S^{n-1}} (-n⁻¹ log p_s(P_a)) ≤ I(s)`. -/
theorem theorem_3a_unconditional_perm_orbit_barrier {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hCoupling : EmpCoordCouplingProp) :
    ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      ∀ a : Euc n, ‖a‖ = 1 → conflictRate n s (permOrbitLaw a) ≤ gaussianRate s + δ := by
  intro δ hδ
  have hIs0 : 0 ≤ gaussianRate s := by
    dsimp [gaussianRate]
    have ha : 0 < 1 - s ^ 2 := by nlinarith
    have hb : 1 - s ^ 2 ≤ 1 := by nlinarith
    nlinarith [Real.log_nonpos ha.le hb]
  have hLs0 : 0 < rateLipConst s := by
    dsimp [rateLipConst]
    have : 0 < 1 - s := sub_pos.mpr hs1
    have : 0 < 3 + s := by linarith
    positivity
  have hCpos : 0 < 2 * gaussianRate s + 8 * rateLipConst s := by linarith
  -- Choose η_0 ∈ (0, 1) small enough that with ηtilde := η_0 / √((1-s)/2):
  -- (8 ηtilde²)^(1/3) + (48 √2 ηtilde)^(1/3) < min((1-s)/16, δ / (4 * (2 I(s) + 8 L_s)))
  set τ : ℝ := min ((1 - s) / 16) (δ / (4 * (2 * gaussianRate s + 8 * rateLipConst s)))
  have hτ_pos : 0 < τ := lt_min (by linarith) (by positivity)
  set ηtilde : ℝ := min ((τ / 2) ^ 3 / 100) (1 / 2)
  have hηt_pos : 0 < ηtilde := lt_min (by positivity) (by norm_num)
  have hηt_le1 : ηtilde ≤ 1 := (min_le_right _ _).trans (by norm_num)
  set η0 : ℝ := ηtilde * Real.sqrt ((1 - s) / 2)
  have hη0_pos : 0 < η0 := mul_pos hηt_pos (Real.sqrt_pos.mpr (by linarith))
  -- Thresholds for n:
  -- 1) n > 2 * η0⁻² (so L < η0⁻² < n/2, n' = n - L > n/2)
  -- 2) (16 / n + 8 ηtilde²)^(1/3) + (48 √2 ηtilde)^(1/3) ≤ min((1-s)/8, δ / (2 * (2 I(s) + 8 L_s)))
  -- 3) η0⁻² * log n / n + 2 log 2 / n ≤ δ / 2
  have hterm_ηt : (48 * Real.sqrt 2 * ηtilde) ^ ((1 : ℝ) / 3) ≤ τ / 2 := by
    have hsqrt2 : Real.sqrt 2 < 2 := by
      have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 2) (show (2 : ℝ) < 2 ^ 2 by norm_num)
      simpa using this
    have h1 : 48 * Real.sqrt 2 * ηtilde ≤ (τ / 2) ^ 3 := by
      have hle : ηtilde ≤ (τ / 2) ^ 3 / 100 := min_le_left _ _
      nlinarith
    have hr := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 3)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ τ / 2),
      show (3 : ℕ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at hr
  have h8ηt : 8 * ηtilde ^ 2 ≤ (τ / 2) ^ 3 / 2 := by
    have hle : ηtilde ≤ (τ / 2) ^ 3 / 100 := min_le_left _ _
    have hsq : ηtilde ^ 2 ≤ ηtilde := by nlinarith
    linarith
  have hlarge1 : ∀ᶠ n : ℕ in atTop, 2 * η0⁻¹ ^ 2 < (n : ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * η0⁻¹ ^ 2)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN.trans_le (by exact_mod_cast hn)
  have hlarge2 : ∀ᶠ n : ℕ in atTop, 16 / (n : ℝ) ≤ (τ / 2) ^ 3 / 2 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (32 / (τ / 2) ^ 3)
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [div_le_iff₀ hn']
    have h1 : 32 / (τ / 2) ^ 3 < (n : ℝ) := hN.trans_le (by exact_mod_cast (le_trans (le_max_left N 1) hn))
    have h2 := (div_lt_iff₀ (by positivity : 0 < (τ / 2) ^ 3)).mp h1
    linarith
  have hlarge3 : ∀ᶠ n : ℕ in atTop,
      η0⁻¹ ^ 2 * Real.log (n : ℝ) / (n : ℝ) + 2 * Real.log 2 / (n : ℝ) ≤ δ / 2 := by
    have hlog_n : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (by
        have hsq : Tendsto (fun n : ℕ => 2 * (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 (2 * 0)) :=
          tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
        simpa [div_eq_mul_inv] using hsq)
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (by positivity)
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hsr : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn'
        have hlog_sq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
          rw [show (2 : ℝ) * Real.log (Real.sqrt (n : ℝ)) = ((2 : ℕ) : ℝ) * Real.log (Real.sqrt (n : ℝ)) by norm_num,
            ← Real.log_pow, Real.sq_sqrt hn'.le]
        have hle : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) :=
          (Real.log_le_sub_one_of_pos hsr).trans (by linarith)
        rw [hlog_sq, ← div_eq_mul_inv, div_le_div_iff₀ hn' hsr]
        nlinarith [Real.mul_self_sqrt hn'.le]
    have hinv_n : Tendsto (fun n : ℕ => 2 * Real.log 2 / (n : ℝ)) atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ => (2 * Real.log 2) * ((n : ℝ))⁻¹) atTop (𝓝 ((2 * Real.log 2) * 0)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa [div_eq_mul_inv] using h
    have hsum : Tendsto (fun n : ℕ => η0⁻¹ ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) + 2 * Real.log 2 / (n : ℝ))
        atTop (𝓝 0) := by
      have h1 := (hlog_n.const_mul (η0⁻¹ ^ 2)).add hinv_n
      simpa using h1
    filter_upwards [hsum.eventually (eventually_lt_nhds (by positivity : 0 < δ / 2))] with n hn
    have : η0⁻¹ ^ 2 * Real.log (n : ℝ) / (n : ℝ) = η0⁻¹ ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) := by ring
    linarith
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlarge1, hlarge2, hlarge3] with n hn h1 h2 h3
  intro a ha
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  -- Heavy index set H = {i | η0 < |a i|}
  let H : Finset (Fin n) := Finset.univ.filter fun i : Fin n => η0 < |a i|
  have hL_lt : (H.card : ℝ) < η0⁻¹ ^ 2 := by
    have hnorm : ∑ i : Fin n, (a i) ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq a
      simp only [ha, one_pow, Real.norm_eq_abs, sq_abs] at this
      exact this.symm
    have hsum_H : (H.card : ℝ) * η0 ^ 2 ≤ 1 := by
      calc (H.card : ℝ) * η0 ^ 2
          = ∑ _i ∈ H, η0 ^ 2 := by simp
        _ ≤ ∑ i ∈ H, (a i) ^ 2 := Finset.sum_le_sum fun i hi => by
            have hlt : η0 < |a i| := (Finset.mem_filter.mp hi).2
            simpa [sq_abs] using pow_le_pow_left₀ hη0_pos.le hlt.le 2
        _ ≤ ∑ i : Fin n, (a i) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H)
            fun _ _ _ => sq_nonneg _
        _ = 1 := hnorm
    have hstrict : (H.card : ℝ) * η0 ^ 2 < 1 ∨ H.card = 0 := by
      by_cases hH0 : H.card = 0
      · exact Or.inr hH0
      · left
        have hHne : H.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hH0)
        calc (H.card : ℝ) * η0 ^ 2
            = ∑ _i ∈ H, η0 ^ 2 := by simp
          _ < ∑ i ∈ H, (a i) ^ 2 := Finset.sum_lt_sum_of_nonempty hHne fun i hi => by
              have hlt : η0 < |a i| := (Finset.mem_filter.mp hi).2
              simpa [sq_abs] using pow_lt_pow_left₀ hlt hη0_pos.le (by decide : (2 : ℕ) ≠ 0)
          _ ≤ 1 := by rw [← hnorm]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H) fun _ _ _ => sq_nonneg _
    rcases hstrict with hlt | h0
    · rw [inv_pow, ← one_div, lt_div_iff₀ (sq_pos_of_pos hη0_pos)]; exact hlt
    · rw [h0, Nat.cast_zero]; positivity
  have hL_half : 2 * (H.card : ℝ) < (n : ℝ) := by linarith
  have hHlt : H.card < n := by
    have : (H.card : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  set n' : ℕ := n - H.card
  have hn'_pos : 0 < n' := by omega
  have hn'_ge_half : (n : ℝ) / 2 < (n' : ℝ) := by
    have hcast : (n' : ℝ) = (n : ℝ) - (H.card : ℝ) := Nat.cast_sub hHlt.le
    linarith
  set α : ℝ := ∑ i ∈ H, (a i) ^ 2
  obtain ⟨hCase1, hCase2⟩ := permOrbit_heavy_split hn0 hs0 hs1 a ha H hHlt
  have hlogn0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  by_cases hrem : 1 - α < (1 - s) / 2
  · -- Case 1: deterministic heavy conflict
    have hp := hCase1 hrem
    have hpos : (0 : ℝ) < ((n : ℝ) ^ H.card)⁻¹ := by positivity
    have hlog := Real.log_le_log hpos hp
    rw [Real.log_inv, Real.log_pow] at hlog
    unfold conflictRate
    have hcr : -Real.log (((permOrbitLaw a).prod (permOrbitLaw a) (conflict s)).toReal) / (n : ℝ) ≤
        (H.card : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff_of_pos_right hn']; linarith
    have hLlog : (H.card : ℝ) * Real.log (n : ℝ) / (n : ℝ) ≤ η0⁻¹ ^ 2 * Real.log (n : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hL_lt.le hlogn0) hn'.le
    have hlog2 : 0 ≤ 2 * Real.log 2 / (n : ℝ) := div_nonneg (by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]) hn'.le
    linarith
  · -- Case 2: normalized light vector b ∈ S^{n'-1}
    push Not at hrem
    obtain ⟨b, hb_norm, hb_coords, hp_split⟩ := hCase2 hrem
    have hb_linf : linfNorm hn'_pos b ≤ ηtilde := by
      unfold linfNorm
      refine Finset.sup'_le _ _ fun k _ => ?_
      obtain ⟨i, hi, hbk⟩ := hb_coords k
      have hai : |a i| ≤ η0 := by
        have hnot : ¬ η0 < |a i| := by
          intro hlt; exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        exact not_lt.mp hnot
      rw [hbk, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by linarith))]
      have hsqrt_ge : Real.sqrt ((1 - s) / 2) ≤ Real.sqrt (1 - α) := Real.sqrt_le_sqrt hrem
      calc |a i| / Real.sqrt (1 - α)
          ≤ η0 / Real.sqrt (1 - α) := div_le_div_of_nonneg_right hai (Real.sqrt_nonneg _)
        _ ≤ η0 / Real.sqrt ((1 - s) / 2) :=
            div_le_div_of_nonneg_left hη0_pos.le (Real.sqrt_pos.mpr (by linarith)) hsqrt_ge
        _ = ηtilde := by dsimp [η0]; exact mul_div_cancel_right₀ ηtilde (Real.sqrt_pos.mpr (by linarith)).ne'
    -- Apply Lemma 2 + rate_bound_of_w2_summands to permOrbitLaw b in dimension n'
    have hW2_b := hasW2SqLe_mono (lemma_2_perm_w2_coupling hn'_pos b hb_norm)
      (mul_le_mul_of_nonneg_left hb_linf (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt 2))
    letI : Nonempty (Fin n') := ⟨⟨0, hn'_pos⟩⟩
    letI : MeasurableSpace (Fin n') := ⊤
    let μb : ℝ := (∑ k : Fin n', b k) / (n' : ℝ)
    let mVec : Euc n' := WithLp.toLp 2 (fun _ => μb)
    let μs : Fin n' → Measure (Euc n') :=
      fun j => (unifFinProb (Fin n')).map (fun k => EuclideanSpace.single j (b k - μb))
    have : ∀ j, IsProbabilityMeasure (μs j) := fun j =>
      letI := isProbabilityMeasure_unifFinProb (Fin n')
      ⟨by rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ]; exact measure_univ⟩
    -- Law of mVec + ∑ j, U_j equals iidEmpLaw hn'_pos b!
    have hSumLaw : (Measure.pi μs).map (fun u : Fin n' → Euc n' => mVec + ∑ j : Fin n', u j) =
        iidEmpLaw hn'_pos b := by
      haveI := isProbabilityMeasure_unifFinProb (Fin n')
      have hpi_u : Measure.pi (fun _ : Fin n' => unifFinProb (Fin n')) = unifFinProb (Fin n' → Fin n') := by
        refine Measure.ext_of_singleton fun f => ?_
        have h1 : ({f} : Set (Fin n' → Fin n')) = Set.univ.pi (fun j => {f j}) := by ext g; simp [funext_iff]
        rw [h1, Measure.pi_pi, ← h1]
        simp only [unifFinProb, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun, ← ENNReal.inv_pow, Nat.cast_pow]
      have hpi_map : (unifFinProb (Fin n' → Fin n')).map (fun f j => EuclideanSpace.single j (b (f j) - μb)) =
          Measure.pi μs := by
        rw [← hpi_u]
        exact Measure.pi_map_pi (μ := fun _ : Fin n' => unifFinProb (Fin n'))
          (f := fun j k => EuclideanSpace.single j (b k - μb))
          (fun _ => (measurable_of_countable _).aemeasurable)
      rw [← hpi_map, Measure.map_map (by fun_prop) (measurable_of_countable _)]
      dsimp [iidEmpLaw]; congr 1; ext f i
      dsimp only [Function.comp_def, mVec]
      have hsum_apply : ∀ (s : Finset (Fin n')) (g : Fin n' → Euc n'), (∑ j ∈ s, g j) i = ∑ j ∈ s, g j i := by
        intro s g; induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => simp [Finset.sum_cons, ih]
      rw [PiLp.add_apply, hsum_apply]
      have hsingle : ∀ j : Fin n', (EuclideanSpace.single j (b (f j) - μb)) i = if i = j then b (f j) - μb else 0 :=
        fun j => by simp [EuclideanSpace.single, Pi.single_apply]
      simp_rw [hsingle]
      rw [Finset.sum_ite_eq Finset.univ i]
      simp [Finset.mem_univ]
    have hCentered : ∀ j : Fin n', (∫ x, x ∂(μs j)) = 0 := by
      intro j
      haveI := isProbabilityMeasure_unifFinProb (Fin n')
      dsimp [μs]
      change (∫ x : Euc n', id x ∂_) = 0
      rw [integral_map (measurable_of_countable _).aemeasurable aestronglyMeasurable_id,
        integral_fintype Integrable.of_finite]
      ext i
      have hsum_apply : ∀ (s : Finset (Fin n')) (g : Fin n' → Euc n'), (∑ k ∈ s, g k) i = ∑ k ∈ s, g k i := by
        intro s g; induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => simp [Finset.sum_cons, ih]
      rw [hsum_apply]
      simp only [id_eq, unifFinProb, measureReal_def, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      have hsingle : ∀ k : Fin n', (EuclideanSpace.single j (b k - μb)) i = if i = j then b k - μb else 0 :=
        fun k => by simp [EuclideanSpace.single, Pi.single_apply]
      simp_rw [hsingle]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have hn'' : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast hn'_pos
        dsimp [μb]; field_simp [hn''.ne']; ring
      · simp [hij]
    have hFourth : ∀ j : Fin n', Integrable (fun x : Euc n' => ‖x‖ ^ 4) (μs j) := fun j =>
      haveI := isProbabilityMeasure_unifFinProb (Fin n')
      (integrable_map_measure (continuous_norm.pow 4).aestronglyMeasurable
        (measurable_of_countable _).aemeasurable).mpr Integrable.of_finite
    -- Bound σ²(Z_b) ≤ 8 / n' + 8 ηtilde² ≤ 16 / n + 8 ηtilde²
    have hSigma_le : summandSigmaSq mVec μs ≤ 16 / (n : ℝ) + 8 * ηtilde ^ 2 := by
      haveI := isProbabilityMeasure_unifFinProb (Fin n')
      have hn'' : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast hn'_pos
      have hb_sq : ∑ k : Fin n', (b k) ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq b
        simp only [hb_norm, one_pow, Real.norm_eq_abs, sq_abs] at this
        exact this.symm
      set v : ℝ := (n' : ℝ)⁻¹ * ∑ k : Fin n', (b k - μb) ^ 2
      have hv_eq : v = (n' : ℝ)⁻¹ - μb ^ 2 := by
        dsimp [v]
        have hexp : ∑ k : Fin n', (b k - μb) ^ 2 = 1 - (n' : ℝ) * μb ^ 2 := by
          simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hb_sq,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hsum_b : ∑ k : Fin n', b k = (n' : ℝ) * μb := by dsimp [μb]; field_simp [hn''.ne']
          have hmid : ∑ k : Fin n', 2 * b k * μb = 2 * μb * ((n' : ℝ) * μb) := by
            rw [← hsum_b, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          linarith
        rw [hexp]; field_simp [hn''.ne']
      have hv_le : v ≤ (n' : ℝ)⁻¹ := by linarith [sq_nonneg μb]
      have hμb_abs : |μb| ≤ ηtilde := by
        dsimp [μb]
        rw [abs_div, abs_of_pos hn'', div_le_iff₀ hn'']
        calc |∑ k : Fin n', b k| ≤ ∑ k : Fin n', |b k| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : Fin n', ηtilde := Finset.sum_le_sum fun k _ => (abs_le_linfNorm hn'_pos b k).trans hb_linf
          _ = ηtilde * (n' : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      have hcov : ∑ j : Fin n', covQuad (μs j) mVec ≤ (n' : ℝ)⁻¹ := by
        have hterm : ∀ j : Fin n', covQuad (μs j) mVec = μb ^ 2 * v := by
          intro j; unfold covQuad; dsimp [μs]
          rw [integral_map (measurable_of_countable _).aemeasurable
            (by fun_prop : Continuous (fun x : Euc n' => ⟪mVec, x⟫_ℝ ^ 2)).aestronglyMeasurable,
            integral_unifFinProb]
          simp only [Fintype.card_fin, mVec, EuclideanSpace.inner_single_right, PiLp.toLp_apply, mul_pow, conj_trivial]
          rw [← Finset.sum_mul]; dsimp [v]; ring
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hμ2 : (n' : ℝ) * μb ^ 2 ≤ 1 := by
          have hv0 : 0 ≤ v := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          have h1 : μb ^ 2 ≤ (n' : ℝ)⁻¹ := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 hn''.le
          rwa [mul_inv_cancel₀ hn''.ne'] at h2
        have hmul : (n' : ℝ) * (μb ^ 2 * v) = ((n' : ℝ) * μb ^ 2) * v := by ring
        rw [hmul]
        exact (mul_le_mul_of_nonneg_right hμ2 (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans
          (by rw [one_mul]; exact hv_le)
      have hcross0 : ∑ j : Fin n', ∑ l ∈ Finset.univ.filter (fun l : Fin n' => j < l),
          covCrossTrace (μs j) (μs l) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        apply Finset.sum_eq_zero; intro l hl
        have hne : j ≠ l := ne_of_lt (Finset.mem_filter.mp hl).2
        unfold covCrossTrace; dsimp [μs]
        rw [Measure.map_prod_map (unifFinProb _) (unifFinProb _) (measurable_of_countable _) (measurable_of_countable _),
          integral_map ((measurable_of_countable _).prodMap (measurable_of_countable _)).aemeasurable
            (by fun_prop : Continuous (fun z : Euc n' × Euc n' => ⟪z.1, z.2⟫_ℝ ^ 2)).aestronglyMeasurable]
        have h0 : ∀ p : Fin n' × Fin n',
            ⟪EuclideanSpace.single j (b p.1 - μb), EuclideanSpace.single l (b p.2 - μb)⟫_ℝ ^ 2 = 0 := by
          intro p; simp [EuclideanSpace.inner_single_left, PiLp.single_apply, hne.symm]
        simp [h0]
      have h4sum : ∑ j : Fin n', ∫ x : Euc n', ‖x‖ ^ 4 ∂(μs j) ≤ 4 * ηtilde ^ 2 := by
        have hterm : ∀ j : Fin n', (∫ x : Euc n', ‖x‖ ^ 4 ∂(μs j)) ≤ 4 * ηtilde ^ 2 * v := by
          intro j; dsimp [μs]
          rw [integral_map (measurable_of_countable _).aemeasurable
              (by fun_prop : Continuous (fun x : Euc n' => ‖x‖ ^ 4)).aestronglyMeasurable,
            integral_unifFinProb]
          simp only [Fintype.card_fin, PiLp.norm_single, Real.norm_eq_abs]
          have hpt : ∀ k : Fin n', |b k - μb| ^ 4 ≤ 4 * ηtilde ^ 2 * (b k - μb) ^ 2 := by
            intro k
            have hle : |b k - μb| ≤ 2 * ηtilde := by
              have h1 := abs_sub (b k) μb
              have h2 := (abs_le_linfNorm hn'_pos b k).trans hb_linf
              linarith
            have hsq : |b k - μb| ^ 2 ≤ 4 * ηtilde ^ 2 := by
              have := pow_le_pow_left₀ (abs_nonneg _) hle 2; linarith
            calc |b k - μb| ^ 4 = |b k - μb| ^ 2 * |b k - μb| ^ 2 := by ring
              _ ≤ 4 * ηtilde ^ 2 * |b k - μb| ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
              _ = 4 * ηtilde ^ 2 * (b k - μb) ^ 2 := by rw [sq_abs]
          calc (n' : ℝ)⁻¹ * ∑ k : Fin n', |b k - μb| ^ 4
              ≤ (n' : ℝ)⁻¹ * ∑ k : Fin n', (4 * ηtilde ^ 2 * (b k - μb) ^ 2) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hpt k) (by positivity)
            _ = 4 * ηtilde ^ 2 * v := by rw [← Finset.mul_sum]; dsimp [v]; ring
        calc ∑ j : Fin n', ∫ x : Euc n', ‖x‖ ^ 4 ∂(μs j)
            ≤ ∑ _j : Fin n', (4 * ηtilde ^ 2 * v) := Finset.sum_le_sum fun j _ => hterm j
          _ = 4 * ηtilde ^ 2 * ((n' : ℝ) * v) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 4 * ηtilde ^ 2 * 1 := by
              have hnv : (n' : ℝ) * v ≤ 1 := by
                have := mul_le_mul_of_nonneg_left hv_le hn''.le
                rwa [mul_inv_cancel₀ hn''.ne'] at this
              exact mul_le_mul_of_nonneg_left hnv (by positivity)
          _ = 4 * ηtilde ^ 2 := mul_one _
      have h8n : 8 * (n' : ℝ)⁻¹ ≤ 16 / (n : ℝ) := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ hn'' hn']
        linarith
      unfold summandSigmaSq
      linarith
    have hσ_nonneg : 0 ≤ summandSigmaSq mVec μs := by
      unfold summandSigmaSq
      have ha : 0 ≤ ∑ j : Fin n', covQuad (μs j) mVec :=
        Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
      have hb : 0 ≤ ∑ j : Fin n', ∫ x : Euc n', ‖x‖ ^ 4 ∂(μs j) :=
        Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
      have hc : 0 ≤ ∑ j : Fin n', ∑ l ∈ Finset.univ.filter (fun l : Fin n' => j < l),
          covCrossTrace (μs j) (μs l) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
      linarith
    have hΔ_le_τ : (summandSigmaSq mVec μs) ^ ((1 : ℝ) / 3) +
        (12 * (4 * Real.sqrt 2 * ηtilde)) ^ ((1 : ℝ) / 3) ≤ τ := by
      have hA : (summandSigmaSq mVec μs) ^ ((1 : ℝ) / 3) ≤ τ / 2 := by
        have hle : summandSigmaSq mVec μs ≤ (τ / 2) ^ 3 := by linarith
        have hr := Real.rpow_le_rpow hσ_nonneg hle (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 3)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ τ / 2),
          show (3 : ℕ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at hr
      have hB : (12 * (4 * Real.sqrt 2 * ηtilde)) ^ ((1 : ℝ) / 3) ≤ τ / 2 := by
        simpa only [show 12 * (4 * Real.sqrt 2 * ηtilde) = 48 * Real.sqrt 2 * ηtilde by ring] using hterm_ηt
      linarith
    haveI : IsProbabilityMeasure (permOrbitLaw b) := by
      letI : MeasurableSpace (Equiv.Perm (Fin n')) := ⊤
      haveI := isProbabilityMeasure_unifFinProb (Equiv.Perm (Fin n'))
      dsimp [permOrbitLaw]
      exact ⟨by rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ]; exact measure_univ⟩
    have hb_unit : ∀ᵐ x ∂(permOrbitLaw b), ‖x‖ = 1 := by
      letI : MeasurableSpace (Equiv.Perm (Fin n')) := ⊤
      dsimp [permOrbitLaw]
      refine (MeasureTheory.ae_map_iff (measurable_of_countable _).aemeasurable
        (measurableSet_eq_fun continuous_norm.measurable measurable_const)).mpr ?_
      refine ae_of_all _ fun σ => ?_
      have hsq : ‖(WithLp.toLp 2 (fun i : Fin n' => b (σ i)) : Euc n')‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
        have h1 := Fintype.sum_equiv σ (fun i => (b (σ i)) ^ 2) (fun i => (b i) ^ 2) fun _ => rfl
        rw [h1]
        have := EuclideanSpace.norm_sq_eq b
        simp only [hb_norm, one_pow, Real.norm_eq_abs, sq_abs] at this
        exact this.symm
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin n' => b (σ i)) : Euc n')]
    have hrate_b := rate_bound_of_w2_summands hn'_pos hs0 hs1 (by positivity)
      (permOrbitLaw b) hb_unit mVec μs (fun _ => 1) hCentered hFourth
      (by rwa [hSumLaw])
      (fun r hr0 hr1 j => by simpa [μs, μb] using hCoupling n' hn'_pos b r hr0 hr1 j)
      (hΔ_le_τ.trans ((min_le_left _ _).trans (by linarith)))
    have hsum1 : (((∑ _j : Fin n', (1 : ℕ) : ℕ) : ℝ) / (n' : ℝ)) = 1 := by
      have hn'' : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast hn'_pos
      simp [div_self hn''.ne']
    rw [hsum1, one_mul, one_mul] at hrate_b
    -- Combine p_s(P_a) ≥ n^(-L) * p_s(P_b) with hrate_b
    have hpb_pos : 0 < ((permOrbitLaw b).prod (permOrbitLaw b) (conflict s)).toReal :=
      ENNReal.toReal_pos (conflict_pos_of_unit (permOrbitLaw b) hs0.le hs1 hb_unit).ne' (measure_ne_top _ _)
    have hlog_split := Real.log_le_log (mul_pos (by positivity) hpb_pos) hp_split
    rw [Real.log_mul (by positivity) hpb_pos.ne', Real.log_inv, Real.log_pow] at hlog_split
    have hn'_le_n : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n H.card
    have hcr_b_mul : -Real.log (((permOrbitLaw b).prod (permOrbitLaw b) (conflict s)).toReal) ≤
        (n : ℝ) * (gaussianRate s + (2 * gaussianRate s + 8 * rateLipConst s) * τ) + 2 * Real.log 2 := by
      unfold conflictRate at hrate_b
      have hn'' : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast hn'_pos
      have hmul := (div_le_iff₀ hn'').mp hrate_b
      have h1 : (n' : ℝ) * (gaussianRate s + (2 * gaussianRate s + 8 * rateLipConst s) *
          ((summandSigmaSq mVec μs) ^ ((1 : ℝ) / 3) + (12 * (4 * Real.sqrt 2 * ηtilde)) ^ ((1 : ℝ) / 3))) ≤
          (n : ℝ) * (gaussianRate s + (2 * gaussianRate s + 8 * rateLipConst s) * τ) := by
        have hinner : gaussianRate s + (2 * gaussianRate s + 8 * rateLipConst s) *
            ((summandSigmaSq mVec μs) ^ ((1 : ℝ) / 3) + (12 * (4 * Real.sqrt 2 * ηtilde)) ^ ((1 : ℝ) / 3)) ≤
            gaussianRate s + (2 * gaussianRate s + 8 * rateLipConst s) * τ := by
          linarith [mul_le_mul_of_nonneg_left hΔ_le_τ hCpos.le]
        exact (mul_le_mul_of_nonneg_left hinner hn''.le).trans
          (mul_le_mul_of_nonneg_right hn'_le_n (by linarith [mul_pos hCpos hτ_pos]))
      have hdiv_cancel : (2 * Real.log 2 / (n' : ℝ)) * (n' : ℝ) = 2 * Real.log 2 :=
        div_mul_cancel₀ _ hn''.ne'
      linarith only [hmul, h1, hdiv_cancel]
    have hCτ : (2 * gaussianRate s + 8 * rateLipConst s) * τ ≤ δ / 2 := by
      set C : ℝ := 2 * gaussianRate s + 8 * rateLipConst s
      have h1 : τ ≤ δ / (4 * C) := min_le_right _ _
      have hmul : C * τ ≤ C * (δ / (4 * C)) := mul_le_mul_of_nonneg_left h1 hCpos.le
      have hdiv : C * (δ / (4 * C)) = δ / 4 := by
        rw [show δ / (4 * C) = (δ / 4) / C by rw [div_div], mul_div_cancel₀ _ hCpos.ne']
      linarith only [hmul, hdiv, hδ]
    unfold conflictRate
    rw [div_le_iff₀ hn']
    have hLlog : (H.card : ℝ) * Real.log (n : ℝ) ≤ η0⁻¹ ^ 2 * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right hL_lt.le hlogn0
    have h3' : η0⁻¹ ^ 2 * Real.log (n : ℝ) + 2 * Real.log 2 ≤ (δ / 2) * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h3 hn'.le
      have : (η0⁻¹ ^ 2 * Real.log (n : ℝ) / (n : ℝ) + 2 * Real.log 2 / (n : ℝ)) * (n : ℝ) =
          η0⁻¹ ^ 2 * Real.log (n : ℝ) + 2 * Real.log 2 := by field_simp [hn'.ne']
      linarith
    have hCτn : (n : ℝ) * ((2 * gaussianRate s + 8 * rateLipConst s) * τ) ≤ (n : ℝ) * (δ / 2) :=
      mul_le_mul_of_nonneg_left hCτ hn'.le
    linarith

/-- Heavy-matching lower bound on `p_s(P̃_a)` for signed-permutation orbits:
requiring both the heavy positions AND the heavy signs to match costs `(2n)^(-L)`. -/
private theorem signedPermOrbit_heavy_split {n : ℕ} (hn : 0 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (a : Euc n) (ha : ‖a‖ = 1) (H : Finset (Fin n)) (hHlt : H.card < n) :
    let α : ℝ := ∑ i ∈ H, (a i) ^ 2
    let n' : ℕ := n - H.card
    (1 - α < (1 - s) / 2 →
      ((2 * (n : ℝ)) ^ H.card)⁻¹ ≤ ((signedPermOrbitLaw a).prod (signedPermOrbitLaw a) (conflict s)).toReal) ∧
    (∀ (hrem : (1 - s) / 2 ≤ 1 - α),
      ∃ b : Euc n', ‖b‖ = 1 ∧
        (∀ k : Fin n', ∃ i ∈ Hᶜ, b k = a i / Real.sqrt (1 - α)) ∧
        ((2 * (n : ℝ)) ^ H.card)⁻¹ * ((signedPermOrbitLaw b).prod (signedPermOrbitLaw b) (conflict s)).toReal ≤
          ((signedPermOrbitLaw a).prod (signedPermOrbitLaw a) (conflict s)).toReal) := by
  intro α n'
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnorm_sum : ∑ i : Fin n, (a i) ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq a
    simp only [ha, one_pow, Real.norm_eq_abs, sq_abs] at this
    exact this.symm
  have hcomp_sum : ∑ i ∈ Hᶜ, (a i) ^ 2 = 1 - α := by
    have h1 := Finset.sum_add_sum_compl H (fun i : Fin n => (a i) ^ 2)
    linarith
  have hHc_card : Hᶜ.card = n' := by rw [Finset.card_compl, Fintype.card_fin]
  let Sgn (m : ℕ) := (Fin m → Bool) × Equiv.Perm (Fin m)
  letI : MeasurableSpace (Fin n → Bool) := ⊤
  letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let fSgn : Sgn n → Euc n := fun p => WithLp.toLp 2 (fun i => (if p.1 i then (1 : ℝ) else -1) * a (p.2 i))
  have hp_eq : ((signedPermOrbitLaw a).prod (signedPermOrbitLaw a) (conflict s)).toReal =
      ((Fintype.card (Sgn n) : ℝ) ^ 2)⁻¹ *
        ((Finset.univ.filter fun p : Sgn n × Sgn n => s < ⟪fSgn p.1, fSgn p.2⟫_ℝ).card : ℝ) := by
    dsimp [signedPermOrbitLaw]
    rw [Measure.map_prod_map (unifFinProb _) (unifFinProb _) (measurable_of_countable _) (measurable_of_countable _)]
    have hprod_u : (unifFinProb (Sgn n)).prod (unifFinProb (Sgn n)) = unifFinProb (Sgn n × Sgn n) := by
      refine Measure.ext_of_singleton fun p => ?_
      rw [show ({p} : Set _) = {p.1} ×ˢ {p.2} by ext q; simp [Prod.ext_iff], Measure.prod_prod]
      simp [unifFinProb, Fintype.card_prod, ENNReal.mul_inv]
    rw [hprod_u]
    classical
    have hconf : MeasurableSet (conflict s : Set (Euc n × Euc n)) :=
      (continuous_inner : Continuous (fun z : Euc n × Euc n => ⟪z.1, z.2⟫_ℝ)).measurable measurableSet_Ioi
    change ((unifFinProb _).map (Prod.map fSgn fSgn) (conflict s)).toReal = _
    rw [unifFinProb_map_apply (Prod.map fSgn fSgn) hconf]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      Fintype.card_prod, Nat.cast_mul, ← sq]
    rfl
  let eHc : Fin n' ≃ {i : Fin n // i ∈ Hᶜ} :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe]; rfl : Fintype.card {i : Fin n // i ∈ Hᶜ} = n')).symm
  let liftPerm : Equiv.Perm (Fin n') → Equiv.Perm (Fin n) := fun τ =>
    { toFun := fun i => if hi : i ∈ Hᶜ then (eHc (τ (eHc.symm ⟨i, hi⟩))).1 else i
      invFun := fun i => if hi : i ∈ Hᶜ then (eHc (τ.symm (eHc.symm ⟨i, hi⟩))).1 else i
      left_inv := fun i => by by_cases hi : i ∈ Hᶜ <;> simp [hi, (eHc _).2]
      right_inv := fun i => by by_cases hi : i ∈ Hᶜ <;> simp [hi, (eHc _).2] }
  have hlift_inj : Function.Injective liftPerm := by
    intro τ₁ τ₂ heq; refine Equiv.ext fun k => ?_
    have h := congrArg (fun σ : Equiv.Perm (Fin n) => σ (eHc k).1) heq
    dsimp [liftPerm] at h
    simp only [(eHc k).2, ↓reduceDIte, Equiv.symm_apply_apply] at h
    exact eHc.injective (Subtype.ext h)
  -- Given p1 = (ε1, π) ∈ Sgn n and q = (δ, τ) ∈ Sgn n', define p2 = (ε2, liftPerm τ * π)
  -- where ε2 i = ε1 i if π i ∈ H, else (if δ k then ε1 i else !(ε1 i)) for π i = eHc k!
  let combineSgn : Sgn n → Sgn n' → Sgn n := fun p q =>
    (fun i => if hi : p.2 i ∈ Hᶜ then Bool.xor (p.1 i) (!(q.1 (eHc.symm ⟨p.2 i, hi⟩))) else p.1 i,
     liftPerm q.2 * p.2)
  have hcomb_inj : ∀ p : Sgn n, Function.Injective (combineSgn p) := by
    intro p q₁ q₂ heq
    have hperm : liftPerm q₁.2 * p.2 = liftPerm q₂.2 * p.2 := congrArg Prod.snd heq
    have hq2 : q₁.2 = q₂.2 := hlift_inj (mul_right_cancel hperm)
    have hq1 : q₁.1 = q₂.1 := by
      ext k
      have h := congrFun (congrArg Prod.fst heq) (p.2.symm (eHc k).1)
      dsimp [combineSgn] at h
      simp only [Equiv.apply_symm_apply, (eHc k).2, ↓reduceDIte, Equiv.symm_apply_apply] at h
      cases hp1 : p.1 (p.2.symm (eHc k).1) <;> cases hq1k : q₁.1 k <;> cases hq2k : q₂.1 k <;> simp_all
    exact Prod.ext hq1 hq2
  have hinner_comb : ∀ (p : Sgn n) (q : Sgn n'),
      ⟪fSgn p, fSgn (combineSgn p q)⟫_ℝ =
        α + ∑ k : Fin n', (if q.1 k then (1 : ℝ) else -1) * a (eHc k).1 * a (eHc (q.2 k)).1 := by
    intro p q
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [fSgn, combineSgn, star_trivial, Equiv.Perm.mul_apply]
    have hsign_prod : ∀ (b1 b2 : Bool),
        (if b1 then (1 : ℝ) else -1) * (if Bool.xor b1 (!b2) then (1 : ℝ) else -1) =
        if b2 then (1 : ℝ) else -1 := by
      intro b1 b2; cases b1 <;> cases b2 <;> norm_num
    have hterm_eq : ∀ i : Fin n,
        ((if (if hi : p.2 i ∈ Hᶜ then Bool.xor (p.1 i) (!(q.1 (eHc.symm ⟨p.2 i, hi⟩))) else p.1 i)
            then (1 : ℝ) else -1) * a (liftPerm q.2 (p.2 i))) *
        ((if p.1 i then (1 : ℝ) else -1) * a (p.2 i)) =
        if hi : p.2 i ∈ Hᶜ then
          (if q.1 (eHc.symm ⟨p.2 i, hi⟩) then (1 : ℝ) else -1) * a (p.2 i) * a (liftPerm q.2 (p.2 i))
        else (a (p.2 i)) ^ 2 := by
      intro i
      by_cases hi : p.2 i ∈ Hᶜ
      · simp only [hi, ↓reduceDIte]
        calc ((if Bool.xor (p.1 i) (!(q.1 (eHc.symm ⟨p.2 i, hi⟩))) then (1 : ℝ) else -1) * a (liftPerm q.2 (p.2 i))) *
              ((if p.1 i then (1 : ℝ) else -1) * a (p.2 i))
            = ((if p.1 i then (1 : ℝ) else -1) * (if Bool.xor (p.1 i) (!(q.1 (eHc.symm ⟨p.2 i, hi⟩))) then (1 : ℝ) else -1)) *
                a (p.2 i) * a (liftPerm q.2 (p.2 i)) := by ring
          _ = _ := by rw [hsign_prod]
      · simp only [hi, ↓reduceDIte]
        have hl : liftPerm q.2 (p.2 i) = p.2 i := by dsimp [liftPerm]; simp [hi]
        rw [hl]
        cases p.1 i
        · simp only [Bool.false_eq_true, ↓reduceIte]; ring
        · simp only [↓reduceIte]; ring
    simp_rw [hterm_eq]
    have hreidx : ∑ i : Fin n, (if hi : p.2 i ∈ Hᶜ then
          (if q.1 (eHc.symm ⟨p.2 i, hi⟩) then (1 : ℝ) else -1) * a (p.2 i) * a (liftPerm q.2 (p.2 i))
        else (a (p.2 i)) ^ 2) =
        ∑ j : Fin n, (if hj : j ∈ Hᶜ then
          (if q.1 (eHc.symm ⟨j, hj⟩) then (1 : ℝ) else -1) * a j * a (liftPerm q.2 j)
        else (a j) ^ 2) :=
      Fintype.sum_equiv p.2 _ _ fun _ => rfl
    rw [hreidx, ← Finset.sum_add_sum_compl H]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ∉ Hᶜ := by simpa using hj
      simp [hj']
    · have hsub : ∑ j ∈ Hᶜ, (if hj : j ∈ Hᶜ then
          (if q.1 (eHc.symm ⟨j, hj⟩) then (1 : ℝ) else -1) * a j * a (liftPerm q.2 j)
        else (a j) ^ 2) =
        ∑ x : {j : Fin n // j ∈ Hᶜ},
          (if q.1 (eHc.symm x) then (1 : ℝ) else -1) * a x.1 * a (liftPerm q.2 x.1) := by
        calc ∑ j ∈ Hᶜ, (if hj : j ∈ Hᶜ then
              (if q.1 (eHc.symm ⟨j, hj⟩) then (1 : ℝ) else -1) * a j * a (liftPerm q.2 j)
            else (a j) ^ 2)
            = ∑ x : {j : Fin n // j ∈ Hᶜ}, (if hj : x.1 ∈ Hᶜ then
                (if q.1 (eHc.symm ⟨x.1, hj⟩) then (1 : ℝ) else -1) * a x.1 * a (liftPerm q.2 x.1)
              else (a x.1) ^ 2) := Finset.sum_subtype Hᶜ (fun _ => Iff.rfl) _
          _ = _ := Finset.sum_congr rfl fun x _ => by simp [x.2]
      rw [hsub]
      refine (Fintype.sum_equiv eHc _ _ fun k => ?_).symm
      dsimp [liftPerm]; simp [(eHc k).2]
  -- Card bound: |Sgn n'| / |Sgn n| = (2^n' * n'!) / (2^n * n!) ≥ (2n)^(-H.card)
  have hcard_ratio : ((2 * (n : ℝ)) ^ H.card)⁻¹ ≤
      (Fintype.card (Sgn n') : ℝ) / (Fintype.card (Sgn n) : ℝ) := by
    have hc_eq : ∀ m : ℕ, (Fintype.card (Sgn m) : ℝ) = (2 : ℝ) ^ m * (m.factorial : ℝ) := fun m => by
      simp [Sgn, Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
    rw [hc_eq n', hc_eq n]
    have hfact : n.factorial ≤ n'.factorial * n ^ H.card := by
      have hrec : ∀ L : ℕ, L ≤ n → n.factorial ≤ (n - L).factorial * n ^ L := by
        intro L; induction L with
        | zero => intro _; simp
        | succ L ih =>
          intro hL; have h1 := ih (by omega)
          have hsub : n - L = (n - (L + 1)) + 1 := by omega
          rw [hsub, Nat.factorial_succ] at h1
          calc n.factorial ≤ (n - (L + 1) + 1) * (n - (L + 1)).factorial * n ^ L := h1
            _ ≤ n * (n - (L + 1)).factorial * n ^ L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
            _ = (n - (L + 1)).factorial * n ^ (L + 1) := by ring
      exact hrec H.card hHlt.le
    have hpow2 : (2 : ℝ) ^ n = (2 : ℝ) ^ n' * (2 : ℝ) ^ H.card := by
      rw [← pow_add, show n' + H.card = n by omega]
    have hmul : (2 : ℝ) ^ n * (n.factorial : ℝ) ≤
        ((2 : ℝ) ^ n' * (n'.factorial : ℝ)) * (2 * (n : ℝ)) ^ H.card := by
      rw [hpow2, mul_pow]
      have hfc : (n.factorial : ℝ) ≤ (n'.factorial : ℝ) * (n : ℝ) ^ H.card := by exact_mod_cast hfact
      have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ n' * (2 : ℝ) ^ H.card := by positivity
      have := mul_le_mul_of_nonneg_left hfc h2pos
      linarith
    have hden : 0 < (2 : ℝ) ^ n * (n.factorial : ℝ) := by positivity [Nat.factorial_pos n]
    have hpow : 0 < (2 * (n : ℝ)) ^ H.card := by positivity
    rw [inv_eq_one_div, div_le_div_iff₀ hpow hden]
    linarith
  constructor
  · intro hsmall
    rw [hp_eq]
    have hin_conf : ∀ (p : Sgn n) (q : Sgn n'), s < ⟪fSgn p, fSgn (combineSgn p q)⟫_ℝ := by
      intro p q
      rw [hinner_comb p q]
      have hcs : |∑ k : Fin n', (if q.1 k then (1 : ℝ) else -1) * a (eHc k).1 * a (eHc (q.2 k)).1| ≤ 1 - α := by
        have htri := Finset.abs_sum_le_sum_abs (s := (Finset.univ : Finset (Fin n')))
          (f := fun k => (if q.1 k then (1 : ℝ) else -1) * a (eHc k).1 * a (eHc (q.2 k)).1)
        have h2ab : ∑ k : Fin n', |(if q.1 k then (1 : ℝ) else -1) * a (eHc k).1 * a (eHc (q.2 k)).1| ≤
            (1 / 2 : ℝ) * (∑ k : Fin n', (a (eHc k).1) ^ 2 + ∑ k : Fin n', (a (eHc (q.2 k)).1) ^ 2) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          have habs1 : |(if q.1 k then (1 : ℝ) else -1)| = 1 := by cases q.1 k <;> norm_num
          rw [abs_mul, abs_mul, habs1, one_mul]
          nlinarith [sq_nonneg (|a (eHc k).1| - |a (eHc (q.2 k)).1|), sq_abs (a (eHc k).1), sq_abs (a (eHc (q.2 k)).1)]
        have hsum1 : ∑ k : Fin n', (a (eHc k).1) ^ 2 = 1 - α := by
          rw [← hcomp_sum]
          exact (Fintype.sum_equiv eHc _ _ fun _ => rfl).trans
            (Finset.sum_subtype Hᶜ (fun _ => Iff.rfl) (fun j => (a j) ^ 2)).symm
        have hsum2 : ∑ k : Fin n', (a (eHc (q.2 k)).1) ^ 2 = 1 - α := by
          rw [← hsum1]; exact Fintype.sum_equiv q.2 _ _ fun _ => rfl
        linarith
      linarith [(abs_le.mp hcs).1]
    have hcard_ge : Fintype.card (Sgn n) * Fintype.card (Sgn n') ≤
        (Finset.univ.filter fun p : Sgn n × Sgn n => s < ⟪fSgn p.1, fSgn p.2⟫_ℝ).card := by
      have h := Finset.card_le_card_of_injOn
        (f := fun x : Sgn n × Sgn n' => (x.1, combineSgn x.1 x.2))
        (s := (Finset.univ : Finset (Sgn n × Sgn n')))
        (t := Finset.univ.filter fun p : Sgn n × Sgn n => s < ⟪fSgn p.1, fSgn p.2⟫_ℝ)
        (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin_conf x.1 x.2⟩)
        (fun x₁ _ x₂ _ heq => by
          obtain ⟨h1, h2⟩ := Prod.mk.inj heq
          rw [h1] at h2; exact Prod.ext h1 (hcomb_inj x₂.1 h2))
      simpa [Fintype.card_prod] using h
    have hcr : (Fintype.card (Sgn n) : ℝ) * (Fintype.card (Sgn n') : ℝ) ≤
        ((Finset.univ.filter fun p : Sgn n × Sgn n => s < ⟪fSgn p.1, fSgn p.2⟫_ℝ).card : ℝ) := by
      exact_mod_cast hcard_ge
    have hpos : (0 : ℝ) < (Fintype.card (Sgn n) : ℝ) := by exact_mod_cast Fintype.card_pos
    calc ((2 * (n : ℝ)) ^ H.card)⁻¹
        ≤ (Fintype.card (Sgn n') : ℝ) / (Fintype.card (Sgn n) : ℝ) := hcard_ratio
      _ = ((Fintype.card (Sgn n) : ℝ) ^ 2)⁻¹ * ((Fintype.card (Sgn n) : ℝ) * (Fintype.card (Sgn n') : ℝ)) := by
          field_simp [hpos.ne']
      _ ≤ ((Fintype.card (Sgn n) : ℝ) ^ 2)⁻¹ * _ := mul_le_mul_of_nonneg_left hcr (by positivity)
  · intro hrem
    have hrem_pos : 0 < 1 - α := by linarith
    let b : Euc n' := WithLp.toLp 2 (fun k : Fin n' => a (eHc k).1 / Real.sqrt (1 - α))
    have hb_norm : ‖b‖ = 1 := by
      have hsq : ‖b‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [b, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hrem_pos.le]
        rw [← Finset.sum_div]
        have hsum1 : ∑ k : Fin n', (a (eHc k).1) ^ 2 = 1 - α := by
          rw [← hcomp_sum]
          exact (Fintype.sum_equiv eHc _ _ fun _ => rfl).trans
            (Finset.sum_subtype Hᶜ (fun _ => Iff.rfl) (fun j => (a j) ^ 2)).symm
        rw [hsum1, div_self hrem_pos.ne']
      nlinarith [norm_nonneg b]
    refine ⟨b, hb_norm, fun k => ⟨(eHc k).1, (eHc k).2, rfl⟩, ?_⟩
    letI : MeasurableSpace (Fin n' → Bool) := ⊤
    letI : MeasurableSpace (Equiv.Perm (Fin n')) := ⊤
    let gSgn : Sgn n' → Euc n' := fun p => WithLp.toLp 2 (fun k => (if p.1 k then (1 : ℝ) else -1) * b (p.2 k))
    have hpb_eq : ((signedPermOrbitLaw b).prod (signedPermOrbitLaw b) (conflict s)).toReal =
        ((Fintype.card (Sgn n') : ℝ) ^ 2)⁻¹ *
          ((Finset.univ.filter fun p : Sgn n' × Sgn n' => s < ⟪gSgn p.1, gSgn p.2⟫_ℝ).card : ℝ) := by
      dsimp [signedPermOrbitLaw]
      rw [Measure.map_prod_map (unifFinProb _) (unifFinProb _) (measurable_of_countable _) (measurable_of_countable _)]
      have hprod_u : (unifFinProb (Sgn n')).prod (unifFinProb (Sgn n')) = unifFinProb (Sgn n' × Sgn n') := by
        refine Measure.ext_of_singleton fun p => ?_
        rw [show ({p} : Set _) = {p.1} ×ˢ {p.2} by ext q; simp [Prod.ext_iff], Measure.prod_prod]
        simp [unifFinProb, Fintype.card_prod, ENNReal.mul_inv]
      rw [hprod_u]
      classical
      have hconf : MeasurableSet (conflict s : Set (Euc n' × Euc n')) :=
        (continuous_inner : Continuous (fun z : Euc n' × Euc n' => ⟪z.1, z.2⟫_ℝ)).measurable measurableSet_Ioi
      change ((unifFinProb _).map (Prod.map gSgn gSgn) (conflict s)).toReal = _
      rw [unifFinProb_map_apply (Prod.map gSgn gSgn) hconf]
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
        Fintype.card_prod, Nat.cast_mul, ← sq]
      rfl
    let goodQ : Finset (Sgn n') := Finset.univ.filter fun q => s < ⟪b, gSgn q⟫_ℝ
    have hcount_b : (Finset.univ.filter fun p : Sgn n' × Sgn n' => s < ⟪gSgn p.1, gSgn p.2⟫_ℝ).card =
        Fintype.card (Sgn n') * goodQ.card := by
      have hbij : (Finset.univ.filter fun p : Sgn n' × Sgn n' => s < ⟪gSgn p.1, gSgn p.2⟫_ℝ).card =
          ((Finset.univ : Finset (Sgn n')) ×ˢ goodQ).card := by
        -- Bijection (p1, p2) ↦ (p1, (fun k => !(xor (p1.1 (p1.2.symm k)) (p2.1 (p1.2.symm k))), p2.2 * p1.2⁻¹))
        let toQ : Sgn n' → Sgn n' → Sgn n' := fun p1 p2 =>
          (fun k => !(Bool.xor (p1.1 (p1.2.symm k)) (p2.1 (p1.2.symm k))), p2.2 * p1.2⁻¹)
        let fromQ : Sgn n' → Sgn n' → Sgn n' := fun p1 q =>
          (fun i => Bool.xor (p1.1 i) (!(q.1 (p1.2 i))), q.2 * p1.2)
        have hinner_eq : ∀ p1 p2 : Sgn n', ⟪b, gSgn (toQ p1 p2)⟫_ℝ = ⟪gSgn p1, gSgn p2⟫_ℝ := by
          intro p1 p2
          rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct]
          simp only [gSgn, toQ, star_trivial, Equiv.Perm.mul_apply]
          refine (Fintype.sum_equiv p1.2 _ _ fun i => ?_).symm
          simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          cases h1 : p1.1 i <;> cases h2 : p2.1 i
          · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Bool.bne_false, Bool.not_false]; ring
          · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Bool.bne_true, Bool.not_false, Bool.not_true]; ring
          · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Bool.bne_false, Bool.not_true]; ring
          · simp only [h1, h2, ↓reduceIte, Bool.bne_true, Bool.not_true, Bool.not_false]; ring
        refine Finset.card_bij (fun p _ => (p.1, toQ p.1 p.2)) ?_ ?_ ?_
        · intro p hp
          have hlt := (Finset.mem_filter.mp hp).2
          refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          linarith [hinner_eq p.1 p.2]
        · intro p₁ _ p₂ _ heq
          obtain ⟨h1, h2⟩ := Prod.mk.inj heq
          rw [h1] at h2
          have hp2 : p₁.2.2 = p₂.2.2 := mul_right_cancel (congrArg Prod.snd h2)
          have hp1 : p₁.2.1 = p₂.2.1 := by
            ext i
            have hi := congrFun (congrArg Prod.fst h2) (p₂.1.2 i)
            dsimp [toQ] at hi; simp only [Equiv.symm_apply_apply] at hi
            cases h1' : p₂.1.1 i <;> cases h2' : p₁.2.1 i <;> cases h3' : p₂.2.1 i <;> simp_all
          exact Prod.ext h1 (Prod.ext hp1 hp2)
        · intro x hx
          have hlt := (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).2
          have hinv : toQ x.1 (fromQ x.1 x.2) = x.2 := by
            ext k
            · dsimp [toQ, fromQ]; simp only [Equiv.apply_symm_apply]
              cases x.1.1 (x.1.2.symm k) <;> cases x.2.1 k <;> rfl
            · dsimp [toQ, fromQ]; simp
          refine ⟨(x.1, fromQ x.1 x.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [hinv]⟩
          rw [← hinner_eq, hinv]; exact hlt
      rw [hbij, Finset.card_product, Finset.card_univ]
    have hcount_a : Fintype.card (Sgn n) * goodQ.card ≤
        (Finset.univ.filter fun p : Sgn n × Sgn n => s < ⟪fSgn p.1, fSgn p.2⟫_ℝ).card := by
      have h := Finset.card_le_card_of_injOn
        (f := fun x : Sgn n × Sgn n' => (x.1, combineSgn x.1 x.2))
        (s := (Finset.univ : Finset (Sgn n)) ×ˢ goodQ)
        (t := Finset.univ.filter fun p : Sgn n × Sgn n => s < ⟪fSgn p.1, fSgn p.2⟫_ℝ)
        (fun x hx => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hlt := (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).2
          rw [hinner_comb x.1 x.2]
          have hscale : ∑ k : Fin n', (if x.2.1 k then (1 : ℝ) else -1) * a (eHc k).1 * a (eHc (x.2.2 k)).1 =
              (1 - α) * ⟪b, gSgn x.2⟫_ℝ := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [b, gSgn, star_trivial]
            have hsq : Real.sqrt (1 - α) ^ 2 = 1 - α := Real.sq_sqrt hrem_pos.le
            field_simp [Real.sqrt_pos.mpr hrem_pos |>.ne']
            rw [hsq]
          rw [hscale]
          have hα0 : 0 ≤ α := Finset.sum_nonneg fun _ _ => sq_nonneg _
          nlinarith [hα0, hrem_pos, hs1, hlt])
        (fun x₁ _ x₂ _ heq => by
          obtain ⟨h1, h2⟩ := Prod.mk.inj heq
          rw [h1] at h2; exact Prod.ext h1 (hcomb_inj x₂.1 h2))
      simpa [Finset.card_product, Finset.card_univ] using h
    rw [hp_eq, hpb_eq, hcount_b]
    push_cast
    have hpos : (0 : ℝ) < (Fintype.card (Sgn n) : ℝ) := by exact_mod_cast Fintype.card_pos
    have hpos' : (0 : ℝ) < (Fintype.card (Sgn n') : ℝ) := by exact_mod_cast Fintype.card_pos
    have hca_real : (Fintype.card (Sgn n) : ℝ) * (goodQ.card : ℝ) ≤
        ((Finset.univ.filter fun p : Sgn n × Sgn n => s < ⟪fSgn p.1, fSgn p.2⟫_ℝ).card : ℝ) := by
      exact_mod_cast hcount_a
    calc ((2 * (n : ℝ)) ^ H.card)⁻¹ *
          (((Fintype.card (Sgn n') : ℝ) ^ 2)⁻¹ * ((Fintype.card (Sgn n') : ℝ) * (goodQ.card : ℝ)))
        = ((2 * (n : ℝ)) ^ H.card)⁻¹ * ((goodQ.card : ℝ) / (Fintype.card (Sgn n') : ℝ)) := by
            congr 1; field_simp [hpos'.ne']
      _ ≤ ((Fintype.card (Sgn n') : ℝ) / (Fintype.card (Sgn n) : ℝ)) *
            ((goodQ.card : ℝ) / (Fintype.card (Sgn n') : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_ratio (div_nonneg (Nat.cast_nonneg _) hpos'.le)
      _ = ((Fintype.card (Sgn n) : ℝ) ^ 2)⁻¹ * ((Fintype.card (Sgn n) : ℝ) * (goodQ.card : ℝ)) := by
            field_simp [hpos.ne', hpos'.ne']
      _ ≤ ((Fintype.card (Sgn n) : ℝ) ^ 2)⁻¹ * _ := mul_le_mul_of_nonneg_left hca_real (inv_nonneg.mpr (sq_nonneg _))

/-- **Theorem 3(a) (Unconditional Uniform Signed-Permutation-Orbit Barrier):**
The identical uniform barrier holds for all signed-permutation orbits `P̃_a`:
`limsup_{n→∞} sup_{a ∈ S^{n-1}} (-n⁻¹ log p_s(P̃_a)) ≤ I(s)`. -/
theorem theorem_3a_signed_perm_orbit_barrier {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hCoupling : SignedEmpCoordCouplingProp) :
    ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      ∀ a : Euc n, ‖a‖ = 1 → conflictRate n s (signedPermOrbitLaw a) ≤ gaussianRate s + δ := by
  intro δ hδ
  have hIs0 : 0 ≤ gaussianRate s := by
    dsimp [gaussianRate]
    have ha : 0 < 1 - s ^ 2 := by nlinarith
    have hb : 1 - s ^ 2 ≤ 1 := by nlinarith
    nlinarith [Real.log_nonpos ha.le hb]
  have hLs0 : 0 < rateLipConst s := by
    dsimp [rateLipConst]
    have : 0 < 1 - s := sub_pos.mpr hs1
    have : 0 < 3 + s := by linarith
    positivity
  have hCpos : 0 < 2 * gaussianRate s + 8 * rateLipConst s := by linarith
  set τ : ℝ := min ((1 - s) / 16) (δ / (4 * (2 * gaussianRate s + 8 * rateLipConst s)))
  have hτ_pos : 0 < τ := lt_min (by linarith) (by positivity)
  set ηtilde : ℝ := min ((τ / 2) ^ 3 / 100) (1 / 2)
  have hηt_pos : 0 < ηtilde := lt_min (by positivity) (by norm_num)
  have hηt_le1 : ηtilde ≤ 1 := (min_le_right _ _).trans (by norm_num)
  set η0 : ℝ := ηtilde * Real.sqrt ((1 - s) / 2)
  have hη0_pos : 0 < η0 := mul_pos hηt_pos (Real.sqrt_pos.mpr (by linarith))
  have hterm_ηt : (48 * Real.sqrt 2 * ηtilde) ^ ((1 : ℝ) / 3) ≤ τ / 2 := by
    have hsqrt2 : Real.sqrt 2 < 2 := by
      have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 2) (show (2 : ℝ) < 2 ^ 2 by norm_num)
      simpa using this
    have h1 : 48 * Real.sqrt 2 * ηtilde ≤ (τ / 2) ^ 3 := by
      have hle : ηtilde ≤ (τ / 2) ^ 3 / 100 := min_le_left _ _
      nlinarith
    have hr := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 3)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ τ / 2),
      show (3 : ℕ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at hr
  have h2ηt : 2 * ηtilde ^ 2 ≤ (τ / 2) ^ 3 := by
    have hle : ηtilde ≤ (τ / 2) ^ 3 / 100 := min_le_left _ _
    have hsq : ηtilde ^ 2 ≤ ηtilde := by nlinarith
    linarith
  have hlarge1 : ∀ᶠ n : ℕ in atTop, 2 * η0⁻¹ ^ 2 < (n : ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * η0⁻¹ ^ 2)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN.trans_le (by exact_mod_cast hn)
  have hlarge3 : ∀ᶠ n : ℕ in atTop,
      η0⁻¹ ^ 2 * Real.log (2 * (n : ℝ)) / (n : ℝ) + 2 * Real.log 2 / (n : ℝ) ≤ δ / 2 := by
    have hlog_n : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (by
        have hsq : Tendsto (fun n : ℕ => 2 * (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 (2 * 0)) :=
          tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
        simpa [div_eq_mul_inv] using hsq)
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (by positivity)
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hsr : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn'
        have hlog_sq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
          rw [show (2 : ℝ) * Real.log (Real.sqrt (n : ℝ)) = ((2 : ℕ) : ℝ) * Real.log (Real.sqrt (n : ℝ)) by norm_num,
            ← Real.log_pow, Real.sq_sqrt hn'.le]
        have hle : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) :=
          (Real.log_le_sub_one_of_pos hsr).trans (by linarith)
        rw [hlog_sq, ← div_eq_mul_inv, div_le_div_iff₀ hn' hsr]
        nlinarith [Real.mul_self_sqrt hn'.le]
    have hinv_n : Tendsto (fun n : ℕ => (η0⁻¹ ^ 2 * Real.log 2 + 2 * Real.log 2) / (n : ℝ)) atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ => (η0⁻¹ ^ 2 * Real.log 2 + 2 * Real.log 2) * ((n : ℝ))⁻¹)
          atTop (𝓝 ((η0⁻¹ ^ 2 * Real.log 2 + 2 * Real.log 2) * 0)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa [div_eq_mul_inv] using h
    have hsum : Tendsto (fun n : ℕ => η0⁻¹ ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) +
        (η0⁻¹ ^ 2 * Real.log 2 + 2 * Real.log 2) / (n : ℝ)) atTop (𝓝 0) := by
      have h1 := (hlog_n.const_mul (η0⁻¹ ^ 2)).add hinv_n
      simpa using h1
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      hsum.eventually (eventually_lt_nhds (by positivity : 0 < δ / 2))] with n hn hlt
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [Real.log_mul (by norm_num) hn'.ne']
    have heq : η0⁻¹ ^ 2 * (Real.log 2 + Real.log (n : ℝ)) / (n : ℝ) + 2 * Real.log 2 / (n : ℝ) =
        η0⁻¹ ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) + (η0⁻¹ ^ 2 * Real.log 2 + 2 * Real.log 2) / (n : ℝ) := by
      ring
    linarith
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlarge1, hlarge3] with n hn h1 h3
  intro a ha
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  let H : Finset (Fin n) := Finset.univ.filter fun i : Fin n => η0 < |a i|
  have hL_lt : (H.card : ℝ) < η0⁻¹ ^ 2 := by
    have hnorm : ∑ i : Fin n, (a i) ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq a
      simp only [ha, one_pow, Real.norm_eq_abs, sq_abs] at this
      exact this.symm
    by_cases hH0 : H.card = 0
    · rw [hH0, Nat.cast_zero]; positivity
    · have hHne : H.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hH0)
      have hlt : (H.card : ℝ) * η0 ^ 2 < 1 := by
        calc (H.card : ℝ) * η0 ^ 2 = ∑ _i ∈ H, η0 ^ 2 := by simp
          _ < ∑ i ∈ H, (a i) ^ 2 := Finset.sum_lt_sum_of_nonempty hHne fun i hi => by
              have hl : η0 < |a i| := (Finset.mem_filter.mp hi).2
              simpa [sq_abs] using pow_lt_pow_left₀ hl hη0_pos.le (by decide : (2 : ℕ) ≠ 0)
          _ ≤ 1 := by rw [← hnorm]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H) fun _ _ _ => sq_nonneg _
      rw [inv_pow, ← one_div, lt_div_iff₀ (sq_pos_of_pos hη0_pos)]; exact hlt
  have hHlt : H.card < n := by
    have : (H.card : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  set n' : ℕ := n - H.card
  have hn'_pos : 0 < n' := by omega
  set α : ℝ := ∑ i ∈ H, (a i) ^ 2
  obtain ⟨hCase1, hCase2⟩ := signedPermOrbit_heavy_split hn0 hs0 hs1 a ha H hHlt
  have hlog2n0 : 0 ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_nonneg (by have h2n : (2 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn); linarith)
  by_cases hrem : 1 - α < (1 - s) / 2
  · have hp := hCase1 hrem
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < ((2 * (n : ℝ)) ^ H.card)⁻¹) hp
    rw [Real.log_inv, Real.log_pow] at hlog
    unfold conflictRate
    have hcr : -Real.log (((signedPermOrbitLaw a).prod (signedPermOrbitLaw a) (conflict s)).toReal) / (n : ℝ) ≤
        (H.card : ℝ) * Real.log (2 * (n : ℝ)) / (n : ℝ) := by
      rw [div_le_div_iff_of_pos_right hn']; linarith
    have hLlog : (H.card : ℝ) * Real.log (2 * (n : ℝ)) / (n : ℝ) ≤ η0⁻¹ ^ 2 * Real.log (2 * (n : ℝ)) / (n : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hL_lt.le hlog2n0) hn'.le
    have hlog2 : 0 ≤ 2 * Real.log 2 / (n : ℝ) := div_nonneg (by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]) hn'.le
    linarith
  · push Not at hrem
    obtain ⟨b, hb_norm, hb_coords, hp_split⟩ := hCase2 hrem
    have hb_linf : linfNorm hn'_pos b ≤ ηtilde := by
      unfold linfNorm; refine Finset.sup'_le _ _ fun k _ => ?_
      obtain ⟨i, hi, hbk⟩ := hb_coords k
      have hai : |a i| ≤ η0 := not_lt.mp fun hlt => (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      rw [hbk, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by linarith))]
      calc |a i| / Real.sqrt (1 - α)
          ≤ η0 / Real.sqrt (1 - α) := div_le_div_of_nonneg_right hai (Real.sqrt_nonneg _)
        _ ≤ η0 / Real.sqrt ((1 - s) / 2) := div_le_div_of_nonneg_left hη0_pos.le (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt hrem)
        _ = ηtilde := by dsimp [η0]; exact mul_div_cancel_right₀ ηtilde (Real.sqrt_pos.mpr (by linarith)).ne'
    have hW2_b := hasW2SqLe_mono (lemma_2_signed_perm_w2_coupling hn'_pos b hb_norm)
      (mul_le_mul_of_nonneg_left hb_linf (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt 2))
    letI : Nonempty (Fin n') := ⟨⟨0, hn'_pos⟩⟩
    letI : MeasurableSpace (Bool × Fin n') := ⊤
    let μs : Fin n' → Measure (Euc n') :=
      fun j => (unifFinProb (Bool × Fin n')).map (fun p => EuclideanSpace.single j ((if p.1 then (1 : ℝ) else -1) * b p.2))
    have : ∀ j, IsProbabilityMeasure (μs j) := fun j =>
      letI := isProbabilityMeasure_unifFinProb (Bool × Fin n')
      ⟨by rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ]; exact measure_univ⟩
    have hSumLaw : (Measure.pi μs).map (fun u : Fin n' → Euc n' => (0 : Euc n') + ∑ j : Fin n', u j) =
        signedIidEmpLaw hn'_pos b := by
      haveI := isProbabilityMeasure_unifFinProb (Bool × Fin n')
      letI : MeasurableSpace (Fin n' → Bool) := ⊤
      letI : MeasurableSpace (Fin n') := ⊤
      have hpi_u : Measure.pi (fun _ : Fin n' => unifFinProb (Bool × Fin n')) = unifFinProb (Fin n' → Bool × Fin n') := by
        refine Measure.ext_of_singleton fun f => ?_
        have h1 : ({f} : Set (Fin n' → Bool × Fin n')) = Set.univ.pi (fun j => {f j}) := by ext g; simp [funext_iff]
        rw [h1, Measure.pi_pi, ← h1]
        simp only [unifFinProb, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun, ← ENNReal.inv_pow, Nat.cast_pow]
      have hpi_map : (unifFinProb (Fin n' → Bool × Fin n')).map
          (fun f j => EuclideanSpace.single j ((if (f j).1 then (1 : ℝ) else -1) * b (f j).2)) = Measure.pi μs := by
        rw [← hpi_u]
        exact Measure.pi_map_pi (μ := fun _ : Fin n' => unifFinProb (Bool × Fin n'))
          (f := fun j p => EuclideanSpace.single j ((if p.1 then (1 : ℝ) else -1) * b p.2))
          (fun _ => (measurable_of_countable _).aemeasurable)
      rw [← hpi_map, Measure.map_map (by fun_prop) (measurable_of_countable _)]
      -- Equiv (Fin n' → Bool × Fin n') ≃ (Fin n' → Bool) × (Fin n' → Fin n')
      let eProd : (Fin n' → Bool × Fin n') ≃ (Fin n' → Bool) × (Fin n' → Fin n') :=
        { toFun := fun f => (fun j => (f j).1, fun j => (f j).2)
          invFun := fun p j => (p.1 j, p.2 j)
          left_inv := fun f => by ext j <;> rfl
          right_inv := fun p => by apply Prod.ext <;> ext j <;> rfl }
      have heq_unif : (unifFinProb (Fin n' → Bool × Fin n')).map eProd =
          unifFinProb ((Fin n' → Bool) × (Fin n' → Fin n')) := by
        refine Measure.ext_of_singleton fun p => ?_
        rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton p)]
        have hpre : eProd ⁻¹' {p} = {eProd.symm p} := by ext f; simp [Equiv.eq_symm_apply]
        rw [hpre]
        simp [unifFinProb, Fintype.card_congr eProd]
      dsimp [signedIidEmpLaw]
      rw [← heq_unif, Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
      congr 1; ext f i
      dsimp only [Function.comp_def, eProd, Equiv.coe_fn_mk]
      have hsum_apply : ∀ (s : Finset (Fin n')) (g : Fin n' → Euc n'), (∑ j ∈ s, g j) i = ∑ j ∈ s, g j i := by
        intro s g; induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => simp [Finset.sum_cons, ih]
      rw [zero_add, hsum_apply]
      have hsingle : ∀ j : Fin n',
          (EuclideanSpace.single j ((if (f j).1 then (1 : ℝ) else -1) * b (f j).2)) i =
            if i = j then (if (f j).1 then (1 : ℝ) else -1) * b (f j).2 else 0 :=
        fun j => by simp [EuclideanSpace.single, Pi.single_apply]
      simp_rw [hsingle]
      rw [Finset.sum_ite_eq Finset.univ i]; simp [Finset.mem_univ]
    have hCentered : ∀ j : Fin n', (∫ x, x ∂(μs j)) = 0 := by
      intro j; haveI := isProbabilityMeasure_unifFinProb (Bool × Fin n')
      dsimp [μs]
      change (∫ x : Euc n', id x ∂_) = 0
      rw [integral_map (measurable_of_countable _).aemeasurable aestronglyMeasurable_id,
        integral_fintype Integrable.of_finite]
      ext i
      have hsum_apply : ∀ (s : Finset (Bool × Fin n')) (g : Bool × Fin n' → Euc n'),
          (∑ p ∈ s, g p) i = ∑ p ∈ s, g p i := by
        intro s g; induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => simp [Finset.sum_cons, ih]
      rw [hsum_apply]
      simp only [id_eq, unifFinProb, measureReal_def, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      have hsingle : ∀ p : Bool × Fin n',
          (EuclideanSpace.single j ((if p.1 then (1 : ℝ) else -1) * b p.2)) i =
            if i = j then (if p.1 then (1 : ℝ) else -1) * b p.2 else 0 :=
        fun p => by simp [EuclideanSpace.single, Pi.single_apply]
      simp_rw [hsingle]
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hFourth : ∀ j : Fin n', Integrable (fun x : Euc n' => ‖x‖ ^ 4) (μs j) := fun j =>
      haveI := isProbabilityMeasure_unifFinProb (Bool × Fin n')
      (integrable_map_measure (continuous_norm.pow 4).aestronglyMeasurable
        (measurable_of_countable _).aemeasurable).mpr Integrable.of_finite
    have hSigma_le : summandSigmaSq (0 : Euc n') μs ≤ 2 * ηtilde ^ 2 := by
      haveI := isProbabilityMeasure_unifFinProb (Bool × Fin n')
      have hn'' : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast hn'_pos
      have hb_sq : ∑ k : Fin n', (b k) ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq b
        simp only [hb_norm, one_pow, Real.norm_eq_abs, sq_abs] at this
        exact this.symm
      unfold summandSigmaSq
      have hcov0 : ∑ j : Fin n', covQuad (μs j) (0 : Euc n') = 0 := by
        apply Finset.sum_eq_zero; intro j _; unfold covQuad; simp
      have hcross0 : ∑ j : Fin n', ∑ l ∈ Finset.univ.filter (fun l : Fin n' => j < l),
          covCrossTrace (μs j) (μs l) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        apply Finset.sum_eq_zero; intro l hl
        have hne : j ≠ l := ne_of_lt (Finset.mem_filter.mp hl).2
        unfold covCrossTrace; dsimp [μs]
        rw [Measure.map_prod_map (unifFinProb _) (unifFinProb _) (measurable_of_countable _) (measurable_of_countable _),
          integral_map ((measurable_of_countable _).prodMap (measurable_of_countable _)).aemeasurable
            (by fun_prop : Continuous (fun z : Euc n' × Euc n' => ⟪z.1, z.2⟫_ℝ ^ 2)).aestronglyMeasurable]
        have h0 : ∀ p : (Bool × Fin n') × (Bool × Fin n'),
            ⟪EuclideanSpace.single j ((if p.1.1 then (1 : ℝ) else -1) * b p.1.2),
             EuclideanSpace.single l ((if p.2.1 then (1 : ℝ) else -1) * b p.2.2)⟫_ℝ ^ 2 = 0 := fun p => by
          simp [EuclideanSpace.inner_single_left, hne.symm]
        dsimp only [Prod.map]
        simp_rw [h0]; simp
      have h4sum : ∑ j : Fin n', ∫ x : Euc n', ‖x‖ ^ 4 ∂(μs j) ≤ ηtilde ^ 2 := by
        have hterm : ∀ j : Fin n', (∫ x : Euc n', ‖x‖ ^ 4 ∂(μs j)) ≤ ηtilde ^ 2 / (n' : ℝ) := by
          intro j; dsimp [μs]
          rw [integral_map (measurable_of_countable _).aemeasurable
              (by fun_prop : Continuous (fun x : Euc n' => ‖x‖ ^ 4)).aestronglyMeasurable,
            integral_unifFinProb, Fintype.sum_prod_type]
          simp only [PiLp.norm_single, Real.norm_eq_abs, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
            Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, abs_neg]
          have hpt : ∀ k : Fin n', |b k| ^ 4 ≤ ηtilde ^ 2 * (b k) ^ 2 := by
            intro k
            have hle : |b k| ≤ ηtilde := (abs_le_linfNorm hn'_pos b k).trans hb_linf
            have hsq : |b k| ^ 2 ≤ ηtilde ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
            calc |b k| ^ 4 = |b k| ^ 2 * |b k| ^ 2 := by ring
              _ ≤ ηtilde ^ 2 * |b k| ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
              _ = ηtilde ^ 2 * (b k) ^ 2 := by rw [sq_abs]
          have hsum4 : ∑ k : Fin n', |b k| ^ 4 ≤ ηtilde ^ 2 := by
            calc ∑ k : Fin n', |b k| ^ 4 ≤ ∑ k : Fin n', ηtilde ^ 2 * (b k) ^ 2 := Finset.sum_le_sum fun k _ => hpt k
              _ = ηtilde ^ 2 * ∑ k : Fin n', (b k) ^ 2 := (Finset.mul_sum _ _ _).symm
              _ = ηtilde ^ 2 := by rw [hb_sq, mul_one]
          have hcast : ((2 * n' : ℕ) : ℝ)⁻¹ * (∑ k : Fin n', |b k| ^ 4 + ∑ k : Fin n', |b k| ^ 4) =
              (∑ k : Fin n', |b k| ^ 4) / (n' : ℝ) := by
            push_cast; field_simp [hn''.ne']; ring
          rw [hcast]
          exact div_le_div_of_nonneg_right hsum4 hn''.le
        calc ∑ j : Fin n', ∫ x : Euc n', ‖x‖ ^ 4 ∂(μs j)
            ≤ ∑ _j : Fin n', (ηtilde ^ 2 / (n' : ℝ)) := Finset.sum_le_sum fun j _ => hterm j
          _ = ηtilde ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hn''.ne']
      rw [hcov0, hcross0]; linarith
    have hσ_nonneg : 0 ≤ summandSigmaSq (0 : Euc n') μs := by
      unfold summandSigmaSq
      have ha : 0 ≤ ∑ j : Fin n', covQuad (μs j) (0 : Euc n') :=
        Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
      have hb : 0 ≤ ∑ j : Fin n', ∫ x : Euc n', ‖x‖ ^ 4 ∂(μs j) :=
        Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
      have hc : 0 ≤ ∑ j : Fin n', ∑ l ∈ Finset.univ.filter (fun l : Fin n' => j < l),
          covCrossTrace (μs j) (μs l) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
      linarith
    have hΔ_le_τ : (summandSigmaSq (0 : Euc n') μs) ^ ((1 : ℝ) / 3) +
        (12 * (4 * Real.sqrt 2 * ηtilde)) ^ ((1 : ℝ) / 3) ≤ τ := by
      have hA : (summandSigmaSq (0 : Euc n') μs) ^ ((1 : ℝ) / 3) ≤ τ / 2 := by
        have hle : summandSigmaSq (0 : Euc n') μs ≤ (τ / 2) ^ 3 := hSigma_le.trans h2ηt
        have hr := Real.rpow_le_rpow hσ_nonneg hle (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 3)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ τ / 2),
          show (3 : ℕ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at hr
      have hB : (12 * (4 * Real.sqrt 2 * ηtilde)) ^ ((1 : ℝ) / 3) ≤ τ / 2 := by
        simpa only [show 12 * (4 * Real.sqrt 2 * ηtilde) = 48 * Real.sqrt 2 * ηtilde by ring] using hterm_ηt
      linarith
    haveI : IsProbabilityMeasure (signedPermOrbitLaw b) := by
      letI : MeasurableSpace (Fin n' → Bool) := ⊤
      letI : MeasurableSpace (Equiv.Perm (Fin n')) := ⊤
      haveI := isProbabilityMeasure_unifFinProb ((Fin n' → Bool) × Equiv.Perm (Fin n'))
      dsimp [signedPermOrbitLaw]
      exact ⟨by rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ]; exact measure_univ⟩
    have hb_unit : ∀ᵐ x ∂(signedPermOrbitLaw b), ‖x‖ = 1 := by
      letI : MeasurableSpace (Fin n' → Bool) := ⊤
      letI : MeasurableSpace (Equiv.Perm (Fin n')) := ⊤
      dsimp [signedPermOrbitLaw]
      refine (MeasureTheory.ae_map_iff (measurable_of_countable _).aemeasurable
        (measurableSet_eq_fun continuous_norm.measurable measurable_const)).mpr ?_
      refine ae_of_all _ fun p => ?_
      have hsq : ‖(WithLp.toLp 2 (fun i : Fin n' => (if p.1 i then (1 : ℝ) else -1) * b (p.2 i)) : Euc n')‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
        have hterm : ∀ i : Fin n', ((if p.1 i then (1 : ℝ) else -1) * b (p.2 i)) ^ 2 = (b (p.2 i)) ^ 2 := fun i => by
          cases hpi : p.1 i
          · simp only [Bool.false_eq_true, ↓reduceIte]; ring
          · simp only [↓reduceIte]; ring
        simp_rw [hterm]
        have h1 := Fintype.sum_equiv p.2 (fun i => (b (p.2 i)) ^ 2) (fun i => (b i) ^ 2) fun _ => rfl
        rw [h1]
        have := EuclideanSpace.norm_sq_eq b
        simp only [hb_norm, one_pow, Real.norm_eq_abs, sq_abs] at this
        exact this.symm
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin n' => (if p.1 i then (1 : ℝ) else -1) * b (p.2 i)) : Euc n')]
    have hrate_b := rate_bound_of_w2_summands hn'_pos hs0 hs1 (by positivity)
      (signedPermOrbitLaw b) hb_unit (0 : Euc n') μs (fun _ => 1) hCentered hFourth
      (by rwa [hSumLaw])
      (fun r hr0 hr1 j => by simpa [μs] using hCoupling n' hn'_pos b r hr0 hr1 j)
      (hΔ_le_τ.trans ((min_le_left _ _).trans (by linarith)))
    have hsum1 : (((∑ _j : Fin n', (1 : ℕ) : ℕ) : ℝ) / (n' : ℝ)) = 1 := by
      have hn'' : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast hn'_pos
      simp [div_self hn''.ne']
    rw [hsum1, one_mul, one_mul] at hrate_b
    have hpb_pos : 0 < ((signedPermOrbitLaw b).prod (signedPermOrbitLaw b) (conflict s)).toReal :=
      ENNReal.toReal_pos (conflict_pos_of_unit (signedPermOrbitLaw b) hs0.le hs1 hb_unit).ne' (measure_ne_top _ _)
    have hlog_split := Real.log_le_log (mul_pos (by positivity) hpb_pos) hp_split
    rw [Real.log_mul (by positivity) hpb_pos.ne', Real.log_inv, Real.log_pow] at hlog_split
    have hn'_le_n : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n H.card
    have hcr_b_mul : -Real.log (((signedPermOrbitLaw b).prod (signedPermOrbitLaw b) (conflict s)).toReal) ≤
        (n : ℝ) * (gaussianRate s + (2 * gaussianRate s + 8 * rateLipConst s) * τ) + 2 * Real.log 2 := by
      unfold conflictRate at hrate_b
      have hn'' : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast hn'_pos
      have hmul := (div_le_iff₀ hn'').mp hrate_b
      have h1 : (n' : ℝ) * (gaussianRate s + (2 * gaussianRate s + 8 * rateLipConst s) *
          ((summandSigmaSq (0 : Euc n') μs) ^ ((1 : ℝ) / 3) + (12 * (4 * Real.sqrt 2 * ηtilde)) ^ ((1 : ℝ) / 3))) ≤
          (n : ℝ) * (gaussianRate s + (2 * gaussianRate s + 8 * rateLipConst s) * τ) := by
        have hinner : gaussianRate s + (2 * gaussianRate s + 8 * rateLipConst s) *
            ((summandSigmaSq (0 : Euc n') μs) ^ ((1 : ℝ) / 3) + (12 * (4 * Real.sqrt 2 * ηtilde)) ^ ((1 : ℝ) / 3)) ≤
            gaussianRate s + (2 * gaussianRate s + 8 * rateLipConst s) * τ := by
          linarith [mul_le_mul_of_nonneg_left hΔ_le_τ hCpos.le]
        exact (mul_le_mul_of_nonneg_left hinner hn''.le).trans
          (mul_le_mul_of_nonneg_right hn'_le_n (by linarith [mul_pos hCpos hτ_pos]))
      have hdiv_cancel : (2 * Real.log 2 / (n' : ℝ)) * (n' : ℝ) = 2 * Real.log 2 :=
        div_mul_cancel₀ _ hn''.ne'
      linarith only [hmul, h1, hdiv_cancel]
    have hCτ : (2 * gaussianRate s + 8 * rateLipConst s) * τ ≤ δ / 2 := by
      set C : ℝ := 2 * gaussianRate s + 8 * rateLipConst s
      have h1 : τ ≤ δ / (4 * C) := min_le_right _ _
      have hmul : C * τ ≤ C * (δ / (4 * C)) := mul_le_mul_of_nonneg_left h1 hCpos.le
      have hdiv : C * (δ / (4 * C)) = δ / 4 := by
        rw [show δ / (4 * C) = (δ / 4) / C by rw [div_div], mul_div_cancel₀ _ hCpos.ne']
      linarith only [hmul, hdiv, hδ]
    unfold conflictRate
    rw [div_le_iff₀ hn']
    have hLlog : (H.card : ℝ) * Real.log (2 * (n : ℝ)) ≤ η0⁻¹ ^ 2 * Real.log (2 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hL_lt.le hlog2n0
    have h3' : η0⁻¹ ^ 2 * Real.log (2 * (n : ℝ)) + 2 * Real.log 2 ≤ (δ / 2) * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h3 hn'.le
      have : (η0⁻¹ ^ 2 * Real.log (2 * (n : ℝ)) / (n : ℝ) + 2 * Real.log 2 / (n : ℝ)) * (n : ℝ) =
          η0⁻¹ ^ 2 * Real.log (2 * (n : ℝ)) + 2 * Real.log 2 := by field_simp [hn'.ne']
      linarith
    have hCτn : (n : ℝ) * ((2 * gaussianRate s + 8 * rateLipConst s) * τ) ≤ (n : ℝ) * (δ / 2) :=
      mul_le_mul_of_nonneg_left hCτ hn'.le
    linarith

end InfoTheory.PaperProofs.SphericalCodeEntropyBarriers

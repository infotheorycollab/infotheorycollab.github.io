import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Identity

/-! # Reflection symmetry, and `0, 1 ∈ supp π` for every capacity-achieving prior `π` -/

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder

/-! ### Reflection -/

/-- Image of `ν` under `p ↦ 1 - p`. -/
noncomputable def refl (ν : Measure ℝ) : Measure ℝ := ν.map fun p => 1 - p

lemma measurable_one_sub : Measurable fun p : ℝ => 1 - p := by fun_prop

lemma refl_refl (ν : Measure ℝ) : refl (refl ν) = ν := by
  unfold refl
  rw [Measure.map_map measurable_one_sub measurable_one_sub]
  have : (fun p : ℝ => 1 - p) ∘ (fun p => 1 - p) = id := by ext p; simp
  rw [this, Measure.map_id]

lemma isInput_refl {ν : Measure ℝ} (h : IsInput ν) : IsInput (refl ν) := by
  have := h.finite
  refine ⟨Measure.isFiniteMeasure_map _ _, ?_⟩
  unfold refl
  rw [Measure.map_apply measurable_one_sub measurableSet_Icc.compl]
  convert h.supp using 2
  ext p; simp only [mem_preimage, mem_compl_iff, mem_Icc, not_and, not_le]
  constructor
  · intro h1 h2; by_contra h3; push Not at h3; have := h1 (by linarith); linarith
  · intro h1 h2; by_contra h3; push Not at h3; have := h1 (by linarith); linarith

lemma isPrior_refl {π : Measure ℝ} (h : IsPrior π) : IsPrior (refl π) := by
  have := h.prob
  exact ⟨(Measure.isProbabilityMeasure_map_iff measurable_one_sub.aemeasurable).2 inferInstance,
    (isInput_refl h.isInput).supp⟩

lemma integral_refl (ν : Measure ℝ) (f : ℝ → ℝ) :
    ∫ p, f p ∂(refl ν) = ∫ p, f (1 - p) ∂ν := by
  have h : MeasurableEmbedding fun p : ℝ => 1 - p :=
    (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding
  exact h.integral_map f

lemma out_refl (n : ℕ) (ν : Measure ℝ) {s : ℕ} (hs : s ≤ n) :
    out n (refl ν) s = out n ν (n - s) := by
  unfold out
  rw [integral_refl]
  congr 1; ext p
  have := binW_symm (n := n) (s := n - s) (by omega) p
  rwa [Nat.sub_sub_self hs] at this

lemma mi_refl {n : ℕ} (hn : 1 ≤ n) {π : Measure ℝ} (h : IsPrior π) : mi n (refl π) = mi n π := by
  rw [mi_eq hn h, mi_eq hn (isPrior_refl h), integral_refl]
  simp only [RR_symm]
  congr 1
  rw [← Finset.sum_range_reflect (fun s => out n π s * Real.log (out n π s / vv n s))]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' := mem_range_succ'.1 hs
  rw [show n + 1 - 1 - s = n - s by omega, out_refl n π hs', vv_symm hs']

lemma isCapAch_refl {n : ℕ} (hn : 1 ≤ n) {π : Measure ℝ} (h : IsCapAch n π) :
    IsCapAch n (refl π) := ⟨isPrior_refl h.1, by rw [mi_refl hn h.1, h.2]⟩

lemma aa_refl (n : ℕ) (π : Measure ℝ) {s : ℕ} (hs : s ≤ n) :
    aa n (refl π) s = aa n π (n - s) := by unfold aa; rw [out_refl n π hs]

lemma nuStar_refl (n : ℕ) (π : Measure ℝ) : nuStar n (refl π) = refl (nuStar n π) := by
  unfold nuStar refl; rw [Measure.map_smul]
  exact measurable_one_sub.aemeasurable

/-! ### Derivative of a binomial expectation -/

lemma hasDerivAt_binW_expect (n : ℕ) (f : ℕ → ℝ) (p : ℝ) :
    HasDerivAt (fun p => ∑ s ∈ Finset.range (n + 1), binW n p s * f s)
      (n * ∑ s ∈ Finset.range n, binW (n - 1) p s * (f (s + 1) - f s)) p := by
  induction n generalizing f with
  | zero => simpa [binW] using hasDerivAt_const p (f 0)
  | succ m ih =>
    have e : (fun p => ∑ s ∈ Finset.range (m + 1 + 1), binW (m + 1) p s * f s) = fun p =>
        p * ∑ s ∈ Finset.range (m + 1), binW m p s * f (s + 1) +
          (1 - p) * ∑ s ∈ Finset.range (m + 1), binW m p s * f s := by
      ext p; exact binW_expect_succ m p f
    rw [e]
    have h1 := (hasDerivAt_id p).mul (ih fun s => f (s + 1))
    have h2 := ((hasDerivAt_id p).const_sub 1).mul (ih f)
    have h3 := h1.add h2
    refine h3.congr_deriv ?_
    simp only [id, Nat.add_sub_cancel, one_mul, neg_mul]
    have hd : ∑ s ∈ Finset.range (m + 1), binW m p s * (f (s + 1) - f s) =
        ∑ s ∈ Finset.range (m + 1), binW m p s * f (s + 1) -
          ∑ s ∈ Finset.range (m + 1), binW m p s * f s := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    cases m with
    | zero => simp [binW]; ring
    | succ k =>
      have h4 := binW_expect_succ k p (fun s => f (s + 1) - f s)
      rw [show k + 2 = k + 1 + 1 by ring] at h4
      simp only [Nat.add_sub_cancel] at *
      push_cast
      rw [hd] at h4 ⊢
      linear_combination (-((k : ℝ) + 1)) * h4

/-! ### `0` and `1` belong to the support -/

/-- Unnormalized moments `∫ x^s (1-x)^{n-s} dπ`. -/
noncomputable def mom (π : Measure ℝ) (i j : ℕ) : ℝ := ∫ x, x ^ i * (1 - x) ^ j ∂π

lemma out_eq_mom (n : ℕ) (π : Measure ℝ) (s : ℕ) :
    out n π s = (n.choose s : ℝ) * mom π s (n - s) := by
  unfold out mom binW
  rw [← integral_const_mul]; congr 1; ext p; ring

/-- Slack function in the form used for differentiation. -/
lemma Gn_eq_entropy {n : ℕ} (hn : 1 ≤ n) {π : Measure ℝ} (h : IsCapAch n π) {p : ℝ}
    (h0 : 0 < p) (h1 : p < 1) :
    Gn n π p = -(n * (p * Real.log p)) - n * ((1 - p) * Real.log (1 - p)) -
      ∑ s ∈ Finset.range (n + 1), binW n p s * Real.log ((n.choose s : ℝ) / aa n π s) := by
  have hq : 0 < 1 - p := by linarith
  have h3 := sum_log_reference n hn h0.le h1.le
  have key : ∀ s ∈ Finset.range (n + 1), binW n p s * Real.log (aa n π s / vv n s) =
      binW n p s * Real.log (binW n p s / vv n s) - Real.log p * (binW n p s * s)
        - Real.log (1 - p) * (binW n p s * ((n - s : ℕ) : ℝ))
        - binW n p s * Real.log ((n.choose s : ℝ) / aa n π s) := by
    intro s hs
    have hs' := mem_range_succ'.1 hs
    have hv := vv_pos hs'
    have ha := aa_pos hn h hs'
    have hc : (0 : ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos hs'
    have hw := binW_pos h0 h1 hs'
    have e : Real.log (binW n p s) = Real.log (n.choose s) + s * Real.log p +
        ((n - s : ℕ) : ℝ) * Real.log (1 - p) := by
      unfold binW
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hc.ne' (by positivity),
        Real.log_pow, Real.log_pow]
    rw [Real.log_div ha.ne' hv.ne', Real.log_div hw.ne' hv.ne', Real.log_div hc.ne' ha.ne', e]; ring
  unfold Gn
  rw [Finset.sum_congr rfl key]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, binW_mean]
  rw [h3, binW_reflect n p (fun s => ((s : ℕ) : ℝ)), binW_mean]; ring

/-- **`0` lies in the support of every capacity-achieving prior.** -/
theorem zero_mem_support {n : ℕ} (hn : 1 ≤ n) {π : Measure ℝ} (h : IsCapAch n π) :
    (0 : ℝ) ∈ π.support := by
  have hi := h.1.isInput
  have hprob := h.1.prob
  by_contra hcon
  have hsub : π.support ⊆ Icc 0 1 := fun p hp => (Gn_eq_zero hn h hp).1
  have hcomp : IsCompact π.support := isCompact_Icc.of_isClosed_subset Measure.isClosed_support hsub
  have hne : π.support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero π)
  obtain ⟨p0, hp0, hmin⟩ := hcomp.exists_isLeast hne
  have hp0' := hsub hp0
  have hpos : 0 < p0 := lt_of_le_of_ne hp0'.1 fun h0 => hcon (h0 ▸ hp0)
  have hae : ∀ᵐ x ∂π, p0 ≤ x ∧ x ≤ 1 := by
    filter_upwards [Measure.support_mem_ae (μ := π)] with x hx using ⟨hmin hx, (hsub hx).2⟩
  have hintc : ∀ f : ℝ → ℝ, Continuous f → Integrable f π := fun f hf => hi.integrable hf.continuousOn
  have hmpos : ∀ s ≤ n, 0 < mom π s (n - s) := by
    intro s hs
    have ha := aa_pos hn h hs
    unfold aa at ha
    rw [out_eq_mom] at ha
    have h1 := pos_of_mul_pos_right ha (Real.exp_pos _).le
    exact pos_of_mul_pos_right h1 (Nat.cast_nonneg _)
  -- `p0 < 1`
  have hlt : p0 < 1 := by
    refine lt_of_le_of_ne hp0'.2 fun h1 => ?_
    have h2 := hmpos 0 (Nat.zero_le _)
    have h3 : mom π 0 (n - 0) = 0 := by
      unfold mom
      rw [← integral_zero ℝ ℝ (μ := π)]
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      have : x = 1 := le_antisymm hx.2 (h1 ▸ hx.1)
      simp [this]; omega
    linarith
  have hq : 0 < 1 - p0 := by linarith
  -- moment comparison
  have hcmp : ∀ s, s + 1 ≤ n →
      mom π (s + 1) (n - (s + 1)) * (1 - p0) - p0 * mom π s (n - s) =
        ∫ x, x ^ s * (1 - x) ^ (n - (s + 1)) * (x - p0) ∂π := by
    intro s hs
    unfold mom
    rw [← integral_mul_const, ← integral_const_mul, ← integral_sub (hintc _ (by fun_prop))
      (hintc _ (by fun_prop))]
    congr 1; ext x
    rw [show n - s = (n - (s + 1)) + 1 by omega]; ring
  have hcmp0 : ∀ s, s + 1 ≤ n → 0 ≤ ∫ x, x ^ s * (1 - x) ^ (n - (s + 1)) * (x - p0) ∂π := by
    intro s _
    refine integral_nonneg_of_ae ?_
    filter_upwards [hae] with x hx
    have h1 : 0 ≤ x := hpos.le.trans hx.1
    have h2 : 0 ≤ 1 - x := by linarith [hx.2]
    have h3 : 0 ≤ x - p0 := by linarith [hx.1]
    simp only [Pi.zero_apply]; positivity
  have hstrict : 0 < ∫ x, x ^ (n - 1) * (1 - x) ^ (n - (n - 1 + 1)) * (x - p0) ∂π := by
    refine lt_of_le_of_ne (hcmp0 (n - 1) (by omega)) fun h0 => ?_
    have h1 : ∀ᵐ x ∂π, x ^ (n - 1) * (1 - x) ^ (n - (n - 1 + 1)) * (x - p0) = 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_ (hintc _ (by fun_prop))).1 h0.symm
      filter_upwards [hae] with x hx
      have h1 : 0 ≤ x := hpos.le.trans hx.1
      have h2 : 0 ≤ 1 - x := by linarith [hx.2]
      have h3 : 0 ≤ x - p0 := by linarith [hx.1]
      simp only [Pi.zero_apply]; positivity
    have h2 : ∀ᵐ x ∂π, x = p0 := by
      filter_upwards [h1, hae] with x hx hx2
      have hx0 : 0 < x := hpos.trans_le hx2.1
      rw [show n - (n - 1 + 1) = 0 by omega, pow_zero, mul_one] at hx
      rcases mul_eq_zero.1 hx with h3 | h3
      · exact absurd h3 (by positivity)
      · linarith
    have hinteg : ∀ f : ℝ → ℝ, ∫ x, f x ∂π = f p0 := by
      intro f
      rw [integral_congr_ae (g := fun _ => f p0) (h2.mono fun x hx => by simp only [hx])]; simp
    have hC : Cap n = 0 := by
      rw [← h.2]
      unfold mi
      rw [hinteg]
      unfold kl
      refine Finset.sum_eq_zero fun s hs => ?_
      have : out n π s = binW n p0 s := hinteg _
      rw [this, div_self (binW_pos hpos hlt (mem_range_succ'.1 hs)).ne', Real.log_one, mul_zero]
    have hG := Gn_nonneg hn h (p := 0) (by simp)
    have hG0 : Gn n π 0 = Real.log (aa n π 0) := by
      unfold Gn
      rw [Finset.sum_eq_single 0]
      · simp [binW_zero_zero, vv_zero, RR, RL_zero, RL_one]
      · intro s _ hs; simp [binW, hs]
      · simp
    have ha0 : aa n π 0 = (1 - p0) ^ n := by
      unfold aa
      rw [hC, Real.exp_zero, one_mul]
      have : out n π 0 = binW n p0 0 := hinteg _
      rw [this]; simp [binW]
    rw [hG0, ha0] at hG
    have : (1 - p0) ^ n < 1 := pow_lt_one₀ hq.le (by linarith) (by omega)
    linarith [Real.log_neg (by positivity : 0 < (1 - p0) ^ n) this]
  -- first-order condition at the interior minimum `p0`
  set β : ℕ → ℝ := fun s => Real.log ((n.choose s : ℝ) / aa n π s) with hβ
  have hderiv : HasDerivAt (fun p => -(n * (p * Real.log p)) - n * ((1 - p) * Real.log (1 - p)) -
      ∑ s ∈ Finset.range (n + 1), binW n p s * β s)
      (-(n * (Real.log p0 + 1)) + n * (Real.log (1 - p0) + 1) -
        n * ∑ s ∈ Finset.range n, binW (n - 1) p0 s * (β (s + 1) - β s)) p0 := by
    have h1 := ((Real.hasDerivAt_mul_log hpos.ne').const_mul (n : ℝ)).neg
    have h2 : HasDerivAt (fun p : ℝ => (1 - p) * Real.log (1 - p))
        ((Real.log (1 - p0) + 1) * (-1)) p0 :=
      (Real.hasDerivAt_mul_log hq.ne').comp p0 ((hasDerivAt_id p0).const_sub 1)
    have h3 := h2.const_mul (n : ℝ)
    exact ((h1.sub h3).sub (hasDerivAt_binW_expect n β p0)).congr_deriv (by ring)
  have hlocal : IsLocalMin (fun p => -(n * (p * Real.log p)) - n * ((1 - p) * Real.log (1 - p)) -
      ∑ s ∈ Finset.range (n + 1), binW n p s * β s) p0 := by
    have h1 : ∀ᶠ p in 𝓝 p0, 0 < p ∧ p < 1 := (lt_mem_nhds hpos).and (gt_mem_nhds hlt)
    filter_upwards [h1] with p hp
    rw [← Gn_eq_entropy hn h hpos hlt, ← Gn_eq_entropy hn h hp.1 hp.2, (Gn_eq_zero hn h hp0).2]
    exact Gn_nonneg hn h ⟨hp.1.le, hp.2.le⟩
  have hz := hlocal.hasDerivAt_eq_zero hderiv
  have hβd : ∀ s, s + 1 ≤ n → β (s + 1) - β s =
      Real.log (mom π s (n - s) / mom π (s + 1) (n - (s + 1))) := by
    intro s hs
    have e : ∀ t ≤ n, β t = -Cap n - Real.log (mom π t (n - t)) := by
      intro t ht
      have hc : (0 : ℝ) < n.choose t := by exact_mod_cast Nat.choose_pos ht
      have hm := hmpos t ht
      simp only [hβ, aa]
      rw [out_eq_mom, Real.log_div hc.ne' (by positivity), Real.log_mul (Real.exp_ne_zero _)
        (by positivity), Real.log_mul hc.ne' hm.ne', Real.log_exp]; ring
    rw [e _ hs, e s (by omega), Real.log_div (hmpos s (by omega)).ne' (hmpos _ hs).ne']; ring
  have hterm : ∀ s, s + 1 ≤ n → β (s + 1) - β s ≤ Real.log ((1 - p0) / p0) := by
    intro s hs
    rw [hβd s hs]
    apply Real.log_le_log (div_pos (hmpos s (by omega)) (hmpos _ hs))
    rw [div_le_div_iff₀ (hmpos _ hs) hpos]
    linarith [hcmp s hs, hcmp0 s hs]
  have hterm' : β (n - 1 + 1) - β (n - 1) < Real.log ((1 - p0) / p0) := by
    rw [hβd (n - 1) (by omega)]
    apply Real.log_lt_log (div_pos (hmpos _ (by omega)) (hmpos _ (by omega)))
    rw [div_lt_div_iff₀ (hmpos _ (by omega)) hpos]
    linarith [hcmp (n - 1) (by omega)]
  have hsum : ∑ s ∈ Finset.range n, binW (n - 1) p0 s * (β (s + 1) - β s) <
      ∑ s ∈ Finset.range n, binW (n - 1) p0 s * Real.log ((1 - p0) / p0) := by
    apply Finset.sum_lt_sum
    · intro s hs
      exact mul_le_mul_of_nonneg_left (hterm s (Finset.mem_range.1 hs))
        (binW_nonneg hpos.le hlt.le s)
    · refine ⟨n - 1, Finset.mem_range.2 (by omega), ?_⟩
      exact mul_lt_mul_of_pos_left hterm' (binW_pos hpos hlt le_rfl)
  have hone : ∑ s ∈ Finset.range n, binW (n - 1) p0 s = 1 := by
    have := binW_sum (n - 1) p0
    rwa [Nat.sub_add_cancel hn] at this
  rw [← Finset.sum_mul, hone, one_mul, Real.log_div hq.ne' hpos.ne'] at hsum
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith [mul_lt_mul_of_pos_left hsum hn0]

/-- **`1` lies in the support of every capacity-achieving prior.** -/
theorem one_mem_support {n : ℕ} (hn : 1 ≤ n) {π : Measure ℝ} (h : IsCapAch n π) :
    (1 : ℝ) ∈ π.support := by
  have h0 := zero_mem_support hn (isCapAch_refl hn h)
  rw [Measure.mem_support_iff_forall] at h0 ⊢
  intro U hU
  have hc : Tendsto (fun p : ℝ => 1 - p) (𝓝 0) (𝓝 1) := by
    have : Continuous fun p : ℝ => 1 - p := by fun_prop
    simpa using this.tendsto 0
  have h1 := h0 _ (hc hU)
  unfold refl at h1
  have he : MeasurableEmbedding fun p : ℝ => 1 - p :=
    (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding
  rw [he.map_apply] at h1
  have : (fun p : ℝ => 1 - p) ⁻¹' ((fun p : ℝ => 1 - p) ⁻¹' U) = U := by ext p; simp
  rwa [this] at h1

/-- `a_{n,0} = 1`. -/
theorem aa_zero {n : ℕ} (hn : 1 ≤ n) {π : Measure ℝ} (h : IsCapAch n π) : aa n π 0 = 1 := by
  have h1 := (Gn_eq_zero hn h (zero_mem_support hn h)).2
  have hG0 : Gn n π 0 = Real.log (aa n π 0) := by
    unfold Gn
    rw [Finset.sum_eq_single 0]
    · simp [binW_zero_zero, vv_zero, RR, RL_zero, RL_one]
    · intro s _ hs; simp [binW, hs]
    · simp
  rw [hG0] at h1
  exact Real.eq_one_of_pos_of_log_eq_zero (aa_pos hn h (Nat.zero_le _)) h1

/-- `a_{n,n} = 1`. -/
theorem aa_self {n : ℕ} (hn : 1 ≤ n) {π : Measure ℝ} (h : IsCapAch n π) : aa n π n = 1 := by
  have := aa_zero hn (isCapAch_refl hn h)
  rwa [aa_refl n π (Nat.zero_le _), Nat.sub_zero] at this

end InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder

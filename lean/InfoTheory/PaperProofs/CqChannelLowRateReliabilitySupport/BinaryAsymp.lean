import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.BinaryPeeling

/-!
# Theorem 1(a), asymptotic form (as printed)

For `E > κ_u d₀ v` there is `η_n = n⁻¹ ln(16 (n+1)^{1+d²}) → 0` such that, for all large `n`,
every equal-weight code with maximal error `ε ≤ e^{-nE}` and every subcode `U` satisfy
`∑_{i<j ∈ U, d_H(i,j) ≤ nv} z^{d_H(i,j)} ≤ |U| ε e^{n η_n}`.
-/

open scoped BigOperators Topology
open Filter

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

/-- Ordered versus unordered pair sums of a symmetric weight. -/
lemma sum_erase_eq_two_mul {ι : Type*} [LinearOrder ι] (U : Finset ι) (f : ι → ι → ℝ)
    (hf : ∀ i j, f i j = f j i) :
    ∑ i ∈ U, ∑ j ∈ U.erase i, f i j = 2 * ∑ i ∈ U, ∑ j ∈ U.filter (fun j => i < j), f i j := by
  have hsplit : ∀ i ∈ U, ∑ j ∈ U.erase i, f i j =
      ∑ j ∈ U.filter (fun j => i < j), f i j + ∑ j ∈ U.filter (fun j => j < i), f i j := by
    intro i _
    rw [← Finset.sum_union]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext j; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hji, hj⟩
        rcases lt_or_gt_of_ne hji with h | h
        · exact Or.inr ⟨hj, h⟩
        · exact Or.inl ⟨hj, h⟩
      · rintro (⟨hj, h⟩ | ⟨hj, h⟩)
        · exact ⟨ne_of_gt h, hj⟩
        · exact ⟨ne_of_lt h, hj⟩
    · rw [Finset.disjoint_filter]; intro j _ h1 h2; exact lt_asymm h1 h2
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hswap : ∑ i ∈ U, ∑ j ∈ U.filter (fun j => j < i), f i j =
      ∑ i ∈ U, ∑ j ∈ U.filter (fun j => i < j), f i j := by
    rw [Finset.sum_comm' (t' := U) (s' := fun j => U.filter (fun i => j < i))]
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hf i j
    · intro i j
      simp only [Finset.mem_filter]
      tauto
  rw [hswap]; ring

variable {d : ℕ} (W : CQChannel Bool d)

/-- The rate `η_n` of Theorem 1(a). -/
noncomputable def etaB (d n : ℕ) : ℝ := Real.log (16 * ((n : ℝ) + 1) ^ (1 + d * d)) / n

lemma etaB_tendsto (d : ℕ) : Tendsto (fun n : ℕ => etaB d n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.log 16 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hx : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h2 := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hx
  have h3 := h1.add (h2.const_mul ((1 + d * d : ℕ) : ℝ))
  rw [zero_add, mul_zero] at h3
  refine h3.congr fun n => ?_
  simp only [Function.comp, etaB, pow_one, one_mul]
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  rw [show (n : ℝ) + 1 + -1 = n by ring, add_div, mul_div_assoc]

lemma etaB_exp {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    Real.exp (n * etaB d n) = 16 * ((n : ℝ) + 1) ^ (1 + d * d) := by
  unfold etaB
  rw [mul_div_cancel₀ _ (by positivity), Real.exp_log (by positivity)]

/-- `32 (n+1)^p e^{-δ n} → 0`. -/
lemma poly_exp_tendsto (p : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => 32 * ((n : ℝ) + 1) ^ p * Real.exp (-(δ * n))) atTop (𝓝 0) := by
  have hx : Tendsto (fun n : ℕ => δ * ((n : ℝ) + 1)) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop hδ
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p).comp hx).const_mul
    (32 * Real.exp δ / δ ^ p)
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  simp only [Function.comp]
  rw [mul_pow, show -(δ * ((n : ℝ) + 1)) = -(δ * n) + -δ by ring, Real.exp_add, Real.exp_neg δ]
  field_simp

/-- **Theorem 1(a)** (as printed): asymptotic binary short-pair converse. -/
theorem binary_short_pair_asymp (hz0 : 0 < zB W) (hz1 : zB W < 1) {u : ℝ} (hu0 : 0 ≤ u)
    (hu : u ≤ 1 / 2) {v E : ℝ} (hE : kappaU W u * d0B W * v < E) :
    Tendsto (fun n : ℕ => etaB d n) atTop (𝓝 0) ∧
    ∃ N0 : ℕ, ∀ n ≥ N0, ∀ (M : ℕ) (C : Code W n M),
      (∀ i j, hwt (C.word i) = hwt (C.word j)) → C.maxErr ≤ Real.exp (-(n * E)) →
      ∀ U : Finset (Fin M),
        ∑ i ∈ U, ∑ j ∈ U.filter (fun j => i < j),
          (if (hamD (C.word i) (C.word j) : ℝ) ≤ n * v then
            zB W ^ hamD (C.word i) (C.word j) else 0)
          ≤ U.card * C.maxErr * Real.exp (n * etaB d n) := by
  refine ⟨etaB_tendsto d, ?_⟩
  set δ := E - kappaU W u * d0B W * v
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hev := (poly_exp_tendsto (1 + 2 * (d * d)) hδ).eventually (gt_mem_nhds one_pos)
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp hev
  refine ⟨max N1 1, fun n hn M C hw hε U => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hgap : 32 * C.maxErr * ((n : ℝ) + 1) ^ (1 + 2 * (d * d)) *
      Real.exp (kappaU W u * d0B W * (n * v)) ≤ 1 := by
    have h1 := (hN1 n (le_trans (le_max_left _ _) hn)).le
    calc 32 * C.maxErr * ((n : ℝ) + 1) ^ (1 + 2 * (d * d)) *
          Real.exp (kappaU W u * d0B W * (n * v))
        ≤ 32 * Real.exp (-(n * E)) * ((n : ℝ) + 1) ^ (1 + 2 * (d * d)) *
          Real.exp (kappaU W u * d0B W * (n * v)) := by gcongr
      _ = 32 * ((n : ℝ) + 1) ^ (1 + 2 * (d * d)) * Real.exp (-(δ * n)) := by
          have : Real.exp (-(δ * n)) = Real.exp (-(n * E)) * Real.exp (kappaU W u * d0B W * (n * v)) := by
            rw [← Real.exp_add]; congr 1; simp only [δ]; ring
          rw [this]; ring
      _ ≤ 1 := h1
  have h := binary_short_pair W hz0 hz1 hu0 hu C hw C.maxErr_nonneg le_rfl v hgap U
  rw [sum_erase_eq_two_mul U _ (fun i j => by rw [hamD_comm])] at h
  rw [etaB_exp hn1]
  linarith

end InfoTheory.PaperProofs.CqChannelLowRateReliability

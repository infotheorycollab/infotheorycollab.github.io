import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.Necessity

/-!
# Lemma 4: a rank-two eavesdropper has its posteriors on a line

`eveMatrix P` is the `|Ω| × |Z|` matrix `W(z | x, y) = P(x, y, z) / P_XY(x, y)`, `(x, y) ∈ Ω`.

* `exists_posteriorLine`: if `rank ≤ 2`, there is a posterior line `P_{XY|Z=z} = P_XY + t_z D`.
* `posteriorLine_of_rank_two`: if the rank is two, `D ≠ 0` and `t` is not identically zero on
  `Z₊`; moreover `W(z | x, y) = μ_z (1 + t_z u(x, y))`, `E_P[u] = 0` and `u` is not constant.
* `posteriorLine_unique`: `(D, t)` is unique up to `(cD, t/c)`.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper

open InfoTheory

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- Eve's channel matrix restricted to `Ω = supp P_XY`. -/
noncomputable def eveMatrix (P : ProbDist (X × Y × Z)) :
    Matrix {s : X × Y // 0 < pxy P s} Z ℝ :=
  Matrix.of fun s z => P.pmf (s.1.1, s.1.2, z) / pxy P s.1

/-- The rank of Eve's channel. -/
noncomputable def eveRank (P : ProbDist (X × Y × Z)) : ℕ := (eveMatrix P).rank

lemma pmf_zero_of_pxy (P : ProbDist (X × Y × Z)) {x : X} {y : Y} (h : pxy P (x, y) = 0) (z : Z) :
    P.pmf (x, y, z) = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => P.nonneg (x, y, z))).1 h z (Finset.mem_univ _)

lemma pmf_zero_of_pz (P : ProbDist (X × Y × Z)) {z : Z} (h : pz P z = 0) (x : X) (y : Y) :
    P.pmf (x, y, z) = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun (s : X × Y) _ => P.nonneg (s.1, s.2, z))).1 h (x, y)
    (Finset.mem_univ _)

/-- **Lemma 4, existence part**, for rank at most two (`t` may vanish when the rank is one). -/
theorem exists_posteriorLine (P : ProbDist (X × Y × Z)) (hr : eveRank P ≤ 2) :
    ∃ (D : X → Y → ℝ) (t : Z → ℝ), PosteriorLine P D t := by
  classical
  -- posterior deviations
  let dev : Z → X → Y → ℝ := fun z x y => P.pmf (x, y, z) - pz P z * pxy P (x, y)
  by_cases hall : ∀ z x y, dev z x y = 0
  · refine ⟨fun _ _ => 0, fun _ => 0, ⟨fun x y z => ?_, fun _ _ _ => rfl, by simp, by simp⟩⟩
    have := hall z x y
    simp only [dev] at this
    linarith
  · push Not at hall
    obtain ⟨z0, x0, y0, h0⟩ := hall
    have hz0 : pz P z0 ≠ 0 := fun hz => h0 (by simp [dev, pmf_zero_of_pz P hz, hz])
    -- columns of the channel matrix
    let W := eveMatrix P
    let c : Z → {s : X × Y // 0 < pxy P s} → ℝ := fun z s => W s z
    have hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range c)) ≤ 2 := by
      have := Matrix.rank_eq_finrank_span_cols W
      have h2 : W.rank ≤ 2 := hr
      rw [this] at h2
      exact h2
    let one : {s : X × Y // 0 < pxy P s} → ℝ := fun _ => 1
    have hone : one ∈ Submodule.span ℝ (Set.range c) := by
      have : one = ∑ z, c z := by
        funext s
        rw [Finset.sum_apply]
        show 1 = ∑ z, P.pmf (s.1.1, s.1.2, z) / pxy P s.1
        rw [← Finset.sum_div]
        exact (div_self s.2.ne').symm
      rw [this]
      exact Submodule.sum_mem _ fun z _ => Submodule.subset_span ⟨z, rfl⟩
    -- `𝟙` and `c z0` are linearly independent
    have hli : LinearIndependent ℝ ![one, c z0] := by
      rw [LinearIndependent.pair_iff]
      intro s1 s2 hs
      have hpt : ∀ s : {s : X × Y // 0 < pxy P s},
          s1 * pxy P s.1 + s2 * P.pmf (s.1.1, s.1.2, z0) = 0 := by
        intro s
        have := congrFun hs s
        have h' : s1 * 1 + s2 * (P.pmf (s.1.1, s.1.2, z0) / pxy P s.1) = 0 := this
        have hs' := s.2.ne'
        field_simp at h'
        linarith
      have hpt' : ∀ x y, s1 * pxy P (x, y) + s2 * P.pmf (x, y, z0) = 0 := by
        intro x y
        rcases (pxy_nonneg P (x, y)).eq_or_lt with h | h
        · rw [← h, pmf_zero_of_pxy P h.symm]; ring
        · exact hpt ⟨(x, y), h⟩
      have hsum : s1 + s2 * pz P z0 = 0 := by
        have : ∑ x, ∑ y, (s1 * pxy P (x, y) + s2 * P.pmf (x, y, z0)) = 0 :=
          Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => hpt' x y
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at this
        rwa [pxy_sum2, ← pz_eq_sum2, mul_one] at this
      have h2 : s2 * dev z0 x0 y0 = 0 := by
        have := hpt' x0 y0
        simp only [dev]
        linear_combination this - pxy P (x0, y0) * hsum
      have hs2 : s2 = 0 := (mul_eq_zero.mp h2).resolve_right h0
      exact ⟨by rw [hs2] at hsum; linarith, hs2⟩
    -- so they span the column space
    have hle : Submodule.span ℝ (Set.range ![one, c z0]) ≤ Submodule.span ℝ (Set.range c) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hone
      · exact Submodule.subset_span ⟨z0, rfl⟩
    have heq : Submodule.span ℝ (Set.range ![one, c z0]) = Submodule.span ℝ (Set.range c) := by
      refine Submodule.eq_of_le_of_finrank_le hle ?_
      rw [finrank_span_eq_card hli]
      simpa using hspan
    have hcomb : ∀ z, ∃ α β : ℝ, ∀ x y,
        P.pmf (x, y, z) = α * pxy P (x, y) + β * P.pmf (x, y, z0) := by
      intro z
      have hz : c z ∈ Submodule.span ℝ (Set.range ![one, c z0]) := by
        rw [heq]; exact Submodule.subset_span ⟨z, rfl⟩
      rw [show Set.range ![one, c z0] = {one, c z0} by
        simp [Matrix.range_cons, Set.pair_comm]] at hz
      obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.1 hz
      refine ⟨α, β, fun x y => ?_⟩
      rcases (pxy_nonneg P (x, y)).eq_or_lt with h | h
      · rw [← h, pmf_zero_of_pxy P h.symm, pmf_zero_of_pxy P h.symm]; ring
      · have := congrFun hαβ ⟨(x, y), h⟩
        have h' : α * 1 + β * (P.pmf (x, y, z0) / pxy P (x, y)) =
          P.pmf (x, y, z) / pxy P (x, y) := this
        have hs' := h.ne'
        field_simp at h'
        linarith
    choose α β hαβ using hcomb
    -- total masses
    have hmass : ∀ z, pz P z = α z + β z * pz P z0 := by
      intro z
      rw [pz_eq_sum2, pz_eq_sum2]
      simp only [hαβ z, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [pxy_sum2, mul_one]
    have hdev : ∀ z x y, dev z x y = β z * dev z0 x y := by
      intro z x y
      simp only [dev]
      rw [hαβ z x y, hmass z]; ring
    have hdevsum : ∑ x, ∑ y, dev z0 x y = 0 := by
      simp only [dev, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [← pz_eq_sum2, pxy_sum2]; ring
    have hβ : ∀ z, pz P z = 0 → β z = 0 := by
      intro z hz
      have := hdev z x0 y0
      have h1 : dev z x0 y0 = 0 := by simp [dev, pmf_zero_of_pz P hz, hz]
      rw [h1] at this
      exact (mul_eq_zero.mp this.symm).resolve_right h0
    refine ⟨dev z0, fun z => β z / pz P z, ⟨fun x y z => ?_, fun x y h => ?_, hdevsum, ?_⟩⟩
    · have h1 : P.pmf (x, y, z) = pz P z * pxy P (x, y) + β z * dev z0 x y := by
        rw [← hdev]; simp only [dev]; ring
      by_cases hz : pz P z = 0
      · rw [h1, hz, hβ z hz]; ring
      · rw [h1]; field_simp
    · simp only [dev]; rw [pmf_zero_of_pxy P h, h]; ring
    · have h1 : ∀ z, pz P z * (β z / pz P z) = β z := by
        intro z
        by_cases hz : pz P z = 0
        · rw [hz, hβ z hz]; ring
        · field_simp
      simp only [h1]
      have h2 : (∑ z, β z) * dev z0 x0 y0 = 0 := by
        rw [Finset.sum_mul]
        simp only [← hdev]
        simp only [dev, Finset.sum_sub_distrib, ← Finset.sum_mul, pz_sum]
        unfold pxy; ring
      exact (mul_eq_zero.mp h2).resolve_right h0

section Consequences

variable {P : ProbDist (X × Y × Z)} {D : X → Y → ℝ} {t : Z → ℝ}

/-- Eve's channel on the posterior line: `W(z | x, y) = μ_z (1 + t_z u(x, y))` on `Ω`. In
    particular it vanishes when `μ_z = 0`. -/
lemma PosteriorLine.channel (h : PosteriorLine P D t) (s : {s : X × Y // 0 < pxy P s}) (z : Z) :
    eveMatrix P s z = pz P z * (1 + t z * uOf P D s.1) := by
  have hs := s.2.ne'
  show P.pmf (s.1.1, s.1.2, z) / pxy P s.1 = _
  rw [h.line, uOf]
  field_simp

/-- `E_P[u] = 0`. -/
lemma PosteriorLine.mean_u (h : PosteriorLine P D t) : ∑ s, pxy P s * uOf P D s = 0 := by
  have : ∀ s : X × Y, pxy P s * uOf P D s = D s.1 s.2 := by
    intro s
    by_cases h0 : pxy P s = 0
    · rw [h0, zero_mul, h.supp s.1 s.2 h0]
    · unfold uOf; field_simp
  simp only [this]
  rw [Fintype.sum_prod_type]; exact h.sumD

/-- If the rank is not at most one, the line is nondegenerate. -/
lemma PosteriorLine.nondeg (h : PosteriorLine P D t) (hr : 1 < eveRank P) :
    (∃ x y, D x y ≠ 0) ∧ ∃ z, 0 < pz P z ∧ t z ≠ 0 := by
  have key : ¬ ∀ s z, eveMatrix P s z = pz P z := by
    intro hc
    have : eveMatrix P = Matrix.vecMulVec (fun _ => 1) (pz P) := by
      ext s z; rw [hc]; simp [Matrix.vecMulVec_apply]
    unfold eveRank at hr
    rw [this] at hr
    exact absurd (Matrix.rank_vecMulVec_le _ _) (not_le.mpr hr)
  constructor
  · by_contra hno; push Not at hno
    exact key fun s z => by rw [h.channel, uOf, hno]; ring
  · by_contra hno; push Not at hno
    refine key fun s z => ?_
    rw [h.channel]
    rcases (pz_nonneg P z).eq_or_lt with h0 | hz
    · rw [← h0]; ring
    · rw [hno z hz]; ring

/-- **Lemma 4.** If Eve's channel has rank two, there are `D ≠ 0` vanishing off `Ω` with
    `𝟙ᵀD𝟙 = 0` and `t`, not all zero on `Z₊`, with `Σ μ_z t_z = 0` and `P_{XY|Z=z} = P + t_z D`;
    the channel is `W = μ_z (1 + t_z u)` with `E_P[u] = 0` and `u` not constant on `Ω`. -/
theorem posteriorLine_of_rank_two (P : ProbDist (X × Y × Z)) (hr : eveRank P = 2) :
    ∃ (D : X → Y → ℝ) (t : Z → ℝ), PosteriorLine P D t ∧ (∃ x y, D x y ≠ 0) ∧
      (∃ z, 0 < pz P z ∧ t z ≠ 0) ∧
      (∀ s z, eveMatrix P s z = pz P z * (1 + t z * uOf P D s.1)) ∧
      (∑ s, pxy P s * uOf P D s = 0) ∧
      ¬ ∃ c, ∀ s, 0 < pxy P s → uOf P D s = c := by
  obtain ⟨D, t, h⟩ := exists_posteriorLine P hr.le
  obtain ⟨hD, ht⟩ := h.nondeg (by omega)
  refine ⟨D, t, h, hD, ht, h.channel, h.mean_u, ?_⟩
  rintro ⟨c, hc⟩
  have h1 : ∑ s, pxy P s * uOf P D s = c := by
    have : ∀ s, pxy P s * uOf P D s = pxy P s * c := by
      intro s
      rcases (pxy_nonneg P s).eq_or_lt with h0 | hs
      · rw [← h0]; ring
      · rw [hc s hs]
    simp only [this, ← Finset.sum_mul, pxy_sum, one_mul]
  rw [h.mean_u] at h1
  obtain ⟨x, y, hxy⟩ := hD
  apply hxy
  by_cases h0 : pxy P (x, y) = 0
  · exact h.supp x y h0
  · have := hc (x, y) (lt_of_le_of_ne (pxy_nonneg P _) (Ne.symm h0))
    rw [← h1] at this
    unfold uOf at this
    exact (div_eq_zero_iff.mp this).resolve_right h0

/-- **Lemma 4, uniqueness.** Two posterior lines of the same nondegenerate source differ by
    `(D, t) ↦ (cD, t/c)`, `c ≠ 0`. -/
theorem posteriorLine_unique {D' : X → Y → ℝ} {t' : Z → ℝ} (h : PosteriorLine P D t)
    (h' : PosteriorLine P D' t') (hr : 1 < eveRank P) :
    ∃ c : ℝ, c ≠ 0 ∧ (∀ x y, D' x y = c * D x y) ∧ ∀ z, 0 < pz P z → t' z = t z / c := by
  obtain ⟨⟨x0, y0, hD⟩, z0, hz0, ht0⟩ := h.nondeg hr
  have key : ∀ z, 0 < pz P z → ∀ x y, t z * D x y = t' z * D' x y := by
    intro z hz x y
    have h1 := h.line x y z
    have h2 := h'.line x y z
    rw [h1] at h2
    have := mul_left_cancel₀ hz.ne' h2
    linarith
  have ht0' : t' z0 ≠ 0 := by
    intro h0
    have := key z0 hz0 x0 y0
    rw [h0, zero_mul] at this
    exact (mul_ne_zero ht0 hD) this
  have hDD : ∀ x y, D' x y = t z0 / t' z0 * D x y := by
    intro x y
    have := key z0 hz0 x y
    field_simp
    linarith
  refine ⟨t z0 / t' z0, div_ne_zero ht0 ht0', hDD, fun z hz => ?_⟩
  have := key z hz x0 y0
  rw [hDD] at this
  have h3 : t z = t' z * (t z0 / t' z0) := mul_right_cancel₀ hD (by linarith)
  rw [h3, mul_div_cancel_right₀ _ (div_ne_zero ht0 ht0')]

end Consequences

end InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper

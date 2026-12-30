import InfoTheory.PaperProofs.CoverFreeFamilyRateBoundsSupport.Averaging
import InfoTheory.PaperProofs.CoverFreeFamilyRateBoundsSupport.Entropy
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonEntropy

/-!
# Lemma 1: private `⌈w/m⌉`-subset packing

`T(N,m,w) ≤ m N (N+1) 2^{N b₁(m, w/N)}` for all `m ≥ 1`, `N ≥ 1`, `0 ≤ w ≤ N`.
-/

namespace InfoTheory.PaperProofs.CoverFreeFamilyRateBounds

open Finset Real

/-! ### Basic facts about `T(N,m,w)` -/

lemma Tcw_set_bdd (N m w : ℕ) :
    BddAbove {k | ∃ H : Finset (Finset (Fin N)), (∀ A ∈ H, A.card = w) ∧ IsDisjunctFam m H ∧
      H.card = k} := by
  refine ⟨2 ^ N, ?_⟩
  rintro k ⟨H, -, -, rfl⟩
  have : H ⊆ (univ : Finset (Fin N)).powerset := fun A _ => mem_powerset.mpr (subset_univ _)
  calc H.card ≤ (univ : Finset (Fin N)).powerset.card := card_le_card this
    _ = 2 ^ N := by rw [card_powerset, card_univ, Fintype.card_fin]

lemma card_le_Tcw {N m w : ℕ} {H : Finset (Finset (Fin N))} (hw : ∀ A ∈ H, A.card = w)
    (hH : IsDisjunctFam m H) : H.card ≤ Tcw N m w :=
  le_csSup (Tcw_set_bdd N m w) ⟨H, hw, hH, rfl⟩

lemma exists_Tcw (N m w : ℕ) : ∃ H : Finset (Finset (Fin N)), (∀ A ∈ H, A.card = w) ∧
    IsDisjunctFam m H ∧ H.card = Tcw N m w := by
  have hne : ({k | ∃ H : Finset (Finset (Fin N)), (∀ A ∈ H, A.card = w) ∧ IsDisjunctFam m H ∧
      H.card = k} : Set ℕ).Nonempty :=
    ⟨0, ∅, by simp, by intro A hA; simp at hA, rfl⟩
  exact Nat.sSup_mem hne (Tcw_set_bdd N m w)

/-- A family of `w`-sets with `w = 0` or `w = N` has at most one member. -/
lemma card_le_one_of_extreme {N w : ℕ} {H : Finset (Finset (Fin N))} (hw : ∀ A ∈ H, A.card = w)
    (hext : w = 0 ∨ w = N) : H.card ≤ 1 := by
  rw [card_le_one]
  intro A hA B hB
  rcases hext with hext | hext
  · rw [hext] at hw
    rw [card_eq_zero.mp (hw A hA), card_eq_zero.mp (hw B hB)]
  · have hA' := hw A hA; have hB' := hw B hB
    rw [hext] at hA' hB'
    have eA : A = univ := by
      rw [← card_eq_iff_eq_univ, hA', Fintype.card_fin]
    have eB : B = univ := by
      rw [← card_eq_iff_eq_univ, hB', Fintype.card_fin]
    rw [eA, eB]

/-- Padding: a subfamily of at most `m` members of `H.erase A` covering `A` contradicts
`m`-disjunctness when `H.erase A` has at least `m` members. -/
lemma not_cover_of_disjunct {N m : ℕ} {H : Finset (Finset (Fin N))} (hH : IsDisjunctFam m H)
    {A : Finset (Fin N)} (hA : A ∈ H) (hcard : m ≤ (H.erase A).card)
    {B : Finset (Finset (Fin N))} (hB : B ⊆ H.erase A) (hBm : B.card ≤ m) :
    ¬ A ⊆ B.sup id := by
  intro hcov
  obtain ⟨S', hBS', hS'H, hS'c⟩ := exists_subsuperset_card_eq hB hBm hcard
  exact hH A hA S' hS'H hS'c (hcov.trans (sup_mono hBS'))

/-! ### The combinatorial core -/

/-- **Core of Lemma 1.** For an `m`-disjunct family `H` of `w`-subsets with `|H| > m`, `w ≥ 1`,
and `k = ⌈w/m⌉`: `|H| · C(w,k) ≤ m · C(N,k)`. -/
lemma card_mul_choose_le {N m w : ℕ} (hm : 1 ≤ m) (hw1 : 1 ≤ w) {H : Finset (Finset (Fin N))}
    (hw : ∀ A ∈ H, A.card = w) (hH : IsDisjunctFam m H) (hT : m < H.card) :
    H.card * w.choose ((w + m - 1) / m) ≤ m * N.choose ((w + m - 1) / m) := by
  classical
  set k := (w + m - 1) / m with hk
  have hk1 : 1 ≤ k := by rw [hk, Nat.le_div_iff_mul_le (by omega)]; omega
  have hkw : k ≤ w := by
    rw [hk, Nat.div_le_iff_le_mul_add_pred (by omega)]
    have : w ≤ m * w := Nat.le_mul_of_pos_left w hm
    omega
  have hmk : w ≤ m * k := by
    have := Nat.lt_div_mul_add (a := w + m - 1) (b := m) (by omega)
    rw [← hk] at this
    have h2 : w + m - 1 < k * m + m := this
    have : m * k = k * m := Nat.mul_comm _ _
    omega
  let P : Finset (Fin N) → Finset (Finset (Fin N)) := fun A =>
    (A.powersetCard k).filter (fun S => ∀ B ∈ H.erase A, ¬ S ⊆ B)
  -- each member has at least C(w,k)/m private k-subsets
  have hpriv : ∀ A ∈ H, w.choose k ≤ m * (P A).card := by
    intro A hA
    have hAc := hw A hA
    have hcard : m ≤ (H.erase A).card := by rw [card_erase_of_mem hA]; omega
    rw [← hAc]
    apply choose_le_mul_card_good A hk1 (by rw [hAc]; exact hkw) (by rw [hAc]; exact hmk)
    intro S hS hcov
    by_contra hno
    have hex : ∀ r ∈ range m, ∃ B ∈ H.erase A, S r ⊆ B := by
      intro r hr
      by_contra hcon
      push_neg at hcon
      exact hno ⟨r, hr, hcon⟩
    choose! Bf hBf using hex
    apply not_cover_of_disjunct hH hA hcard (B := (range m).image Bf)
    · intro B hB
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hB
      exact (hBf r hr).1
    · exact card_image_le.trans (by rw [card_range])
    · intro x hx
      obtain ⟨r, hr, hxr⟩ := mem_biUnion.mp (hcov hx)
      have hxB : x ∈ Bf r := (hBf r hr).2 hxr
      exact mem_sup.mpr ⟨Bf r, mem_image.mpr ⟨r, hr, rfl⟩, hxB⟩
  -- the private families are pairwise disjoint subfamilies of `([N] choose k)`
  have hdisj : (H : Set (Finset (Fin N))).PairwiseDisjoint P := by
    intro A hA A' hA' hne
    rw [Function.onFun, disjoint_left]
    intro S hS hS'
    have h1 := (mem_filter.mp hS).2
    have h2 := (mem_powersetCard.mp (mem_filter.mp hS').1).1
    exact h1 A' (mem_erase.mpr ⟨hne.symm, hA'⟩) h2
  have hsub : H.biUnion P ⊆ powersetCard k (univ : Finset (Fin N)) := by
    intro S hS
    obtain ⟨A, -, hSA⟩ := mem_biUnion.mp hS
    rw [mem_powersetCard]
    exact ⟨subset_univ _, (mem_powersetCard.mp (mem_filter.mp hSA).1).2⟩
  have hsum : ∑ A ∈ H, (P A).card ≤ N.choose k := by
    rw [← card_biUnion hdisj]
    calc (H.biUnion P).card ≤ (powersetCard k (univ : Finset (Fin N))).card := card_le_card hsub
      _ = N.choose k := by rw [card_powersetCard, card_univ, Fintype.card_fin]
  calc H.card * w.choose k = ∑ A ∈ H, w.choose k := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ A ∈ H, m * (P A).card := sum_le_sum hpriv
    _ = m * ∑ A ∈ H, (P A).card := by rw [mul_sum]
    _ ≤ m * N.choose k := Nat.mul_le_mul_left m hsum

/-- Stepping down from `⌈w/m⌉` to `⌊w/m⌋`: `|H| · C(w,k₀) ≤ m N · C(N,k₀)` with `k₀ = ⌊w/m⌋ ≥ 1`. -/
lemma card_mul_choose_floor_le {N m w : ℕ} (hm : 1 ≤ m) (hw1 : 1 ≤ w) (hwN : w ≤ N)
    {H : Finset (Finset (Fin N))}
    (hw : ∀ A ∈ H, A.card = w) (hH : IsDisjunctFam m H) (hT : m < H.card) (hk0 : 1 ≤ w / m) :
    H.card * w.choose (w / m) ≤ m * N * N.choose (w / m) := by
  have hcore := card_mul_choose_le hm hw1 hw hH hT
  set k0 := w / m with hk0def
  have hceil : (w + m - 1) / m = k0 ∨ (w + m - 1) / m = k0 + 1 := by
    have h1 : k0 ≤ (w + m - 1) / m := Nat.div_le_div_right (by omega)
    have h2 : (w + m - 1) / m ≤ k0 + 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      have := Nat.lt_div_mul_add (a := w) (b := m) (by omega)
      rw [← hk0def] at this
      have e : m * (k0 + 1) = k0 * m + m := by ring
      omega
    omega
  rcases hceil with h | h
  · rw [h] at hcore
    calc H.card * w.choose k0 ≤ m * N.choose k0 := hcore
      _ ≤ m * N * N.choose k0 := by
          apply Nat.mul_le_mul_right; exact Nat.le_mul_of_pos_right m (by omega)
  · rw [h] at hcore
    -- m ≥ 2 here, so k0 < w
    have hm2 : 2 ≤ m := by
      by_contra hcon
      have : m = 1 := by omega
      subst this; simp at h
      rw [Nat.div_one] at hk0def; omega
    have hk0w : k0 < w := by
      rw [hk0def]; exact Nat.div_lt_self (by omega) (by omega)
    have e1 := Nat.choose_succ_right_eq w k0
    have e2 := Nat.choose_succ_right_eq N k0
    have hmul := Nat.mul_le_mul_right (k0 + 1) hcore
    -- H.card * C(w,k0) * (w - k0) ≤ m * C(N,k0) * (N - k0)
    have h3 : H.card * w.choose k0 * (w - k0) ≤ m * N.choose k0 * (N - k0) := by
      calc H.card * w.choose k0 * (w - k0) = H.card * (w.choose (k0 + 1) * (k0 + 1)) := by
              rw [e1]; ring
        _ = H.card * w.choose (k0 + 1) * (k0 + 1) := by ring
        _ ≤ m * N.choose (k0 + 1) * (k0 + 1) := hmul
        _ = m * (N.choose (k0 + 1) * (k0 + 1)) := by ring
        _ = m * N.choose k0 * (N - k0) := by rw [e2]; ring
    have h4 : m * N.choose k0 * (N - k0) ≤ m * N * N.choose k0 * (w - k0) := by
      have : N - k0 ≤ N * (w - k0) := by
        calc N - k0 ≤ N := Nat.sub_le _ _
          _ ≤ N * (w - k0) := Nat.le_mul_of_pos_right N (by omega)
      calc m * N.choose k0 * (N - k0) ≤ m * N.choose k0 * (N * (w - k0)) :=
            Nat.mul_le_mul_left _ this
        _ = m * N * N.choose k0 * (w - k0) := by ring
    have h5 := h3.trans h4
    exact Nat.le_of_mul_le_mul_right h5 (by omega)

/-! ### Entropy bounds on binomial coefficients (bits) -/

lemma two_rpow_eq_exp (x : ℝ) : (2 : ℝ) ^ (x / Real.log 2) = Real.exp x := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  congr 1; field_simp

lemma choose_le_two_pow {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) :
    (n.choose j : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * h2 ((j : ℝ) / n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have heq : (2 : ℝ) ^ ((n : ℝ) * h2 ((j : ℝ) / n)) = Real.exp (n * binEntropy ((j : ℝ) / n)) := by
    rw [← two_rpow_eq_exp]; unfold h2; ring_nf
  rw [heq]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  rcases eq_or_lt_of_le hj with rfl | hjn
  · simp [div_self hn0.ne']
  apply InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson.choose_upper
    ⟨by positivity, by rw [div_lt_one hn0]; exact_mod_cast hjn⟩ hj (by field_simp)

lemma two_pow_le_choose {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) :
    (2 : ℝ) ^ ((n : ℝ) * h2 ((j : ℝ) / n)) ≤ ((n : ℝ) + 1) * n.choose j := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have heq : (2 : ℝ) ^ ((n : ℝ) * h2 ((j : ℝ) / n)) = Real.exp (n * binEntropy ((j : ℝ) / n)) := by
    rw [← two_rpow_eq_exp]; unfold h2; ring_nf
  rw [heq]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · first | simp | (simp; linarith)
  rcases eq_or_lt_of_le hj with rfl | hjn
  · first | simp [div_self hn0.ne'] | (simp [div_self hn0.ne']; linarith)
  exact InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson.choose_lower
    ⟨by positivity, by rw [div_lt_one hn0]; exact_mod_cast hjn⟩ hj (by field_simp)

/-! ### Monotonicity of `θ ↦ h₂(θ p) - p h₂(θ)` -/

lemma gfun_monotoneOn {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    MonotoneOn (fun θ : ℝ => h2 (θ * p) - p * h2 θ) (Set.Icc 0 1) := by
  have hl := log_two_pos'
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · exact ((continuous_h2.comp (continuous_id.mul continuous_const)).sub
      (continuous_const.mul continuous_h2)).continuousOn
  · intro θ hθ
    rw [interior_Icc] at hθ
    have hθp0 : θ * p ≠ 0 := by have := hθ.1; positivity
    have hθp1 : θ * p ≠ 1 := by nlinarith [hθ.2]
    have d1 := (Real.hasDerivAt_binEntropy hθp0 hθp1).comp θ (hasDerivAt_mul_const p)
    have d2 := Real.hasDerivAt_binEntropy hθ.1.ne' hθ.2.ne
    have : HasDerivAt (fun θ : ℝ => h2 (θ * p) - p * h2 θ)
        ((Real.log (1 - θ * p) - Real.log (θ * p)) * p / Real.log 2 -
          p * ((Real.log (1 - θ) - Real.log θ) / Real.log 2)) θ := by
      unfold h2
      exact (d1.div_const _).sub ((d2.div_const _).const_mul p)
    exact this.differentiableAt.differentiableWithinAt
  · intro θ hθ
    rw [interior_Icc] at hθ
    have hθ0 := hθ.1; have hθ1 := hθ.2
    have hθp0 : θ * p ≠ 0 := by positivity
    have hθp1 : θ * p ≠ 1 := by nlinarith
    have d1 := (Real.hasDerivAt_binEntropy hθp0 hθp1).comp θ (hasDerivAt_mul_const p)
    have d2 := Real.hasDerivAt_binEntropy hθ0.ne' hθ1.ne
    have hd : HasDerivAt (fun θ : ℝ => h2 (θ * p) - p * h2 θ)
        ((Real.log (1 - θ * p) - Real.log (θ * p)) * p / Real.log 2 -
          p * ((Real.log (1 - θ) - Real.log θ) / Real.log 2)) θ := by
      unfold h2
      exact (d1.div_const _).sub ((d2.div_const _).const_mul p)
    rw [hd.deriv]
    have hlog : Real.log p + Real.log (1 - θ) ≤ Real.log (1 - θ * p) := by
      rw [← Real.log_mul hp0.ne' (by linarith)]
      exact Real.log_le_log (by nlinarith) (by nlinarith)
    rw [Real.log_mul hθ0.ne' hp0.ne']
    have : 0 ≤ p * (Real.log (1 - θ * p) - Real.log p - Real.log (1 - θ)) / Real.log 2 :=
      div_nonneg (mul_nonneg hp0.le (by linarith)) hl.le
    have e : (Real.log (1 - θ * p) - (Real.log θ + Real.log p)) * p / Real.log 2 -
        p * ((Real.log (1 - θ) - Real.log θ) / Real.log 2) =
        p * (Real.log (1 - θ * p) - Real.log p - Real.log (1 - θ)) / Real.log 2 := by
      field_simp; ring
    rw [e]; exact this

/-! ### Lemma 1 -/

/-- **Lemma 1 (private `⌈w/m⌉`-subset packing).** For all `m ≥ 1`, `N ≥ 1`, `0 ≤ w ≤ N`,
`T(N,m,w) ≤ m N (N+1) 2^{N b₁(m, w/N)}`. -/
theorem packing {N m w : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) (hw : w ≤ N) :
    (Tcw N m w : ℝ) ≤ m * N * (N + 1) * (2 : ℝ) ^ ((N : ℝ) * b1 m ((w : ℝ) / N)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpmem : (w : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one hN0]; exact_mod_cast hw⟩
  have hb1 : 0 ≤ b1 m ((w : ℝ) / N) := b1_nonneg hm hpmem
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * b1 m ((w : ℝ) / N)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hbase : (m : ℝ) ≤ m * N * (N + 1) * (2 : ℝ) ^ ((N : ℝ) * b1 m ((w : ℝ) / N)) := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have : (1 : ℝ) ≤ N * (N + 1) * (2 : ℝ) ^ ((N : ℝ) * b1 m ((w : ℝ) / N)) := by
      have : (1 : ℝ) ≤ N * (N + 1) := by nlinarith
      nlinarith
    nlinarith
  obtain ⟨H, hwH, hH, hcard⟩ := exists_Tcw N m w
  rw [← hcard]
  by_cases hT : H.card ≤ m
  · exact le_trans (by exact_mod_cast hT) hbase
  push_neg at hT
  -- extreme weights force |H| ≤ 1 ≤ m
  have hw1 : 1 ≤ w := by
    by_contra h0
    have := card_le_one_of_extreme hwH (Or.inl (by omega)); omega
  have hwN : w ≤ N - 1 := by
    by_contra h0
    have := card_le_one_of_extreme hwH (Or.inr (by omega)); omega
  have hp0 : 0 < (w : ℝ) / N := by positivity
  have hp1 : (w : ℝ) / N < 1 := by
    rw [div_lt_one hN0]; exact_mod_cast (show w < N by omega)
  by_cases hk0 : w / m = 0
  · -- k = 1: |H| w ≤ m N
    have hcore := card_mul_choose_le hm hw1 hwH hH hT
    have hk : (w + m - 1) / m = 1 := by
      have hwm : w < m := by
        rcases Nat.lt_or_ge w m with h | h
        · exact h
        · exfalso; have := Nat.div_pos h (by omega); omega
      rw [Nat.div_eq_iff (by omega)]; omega
    rw [hk, Nat.choose_one_right, Nat.choose_one_right] at hcore
    have hcr : (H.card : ℝ) * w ≤ m * N := by exact_mod_cast hcore
    have hw1' : (1 : ℝ) ≤ w := by exact_mod_cast hw1
    have : (H.card : ℝ) ≤ m * N := by nlinarith
    calc (H.card : ℝ) ≤ m * N := this
      _ ≤ m * N * (N + 1) * (2 : ℝ) ^ ((N : ℝ) * b1 m ((w : ℝ) / N)) := by
          have h1 : (1 : ℝ) ≤ (N + 1) * (2 : ℝ) ^ ((N : ℝ) * b1 m ((w : ℝ) / N)) := by
            nlinarith
          have : (0 : ℝ) ≤ m * N := by positivity
          nlinarith
  have hk0' : 1 ≤ w / m := Nat.pos_of_ne_zero hk0
  have hcore := card_mul_choose_floor_le hm hw1 (by omega) hwH hH hT hk0'
  set k0 := w / m with hk0def
  have hk0w : k0 ≤ w := Nat.div_le_self _ _
  have hk0m : (k0 : ℝ) * m ≤ w := by exact_mod_cast Nat.div_mul_le_self w m
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw1
  -- real form of the core inequality
  have hreal : (H.card : ℝ) * w.choose k0 ≤ m * N * N.choose k0 := by exact_mod_cast hcore
  have hU := choose_le_two_pow hN (show k0 ≤ N by omega)
  have hL := two_pow_le_choose hw1 hk0w
  have hCw : (0 : ℝ) < w.choose k0 := by exact_mod_cast Nat.choose_pos hk0w
  -- exponent comparison via monotonicity in θ
  set p := (w : ℝ) / N with hpdef
  set θ := (k0 : ℝ) / w with hθdef
  have hθmem : θ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rw [hθdef, div_le_one hw0]; exact_mod_cast hk0w⟩
  have hinv : (1 / (m : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := inv_nat_mem
  have hθm : θ ≤ 1 / m := by
    rw [hθdef, div_le_div_iff₀ hw0 (by linarith)]; linarith
  have hmono := gfun_monotoneOn hp0 hp1.le hθmem hinv hθm
  simp only at hmono
  have e1 : (k0 : ℝ) / N = θ * p := by rw [hθdef, hpdef]; field_simp
  have e2 : (1 / (m : ℝ)) * p = p / m := by ring
  rw [e2] at hmono
  have hexp : (N : ℝ) * h2 ((k0 : ℝ) / N) - (w : ℝ) * h2 ((k0 : ℝ) / w) ≤ (N : ℝ) * b1 m p := by
    rw [e1, ← hθdef]
    have hwp : (w : ℝ) = N * p := by rw [hpdef]; field_simp
    rw [hwp]
    unfold b1
    nlinarith
  -- assemble
  have hstep1 : (H.card : ℝ) ≤ m * N * N.choose k0 / w.choose k0 := by
    rw [le_div_iff₀ hCw]; exact hreal
  have hwN' : (w : ℝ) + 1 ≤ N + 1 := by
    have : (w : ℝ) ≤ N := by exact_mod_cast hw
    linarith
  have hA : (2 : ℝ) ^ ((N : ℝ) * h2 ((k0 : ℝ) / N)) =
      (2 : ℝ) ^ ((N : ℝ) * h2 ((k0 : ℝ) / N) - (w : ℝ) * h2 ((k0 : ℝ) / w)) *
        (2 : ℝ) ^ ((w : ℝ) * h2 ((k0 : ℝ) / w)) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  have hB : (2 : ℝ) ^ ((N : ℝ) * h2 ((k0 : ℝ) / N) - (w : ℝ) * h2 ((k0 : ℝ) / w)) ≤
      (2 : ℝ) ^ ((N : ℝ) * b1 m p) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ ((w : ℝ) * h2 ((k0 : ℝ) / w)) := by positivity
  have hpos3 : (0 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * b1 m p) := by positivity
  calc (H.card : ℝ) ≤ m * N * N.choose k0 / w.choose k0 := hstep1
    _ ≤ m * N * (2 : ℝ) ^ ((N : ℝ) * h2 ((k0 : ℝ) / N)) / w.choose k0 := by
        apply div_le_div_of_nonneg_right _ hCw.le
        exact mul_le_mul_of_nonneg_left hU (by positivity)
    _ = m * N * (2 : ℝ) ^ ((N : ℝ) * h2 ((k0 : ℝ) / N) - (w : ℝ) * h2 ((k0 : ℝ) / w)) *
          ((2 : ℝ) ^ ((w : ℝ) * h2 ((k0 : ℝ) / w)) / w.choose k0) := by
        rw [hA]; ring
    _ ≤ m * N * (2 : ℝ) ^ ((N : ℝ) * b1 m p) * ((w : ℝ) + 1) := by
        have hq : (2 : ℝ) ^ ((w : ℝ) * h2 ((k0 : ℝ) / w)) / w.choose k0 ≤ (w : ℝ) + 1 := by
          rw [div_le_iff₀ hCw]; exact hL
        have hq0 : 0 ≤ (2 : ℝ) ^ ((w : ℝ) * h2 ((k0 : ℝ) / w)) / w.choose k0 := by positivity
        have hmN : (0 : ℝ) ≤ m * N := by positivity
        calc m * N * (2 : ℝ) ^ ((N : ℝ) * h2 ((k0 : ℝ) / N) - (w : ℝ) * h2 ((k0 : ℝ) / w)) *
              ((2 : ℝ) ^ ((w : ℝ) * h2 ((k0 : ℝ) / w)) / w.choose k0)
            ≤ m * N * (2 : ℝ) ^ ((N : ℝ) * b1 m p) *
              ((2 : ℝ) ^ ((w : ℝ) * h2 ((k0 : ℝ) / w)) / w.choose k0) := by
              apply mul_le_mul_of_nonneg_right _ hq0
              exact mul_le_mul_of_nonneg_left hB hmN
          _ ≤ m * N * (2 : ℝ) ^ ((N : ℝ) * b1 m p) * ((w : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hq (by positivity)
    _ ≤ m * N * (N + 1) * (2 : ℝ) ^ ((N : ℝ) * b1 m p) := by
        have : (0 : ℝ) ≤ m * N * (2 : ℝ) ^ ((N : ℝ) * b1 m p) := by positivity
        nlinarith

end InfoTheory.PaperProofs.CoverFreeFamilyRateBounds

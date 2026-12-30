import InfoTheory.PaperProofs.PauliHashingGapSupport.Sharpness

/-!
# Theorem 3: Exact Optimality on Growing BB84 Blocks

Formalizes Section V (`thm:block`) of *"The Hashing Gap of Low-Noise Qubit Pauli Channels"*:
- Divided difference upper bound `(ln a - ln b) / (a - b) ≤ 1 / √(a b)` (`logDivDiff_le_inv_sqrt`).
- Scalar clipping inequalities for `F(x) = x ln x - x + 1` (`klScalar_nonneg`, `klScalar_eq_zero_iff`,
  `clip_quad_bound`, `clip_tail_bound`).
- Unconditional random-subset retention inequality `∑_k r^{w(k)} a_k ≤ (1 + r)^n`
  (`random_subset_retention`).
- Weighted `ℓ^2` triangle inequality and exact uniqueness criterion (`theorem3_criterion_forces_zero`).
- Simultaneous asymptotic range `1 ≤ n ≤ K q^{-3/2} ln(1/q)` for every fixed `0 < K < 1/8`
  (`theorem3_simultaneous_range`).
-/

open scoped BigOperators Matrix ComplexOrder Topology
open Filter

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-! ### Divided difference bound `(ln a - ln b) / (a - b) ≤ 1 / √(a b)` -/

theorem logDivDiff_le_inv_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logDivDiff a b ≤ 1 / Real.sqrt (a * b) := by
  have haux : ∀ u v : ℝ, 0 < u → u < v →
      (Real.log v - Real.log u) / (v - u) ≤ 1 / Real.sqrt (u * v) := by
    intro u v hu huv
    let t := Real.sqrt (v / u)
    have ht1 : 1 < t := by
      have : (1 : ℝ) ^ 2 < v / u := by rw [one_pow, one_lt_div hu]; linarith
      exact Real.lt_sqrt_of_sq_lt this
    have ht0 : 0 < t := by linarith
    have hpsi : 0 ≤ t - t⁻¹ - 2 * Real.log t := by
      have hderiv : ∀ s ∈ Set.Icc (1 : ℝ) t,
          HasDerivAt (fun x => x - x⁻¹ - 2 * Real.log x) (1 + s⁻¹ ^ 2 - 2 * s⁻¹) s := by
        intro s hs
        have hs0 : s ≠ 0 := by linarith [hs.1]
        have h1 : HasDerivAt (fun x : ℝ => x - x⁻¹) (1 - (-(s ^ 2)⁻¹)) s :=
          (hasDerivAt_id s).sub (hasDerivAt_inv hs0)
        have h2 : HasDerivAt (fun x : ℝ => 2 * Real.log x) (2 * s⁻¹) s :=
          (Real.hasDerivAt_log hs0).const_mul 2
        convert h1.sub h2 using 1
        field_simp [hs0]; ring
      have hmono : MonotoneOn (fun x => x - x⁻¹ - 2 * Real.log x) (Set.Icc 1 t) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 1 t)
        · intro s hs; exact (hderiv s hs).continuousAt.continuousWithinAt
        · intro s hs; exact (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [(hderiv s (interior_subset hs)).deriv]
          have : 1 + s⁻¹ ^ 2 - 2 * s⁻¹ = (1 - s⁻¹) ^ 2 := by ring
          rw [this]; exact sq_nonneg _
      have h := hmono ⟨le_rfl, ht1.le⟩ ⟨ht1.le, le_rfl⟩ ht1.le
      simp at h
      linarith
    have hv0 : v ≠ 0 := by linarith
    have hlog_eq : Real.log v - Real.log u = 2 * Real.log t := by
      have htsq : t ^ (2 : ℕ) = v / u := Real.sq_sqrt (div_pos (by linarith) hu).le
      rw [← Real.log_div hv0 hu.ne', ← htsq, Real.log_pow]; push_cast; rfl
    have hvu : v - u = u * t * (t - t⁻¹) := by
      have htsq : t ^ 2 = v / u := Real.sq_sqrt (div_pos (by linarith) hu).le
      have hmul : u * t * (t - t⁻¹) = u * t ^ 2 - u := by field_simp [ht0.ne']
      rw [hmul, htsq]; field_simp [hu.ne']
    have hsqrt : Real.sqrt (u * v) = u * t := by
      have htsq : t ^ 2 = v / u := Real.sq_sqrt (div_pos (by linarith) hu).le
      have h1 : (u * t) ^ 2 = u * v := by
        calc (u * t) ^ 2 = u ^ 2 * t ^ 2 := by ring
          _ = u ^ 2 * (v / u) := by rw [htsq]
          _ = u * v := by field_simp [hu.ne']
      rw [← h1, Real.sqrt_sq (mul_nonneg hu.le ht0.le)]
    rw [hlog_eq, hvu, hsqrt]
    have hden1 : 0 < u * t * (t - t⁻¹) := by
      have : 0 < t - t⁻¹ := by
        have : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht1
        linarith
      positivity
    rw [div_le_div_iff₀ hden1 (mul_pos hu ht0)]
    have : 2 * Real.log t * (u * t) ≤ 1 * (u * t * (t - t⁻¹)) := by
      have := mul_le_mul_of_nonneg_left hpsi (mul_pos hu ht0).le
      linarith
    exact this
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · unfold logDivDiff
    simp only [hlt.ne, ↓reduceIte]
    rw [← neg_sub (Real.log b) (Real.log a), ← neg_sub b a, neg_div_neg_eq]
    exact haux a b ha hlt
  · unfold logDivDiff
    simp only [↓reduceIte, Real.sqrt_mul_self ha.le, le_rfl]
  · rw [logDivDiff_symm, mul_comm]
    unfold logDivDiff
    simp only [hgt.ne, ↓reduceIte]
    rw [← neg_sub (Real.log a) (Real.log b), ← neg_sub a b, neg_div_neg_eq]
    exact haux b a hb hgt

/-! ### Scalar clipping inequalities for `F(x) = x ln x - x + 1` -/

theorem hasDerivAt_klScalar {t : ℝ} (ht : 0 < t) : HasDerivAt klScalar (Real.log t) t := by
  have h1 : HasDerivAt (fun s => s * Real.log s) (1 * Real.log t + t * t⁻¹) t :=
    (hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')
  have h2 : HasDerivAt (fun s => s * Real.log s - s + 1) (1 * Real.log t + t * t⁻¹ - 1 + 0) t :=
    (h1.sub (hasDerivAt_id t)).add (hasDerivAt_const t (1 : ℝ))
  have h3 : 1 * Real.log t + t * t⁻¹ - 1 + 0 = Real.log t := by field_simp [ht.ne']; ring
  rw [h3] at h2
  exact h2

theorem klScalar_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ klScalar x := by
  unfold klScalar
  by_cases h0 : x = 0
  · subst h0; simp
  · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have hmul := mul_le_mul_of_nonneg_left h hpos.le
    have hcancel : x * (x⁻¹ - 1) = 1 - x := by field_simp [hpos.ne']
    linarith

theorem klScalar_eq_zero_iff {x : ℝ} (hx : 0 ≤ x) : klScalar x = 0 ↔ x = 1 := by
  constructor
  · intro heq
    by_cases h0 : x = 0
    · subst h0; simp [klScalar] at heq
    · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
      by_contra hne
      have hne_inv : x⁻¹ ≠ 1 := fun h => hne (by simpa using congrArg Inv.inv h)
      have hlt : Real.log x⁻¹ < x⁻¹ - 1 := Real.log_lt_sub_one_of_pos (inv_pos.mpr hpos) hne_inv
      rw [Real.log_inv] at hlt
      have hmul := mul_lt_mul_of_pos_left hlt hpos
      have hcancel : x * (x⁻¹ - 1) = 1 - x := by field_simp [hpos.ne']
      unfold klScalar at heq
      linarith
  · rintro rfl; simp [klScalar]

theorem klScalar_mono_ge_one : MonotoneOn klScalar (Set.Ici 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
  · intro x hx
    exact (hasDerivAt_klScalar (lt_of_lt_of_le zero_lt_one hx)).continuousAt.continuousWithinAt
  · intro x hx
    exact (hasDerivAt_klScalar (lt_of_lt_of_le zero_lt_one (interior_subset hx))).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx1 : 1 ≤ x := interior_subset hx
    rw [(hasDerivAt_klScalar (lt_of_lt_of_le zero_lt_one hx1)).deriv]
    exact Real.log_nonneg hx1

/-- Clipping quadratic inequality: `(min x 2 - 1)^2 ≤ 4 F(x)` for all `x ≥ 0`. -/
theorem clip_quad_bound {x : ℝ} (hx : 0 ≤ x) :
    (min x 2 - 1) ^ 2 ≤ 4 * klScalar x := by
  let φ : ℝ → ℝ := fun t => 4 * klScalar t - (t - 1) ^ 2
  let φ' : ℝ → ℝ := fun t => 4 * Real.log t - 2 * (t - 1)
  have hφ_deriv : ∀ t : ℝ, 0 < t → HasDerivAt φ (φ' t) t := by
    intro t ht
    have hF := hasDerivAt_klScalar ht
    have hq : HasDerivAt (fun s : ℝ => (s - 1) ^ 2) (2 * (t - 1)) t := by
      have h : HasDerivAt (fun s : ℝ => (s - 1) ^ 2) (2 * (t - 1) ^ (2 - 1) * (1 - 0)) t :=
        ((hasDerivAt_id t).sub (hasDerivAt_const t (1 : ℝ))).pow 2
      have heq : 2 * (t - 1) ^ (2 - 1) * (1 - 0) = 2 * (t - 1) := by ring
      rwa [heq] at h
    exact (hF.const_mul 4).sub hq
  have hφ'_deriv : ∀ t : ℝ, 0 < t → HasDerivAt φ' (4 * t⁻¹ - 2) t := by
    intro t ht
    have h1 := (Real.hasDerivAt_log ht.ne').const_mul 4
    have h2 : HasDerivAt (fun s : ℝ => 2 * (s - 1)) (2 * (1 - 0)) t :=
      ((hasDerivAt_id t).sub (hasDerivAt_const t (1 : ℝ))).const_mul 2
    have h3 := h1.sub h2
    have heq : 4 * t⁻¹ - 2 * (1 - 0) = 4 * t⁻¹ - 2 := by ring
    rwa [heq] at h3
  have hφ'_mono : MonotoneOn φ' (Set.Ioc 0 2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 2)
    · intro t ht; exact (hφ'_deriv t ht.1).continuousAt.continuousWithinAt
    · intro t ht; exact (hφ'_deriv t (interior_subset ht).1).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ioc 0 2 := interior_subset ht
      rw [(hφ'_deriv t ht'.1).deriv]
      have : 2 ≤ 4 * t⁻¹ := by
        rw [mul_comm, ← div_eq_inv_mul, le_div_iff₀ ht'.1]; linarith [ht'.2]
      linarith
  have hφ'_one : φ' 1 = 0 := by simp [φ']
  have hφ_on_Ioc : ∀ t ∈ Set.Ioc (0 : ℝ) 2, 0 ≤ φ t := by
    intro t ht
    by_cases ht1 : t ≤ 1
    · have hanti : AntitoneOn φ (Set.Icc t 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc t 1)
        · intro s hs; exact (hφ_deriv s (lt_of_lt_of_le ht.1 hs.1)).continuousAt.continuousWithinAt
        · intro s hs; exact (hφ_deriv s (lt_of_lt_of_le ht.1 (interior_subset hs).1)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs' := interior_subset hs
          have hspos : 0 < s := lt_of_lt_of_le ht.1 hs'.1
          rw [(hφ_deriv s hspos).deriv, ← hφ'_one]
          exact hφ'_mono ⟨hspos, by linarith [hs'.2]⟩ ⟨zero_lt_one, by norm_num⟩ hs'.2
      have h := hanti ⟨le_rfl, ht1⟩ ⟨ht1, le_rfl⟩ ht1
      simpa [φ, klScalar] using h
    · have ht1' : 1 ≤ t := le_of_not_ge ht1
      have hmono : MonotoneOn φ (Set.Icc 1 t) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 1 t)
        · intro s hs; exact (hφ_deriv s (lt_of_lt_of_le zero_lt_one hs.1)).continuousAt.continuousWithinAt
        · intro s hs; exact (hφ_deriv s (lt_of_lt_of_le zero_lt_one (interior_subset hs).1)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs' := interior_subset hs
          have hspos : 0 < s := lt_of_lt_of_le zero_lt_one hs'.1
          rw [(hφ_deriv s hspos).deriv, ← hφ'_one]
          exact hφ'_mono ⟨zero_lt_one, by norm_num⟩ ⟨hspos, hs'.2.trans ht.2⟩ hs'.1
      have h := hmono ⟨le_rfl, ht1'⟩ ⟨ht1', le_rfl⟩ ht1'
      simpa [φ, klScalar] using h
  by_cases h0 : x = 0
  · subst h0; norm_num [klScalar]
  · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
    by_cases hx2 : x ≤ 2
    · rw [min_eq_left hx2]
      have := hφ_on_Ioc x ⟨hpos, hx2⟩
      simp only [φ] at this
      linarith
    · have hx2' : 2 ≤ x := le_of_not_ge hx2
      rw [min_eq_right hx2']
      have h2 := hφ_on_Ioc 2 ⟨by norm_num, le_rfl⟩
      have hmono := klScalar_mono_ge_one (show (1 : ℝ) ≤ 2 by norm_num)
        (show (1 : ℝ) ≤ x by linarith) hx2'
      simp only [φ] at h2
      linarith

/-- Clipping tail inequality: `(x - 2)_+ ln 2 ≤ F(x)` for all `x ≥ 0`. -/
theorem clip_tail_bound {x : ℝ} (hx : 0 ≤ x) :
    max (x - 2) 0 * Real.log 2 ≤ klScalar x := by
  by_cases hx2 : x ≤ 2
  · rw [max_eq_right (by linarith), zero_mul]
    exact klScalar_nonneg hx
  · have hx2' : 2 ≤ x := le_of_not_ge hx2
    rw [max_eq_left (by linarith)]
    let g : ℝ → ℝ := fun t => klScalar t - (t - 2) * Real.log 2
    have hderiv : ∀ t ∈ Set.Icc (2 : ℝ) x, HasDerivAt g (Real.log t - Real.log 2) t := by
      intro t ht
      have hpos : 0 < t := by linarith [ht.1]
      have hF := hasDerivAt_klScalar hpos
      have hl : HasDerivAt (fun s : ℝ => (s - 2) * Real.log 2) ((1 - 0) * Real.log 2) t :=
        ((hasDerivAt_id t).sub (hasDerivAt_const t (2 : ℝ))).mul_const (Real.log 2)
      have hsub := hF.sub hl
      have heq : Real.log t - (1 - 0) * Real.log 2 = Real.log t - Real.log 2 := by ring
      rwa [heq] at hsub
    have hmono : MonotoneOn g (Set.Icc 2 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 2 x)
      · intro t ht; exact (hderiv t ht).continuousAt.continuousWithinAt
      · intro t ht; exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        rw [(hderiv t ht').deriv]
        linarith [Real.log_le_log (by norm_num) ht'.1]
    have h := hmono ⟨le_rfl, hx2'⟩ ⟨hx2', le_rfl⟩ hx2'
    have hg2 : 0 ≤ g 2 := by
      simp only [g, klScalar, sub_self, zero_mul, sub_zero]
      linarith [Real.log_two_gt_d9]
    simp only [g] at h
    linarith

/-! ### Unconditional random-subset retention inequality -/

/-- Support of an `n`-qubit Pauli string `k : Fin n → Fin 4`. -/
def pauliStringSupp {n : ℕ} (k : Fin n → Fin 4) : Finset (Fin n) :=
  Finset.univ.filter fun i => k i ≠ 0

/-- Total bit weight `w(k) = ∑_i |k_i|` of an `n`-qubit Pauli string. -/
def pauliStringWeight {n : ℕ} (k : Fin n → Fin 4) : ℕ :=
  ∑ i : Fin n, pauliWeight (k i)

theorem pauliStringSupp_card_le_weight {n : ℕ} (k : Fin n → Fin 4) :
    (pauliStringSupp k).card ≤ pauliStringWeight k := by
  unfold pauliStringSupp pauliStringWeight
  calc (Finset.univ.filter fun i : Fin n => k i ≠ 0).card
      = ∑ _i ∈ Finset.univ.filter (fun i : Fin n => k i ≠ 0), 1 := by simp
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => k i ≠ 0), pauliWeight (k i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hne : k i ≠ 0 := (Finset.mem_filter.mp hi).2
        generalize hk : k i = x at hne ⊢
        fin_cases x
        · exact absurd rfl hne
        · decide
        · decide
        · decide
    _ ≤ ∑ i : Fin n, pauliWeight (k i) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Binomial subset-retention identity:
for any `S ⊆ Fin n` and `r ∈ ℝ`, `∑_{A : S ⊆ A} r^{|A|} (1 - r)^{n - |A|} = r^{|S|}`. -/
theorem sum_subset_retention {n : ℕ} (S : Finset (Fin n)) (r : ℝ) :
    ∑ A ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun A => S ⊆ A),
      r ^ A.card * (1 - r) ^ (n - A.card) = r ^ S.card := by
  -- Biject {A | S ⊆ A} with powerset of Sᶜ via B ↦ S ∪ B
  let C : Finset (Fin n) := Finset.univ \ S
  have hcardC : C.card = n - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  have hbij :
      ∑ A ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun A => S ⊆ A),
        r ^ A.card * (1 - r) ^ (n - A.card) =
      ∑ B ∈ C.powerset, r ^ (S.card + B.card) * (1 - r) ^ (C.card - B.card) := by
    refine Finset.sum_nbij' (fun A => A \ S) (fun B => S ∪ B) ?_ ?_ ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_powerset]
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨Finset.mem_univ x, hx.2⟩
    · intro B hB
      simp
    · intro A hA
      have hSA : S ⊆ A := (Finset.mem_filter.mp hA).2
      exact Finset.union_sdiff_of_subset hSA
    · intro B hB
      have hBC : B ⊆ C := Finset.mem_powerset.mp hB
      have hdisj : Disjoint S B :=
        Finset.disjoint_left.mpr fun x hxS hxB => (Finset.mem_sdiff.mp (hBC hxB)).2 hxS
      exact Finset.union_sdiff_cancel_left hdisj
    · intro A hA
      have hSA : S ⊆ A := (Finset.mem_filter.mp hA).2
      have hcardA : A.card = S.card + (A \ S).card := by
        have := Finset.card_sdiff_add_card_eq_card hSA
        omega
      rw [hcardA, hcardC]
      congr 2
      omega
  rw [hbij]
  have hpow : ∀ B ∈ C.powerset,
      r ^ (S.card + B.card) * (1 - r) ^ (C.card - B.card) =
        r ^ S.card * (r ^ B.card * (1 - r) ^ (C.card - B.card)) := by
    intro B _; rw [pow_add]; ring
  rw [Finset.sum_congr rfl hpow, ← Finset.mul_sum]
  -- Evaluate ∑_{B ⊆ C} r^{|B|} (1 - r)^{|C| - |B|} = (r + (1 - r))^{|C|} = 1
  have hbinom : ∑ B ∈ C.powerset, r ^ B.card * (1 - r) ^ (C.card - B.card) = (r + (1 - r)) ^ C.card := by
    induction C using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.powerset_insert, Finset.sum_union, Finset.card_insert_of_notMem ha]
      · rw [Finset.sum_image]
        · have h1 : ∑ x ∈ s.powerset, r ^ (insert a x).card * (1 - r) ^ (s.card + 1 - (insert a x).card) =
              r * ∑ x ∈ s.powerset, r ^ x.card * (1 - r) ^ (s.card - x.card) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x hx => ?_
            have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
            rw [Finset.card_insert_of_notMem hax, pow_succ]
            have : s.card + 1 - (x.card + 1) = s.card - x.card := by omega
            rw [this]; ring
          have h2 : ∑ x ∈ s.powerset, r ^ x.card * (1 - r) ^ (s.card + 1 - x.card) =
              (1 - r) * ∑ x ∈ s.powerset, r ^ x.card * (1 - r) ^ (s.card - x.card) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x hx => ?_
            have hle : x.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hx)
            have : s.card + 1 - x.card = (s.card - x.card) + 1 := by omega
            rw [this, pow_succ]; ring
          rw [h1, h2, ih, ← add_mul, pow_succ]; ring
        · intro x hx y hy hxy
          have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
          have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
          have := congrArg (fun t => t.erase a) hxy
          simpa [Finset.erase_insert hax, Finset.erase_insert hay] using this
      · rw [Finset.disjoint_left]
        intro x hx hx2
        rcases Finset.mem_image.mp hx2 with ⟨y, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hx (Finset.mem_insert_self a y))
  rw [hbinom]
  simp

/-- **Random-subset retention inequality** (Section V, lines 331–336):
For any nonnegative coefficients `a : (Fin n → Fin 4) → ℝ` and `0 ≤ r ≤ 1`,
if every marginal `A ⊆ Fin n` satisfies `∑_{supp(k) ⊆ A} a k ≤ 2^{|A|}`,
then `∑_k r^{w(k)} a k ≤ (1 + r)^n`. -/
theorem random_subset_retention {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (a : (Fin n → Fin 4) → ℝ) (ha_nn : ∀ k, 0 ≤ a k)
    (hmarg : ∀ A : Finset (Fin n),
      ∑ k ∈ (Finset.univ : Finset (Fin n → Fin 4)).filter (fun k => pauliStringSupp k ⊆ A), a k ≤
        (2 : ℝ) ^ A.card) :
    ∑ k : Fin n → Fin 4, r ^ pauliStringWeight k * a k ≤ (1 + r) ^ n := by
  -- Step 1: r^{w(k)} ≤ r^{|supp(k)|} since 0 ≤ r ≤ 1 and |supp(k)| ≤ w(k)
  have h1 : ∑ k : Fin n → Fin 4, r ^ pauliStringWeight k * a k ≤
      ∑ k : Fin n → Fin 4, r ^ (pauliStringSupp k).card * a k := by
    refine Finset.sum_le_sum fun k _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (ha_nn k)
    exact pow_le_pow_of_le_one hr0 hr1 (pauliStringSupp_card_le_weight k)
  -- Step 2: expand r^{|supp(k)|} = ∑_{A ⊇ supp(k)} r^{|A|} (1 - r)^{n - |A|} and swap sums
  have h2 : ∑ k : Fin n → Fin 4, r ^ (pauliStringSupp k).card * a k =
      ∑ A : Finset (Fin n), r ^ A.card * (1 - r) ^ (n - A.card) *
        ∑ k ∈ (Finset.univ : Finset (Fin n → Fin 4)).filter (fun k => pauliStringSupp k ⊆ A), a k := by
    have hexp : ∀ k : Fin n → Fin 4,
        r ^ (pauliStringSupp k).card * a k =
        ∑ A : Finset (Fin n),
          if pauliStringSupp k ⊆ A then r ^ A.card * (1 - r) ^ (n - A.card) * a k else 0 := by
      intro k
      rw [← sum_subset_retention (pauliStringSupp k) r, Finset.sum_mul, Finset.sum_filter]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  -- Step 3: apply hmarg and evaluate ∑_A r^{|A|} (1-r)^{n-|A|} 2^{|A|} = (2r + (1-r))^n = (1+r)^n
  have h3 : ∑ A : Finset (Fin n), r ^ A.card * (1 - r) ^ (n - A.card) *
        ∑ k ∈ (Finset.univ : Finset (Fin n → Fin 4)).filter (fun k => pauliStringSupp k ⊆ A), a k ≤
      ∑ A : Finset (Fin n), (2 * r) ^ A.card * (1 - r) ^ (n - A.card) := by
    refine Finset.sum_le_sum fun A _ => ?_
    have hcoeff : 0 ≤ r ^ A.card * (1 - r) ^ (n - A.card) := by
      exact mul_nonneg (pow_nonneg hr0 _) (pow_nonneg (by linarith) _)
    calc r ^ A.card * (1 - r) ^ (n - A.card) * _
        ≤ r ^ A.card * (1 - r) ^ (n - A.card) * (2 : ℝ) ^ A.card :=
          mul_le_mul_of_nonneg_left (hmarg A) hcoeff
      _ = (2 * r) ^ A.card * (1 - r) ^ (n - A.card) := by rw [mul_pow]; ring
  have h4 : ∑ A : Finset (Fin n), (2 * r) ^ A.card * (1 - r) ^ (n - A.card) = (1 + r) ^ n := by
    have hgen : ∀ (S : Finset (Fin n)) (x y : ℝ),
        ∑ A ∈ S.powerset, x ^ A.card * y ^ (S.card - A.card) = (x + y) ^ S.card := by
      intro S x y
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.powerset_insert, Finset.sum_union, Finset.card_insert_of_notMem ha]
        · rw [Finset.sum_image]
          · have p1 : ∑ A ∈ s.powerset, x ^ (insert a A).card * y ^ (s.card + 1 - (insert a A).card) =
                x * ∑ A ∈ s.powerset, x ^ A.card * y ^ (s.card - A.card) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun A hA => ?_
              have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
              rw [Finset.card_insert_of_notMem haA, pow_succ]
              have : s.card + 1 - (A.card + 1) = s.card - A.card := by omega
              rw [this]; ring
            have p2 : ∑ A ∈ s.powerset, x ^ A.card * y ^ (s.card + 1 - A.card) =
                y * ∑ A ∈ s.powerset, x ^ A.card * y ^ (s.card - A.card) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun A hA => ?_
              have hle : A.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hA)
              have : s.card + 1 - A.card = (s.card - A.card) + 1 := by omega
              rw [this, pow_succ]; ring
            rw [p1, p2, ih, ← add_mul, pow_succ]; ring
          · intro A hA B hB hAB
            have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
            have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
            have := congrArg (fun t => t.erase a) hAB
            simpa [Finset.erase_insert haA, Finset.erase_insert haB] using this
        · rw [Finset.disjoint_left]
          intro A hA hA2
          rcases Finset.mem_image.mp hA2 with ⟨B, _, rfl⟩
          exact ha (Finset.mem_powerset.mp hA (Finset.mem_insert_self a B))
    have huniv := hgen Finset.univ (2 * r) (1 - r)
    rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at huniv
    have : 2 * r + (1 - r) = 1 + r := by ring
    rwa [this] at huniv
  linarith

/-! ### Theorem 3: Exact uniqueness criterion and simultaneous growing-block range -/

/-- The BB84 Pauli-attenuation parameter `r(q) = 2 √(q(1 - q)) / (1 - 2q)^2`. -/
def bb84R (q : ℝ) : ℝ :=
  2 * Real.sqrt (q * (1 - q)) / (1 - 2 * q) ^ 2

/-- **Theorem 3** (`thm:block`, uniqueness criterion):
If `L_E ≤ (2 √(r L_B) + (1 + r)^{n/2} L_B / ln 2)^2`, `0 ≤ L_B ≤ n U / q^2`, `L_E ≥ L_B` (`G ≥ 0`),
and criterion (8) holds (`2 √r + √(n U (1 + r)^n / q^2) / ln 2 < 1`), then `L_B = 0`. -/
theorem theorem3_criterion_forces_zero {n : ℕ} {q r U L_B L_E : ℝ}
    (_hq0 : 0 < q) (hr0 : 0 ≤ r) (_hU0 : 0 ≤ U)
    (hLB_nn : 0 ≤ L_B) (_hLE_nn : 0 ≤ L_E)
    (hG_nn : L_B ≤ L_E)
    (hLB_le : L_B ≤ (n : ℝ) * U / q ^ 2)
    (htri : Real.sqrt L_E ≤ 2 * Real.sqrt (r * L_B) +
      Real.sqrt ((1 + r) ^ n) * L_B / Real.log 2)
    (hcrit : 2 * Real.sqrt r +
      Real.sqrt ((n : ℝ) * U * (1 + r) ^ n / q ^ 2) / Real.log 2 < 1) :
    L_B = 0 := by
  by_contra hne
  have hLB_pos : 0 < L_B := lt_of_le_of_ne hLB_nn (Ne.symm hne)
  have hsqrt_pos : 0 < Real.sqrt L_B := Real.sqrt_pos.mpr hLB_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.sqrt L_B ≤ Real.sqrt L_E := Real.sqrt_le_sqrt hG_nn
  have h2 : Real.sqrt (r * L_B) = Real.sqrt r * Real.sqrt L_B := Real.sqrt_mul hr0 L_B
  have h3 : L_B = Real.sqrt L_B * Real.sqrt L_B := (Real.mul_self_sqrt hLB_nn).symm
  have h4 : Real.sqrt ((1 + r) ^ n) * Real.sqrt L_B ≤
      Real.sqrt ((n : ℝ) * U * (1 + r) ^ n / q ^ 2) := by
    rw [← Real.sqrt_mul (pow_nonneg (by linarith) n)]
    refine Real.sqrt_le_sqrt ?_
    have hmul := mul_le_mul_of_nonneg_left hLB_le (pow_nonneg (by linarith : 0 ≤ 1 + r) n)
    have hrew : (1 + r) ^ n * ((n : ℝ) * U / q ^ 2) = (n : ℝ) * U * (1 + r) ^ n / q ^ 2 := by ring
    linarith
  have h5 : Real.sqrt L_B ≤
      (2 * Real.sqrt r + Real.sqrt ((n : ℝ) * U * (1 + r) ^ n / q ^ 2) / Real.log 2) *
        Real.sqrt L_B := by
    calc Real.sqrt L_B
        ≤ 2 * Real.sqrt (r * L_B) + Real.sqrt ((1 + r) ^ n) * L_B / Real.log 2 := h1.trans htri
      _ = (2 * Real.sqrt r + Real.sqrt ((1 + r) ^ n) * Real.sqrt L_B / Real.log 2) *
            Real.sqrt L_B := by
          have hrew : 2 * Real.sqrt (r * L_B) + Real.sqrt ((1 + r) ^ n) * L_B / Real.log 2 =
              2 * (Real.sqrt r * Real.sqrt L_B) +
                Real.sqrt ((1 + r) ^ n) * (Real.sqrt L_B * Real.sqrt L_B) / Real.log 2 := by
            rw [h2, Real.mul_self_sqrt hLB_nn]
          rw [hrew]; ring
      _ ≤ (2 * Real.sqrt r + Real.sqrt ((n : ℝ) * U * (1 + r) ^ n / q ^ 2) / Real.log 2) *
            Real.sqrt L_B := by
          refine mul_le_mul_of_nonneg_right ?_ hsqrt_pos.le
          have := div_le_div_of_nonneg_right h4 hlog2_pos.le
          linarith
  have h6 : 1 ≤ 2 * Real.sqrt r +
      Real.sqrt ((n : ℝ) * U * (1 + r) ^ n / q ^ 2) / Real.log 2 := by
    nlinarith
  linarith

/-- **Theorem 3** (`thm:block`, simultaneous asymptotic range):
For every fixed `0 < K < 1 / 8`, as `q → 0+`, eventually criterion (8) holds simultaneously
for all `n : ℕ` with `1 ≤ n` and `(n : ℝ) ≤ K * q ^ (-(3 / 2 : ℝ)) * Real.log (1 / q)`. -/
theorem theorem3_simultaneous_range {K : ℝ} (hK0 : 0 < K) (hK8 : K < 1 / 8) :
    ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0),
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ K * q ^ (-(3 / 2 : ℝ)) * Real.log (1 / q) →
        2 * Real.sqrt (bb84R q) +
          Real.sqrt ((n : ℝ) * theorem1U q (4 * q + q ^ 2) * (1 + bb84R q) ^ n / q ^ 2) /
            Real.log 2 < 1 := by
  have hinv_top : Tendsto (fun q : ℝ => 1 / q) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have hlog_top : Tendsto (fun q : ℝ => Real.log (1 / q)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Real.tendsto_log_atTop.comp hinv_top
  -- 1) bb84R q → 0 as q → 0+
  have hr_lim : Tendsto bb84R (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hnum : Tendsto (fun q : ℝ => 2 * Real.sqrt (q * (1 - q)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 : Tendsto (fun q : ℝ => q * (1 - q)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * (1 - 0))) :=
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul
          (tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))
      rw [zero_mul] at h1
      have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at h2
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul h2
    have hden : Tendsto (fun q : ℝ => (1 - 2 * q) ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h1 : Tendsto (fun q : ℝ => 1 - 2 * q) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - 2 * 0)) :=
        tendsto_const_nhds.sub ((tendsto_const_nhds (x := (2 : ℝ))).mul
          (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))
      have h2 := h1.pow 2
      simpa using h2
    have hdiv := hnum.div hden one_ne_zero
    rw [zero_div] at hdiv
    exact hdiv
  -- 2) Set δ = (1/4 - 2*K) / 2 > 0. Compare the exponent against -δ * ln(1/q) / q → -∞.
  let δ : ℝ := (1 / 4 - 2 * K) / 2
  have hδ_pos : 0 < δ := by unfold δ; linarith
  -- q * ln(theorem1U q (4q+q^2)) / ln(1/q) → -1/4
  have hU_lim : Tendsto (fun q => q * Real.log (theorem1U q (4 * q + q ^ 2)) / Real.log (1 / q))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / 4))) := by
    simpa using theorem1U_scaled_log_tendsto (c := 1) zero_lt_one
  -- 2 * K / (1 - 2q)^2 → 2 * K
  have h2K_lim : Tendsto (fun q : ℝ => 2 * K / (1 - 2 * q) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * K)) := by
    have hden : Tendsto (fun q : ℝ => (1 - 2 * q) ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h1 : Tendsto (fun q : ℝ => 1 - 2 * q) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - 2 * 0)) :=
        tendsto_const_nhds.sub ((tendsto_const_nhds (x := (2 : ℝ))).mul
          (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))
      simpa using h1.pow 2
    have hdiv := (tendsto_const_nhds (x := 2 * K)).div hden one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  -- q * ln(K * q^{-7/2} * ln(1/q)) / ln(1/q) → 0 (use crude bound ln(K q^{-7/2} ln(1/q)) ≤ ln K + 5 ln(1/q))
  have hq_lim : Tendsto (fun q : ℝ => q) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlog_div_q_top : Tendsto (fun q : ℝ => Real.log (1 / q) / q)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have := hlog_top.atTop_mul_atTop₀ hinv_top
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q _
    ring
  let B := Real.log ((Real.log 2 / 2) ^ 2)
  filter_upwards [self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 1000),
    hr_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16)),
    hU_lim.eventually (Iio_mem_nhds (by unfold δ; linarith : -(1 / 4 : ℝ) < -(1 / 4) + δ / 2)),
    h2K_lim.eventually (Iio_mem_nhds (by unfold δ; linarith : 2 * K < 2 * K + δ / 2)),
    hlog_top.eventually_gt_atTop (max 2 (|Real.log K| + 1)),
    hq_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 12)),
    hlog_div_q_top.eventually_gt_atTop (max 1 (2 * |B| / δ + 1))]
    with q hq hq1000 hr_small hU_lt h2K_lt hlog_big hq_small hldq_big
  intro n hn hn_le
  have hq0 : 0 < q := hq1000.1
  have h1q : 0 < 1 - q := by linarith [hq1000.2]
  have h12q : 0 < 1 - 2 * q := by linarith [hq1000.2]
  have hlog_pos : 0 < Real.log (1 / q) := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hlog_big.le)
  have hr_nn : 0 ≤ bb84R q := by unfold bb84R; positivity
  -- First term: 2 * √(bb84R q) < 1/2
  have hterm1 : 2 * Real.sqrt (bb84R q) < 1 / 2 := by
    have hsqrt : Real.sqrt (bb84R q) < 1 / 4 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    linarith
  -- Second term: show ln(n * U * (1+r)^n / q^2) < B = ln((ln 2 / 2)^2)
  have hlog_arg : Real.log ((n : ℝ) * theorem1U q (4 * q + q ^ 2) * (1 + bb84R q) ^ n / q ^ 2) < B := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hU_pos : 0 < theorem1U q (4 * q + q ^ 2) := theorem1U_pos (by positivity)
    have h1r_pos : 0 < 1 + bb84R q := by linarith
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (pow_pos h1r_pos n).ne',
      Real.log_mul hn_pos.ne' hU_pos.ne',
      Real.log_pow]
    -- Bound 1: ln(n) - ln(q^2) = ln(n / q^2) ≤ ln K + 5 * ln(1/q) ≤ 6 * ln(1/q)
    have hln_nq2 : Real.log (n : ℝ) - Real.log (q ^ 2) ≤ 6 * Real.log (1 / q) := by
      have h1 : Real.log (n : ℝ) ≤ Real.log (K * q ^ (-(3 / 2 : ℝ)) * Real.log (1 / q)) :=
        Real.log_le_log hn_pos hn_le
      have h2 : Real.log (K * q ^ (-(3 / 2 : ℝ)) * Real.log (1 / q)) =
          Real.log K + (3 / 2) * Real.log (1 / q) + Real.log (Real.log (1 / q)) := by
        rw [Real.log_mul (by positivity) hlog_pos.ne',
          Real.log_mul hK0.ne' (Real.rpow_pos_of_pos hq0 _).ne',
          Real.log_rpow hq0, one_div, Real.log_inv]
        ring
      have h3 : Real.log (Real.log (1 / q)) ≤ Real.log (1 / q) :=
        (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
      have h4 : -Real.log (q ^ 2) = 2 * Real.log (1 / q) := by
        rw [Real.log_pow, one_div, Real.log_inv]; push_cast; ring
      have h5 : Real.log K ≤ Real.log (1 / q) :=
        (le_abs_self _).trans (by linarith [le_trans (le_max_right 2 (|Real.log K| + 1)) hlog_big.le])
      linarith
    -- Bound 2: ln U < (-1/4 + δ/2) * ln(1/q) / q
    have hln_U : Real.log (theorem1U q (4 * q + q ^ 2)) <
        (-(1 / 4) + δ / 2) * (Real.log (1 / q) / q) := by
      have h := (div_lt_iff₀ hlog_pos).mp hU_lt
      have h' := (lt_div_iff₀' hq0).mpr h
      -- Wait: q * ln U < (-1/4 + δ/2) * ln(1/q) → ln U < (-1/4 + δ/2) * (ln(1/q) / q)
      have hmul : q * Real.log (theorem1U q (4 * q + q ^ 2)) <
          (-(1 / 4) + δ / 2) * Real.log (1 / q) := h
      have hdiv := div_lt_div_of_pos_right hmul hq0
      have hl : q * Real.log (theorem1U q (4 * q + q ^ 2)) / q =
          Real.log (theorem1U q (4 * q + q ^ 2)) := by field_simp [hq0.ne']
      have hr : (-(1 / 4) + δ / 2) * Real.log (1 / q) / q =
          (-(1 / 4) + δ / 2) * (Real.log (1 / q) / q) := by ring
      linarith
    -- Bound 3: n * ln(1 + r) ≤ n * r ≤ (2K + δ/2) * ln(1/q) / q
    have hln_1r : (n : ℝ) * Real.log (1 + bb84R q) ≤ (2 * K + δ / 2) * (Real.log (1 / q) / q) := by
      have hlog_r : Real.log (1 + bb84R q) ≤ bb84R q := by
        have := Real.log_le_sub_one_of_pos h1r_pos; linarith
      have hnr : (n : ℝ) * bb84R q ≤ (2 * K / (1 - 2 * q) ^ 2) * (Real.log (1 / q) / q) := by
        have hsqrt_le : Real.sqrt (q * (1 - q)) ≤ Real.sqrt q :=
          Real.sqrt_le_sqrt (by nlinarith)
        have hr_le : bb84R q ≤ 2 * Real.sqrt q / (1 - 2 * q) ^ 2 := by
          unfold bb84R
          exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
        have hq_pow : q ^ (-(3 / 2 : ℝ)) * Real.sqrt q = 1 / q := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq0]
          have : -(3 / 2 : ℝ) + 1 / 2 = -1 := by norm_num
          rw [this, Real.rpow_neg_one, one_div]
        calc (n : ℝ) * bb84R q
            ≤ (K * q ^ (-(3 / 2 : ℝ)) * Real.log (1 / q)) * (2 * Real.sqrt q / (1 - 2 * q) ^ 2) :=
              mul_le_mul hn_le hr_le hr_nn (by positivity)
          _ = (2 * K / (1 - 2 * q) ^ 2) * (Real.log (1 / q) * (q ^ (-(3 / 2 : ℝ)) * Real.sqrt q)) := by
              ring
          _ = (2 * K / (1 - 2 * q) ^ 2) * (Real.log (1 / q) / q) := by
              rw [hq_pow]; ring
      have h1 := mul_le_mul_of_nonneg_left hlog_r hn_pos.le
      have h2 := mul_le_mul_of_nonneg_right h2K_lt.le (div_nonneg hlog_pos.le hq0.le)
      linarith
    -- Combine: 6 * ln(1/q) + (-1/4 + δ/2 + 2K + δ/2) * ln(1/q) / q
    -- = (6*q - δ) * ln(1/q) / q < (-δ/2) * ln(1/q) / q < -|B| ≤ B
    have h6q : 6 * Real.log (1 / q) = (6 * q) * (Real.log (1 / q) / q) := by
      field_simp [hq0.ne']
    have hcoeff : 6 * q + (-(1 / 4) + δ / 2) + (2 * K + δ / 2) < -(δ / 2) := by
      unfold δ at hq_small ⊢; linarith
    have hsum_lt :
        (6 * q + (-(1 / 4) + δ / 2) + (2 * K + δ / 2)) * (Real.log (1 / q) / q) <
          -(δ / 2) * (Real.log (1 / q) / q) :=
      mul_lt_mul_of_pos_right hcoeff (div_pos hlog_pos hq0)
    have hB_lt : -(δ / 2) * (Real.log (1 / q) / q) < B := by
      have h1 : 2 * |B| / δ < Real.log (1 / q) / q :=
        lt_of_lt_of_le (by linarith) (le_trans (le_max_right 1 _) hldq_big.le)
      have h2 := mul_lt_mul_of_pos_left h1 (show 0 < δ / 2 by linarith)
      have hcancel : δ / 2 * (2 * |B| / δ) = |B| := by field_simp [hδ_pos.ne']
      have hneg : -|B| ≤ B := neg_abs_le B
      linarith
    linarith
  have harg_lt : (n : ℝ) * theorem1U q (4 * q + q ^ 2) * (1 + bb84R q) ^ n / q ^ 2 <
      (Real.log 2 / 2) ^ 2 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hexp := Real.exp_lt_exp.mpr hlog_arg
    have harg_pos : 0 < (n : ℝ) * theorem1U q (4 * q + q ^ 2) * (1 + bb84R q) ^ n / q ^ 2 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hU_pos : 0 < theorem1U q (4 * q + q ^ 2) := theorem1U_pos (by positivity)
      have h1r_pos : 0 < 1 + bb84R q := by linarith
      positivity
    rw [Real.exp_log harg_pos, Real.exp_log (by positivity)] at hexp
    exact hexp
  have hterm2 : Real.sqrt ((n : ℝ) * theorem1U q (4 * q + q ^ 2) * (1 + bb84R q) ^ n / q ^ 2) /
      Real.log 2 < 1 / 2 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsqrt : Real.sqrt ((n : ℝ) * theorem1U q (4 * q + q ^ 2) * (1 + bb84R q) ^ n / q ^ 2) <
        Real.log 2 / 2 := by
      rw [Real.sqrt_lt' (by positivity)]
      exact harg_lt
    rw [div_lt_iff₀ hlog2_pos]
    linarith
  linarith

end

end InfoTheory.PaperProofs.PauliHashingGap

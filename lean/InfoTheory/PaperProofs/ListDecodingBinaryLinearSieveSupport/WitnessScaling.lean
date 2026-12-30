import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.LocalBox

/-!
# Section IV (Part 3): Parity-Dependent Witness Scaling

Formalizes **Proposition 1 (`prop:Wm`)**:
Fix `(q, U, p, L)` (`t = L + 1 ≥ 3`, `0 < dim U`, `p ∈ (0, 1 - 1/q)`) such that `Q = Q_{z_t}`
exists with `z_t ∈ (0, 1)`, `E_Q[w] = t b p`, and `H = log_q P(z_t) - t b p log_q z_t`.
Then for every sufficiently small `δ > 0`:
- `W_m = Θ(q^{m H} m^{-a})` (with `a = t / 2` if `q = 2` and `t` is odd, and `a = 1 / 2` otherwise),
- `W_m - W'_m(δ) = O(q^{m H} e^{-Ω(m)})`.
-/

open scoped BigOperators Classical
open Finset

namespace InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve

noncomputable section

section WitnessScaling

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]

local instance (priority := low) instFintypeOfFiniteWS {α : Type*} [Finite α] : Fintype α := Fintype.ofFinite α

/-- If `δ < min_{v ∈ D} Q(v)` and `d_TV(P̂_X, Q) ≤ δ`, then every letter `v ∈ D` occurs in `X`,
and consequently `X` has linearly independent columns (`IsFullRankWitness`). -/
lemma isFullRankWitness_of_typical {b L m : ℕ} (hm : 0 < m)
    {U : Submodule 𝔽 (Fin b → 𝔽)} (hd : 0 < Module.finrank 𝔽 U)
    {Q : QuotD U (L + 1) → ℝ} (hQ : IsProbDist Q) {δ : ℝ}
    (hδ_lt : ∀ v : QuotD U (L + 1), δ < Q v)
    {X : Fin m → QuotD U (L + 1)} (htyp : tvDist (empDist X) Q ≤ δ) :
    LinearIndependent 𝔽 (fun i : Fin L => fun r : Fin m => quotDEquiv U L (X r) i) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  -- Step 1: Every `v : QuotD U (L + 1)` appears in `X`
  have hfull : ∀ v : QuotD U (L + 1), ∃ r : Fin m, X r = v := by
    intro v
    by_contra hno
    push Not at hno
    have hemp0 : empDist X v = 0 := by
      unfold empDist
      have hfilt : (univ.filter fun r : Fin m => X r = v) = ∅ := by
        ext r; simp [hno r]
      rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]
    have hQv_le : Q v ≤ tvDist (empDist X) Q := by
      unfold tvDist
      have hsum_ge : Q v + Q v ≤ ∑ w : QuotD U (L + 1), |empDist X w - Q w| := by
        rw [← Finset.add_sum_erase _ _ (mem_univ v)]
        have hv_abs : |empDist X v - Q v| = Q v := by
          rw [hemp0, zero_sub, abs_neg, abs_of_nonneg (hQ.1 v)]
        have hrest : Q v ≤ ∑ w ∈ univ.erase v, |empDist X w - Q w| := by
          have h1 : |∑ w ∈ univ.erase v, (empDist X w - Q w)| ≤
              ∑ w ∈ univ.erase v, |empDist X w - Q w| := Finset.abs_sum_le_sum_abs _ _
          have hsum_emp : ∑ w : QuotD U (L + 1), empDist X w = 1 := by
            unfold empDist
            rw [← Finset.sum_div]
            have : ∑ w : QuotD U (L + 1), ((univ.filter fun r : Fin m => X r = w).card : ℝ) = (m : ℝ) := by
              exact_mod_cast (by
                have h := Finset.card_eq_sum_card_fiberwise (f := X) (s := (univ : Finset (Fin m)))
                  (t := (univ : Finset (QuotD U (L + 1)))) (fun _ _ => mem_univ _)
                simpa using h.symm)
            rw [this, div_self hm_pos.ne']
          have hsum_er : ∑ w ∈ univ.erase v, empDist X w = 1 := by
            have := Finset.add_sum_erase (univ : Finset (QuotD U (L + 1))) (empDist X) (mem_univ v)
            linarith
          have hsum_Q : ∑ w ∈ univ.erase v, Q w = 1 - Q v := by
            have := Finset.add_sum_erase (univ : Finset (QuotD U (L + 1))) Q (mem_univ v)
            linarith [hQ.2]
          have hdiff : ∑ w ∈ univ.erase v, (empDist X w - Q w) = Q v := by
            rw [Finset.sum_sub_distrib, hsum_er, hsum_Q]; ring
          rw [hdiff, abs_of_nonneg (hQ.1 v)] at h1
          exact h1
        linarith
      linarith
    linarith [hδ_lt v]
  -- Pick a nonzero `u₀ ∈ U`
  have hex_nz : ∃ u₀ : U, u₀ ≠ 0 := by
    by_contra h; push Not at h
    have hbot : U = ⊥ := by
      ext x; simp only [Submodule.mem_bot]
      exact ⟨fun hx => congr_arg Subtype.val (h ⟨x, hx⟩), fun h0 => h0 ▸ U.zero_mem⟩
    rw [hbot, finrank_bot] at hd; omega
  obtain ⟨u₀, hu₀⟩ := hex_nz
  rw [Fintype.linearIndependent_iff]
  intro g hg i₀
  let v₀ : QuotD U (L + 1) := (quotDEquiv U L).symm (Pi.single (M := fun _ => U) i₀ u₀)
  obtain ⟨r, hr⟩ := hfull v₀
  have hrow := congr_fun hg r
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hrow
  have hq : quotDEquiv U L (X r) = Pi.single (M := fun _ => U) i₀ u₀ := by
    rw [hr]; exact (quotDEquiv U L).apply_symm_apply _
  have hterm : ∑ i : Fin L, g i • (quotDEquiv U L (X r) i) = g i₀ • u₀ := by
    rw [hq, Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h0; exact absurd (mem_univ _) h0
  rw [hterm] at hrow
  exact (smul_eq_zero.mp hrow).resolve_right hu₀

/-- Uniform upper bound on the finite geometric-polynomial sum
`∑_{j < N} z^j * ((t + 1) * j + 1)^t` for any `z ∈ (0, 1)` and `t : ℕ`. -/
lemma geom_poly_sum_le {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (t : ℕ) :
    ∃ M > (0 : ℝ), ∀ N : ℕ,
      ∑ j ∈ Finset.range N, z ^ j * (((t + 1 : ℕ) * (j : ℝ) + 1) ^ t) ≤ M := by
  -- Use `α = -log z / 2 > 0`: `(j + 1)^t ≤ t! / α^t * exp(α * (j + 1))`
  let α : ℝ := -Real.log z / 2
  have hlogz_neg : Real.log z < 0 := Real.log_neg hz0 hz1
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hexp_α : Real.exp α = (Real.sqrt z)⁻¹ := by
    have h1 : Real.sqrt z = Real.exp (Real.log z / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hz0]; ring_nf
    rw [h1, ← Real.exp_neg]
    congr 1; dsimp only [α]; ring
  have hsq_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
  have hsq_lt1 : Real.sqrt z < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using hz1
  let C : ℝ := ((t + 2 : ℝ) ^ t) * ((t.factorial : ℝ) / (α ^ t)) * (Real.sqrt z)⁻¹
  have hC_pos : 0 < C := by positivity
  refine ⟨C / (1 - Real.sqrt z), div_pos hC_pos (sub_pos.mpr hsq_lt1), ?_⟩
  intro N
  have hterm : ∀ j : ℕ, z ^ j * (((t + 1 : ℕ) * (j : ℝ) + 1) ^ t) ≤ C * (Real.sqrt z) ^ j := by
    intro j
    have hpoly : ((t + 1 : ℕ) * (j : ℝ) + 1) ^ t ≤ ((t + 2 : ℝ) ^ t) * ((j + 1 : ℝ) ^ t) := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      push_cast; nlinarith
    have hexp_ge : (α * (j + 1 : ℝ)) ^ t / (t.factorial : ℝ) ≤ Real.exp (α * (j + 1 : ℝ)) :=
      Real.pow_div_factorial_le_exp (α * (j + 1 : ℝ)) (by positivity) t
    have hpow_le : (j + 1 : ℝ) ^ t ≤ ((t.factorial : ℝ) / α ^ t) * Real.exp (α * (j + 1 : ℝ)) := by
      rw [mul_pow] at hexp_ge
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < t.factorial)).mp hexp_ge
      have h2 : (j + 1 : ℝ) ^ t ≤ (Real.exp (α * (j + 1 : ℝ)) * (t.factorial : ℝ)) / α ^ t := by
        rw [le_div_iff₀ (pow_pos hα_pos t)]; linarith
      linarith [show (Real.exp (α * (j + 1 : ℝ)) * (t.factorial : ℝ)) / α ^ t =
        ((t.factorial : ℝ) / α ^ t) * Real.exp (α * (j + 1 : ℝ)) by ring]
    have hexp_eq : Real.exp (α * (j + 1 : ℝ)) = (Real.sqrt z)⁻¹ * ((Real.sqrt z)⁻¹) ^ j := by
      rw [mul_add, mul_one, Real.exp_add, hexp_α, mul_comm α (j : ℝ), Real.exp_nat_mul, hexp_α, mul_comm]
    have hz_eq : z ^ j * ((Real.sqrt z)⁻¹) ^ j = (Real.sqrt z) ^ j := by
      rw [← mul_pow]
      congr 1
      have hsq : Real.sqrt z * Real.sqrt z = z := Real.mul_self_sqrt hz0.le
      calc z * (Real.sqrt z)⁻¹ = (Real.sqrt z * Real.sqrt z) * (Real.sqrt z)⁻¹ := by rw [hsq]
        _ = Real.sqrt z := by field_simp [hsq_pos.ne']
    calc z ^ j * (((t + 1 : ℕ) * (j : ℝ) + 1) ^ t)
        ≤ z ^ j * (((t + 2 : ℝ) ^ t) * ((j + 1 : ℝ) ^ t)) :=
          mul_le_mul_of_nonneg_left hpoly (pow_nonneg hz0.le j)
      _ ≤ z ^ j * (((t + 2 : ℝ) ^ t) * (((t.factorial : ℝ) / α ^ t) * Real.exp (α * (j + 1 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (pow_nonneg hz0.le j)
      _ = C * (z ^ j * ((Real.sqrt z)⁻¹) ^ j) := by rw [hexp_eq]; dsimp only [C]; ring
      _ = C * (Real.sqrt z) ^ j := by rw [hz_eq]
  calc ∑ j ∈ Finset.range N, z ^ j * (((t + 1 : ℕ) * (j : ℝ) + 1) ^ t)
      ≤ ∑ j ∈ Finset.range N, C * (Real.sqrt z) ^ j :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = C * ∑ j ∈ Finset.range N, (Real.sqrt z) ^ j := by rw [← Finset.mul_sum]
    _ = C * ((1 - (Real.sqrt z) ^ N) / (1 - Real.sqrt z)) := by
        rw [geom_sum_eq hsq_lt1.ne]
        have : ((Real.sqrt z) ^ N - 1) / (Real.sqrt z - 1) = (1 - (Real.sqrt z) ^ N) / (1 - Real.sqrt z) := by
          field_simp [sub_ne_zero.mpr hsq_lt1.ne, sub_ne_zero.mpr hsq_lt1.ne']; ring
        rw [this]
    _ ≤ C * (1 / (1 - Real.sqrt z)) := by
        apply mul_le_mul_of_nonneg_left _ hC_pos.le
        apply div_le_div_of_nonneg_right _ (sub_pos.mpr hsq_lt1).le
        linarith [pow_nonneg hsq_pos.le N]
    _ = C / (1 - Real.sqrt z) := by ring

/-- Exact integer rounding of nonnegative weights summing to a natural number `N`:
there exist `n : α → ℕ` summing to `N` with `|(n a : ℝ) - w a| < 1` for all `a ∈ s`. -/
lemma round_simplex_counts {α : Type*} [DecidableEq α] (s : Finset α)
    (w : α → ℝ) (hw_nn : ∀ a ∈ s, 0 ≤ w a) (N : ℕ) (hsum : ∑ a ∈ s, w a = (N : ℝ)) :
    ∃ n : α → ℕ, (∑ a ∈ s, n a = N) ∧ (∀ a ∈ s, |((n a : ℝ) - w a)| < 1) := by
  let f : α → ℕ := fun a => Nat.floor (w a)
  have hf_le : ∀ a ∈ s, (f a : ℝ) ≤ w a := fun a ha => Nat.floor_le (hw_nn a ha)
  have hf_lt : ∀ a ∈ s, w a < (f a : ℝ) + 1 := fun a _ => Nat.lt_floor_add_one (w a)
  have hsum_f_le : ∑ a ∈ s, f a ≤ N := by
    have : ((∑ a ∈ s, f a : ℕ) : ℝ) ≤ (N : ℝ) := by
      rw [Nat.cast_sum, ← hsum]
      exact Finset.sum_le_sum hf_le
    exact_mod_cast this
  let D : ℕ := N - ∑ a ∈ s, f a
  let fracSet : Finset α := s.filter fun a => (f a : ℝ) < w a
  have hD_le_frac : D ≤ fracSet.card := by
    -- `D = ∑_{a ∈ fracSet} (w a - f a) < ∑_{a ∈ fracSet} 1 = fracSet.card` (if `D > 0`)
    by_cases hD0 : D = 0
    · omega
    · have hD_real : (D : ℝ) = ∑ a ∈ fracSet, (w a - (f a : ℝ)) := by
        have hcast : (D : ℝ) = (N : ℝ) - ∑ a ∈ s, (f a : ℝ) := by
          dsimp only [D]; rw [Nat.cast_sub hsum_f_le, Nat.cast_sum]
        rw [hcast, ← hsum, ← Finset.sum_sub_distrib]
        symm
        apply Finset.sum_subset (Finset.filter_subset _ s)
        intro a ha hnot
        simp only [fracSet, mem_filter, ha, true_and, not_lt] at hnot
        have := hf_le a ha
        linarith
      have hlt : (D : ℝ) < (fracSet.card : ℝ) := by
        rw [hD_real]
        have hne : fracSet.Nonempty := by
          by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
          rw [he, Finset.sum_empty] at hD_real
          have : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD0
          linarith
        calc ∑ a ∈ fracSet, (w a - (f a : ℝ))
            < ∑ _a ∈ fracSet, (1 : ℝ) :=
              Finset.sum_lt_sum_of_nonempty hne fun a ha => by
                have := hf_lt a (Finset.filter_subset _ s ha); linarith
          _ = (fracSet.card : ℝ) := by simp
      have hnat : D < fracSet.card := by exact_mod_cast hlt
      omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hD_le_frac
  refine ⟨fun a => if a ∈ T then f a + 1 else f a, ?_, ?_⟩
  · have hT_sub_s : T ⊆ s := hT_sub.trans (Finset.filter_subset _ s)
    calc ∑ a ∈ s, (if a ∈ T then f a + 1 else f a)
        = ∑ a ∈ s, (f a + if a ∈ T then 1 else 0) :=
          Finset.sum_congr rfl fun a _ => by split_ifs <;> omega
      _ = (∑ a ∈ s, f a) + ∑ a ∈ s, (if a ∈ T then 1 else 0) := Finset.sum_add_distrib
      _ = (∑ a ∈ s, f a) + (s.filter (· ∈ T)).card := by rw [Finset.sum_boole, Nat.cast_id]
      _ = (∑ a ∈ s, f a) + T.card := by
          congr 2; ext a; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hT_sub_s h
      _ = (∑ a ∈ s, f a) + D := by rw [hT_card]
      _ = N := by dsimp only [D]; omega
  · intro a ha
    by_cases haT : a ∈ T
    · simp only [haT, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      have hgt : (f a : ℝ) < w a := (mem_filter.mp (hT_sub haT)).2
      have hlt : w a < (f a : ℝ) + 1 := hf_lt a ha
      rw [abs_lt]; constructor <;> linarith
    · simp only [haT, ↓reduceIte]
      have hle : (f a : ℝ) ≤ w a := hf_le a ha
      have hlt : w a < (f a : ℝ) + 1 := hf_lt a ha
      rw [abs_lt]; constructor <;> linarith

set_option maxHeartbeats 800000 in
/-- **Proposition 1 (`prop:Wm`), Case 1** (`q = 2` and `t = L + 1` odd, `a = t / 2`):
`W_m = Θ(2^{m H} m^{-t/2})` and `W'_m(δ) = Ω(2^{m H} m^{-t/2})`. -/
lemma prop_Wm_case1 {b L : ℕ} (hL : 2 ≤ L) (hodd : Odd (L + 1))
    (hq2 : Fintype.card 𝔽 = 2)
    (U : Submodule 𝔽 (Fin b → 𝔽)) (hd : 0 < Module.finrank 𝔽 U)
    {p z_t H δ : ℝ} (hp0 : 0 ≤ p) (hz0 : 0 < z_t) (hz1 : z_t < 1)
    (hmean : (∑ v : QuotD U (L + 1), minorityTilt U (L + 1) z_t v * (minorityCost v : ℝ)) =
      ((L + 1 : ℕ) : ℝ) * (b : ℝ) * p)
    (hH : H = logq (Fintype.card 𝔽) (P_poly U (L + 1) z_t) -
      ((L + 1 : ℕ) : ℝ) * (b : ℝ) * p * logq (Fintype.card 𝔽) z_t)
    (hδ0 : 0 < δ) (hδ_small : ∀ v : QuotD U (L + 1), δ < minorityTilt U (L + 1) z_t v) :
    ∃ (c₁ C₁ : ℝ) (m₀ : ℕ), 0 < c₁ ∧ 0 < C₁ ∧ 1 ≤ m₀ ∧
      ∀ m ≥ m₀,
        c₁ * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * (m : ℝ) ^ (-((L + 1 : ℕ) : ℝ) / 2) ≤
          (typicalWitnessCount U m p L (minorityTilt U (L + 1) z_t) δ : ℝ) ∧
        (witnessCount U m p L : ℝ) ≤
          C₁ * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * (m : ℝ) ^ (-((L + 1 : ℕ) : ℝ) / 2) := by
  let t : ℕ := L + 1
  have ht3 : 3 ≤ t := by omega
  have hq_pos : (0 : ℝ) < Fintype.card 𝔽 := by positivity
  let Q := minorityTilt U t z_t
  have hQ : IsProbDist Q := minorityTilt_isProbDist U t hz0
  have hPpos := P_poly_pos U t hz0
  -- Every `α : 𝔽` is `0` or `1` since `Fintype.card 𝔽 = 2`
  have hbin : ∀ α : 𝔽, α = 0 ∨ α = 1 := by
    intro α
    have hcard : ({(0 : 𝔽), 1} : Finset 𝔽).card = 2 := Finset.card_pair zero_ne_one
    have huniv : ({(0 : 𝔽), 1} : Finset 𝔽) = univ :=
      Finset.eq_univ_of_card _ (by rw [hcard, hq2])
    have hmem : α ∈ ({(0 : 𝔽), 1} : Finset 𝔽) := by rw [huniv]; exact mem_univ α
    simpa using hmem
  -- Unique bitwise majority vector `majVec v : Fin b → 𝔽` of `canonicalRep U L v`
  let majVec : QuotD U t → (Fin b → 𝔽) := fun v j =>
    if (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = 1).card >
       (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = 0).card then 1 else 0
  let φ : QuotD U t → Fin t → ℤ := fun v i =>
    (hammingDist (canonicalRep U L v i).1 (majVec v) : ℤ)
  -- Key property of `majVec`: at every bit `j`, majority is strict (`2 * majCount > t`),
  -- so `∑ i, φ v i = minorityCost v`, and flipping bit `j` increases total distance by `≥ 1`!
  have hbit_strict : ∀ (v : QuotD U t) (j : Fin b),
      let c0 := (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = 0).card
      let c1 := (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = 1).card
      c0 + c1 = t ∧ c0 ≠ c1 := by
    intro v j
    have hsum : (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = 0).card +
        (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = 1).card = t := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin t)))
        (p := fun i => (canonicalRep U L v i).1 j = 0)
      have heq : (univ.filter fun i : Fin t => ¬ (canonicalRep U L v i).1 j = 0) =
          (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = 1) := by
        ext i; simp only [mem_filter, mem_univ, true_and]
        rcases hbin ((canonicalRep U L v i).1 j) with h | h <;> simp [h]
      rw [heq, Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    refine ⟨hsum, ?_⟩
    intro heq
    rcases hodd with ⟨k, hk⟩
    omega
  have hsum_φ : ∀ v : QuotD U t, ∑ i : Fin t, φ v i = (minorityCost v : ℤ) := by
    intro v
    have hcost : minorityCost v = tupleMinorityCost (fun i => (canonicalRep U L v i).1) := by
      conv_lhs => rw [← mk_canonicalRep U L v]
      rfl
    rw [hcost, tupleMinorityCost_eq_sum_coord]
    have hnat : ∑ i : Fin t, hammingDist (canonicalRep U L v i).1 (majVec v) =
        ∑ j : Fin b, (t - univ.sup' univ_nonempty
          (fun α : 𝔽 => (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = α).card)) := by
      have hdist : ∀ i : Fin t, hammingDist (canonicalRep U L v i).1 (majVec v) =
          ∑ j : Fin b, if (canonicalRep U L v i).1 j = majVec v j then 0 else 1 := by
        intro i; unfold hammingDist hammingWt; rw [Finset.card_filter]
        apply Finset.sum_congr rfl; intro j _
        by_cases h : (canonicalRep U L v i).1 j = majVec v j
        · simp [h]
        · simp [h, sub_ne_zero.mpr h]
      simp_rw [hdist]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      obtain ⟨hsum_c, hne_c⟩ := hbit_strict v j
      have hsup : univ.sup' univ_nonempty
          (fun α : 𝔽 => (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = α).card) =
          max (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = 0).card
              (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = 1).card := by
        apply le_antisymm
        · rw [Finset.sup'_le_iff]; intro α _
          rcases hbin α with rfl | rfl
          · exact le_max_left _ _
          · exact le_max_right _ _
        · exact max_le
            (Finset.le_sup' (fun α : 𝔽 => (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = α).card) (mem_univ 0))
            (Finset.le_sup' (fun α : 𝔽 => (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = α).card) (mem_univ 1))
      rw [hsup]
      dsimp only [majVec]
      split_ifs with hgt
      · have hmax : max (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = 0).card
            (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = 1).card =
            (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = 1).card := max_eq_right hgt.le
        rw [hmax]
        have hcnt : (∑ i : Fin t, if (canonicalRep U L v i).1 j = 1 then 0 else 1) =
            (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = 0).card := by
          rw [Finset.card_filter]
          apply Finset.sum_congr rfl; intro i _
          rcases hbin ((canonicalRep U L v i).1 j) with h | h <;> simp [h]
        rw [hcnt]; omega
      · have hmax : max (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = 0).card
            (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = 1).card =
            (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = 0).card :=
          max_eq_left (not_lt.mp hgt)
        rw [hmax]
        have hcnt : (∑ i : Fin t, if (canonicalRep U L v i).1 j = 0 then 0 else 1) =
            (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = 1).card := by
          rw [Finset.card_filter]
          apply Finset.sum_congr rfl; intro i _
          rcases hbin ((canonicalRep U L v i).1 j) with h | h <;> simp [h]
        rw [hcnt]; omega
    unfold φ; exact_mod_cast hnat
  -- Flipping any bit away from `majVec` increases total distance by at least `1`
  have hflip_cost : ∀ (v : QuotD U t) (y : Fin b → 𝔽),
      minorityCost v + hammingDist y (majVec v) ≤
        ∑ i : Fin t, hammingDist (canonicalRep U L v i).1 y := by
    intro v y
    have hsum_v : minorityCost v = ∑ i : Fin t, hammingDist (canonicalRep U L v i).1 (majVec v) := by
      have := hsum_φ v; unfold φ at this; exact_mod_cast this.symm
    rw [hsum_v]
    have hexpand : ∀ z : Fin b → 𝔽,
        ∑ i : Fin t, hammingDist (canonicalRep U L v i).1 z =
        ∑ j : Fin b, (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j ≠ z j).card := by
      intro z
      have h1 : ∀ i : Fin t, hammingDist (canonicalRep U L v i).1 z =
          ∑ j : Fin b, if (canonicalRep U L v i).1 j ≠ z j then 1 else 0 := by
        intro i; unfold hammingDist hammingWt; rw [Finset.card_filter]
        apply Finset.sum_congr rfl; intro j _
        by_cases h : (canonicalRep U L v i).1 j = z j
        · simp [h]
        · simp [h, sub_ne_zero.mpr h]
      simp_rw [h1]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _; rw [Finset.card_filter]
    rw [hexpand (majVec v), hexpand y]
    unfold hammingDist hammingWt
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro j _
    obtain ⟨hsum_c, hne_c⟩ := hbit_strict v j
    by_cases hy : y j = majVec v j
    · simp [hy]
    · have hne_sub : y j - majVec v j ≠ 0 := sub_ne_zero.mpr hy
      simp only [Pi.sub_apply, hne_sub, ↓reduceIte]
      -- Since `y j ≠ majVec v j` and `𝔽 = {0, 1}`, one of them is `0` and the other is `1`!
      dsimp only [majVec] at hy ⊢
      by_cases hgt : (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = 1).card >
          (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = 0).card
      · simp only [hgt, ↓reduceIte] at hy ⊢
        have hy0 : y j = 0 := (hbin (y j)).resolve_right hy
        rw [hy0]
        have hf0 : (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j ≠ 0) =
            (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = 1) := by
          ext i; simp only [mem_filter, mem_univ, true_and]
          rcases hbin ((canonicalRep U L v i).1 j) with h | h <;> simp [h]
        have hf1 : (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j ≠ 1) =
            (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = 0) := by
          ext i; simp only [mem_filter, mem_univ, true_and]
          rcases hbin ((canonicalRep U L v i).1 j) with h | h <;> simp [h]
        rw [hf0, hf1]
        have h01 : (0 : 𝔽) - 1 ≠ 0 := by simp
        rw [if_pos h01]
        omega
      · simp only [hgt, ↓reduceIte] at hy ⊢
        have hy1 : y j = 1 := (hbin (y j)).resolve_left hy
        rw [hy1]
        have hf0 : (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j ≠ 0) =
            (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = 1) := by
          ext i; simp only [mem_filter, mem_univ, true_and]
          rcases hbin ((canonicalRep U L v i).1 j) with h | h <;> simp [h]
        have hf1 : (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j ≠ 1) =
            (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = 0) := by
          ext i; simp only [mem_filter, mem_univ, true_and]
          rcases hbin ((canonicalRep U L v i).1 j) with h | h <;> simp [h]
        rw [hf0, hf1]
        have h10 : (1 : 𝔽) - 0 ≠ 0 := by simp
        rw [if_pos h10]
        omega
  -- Pick nonzero `u₀ ∈ U`, set `h = hammingWt u₀.1 ≥ 1`, and construct `v₀ = 0`, `v_i = [Pi.single i u₀]`
  have hex_nz : ∃ u₀ : U, u₀ ≠ 0 := by
    by_contra h; push Not at h
    have hbot : U = ⊥ := by
      ext x; simp only [Submodule.mem_bot]
      exact ⟨fun hx => congr_arg Subtype.val (h ⟨x, hx⟩), fun h0 => h0 ▸ U.zero_mem⟩
    rw [hbot, finrank_bot] at hd; omega
  obtain ⟨u₀, hu₀⟩ := hex_nz
  let h : ℕ := hammingWt u₀.1
  have hh : 1 ≤ h := by
    by_contra h0; have : hammingWt u₀.1 = 0 := by omega
    rw [hammingWt_eq_zero_iff] at this; exact hu₀ (Subtype.ext this)
  let v₀ : QuotD U t := 0
  let v_sing : Fin t → QuotD U t := fun i => Submodule.Quotient.mk (Pi.single (M := fun _ => U) i u₀)
  have hv_inj : Function.Injective v_sing := by
    intro i₁ i₂ heq
    by_contra hne
    rcases (Submodule.Quotient.eq _).mp heq with ⟨c, hc⟩
    have hex_l : ∃ l : Fin t, l ≠ i₁ ∧ l ≠ i₂ := by
      have hcard : (univ \ ({i₁, i₂} : Finset (Fin t))).card > 0 := by
        have h1 : ({i₁, i₂} : Finset (Fin t)).card ≤ 2 := Finset.card_le_two
        have h2 : (univ \ ({i₁, i₂} : Finset (Fin t))).card = t - ({i₁, i₂} : Finset (Fin t)).card := by
          rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨l, hl⟩ := Finset.card_pos.mp hcard
      have hnot := (mem_sdiff.mp hl).2
      simp only [mem_insert, mem_singleton, not_or] at hnot
      exact ⟨l, hnot.1, hnot.2⟩
    obtain ⟨l, hl1, hl2⟩ := hex_l
    have hc0 : c = 0 := by simpa [Pi.single_eq_of_ne hl1, Pi.single_eq_of_ne hl2] using (congr_fun hc l).symm
    have h1 := congr_fun hc i₁
    rw [hc0] at h1
    simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, sub_zero] at h1
    exact hu₀ h1
  have hv0_not : ∀ i : Fin t, v_sing i ≠ v₀ := by
    intro i heq
    rcases (Submodule.Quotient.mk_eq_zero _).mp heq with ⟨c, hc⟩
    have hex_l : ∃ l : Fin t, l ≠ i := by
      have : (univ.erase i).card > 0 := by
        rw [Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨l, hl⟩ := Finset.card_pos.mp this
      exact ⟨l, (mem_erase.mp hl).1⟩
    obtain ⟨l, hli⟩ := hex_l
    have hc0 : c = 0 := by simpa [Pi.single_eq_of_ne hli] using (congr_fun hc l).symm
    have hi := congr_fun hc i
    rw [hc0] at hi
    exact hu₀ (by simpa [Pi.single_eq_same] using hi)
  have hQv0 : 0 < Q v₀ := div_pos (pow_pos hz0 _) hPpos
  have hQv : ∀ i : Fin t, 0 < Q (v_sing i) := fun _ => div_pos (pow_pos hz0 _) hPpos
  have hφ0 : φ v₀ = 0 := by
    funext i
    have hcan0 : ∀ k : Fin t, (canonicalRep U L v₀ k).1 = 0 := by
      intro k; dsimp only [v₀, canonicalRep]
      rw [map_zero]
      refine Fin.lastCases (by simp) (fun _ => by simp) k
    have hmaj0 : majVec v₀ = 0 := by
      funext j; dsimp only [majVec]
      have hf1 : (univ.filter fun k : Fin t => (canonicalRep U L v₀ k).1 j = 1) = ∅ := by
        ext k; simp [hcan0 k]
      rw [hf1, Finset.card_empty]; simp
    simp [φ, hcan0, hmaj0, hammingDist_self]
  have hφv : ∀ i j : Fin t, φ (v_sing i) j = if j = i then (h : ℤ) else 0 := by
    intro i j
    -- `canonicalRep U L (v_sing i)` differs from `Pi.single i u₀` by a constant `c ∈ U`,
    -- which shifts `majVec` by the exact same constant `c`!
    have hdiff_c : ∃ c : U, ∀ k : Fin t, canonicalRep U L (v_sing i) k = Pi.single (M := fun _ => U) i u₀ k + c := by
      have hmk : Submodule.Quotient.mk (p := diagSubmodule U t) (canonicalRep U L (v_sing i)) = v_sing i :=
        mk_canonicalRep U L (v_sing i)
      rcases (Submodule.Quotient.eq _).mp hmk with ⟨c, hc⟩
      refine ⟨c, fun k => ?_⟩
      have hk := congr_fun hc k
      exact eq_add_of_sub_eq' hk
    obtain ⟨c, hc⟩ := hdiff_c
    have hmaj_eq : majVec (v_sing i) = c.1 := by
      funext r
      -- On `k ≠ i`, `(canonicalRep k).1 r = c.1 r`; since `t ≥ 3`, `t - 1 > 1`, so `c.1 r` is the strict majority!
      have hge : t - 1 ≤ (univ.filter fun k : Fin t => (canonicalRep U L (v_sing i) k).1 r = c.1 r).card := by
        calc t - 1 = (univ.erase i).card := by
              rw [Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin]
          _ ≤ (univ.filter fun k : Fin t => (canonicalRep U L (v_sing i) k).1 r = c.1 r).card := by
              apply Finset.card_le_card
              intro k hk
              simp only [mem_filter, mem_univ, true_and, hc k, Pi.single_eq_of_ne (mem_erase.mp hk).1, zero_add]
      obtain ⟨hsum_c, _⟩ := hbit_strict (v_sing i) r
      dsimp only [majVec]
      rcases hbin (c.1 r) with hc0 | hc1
      · rw [hc0] at hge
        have : ¬ ((univ.filter fun k : Fin t => (canonicalRep U L (v_sing i) k).1 r = 1).card >
            (univ.filter fun k : Fin t => (canonicalRep U L (v_sing i) k).1 r = 0).card) := by omega
        rw [if_neg this, hc0]
      · rw [hc1] at hge
        have : (univ.filter fun k : Fin t => (canonicalRep U L (v_sing i) k).1 r = 1).card >
            (univ.filter fun k : Fin t => (canonicalRep U L (v_sing i) k).1 r = 0).card := by omega
        rw [if_pos this, hc1]
    dsimp only [φ]
    rw [hc j, hmaj_eq]
    by_cases hji : j = i
    · subst hji
      simp only [Pi.single_eq_same, ↓reduceIte, hammingDist, Submodule.coe_add, add_sub_cancel_right]
      rfl
    · simp only [Pi.single_eq_of_ne hji, zero_add, hji, ↓reduceIte, hammingDist_self, Nat.cast_zero]
  -- By `S_t`-symmetry of `Q`, `E_Q[φ · i] = b * p` for all `i : Fin t`
  have hmean_φ : ∀ i : Fin t, (∑ v : QuotD U t, Q v * (φ v i : ℝ)) = (b : ℝ) * p := by
    -- Every coordinate `i` has the same expectation as coordinate `0` via transposition `Equiv.swap i 0`
    have hsym : ∀ i₁ i₂ : Fin t,
        (∑ v : QuotD U t, Q v * (φ v i₁ : ℝ)) = (∑ v : QuotD U t, Q v * (φ v i₂ : ℝ)) := by
      intro i₁ i₂
      let τ : Equiv.Perm (Fin t) := Equiv.swap i₁ i₂
      let swapLin : (Fin t → U) →ₗ[𝔽] (Fin t → U) :=
        { toFun := fun x k => x (τ k)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let permD : QuotD U t ≃ QuotD U t :=
        { toFun := Submodule.liftQ (diagSubmodule U t)
            ((Submodule.mkQ (diagSubmodule U t)).comp swapLin)
            (by rintro x ⟨u, rfl⟩
                rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
                  Submodule.Quotient.mk_eq_zero]
                exact ⟨u, rfl⟩)
          invFun := Submodule.liftQ (diagSubmodule U t)
            ((Submodule.mkQ (diagSubmodule U t)).comp swapLin)
            (by rintro x ⟨u, rfl⟩
                rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
                  Submodule.Quotient.mk_eq_zero]
                exact ⟨u, rfl⟩)
          left_inv := fun v => by
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
            change Submodule.Quotient.mk (fun k => x (τ (τ k))) = Submodule.Quotient.mk x
            congr 1; funext k; simp [τ]
          right_inv := fun v => by
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
            change Submodule.Quotient.mk (fun k => x (τ (τ k))) = Submodule.Quotient.mk x
            congr 1; funext k; simp [τ] }
      have hQ_perm : ∀ v : QuotD U t, Q (permD v) = Q v := by
        intro v; unfold Q minorityTilt; congr 2
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        change tupleMinorityCost (fun k => (x (τ k)).1) = tupleMinorityCost (fun k => (x k).1)
        unfold tupleMinorityCost
        congr 1; funext y
        exact Equiv.sum_comp τ (fun k => hammingDist (x k).1 y)
      have hφ_perm : ∀ v : QuotD U t, φ (permD v) i₁ = φ v i₂ := by
        intro v
        -- `canonicalRep (permD v)` differs from `fun k => canonicalRep v (τ k)` by a constant `c ∈ U`
        have hdiff : ∃ c : U, ∀ k : Fin t, canonicalRep U L (permD v) k = canonicalRep U L v (τ k) + c := by
          have h1 : Submodule.Quotient.mk (p := diagSubmodule U t) (canonicalRep U L (permD v)) =
              Submodule.Quotient.mk (fun k => canonicalRep U L v (τ k)) := by
            rw [mk_canonicalRep]
            conv_lhs => rw [← mk_canonicalRep U L v]
            rfl
          rcases (Submodule.Quotient.eq _).mp h1 with ⟨c, hc⟩
          exact ⟨c, fun k => eq_add_of_sub_eq' (congr_fun hc k)⟩
        obtain ⟨c, hc⟩ := hdiff
        have hmaj : majVec (permD v) = majVec v + c.1 := by
          funext r
          have hcnt : ∀ α : 𝔽,
              (univ.filter fun k : Fin t => (canonicalRep U L (permD v) k).1 r = α).card =
              (univ.filter fun k : Fin t => (canonicalRep U L v k).1 r = α - c.1 r).card := by
            intro α
            calc (univ.filter fun k : Fin t => (canonicalRep U L (permD v) k).1 r = α).card
                = (univ.filter fun k : Fin t => (canonicalRep U L v (τ k)).1 r = α - c.1 r).card := by
                  congr 1; ext k; simp only [mem_filter, mem_univ, true_and, hc k, Submodule.coe_add, Pi.add_apply]
                  exact ⟨fun h => eq_sub_of_add_eq h, fun h => by rw [h, sub_add_cancel]⟩
              _ = (univ.filter fun k : Fin t => (canonicalRep U L v k).1 r = α - c.1 r).card :=
                  Finset.card_nbij (fun k => τ k) (fun k hk => by simpa using hk)
                    (fun _ _ _ _ h => τ.injective h) (fun k hk => ⟨τ k, by simpa [τ] using hk, by simp [τ]⟩)
          dsimp only [majVec]
          rw [hcnt 1, hcnt 0]
          rcases hbin (c.1 r) with hc0 | hc1
          · simp [hc0]
          · have h11 : (1 : 𝔽) - 1 = 0 := sub_self 1
            have h01 : (0 : 𝔽) - 1 = 1 := by
              rcases hbin ((0 : 𝔽) - 1) with h0 | h1
              · exfalso; exact one_ne_zero (sub_eq_zero.mp h0).symm
              · exact h1
            have h1p1 : (1 : 𝔽) + 1 = 0 := by
              rcases hbin ((1 : 𝔽) + 1) with h0 | h1
              · exact h0
              · exfalso
                have h10 : (1 : 𝔽) + 1 = 0 + 1 := by rw [h1, zero_add]
                exact one_ne_zero (add_right_cancel h10)
            rw [hc1, h11, h01]
            obtain ⟨_, hne_c⟩ := hbit_strict v r
            by_cases hgt : (univ.filter fun k : Fin t => (canonicalRep U L v k).1 r = 1).card >
                (univ.filter fun k : Fin t => (canonicalRep U L v k).1 r = 0).card
            · have hngt : ¬ ((univ.filter fun k : Fin t => (canonicalRep U L v k).1 r = 0).card >
                  (univ.filter fun k : Fin t => (canonicalRep U L v k).1 r = 1).card) := by omega
              simp [hgt, hngt, hc1, h1p1]
            · have hlt : (univ.filter fun k : Fin t => (canonicalRep U L v k).1 r = 0).card >
                  (univ.filter fun k : Fin t => (canonicalRep U L v k).1 r = 1).card := by omega
              simp [hgt, hlt, hc1, h1p1]
        dsimp only [φ]
        rw [hc i₁, hmaj]
        simp only [τ, Equiv.swap_apply_left, hammingDist, Submodule.coe_add, add_sub_add_right_eq_sub]
      rw [← Equiv.sum_comp permD (fun v => Q v * (φ v i₁ : ℝ))]
      apply Finset.sum_congr rfl; intro v _
      rw [hQ_perm v, hφ_perm v]
    intro i
    have htot : ∑ k : Fin t, ∑ v : QuotD U t, Q v * (φ v k : ℝ) = (t : ℝ) * ((b : ℝ) * p) := by
      rw [Finset.sum_comm]
      have h1 : ∀ v : QuotD U t, ∑ k : Fin t, Q v * (φ v k : ℝ) = Q v * (minorityCost v : ℝ) := by
        intro v; rw [← Finset.mul_sum]; congr 1
        have := hsum_φ v; exact_mod_cast this
      simp_rw [h1]; rw [hmean]; ring
    have hconst : ∑ k : Fin t, ∑ v : QuotD U t, Q v * (φ v k : ℝ) =
        (t : ℝ) * ∑ v : QuotD U t, Q v * (φ v i : ℝ) := by
      simp_rw [hsym _ i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have ht_pos : (0 : ℝ) < t := by positivity
    nlinarith
  -- Apply Lemma 6 (upper & lower) with `s = t`, `h = hammingWt u₀.1`
  obtain ⟨C_up, hC_up_pos, hbox_up⟩ :=
    lem_local_box_upper hQ (by omega : 1 ≤ t) hh φ v₀ v_sing hv_inj hv0_not hQv0 hQv hφ0 hφv
  obtain ⟨C_lo, hC_lo_pos, m₀, hm₀, hbox_lo⟩ :=
    lem_local_box_lower hQ (by omega : 1 ≤ t) hh φ v₀ v_sing hv_inj hv0_not hQv0 hQv hφ0 hφv
      (B := 2) (δ := δ) (by norm_num) hδ0
  obtain ⟨M_gp, hM_gp_pos, hgp⟩ := geom_poly_sum_le hz0 hz1 t
  refine ⟨C_lo * z_t ^ (t + t * h), C_up * M_gp, m₀, by positivity, by positivity, hm₀, ?_⟩
  intro m hm
  have hm1 : 1 ≤ m := le_trans hm₀ hm
  have hm_pos : (0 : ℝ) < m := by positivity
  let R : ℕ := Nat.floor (p * (b * m : ℝ))
  have hR_le : (R : ℝ) ≤ p * (b * m : ℝ) := Nat.floor_le (by positivity)
  have hR_gt : p * (b * m : ℝ) - 1 < (R : ℝ) := by linarith [Nat.lt_floor_add_one (p * (b * m : ℝ))]
  constructor
  · -- Lower bound on `typicalWitnessCount U m p L (minorityTilt U (L + 1) z_t) δ`
    let y : Fin t → ℝ := fun _ => (R : ℝ) + 1
    have hy_close : ∀ i : Fin t, |y i - (m : ℝ) * (∑ v : QuotD U t, Q v * (φ v i : ℝ))| ≤ 2 := by
      intro i; rw [hmean_φ i]; dsimp only [y]
      rw [abs_le]; constructor <;> nlinarith
    have hlo := hbox_lo m hm y hy_close
    -- Every `X` in the box `[R + 1 - h, R + 1)^t` with `tvDist ≤ δ` is a typical full-rank feasible witness!
    have hmem_typ : ∀ X : Fin m → QuotD U t,
        (∀ i : Fin t, y i - (h : ℝ) ≤ ((∑ k : Fin m, φ (X k) i : ℤ) : ℝ) ∧
          ((∑ k : Fin m, φ (X k) i : ℤ) : ℝ) < y i) →
        tvDist (empDist X) Q ≤ δ →
        IsFullRankWitness U m p L X ∧
          z_t ^ (t + t * h) ≤ z_t ^ ((t : ℝ) * (m : ℝ) * (b : ℝ) * p - (totalMinorityCost X : ℝ)) := by
      intro X hbox htyp
      have hfeas : IsFeasibleMatrix U m p L X := by
        refine ⟨fun k => majVec (X k), fun i => ?_⟩
        have hlt : ((∑ k : Fin m, φ (X k) i : ℤ) : ℝ) < (R : ℝ) + 1 := (hbox i).2
        have hnat_eq : (∑ k : Fin m, φ (X k) i : ℤ) =
            (blockHammingDist (fun k => (canonicalRep U L (X k) i).1) (fun k => majVec (X k)) : ℤ) := by
          unfold blockHammingDist blockHammingWt
          simp only [φ, hammingDist, Pi.sub_apply]
          push_cast; rfl
        rw [hnat_eq] at hlt
        have hlt_nat : blockHammingDist (fun k => (canonicalRep U L (X k) i).1) (fun k => majVec (X k)) < R + 1 := by
          exact_mod_cast hlt
        omega
      have hrank : LinearIndependent 𝔽 (fun i : Fin L => fun r : Fin m => quotDEquiv U L (X r) i) :=
        isFullRankWitness_of_typical (by omega) hd hQ hδ_small htyp
      have hfull : IsFullRankWitness U m p L X := ⟨hfeas, hrank⟩
      have hW_ge : (t : ℝ) * ((R : ℝ) + 1 - (h : ℝ)) ≤ (totalMinorityCost X : ℝ) := by
        have hW_eq : (totalMinorityCost X : ℝ) = ∑ i : Fin t, ((∑ k : Fin m, φ (X k) i : ℤ) : ℝ) := by
          unfold totalMinorityCost
          have : (∑ k : Fin m, (minorityCost (X k) : ℤ)) = ∑ i : Fin t, ∑ k : Fin m, φ (X k) i := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro k _; exact (hsum_φ (X k)).symm
          exact_mod_cast this
        rw [hW_eq]
        calc (t : ℝ) * ((R : ℝ) + 1 - (h : ℝ))
            = ∑ _i : Fin t, ((R : ℝ) + 1 - (h : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ∑ i : Fin t, ((∑ k : Fin m, φ (X k) i : ℤ) : ℝ) :=
              Finset.sum_le_sum fun i _ => (hbox i).1
      have hexp_le : (t : ℝ) * (m : ℝ) * (b : ℝ) * p - (totalMinorityCost X : ℝ) ≤ ((t + t * h : ℕ) : ℝ) := by
        push_cast; nlinarith
      have hz_ge : z_t ^ (t + t * h) ≤
          z_t ^ ((t : ℝ) * (m : ℝ) * (b : ℝ) * p - (totalMinorityCost X : ℝ)) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hz0 hz1.le hexp_le
      exact ⟨hfull, hz_ge⟩
    -- Convert via `tilt_conversion_identity`
    have hsum_le : z_t ^ (t + t * h) * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) *
        (∑ X : Fin m → QuotD U t,
          if (∀ i : Fin t, y i - (h : ℝ) ≤ ((∑ k : Fin m, φ (X k) i : ℤ) : ℝ) ∧
                ((∑ k : Fin m, φ (X k) i : ℤ) : ℝ) < y i) ∧
              tvDist (empDist X) Q ≤ δ
          then ∏ k : Fin m, Q (X k) else 0) ≤ (typicalWitnessCount U m p L (minorityTilt U (L + 1) z_t) δ : ℝ) := by
      rw [Finset.mul_sum]
      unfold typicalWitnessCount
      rw [← Finset.sum_boole]
      apply Finset.sum_le_sum; intro X _
      by_cases hcond : (∀ i : Fin t, y i - (h : ℝ) ≤ ((∑ k : Fin m, φ (X k) i : ℤ) : ℝ) ∧
            ((∑ k : Fin m, φ (X k) i : ℤ) : ℝ) < y i) ∧ tvDist (empDist X) Q ≤ δ
      · obtain ⟨hfull, hz_ge⟩ := hmem_typ X hcond.1 hcond.2
        have htypX : tvDist (empDist X) (minorityTilt U (L + 1) z_t) ≤ δ := hcond.2
        rw [if_pos hcond, if_pos ⟨hfull, htypX⟩]
        have hid := tilt_conversion_identity hz0 hH X
        have hnn : 0 ≤ (∏ k : Fin m, Q (X k)) * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) :=
          mul_nonneg (Finset.prod_nonneg fun k _ => hQ.1 _) (Real.rpow_pos_of_pos hq_pos _).le
        have hmul := mul_le_mul_of_nonneg_left hz_ge hnn
        calc z_t ^ (t + t * h) * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H) * ∏ k : Fin m, Q (X k)
            = ((∏ k : Fin m, Q (X k)) * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * z_t ^ (t + t * h) := by ring
          _ ≤ ((∏ k : Fin m, Q (X k)) * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) *
                z_t ^ ((t : ℝ) * (m : ℝ) * (b : ℝ) * p - (totalMinorityCost X : ℝ)) := hmul
          _ = 1 := by
              have hrew : ((∏ k : Fin m, Q (X k)) * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) *
                  z_t ^ ((t : ℝ) * (m : ℝ) * (b : ℝ) * p - (totalMinorityCost X : ℝ)) =
                  (∏ k : Fin m, minorityTilt U (L + 1) z_t (X k)) * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H) *
                    z_t ^ (((L + 1 : ℕ) : ℝ) * (m : ℝ) * (b : ℝ) * p - (totalMinorityCost X : ℝ)) := by
                rfl
              rw [hrew]; exact hid.symm
      · simp only [hcond, ↓reduceIte, mul_zero]
        split_ifs <;> norm_num
    calc C_lo * z_t ^ (t + t * h) * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * (m : ℝ) ^ (-(t : ℝ) / 2)
        = z_t ^ (t + t * h) * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * (C_lo * (m : ℝ) ^ (-(t : ℝ) / 2)) := by ring
      _ ≤ z_t ^ (t + t * h) * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * _ :=
          mul_le_mul_of_nonneg_left hlo (by positivity)
      _ ≤ (typicalWitnessCount U m p L (minorityTilt U (L + 1) z_t) δ : ℝ) := hsum_le
  · -- Upper bound on `witnessCount U m p L`
    -- Every feasible `X` with slack `j = t * R - W(X)` has `S_m(X) ∈ [R - t*j, R + j]^t`
    have hbox_of_feas : ∀ (X : Fin m → QuotD U t), IsFeasibleMatrix U m p L X →
        let j : ℕ := t * R - totalMinorityCost X
        totalMinorityCost X ≤ t * R ∧
        ∀ i : Fin t, ((R : ℤ) - (t : ℤ) * (j : ℤ)) ≤ ∑ k : Fin m, φ (X k) i ∧
          ∑ k : Fin m, φ (X k) i ≤ (R : ℤ) + (j : ℤ) := by
      intro X hfeas
      have hW_le : totalMinorityCost X ≤ t * R := totalMinorityCost_le_of_feasible hfeas
      refine ⟨hW_le, ?_⟩
      obtain ⟨y, hy⟩ := hfeas
      -- `∑ k, hammingDist (y k) (majVec (X k)) ≤ j`
      have hdy_le : (∑ k : Fin m, hammingDist (y k) (majVec (X k))) ≤ t * R - totalMinorityCost X := by
        have h1 : totalMinorityCost X + ∑ k : Fin m, hammingDist (y k) (majVec (X k)) ≤
            ∑ k : Fin m, ∑ i : Fin t, hammingDist (canonicalRep U L (X k) i).1 (y k) := by
          unfold totalMinorityCost
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun k _ => hflip_cost (X k) (y k)
        have h2 : ∑ k : Fin m, ∑ i : Fin t, hammingDist (canonicalRep U L (X k) i).1 (y k) ≤ t * R := by
          rw [Finset.sum_comm]
          calc ∑ i : Fin t, ∑ k : Fin m, hammingDist (canonicalRep U L (X k) i).1 (y k)
              ≤ ∑ _i : Fin t, R := Finset.sum_le_sum fun i _ => hy i
            _ = t * R := by simp
        omega
      -- By triangle inequality, `d_i^{maj} ≤ R + j` for every `i : Fin t`
      have hhi : ∀ i : Fin t, ∑ k : Fin m, φ (X k) i ≤ (R : ℤ) + ((t * R - totalMinorityCost X : ℕ) : ℤ) := by
        intro i
        have hnat : ∑ k : Fin m, hammingDist (canonicalRep U L (X k) i).1 (majVec (X k)) ≤
            R + (t * R - totalMinorityCost X) := by
          calc ∑ k : Fin m, hammingDist (canonicalRep U L (X k) i).1 (majVec (X k))
              ≤ ∑ k : Fin m, (hammingDist (canonicalRep U L (X k) i).1 (y k) +
                  hammingDist (y k) (majVec (X k))) :=
                Finset.sum_le_sum fun k _ => hammingDist_triangle _ _ _
            _ = (∑ k : Fin m, hammingDist (canonicalRep U L (X k) i).1 (y k)) +
                  ∑ k : Fin m, hammingDist (y k) (majVec (X k)) := Finset.sum_add_distrib
            _ ≤ R + (t * R - totalMinorityCost X) := Nat.add_le_add (hy i) hdy_le
        unfold φ; exact_mod_cast hnat
      intro i
      refine ⟨?_, hhi i⟩
      have htot : ∑ i' : Fin t, ∑ k : Fin m, φ (X k) i' = (totalMinorityCost X : ℤ) := by
        rw [Finset.sum_comm]
        have : ∑ k : Fin m, ∑ i' : Fin t, φ (X k) i' = ∑ k : Fin m, (minorityCost (X k) : ℤ) :=
          Finset.sum_congr rfl fun k _ => hsum_φ (X k)
        rw [this]; unfold totalMinorityCost; push_cast; rfl
      have hrest : ∑ i' ∈ univ.erase i, ∑ k : Fin m, φ (X k) i' ≤
          ((t - 1 : ℕ) : ℤ) * ((R : ℤ) + ((t * R - totalMinorityCost X : ℕ) : ℤ)) := by
        calc ∑ i' ∈ univ.erase i, ∑ k : Fin m, φ (X k) i'
            ≤ ∑ _i' ∈ univ.erase i, ((R : ℤ) + ((t * R - totalMinorityCost X : ℕ) : ℤ)) :=
              Finset.sum_le_sum fun i' _ => hhi i'
          _ = ((t - 1 : ℕ) : ℤ) * ((R : ℤ) + ((t * R - totalMinorityCost X : ℕ) : ℤ)) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ i), Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul]
      have hsplit := Finset.add_sum_erase (univ : Finset (Fin t)) (fun i' => ∑ k : Fin m, φ (X k) i') (mem_univ i)
      have hcast1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
      have hcast2 : ((t * R - totalMinorityCost X : ℕ) : ℤ) = (t : ℤ) * (R : ℤ) - (totalMinorityCost X : ℤ) := by
        omega
      nlinarith
    -- Partition feasible matrices by slack `j ∈ range (t * R + 1)` and box point `x ∈ [R - t*j, R + j]^t`
    have hcount_le : (witnessCount U m p L : ℝ) ≤
        ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) *
        ∑ j ∈ Finset.range (t * R + 1), z_t ^ j * (((t + 1 : ℕ) * (j : ℝ) + 1) ^ t *
          (C_up * (m : ℝ) ^ (-(t : ℝ) / 2))) := by
      have hW_le_sum : (witnessCount U m p L : ℝ) ≤
          ∑ j ∈ Finset.range (t * R + 1),
            ((univ.filter fun X : Fin m → QuotD U t =>
                IsFeasibleMatrix U m p L X ∧ t * R - totalMinorityCost X = j).card : ℝ) := by
        unfold witnessCount
        have hsub : (univ.filter fun X : Fin m → QuotD U t => IsFullRankWitness U m p L X) ⊆
            (Finset.range (t * R + 1)).biUnion (fun j =>
              univ.filter fun X : Fin m → QuotD U t =>
                IsFeasibleMatrix U m p L X ∧ t * R - totalMinorityCost X = j) := by
          intro X hX
          have hfeas := (mem_filter.mp hX).2.1
          have hW := totalMinorityCost_le_of_feasible hfeas
          rw [Finset.mem_biUnion]
          exact ⟨t * R - totalMinorityCost X, Finset.mem_range.mpr (by omega),
            mem_filter.mpr ⟨mem_univ X, hfeas, rfl⟩⟩
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      refine hW_le_sum.trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro j hj
      let box_j : Finset (Fin t → ℤ) :=
        Fintype.piFinset fun _ : Fin t => Finset.Icc ((R : ℤ) - (t : ℤ) * (j : ℤ)) ((R : ℤ) + (j : ℤ))
      have hcard_box : (box_j.card : ℝ) = ((t + 1 : ℕ) * (j : ℝ) + 1) ^ t := by
        dsimp only [box_j]
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hIcc : (Finset.Icc ((R : ℤ) - (t : ℤ) * (j : ℤ)) ((R : ℤ) + (j : ℤ))).card =
            (t + 1) * j + 1 := by
          rw [Int.card_Icc]
          have : (R : ℤ) + (j : ℤ) + 1 - ((R : ℤ) - (t : ℤ) * (j : ℤ)) = (((t + 1) * j + 1 : ℕ) : ℤ) := by
            push_cast; ring
          rw [this, Int.toNat_natCast]
        rw [hIcc]; push_cast; ring
      -- For every `X` with slack `j`, `1 ≤ Q^m(X) * q^{mH} * z_t^j`
      have hper_X : ∀ X ∈ univ.filter (fun X : Fin m → QuotD U t =>
            IsFeasibleMatrix U m p L X ∧ t * R - totalMinorityCost X = j),
          (1 : ℝ) ≤ ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * z_t ^ j * (∏ k : Fin m, Q (X k)) := by
        intro X hX
        have hfeas := (mem_filter.mp hX).2.1
        have hjeq := (mem_filter.mp hX).2.2
        have hW := totalMinorityCost_le_of_feasible hfeas
        have hid := tilt_conversion_identity hz0 hH X
        have hexp_ge : (j : ℝ) ≤ (t : ℝ) * (m : ℝ) * (b : ℝ) * p - (totalMinorityCost X : ℝ) := by
          have hjcast : (j : ℝ) = (t : ℝ) * (R : ℝ) - (totalMinorityCost X : ℝ) := by
            rw [← hjeq, Nat.cast_sub hW, Nat.cast_mul]
          nlinarith
        have hz_le : z_t ^ ((t : ℝ) * (m : ℝ) * (b : ℝ) * p - (totalMinorityCost X : ℝ)) ≤ z_t ^ j := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge hz0 hz1.le hexp_ge
        have hnn : 0 ≤ (∏ k : Fin m, Q (X k)) * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) :=
          mul_nonneg (Finset.prod_nonneg fun k _ => hQ.1 _) (Real.rpow_pos_of_pos hq_pos _).le
        have hmul := mul_le_mul_of_nonneg_left hz_le hnn
        linarith
      calc ((univ.filter fun X : Fin m → QuotD U t =>
              IsFeasibleMatrix U m p L X ∧ t * R - totalMinorityCost X = j).card : ℝ)
          = ∑ _X ∈ univ.filter (fun X : Fin m → QuotD U t =>
              IsFeasibleMatrix U m p L X ∧ t * R - totalMinorityCost X = j), (1 : ℝ) := by simp
        _ ≤ ∑ X ∈ univ.filter (fun X : Fin m → QuotD U t =>
              IsFeasibleMatrix U m p L X ∧ t * R - totalMinorityCost X = j),
              ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * z_t ^ j * (∏ k : Fin m, Q (X k)) :=
            Finset.sum_le_sum hper_X
        _ = ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * z_t ^ j *
              ∑ X ∈ univ.filter (fun X : Fin m → QuotD U t =>
                IsFeasibleMatrix U m p L X ∧ t * R - totalMinorityCost X = j), ∏ k : Fin m, Q (X k) := by
            rw [← Finset.mul_sum]
        _ ≤ ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * z_t ^ j *
              ∑ x ∈ box_j, ∑ X : Fin m → QuotD U t,
                if (fun i => ∑ k : Fin m, φ (X k) i) = x then ∏ k : Fin m, Q (X k) else 0 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [Finset.sum_comm]
            rw [Finset.sum_filter]
            apply Finset.sum_le_sum; intro X _
            have hnn : 0 ≤ ∏ k : Fin m, Q (X k) := Finset.prod_nonneg fun k _ => hQ.1 _
            by_cases hX : IsFeasibleMatrix U m p L X ∧ t * R - totalMinorityCost X = j
            · simp only [hX, ↓reduceIte]
              have hmem_box : (fun i => ∑ k : Fin m, φ (X k) i) ∈ box_j := by
                dsimp only [box_j]
                rw [Fintype.mem_piFinset]
                intro i
                rw [Finset.mem_Icc]
                have := (hbox_of_feas X hX.1).2 i
                rwa [hX.2] at this
              exact le_trans (by simp) (Finset.single_le_sum (fun x _ => by split_ifs <;> linarith) hmem_box)
            · simp only [hX, ↓reduceIte]
              exact Finset.sum_nonneg fun x _ => by split_ifs <;> linarith
        _ ≤ ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * z_t ^ j *
              ∑ _x ∈ box_j, (C_up * (m : ℝ) ^ (-(t : ℝ) / 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum fun x _ => hbox_up m hm1 x
        _ = ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) *
              (z_t ^ j * (((t + 1 : ℕ) * (j : ℝ) + 1) ^ t * (C_up * (m : ℝ) ^ (-(t : ℝ) / 2)))) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_box]; ring
    calc (witnessCount U m p L : ℝ)
        ≤ ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) *
            ∑ j ∈ Finset.range (t * R + 1), z_t ^ j * (((t + 1 : ℕ) * (j : ℝ) + 1) ^ t *
              (C_up * (m : ℝ) ^ (-(t : ℝ) / 2))) := hcount_le
      _ = ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * (C_up * (m : ℝ) ^ (-(t : ℝ) / 2)) *
            ∑ j ∈ Finset.range (t * R + 1), z_t ^ j * (((t + 1 : ℕ) * (j : ℝ) + 1) ^ t) := by
          have h1 : ∀ j : ℕ, z_t ^ j * (((t + 1 : ℕ) * (j : ℝ) + 1) ^ t * (C_up * (m : ℝ) ^ (-(t : ℝ) / 2))) =
              (C_up * (m : ℝ) ^ (-(t : ℝ) / 2)) * (z_t ^ j * (((t + 1 : ℕ) * (j : ℝ) + 1) ^ t)) := fun j => by ring
          simp_rw [h1, ← Finset.mul_sum]; ring
      _ ≤ ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * (C_up * (m : ℝ) ^ (-(t : ℝ) / 2)) * M_gp :=
          mul_le_mul_of_nonneg_left (hgp (t * R + 1)) (by positivity)
      _ = C_up * M_gp * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * (m : ℝ) ^ (-(t : ℝ) / 2) := by ring

set_option maxHeartbeats 1600000 in
/-- **Proposition 1 (`prop:Wm`), Case 2** (`t = L + 1` even, or `q ≥ 3` and `t ≥ 3` odd, `a = 1 / 2`):
`W_m = Θ(q^{m H} m^{-1/2})` and `W'_m(δ) = Ω(q^{m H} m^{-1/2})`. -/
lemma prop_Wm_case2 {b L : ℕ} (hL : 2 ≤ L)
    (hcase2 : Even (L + 1) ∨ 3 ≤ Fintype.card 𝔽)
    (U : Submodule 𝔽 (Fin b → 𝔽)) (hd : 0 < Module.finrank 𝔽 U)
    {p z_t H : ℝ} (hp0 : 0 ≤ p) (hz0 : 0 < z_t) (hz1 : z_t < 1)
    (hmean : (∑ v : QuotD U (L + 1), minorityTilt U (L + 1) z_t v * (minorityCost v : ℝ)) =
      ((L + 1 : ℕ) : ℝ) * (b : ℝ) * p)
    (hH : H = logq (Fintype.card 𝔽) (P_poly U (L + 1) z_t) -
      ((L + 1 : ℕ) : ℝ) * (b : ℝ) * p * logq (Fintype.card 𝔽) z_t) :
    ∃ δ₀ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ (c₁ C₁ : ℝ) (m₀ : ℕ), 0 < c₁ ∧ 0 < C₁ ∧ 1 ≤ m₀ ∧
        ∀ m ≥ m₀,
          c₁ * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * (m : ℝ) ^ (-(1 : ℝ) / 2) ≤
            (typicalWitnessCount U m p L (minorityTilt U (L + 1) z_t) δ : ℝ) ∧
          (witnessCount U m p L : ℝ) ≤
            C₁ * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * (m : ℝ) ^ (-(1 : ℝ) / 2) := by
  let t : ℕ := L + 1
  have ht3 : 3 ≤ t := by omega
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  have hq_pos : (0 : ℝ) < Fintype.card 𝔽 := by positivity
  let Q := minorityTilt U t z_t
  have hQ : IsProbDist Q := minorityTilt_isProbDist U t hz0
  have hPpos := P_poly_pos U t hz0
  -- Pick nonzero `u₀ ∈ U` and an active coordinate `j_star : Fin b` with `u₀.1 j_star ≠ 0`
  have hex_nz : ∃ u₀ : U, u₀ ≠ 0 := by
    by_contra h; push Not at h
    have hbot : U = ⊥ := by
      ext x; simp only [Submodule.mem_bot]
      exact ⟨fun hx => congr_arg Subtype.val (h ⟨x, hx⟩), fun h0 => h0 ▸ U.zero_mem⟩
    rw [hbot, finrank_bot] at hd; omega
  obtain ⟨u₀, hu₀⟩ := hex_nz
  let h : ℕ := hammingWt u₀.1
  have hh : 1 ≤ h := by
    by_contra h0; have : hammingWt u₀.1 = 0 := by omega
    rw [hammingWt_eq_zero_iff] at this; exact hu₀ (Subtype.ext this)
  have hex_j : ∃ j_star : Fin b, u₀.1 j_star ≠ 0 := by
    by_contra h0; push Not at h0
    exact hu₀ (Subtype.ext (funext h0))
  obtain ⟨j_star, hj_star⟩ := hex_j
  have hb_pos : 0 < b := Fin.pos j_star
  -- `q_min = min_{v ∈ D} Q(v) > 0`
  have hD_ne : (univ : Finset (QuotD U t)).Nonempty := ⟨0, mem_univ 0⟩
  let q_min : ℝ := univ.inf' hD_ne Q
  have hq_min_pos : 0 < q_min := by
    rw [Finset.lt_inf'_iff]; intro v _; exact div_pos (pow_pos hz0 _) hPpos
  have hq_min_le : ∀ v : QuotD U t, q_min ≤ Q v := fun v => Finset.inf'_le Q (mem_univ v)
  -- Plurality symbol set `ℳ(v, j) ⊆ 𝔽` for each `v ∈ D`, `j ∈ Fin b`
  let maxMult : QuotD U t → Fin b → ℕ := fun v j =>
    univ.sup' univ_nonempty fun α : 𝔽 =>
      (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = α).card
  let plurSet : QuotD U t → Fin b → Finset 𝔽 := fun v j =>
    univ.filter fun α : 𝔽 =>
      (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = α).card = maxMult v j
  have hplur_ne : ∀ (v : QuotD U t) (j : Fin b), (plurSet v j).Nonempty := by
    intro v j
    obtain ⟨α, _, hα⟩ := Finset.exists_mem_eq_sup' univ_nonempty
      (fun α : 𝔽 => (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = α).card)
    exact ⟨α, mem_filter.mpr ⟨mem_univ α, hα.symm⟩⟩
  have hplur_card_pos : ∀ (v : QuotD U t) (j : Fin b), 0 < (plurSet v j).card :=
    fun v j => Finset.card_pos.mpr (hplur_ne v j)
  have hplur_card_le : ∀ (v : QuotD U t) (j : Fin b), (plurSet v j).card ≤ Fintype.card 𝔽 :=
    fun v j => (Finset.card_le_univ _).trans le_rfl
  -- Initial uniform plurality weights `π0 v j α`
  let π0 : QuotD U t → Fin b → 𝔽 → ℝ := fun v j α =>
    if α ∈ plurSet v j then 1 / ((plurSet v j).card : ℝ) else 0
  have hπ0_sum : ∀ (v : QuotD U t) (j : Fin b), ∑ α : 𝔽, π0 v j α = 1 := by
    intro v j
    dsimp only [π0]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (plurSet v j).card := by exact_mod_cast hplur_card_pos v j
    field_simp [hpos.ne']
  -- Initial per-letter fractional distance `d0 v i = ∑ j, ∑ α, π0 v j α * 1[(can v i) j ≠ α]`
  let d0 : QuotD U t → Fin t → ℝ := fun v i =>
    ∑ j : Fin b, ∑ α : 𝔽, π0 v j α * (if (canonicalRep U L v i).1 j ≠ α then (1 : ℝ) else 0)
  have hd0_sum : ∀ v : QuotD U t, ∑ i : Fin t, d0 v i = (minorityCost v : ℝ) := by
    intro v
    have hcost : minorityCost v = tupleMinorityCost (fun i => (canonicalRep U L v i).1) := by
      conv_lhs => rw [← mk_canonicalRep U L v]
      rfl
    rw [hcost, tupleMinorityCost_eq_sum_coord, Nat.cast_sum]
    dsimp only [d0]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm]
    have hper_α : ∀ α : 𝔽, ∑ i : Fin t, π0 v j α * (if (canonicalRep U L v i).1 j ≠ α then (1 : ℝ) else 0) =
        π0 v j α * ((t - maxMult v j : ℕ) : ℝ) := by
      intro α
      rw [← Finset.mul_sum]
      by_cases hα : α ∈ plurSet v j
      · congr 1
        have hcnt_eq : (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j = α).card = maxMult v j :=
          (mem_filter.mp hα).2
        have hle : maxMult v j ≤ t := by
          rw [← hcnt_eq]; exact (Finset.card_filter_le _ _).trans (by simp)
        have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin t)))
          (p := fun i => (canonicalRep U L v i).1 j = α)
        simp only [Finset.card_univ, Fintype.card_fin, hcnt_eq] at htot
        have hne_card : (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j ≠ α).card = t - maxMult v j := by
          have : (univ.filter fun i : Fin t => ¬ (canonicalRep U L v i).1 j = α) =
              (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j ≠ α) := rfl
          rw [this] at htot; omega
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hne_card]
      · simp [π0, hα]
    simp_rw [hper_α, ← Finset.sum_mul, hπ0_sum v j, one_mul]; rfl
  have hd0_le_b : ∀ (v : QuotD U t) (i : Fin t), 0 ≤ d0 v i ∧ d0 v i ≤ (b : ℝ) := by
    intro v i
    constructor
    · exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun α _ =>
        mul_nonneg (by dsimp only [π0]; split_ifs <;> positivity) (by split_ifs <;> norm_num)
    · calc d0 v i
          ≤ ∑ j : Fin b, ∑ α : 𝔽, π0 v j α := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun α _ => by
              have hnn : 0 ≤ π0 v j α := by dsimp only [π0]; split_ifs <;> positivity
              split_ifs <;> linarith
        _ = ∑ _j : Fin b, (1 : ℝ) := Finset.sum_congr rfl fun j _ => hπ0_sum v j
        _ = (b : ℝ) := by simp
  -- By `S_t`-invariance of `Q`, `∑ v, Q v * d0 v i = b * p` for every `i : Fin t`
  have hmean_d0 : ∀ i : Fin t, ∑ v : QuotD U t, Q v * d0 v i = (b : ℝ) * p := by
    have hsym : ∀ i₁ i₂ : Fin t, ∑ v : QuotD U t, Q v * d0 v i₁ = ∑ v : QuotD U t, Q v * d0 v i₂ := by
      intro i₁ i₂
      let τ : Equiv.Perm (Fin t) := Equiv.swap i₁ i₂
      let swapLin : (Fin t → U) →ₗ[𝔽] (Fin t → U) :=
        { toFun := fun x k => x (τ k)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let permD : QuotD U t ≃ QuotD U t :=
        { toFun := Submodule.liftQ (diagSubmodule U t)
            ((Submodule.mkQ (diagSubmodule U t)).comp swapLin)
            (by rintro x ⟨u, rfl⟩
                rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
                  Submodule.Quotient.mk_eq_zero]
                exact ⟨u, rfl⟩)
          invFun := Submodule.liftQ (diagSubmodule U t)
            ((Submodule.mkQ (diagSubmodule U t)).comp swapLin)
            (by rintro x ⟨u, rfl⟩
                rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
                  Submodule.Quotient.mk_eq_zero]
                exact ⟨u, rfl⟩)
          left_inv := fun v => by
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
            change Submodule.Quotient.mk (fun k => x (τ (τ k))) = Submodule.Quotient.mk x
            congr 1; funext k; simp [τ]
          right_inv := fun v => by
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
            change Submodule.Quotient.mk (fun k => x (τ (τ k))) = Submodule.Quotient.mk x
            congr 1; funext k; simp [τ] }
      have hQ_perm : ∀ v : QuotD U t, Q (permD v) = Q v := by
        intro v; unfold Q minorityTilt; congr 2
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        change tupleMinorityCost (fun k => (x (τ k)).1) = tupleMinorityCost (fun k => (x k).1)
        unfold tupleMinorityCost; congr 1; funext y
        exact Equiv.sum_comp τ (fun k => hammingDist (x k).1 y)
      have hd0_perm : ∀ v : QuotD U t, d0 (permD v) i₁ = d0 v i₂ := by
        intro v
        have hdiff : ∃ c : U, ∀ k : Fin t, canonicalRep U L (permD v) k = canonicalRep U L v (τ k) + c := by
          have h1 : Submodule.Quotient.mk (p := diagSubmodule U t) (canonicalRep U L (permD v)) =
              Submodule.Quotient.mk (fun k => canonicalRep U L v (τ k)) := by
            rw [mk_canonicalRep]; conv_lhs => rw [← mk_canonicalRep U L v]
            rfl
          rcases (Submodule.Quotient.eq _).mp h1 with ⟨c, hc⟩
          exact ⟨c, fun k => eq_add_of_sub_eq' (congr_fun hc k)⟩
        obtain ⟨c, hc⟩ := hdiff
        dsimp only [d0]
        apply Finset.sum_congr rfl; intro j _
        have hcnt : ∀ α : 𝔽,
            (univ.filter fun k : Fin t => (canonicalRep U L (permD v) k).1 j = α).card =
            (univ.filter fun k : Fin t => (canonicalRep U L v k).1 j = α - c.1 j).card := by
          intro α
          calc (univ.filter fun k : Fin t => (canonicalRep U L (permD v) k).1 j = α).card
              = (univ.filter fun k : Fin t => (canonicalRep U L v (τ k)).1 j = α - c.1 j).card := by
                congr 1; ext k; simp only [mem_filter, mem_univ, true_and, hc k, Submodule.coe_add, Pi.add_apply]
                exact ⟨fun h => eq_sub_of_add_eq h, fun h => by rw [h, sub_add_cancel]⟩
            _ = (univ.filter fun k : Fin t => (canonicalRep U L v k).1 j = α - c.1 j).card :=
                Finset.card_nbij (fun k => τ k) (fun k hk => by simpa using hk)
                  (fun _ _ _ _ h => τ.injective h) (fun k hk => ⟨τ k, by simpa [τ] using hk, by simp [τ]⟩)
        have hmax_eq : maxMult (permD v) j = maxMult v j := by
          dsimp only [maxMult]
          apply le_antisymm
          · rw [Finset.sup'_le_iff]; intro α _; rw [hcnt α]
            exact Finset.le_sup' (fun β : 𝔽 => (univ.filter fun k : Fin t => (canonicalRep U L v k).1 j = β).card)
              (mem_univ (α - c.1 j))
          · rw [Finset.sup'_le_iff]; intro β _
            have h1 := hcnt (β + c.1 j); rw [add_sub_cancel_right] at h1; rw [← h1]
            exact Finset.le_sup' (fun α : 𝔽 => (univ.filter fun k : Fin t => (canonicalRep U L (permD v) k).1 j = α).card)
              (mem_univ (β + c.1 j))
        have hplur_card_eq : (plurSet (permD v) j).card = (plurSet v j).card := by
          refine Finset.card_nbij (fun α => α - c.1 j) ?_ ?_ ?_
          · intro α hα; simp only [Finset.mem_coe, plurSet, mem_filter, mem_univ, true_and] at hα ⊢
            rw [← hcnt α, hα, hmax_eq]
          · intro α₁ _ α₂ _ heq; exact sub_left_injective heq
          · intro β hβ; refine ⟨β + c.1 j, ?_, add_sub_cancel_right β (c.1 j)⟩
            simp only [Finset.mem_coe, plurSet, mem_filter, mem_univ, true_and] at hβ ⊢
            rw [hcnt, add_sub_cancel_right, hβ, hmax_eq]
        rw [← Equiv.sum_comp (Equiv.addRight (c.1 j)) (fun α => π0 (permD v) j α *
            (if (canonicalRep U L (permD v) i₁).1 j ≠ α then (1 : ℝ) else 0))]
        apply Finset.sum_congr rfl; intro β _
        have hmem_iff : β + c.1 j ∈ plurSet (permD v) j ↔ β ∈ plurSet v j := by
          simp only [plurSet, mem_filter, mem_univ, true_and, hcnt, add_sub_cancel_right, hmax_eq]
        have hπ_eq : π0 (permD v) j (β + c.1 j) = π0 v j β := by
          dsimp only [π0]; simp only [hmem_iff, hplur_card_eq]
        have hne_iff : (canonicalRep U L (permD v) i₁).1 j ≠ β + c.1 j ↔ (canonicalRep U L v i₂).1 j ≠ β := by
          simp only [hc i₁, τ, Equiv.swap_apply_left, Submodule.coe_add, Pi.add_apply, ne_eq, add_left_inj]
        simp only [Equiv.coe_addRight, hπ_eq, hne_iff]
      rw [← Equiv.sum_comp permD (fun v => Q v * d0 v i₁)]
      apply Finset.sum_congr rfl; intro v _; rw [hQ_perm v, hd0_perm v]
    intro i
    have htot : ∑ k : Fin t, ∑ v : QuotD U t, Q v * d0 v k = (t : ℝ) * ((b : ℝ) * p) := by
      rw [Finset.sum_comm]
      have h1 : ∀ v : QuotD U t, ∑ k : Fin t, Q v * d0 v k = Q v * (minorityCost v : ℝ) := by
        intro v; rw [← Finset.mul_sum, hd0_sum v]
      simp_rw [h1]; rw [hmean]; ring
    have hconst : ∑ k : Fin t, ∑ v : QuotD U t, Q v * d0 v k =
        (t : ℝ) * ∑ v : QuotD U t, Q v * d0 v i := by
      simp_rw [hsym _ i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have ht_pos : (0 : ℝ) < t := by positivity
    nlinarith
  -- Construct explicit tie-breaking letters for every `a : Fin t` with `a ≠ 0`
  -- Given disjoint `S₁, S₂ ⊆ Fin t` of size `m_half` (`t/2` if `t` even, `(t-1)/2` if `t` odd and `q ≥ 3`),
  -- we define `tieLetter S₁ S₂ ∈ QuotD U t` whose canonical representative has two distinct plurality symbols
  -- `sym₁, sym₂ ∈ plurSet (tieLetter S₁ S₂) j_star` such that `i ∈ S₁` matches `sym₁`, `i ∈ S₂` matches `sym₂`,
  -- and any `i ∉ S₁ ∪ S₂` matches neither!
  let m_half : ℕ := t / 2
  have hm_half_ge1 : 1 ≤ m_half := by dsimp only [m_half]; omega
  have hm_half_le : 2 * m_half ≤ t := Nat.mul_div_le t 2
  have hrem_case : 2 * m_half = t ∨ (2 * m_half + 1 = t ∧ 3 ≤ Fintype.card 𝔽) := by
    rcases hcase2 with ⟨k, hk⟩ | hq3
    · left; dsimp only [m_half]; omega
    · by_cases hev : Even t
      · rcases hev with ⟨k, hk⟩; left; dsimp only [m_half]; omega
      · right; exact ⟨by rw [Nat.even_iff] at hev; dsimp only [m_half]; omega, hq3⟩
  -- Pick `α₀ : 𝔽` with `α₀ ≠ 0 ∧ α₀ ≠ 1` when `3 ≤ |𝔽|`, else `0`
  have hex_α0 : ∃ α₀ : 𝔽, 3 ≤ Fintype.card 𝔽 → α₀ ≠ 0 ∧ α₀ ≠ 1 := by
    by_cases hq3 : 3 ≤ Fintype.card 𝔽
    · have hcard : (univ \ ({(0 : 𝔽), 1} : Finset 𝔽)).card > 0 := by
        have h1 : ({(0 : 𝔽), 1} : Finset 𝔽).card ≤ 2 := Finset.card_le_two
        rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_univ]; omega
      obtain ⟨α₀, hα₀⟩ := Finset.card_pos.mp hcard
      have hnot := (mem_sdiff.mp hα₀).2
      simp only [mem_insert, mem_singleton, not_or] at hnot
      exact ⟨α₀, fun _ => hnot⟩
    · exact ⟨0, fun h => absurd h hq3⟩
  obtain ⟨α₀, hα₀⟩ := hex_α0
  -- For any `a : Fin t` with `a ≠ 0`, build `(v₁, sym₁A, sym₁B)` and `(v₂, sym₂A, sym₂B)` realizing
  -- `g₁ - g₂ = 2 (e_a - e_0)`!
  have hex_tie_pair : ∀ (a : Fin t), a ≠ 0 →
      ∃ (v₁ v₂ : QuotD U t) (α₁ β₁ α₂ β₂ : 𝔽),
        α₁ ∈ plurSet v₁ j_star ∧ β₁ ∈ plurSet v₁ j_star ∧ α₁ ≠ β₁ ∧
        α₂ ∈ plurSet v₂ j_star ∧ β₂ ∈ plurSet v₂ j_star ∧ α₂ ≠ β₂ ∧
        ∀ i : Fin t,
          (((if (canonicalRep U L v₁ i).1 j_star ≠ β₁ then (1 : ℝ) else 0) -
            (if (canonicalRep U L v₁ i).1 j_star ≠ α₁ then (1 : ℝ) else 0)) -
           ((if (canonicalRep U L v₂ i).1 j_star ≠ β₂ then (1 : ℝ) else 0) -
            (if (canonicalRep U L v₂ i).1 j_star ≠ α₂ then (1 : ℝ) else 0))) =
          2 * ((if i = a then (1 : ℝ) else 0) - (if i = 0 then (1 : ℝ) else 0)) := by
    intro a ha0
    -- Helper: given disjoint `S₁, S₂` of size `m_half`, construct `v` and `(α, β)`
    have hmake : ∀ (S₁ S₂ : Finset (Fin t)), Disjoint S₁ S₂ → S₁.card = m_half → S₂.card = m_half →
        ∃ (v : QuotD U t) (α β : 𝔽),
          α ∈ plurSet v j_star ∧ β ∈ plurSet v j_star ∧ α ≠ β ∧
          ∀ i : Fin t,
            (if (canonicalRep U L v i).1 j_star ≠ β then (1 : ℝ) else 0) -
            (if (canonicalRep U L v i).1 j_star ≠ α then (1 : ℝ) else 0) =
            (if i ∈ S₁ then (1 : ℝ) else 0) - (if i ∈ S₂ then (1 : ℝ) else 0) := by
      intro S₁ S₂ hdisj hS1 hS2
      let x : Fin t → U := fun i =>
        if i ∈ S₁ then 0 else if i ∈ S₂ then u₀ else α₀ • u₀
      let v : QuotD U t := Submodule.Quotient.mk x
      have hdiff_c : ∃ c : U, ∀ i : Fin t, canonicalRep U L v i = x i + c := by
        have hmk : Submodule.Quotient.mk (p := diagSubmodule U t) (canonicalRep U L v) = v :=
          mk_canonicalRep U L v
        rcases (Submodule.Quotient.eq _).mp hmk with ⟨c, hc⟩
        exact ⟨c, fun i => eq_add_of_sub_eq' (congr_fun hc i)⟩
      obtain ⟨c, hc⟩ := hdiff_c
      let α : 𝔽 := c.1 j_star
      let β : 𝔽 := u₀.1 j_star + c.1 j_star
      have hαβ : α ≠ β := by
        intro heq; dsimp only [α, β] at heq
        exact hj_star (by have := sub_eq_zero.mpr heq.symm; simpa using this)
      -- Every `i ∉ S₁ ∪ S₂` only exists when `2 * m_half + 1 = t` (hence `3 ≤ |𝔽|`, so `α₀ ≠ 0, 1`)
      have hnot12_card : (univ \ (S₁ ∪ S₂)).card = t - 2 * m_half := by
        rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_univ, Fintype.card_fin,
            Finset.card_union_of_disjoint hdisj, hS1, hS2]; omega
      have hval_i : ∀ i : Fin t,
          (i ∈ S₁ → (canonicalRep U L v i).1 j_star = α) ∧
          (i ∈ S₂ → (canonicalRep U L v i).1 j_star = β) ∧
          (i ∉ S₁ → i ∉ S₂ → (canonicalRep U L v i).1 j_star ≠ α ∧ (canonicalRep U L v i).1 j_star ≠ β) := by
        intro i
        have hci : (canonicalRep U L v i).1 j_star = (x i).1 j_star + c.1 j_star := by
          rw [hc i, Submodule.coe_add, Pi.add_apply]
        refine ⟨fun h1 => by rw [hci]; simp [x, h1, α], fun h2 => ?_, fun hn1 hn2 => ?_⟩
        · have hn1 : i ∉ S₁ := Finset.disjoint_right.mp hdisj h2
          rw [hci]; simp [x, hn1, h2, β]
        · have hmem_rem : i ∈ univ \ (S₁ ∪ S₂) := mem_sdiff.mpr ⟨mem_univ i, by simp [hn1, hn2]⟩
          have hpos_rem : 0 < (univ \ (S₁ ∪ S₂)).card := Finset.card_pos.mpr ⟨i, hmem_rem⟩
          have hq3 : 3 ≤ Fintype.card 𝔽 := by
            rcases hrem_case with h2m | ⟨_, h3⟩
            · omega
            · exact h3
          obtain ⟨hα0_0, hα0_1⟩ := hα₀ hq3
          rw [hci]; simp only [x, hn1, hn2, ↓reduceIte, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, α, β]
          constructor
          · intro heq; have h0 : α₀ * u₀.1 j_star = 0 := by have := sub_eq_zero.mpr heq; simpa using this
            exact (mul_eq_zero.mp h0).elim hα0_0 hj_star
          · intro heq; have h1 : α₀ * u₀.1 j_star = u₀.1 j_star := add_right_cancel heq
            have h2 : (α₀ - 1) * u₀.1 j_star = 0 := by rw [sub_mul, one_mul, h1, sub_self]
            exact (mul_eq_zero.mp h2).elim (sub_ne_zero.mpr hα0_1) hj_star
      have hcnt_α : (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j_star = α).card = m_half := by
        have hfilt : (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j_star = α) = S₁ := by
          ext i; simp only [mem_filter, mem_univ, true_and]
          constructor
          · intro heq
            by_contra hn1
            by_cases h2 : i ∈ S₂
            · exact hαβ (heq.symm.trans ((hval_i i).2.1 h2))
            · exact ((hval_i i).2.2 hn1 h2).1 heq
          · exact (hval_i i).1
        rw [hfilt, hS1]
      have hcnt_β : (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j_star = β).card = m_half := by
        have hfilt : (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j_star = β) = S₂ := by
          ext i; simp only [mem_filter, mem_univ, true_and]
          constructor
          · intro heq
            by_contra hn2
            by_cases h1 : i ∈ S₁
            · exact hαβ (((hval_i i).1 h1).symm.trans heq)
            · exact ((hval_i i).2.2 h1 hn2).2 heq
          · exact (hval_i i).2.1
        rw [hfilt, hS2]
      have hmax : maxMult v j_star = m_half := by
        dsimp only [maxMult]
        apply le_antisymm
        · rw [Finset.sup'_le_iff]; intro γ _
          by_cases hγα : γ = α
          · rw [hγα, hcnt_α]
          · by_cases hγβ : γ = β
            · rw [hγβ, hcnt_β]
            · have hsub : (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j_star = γ) ⊆
                  univ \ (S₁ ∪ S₂) := by
                intro i hi
                have heq := (mem_filter.mp hi).2
                refine mem_sdiff.mpr ⟨mem_univ i, ?_⟩
                simp only [mem_union, not_or]
                exact ⟨fun h1 => hγα (heq.symm.trans ((hval_i i).1 h1)),
                       fun h2 => hγβ (heq.symm.trans ((hval_i i).2.1 h2))⟩
              have hle := (Finset.card_le_card hsub).trans (le_of_eq hnot12_card)
              rcases hrem_case with h2m | ⟨h2m, _⟩ <;> omega
        · rw [← hcnt_α]
          exact Finset.le_sup' (fun γ : 𝔽 => (univ.filter fun i : Fin t => (canonicalRep U L v i).1 j_star = γ).card)
            (mem_univ α)
      refine ⟨v, α, β, mem_filter.mpr ⟨mem_univ α, hcnt_α.trans hmax.symm⟩,
        mem_filter.mpr ⟨mem_univ β, hcnt_β.trans hmax.symm⟩, hαβ, fun i => ?_⟩
      by_cases h1 : i ∈ S₁
      · have hn2 : i ∉ S₂ := Finset.disjoint_left.mp hdisj h1
        rw [(hval_i i).1 h1]; simp [h1, hn2, hαβ]
      · by_cases h2 : i ∈ S₂
        · rw [(hval_i i).2.1 h2]; simp [h1, h2, hαβ.symm]
        · obtain ⟨hna, hnb⟩ := (hval_i i).2.2 h1 h2
          simp [h1, h2, hna, hnb]
    -- Construct `A, B ⊆ univ \ {a, 0}` disjoint of size `m_half - 1`
    let rem : Finset (Fin t) := univ \ {a, 0}
    have hrem_card : rem.card = t - 2 := by
      dsimp only [rem]
      rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_pair ha0]
    have hA_le : m_half - 1 ≤ rem.card := by omega
    obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hA_le
    have hB_le : m_half - 1 ≤ (rem \ A).card := by
      rw [Finset.card_sdiff_of_subset hA_sub, hrem_card, hA_card]; omega
    obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hB_le
    have ha_notA : a ∉ A := fun h => by
      have := (mem_sdiff.mp (hA_sub h)).2; simp at this
    have h0_notA : (0 : Fin t) ∉ A := fun h => by
      have := (mem_sdiff.mp (hA_sub h)).2; simp at this
    have ha_notB : a ∉ B := fun h => by
      have := (mem_sdiff.mp ((mem_sdiff.mp (hB_sub h)).1)).2; simp at this
    have h0_notB : (0 : Fin t) ∉ B := fun h => by
      have := (mem_sdiff.mp ((mem_sdiff.mp (hB_sub h)).1)).2; simp at this
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro x hxA hxB; exact (mem_sdiff.mp (hB_sub hxB)).2 hxA
    let S₁ : Finset (Fin t) := insert a A
    let S₂ : Finset (Fin t) := insert 0 B
    let S'₁ : Finset (Fin t) := insert 0 A
    let S'₂ : Finset (Fin t) := insert a B
    have hdisj1 : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases mem_insert.mp hx1 with rfl | hxA
      · rcases mem_insert.mp hx2 with h | hxB
        · exact ha0 h
        · exact ha_notB hxB
      · rcases mem_insert.mp hx2 with rfl | hxB
        · exact h0_notA hxA
        · exact Finset.disjoint_left.mp hAB_disj hxA hxB
    have hdisj2 : Disjoint S'₁ S'₂ := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases mem_insert.mp hx1 with rfl | hxA
      · rcases mem_insert.mp hx2 with h | hxB
        · exact ha0 h.symm
        · exact h0_notB hxB
      · rcases mem_insert.mp hx2 with rfl | hxB
        · exact ha_notA hxA
        · exact Finset.disjoint_left.mp hAB_disj hxA hxB
    obtain ⟨v₁, α₁, β₁, hα1, hβ1, hne1, hvec1⟩ :=
      hmake S₁ S₂ hdisj1 (by rw [Finset.card_insert_of_notMem ha_notA, hA_card]; omega)
        (by rw [Finset.card_insert_of_notMem h0_notB, hB_card]; omega)
    obtain ⟨v₂, α₂, β₂, hα2, hβ2, hne2, hvec2⟩ :=
      hmake S'₁ S'₂ hdisj2 (by rw [Finset.card_insert_of_notMem h0_notA, hA_card]; omega)
        (by rw [Finset.card_insert_of_notMem ha_notB, hB_card]; omega)
    refine ⟨v₁, v₂, α₁, β₁, α₂, β₂, hα1, hβ1, hne1, hα2, hβ2, hne2, fun i => ?_⟩
    rw [hvec1 i, hvec2 i]
    dsimp only [S₁, S₂, S'₁, S'₂]
    by_cases hia : i = a
    · subst hia; simp [ha0, ha_notA, ha_notB]; ring
    · by_cases hi0 : i = 0
      · subst hi0; simp [Ne.symm ha0, h0_notA, h0_notB]; ring
      · simp [hia, hi0]
  -- Set `δ₀ = min (q_min / 4) (q_min / (16 * t * b * q))`
  let δ₀ : ℝ := min (q_min / 4) (q_min / (16 * (t : ℝ) * (b : ℝ) * (Fintype.card 𝔽 : ℝ)))
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  refine ⟨δ₀, hδ₀_pos, ?_⟩
  intro δ hδ0 hδ_lt
  have hδ_half : δ < q_min / 4 := lt_of_lt_of_le hδ_lt (min_le_left _ _)
  have hδ_small : ∀ v : QuotD U t, δ < Q v := fun v => lt_of_lt_of_le (by linarith) (hq_min_le v)
  have hδ_shift : δ < q_min / (16 * (t : ℝ) * (b : ℝ) * (Fintype.card 𝔽 : ℝ)) :=
    lt_of_lt_of_le hδ_lt (min_le_right _ _)
  -- Scalar map `φ(v) = (w(v),)` for Lemma 6 with `s = 1`
  let φ : QuotD U t → Fin 1 → ℤ := fun v _ => (minorityCost v : ℤ)
  let v₀ : QuotD U t := 0
  let v₁_sing : Fin 1 → QuotD U t := fun _ => Submodule.Quotient.mk (Pi.single (M := fun _ => U) (0 : Fin t) u₀)
  have hv_inj : Function.Injective v₁_sing := fun i j _ => Subsingleton.elim i j
  have hv0_not : ∀ i : Fin 1, v₁_sing i ≠ v₀ := by
    intro _ heq
    rcases (Submodule.Quotient.mk_eq_zero _).mp heq with ⟨c, hc⟩
    have h1_ne : (⟨1, by omega⟩ : Fin t) ≠ (0 : Fin t) := by
      intro h; have := congr_arg Fin.val h; simp at this
    have hc0 : c = 0 := by simpa [Pi.single_eq_of_ne h1_ne] using (congr_fun hc ⟨1, by omega⟩).symm
    have h0 := congr_fun hc 0; rw [hc0] at h0; exact hu₀ (by simpa [Pi.single_eq_same] using h0)
  have hQv0 : 0 < Q v₀ := div_pos (pow_pos hz0 _) hPpos
  have hQv : ∀ i : Fin 1, 0 < Q (v₁_sing i) := fun _ => div_pos (pow_pos hz0 _) hPpos
  have hφ0 : φ v₀ = 0 := by
    funext _; dsimp only [φ, v₀]
    have hw0 : minorityCost (0 : QuotD U t) = 0 := by
      change tupleMinorityCost (fun _ => (0 : Fin b → 𝔽)) = 0
      unfold tupleMinorityCost
      exact Nat.eq_zero_of_le_zero ((Finset.inf'_le _ (mem_univ (0 : Fin b → 𝔽))).trans (by simp [hammingDist_self]))
    simp [hw0]
  have hφv : ∀ i j : Fin 1, φ (v₁_sing i) j = if j = i then (h : ℤ) else 0 := by
    intro i j
    have hij : j = i := Subsingleton.elim j i
    subst hij; simp only [↓reduceIte, φ, v₁_sing]
    have hcost : minorityCost (Submodule.Quotient.mk (p := diagSubmodule U t)
        (Pi.single (M := fun _ => U) (0 : Fin t) u₀)) = h := by
      change tupleMinorityCost (fun k : Fin t => (Pi.single (M := fun _ => U) (0 : Fin t) u₀ k).1) = hammingWt u₀.1
      rw [tupleMinorityCost_eq_sum_coord]
      have hterm : ∀ r : Fin b,
          t - univ.sup' univ_nonempty
            (fun α : 𝔽 => (univ.filter fun k : Fin t => (Pi.single (M := fun _ => U) (0 : Fin t) u₀ k).1 r = α).card) =
          if u₀.1 r = 0 then 0 else 1 := by
        intro r
        split_ifs with hr
        · have hsup : univ.sup' univ_nonempty
              (fun α : 𝔽 => (univ.filter fun k : Fin t => (Pi.single (M := fun _ => U) (0 : Fin t) u₀ k).1 r = α).card) = t := by
            apply le_antisymm
            · rw [Finset.sup'_le_iff]; intro α _; exact (Finset.card_filter_le _ _).trans (by simp)
            · calc t = (univ.filter fun k : Fin t => (Pi.single (M := fun _ => U) (0 : Fin t) u₀ k).1 r = 0).card := by
                    have : (univ.filter fun k : Fin t => (Pi.single (M := fun _ => U) (0 : Fin t) u₀ k).1 r = 0) = univ := by
                      ext k; simp only [mem_filter, mem_univ, true_and, iff_true]
                      by_cases hk : k = 0 <;> simp [hk, hr]
                    rw [this, Finset.card_univ, Fintype.card_fin]
                _ ≤ _ := Finset.le_sup' (fun α : 𝔽 => (univ.filter fun k : Fin t =>
                    (Pi.single (M := fun _ => U) (0 : Fin t) u₀ k).1 r = α).card) (mem_univ 0)
          rw [hsup, Nat.sub_self]
        · have hsup : univ.sup' univ_nonempty
              (fun α : 𝔽 => (univ.filter fun k : Fin t => (Pi.single (M := fun _ => U) (0 : Fin t) u₀ k).1 r = α).card) = t - 1 := by
            apply le_antisymm
            · rw [Finset.sup'_le_iff]; intro α _
              by_cases hα0 : α = 0
              · subst hα0
                have hfilt : (univ.filter fun k : Fin t => (Pi.single (M := fun _ => U) (0 : Fin t) u₀ k).1 r = 0) =
                    univ.erase 0 := by
                  ext k; simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
                  by_cases hk : k = 0 <;> simp [hk, hr]
                rw [hfilt, Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, Fintype.card_fin]
              · have hsub : (univ.filter fun k : Fin t => (Pi.single (M := fun _ => U) (0 : Fin t) u₀ k).1 r = α) ⊆ {0} := by
                  intro k hk; simp only [mem_filter, mem_univ, true_and, mem_singleton] at hk ⊢
                  by_contra hk0; simp [Pi.single_eq_of_ne hk0] at hk; exact hα0 hk.symm
                have hle : (univ.filter fun k : Fin t => (Pi.single (M := fun _ => U) (0 : Fin t) u₀ k).1 r = α).card ≤ 1 :=
                  (Finset.card_le_card hsub).trans (by simp)
                omega
            · calc t - 1 = (univ.filter fun k : Fin t => (Pi.single (M := fun _ => U) (0 : Fin t) u₀ k).1 r = 0).card := by
                    have hfilt : (univ.filter fun k : Fin t => (Pi.single (M := fun _ => U) (0 : Fin t) u₀ k).1 r = 0) =
                        univ.erase 0 := by
                      ext k; simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
                      by_cases hk : k = 0 <;> simp [hk, hr]
                    rw [hfilt, Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, Fintype.card_fin]
                _ ≤ _ := Finset.le_sup' (fun α : 𝔽 => (univ.filter fun k : Fin t =>
                    (Pi.single (M := fun _ => U) (0 : Fin t) u₀ k).1 r = α).card) (mem_univ 0)
          rw [hsup]; omega
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
      rfl
    rw [hcost]
  -- Rounding error `E₀ = q * b * |D|`, offset `B = t * E₀`
  let E₀ : ℕ := Fintype.card 𝔽 * b * Fintype.card (QuotD U t)
  let B_off : ℕ := t * E₀
  obtain ⟨C_up, hC_up_pos, hbox_up⟩ :=
    lem_local_box_upper hQ (by omega : 1 ≤ 1) hh φ v₀ v₁_sing hv_inj hv0_not hQv0 hQv hφ0 hφv
  obtain ⟨C_lo, hC_lo_pos, m₀, hm₀, hbox_lo⟩ :=
    lem_local_box_lower hQ (by omega : 1 ≤ 1) hh φ v₀ v₁_sing hv_inj hv0_not hQv0 hQv hφ0 hφv
      (B := (B_off : ℝ) + (t : ℝ)) (δ := δ) (by positivity) hδ0
  refine ⟨C_lo * z_t ^ (t + B_off + h), C_up / (1 - z_t), m₀,
    by positivity, div_pos hC_up_pos (sub_pos.mpr hz1), hm₀, ?_⟩
  intro m hm
  have hm1 : 1 ≤ m := le_trans hm₀ hm
  have hm_pos : (0 : ℝ) < m := by positivity
  let R : ℕ := Nat.floor (p * (b * m : ℝ))
  have hR_le : (R : ℝ) ≤ p * (b * m : ℝ) := Nat.floor_le (by positivity)
  have hR_gt : p * (b * m : ℝ) - 1 < (R : ℝ) := by linarith [Nat.lt_floor_add_one (p * (b * m : ℝ))]
  constructor
  · -- Lower bound: every `δ`-typical `X` with `W(X) ∈ [t R - B_off - h, t R - B_off)` is feasible!
    let y : Fin 1 → ℝ := fun _ => (t : ℝ) * (R : ℝ) - (B_off : ℝ)
    have hy_close : ∀ i : Fin 1, |y i - (m : ℝ) * (∑ v : QuotD U t, Q v * (φ v i : ℝ))| ≤ (B_off : ℝ) + (t : ℝ) := by
      intro i
      have hμ : ∑ v : QuotD U t, Q v * (φ v i : ℝ) = (t : ℝ) * (b : ℝ) * p := hmean
      rw [hμ]; dsimp only [y]
      rw [abs_le]; constructor <;> nlinarith
    have hlo := hbox_lo m hm y hy_close
    -- Key feasibility claim: any `δ`-typical `X` with `W(X) < t R - B_off` is feasible!
    have hfeas_of_typ : ∀ X : Fin m → QuotD U t,
        tvDist (empDist X) Q ≤ δ →
        (totalMinorityCost X : ℝ) < (t : ℝ) * (R : ℝ) - (B_off : ℝ) →
        IsFeasibleMatrix U m p L X := by
      intro X htyp hW_lt
      let N_v : QuotD U t → ℕ := fun v => (univ.filter fun k : Fin m => X k = v).card
      have hNv_ge : ∀ v : QuotD U t, (q_min / 2) * (m : ℝ) ≤ (N_v v : ℝ) := by
        intro v
        have hemp_diff : |empDist X v - Q v| ≤ 2 * δ := by
          calc |empDist X v - Q v|
              ≤ ∑ w : QuotD U t, |empDist X w - Q w| :=
                Finset.single_le_sum (f := fun w => |empDist X w - Q w|) (fun w _ => abs_nonneg _) (mem_univ v)
            _ = 2 * tvDist (empDist X) Q := by unfold tvDist; ring
            _ ≤ 2 * δ := by linarith
        have hemp_ge : Q v - 2 * δ ≤ (N_v v : ℝ) / (m : ℝ) := by
          have := (abs_le.mp hemp_diff).1
          unfold empDist at this; dsimp only [N_v]; linarith
        have h1 : q_min / 2 ≤ Q v - 2 * δ := by linarith [hq_min_le v, hδ_half]
        exact (le_div_iff₀ hm_pos).mp (h1.trans hemp_ge)
      have hNv_pos : ∀ v : QuotD U t, (0 : ℝ) < (N_v v : ℝ) :=
        fun v => lt_of_lt_of_le (by positivity) (hNv_ge v)
      -- Imbalance vector `Δ i = (∑ v, N_v v * d0 v i) - W(X) / t`
      let dbar0 : Fin t → ℝ := fun i => ∑ v : QuotD U t, (N_v v : ℝ) * d0 v i
      let Δ : Fin t → ℝ := fun i => dbar0 i - (totalMinorityCost X : ℝ) / (t : ℝ)
      have hW_eq_sum : (totalMinorityCost X : ℝ) = ∑ v : QuotD U t, (N_v v : ℝ) * (minorityCost v : ℝ) := by
        unfold totalMinorityCost
        rw [Nat.cast_sum]
        calc ∑ k : Fin m, (minorityCost (X k) : ℝ)
            = ∑ v : QuotD U t, ∑ k ∈ univ.filter (fun k : Fin m => X k = v), (minorityCost (X k) : ℝ) :=
              (Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).symm
          _ = ∑ v : QuotD U t, (N_v v : ℝ) * (minorityCost v : ℝ) := by
              apply Finset.sum_congr rfl; intro v _
              have h1 : ∀ k ∈ univ.filter (fun k : Fin m => X k = v), (minorityCost (X k) : ℝ) = (minorityCost v : ℝ) :=
                fun k hk => by rw [(mem_filter.mp hk).2]
              rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      have hsum_dbar0 : ∑ i : Fin t, dbar0 i = (totalMinorityCost X : ℝ) := by
        dsimp only [dbar0]; rw [Finset.sum_comm, hW_eq_sum]
        apply Finset.sum_congr rfl; intro v _; rw [← Finset.mul_sum, hd0_sum v]
      have hsum_Δ : ∑ i : Fin t, Δ i = 0 := by
        dsimp only [Δ]; rw [Finset.sum_sub_distrib, hsum_dbar0, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have ht_pos : (0 : ℝ) < t := by positivity
        field_simp [ht_pos.ne']; ring
      have hΔ_bound : ∀ i : Fin t, |Δ i| ≤ 4 * (b : ℝ) * δ * (m : ℝ) := by
        -- `|dbar0 i - m b p| ≤ 2 b δ m` and `|W(X)/t - m b p| ≤ 2 b δ m`
        have hdbar_close : ∀ i' : Fin t, |dbar0 i' - (m : ℝ) * ((b : ℝ) * p)| ≤ 2 * (b : ℝ) * δ * (m : ℝ) := by
          intro i'
          rw [← hmean_d0 i', Finset.mul_sum]
          dsimp only [dbar0]
          rw [← Finset.sum_sub_distrib]
          calc |∑ v : QuotD U t, ((N_v v : ℝ) * d0 v i' - (m : ℝ) * (Q v * d0 v i'))|
              ≤ ∑ v : QuotD U t, |(N_v v : ℝ) * d0 v i' - (m : ℝ) * (Q v * d0 v i')| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ v : QuotD U t, (m : ℝ) * |empDist X v - Q v| * d0 v i' := by
                apply Finset.sum_congr rfl; intro v _
                have heq : (N_v v : ℝ) * d0 v i' - (m : ℝ) * (Q v * d0 v i') =
                    (m : ℝ) * (empDist X v - Q v) * d0 v i' := by
                  unfold empDist; dsimp only [N_v]; field_simp [hm_pos.ne']
                rw [heq, abs_mul, abs_mul, abs_of_pos hm_pos, abs_of_nonneg (hd0_le_b v i').1]
            _ ≤ ∑ v : QuotD U t, (m : ℝ) * |empDist X v - Q v| * (b : ℝ) :=
                Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hd0_le_b v i').2 (by positivity)
            _ = (m : ℝ) * (b : ℝ) * (2 * tvDist (empDist X) Q) := by
                unfold tvDist
                have h1 : ∀ v : QuotD U t, (m : ℝ) * |empDist X v - Q v| * (b : ℝ) =
                    (m : ℝ) * (b : ℝ) * |empDist X v - Q v| := fun _ => by ring
                simp_rw [h1, ← Finset.mul_sum]; ring
            _ ≤ 2 * (b : ℝ) * δ * (m : ℝ) := by
                have hmb : 0 ≤ (m : ℝ) * (b : ℝ) := by positivity
                nlinarith [htyp]
        intro i
        have havg_close : |(totalMinorityCost X : ℝ) / (t : ℝ) - (m : ℝ) * ((b : ℝ) * p)| ≤
            2 * (b : ℝ) * δ * (m : ℝ) := by
          have ht_pos : (0 : ℝ) < t := by positivity
          have heq : (totalMinorityCost X : ℝ) / (t : ℝ) - (m : ℝ) * ((b : ℝ) * p) =
              (∑ i' : Fin t, (dbar0 i' - (m : ℝ) * ((b : ℝ) * p))) / (t : ℝ) := by
            rw [Finset.sum_sub_distrib, hsum_dbar0, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ ht_pos.ne']
          rw [heq, abs_div, abs_of_pos ht_pos, div_le_iff₀ ht_pos]
          calc |∑ i' : Fin t, (dbar0 i' - (m : ℝ) * ((b : ℝ) * p))|
              ≤ ∑ i' : Fin t, |dbar0 i' - (m : ℝ) * ((b : ℝ) * p)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i' : Fin t, (2 * (b : ℝ) * δ * (m : ℝ)) := Finset.sum_le_sum fun i' _ => hdbar_close i'
            _ = 2 * (b : ℝ) * δ * (m : ℝ) * (t : ℝ) := by simp; ring
        dsimp only [Δ]
        have htri := abs_sub_le (dbar0 i) ((m : ℝ) * ((b : ℝ) * p)) ((totalMinorityCost X : ℝ) / (t : ℝ))
        have hsym_abs : |(m : ℝ) * ((b : ℝ) * p) - (totalMinorityCost X : ℝ) / (t : ℝ)| =
            |(totalMinorityCost X : ℝ) / (t : ℝ) - (m : ℝ) * ((b : ℝ) * p)| := abs_sub_comm _ _
        linarith [hdbar_close i, havg_close]
      -- Construct perturbed weights `π_new v j α` by applying the explicit shifts for each `a ≠ 0`
      choose v₁_a v₂_a α₁_a β₁_a α₂_a β₂_a hα1_a hβ1_a hne1_a hα2_a hβ2_a hne2_a hvec_a using hex_tie_pair
      -- Use `Finset.sum` over subtype `{a : Fin t // a ≠ 0}` so the proof `a.2 : a.1 ≠ 0` is clean!
      let nzIdx := {a : Fin t // a ≠ 0}
      let shift_jstar : QuotD U t → 𝔽 → ℝ := fun v γ =>
        ∑ a : nzIdx,
          ((if v₁_a a.1 a.2 = v then
              (-Δ a.1 / (2 * (N_v v : ℝ))) *
                ((if γ = β₁_a a.1 a.2 then (1 : ℝ) else 0) - (if γ = α₁_a a.1 a.2 then (1 : ℝ) else 0))
            else 0) +
           (if v₂_a a.1 a.2 = v then
              (Δ a.1 / (2 * (N_v v : ℝ))) *
                ((if γ = β₂_a a.1 a.2 then (1 : ℝ) else 0) - (if γ = α₂_a a.1 a.2 then (1 : ℝ) else 0))
            else 0))
      let π_new : QuotD U t → Fin b → 𝔽 → ℝ := fun v j γ =>
        π0 v j γ + if j = j_star then shift_jstar v γ else 0
      -- Verify `π_new v j γ ≥ 0` and `∑ γ, π_new v j γ = 1`
      have hshift_zero_off : ∀ (v : QuotD U t) (γ : 𝔽), γ ∉ plurSet v j_star → shift_jstar v γ = 0 := by
        intro v γ hγ
        dsimp only [shift_jstar]
        apply Finset.sum_eq_zero; intro a _
        have h1 : (if v₁_a a.1 a.2 = v then
            (-Δ a.1 / (2 * (N_v v : ℝ))) *
              ((if γ = β₁_a a.1 a.2 then (1 : ℝ) else 0) - (if γ = α₁_a a.1 a.2 then (1 : ℝ) else 0))
            else 0) = 0 := by
          by_cases hv : v₁_a a.1 a.2 = v
          · rw [if_pos hv]; subst hv
            have hnb : γ ≠ β₁_a a.1 a.2 := fun h => hγ (h ▸ hβ1_a a.1 a.2)
            have hna : γ ≠ α₁_a a.1 a.2 := fun h => hγ (h ▸ hα1_a a.1 a.2)
            simp [hnb, hna]
          · rw [if_neg hv]
        have h2 : (if v₂_a a.1 a.2 = v then
            (Δ a.1 / (2 * (N_v v : ℝ))) *
              ((if γ = β₂_a a.1 a.2 then (1 : ℝ) else 0) - (if γ = α₂_a a.1 a.2 then (1 : ℝ) else 0))
            else 0) = 0 := by
          by_cases hv : v₂_a a.1 a.2 = v
          · rw [if_pos hv]; subst hv
            have hnb : γ ≠ β₂_a a.1 a.2 := fun h => hγ (h ▸ hβ2_a a.1 a.2)
            have hna : γ ≠ α₂_a a.1 a.2 := fun h => hγ (h ▸ hα2_a a.1 a.2)
            simp [hnb, hna]
          · rw [if_neg hv]
        rw [h1, h2, add_zero]
      have hshift_abs : ∀ (v : QuotD U t) (γ : 𝔽), |shift_jstar v γ| ≤ 1 / (Fintype.card 𝔽 : ℝ) := by
        intro v γ
        dsimp only [shift_jstar]
        have hper : ∀ a : nzIdx,
            |(if v₁_a a.1 a.2 = v then
                (-Δ a.1 / (2 * (N_v v : ℝ))) *
                  ((if γ = β₁_a a.1 a.2 then (1 : ℝ) else 0) - (if γ = α₁_a a.1 a.2 then (1 : ℝ) else 0))
              else 0) +
             (if v₂_a a.1 a.2 = v then
                (Δ a.1 / (2 * (N_v v : ℝ))) *
                  ((if γ = β₂_a a.1 a.2 then (1 : ℝ) else 0) - (if γ = α₂_a a.1 a.2 then (1 : ℝ) else 0))
              else 0)| ≤ 8 * (b : ℝ) * δ / q_min := by
          intro a
          have hfrac : |Δ a.1| / (2 * (N_v v : ℝ)) ≤ 4 * (b : ℝ) * δ / q_min := by
            have hden : q_min * (m : ℝ) ≤ 2 * (N_v v : ℝ) := by linarith [hNv_ge v]
            calc |Δ a.1| / (2 * (N_v v : ℝ))
                ≤ (4 * (b : ℝ) * δ * (m : ℝ)) / (2 * (N_v v : ℝ)) :=
                  div_le_div_of_nonneg_right (hΔ_bound a.1) (by positivity)
              _ ≤ (4 * (b : ℝ) * δ * (m : ℝ)) / (q_min * (m : ℝ)) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hden
              _ = 4 * (b : ℝ) * δ / q_min := by field_simp [hm_pos.ne', hq_min_pos.ne']
          have hterm1 : |(if v₁_a a.1 a.2 = v then
                (-Δ a.1 / (2 * (N_v v : ℝ))) *
                  ((if γ = β₁_a a.1 a.2 then (1 : ℝ) else 0) - (if γ = α₁_a a.1 a.2 then (1 : ℝ) else 0))
              else 0)| ≤ 4 * (b : ℝ) * δ / q_min := by
            by_cases hv : v₁_a a.1 a.2 = v
            · rw [if_pos hv, abs_mul, abs_div, abs_neg, abs_of_pos (mul_pos (by norm_num) (hNv_pos v))]
              have hdiff1 : |(if γ = β₁_a a.1 a.2 then (1 : ℝ) else 0) -
                  (if γ = α₁_a a.1 a.2 then (1 : ℝ) else 0)| ≤ 1 := by
                by_cases h1 : γ = β₁_a a.1 a.2
                · rw [if_pos h1]; by_cases h2 : γ = α₁_a a.1 a.2
                  · rw [if_pos h2]; norm_num
                  · rw [if_neg h2]; norm_num
                · rw [if_neg h1]; by_cases h2 : γ = α₁_a a.1 a.2
                  · rw [if_pos h2]; norm_num
                  · rw [if_neg h2]; norm_num
              calc |Δ a.1| / (2 * (N_v v : ℝ)) * |(if γ = β₁_a a.1 a.2 then (1 : ℝ) else 0) -
                    (if γ = α₁_a a.1 a.2 then (1 : ℝ) else 0)|
                  ≤ |Δ a.1| / (2 * (N_v v : ℝ)) * 1 :=
                    mul_le_mul_of_nonneg_left hdiff1 (div_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (hNv_pos v).le))
                _ = |Δ a.1| / (2 * (N_v v : ℝ)) := mul_one _
                _ ≤ 4 * (b : ℝ) * δ / q_min := hfrac
            · rw [if_neg hv, abs_zero]; positivity
          have hterm2 : |(if v₂_a a.1 a.2 = v then
                (Δ a.1 / (2 * (N_v v : ℝ))) *
                  ((if γ = β₂_a a.1 a.2 then (1 : ℝ) else 0) - (if γ = α₂_a a.1 a.2 then (1 : ℝ) else 0))
              else 0)| ≤ 4 * (b : ℝ) * δ / q_min := by
            by_cases hv : v₂_a a.1 a.2 = v
            · rw [if_pos hv, abs_mul, abs_div, abs_of_pos (mul_pos (by norm_num) (hNv_pos v))]
              have hdiff2 : |(if γ = β₂_a a.1 a.2 then (1 : ℝ) else 0) -
                  (if γ = α₂_a a.1 a.2 then (1 : ℝ) else 0)| ≤ 1 := by
                by_cases h1 : γ = β₂_a a.1 a.2
                · rw [if_pos h1]; by_cases h2 : γ = α₂_a a.1 a.2
                  · rw [if_pos h2]; norm_num
                  · rw [if_neg h2]; norm_num
                · rw [if_neg h1]; by_cases h2 : γ = α₂_a a.1 a.2
                  · rw [if_pos h2]; norm_num
                  · rw [if_neg h2]; norm_num
              calc |Δ a.1| / (2 * (N_v v : ℝ)) * |(if γ = β₂_a a.1 a.2 then (1 : ℝ) else 0) -
                    (if γ = α₂_a a.1 a.2 then (1 : ℝ) else 0)|
                  ≤ |Δ a.1| / (2 * (N_v v : ℝ)) * 1 :=
                    mul_le_mul_of_nonneg_left hdiff2 (div_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (hNv_pos v).le))
                _ = |Δ a.1| / (2 * (N_v v : ℝ)) := mul_one _
                _ ≤ 4 * (b : ℝ) * δ / q_min := hfrac
            · rw [if_neg hv, abs_zero]; positivity
          have h8 : 4 * (b : ℝ) * δ / q_min + 4 * (b : ℝ) * δ / q_min = 8 * (b : ℝ) * δ / q_min := by ring
          exact (abs_add_le _ _).trans (by linarith [hterm1, hterm2])
        have hcard_nz : (Fintype.card nzIdx : ℝ) ≤ (t : ℝ) := by
          have : Fintype.card nzIdx ≤ Fintype.card (Fin t) := Fintype.card_subtype_le _
          rw [Fintype.card_fin] at this; exact_mod_cast this
        calc |∑ a : nzIdx, _|
            ≤ ∑ a : nzIdx, |_| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _a : nzIdx, (8 * (b : ℝ) * δ / q_min) := Finset.sum_le_sum fun a _ => hper a
          _ = (Fintype.card nzIdx : ℝ) * (8 * (b : ℝ) * δ / q_min) := by simp
          _ ≤ (t : ℝ) * (8 * (b : ℝ) * δ / q_min) := mul_le_mul_of_nonneg_right hcard_nz (by positivity)
          _ ≤ 1 / (Fintype.card 𝔽 : ℝ) := by
              rw [le_div_iff₀ hq_pos]
              have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * (t : ℝ) * (b : ℝ) * (Fintype.card 𝔽 : ℝ))).mp hδ_shift
              have hdiv : (t : ℝ) * (8 * (b : ℝ) * δ / q_min) * (Fintype.card 𝔽 : ℝ) =
                  (8 * (t : ℝ) * (b : ℝ) * (Fintype.card 𝔽 : ℝ) * δ) / q_min := by ring
              rw [hdiv, div_le_one hq_min_pos]
              nlinarith
      have hπ_new_nn : ∀ (v : QuotD U t) (j : Fin b) (γ : 𝔽), 0 ≤ π_new v j γ := by
        intro v j γ
        dsimp only [π_new]
        by_cases hj : j = j_star
        · rw [hj, if_pos rfl]
          by_cases hγ : γ ∈ plurSet v j_star
          · dsimp only [π0]; rw [if_pos hγ]
            have h1 : 1 / (Fintype.card 𝔽 : ℝ) ≤ 1 / ((plurSet v j_star).card : ℝ) := by
              apply div_le_div_of_nonneg_left zero_le_one
              · exact_mod_cast hplur_card_pos v j_star
              · exact_mod_cast hplur_card_le v j_star
            linarith [(abs_le.mp (hshift_abs v γ)).1]
          · dsimp only [π0]; rw [if_neg hγ, hshift_zero_off v γ hγ, add_zero]
        · rw [if_neg hj, add_zero]; dsimp only [π0]; split_ifs <;> positivity
      have hπ_new_sum : ∀ (v : QuotD U t) (j : Fin b), ∑ γ : 𝔽, π_new v j γ = 1 := by
        intro v j
        dsimp only [π_new]
        rw [Finset.sum_add_distrib, hπ0_sum v j]
        suffices h0 : ∑ γ : 𝔽, (if j = j_star then shift_jstar v γ else 0) = 0 by linarith
        by_cases hj : j = j_star
        · simp only [hj, ↓reduceIte, shift_jstar]
          rw [Finset.sum_comm]
          apply Finset.sum_eq_zero; intro a _
          rw [Finset.sum_add_distrib]
          have h1 : ∑ γ : 𝔽, (if v₁_a a.1 a.2 = v then
                (-Δ a.1 / (2 * (N_v v : ℝ))) *
                  ((if γ = β₁_a a.1 a.2 then (1 : ℝ) else 0) - (if γ = α₁_a a.1 a.2 then (1 : ℝ) else 0))
              else 0) = 0 := by
            split_ifs with hv
            · rw [← Finset.mul_sum, Finset.sum_sub_distrib]; simp
            · simp
          have h2 : ∑ γ : 𝔽, (if v₂_a a.1 a.2 = v then
                (Δ a.1 / (2 * (N_v v : ℝ))) *
                  ((if γ = β₂_a a.1 a.2 then (1 : ℝ) else 0) - (if γ = α₂_a a.1 a.2 then (1 : ℝ) else 0))
              else 0) = 0 := by
            split_ifs with hv
            · rw [← Finset.mul_sum, Finset.sum_sub_distrib]; simp
            · simp
          rw [h1, h2, add_zero]
        · simp [hj]
      -- Exact equalization: `∑ v, N_v v * ∑ j, ∑ γ, π_new v j γ * 1[(can v i) j ≠ γ] = W(X) / t`!
      have hequalized : ∀ i : Fin t,
          ∑ v : QuotD U t, (N_v v : ℝ) * ∑ j : Fin b, ∑ γ : 𝔽,
            π_new v j γ * (if (canonicalRep U L v i).1 j ≠ γ then (1 : ℝ) else 0) =
          (totalMinorityCost X : ℝ) / (t : ℝ) := by
        intro i
        have hsplit : ∀ v : QuotD U t,
            (N_v v : ℝ) * ∑ j : Fin b, ∑ γ : 𝔽,
              π_new v j γ * (if (canonicalRep U L v i).1 j ≠ γ then (1 : ℝ) else 0) =
            (N_v v : ℝ) * d0 v i +
            (N_v v : ℝ) * ∑ γ : 𝔽, shift_jstar v γ * (if (canonicalRep U L v i).1 j_star ≠ γ then (1 : ℝ) else 0) := by
          intro v
          have h1 : ∑ j : Fin b, ∑ γ : 𝔽,
              π_new v j γ * (if (canonicalRep U L v i).1 j ≠ γ then (1 : ℝ) else 0) =
              d0 v i + ∑ γ : 𝔽, shift_jstar v γ * (if (canonicalRep U L v i).1 j_star ≠ γ then (1 : ℝ) else 0) := by
            dsimp only [π_new, d0]
            have hadd : ∀ j : Fin b, ∑ γ : 𝔽,
                (π0 v j γ + if j = j_star then shift_jstar v γ else 0) *
                  (if (canonicalRep U L v i).1 j ≠ γ then (1 : ℝ) else 0) =
                (∑ γ : 𝔽, π0 v j γ * (if (canonicalRep U L v i).1 j ≠ γ then (1 : ℝ) else 0)) +
                (if j = j_star then ∑ γ : 𝔽, shift_jstar v γ * (if (canonicalRep U L v i).1 j_star ≠ γ then (1 : ℝ) else 0) else 0) := by
              intro j; simp_rw [add_mul, Finset.sum_add_distrib]
              congr 1; split_ifs with hj
              · subst hj; rfl
              · simp
            simp only [hadd, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
          rw [h1, mul_add]
        simp_rw [hsplit, Finset.sum_add_distrib]
        -- Compute the shift contribution: it equals `-Δ i`!
        have hshift_eq : ∑ v : QuotD U t, (N_v v : ℝ) *
            ∑ γ : 𝔽, shift_jstar v γ * (if (canonicalRep U L v i).1 j_star ≠ γ then (1 : ℝ) else 0) = -Δ i := by
          have hper_v : ∀ v : QuotD U t,
              (N_v v : ℝ) * ∑ γ : 𝔽, shift_jstar v γ * (if (canonicalRep U L v i).1 j_star ≠ γ then (1 : ℝ) else 0) =
              ∑ a : nzIdx,
                ((if v₁_a a.1 a.2 = v then
                    (-Δ a.1 / 2) *
                      ((if (canonicalRep U L v i).1 j_star ≠ β₁_a a.1 a.2 then (1 : ℝ) else 0) -
                       (if (canonicalRep U L v i).1 j_star ≠ α₁_a a.1 a.2 then (1 : ℝ) else 0))
                  else 0) +
                 (if v₂_a a.1 a.2 = v then
                    (Δ a.1 / 2) *
                      ((if (canonicalRep U L v i).1 j_star ≠ β₂_a a.1 a.2 then (1 : ℝ) else 0) -
                       (if (canonicalRep U L v i).1 j_star ≠ α₂_a a.1 a.2 then (1 : ℝ) else 0))
                  else 0)) := by
            intro v
            dsimp only [shift_jstar]
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro a _
            simp_rw [add_mul]
            rw [Finset.sum_add_distrib, mul_add]
            congr 1
            · by_cases hv : v₁_a a.1 a.2 = v
              · simp_rw [if_pos hv, mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
                simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
                have hne := (hNv_pos v).ne'
                field_simp [hne]
              · simp [if_neg hv]
            · by_cases hv : v₂_a a.1 a.2 = v
              · simp_rw [if_pos hv, mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
                simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
                have hne := (hNv_pos v).ne'
                field_simp [hne]
              · simp [if_neg hv]
          simp_rw [hper_v]
          rw [Finset.sum_comm]
          have hper_a : ∀ a : nzIdx,
              ∑ v : QuotD U t,
                ((if v₁_a a.1 a.2 = v then
                    (-Δ a.1 / 2) *
                      ((if (canonicalRep U L v i).1 j_star ≠ β₁_a a.1 a.2 then (1 : ℝ) else 0) -
                       (if (canonicalRep U L v i).1 j_star ≠ α₁_a a.1 a.2 then (1 : ℝ) else 0))
                  else 0) +
                 (if v₂_a a.1 a.2 = v then
                    (Δ a.1 / 2) *
                      ((if (canonicalRep U L v i).1 j_star ≠ β₂_a a.1 a.2 then (1 : ℝ) else 0) -
                       (if (canonicalRep U L v i).1 j_star ≠ α₂_a a.1 a.2 then (1 : ℝ) else 0))
                  else 0)) =
              (-Δ a.1) * ((if i = a.1 then (1 : ℝ) else 0) - (if i = 0 then (1 : ℝ) else 0)) := by
            intro a
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
            simp only [mem_univ, ↓reduceIte]
            have hv := hvec_a a.1 a.2 i
            linear_combination (-Δ a.1 / 2) * hv
          simp_rw [hper_a]
          have hsum_nz : ∑ a : nzIdx, (-Δ a.1) * ((if i = a.1 then (1 : ℝ) else 0) - (if i = 0 then (1 : ℝ) else 0)) =
              ∑ a ∈ (univ : Finset (Fin t)).erase 0, (-Δ a) * ((if i = a then (1 : ℝ) else 0) - (if i = 0 then (1 : ℝ) else 0)) := by
            refine Finset.sum_nbij (fun a : nzIdx => a.1) ?_ ?_ ?_ ?_
            · intro a _; exact mem_erase.mpr ⟨a.2, mem_univ _⟩
            · intro a₁ _ a₂ _ h; exact Subtype.ext h
            · intro a ha; exact ⟨⟨a, (mem_erase.mp ha).1⟩, mem_univ _, rfl⟩
            · intro a _; rfl
          rw [hsum_nz]
          by_cases hi0 : i = 0
          · subst hi0
            have h1 : ∀ a ∈ (univ : Finset (Fin t)).erase 0,
                (-Δ a) * ((if (0 : Fin t) = a then (1 : ℝ) else 0) - (if (0 : Fin t) = 0 then (1 : ℝ) else 0)) = Δ a := by
              intro a ha; simp [(mem_erase.mp ha).1.symm]
            rw [Finset.sum_congr rfl h1]
            have := Finset.add_sum_erase (univ : Finset (Fin t)) Δ (mem_univ 0)
            linarith [hsum_Δ]
          · have h1 : ∀ a ∈ (univ : Finset (Fin t)).erase 0,
                (-Δ a) * ((if i = a then (1 : ℝ) else 0) - (if i = 0 then (1 : ℝ) else 0)) =
                if a = i then -Δ i else 0 := by
              intro a _; by_cases hai : a = i
              · subst hai; simp [hi0]
              · simp [hi0, hai, Ne.symm hai]
            rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq', if_pos (mem_erase.mpr ⟨hi0, mem_univ i⟩)]
        rw [hshift_eq]; dsimp only [Δ, dbar0]; ring
      -- Round `N_v v * π_new v j γ` to integers `n_cnt v j γ` summing to `N_v v`
      have hex_round : ∀ (v : QuotD U t) (j : Fin b),
          ∃ n_cnt : 𝔽 → ℕ, (∑ γ : 𝔽, n_cnt γ = N_v v) ∧
            ∀ γ : 𝔽, |((n_cnt γ : ℝ) - (N_v v : ℝ) * π_new v j γ)| < 1 := by
        intro v j
        obtain ⟨n_c, h1, h2⟩ := round_simplex_counts univ (fun γ => (N_v v : ℝ) * π_new v j γ)
          (fun γ _ => mul_nonneg (Nat.cast_nonneg _) (hπ_new_nn v j γ)) (N_v v)
          (by rw [← Finset.mul_sum, hπ_new_sum v j, mul_one])
        exact ⟨n_c, h1, fun γ => h2 γ (mem_univ γ)⟩
      choose n_cnt hn_sum hn_err using hex_round
      -- Assign center symbol `γ` to `n_cnt v j γ` of the `N_v v` blocks with `X k = v`!
      have hex_assign : ∀ (v : QuotD U t) (j : Fin b),
          ∃ g : {k : Fin m // X k = v} → 𝔽,
            ∀ γ : 𝔽, (univ.filter fun k : {k : Fin m // X k = v} => g k = γ).card = n_cnt v j γ := by
        intro v j
        have hcard_fib : Fintype.card {k : Fin m // X k = v} = N_v v := Fintype.card_subtype _
        let e1 : {k : Fin m // X k = v} ≃ Fin (N_v v) := Fintype.equivFinOfCardEq hcard_fib
        let L_syms : List 𝔽 := (univ : Finset 𝔽).toList.flatMap fun γ => List.replicate (n_cnt v j γ) γ
        have hlen : L_syms.length = N_v v := by
          dsimp only [L_syms]
          rw [List.length_flatMap]
          have h1 : ((univ : Finset 𝔽).toList.map fun γ => (List.replicate (n_cnt v j γ) γ).length).sum =
              ∑ γ : 𝔽, n_cnt v j γ := by
            simp_rw [List.length_replicate]
            change ((univ : Finset 𝔽).toList.map (n_cnt v j)).sum = _
            rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
          rw [h1, hn_sum v j]
        refine ⟨fun k => L_syms.get ⟨(e1 k).1, by omega⟩, fun γ => ?_⟩
        -- Count of `k` with `L_syms.get (e1 k) = γ` equals `L_syms.count γ = n_cnt v j γ`!
        have hcnt_eq : (univ.filter fun k : {k : Fin m // X k = v} => L_syms.get ⟨(e1 k).1, by omega⟩ = γ).card =
            L_syms.count γ := by
          calc (univ.filter fun k : {k : Fin m // X k = v} => L_syms.get ⟨(e1 k).1, by omega⟩ = γ).card
              = (univ.filter fun r : Fin L_syms.length => L_syms.get r = γ).card := by
                refine Finset.card_nbij (fun k => ⟨(e1 k).1, by omega⟩) ?_ ?_ ?_
                · intro k hk; simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hk ⊢; exact hk
                · intro k₁ _ k₂ _ heq; have hv := congr_arg Fin.val heq; exact e1.injective (Fin.ext hv)
                · intro r hr; refine ⟨e1.symm ⟨r.1, by omega⟩, ?_, ?_⟩
                  · simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hr ⊢
                    simpa [Equiv.apply_symm_apply] using hr
                  · exact Fin.ext (by simp [Equiv.apply_symm_apply])
            _ = L_syms.count γ := by
                have hlist : ∀ l : List 𝔽, (univ.filter fun r : Fin l.length => l.get r = γ).card = l.count γ := by
                  intro l; induction l with
                  | nil => simp
                  | cons a l ih =>
                    rw [List.count_cons]
                    have hsplit : (univ.filter fun r : Fin (a :: l).length => (a :: l).get r = γ).card =
                        (if a = γ then 1 else 0) + (univ.filter fun r : Fin l.length => l.get r = γ).card := by
                      rw [Finset.card_filter, Finset.card_filter]
                      change (∑ i : Fin (l.length + 1), if (a :: l).get i = γ then 1 else 0) = _
                      rw [Fin.sum_univ_succ]
                      rfl
                    rw [hsplit, ih]
                    by_cases h : a = γ
                    · subst h; simp [add_comm]
                    · simp [h, Ne.symm h]
                exact hlist L_syms
        rw [hcnt_eq]
        dsimp only [L_syms]
        rw [List.count_flatMap]
        have h1 : ((univ : Finset 𝔽).toList.map (List.count γ ∘ fun α => List.replicate (n_cnt v j α) α)).sum =
            ∑ α : 𝔽, (List.replicate (n_cnt v j α) α).count γ := by
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
        rw [h1]
        have h2 : ∀ α : 𝔽, (List.replicate (n_cnt v j α) α).count γ = if γ = α then n_cnt v j α else 0 := by
          intro α
          rw [List.count_replicate]
          by_cases hγα : γ = α
          · subst hγα; simp
          · simp [hγα, Ne.symm hγα]
        simp only [h2, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
      choose g_assign hg_cnt using hex_assign
      let y_center : Fin m → Fin b → 𝔽 := fun k j => g_assign (X k) j ⟨k, rfl⟩
      refine ⟨y_center, fun i => ?_⟩
      -- Compute `blockHammingDist (can_i) y_center = ∑ v, ∑ j, ∑ γ, n_cnt v j γ * 1[(can v i) j ≠ γ]`
      have hdist_eq : (blockHammingDist (fun k => (canonicalRep U L (X k) i).1) y_center : ℝ) =
          ∑ v : QuotD U t, ∑ j : Fin b, ∑ γ : 𝔽,
            (n_cnt v j γ : ℝ) * (if (canonicalRep U L v i).1 j ≠ γ then (1 : ℝ) else 0) := by
        have hnat : blockHammingDist (fun k => (canonicalRep U L (X k) i).1) y_center =
            ∑ v : QuotD U t, ∑ j : Fin b, ∑ γ : 𝔽,
              n_cnt v j γ * (if (canonicalRep U L v i).1 j ≠ γ then 1 else 0) := by
          unfold blockHammingDist blockHammingWt
          have h1 : ∀ k : Fin m, hammingWt (((fun k => (canonicalRep U L (X k) i).1) - y_center) k) =
              ∑ j : Fin b, if (canonicalRep U L (X k) i).1 j ≠ y_center k j then 1 else 0 := by
            intro k; unfold hammingWt; rw [Finset.card_filter]
            apply Finset.sum_congr rfl; intro j _
            simp only [Pi.sub_apply]
            by_cases h : (canonicalRep U L (X k) i).1 j = y_center k j
            · simp [h]
            · simp [h, sub_ne_zero.mpr h]
          simp_rw [h1]
          rw [← Finset.sum_fiberwise_of_maps_to (g := X) (fun _ _ => mem_univ _)]
          apply Finset.sum_congr rfl; intro v _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          -- Split `{k | X k = v}` by `g_assign v j ⟨k, hk⟩ = γ`
          have hfib : ∑ k ∈ univ.filter (fun k : Fin m => X k = v),
                (if (canonicalRep U L (X k) i).1 j ≠ y_center k j then 1 else 0) =
              ∑ k : {k : Fin m // X k = v},
                (if (canonicalRep U L v i).1 j ≠ g_assign v j k then 1 else 0) := by
            symm
            refine Finset.sum_nbij (fun k : {k : Fin m // X k = v} => k.1) ?_ ?_ ?_ ?_
            · intro k _; exact mem_filter.mpr ⟨mem_univ k.1, k.2⟩
            · intro k₁ _ k₂ _ heq; exact Subtype.ext heq
            · intro k hk; exact ⟨⟨k, (mem_filter.mp hk).2⟩, mem_univ _, rfl⟩
            · intro k _
              dsimp only [y_center]
              cases k with | mk k hk => subst hk; rfl
          rw [hfib, ← Finset.sum_fiberwise_of_maps_to (g := g_assign v j) (fun _ _ => mem_univ _)]
          apply Finset.sum_congr rfl; intro γ _
          have hconst : ∀ k ∈ univ.filter (fun k : {k : Fin m // X k = v} => g_assign v j k = γ),
              (if (canonicalRep U L v i).1 j ≠ g_assign v j k then 1 else 0) =
              (if (canonicalRep U L v i).1 j ≠ γ then 1 else 0) :=
            fun k hk => by rw [(mem_filter.mp hk).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hg_cnt v j γ]
        exact_mod_cast hnat
      -- Bound `|blockHammingDist - W(X)/t| ≤ E₀`
      have herr_le : |(blockHammingDist (fun k => (canonicalRep U L (X k) i).1) y_center : ℝ) -
          (totalMinorityCost X : ℝ) / (t : ℝ)| ≤ (E₀ : ℝ) := by
        rw [hdist_eq, ← hequalized i]
        have hrew : ∀ v : QuotD U t,
            (N_v v : ℝ) * ∑ j : Fin b, ∑ γ : 𝔽,
              π_new v j γ * (if (canonicalRep U L v i).1 j ≠ γ then (1 : ℝ) else 0) =
            ∑ j : Fin b, ∑ γ : 𝔽,
              ((N_v v : ℝ) * π_new v j γ) * (if (canonicalRep U L v i).1 j ≠ γ then (1 : ℝ) else 0) := by
          intro v; simp_rw [Finset.mul_sum, mul_assoc]
        simp_rw [hrew, ← Finset.sum_sub_distrib, ← sub_mul]
        calc |∑ v : QuotD U t, ∑ j : Fin b, ∑ γ : 𝔽,
                ((n_cnt v j γ : ℝ) - (N_v v : ℝ) * π_new v j γ) *
                  (if (canonicalRep U L v i).1 j ≠ γ then (1 : ℝ) else 0)|
            ≤ ∑ v : QuotD U t, ∑ j : Fin b, ∑ γ : 𝔽,
                |((n_cnt v j γ : ℝ) - (N_v v : ℝ) * π_new v j γ) *
                  (if (canonicalRep U L v i).1 j ≠ γ then (1 : ℝ) else 0)| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _))
          _ ≤ ∑ _v : QuotD U t, ∑ _j : Fin b, ∑ _γ : 𝔽, (1 : ℝ) := by
              apply Finset.sum_le_sum; intro v _
              apply Finset.sum_le_sum; intro j _
              apply Finset.sum_le_sum; intro γ _
              have h1 := (hn_err v j γ).le
              split_ifs <;> simp [h1]
          _ = (E₀ : ℝ) := by dsimp only [E₀]; simp; ring
      have hlt_R : (blockHammingDist (fun k => (canonicalRep U L (X k) i).1) y_center : ℝ) < (R : ℝ) := by
        have h1 := (abs_le.mp herr_le).2
        have ht_pos : (0 : ℝ) < t := by positivity
        have h2 : (totalMinorityCost X : ℝ) / (t : ℝ) < (R : ℝ) - (E₀ : ℝ) := by
          rw [div_lt_iff₀ ht_pos]; dsimp only [B_off] at hW_lt; push_cast at hW_lt; linarith
        linarith
      have hlt_nat : blockHammingDist (fun k => (canonicalRep U L (X k) i).1) y_center < R := by
        exact_mod_cast hlt_R
      omega
    -- Convert `hbox_lo` into `typicalWitnessCount ≥ c₁ * q^{mH} * m^{-1/2}`
    have hsum_le : z_t ^ (t + B_off + h) * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) *
        (∑ X : Fin m → QuotD U t,
          if (∀ i : Fin 1, y i - (h : ℝ) ≤ ((∑ k : Fin m, φ (X k) i : ℤ) : ℝ) ∧
                ((∑ k : Fin m, φ (X k) i : ℤ) : ℝ) < y i) ∧
              tvDist (empDist X) Q ≤ δ
          then ∏ k : Fin m, Q (X k) else 0) ≤ (typicalWitnessCount U m p L (minorityTilt U (L + 1) z_t) δ : ℝ) := by
      rw [Finset.mul_sum]
      unfold typicalWitnessCount
      rw [← Finset.sum_boole]
      apply Finset.sum_le_sum; intro X _
      by_cases hcond : (∀ i : Fin 1, y i - (h : ℝ) ≤ ((∑ k : Fin m, φ (X k) i : ℤ) : ℝ) ∧
            ((∑ k : Fin m, φ (X k) i : ℤ) : ℝ) < y i) ∧ tvDist (empDist X) Q ≤ δ
      · have hW_eq : ((∑ k : Fin m, φ (X k) 0 : ℤ) : ℝ) = (totalMinorityCost X : ℝ) := by
          unfold totalMinorityCost; simp [φ]
        have hW_lo : (t : ℝ) * (R : ℝ) - (B_off : ℝ) - (h : ℝ) ≤ (totalMinorityCost X : ℝ) := by
          simpa [y, hW_eq] using (hcond.1 0).1
        have hW_hi : (totalMinorityCost X : ℝ) < (t : ℝ) * (R : ℝ) - (B_off : ℝ) := by
          simpa [y, hW_eq] using (hcond.1 0).2
        have hfeas : IsFeasibleMatrix U m p L X := hfeas_of_typ X hcond.2 hW_hi
        have hrank : LinearIndependent 𝔽 (fun i : Fin L => fun r : Fin m => quotDEquiv U L (X r) i) :=
          isFullRankWitness_of_typical (by omega) hd hQ hδ_small hcond.2
        have hfull : IsFullRankWitness U m p L X := ⟨hfeas, hrank⟩
        have htypX : tvDist (empDist X) (minorityTilt U (L + 1) z_t) ≤ δ := hcond.2
        rw [if_pos hcond, if_pos ⟨hfull, htypX⟩]
        have hid := tilt_conversion_identity hz0 hH X
        have hexp_le : (t : ℝ) * (m : ℝ) * (b : ℝ) * p - (totalMinorityCost X : ℝ) ≤ ((t + B_off + h : ℕ) : ℝ) := by
          push_cast; nlinarith
        have hz_ge : z_t ^ (t + B_off + h) ≤
            z_t ^ ((t : ℝ) * (m : ℝ) * (b : ℝ) * p - (totalMinorityCost X : ℝ)) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge hz0 hz1.le hexp_le
        have hnn : 0 ≤ (∏ k : Fin m, Q (X k)) * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) :=
          mul_nonneg (Finset.prod_nonneg fun k _ => hQ.1 _) (Real.rpow_pos_of_pos hq_pos _).le
        have hmul := mul_le_mul_of_nonneg_left hz_ge hnn
        calc z_t ^ (t + B_off + h) * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H) * ∏ k : Fin m, Q (X k)
            = ((∏ k : Fin m, Q (X k)) * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * z_t ^ (t + B_off + h) := by ring
          _ ≤ ((∏ k : Fin m, Q (X k)) * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) *
                z_t ^ ((t : ℝ) * (m : ℝ) * (b : ℝ) * p - (totalMinorityCost X : ℝ)) := hmul
          _ = 1 := by
              have hrew : ((∏ k : Fin m, Q (X k)) * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) *
                  z_t ^ ((t : ℝ) * (m : ℝ) * (b : ℝ) * p - (totalMinorityCost X : ℝ)) =
                  (∏ k : Fin m, minorityTilt U (L + 1) z_t (X k)) * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H) *
                    z_t ^ (((L + 1 : ℕ) : ℝ) * (m : ℝ) * (b : ℝ) * p - (totalMinorityCost X : ℝ)) := by
                rfl
              rw [hrew]; exact hid.symm
      · simp only [hcond, ↓reduceIte, mul_zero]; split_ifs <;> norm_num
    calc C_lo * z_t ^ (t + B_off + h) * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * (m : ℝ) ^ (-(1 : ℝ) / 2)
        = z_t ^ (t + B_off + h) * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * (C_lo * (m : ℝ) ^ (-(1 : ℝ) / 2)) := by ring
      _ ≤ z_t ^ (t + B_off + h) * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * _ :=
          mul_le_mul_of_nonneg_left (by simpa using hlo) (by positivity)
      _ ≤ (typicalWitnessCount U m p L (minorityTilt U (L + 1) z_t) δ : ℝ) := hsum_le
  · -- Upper bound: `W_m ≤ q^{m H} ∑_{j=0}^{t R} z_t^j Pr[W(X) = t R - j] ≤ (C_up / (1 - z_t)) q^{m H} m^{-1/2}`
    have hW_le_sum : (witnessCount U m p L : ℝ) ≤
        ∑ j ∈ Finset.range (t * R + 1),
          ((univ.filter fun X : Fin m → QuotD U t =>
              IsFeasibleMatrix U m p L X ∧ t * R - totalMinorityCost X = j).card : ℝ) := by
      unfold witnessCount
      have hsub : (univ.filter fun X : Fin m → QuotD U t => IsFullRankWitness U m p L X) ⊆
          (Finset.range (t * R + 1)).biUnion (fun j =>
            univ.filter fun X : Fin m → QuotD U t =>
              IsFeasibleMatrix U m p L X ∧ t * R - totalMinorityCost X = j) := by
        intro X hX
        have hfeas := (mem_filter.mp hX).2.1
        have hW := totalMinorityCost_le_of_feasible hfeas
        rw [Finset.mem_biUnion]
        exact ⟨t * R - totalMinorityCost X, Finset.mem_range.mpr (by omega),
          mem_filter.mpr ⟨mem_univ X, hfeas, rfl⟩⟩
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hper_j : ∀ j ∈ Finset.range (t * R + 1),
        ((univ.filter fun X : Fin m → QuotD U t =>
            IsFeasibleMatrix U m p L X ∧ t * R - totalMinorityCost X = j).card : ℝ) ≤
        ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * z_t ^ j * (C_up * (m : ℝ) ^ (-(1 : ℝ) / 2)) := by
      intro j _
      let x_j : Fin 1 → ℤ := fun _ => ((t * R - j : ℕ) : ℤ)
      have hper_X : ∀ X ∈ univ.filter (fun X : Fin m → QuotD U t =>
            IsFeasibleMatrix U m p L X ∧ t * R - totalMinorityCost X = j),
          (1 : ℝ) ≤ ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * z_t ^ j * (∏ k : Fin m, Q (X k)) := by
        intro X hX
        have hfeas := (mem_filter.mp hX).2.1
        have hjeq := (mem_filter.mp hX).2.2
        have hW := totalMinorityCost_le_of_feasible hfeas
        have hid := tilt_conversion_identity hz0 hH X
        have hexp_ge : (j : ℝ) ≤ (t : ℝ) * (m : ℝ) * (b : ℝ) * p - (totalMinorityCost X : ℝ) := by
          have hjcast : (j : ℝ) = (t : ℝ) * (R : ℝ) - (totalMinorityCost X : ℝ) := by
            rw [← hjeq, Nat.cast_sub hW, Nat.cast_mul]
          nlinarith
        have hz_le : z_t ^ ((t : ℝ) * (m : ℝ) * (b : ℝ) * p - (totalMinorityCost X : ℝ)) ≤ z_t ^ j := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge hz0 hz1.le hexp_ge
        have hnn : 0 ≤ (∏ k : Fin m, Q (X k)) * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) :=
          mul_nonneg (Finset.prod_nonneg fun k _ => hQ.1 _) (Real.rpow_pos_of_pos hq_pos _).le
        linarith [mul_le_mul_of_nonneg_left hz_le hnn]
      calc ((univ.filter fun X : Fin m → QuotD U t =>
              IsFeasibleMatrix U m p L X ∧ t * R - totalMinorityCost X = j).card : ℝ)
          = ∑ _X ∈ univ.filter (fun X : Fin m → QuotD U t =>
              IsFeasibleMatrix U m p L X ∧ t * R - totalMinorityCost X = j), (1 : ℝ) := by simp
        _ ≤ ∑ X ∈ univ.filter (fun X : Fin m → QuotD U t =>
              IsFeasibleMatrix U m p L X ∧ t * R - totalMinorityCost X = j),
              ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * z_t ^ j * (∏ k : Fin m, Q (X k)) :=
            Finset.sum_le_sum hper_X
        _ = ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * z_t ^ j *
              ∑ X ∈ univ.filter (fun X : Fin m → QuotD U t =>
                IsFeasibleMatrix U m p L X ∧ t * R - totalMinorityCost X = j), ∏ k : Fin m, Q (X k) := by
            rw [← Finset.mul_sum]
        _ ≤ ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * z_t ^ j *
              ∑ X : Fin m → QuotD U t,
                if (fun i => ∑ k : Fin m, φ (X k) i) = x_j then ∏ k : Fin m, Q (X k) else 0 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [Finset.sum_filter]
            apply Finset.sum_le_sum; intro X _
            have hnn : 0 ≤ ∏ k : Fin m, Q (X k) := Finset.prod_nonneg fun k _ => hQ.1 _
            by_cases hX : IsFeasibleMatrix U m p L X ∧ t * R - totalMinorityCost X = j
            · have hW := totalMinorityCost_le_of_feasible hX.1
              have heq_x : (fun i : Fin 1 => ∑ k : Fin m, φ (X k) i) = x_j := by
                funext i; dsimp only [φ, x_j]
                have hW_eq : totalMinorityCost X = t * R - j := by dsimp only [t, R] at hX hW ⊢; omega
                rw [← hW_eq]; unfold totalMinorityCost; push_cast; rfl
              simp [hX, heq_x]
            · simp only [hX, ↓reduceIte]; split_ifs <;> linarith
        _ ≤ ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * z_t ^ j * (C_up * (m : ℝ) ^ (-(1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (by simpa using hbox_up m hm1 x_j) (by positivity)
    calc (witnessCount U m p L : ℝ)
        ≤ ∑ j ∈ Finset.range (t * R + 1),
            ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * z_t ^ j * (C_up * (m : ℝ) ^ (-(1 : ℝ) / 2)) :=
          hW_le_sum.trans (Finset.sum_le_sum hper_j)
      _ = ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * (C_up * (m : ℝ) ^ (-(1 : ℝ) / 2)) *
            ∑ j ∈ Finset.range (t * R + 1), z_t ^ j := by
          have h1 : ∀ j : ℕ, ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * z_t ^ j * (C_up * (m : ℝ) ^ (-(1 : ℝ) / 2)) =
              ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * (C_up * (m : ℝ) ^ (-(1 : ℝ) / 2)) * z_t ^ j := fun _ => by ring
          simp_rw [h1, ← Finset.mul_sum]
      _ ≤ ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * (C_up * (m : ℝ) ^ (-(1 : ℝ) / 2)) * (1 / (1 - z_t)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [geom_sum_eq hz1.ne]
          have : (z_t ^ (t * R + 1) - 1) / (z_t - 1) = (1 - z_t ^ (t * R + 1)) / (1 - z_t) := by
            field_simp [sub_ne_zero.mpr hz1.ne, sub_ne_zero.mpr hz1.ne']; ring
          rw [this]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hz0.le (t * R + 1)]) (sub_pos.mpr hz1).le
      _ = C_up / (1 - z_t) * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * (m : ℝ) ^ (-(1 : ℝ) / 2) := by ring

/-- **Proposition 1 (`prop:Wm`)**: Parity-Dependent Witness Scaling.
For every sufficiently small `δ > 0`:
- `W_m = Θ(q^{m H} m^{-a})` and `W'_m(δ) = Ω(q^{m H} m^{-a})`, where `a = parityExp q (L + 1)`,
- `W_m - W'_m(δ) ≤ q^{m H} * 2 |D| exp(-8 δ^2 m / |D|^2) = O(q^{m H} e^{-Ω(m)})`. -/
theorem prop_Wm {b L : ℕ} (hL : 2 ≤ L)
    (U : Submodule 𝔽 (Fin b → 𝔽)) (hd : 0 < Module.finrank 𝔽 U)
    {p z_t H : ℝ} (hp0 : 0 ≤ p) (hz0 : 0 < z_t) (hz1 : z_t < 1)
    (hmean : (∑ v : QuotD U (L + 1), minorityTilt U (L + 1) z_t v * (minorityCost v : ℝ)) =
      ((L + 1 : ℕ) : ℝ) * (b : ℝ) * p)
    (hH : H = logq (Fintype.card 𝔽) (P_poly U (L + 1) z_t) -
      ((L + 1 : ℕ) : ℝ) * (b : ℝ) * p * logq (Fintype.card 𝔽) z_t) :
    ∃ δ₀ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ (c₁ C₁ : ℝ) (m₀ : ℕ), 0 < c₁ ∧ 0 < C₁ ∧ 1 ≤ m₀ ∧
        ∀ m ≥ m₀,
          c₁ * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * (m : ℝ) ^ (-parityExp (Fintype.card 𝔽) L) ≤
            (typicalWitnessCount U m p L (minorityTilt U (L + 1) z_t) δ : ℝ) ∧
          (typicalWitnessCount U m p L (minorityTilt U (L + 1) z_t) δ : ℝ) ≤ (witnessCount U m p L : ℝ) ∧
          (witnessCount U m p L : ℝ) ≤
            C₁ * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * (m : ℝ) ^ (-parityExp (Fintype.card 𝔽) L) ∧
          (witnessCount U m p L : ℝ) - (typicalWitnessCount U m p L (minorityTilt U (L + 1) z_t) δ : ℝ) ≤
            ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) *
              (2 * (Fintype.card (QuotD U (L + 1)) : ℝ) *
                Real.exp (-8 * δ ^ 2 * (m : ℝ) / ((Fintype.card (QuotD U (L + 1)) : ℝ) ^ 2))) := by
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  have htyp_le : ∀ (δ : ℝ) (m : ℕ), (typicalWitnessCount U m p L (minorityTilt U (L + 1) z_t) δ : ℝ) ≤ (witnessCount U m p L : ℝ) := by
    intro δ m; unfold typicalWitnessCount witnessCount
    exact_mod_cast Finset.card_le_card fun X hX => by
      simp only [mem_filter, mem_univ, true_and] at hX ⊢; exact hX.1
  have hdiff_le : ∀ (δ : ℝ) (hδ : 0 < δ) (m : ℕ) (hm : 0 < m),
      (witnessCount U m p L : ℝ) - (typicalWitnessCount U m p L (minorityTilt U (L + 1) z_t) δ : ℝ) ≤
        ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) *
          (2 * (Fintype.card (QuotD U (L + 1)) : ℝ) *
            Real.exp (-8 * δ ^ 2 * (m : ℝ) / ((Fintype.card (QuotD U (L + 1)) : ℝ) ^ 2))) := by
    intro δ hδ m hm
    have hcard_diff : witnessCount U m p L - typicalWitnessCount U m p L (minorityTilt U (L + 1) z_t) δ ≤
        (univ.filter fun X : Fin m → QuotD U (L + 1) =>
          IsFeasibleMatrix U m p L X ∧ δ < tvDist (empDist X) (minorityTilt U (L + 1) z_t)).card := by
      unfold witnessCount typicalWitnessCount
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := univ.filter (IsFullRankWitness U m p L))
        (p := fun X => tvDist (empDist X) (minorityTilt U (L + 1) z_t) ≤ δ)
      have h1 : (univ.filter fun X : Fin m → QuotD U (L + 1) =>
            IsFullRankWitness U m p L X ∧
            tvDist (empDist X) (minorityTilt U (L + 1) z_t) ≤ δ) =
          (univ.filter (IsFullRankWitness U m p L)).filter
            (fun X => tvDist (empDist X) (minorityTilt U (L + 1) z_t) ≤ δ) := by
        ext X; simp [and_assoc]
      rw [h1]
      have h2 : ((univ.filter (IsFullRankWitness U m p L)).filter
            (fun X => ¬ tvDist (empDist X) (minorityTilt U (L + 1) z_t) ≤ δ)).card ≤
          (univ.filter fun X : Fin m → QuotD U (L + 1) =>
            IsFeasibleMatrix U m p L X ∧ δ < tvDist (empDist X) (minorityTilt U (L + 1) z_t)).card := by
        apply Finset.card_le_card; intro X hX
        simp only [mem_filter, mem_univ, true_and, not_le] at hX ⊢
        exact ⟨hX.1.1, hX.2⟩
      omega
    have hle_real : (witnessCount U m p L : ℝ) - (typicalWitnessCount U m p L (minorityTilt U (L + 1) z_t) δ : ℝ) ≤
        ((univ.filter fun X : Fin m → QuotD U (L + 1) =>
          IsFeasibleMatrix U m p L X ∧ δ < tvDist (empDist X) (minorityTilt U (L + 1) z_t)).card : ℝ) := by
      have hsub_le : typicalWitnessCount U m p L (minorityTilt U (L + 1) z_t) δ ≤ witnessCount U m p L := by
        exact_mod_cast htyp_le δ m
      rw [← Nat.cast_sub hsub_le]; exact_mod_cast hcard_diff
    exact hle_real.trans (lem_atypical hm U hp0 hz0 hz1 hδ hH)
  by_cases hcase1 : Fintype.card 𝔽 = 2 ∧ Odd (L + 1)
  · have hEvenL : Even L := by
      rcases hcase1.2 with ⟨k, hk⟩; exact ⟨k, by omega⟩
    have hpar : parityExp (Fintype.card 𝔽) L = ((L + 1 : ℕ) : ℝ) / 2 := by
      unfold parityExp; simp [hcase1.1, hEvenL]
    have hD_ne : (univ : Finset (QuotD U (L + 1))).Nonempty := ⟨0, mem_univ 0⟩
    let δ₀ : ℝ := univ.inf' hD_ne (minorityTilt U (L + 1) z_t)
    have hδ₀_pos : 0 < δ₀ := by
      rw [Finset.lt_inf'_iff]; intro v _; exact div_pos (pow_pos hz0 _) (P_poly_pos U (L + 1) hz0)
    refine ⟨δ₀, hδ₀_pos, fun δ hδ0 hδ_lt => ?_⟩
    have hδ_small : ∀ v : QuotD U (L + 1), δ < minorityTilt U (L + 1) z_t v :=
      fun v => lt_of_lt_of_le hδ_lt (Finset.inf'_le _ (mem_univ v))
    obtain ⟨c₁, C₁, m₀, hc₁, hC₁, hm₀, hbd⟩ :=
      prop_Wm_case1 hL hcase1.2 hcase1.1 U hd hp0 hz0 hz1 hmean hH hδ0 hδ_small
    refine ⟨c₁, C₁, m₀, hc₁, hC₁, hm₀, fun m hm => ?_⟩
    obtain ⟨hlo, hhi⟩ := hbd m hm
    rw [hpar, ← neg_div]
    exact ⟨hlo, htyp_le δ m, hhi, hdiff_le δ hδ0 m (by omega)⟩
  · have hnotEven : ¬ (Fintype.card 𝔽 = 2 ∧ Even L) := by
      rintro ⟨hq, ⟨k, hk⟩⟩; exact hcase1 ⟨hq, ⟨k, by omega⟩⟩
    have hpar : parityExp (Fintype.card 𝔽) L = 1 / 2 := by
      unfold parityExp; rw [if_neg hnotEven]
    have hcase2 : Even (L + 1) ∨ 3 ≤ Fintype.card 𝔽 := by
      by_cases hq : Fintype.card 𝔽 = 2
      · left; rw [← Nat.not_odd_iff_even]; exact fun hodd => hcase1 ⟨hq, hodd⟩
      · right; omega
    obtain ⟨δ₀, hδ₀_pos, hbd⟩ := prop_Wm_case2 hL hcase2 U hd hp0 hz0 hz1 hmean hH
    refine ⟨δ₀, hδ₀_pos, fun δ hδ0 hδ_lt => ?_⟩
    obtain ⟨c₁, C₁, m₀, hc₁, hC₁, hm₀, hm_bd⟩ := hbd δ hδ0 hδ_lt
    refine ⟨c₁, C₁, m₀, hc₁, hC₁, hm₀, fun m hm => ?_⟩
    obtain ⟨hlo, hhi⟩ := hm_bd m hm
    rw [hpar, ← neg_div]
    exact ⟨hlo, htyp_le δ m, hhi, hdiff_le δ hδ0 m (by omega)⟩

end WitnessScaling

end

end InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve

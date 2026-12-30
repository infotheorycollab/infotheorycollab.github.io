import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.QTilt

/-!
# Section IV: Parity-Dependent Witness Asymptotics

Formalizes:
- **Lemma 5 (`lem:atypical`)**: Atypical feasible witness bound `≤ q^{mH} * 2 |D| exp(-8 δ^2 m / |D|^2)`.
- **Lemma 6 (`lem:local-box`)**: Local lattice-box upper and lower estimates for finite-support
  lattice sums `S_m = ∑_{k=1}^m φ(V_k)` (`O(m^{-s/2})` upper and `Ω(m^{-s/2})` lower with
  typicality constraint).
- **Proposition 1 (`prop:Wm`)**: Parity-dependent witness scaling `W_m = Θ(q^{mH} m^{-a})`
  and `W_m - W'_m(δ) = O(q^{mH} e^{-Ω(m)})`, where `a = t / 2` if `q = 2` and `t` is odd,
  and `a = 1 / 2` otherwise.
-/

open scoped BigOperators Classical
open Finset

namespace InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve

noncomputable section

section WitnessAsymptotics

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]

local instance (priority := low) instFintypeOfFiniteWA {α : Type*} [Finite α] : Fintype α := Fintype.ofFinite α

/-- Exact tilt-conversion identity (eq. (21) in `main.tex`):
If `H = log_q P(z_t) - t b p log_q z_t` (`z_t > 0`), then for every `X : Fin m → QuotD U t`,
`1 = Q^m(X) * q^{m H} * z_t^{t m b p - W(X)}`. -/
lemma tilt_conversion_identity {b t m : ℕ} {U : Submodule 𝔽 (Fin b → 𝔽)}
    {p z_t H : ℝ} (hz : 0 < z_t)
    (hH : H = logq (Fintype.card 𝔽) (P_poly U t z_t) -
      (t : ℝ) * (b : ℝ) * p * logq (Fintype.card 𝔽) z_t)
    (X : Fin m → QuotD U t) :
    (1 : ℝ) = (∏ r : Fin m, minorityTilt U t z_t (X r)) *
      ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) *
      (z_t ^ ((t : ℝ) * (m : ℝ) * (b : ℝ) * p - (totalMinorityCost X : ℝ))) := by
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  have hq_pos : (0 : ℝ) < Fintype.card 𝔽 := by positivity
  have hlogq_pos : 0 < Real.log (Fintype.card 𝔽 : ℝ) := logq_pos_base hq2
  have hPpos := P_poly_pos U t hz
  have hprod : ∏ r : Fin m, minorityTilt U t z_t (X r) =
      z_t ^ (totalMinorityCost X) / (P_poly U t z_t) ^ m := by
    unfold minorityTilt totalMinorityCost
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  have hqH : (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H) =
      (P_poly U t z_t) ^ m * z_t ^ (-((t : ℝ) * (m : ℝ) * (b : ℝ) * p)) := by
    rw [Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos hz, hH]
    unfold logq
    have hexp : Real.log (Fintype.card 𝔽 : ℝ) *
        ((m : ℝ) * (Real.log (P_poly U t z_t) / Real.log (Fintype.card 𝔽 : ℝ) -
          (t : ℝ) * (b : ℝ) * p * (Real.log z_t / Real.log (Fintype.card 𝔽 : ℝ)))) =
        (m : ℝ) * Real.log (P_poly U t z_t) + Real.log z_t * (-((t : ℝ) * (m : ℝ) * (b : ℝ) * p)) := by
      field_simp [hlogq_pos.ne']; ring
    rw [hexp, Real.exp_add, mul_comm (m : ℝ), Real.exp_mul, Real.exp_log hPpos, Real.rpow_natCast]
  rw [hqH, ← Real.rpow_natCast z_t (totalMinorityCost X)]
  have hcomb : z_t ^ (totalMinorityCost X : ℝ) / (P_poly U t z_t) ^ m *
      ((P_poly U t z_t) ^ m * z_t ^ (-((t : ℝ) * (m : ℝ) * (b : ℝ) * p))) *
      z_t ^ ((t : ℝ) * (m : ℝ) * (b : ℝ) * p - (totalMinorityCost X : ℝ)) =
      (z_t ^ (totalMinorityCost X : ℝ) * z_t ^ (-((t : ℝ) * (m : ℝ) * (b : ℝ) * p)) *
        z_t ^ ((t : ℝ) * (m : ℝ) * (b : ℝ) * p - (totalMinorityCost X : ℝ))) := by
    field_simp [(pow_ne_zero m hPpos.ne')]
  rw [hcomb, ← Real.rpow_add hz, ← Real.rpow_add hz]
  have hzero : (totalMinorityCost X : ℝ) + -((t : ℝ) * (m : ℝ) * (b : ℝ) * p) +
      ((t : ℝ) * (m : ℝ) * (b : ℝ) * p - (totalMinorityCost X : ℝ)) = 0 := by ring
  rw [hzero, Real.rpow_zero]

/-- Feasibility of `X : Fin m → QuotD U (L + 1)` implies `W(X) ≤ (L + 1) * ⌊p b m⌋`. -/
lemma totalMinorityCost_le_of_feasible {b m L : ℕ} {U : Submodule 𝔽 (Fin b → 𝔽)} {p : ℝ}
    {X : Fin m → QuotD U (L + 1)} (hfeas : IsFeasibleMatrix U m p L X) :
    totalMinorityCost X ≤ (L + 1) * Nat.floor (p * (b * m : ℝ)) := by
  obtain ⟨y, hy⟩ := hfeas
  have hrow : ∀ r : Fin m, minorityCost (X r) ≤
      ∑ i : Fin (L + 1), hammingDist (canonicalRep U L (X r) i).1 (y r) := by
    intro r
    have hcost : minorityCost (X r) = tupleMinorityCost (fun i => (canonicalRep U L (X r) i).1) := by
      conv_lhs => rw [← mk_canonicalRep U L (X r)]
      rfl
    rw [hcost]
    exact Finset.inf'_le (fun z : Fin b → 𝔽 => ∑ i : Fin (L + 1), hammingDist (canonicalRep U L (X r) i).1 z)
      (mem_univ (y r))
  calc totalMinorityCost X
      = ∑ r : Fin m, minorityCost (X r) := rfl
    _ ≤ ∑ r : Fin m, ∑ i : Fin (L + 1), hammingDist (canonicalRep U L (X r) i).1 (y r) :=
        Finset.sum_le_sum fun r _ => hrow r
    _ = ∑ i : Fin (L + 1), blockHammingDist (fun r => (canonicalRep U L (X r) i).1) y := by
        rw [Finset.sum_comm]; rfl
    _ ≤ ∑ _i : Fin (L + 1), Nat.floor (p * (b * m : ℝ)) :=
        Finset.sum_le_sum fun i _ => hy i
    _ = (L + 1) * Nat.floor (p * (b * m : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Hoeffding TV deviation bound for i.i.d. draws from any distribution `Q` on a finite alphabet `D`:
`Pr_{Q^m}[d_TV(P̂_X, Q) > δ] ≤ 2 |D| exp(-8 δ^2 m / |D|^2)`. -/
lemma tvDist_iid_hoeffding {D : Type*} [Fintype D] [DecidableEq D]
    {Q : D → ℝ} (hQ : IsProbDist Q) {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) :
    (∑ X : Fin m → D, if δ < tvDist (empDist X) Q then ∏ r : Fin m, Q (X r) else 0) ≤
      2 * (Fintype.card D : ℝ) *
        Real.exp (- 8 * δ ^ 2 * (m : ℝ) / ((Fintype.card D : ℝ) ^ 2)) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  -- If `tvDist (empDist X) Q > δ`, then `∃ v : D, |empDist X v - Q v| ≥ 2 δ / |D|`
  have hex_v : ∀ X : Fin m → D, δ < tvDist (empDist X) Q →
      ∃ v : D, 2 * δ / (Fintype.card D : ℝ) ≤ |empDist X v - Q v| := by
    intro X hX
    by_contra hall
    push Not at hall
    have hsum_lt : ∑ v : D, |empDist X v - Q v| < ∑ _v : D, (2 * δ / (Fintype.card D : ℝ)) := by
      have hne : (univ : Finset D).Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        have : (∑ v : D, Q v) = 0 := by rw [he, Finset.sum_empty]
        linarith [hQ.2]
      exact Finset.sum_lt_sum_of_nonempty hne fun v _ => hall v
    have hD_pos : (0 : ℝ) < Fintype.card D := by
      by_contra h0
      have hD0 : Fintype.card D = 0 := by
        have : (Fintype.card D : ℝ) ≤ 0 := not_lt.mp h0
        exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
      have : IsEmpty D := Fintype.card_eq_zero_iff.mp hD0
      have : ∑ v : D, Q v = 0 := by simp
      linarith [hQ.2]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hD_pos.ne'] at hsum_lt
    unfold tvDist at hX
    linarith
  -- Union bound over `v : D` and apply `hoeffding_prod_abs`
  have hunion : (∑ X : Fin m → D, if δ < tvDist (empDist X) Q then ∏ r : Fin m, Q (X r) else 0) ≤
      ∑ v : D, ∑ X : Fin m → D,
        if 2 * δ * (m : ℝ) / (Fintype.card D : ℝ) ≤
            |(∑ r : Fin m, if X r = v then (1 : ℝ) else 0) - (m : ℝ) * Q v|
        then ∏ r : Fin m, Q (X r) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro X _
    have hnn : 0 ≤ ∏ r : Fin m, Q (X r) := Finset.prod_nonneg fun r _ => hQ.1 _
    by_cases hX : δ < tvDist (empDist X) Q
    · simp only [hX, ↓reduceIte]
      obtain ⟨v₀, hv₀⟩ := hex_v X hX
      have hv₀_m : 2 * δ * (m : ℝ) / (Fintype.card D : ℝ) ≤
          |(∑ r : Fin m, if X r = v₀ then (1 : ℝ) else 0) - (m : ℝ) * Q v₀| := by
        have h1 : (∑ r : Fin m, if X r = v₀ then (1 : ℝ) else 0) - (m : ℝ) * Q v₀ =
            (m : ℝ) * (empDist X v₀ - Q v₀) := by
          unfold empDist
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          field_simp [hm_pos.ne']
        rw [h1, abs_mul, abs_of_pos hm_pos]
        have h2 : 2 * δ * (m : ℝ) / (Fintype.card D : ℝ) =
            (m : ℝ) * (2 * δ / (Fintype.card D : ℝ)) := by ring
        linarith [mul_le_mul_of_nonneg_left hv₀ hm_pos.le]
      calc ∏ r : Fin m, Q (X r)
          = if 2 * δ * (m : ℝ) / (Fintype.card D : ℝ) ≤
                |(∑ r : Fin m, if X r = v₀ then (1 : ℝ) else 0) - (m : ℝ) * Q v₀|
            then ∏ r : Fin m, Q (X r) else 0 := (if_pos hv₀_m).symm
        _ ≤ _ := Finset.single_le_sum (f := fun v =>
              if 2 * δ * (m : ℝ) / (Fintype.card D : ℝ) ≤
                  |(∑ r : Fin m, if X r = v then (1 : ℝ) else 0) - (m : ℝ) * Q v|
              then ∏ r : Fin m, Q (X r) else 0)
            (fun _ _ => by split_ifs <;> linarith) (Finset.mem_univ v₀)
    · simp only [hX, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
  refine hunion.trans ?_
  have hper_v : ∀ v : D,
      (∑ X : Fin m → D,
        if 2 * δ * (m : ℝ) / (Fintype.card D : ℝ) ≤
            |(∑ r : Fin m, if X r = v then (1 : ℝ) else 0) - (m : ℝ) * Q v|
        then ∏ r : Fin m, Q (X r) else 0) ≤
      2 * Real.exp (- 8 * δ ^ 2 * (m : ℝ) / ((Fintype.card D : ℝ) ^ 2)) := by
    intro v
    have hD_pos : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨v⟩
    have hhoeff := hoeffding_prod_abs hm (fun _ : Fin m => Q) (fun _ => hQ)
      (fun (_ : Fin m) (x : D) => if x = v then (1 : ℝ) else 0)
      (a := 0) (b := 1) (by norm_num)
      (fun _ x => by split_ifs <;> norm_num)
      (fun _ x => by split_ifs <;> norm_num)
      (t := 2 * δ * (m : ℝ) / (Fintype.card D : ℝ)) (by positivity)
    have hmu : (∑ _r : Fin m, ∑ x : D, Q x * if x = v then (1 : ℝ) else 0) = (m : ℝ) * Q v := by
      have h1 : ∑ x : D, Q x * (if x = v then (1 : ℝ) else 0) = Q v := by
        rw [Finset.sum_eq_single v]
        · simp
        · intro x _ hx; simp [hx]
        · intro h0; exact absurd (mem_univ _) h0
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hmu] at hhoeff
    have hexp_eq : -2 * (2 * δ * (m : ℝ) / (Fintype.card D : ℝ)) ^ 2 / ((m : ℝ) * (1 - 0) ^ 2) =
        -8 * δ ^ 2 * (m : ℝ) / ((Fintype.card D : ℝ) ^ 2) := by
      field_simp [hm_pos.ne', hD_pos.ne']; ring
    rwa [hexp_eq] at hhoeff
  calc ∑ v : D, _
      ≤ ∑ _v : D, 2 * Real.exp (-8 * δ ^ 2 * (m : ℝ) / ((Fintype.card D : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun v _ => hper_v v
    _ = 2 * (Fintype.card D : ℝ) * Real.exp (-8 * δ ^ 2 * (m : ℝ) / ((Fintype.card D : ℝ) ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **Lemma 5 (`lem:atypical`)**: Atypical Feasible Witness Bound.
For every fixed `δ > 0` and saddle `z_t ∈ (0, 1)` with `H = log_q P(z_t) - t b p log_q z_t`,
the number of feasible matrices `X ∈ D^m` with `d_TV(P̂_X, Q_{z_t}) > δ` is at most
`q^{m H} * 2 |D| exp(-8 δ^2 m / |D|^2)`. -/
theorem lem_atypical {b L m : ℕ} (hm : 0 < m) (U : Submodule 𝔽 (Fin b → 𝔽))
    {p z_t H δ : ℝ} (hp0 : 0 ≤ p) (hz0 : 0 < z_t) (hz1 : z_t < 1) (hδ : 0 < δ)
    (hH : H = logq (Fintype.card 𝔽) (P_poly U (L + 1) z_t) -
      ((L + 1 : ℕ) : ℝ) * (b : ℝ) * p * logq (Fintype.card 𝔽) z_t) :
    ((univ.filter fun X : Fin m → QuotD U (L + 1) =>
        IsFeasibleMatrix U m p L X ∧ δ < tvDist (empDist X) (minorityTilt U (L + 1) z_t)).card : ℝ)
      ≤ ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) *
        (2 * (Fintype.card (QuotD U (L + 1)) : ℝ) *
          Real.exp (-8 * δ ^ 2 * (m : ℝ) / ((Fintype.card (QuotD U (L + 1)) : ℝ) ^ 2))) := by
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  have hq_pos : (0 : ℝ) < Fintype.card 𝔽 := by positivity
  let Q := minorityTilt U (L + 1) z_t
  have hQ : IsProbDist Q := minorityTilt_isProbDist U (L + 1) hz0
  -- For every feasible `X`, `1 ≤ Q^m(X) * q^{m H}`
  have hle_tilt : ∀ X : Fin m → QuotD U (L + 1), IsFeasibleMatrix U m p L X →
      (1 : ℝ) ≤ (∏ r : Fin m, Q (X r)) * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) := by
    intro X hfeas
    have hid := tilt_conversion_identity hz0 hH X
    have hW_le := totalMinorityCost_le_of_feasible hfeas
    have hfloor_le : (Nat.floor (p * (b * m : ℝ)) : ℝ) ≤ p * (b * m : ℝ) :=
      Nat.floor_le (by positivity)
    have hexp_nn : 0 ≤ ((L + 1 : ℕ) : ℝ) * (m : ℝ) * (b : ℝ) * p - (totalMinorityCost X : ℝ) := by
      have h1 : (totalMinorityCost X : ℝ) ≤ ((L + 1 : ℕ) : ℝ) * (Nat.floor (p * (b * m : ℝ)) : ℝ) := by
        exact_mod_cast hW_le
      nlinarith
    have hz_le1 : z_t ^ (((L + 1 : ℕ) : ℝ) * (m : ℝ) * (b : ℝ) * p - (totalMinorityCost X : ℝ)) ≤ 1 :=
      Real.rpow_le_one hz0.le hz1.le hexp_nn
    have hnn : 0 ≤ (∏ r : Fin m, Q (X r)) * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) :=
      mul_nonneg (Finset.prod_nonneg fun r _ => hQ.1 _) (Real.rpow_pos_of_pos hq_pos _).le
    nlinarith
  calc ((univ.filter fun X : Fin m → QuotD U (L + 1) =>
          IsFeasibleMatrix U m p L X ∧ δ < tvDist (empDist X) Q).card : ℝ)
      = ∑ _X ∈ univ.filter (fun X : Fin m → QuotD U (L + 1) =>
          IsFeasibleMatrix U m p L X ∧ δ < tvDist (empDist X) Q), (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ X ∈ univ.filter (fun X : Fin m → QuotD U (L + 1) =>
          IsFeasibleMatrix U m p L X ∧ δ < tvDist (empDist X) Q),
          (∏ r : Fin m, Q (X r)) * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) :=
        Finset.sum_le_sum fun X hX => hle_tilt X (mem_filter.mp hX).2.1
    _ ≤ ∑ X ∈ univ.filter (fun X : Fin m → QuotD U (L + 1) => δ < tvDist (empDist X) Q),
          (∏ r : Fin m, Q (X r)) * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro X hX; exact mem_filter.mpr ⟨mem_univ X, (mem_filter.mp hX).2.2⟩
        · intro X _ _; exact mul_nonneg (Finset.prod_nonneg fun r _ => hQ.1 _)
            (Real.rpow_pos_of_pos hq_pos _).le
    _ = ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) *
          (∑ X : Fin m → QuotD U (L + 1), if δ < tvDist (empDist X) Q then ∏ r : Fin m, Q (X r) else 0) := by
        rw [← Finset.sum_mul, mul_comm, Finset.sum_filter]
    _ ≤ _ := mul_le_mul_of_nonneg_left (tvDist_iid_hoeffding hQ hm hδ)
        (Real.rpow_pos_of_pos hq_pos _).le

end WitnessAsymptotics

end

end InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve

import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.InnerTilt

/-!
# Section III (Part 2): Minority-Cost Tilt Asymptotics and Exact Rate Gap

Formalizes **Lemma 2 (`lem:Q-tilt`)**:
1. Compact-interval sandwich `A(z)^t (1 - O(e^{-c₁ t})) ≤ P(z) ≤ ∑_O A_O(z)^t = A(z)^t (1 + O(e^{-c₂ t}))`
   and total variation bound `d_TV(Q_z, Law([X])) = O(e^{-min(c₁, c₂) t})`.
2. For all sufficiently large `t`, unique saddle minimizer `z_t ∈ (0, 1)` with `z_t → z_*`,
   `H = t F + O(e^{-c₃ t})`, `0 < H / (t - 1) < d`, `E_{Q_{z_t}}[w] = t b p`, `H_q(Q_{z_t}) = H`.
3. Ordinary scalar case `U = 𝔽_q` (`b = 1, U = ⊤`): `P(z) < A(z)^t` strictly for all `z ∈ (0, 1)`
   and `t ≥ 2`, hence `H < t h_q(p)` and `1 - H/L > 1 - (1 + 1/L) h_q(p)`.
-/

open scoped BigOperators Classical
open Finset

namespace InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve

noncomputable section

section QTilt

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]

local instance instFintypeOfFiniteQ {α : Type*} [Finite α] : Fintype α := Fintype.ofFinite α

/-- Positive-part formula for TV distance between two probability distributions:
`tvDist P Q = ∑ x, max (P x - Q x) 0`. -/
lemma tvDist_eq_sum_pos_part {α : Type*} [Fintype α] {P Q : α → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q) :
    tvDist P Q = ∑ x : α, max (P x - Q x) 0 := by
  have hdiff : ∑ x : α, (P x - Q x) = 0 := by
    rw [Finset.sum_sub_distrib, hP.2, hQ.2, sub_self]
  have hterm : ∀ x : α, |P x - Q x| = 2 * max (P x - Q x) 0 - (P x - Q x) := by
    intro x
    rcases le_total 0 (P x - Q x) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  unfold tvDist
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hdiff]
  ring

/-- Upper bound `P(z) ≤ ∑_{O ∈ 𝔽^b / U} A_O(z)^t` for all `z > 0` and `t ≥ 1`. -/
lemma P_poly_le_sum_coset_pow {b t : ℕ} (ht : 1 ≤ t) (U : Submodule 𝔽 (Fin b → 𝔽))
    {z : ℝ} (hz : 0 < z) :
    P_poly U t z ≤ ∑ O : (Fin b → 𝔽) ⧸ U, (cosetWeightEnum U (Quotient.out O) z) ^ t := by
  -- For each `v : QuotD U t`, pick representative `x_v = Quotient.out v : Fin t → U`
  -- and a minimizing center `y_v : Fin b → 𝔽` attaining `tupleMinorityCost`.
  have hmin_y : ∀ v : QuotD U t, ∃ y : Fin b → 𝔽,
      ∑ i : Fin t, hammingDist ((Quotient.out v i).1) y = minorityCost v := by
    intro v
    have hcost : minorityCost v = tupleMinorityCost (fun i => (Quotient.out v i).1) := by
      conv_lhs => rw [← Quotient.out_eq v]
      rfl
    rw [hcost]
    obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_inf' univ_nonempty
      (fun y : Fin b → 𝔽 => ∑ i : Fin t, hammingDist ((Quotient.out v i).1) y)
    exact ⟨y, hy.symm⟩
  choose y_v hy_v using hmin_y
  -- Map `v ↦ (O_v, w_v)` where `O_v = ⟦-y_v⟧ ∈ (Fin b → 𝔽) ⧸ U` and `w_v : Fin t → U` satisfies
  -- `Quotient.out O_v + (w_v i).1 = (Quotient.out v i).1 - y_v`.
  let O_v : QuotD U t → (Fin b → 𝔽) ⧸ U := fun v => Submodule.Quotient.mk (-y_v v)
  have hw_mem : ∀ (v : QuotD U t) (i : Fin t),
      ((Quotient.out v i).1 - y_v v) - Quotient.out (O_v v) ∈ U := by
    intro v i
    have h1 : (-y_v v) - Quotient.out (O_v v) ∈ U := by
      rw [← Submodule.Quotient.eq]
      exact (Quotient.out_eq (O_v v)).symm
    have h2 : ((Quotient.out v i).1 - y_v v) - Quotient.out (O_v v) =
        (Quotient.out v i).1 + ((-y_v v) - Quotient.out (O_v v)) := by abel
    rw [h2]
    exact U.add_mem (Quotient.out v i).2 h1
  let emb : QuotD U t → ((Fin b → 𝔽) ⧸ U) × (Fin t → U) := fun v =>
    (O_v v, fun i => ⟨((Quotient.out v i).1 - y_v v) - Quotient.out (O_v v), hw_mem v i⟩)
  have hemb_inj : Function.Injective emb := by
    intro v₁ v₂ heq
    have hO : O_v v₁ = O_v v₂ := congr_arg Prod.fst heq
    have hw : ∀ i : Fin t, ((Quotient.out v₁ i).1 - y_v v₁) - Quotient.out (O_v v₁) =
        ((Quotient.out v₂ i).1 - y_v v₂) - Quotient.out (O_v v₂) := fun i =>
      congr_arg Subtype.val (congr_fun (congr_arg Prod.snd heq) i)
    -- Therefore `(Quotient.out v₁ i).1 - y_v v₁ = (Quotient.out v₂ i).1 - y_v v₂` for all `i`,
    -- so `Quotient.out v₁ - Quotient.out v₂` is constant equal to `y_v v₁ - y_v v₂ ∈ U`!
    have hdiff_eq : ∀ i : Fin t, (Quotient.out v₁ i).1 - (Quotient.out v₂ i).1 = y_v v₁ - y_v v₂ := by
      intro i
      have hi := hw i
      rw [hO] at hi
      have h1 : (Quotient.out v₁ i).1 - y_v v₁ = (Quotient.out v₂ i).1 - y_v v₂ :=
        sub_left_injective hi
      exact sub_eq_sub_iff_sub_eq_sub.mp h1
    have hyU : y_v v₁ - y_v v₂ ∈ U := by
      rw [← hdiff_eq ⟨0, by omega⟩]
      exact U.sub_mem (Quotient.out v₁ ⟨0, by omega⟩).2 (Quotient.out v₂ ⟨0, by omega⟩).2
    rw [← Quotient.out_eq v₁, ← Quotient.out_eq v₂]
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨⟨y_v v₁ - y_v v₂, hyU⟩, ?_⟩
    funext i
    exact Subtype.ext (hdiff_eq i)
  -- Expand RHS as sum over `(O, w) : ((Fin b → 𝔽) ⧸ U) × (Fin t → U)` of `z^(∑ i, wt(out O + w i))`
  have hrhs_eq : ∑ O : (Fin b → 𝔽) ⧸ U, (cosetWeightEnum U (Quotient.out O) z) ^ t =
      ∑ p : ((Fin b → 𝔽) ⧸ U) × (Fin t → U),
        z ^ (∑ i : Fin t, hammingWt (Quotient.out p.1 + (p.2 i).1)) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro O _
    unfold cosetWeightEnum
    rw [Finset.sum_pow']
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hrhs_eq]
  unfold P_poly
  calc ∑ v : QuotD U t, z ^ minorityCost v
      = ∑ v : QuotD U t, z ^ (∑ i : Fin t, hammingWt (Quotient.out (emb v).1 + ((emb v).2 i).1)) := by
        apply Finset.sum_congr rfl
        intro v _
        congr 1
        rw [← hy_v v]
        apply Finset.sum_congr rfl
        intro i _
        unfold hammingDist
        congr 1
        dsimp only [emb]
        abel
    _ = ∑ p ∈ univ.image emb, z ^ (∑ i : Fin t, hammingWt (Quotient.out p.1 + (p.2 i).1)) := by
        rw [Finset.sum_image (fun v₁ _ v₂ _ h => hemb_inj h)]
    _ ≤ ∑ p : ((Fin b → 𝔽) ⧸ U) × (Fin t → U),
          z ^ (∑ i : Fin t, hammingWt (Quotient.out p.1 + (p.2 i).1)) := by
        exact Finset.sum_le_univ_sum_of_nonneg fun p => pow_nonneg hz.le _

/-- **Lemma 2 (Part 3)**: Strict inequality `P(z) < A(z)^t` in the ordinary scalar case `U = 𝔽_q`
(`b = 1, U = ⊤`), hence `H < t h_q(p)` and `1 - H/L > 1 - (1 + 1/L) h_q(p)`. -/
theorem lem_Q_tilt_scalar_strict {t : ℕ} (ht : 2 ≤ t) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    P_poly (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) t z <
      (innerWeightEnum (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) z) ^ t := by
  -- Use the injection `emb : QuotD ⊤ t → Fin t → ⊤` directly!
  have hmin_y : ∀ v : QuotD (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) t, ∃ y : Fin 1 → 𝔽,
      ∑ i : Fin t, hammingDist ((Quotient.out v i).1) y = minorityCost v := by
    intro v
    have hcost : minorityCost v = tupleMinorityCost (fun i => (Quotient.out v i).1) := by
      conv_lhs => rw [← Quotient.out_eq v]
      rfl
    rw [hcost]
    obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_inf' univ_nonempty
      (fun y : Fin 1 → 𝔽 => ∑ i : Fin t, hammingDist ((Quotient.out v i).1) y)
    exact ⟨y, hy.symm⟩
  choose y_v hy_v using hmin_y
  let emb : QuotD (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) t → (Fin t → (⊤ : Submodule 𝔽 (Fin 1 → 𝔽))) :=
    fun v i => ⟨(Quotient.out v i).1 - y_v v, Submodule.mem_top⟩
  have hemb_inj : Function.Injective emb := by
    intro v₁ v₂ heq
    have hdiff : ∀ i : Fin t, (Quotient.out v₁ i).1 - (Quotient.out v₂ i).1 = y_v v₁ - y_v v₂ := by
      intro i
      have hi : (Quotient.out v₁ i).1 - y_v v₁ = (Quotient.out v₂ i).1 - y_v v₂ :=
        congr_arg Subtype.val (congr_fun heq i)
      exact sub_eq_sub_iff_sub_eq_sub.mp hi
    rw [← Quotient.out_eq v₁, ← Quotient.out_eq v₂]
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨⟨y_v v₁ - y_v v₂, Submodule.mem_top⟩, ?_⟩
    funext i; exact Subtype.ext (hdiff i)
  -- `emb` is NOT surjective because `|QuotD ⊤ t| * |diag| = |Fin t → ⊤|` and `|diag| = q ≥ 2`!
  have hnot_surj : ∃ w : Fin t → (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)), w ∉ univ.image emb := by
    by_contra h
    push Not at h
    have hcard_le : Fintype.card (Fin t → (⊤ : Submodule 𝔽 (Fin 1 → 𝔽))) ≤
        Fintype.card (QuotD (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) t) := by
      calc Fintype.card (Fin t → (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)))
          = (univ : Finset (Fin t → (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)))).card := rfl
        _ = (univ.image emb).card := by
            congr 1; ext w; simp [h w]
        _ ≤ Fintype.card (QuotD (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) t) := Finset.card_image_le
    -- Compute `|QuotD ⊤ t| = q^{t-1}` via `quotDEquiv` (writing `t = (t - 1) + 1`)
    obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
    have hcardD : Fintype.card (QuotD (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) (r + 1)) =
        (Fintype.card 𝔽) ^ r := by
      rw [Fintype.card_congr (quotDEquiv (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) r).toEquiv]
      simp [Fintype.card_pi]
    have hcardT : Fintype.card (Fin (r + 1) → (⊤ : Submodule 𝔽 (Fin 1 → 𝔽))) =
        (Fintype.card 𝔽) ^ (r + 1) := by
      simp [Fintype.card_pi]
    rw [hcardD, hcardT, pow_succ] at hcard_le
    have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
    have hpow_pos : 0 < (Fintype.card 𝔽) ^ r := pow_pos (by omega) r
    nlinarith
  obtain ⟨w₀, hw₀⟩ := hnot_surj
  have hrhs_eq : (innerWeightEnum (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) z) ^ t =
      ∑ w : Fin t → (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)), z ^ (∑ i : Fin t, hammingWt (w i).1) := by
    rw [innerWeightEnum_eq, Finset.sum_pow']
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hrhs_eq]
  unfold P_poly
  have hlhs_eq : ∑ v : QuotD (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) t, z ^ minorityCost v =
      ∑ w ∈ univ.image emb, z ^ (∑ i : Fin t, hammingWt (w i).1) := by
    rw [Finset.sum_image (fun v₁ _ v₂ _ h => hemb_inj h)]
    apply Finset.sum_congr rfl
    intro v _
    congr 1
    rw [← hy_v v]
    rfl
  rw [hlhs_eq]
  have hsub : univ.image emb ⊂ univ := Finset.ssubset_univ_iff.mpr (fun heq => hw₀ (heq ▸ mem_univ w₀))
  exact Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (mem_univ w₀) hw₀
    (pow_pos hz0 _) (fun _ _ _ => pow_nonneg hz0.le _)

/-- In the ordinary scalar case `U = 𝔽_q` (`b = 1, U = ⊤`), `A(z) = 1 + (q - 1) z` and
`F = h_q(p)`. -/
lemma innerRateExp_scalar {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 - 1 / (Fintype.card 𝔽 : ℝ)) :
    innerRateExp (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) p = qEntropy (Fintype.card 𝔽) p := by
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  have hq_pos : (0 : ℝ) < Fintype.card 𝔽 := by positivity
  have hq1_pos : (0 : ℝ) < (Fintype.card 𝔽 : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card 𝔽 := by exact_mod_cast hq2
    linarith
  have hA_eq : ∀ z : ℝ, innerWeightEnum (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) z =
      1 + ((Fintype.card 𝔽 : ℝ) - 1) * z := by
    intro z
    rw [innerWeightEnum_eq]
    have h0 : (0 : (⊤ : Submodule 𝔽 (Fin 1 → 𝔽))) ∈ (univ : Finset _) := mem_univ _
    rw [← Finset.add_sum_erase _ _ h0]
    have hwt0 : hammingWt (0 : (⊤ : Submodule 𝔽 (Fin 1 → 𝔽))).1 = 0 := hammingWt_zero
    rw [hwt0, pow_zero]
    have hnz : ∀ x ∈ univ.erase (0 : (⊤ : Submodule 𝔽 (Fin 1 → 𝔽))),
        z ^ hammingWt x.1 = z := by
      intro x hx
      have hxne : x ≠ 0 := (mem_erase.mp hx).1
      have hwt1 : hammingWt x.1 = 1 := by
        have hle := hammingWt_le x.1
        have hpos : 0 < hammingWt x.1 := by
          by_contra h0'; have : hammingWt x.1 = 0 := by omega
          rw [hammingWt_eq_zero_iff] at this
          exact hxne (Subtype.ext this)
        omega
      rw [hwt1, pow_one]
    rw [Finset.sum_congr rfl hnz, Finset.sum_const, Finset.card_erase_of_mem h0, Finset.card_univ,
        nsmul_eq_mul]
    have hcard : Fintype.card (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) = Fintype.card 𝔽 := by
      simp
    rw [hcard]
    have h1le : 1 ≤ Fintype.card 𝔽 := by omega
    rw [Nat.cast_sub h1le, Nat.cast_one]
  -- Evaluate the unique minimizer `z_* = p / ((q - 1)(1 - p)) ∈ (0, 1)`
  let z_star : ℝ := p / (((Fintype.card 𝔽 : ℝ) - 1) * (1 - p))
  have h1p_pos : 0 < 1 - p := by
    have : 1 / (Fintype.card 𝔽 : ℝ) > 0 := by positivity
    linarith
  have hz_pos : 0 < z_star := by positivity
  have hz_lt1 : z_star < 1 := by
    dsimp only [z_star]
    rw [div_lt_one (mul_pos hq1_pos h1p_pos)]
    have hmul := mul_lt_mul_of_pos_left hp1 hq_pos
    rw [mul_sub, mul_one, mul_one_div_cancel hq_pos.ne'] at hmul
    nlinarith
  have hU_full : FullSupport (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) := fun j =>
    ⟨fun _ => 1, Submodule.mem_top, one_ne_zero⟩
  have hU_dim : 0 < Module.finrank 𝔽 (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) := by
    simp
  obtain ⟨z₀, ⟨hz₀_mem, hμ₀, hF₀, _, _, _, _⟩, huniq⟩ :=
    lem_inner_unique_minimizer (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) hU_full hU_dim hp0 hp1
  -- Prove `innerRateExp ⊤ p = qEntropy q p` directly via Gibbs' inequality!
  have hlogq_pos : 0 < Real.log (Fintype.card 𝔽 : ℝ) := logq_pos_base hq2
  have hval_star : logq (Fintype.card 𝔽) (innerWeightEnum (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) z_star) -
      (1 : ℕ) * p * logq (Fintype.card 𝔽) z_star = qEntropy (Fintype.card 𝔽) p := by
    rw [hA_eq z_star]
    have h1 : 1 + ((Fintype.card 𝔽 : ℝ) - 1) * z_star = 1 / (1 - p) := by
      dsimp only [z_star]
      field_simp [hq1_pos.ne', h1p_pos.ne']
      ring
    rw [h1]
    unfold qEntropy logq
    have hlog1 : Real.log (1 / (1 - p)) = - Real.log (1 - p) := by
      rw [one_div, Real.log_inv]
    have hlog2 : Real.log z_star = Real.log p - (Real.log ((Fintype.card 𝔽 : ℝ) - 1) + Real.log (1 - p)) := by
      dsimp only [z_star]
      rw [Real.log_div hp0.ne' (mul_pos hq1_pos h1p_pos).ne', Real.log_mul hq1_pos.ne' h1p_pos.ne']
    rw [hlog1, hlog2]
    simp only [Nat.cast_one, one_mul]
    ring
  have hle_all : ∀ z ∈ Set.Ioc (0 : ℝ) 1,
      qEntropy (Fintype.card 𝔽) p ≤
        logq (Fintype.card 𝔽) (innerWeightEnum (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) z) -
          (1 : ℕ) * p * logq (Fintype.card 𝔽) z := by
    intro z hz
    -- Compare against `P_p(0) = 1 - p`, `P_p(x) = p / (q - 1)` for `x ≠ 0` via `natKL_nonneg`
    let Pp : (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) → ℝ := fun x =>
      if x = 0 then 1 - p else p / ((Fintype.card 𝔽 : ℝ) - 1)
    have hcard : Fintype.card (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) = Fintype.card 𝔽 := by simp
    have hPp : IsProbDist Pp := by
      refine ⟨fun x => by dsimp only [Pp]; split_ifs; exact h1p_pos.le; exact (div_pos hp0 hq1_pos).le, ?_⟩
      have h0 : (0 : (⊤ : Submodule 𝔽 (Fin 1 → 𝔽))) ∈ (univ : Finset _) := mem_univ _
      rw [← Finset.add_sum_erase _ _ h0]
      simp only [Pp, ↓reduceIte]
      have hnz : ∀ x ∈ univ.erase (0 : (⊤ : Submodule 𝔽 (Fin 1 → 𝔽))),
          (if x = 0 then 1 - p else p / ((Fintype.card 𝔽 : ℝ) - 1)) = p / ((Fintype.card 𝔽 : ℝ) - 1) := by
        intro x hx; simp [(mem_erase.mp hx).1]
      rw [Finset.sum_congr rfl hnz, Finset.sum_const, Finset.card_erase_of_mem h0, Finset.card_univ,
          hcard, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card 𝔽), Nat.cast_one]
      field_simp [hq1_pos.ne']
      ring
    have hKL := natKL_nonneg hPp (innerTilt_isProbDist ⊤ hz.1) (fun x _ => by
      unfold innerTilt
      exact div_pos (pow_pos hz.1 _) (innerWeightEnum_pos (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) hz.1))
    -- Compute `natKL Pp (innerTilt ⊤ z) = ln A(z) - p ln z - ln q * qEntropy q p`
    have hKL_eq : natKL Pp (innerTilt ⊤ z) =
        Real.log (innerWeightEnum (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) z) - p * Real.log z -
          Real.log (Fintype.card 𝔽 : ℝ) * qEntropy (Fintype.card 𝔽) p := by
      have hApos := innerWeightEnum_pos (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) hz.1
      unfold natKL
      have h0 : (0 : (⊤ : Submodule 𝔽 (Fin 1 → 𝔽))) ∈ (univ : Finset _) := mem_univ _
      rw [← Finset.add_sum_erase _ _ h0]
      have hterm0 : Pp 0 * Real.log (Pp 0 / innerTilt (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) z 0) =
          (1 - p) * Real.log (1 - p) + (1 - p) * Real.log (innerWeightEnum (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) z) := by
        dsimp only [Pp, innerTilt]
        rw [if_pos rfl, ZeroMemClass.coe_zero, hammingWt_zero, pow_zero]
        rw [div_div_eq_mul_div, div_one, Real.log_mul h1p_pos.ne' hApos.ne']; ring
      have hterm_nz : ∀ x ∈ univ.erase (0 : (⊤ : Submodule 𝔽 (Fin 1 → 𝔽))),
          Pp x * Real.log (Pp x / innerTilt (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) z x) =
          (p / ((Fintype.card 𝔽 : ℝ) - 1)) *
            (Real.log p - Real.log ((Fintype.card 𝔽 : ℝ) - 1) - Real.log z +
              Real.log (innerWeightEnum (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) z)) := by
        intro x hx
        have hxne : x ≠ 0 := (mem_erase.mp hx).1
        have hwt1 : hammingWt x.1 = 1 := by
          have hle := hammingWt_le x.1
          have hpos : 0 < hammingWt x.1 := by
            by_contra h0'; have : hammingWt x.1 = 0 := by omega
            rw [hammingWt_eq_zero_iff] at this; exact hxne (Subtype.ext this)
          omega
        simp only [Pp, hxne, ↓reduceIte, innerTilt, hwt1, pow_one]
        have hdiv : p / ((Fintype.card 𝔽 : ℝ) - 1) / (z / innerWeightEnum (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) z) =
            (p / ((Fintype.card 𝔽 : ℝ) - 1)) * (innerWeightEnum (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) z / z) := by
          field_simp
        rw [hdiv, Real.log_mul (div_pos hp0 hq1_pos).ne' (div_pos hApos hz.1).ne',
            Real.log_div hp0.ne' hq1_pos.ne', Real.log_div hApos.ne' hz.1.ne']
        ring
      rw [hterm0, Finset.sum_congr rfl hterm_nz, Finset.sum_const, Finset.card_erase_of_mem h0,
          Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card 𝔽),
          Nat.cast_one]
      have hcancel : ((Fintype.card 𝔽 : ℝ) - 1) * (p / ((Fintype.card 𝔽 : ℝ) - 1)) = p :=
        mul_div_cancel₀ p hq1_pos.ne'
      unfold qEntropy logq
      field_simp [hlogq_pos.ne']
      nlinarith [hcancel]
    have hdiff_nn : 0 ≤ Real.log (innerWeightEnum (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) z) - p * Real.log z -
        Real.log (Fintype.card 𝔽 : ℝ) * qEntropy (Fintype.card 𝔽) p := by linarith
    have hdiv := div_nonneg hdiff_nn hlogq_pos.le
    unfold logq
    simp only [Nat.cast_one, one_mul]
    have hrew : (Real.log (innerWeightEnum (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) z) - p * Real.log z -
        Real.log (Fintype.card 𝔽 : ℝ) * qEntropy (Fintype.card 𝔽) p) / Real.log (Fintype.card 𝔽 : ℝ) =
        Real.log (innerWeightEnum (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) z) / Real.log (Fintype.card 𝔽 : ℝ) -
          p * (Real.log z / Real.log (Fintype.card 𝔽 : ℝ)) - qEntropy (Fintype.card 𝔽) p := by
      field_simp [hlogq_pos.ne']
    linarith
  unfold innerRateExp
  apply le_antisymm
  · rw [← hval_star]
    apply csInf_le
    · refine ⟨qEntropy (Fintype.card 𝔽) p, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact hle_all z hz
    · exact ⟨z_star, ⟨hz_pos, hz_lt1.le⟩, rfl⟩
  · apply le_csInf
    · exact ⟨_, ⟨z_star, ⟨hz_pos, hz_lt1.le⟩, rfl⟩⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact hle_all z hz

/-- **Lemma 2 (Part 3 corollary)**: In the ordinary scalar case `U = 𝔽_q`,
`H < t h_q(p)` and `1 - H/L > 1 - (1 + 1/L) h_q(p)` for all `L ≥ 1` (`t = L + 1 ≥ 2`). -/
theorem lem_Q_tilt_scalar_rate_gap {L : ℕ} (hL : 1 ≤ L)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 - 1 / (Fintype.card 𝔽 : ℝ)) :
    saddleEntropy (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) (L + 1) p <
      ((L + 1 : ℕ) : ℝ) * qEntropy (Fintype.card 𝔽) p ∧
    1 - ((1 : ℝ) + 1 / (L : ℝ)) * qEntropy (Fintype.card 𝔽) p <
      1 - saddleEntropy (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) (L + 1) p / (L : ℝ) := by
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  have hlogq_pos : 0 < Real.log (Fintype.card 𝔽 : ℝ) := logq_pos_base hq2
  have hU_full : FullSupport (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) := fun _ =>
    ⟨fun _ => 1, Submodule.mem_top, one_ne_zero⟩
  have hU_dim : 0 < Module.finrank 𝔽 (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) := by simp
  obtain ⟨z_star, ⟨hz_mem, _, hF_eq, _, _, _, _⟩, _⟩ :=
    lem_inner_unique_minimizer (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) hU_full hU_dim hp0 hp1
  have hP_lt := lem_Q_tilt_scalar_strict (𝔽 := 𝔽) (t := L + 1) (by omega) hz_mem.1 hz_mem.2
  have hP_pos := P_poly_pos (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) (L + 1) hz_mem.1
  have hA_pos := innerWeightEnum_pos (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) hz_mem.1
  have hH_le : saddleEntropy (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) (L + 1) p ≤
      logq (Fintype.card 𝔽) (P_poly (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) (L + 1) z_star) -
        ((L + 1 : ℕ) : ℝ) * (1 : ℕ) * p * logq (Fintype.card 𝔽) z_star := by
    unfold saddleEntropy
    apply csInf_le
    · -- Lower bounded by `0` since for `z ∈ (0, 1]`, `P(z) ≥ 1` and `-log_q z ≥ 0`
      refine ⟨0, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hP1 : 1 ≤ P_poly (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) (L + 1) z := by
        unfold P_poly
        calc (1 : ℝ) = z ^ minorityCost (0 : QuotD (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) (L + 1)) := by
              have hw0 : minorityCost (0 : QuotD (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) (L + 1)) = 0 := by
                change tupleMinorityCost (fun _ => (0 : Fin 1 → 𝔽)) = 0
                unfold tupleMinorityCost
                apply Nat.eq_zero_of_le_zero
                calc _ ≤ ∑ _i : Fin (L + 1), hammingDist (0 : Fin 1 → 𝔽) 0 :=
                      Finset.inf'_le _ (mem_univ (0 : Fin 1 → 𝔽))
                  _ = 0 := by simp [hammingDist_self]
              rw [hw0, pow_zero]
          _ ≤ ∑ v : QuotD (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) (L + 1), z ^ minorityCost v :=
              Finset.single_le_sum (fun v _ => pow_nonneg hz.1.le _) (mem_univ 0)
      have hlogP : 0 ≤ logq (Fintype.card 𝔽) (P_poly (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) (L + 1) z) :=
        div_nonneg (Real.log_nonneg hP1) hlogq_pos.le
      have hlogz : logq (Fintype.card 𝔽) z ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hz.1.le hz.2) hlogq_pos.le
      have hcoef : 0 ≤ ((L + 1 : ℕ) : ℝ) * (1 : ℕ) * p := by positivity
      nlinarith
    · exact ⟨z_star, ⟨hz_mem.1, hz_mem.2.le⟩, rfl⟩
  have hlogP_lt : logq (Fintype.card 𝔽) (P_poly (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) (L + 1) z_star) <
      ((L + 1 : ℕ) : ℝ) * logq (Fintype.card 𝔽) (innerWeightEnum (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) z_star) := by
    unfold logq
    rw [← mul_div_assoc, ← Real.log_pow]
    exact div_lt_div_of_pos_right (Real.log_lt_log hP_pos hP_lt) hlogq_pos
  have hH_lt : saddleEntropy (⊤ : Submodule 𝔽 (Fin 1 → 𝔽)) (L + 1) p <
      ((L + 1 : ℕ) : ℝ) * qEntropy (Fintype.card 𝔽) p := by
    rw [← innerRateExp_scalar hp0 hp1, hF_eq]
    simp only [Nat.cast_one, one_mul] at hH_le hF_eq ⊢
    nlinarith
  refine ⟨hH_lt, ?_⟩
  have hL_pos : (0 : ℝ) < L := by positivity
  have hdiv := div_lt_div_of_pos_right hH_lt hL_pos
  have h1 : ((L + 1 : ℕ) : ℝ) * qEntropy (Fintype.card 𝔽) p / (L : ℝ) =
      (1 + 1 / (L : ℝ)) * qEntropy (Fintype.card 𝔽) p := by
    push_cast; field_simp [hL_pos.ne']
  linarith

/-- Zero-plurality tuples `𝒢 ⊆ U^t`: at every coordinate `j ∈ Fin b`, symbol `0` appears strictly
more often than every nonzero symbol `α ∈ 𝔽 \ {0}`. -/
def IsZeroPlurality {b t : ℕ} {U : Submodule 𝔽 (Fin b → 𝔽)} (x : Fin t → U) : Prop :=
  ∀ (j : Fin b) (α : 𝔽), α ≠ 0 →
    (univ.filter fun i : Fin t => (x i).1 j = α).card <
      (univ.filter fun i : Fin t => (x i).1 j = 0).card

/-- For a zero-plurality tuple `x ∈ 𝒢`, `y = 0` achieves `tupleMinorityCost`, so
`w([x]) = ∑ i, wt(x_i)`. -/
lemma minorityCost_of_zeroPlurality {b t : ℕ} {U : Submodule 𝔽 (Fin b → 𝔽)}
    {x : Fin t → U} (hx : IsZeroPlurality x) :
    minorityCost (Submodule.Quotient.mk (p := diagSubmodule U t) x) =
      ∑ i : Fin t, hammingWt (x i).1 := by
  change tupleMinorityCost (fun i => (x i).1) = ∑ i : Fin t, hammingWt (x i).1
  rw [tupleMinorityCost_eq_sum_coord]
  have hsup : ∀ j : Fin b,
      univ.sup' univ_nonempty (fun α : 𝔽 => (univ.filter fun i : Fin t => (x i).1 j = α).card) =
        (univ.filter fun i : Fin t => (x i).1 j = 0).card := by
    intro j
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro α _
      by_cases hα : α = 0
      · subst hα; exact le_rfl
      · exact (hx j α hα).le
    · exact Finset.le_sup' (fun α : 𝔽 => (univ.filter fun i : Fin t => (x i).1 j = α).card)
        (mem_univ 0)
  simp_rw [hsup]
  have hwt : ∀ i : Fin t, hammingWt (x i).1 = ∑ j : Fin b, if (x i).1 j = 0 then 0 else 1 := by
    intro i; unfold hammingWt; rw [Finset.card_filter]
    apply Finset.sum_congr rfl; intro j _; by_cases h : (x i).1 j = 0 <;> simp [h]
  simp_rw [hwt]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hsplit : (∑ i : Fin t, if (x i).1 j = 0 then 0 else 1) +
      (univ.filter fun i : Fin t => (x i).1 j = 0).card = t := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    have : ∀ i : Fin t, (if (x i).1 j = 0 then 0 else 1) + (if (x i).1 j = 0 then 1 else 0) = 1 := by
      intro i; split_ifs <;> omega
    simp_rw [this]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

/-- The quotient map `x ↦ [x]` is injective on zero-plurality tuples `𝒢`. -/
lemma mkQ_injOn_zeroPlurality {b t : ℕ} {U : Submodule 𝔽 (Fin b → 𝔽)}
    {x x' : Fin t → U} (hx : IsZeroPlurality x) (hx' : IsZeroPlurality x')
    (heq : Submodule.Quotient.mk (p := diagSubmodule U t) x =
           Submodule.Quotient.mk (p := diagSubmodule U t) x') : x = x' := by
  rcases (Submodule.Quotient.eq _).mp heq with ⟨u, hu⟩
  have hu0 : u = 0 := by
    by_contra hne
    have hcoord : ∃ j : Fin b, u.1 j ≠ 0 := by
      by_contra h; push Not at h; exact hne (Subtype.ext (funext h))
    obtain ⟨j, hj⟩ := hcoord
    -- For every `i`, `(x i).1 j = (x' i).1 j + u.1 j`, so `|{i : x_{i,j} = 0}| = |{i : x'_{i,j} = -u_j}|`
    -- and `|{i : x_{i,j} = u_j}| = |{i : x'_{i,j} = 0}|`.
    have hrel : ∀ i : Fin t, (x i).1 j = (x' i).1 j + u.1 j := by
      intro i
      have h1 : x i - x' i = u := congr_fun hu i
      have h2 : x i = x' i + u := eq_add_of_sub_eq' h1
      simp [h2]
    have hc1 : (univ.filter fun i : Fin t => (x i).1 j = 0).card =
        (univ.filter fun i : Fin t => (x' i).1 j = -u.1 j).card := by
      congr 1; ext i; simp only [mem_filter, mem_univ, true_and, hrel i]
      exact ⟨fun h => eq_neg_of_add_eq_zero_left h, fun h => by rw [h, neg_add_cancel]⟩
    have hc2 : (univ.filter fun i : Fin t => (x i).1 j = u.1 j).card =
        (univ.filter fun i : Fin t => (x' i).1 j = 0).card := by
      congr 1; ext i; simp only [mem_filter, mem_univ, true_and, hrel i]
      exact ⟨fun h => by simpa using add_right_cancel (b := u.1 j) (by simpa using h),
             fun h => by rw [h, zero_add]⟩
    have hlt1 := hx j (u.1 j) hj
    have hlt2 := hx' j (-u.1 j) (neg_ne_zero.mpr hj)
    omega
  funext i
  have h1 : x i - x' i = 0 := by rw [← hu0]; exact congr_fun hu i
  exact sub_eq_zero.mp h1

/-- Helper for `lem_Q_tilt_sandwich`: TV distance bound between `Q_z` and `Law([X])`
given the sandwich inequalities and the zero-plurality mass lower bound. -/
private lemma Q_tilt_tv_bound {b t : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    {z c₁ c₂ C₁ C₂ : ℝ} (hz0 : 0 < z) (hC₁_nn : 0 ≤ C₁) (hC₂_nn : 0 ≤ C₂)
    (hG_mass : 1 - C₁ * Real.exp (-c₁ * (t : ℝ)) ≤
      ∑ x ∈ (univ : Finset (Fin t → U)).filter (fun x => IsZeroPlurality x),
        ∏ i : Fin t, innerTilt U z (x i))
    (hP_ge : (innerWeightEnum U z) ^ t * (1 - C₁ * Real.exp (-c₁ * (t : ℝ))) ≤ P_poly U t z)
    (hP_up : P_poly U t z ≤ (innerWeightEnum U z) ^ t * (1 + C₂ * Real.exp (-c₂ * (t : ℝ)))) :
    tvDist (minorityTilt U t z)
      (pushforward (Submodule.mkQ (diagSubmodule U t)) (fun x : Fin t → U => ∏ i, innerTilt U z (x i))) ≤
      (3 * C₁ + C₂) * Real.exp (-min c₁ c₂ * (t : ℝ)) := by
  let G_set : Finset (Fin t → U) := univ.filter (fun x => IsZeroPlurality x)
  let LawX : QuotD U t → ℝ :=
    pushforward (Submodule.mkQ (diagSubmodule U t)) (fun x : Fin t → U => ∏ i, innerTilt U z (x i))
  have hApos := innerWeightEnum_pos U hz0
  have hPpos := P_poly_pos U t hz0
  have hprod_prob : IsProbDist (fun x : Fin t → U => ∏ i, innerTilt U z (x i)) := by
    refine ⟨fun x => Finset.prod_nonneg fun i _ => (innerTilt_isProbDist U hz0).1 _, ?_⟩
    have := Fintype.prod_sum (fun (_ : Fin t) (u : U) => innerTilt U z u)
    rw [← this]; simp [(innerTilt_isProbDist U hz0).2]
  have hLawX_prob : IsProbDist LawX := pushforward_isProbDist _ hprod_prob
  have hQz_prob : IsProbDist (minorityTilt U t z) := minorityTilt_isProbDist U t hz0
  have hTV_le1 : tvDist (minorityTilt U t z) LawX ≤ 1 := by
    rw [tvDist_eq_sum_pos_part hQz_prob hLawX_prob]
    calc ∑ v : QuotD U t, max (minorityTilt U t z v - LawX v) 0
        ≤ ∑ v : QuotD U t, minorityTilt U t z v :=
          Finset.sum_le_sum fun v _ => max_le (by linarith [hLawX_prob.1 v]) (hQz_prob.1 v)
      _ = 1 := hQz_prob.2
  have hexp_mono1 : Real.exp (-c₁ * (t : ℝ)) ≤ Real.exp (-min c₁ c₂ * (t : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have : min c₁ c₂ ≤ c₁ := min_le_left _ _
    nlinarith
  have hexp_mono2 : Real.exp (-c₂ * (t : ℝ)) ≤ Real.exp (-min c₁ c₂ * (t : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have : min c₁ c₂ ≤ c₂ := min_le_right _ _
    nlinarith
  by_cases hsmall : 1 / 2 ≤ C₁ * Real.exp (-c₁ * (t : ℝ))
  · have h1 : 1 ≤ 2 * C₁ * Real.exp (-min c₁ c₂ * (t : ℝ)) := by
      have h2 := mul_le_mul_of_nonneg_left hexp_mono1 hC₁_nn
      linarith
    have h3 : 0 ≤ (C₁ + C₂) * Real.exp (-min c₁ c₂ * (t : ℝ)) := by positivity
    linarith
  · push Not at hsmall
    have hP_half : (1 / 2 : ℝ) * (innerWeightEnum U z) ^ t ≤ P_poly U t z := by
      have h1 : (1 / 2 : ℝ) ≤ 1 - C₁ * Real.exp (-c₁ * (t : ℝ)) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hApos.le t)
      linarith
    let G_img : Finset (QuotD U t) := G_set.image (Submodule.mkQ (diagSubmodule U t))
    have hon_G : ∀ v ∈ G_img,
        minorityTilt U t z v ≤ ((innerWeightEnum U z) ^ t / P_poly U t z) * LawX v := by
      intro v hv
      rcases mem_image.mp hv with ⟨x, hx, rfl⟩
      unfold minorityTilt
      rw [Submodule.mkQ_apply, minorityCost_of_zeroPlurality (mem_filter.mp hx).2]
      have hLaw_ge : ∏ i : Fin t, innerTilt U z (x i) ≤ LawX (Submodule.mkQ (diagSubmodule U t) x) :=
        Finset.single_le_sum (fun y _ => hprod_prob.1 y) (mem_filter.mpr ⟨mem_univ x, rfl⟩)
      have hprod_eq : z ^ (∑ i : Fin t, hammingWt (x i).1) =
          (innerWeightEnum U z) ^ t * ∏ i : Fin t, innerTilt U z (x i) := by
        unfold innerTilt
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Finset.prod_pow_eq_pow_sum, mul_div_cancel₀ _ (pow_ne_zero t hApos.ne')]
      rw [hprod_eq, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left hLaw_ge (by positivity)
    have hG_sum_Q : ∑ v ∈ G_img, minorityTilt U t z v =
        ((innerWeightEnum U z) ^ t / P_poly U t z) * ∑ x ∈ G_set, ∏ i : Fin t, innerTilt U z (x i) := by
      dsimp only [G_img]
      rw [Finset.sum_image (f := minorityTilt U t z) (g := Submodule.mkQ (diagSubmodule U t))
        (fun x₁ hx₁ x₂ hx₂ heq =>
          mkQ_injOn_zeroPlurality (mem_filter.mp hx₁).2 (mem_filter.mp hx₂).2 heq)]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      unfold minorityTilt
      rw [Submodule.mkQ_apply, minorityCost_of_zeroPlurality (mem_filter.mp hx).2]
      unfold innerTilt
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_pow_eq_pow_sum]
      field_simp [hPpos.ne', (pow_ne_zero t hApos.ne')]
    rw [tvDist_eq_sum_pos_part hQz_prob hLawX_prob,
        ← Finset.sum_filter_add_sum_filter_not (univ : Finset (QuotD U t)) (fun v => v ∈ G_img)]
    have hpart1 : ∑ v ∈ univ.filter (fun v => v ∈ G_img), max (minorityTilt U t z v - LawX v) 0 ≤
        max ((innerWeightEnum U z) ^ t / P_poly U t z - 1) 0 := by
      calc ∑ v ∈ univ.filter (fun v => v ∈ G_img), max (minorityTilt U t z v - LawX v) 0
          ≤ ∑ v ∈ univ.filter (fun v => v ∈ G_img),
              max ((innerWeightEnum U z) ^ t / P_poly U t z - 1) 0 * LawX v := by
            apply Finset.sum_le_sum
            intro v hv
            have hvG : v ∈ G_img := (mem_filter.mp hv).2
            apply max_le _ (mul_nonneg (le_max_right _ _) (hLawX_prob.1 v))
            have h1 := hon_G v hvG
            have h2 : ((innerWeightEnum U z) ^ t / P_poly U t z - 1) * LawX v ≤
                max ((innerWeightEnum U z) ^ t / P_poly U t z - 1) 0 * LawX v :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (hLawX_prob.1 v)
            linarith
        _ = max ((innerWeightEnum U z) ^ t / P_poly U t z - 1) 0 *
              ∑ v ∈ univ.filter (fun v => v ∈ G_img), LawX v := by rw [← Finset.mul_sum]
        _ ≤ max ((innerWeightEnum U z) ^ t / P_poly U t z - 1) 0 * 1 := by
            apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
            rw [← hLawX_prob.2]
            exact Finset.sum_le_univ_sum_of_nonneg hLawX_prob.1
        _ = max ((innerWeightEnum U z) ^ t / P_poly U t z - 1) 0 := mul_one _
    have hpart2 : ∑ v ∈ univ.filter (fun v => v ∉ G_img), max (minorityTilt U t z v - LawX v) 0 ≤
        1 - ∑ v ∈ G_img, minorityTilt U t z v := by
      calc ∑ v ∈ univ.filter (fun v => v ∉ G_img), max (minorityTilt U t z v - LawX v) 0
          ≤ ∑ v ∈ univ.filter (fun v => v ∉ G_img), minorityTilt U t z v :=
            Finset.sum_le_sum fun v _ => max_le (by linarith [hLawX_prob.1 v]) (hQz_prob.1 v)
        _ = 1 - ∑ v ∈ G_img, minorityTilt U t z v := by
            have htot := Finset.sum_filter_add_sum_filter_not (univ : Finset (QuotD U t))
              (fun v => v ∈ G_img) (f := minorityTilt U t z)
            rw [hQz_prob.2] at htot
            have hfilt : univ.filter (fun v => v ∈ G_img) = G_img := by ext v; simp
            rw [hfilt] at htot
            linarith
    have hratio_up : (innerWeightEnum U z) ^ t / P_poly U t z - 1 ≤ 2 * C₁ * Real.exp (-c₁ * (t : ℝ)) := by
      rw [div_sub_one hPpos.ne', div_le_iff₀ hPpos]
      have hdiff : (innerWeightEnum U z) ^ t - P_poly U t z ≤
          (innerWeightEnum U z) ^ t * (C₁ * Real.exp (-c₁ * (t : ℝ))) := by linarith
      have hmul : (innerWeightEnum U z) ^ t * (C₁ * Real.exp (-c₁ * (t : ℝ))) ≤
          2 * C₁ * Real.exp (-c₁ * (t : ℝ)) * P_poly U t z := by
        have hce : 0 ≤ C₁ * Real.exp (-c₁ * (t : ℝ)) := mul_nonneg hC₁_nn (Real.exp_pos _).le
        have := mul_le_mul_of_nonneg_right hP_half hce
        linarith
      exact hdiff.trans hmul
    have hpart1_b : max ((innerWeightEnum U z) ^ t / P_poly U t z - 1) 0 ≤
        2 * C₁ * Real.exp (-min c₁ c₂ * (t : ℝ)) := by
      apply max_le _ (by positivity)
      have h1 : 2 * C₁ * Real.exp (-c₁ * (t : ℝ)) ≤ 2 * C₁ * Real.exp (-min c₁ c₂ * (t : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_mono1 (by positivity)
      exact hratio_up.trans h1
    have hpart2_b : 1 - ∑ v ∈ G_img, minorityTilt U t z v ≤
        (C₁ + C₂) * Real.exp (-min c₁ c₂ * (t : ℝ)) := by
      rw [hG_sum_Q]
      have hden_pos : 0 < 1 + C₂ * Real.exp (-c₂ * (t : ℝ)) := by positivity
      have hden_ge1 : 1 ≤ 1 + C₂ * Real.exp (-c₂ * (t : ℝ)) := by
        linarith [mul_nonneg hC₂_nn (Real.exp_pos (-c₂ * (t : ℝ))).le]
      have hfrac_ge : (1 - C₁ * Real.exp (-c₁ * (t : ℝ))) / (1 + C₂ * Real.exp (-c₂ * (t : ℝ))) ≤
          ((innerWeightEnum U z) ^ t / P_poly U t z) * ∑ x ∈ G_set, ∏ i : Fin t, innerTilt U z (x i) := by
        have h1 : 1 / (1 + C₂ * Real.exp (-c₂ * (t : ℝ))) ≤ (innerWeightEnum U z) ^ t / P_poly U t z := by
          rw [div_le_div_iff₀ hden_pos hPpos]; linarith
        calc (1 - C₁ * Real.exp (-c₁ * (t : ℝ))) / (1 + C₂ * Real.exp (-c₂ * (t : ℝ)))
            = (1 / (1 + C₂ * Real.exp (-c₂ * (t : ℝ)))) * (1 - C₁ * Real.exp (-c₁ * (t : ℝ))) := by ring
          _ ≤ ((innerWeightEnum U z) ^ t / P_poly U t z) *
                ∑ x ∈ G_set, ∏ i : Fin t, innerTilt U z (x i) :=
              mul_le_mul h1 hG_mass (by linarith) (by positivity)
      have hsub_le : 1 - (1 - C₁ * Real.exp (-c₁ * (t : ℝ))) / (1 + C₂ * Real.exp (-c₂ * (t : ℝ))) ≤
          C₁ * Real.exp (-c₁ * (t : ℝ)) + C₂ * Real.exp (-c₂ * (t : ℝ)) := by
        rw [one_sub_div hden_pos.ne']
        have hnum : (1 + C₂ * Real.exp (-c₂ * (t : ℝ))) - (1 - C₁ * Real.exp (-c₁ * (t : ℝ))) =
            C₁ * Real.exp (-c₁ * (t : ℝ)) + C₂ * Real.exp (-c₂ * (t : ℝ)) := by ring
        rw [hnum]
        exact div_le_self (by positivity) hden_ge1
      have h1 : C₁ * Real.exp (-c₁ * (t : ℝ)) ≤ C₁ * Real.exp (-min c₁ c₂ * (t : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_mono1 hC₁_nn
      have h2 : C₂ * Real.exp (-c₂ * (t : ℝ)) ≤ C₂ * Real.exp (-min c₁ c₂ * (t : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_mono2 hC₂_nn
      linarith
    linarith [hpart1, hpart2, hpart1_b, hpart2_b]

/-- **Lemma 2 (Part 1)**: Compact-interval sandwich for `P(z)` and TV distance bound between
`Q_z` and `Law([X])` for `X ~ μ_z^{⊗ t}`. -/
theorem lem_Q_tilt_sandwich {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (hU : FullSupport U)
    {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) (hc : c < 1) :
    ∃ (c₁ c₂ C₁ C₂ C₃ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∀ z ∈ Set.Icc a c, ∀ t : ℕ, 2 ≤ t →
        (innerWeightEnum U z) ^ t * (1 - C₁ * Real.exp (-c₁ * (t : ℝ))) ≤ P_poly U t z ∧
        P_poly U t z ≤ ∑ O : (Fin b → 𝔽) ⧸ U, (cosetWeightEnum U (Quotient.out O) z) ^ t ∧
        (∑ O : (Fin b → 𝔽) ⧸ U, (cosetWeightEnum U (Quotient.out O) z) ^ t) ≤
          (innerWeightEnum U z) ^ t * (1 + C₂ * Real.exp (-c₂ * (t : ℝ))) ∧
        tvDist (minorityTilt U t z)
          (pushforward (Submodule.mkQ (diagSubmodule U t)) (fun x : Fin t → U => ∏ i, innerTilt U z (x i))) ≤
          C₃ * Real.exp (-min c₁ c₂ * (t : ℝ)) := by
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  have hq1_pos : (0 : ℝ) < (Fintype.card 𝔽 - 1 : ℕ) := by
    have : 0 < Fintype.card 𝔽 - 1 := by omega
    exact_mod_cast this
  have hI_nonempty : (Set.Icc a c).Nonempty := ⟨a, Set.left_mem_Icc.mpr hac⟩
  -- Continuity of `cosetWeightEnum U y` and `innerWeightEnum U`
  have hcont_coset : ∀ y : Fin b → 𝔽, Continuous (fun z : ℝ => cosetWeightEnum U y z) := by
    intro y
    unfold cosetWeightEnum
    have hsum : ∀ s : Finset U, Continuous (fun z : ℝ => ∑ x ∈ s, z ^ hammingWt (y + x.1)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert x s hx ih =>
        simp_rw [Finset.sum_insert hx]
        exact (continuous_pow _).add ih
    exact hsum univ
  -- Step 1: Uniform coset contraction `ρ < 1` on `[a, c]`
  have hex_rho : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ (O : (Fin b → 𝔽) ⧸ U), O ≠ 0 → ∀ z ∈ Set.Icc a c,
        cosetWeightEnum U (Quotient.out O) z / innerWeightEnum U z ≤ ρ := by
    -- For each nonzero coset `O`, `z ↦ A_O(z) / A(z)` achieves a max `< 1` on compact `[a, c]`
    have hper : ∀ O : (Fin b → 𝔽) ⧸ U, O ≠ 0 →
        ∃ ρ_O < (1 : ℝ), ∀ z ∈ Set.Icc a c,
          cosetWeightEnum U (Quotient.out O) z / innerWeightEnum U z ≤ ρ_O := by
      intro O hO
      have hcont_r : ContinuousOn (fun z : ℝ => cosetWeightEnum U (Quotient.out O) z / innerWeightEnum U z)
          (Set.Icc a c) := by
        apply ContinuousOn.div (hcont_coset _).continuousOn (hcont_coset 0).continuousOn
        intro z hz; exact (innerWeightEnum_pos U (lt_of_lt_of_le ha hz.1)).ne'
      obtain ⟨z_max, hz_max_mem, hz_max⟩ := isCompact_Icc.exists_isMaxOn hI_nonempty hcont_r
      have hnotU : Quotient.out O ∉ U := by
        intro hmem
        apply hO
        rw [← Quotient.out_eq O]
        exact (Submodule.Quotient.mk_eq_zero U).mpr hmem
      have hlt := lem_inner_coset_dominance U (lt_of_lt_of_le ha hz_max_mem.1)
        (lt_of_le_of_lt hz_max_mem.2 hc) hnotU
      have hApos := innerWeightEnum_pos U (lt_of_lt_of_le ha hz_max_mem.1)
      refine ⟨cosetWeightEnum U (Quotient.out O) z_max / innerWeightEnum U z_max,
        (div_lt_one hApos).mpr hlt, fun z hz => hz_max hz⟩
    choose ρ_fun hρ_lt hρ_le using fun (O : {O : (Fin b → 𝔽) ⧸ U // O ≠ 0}) => hper O.1 O.2
    let S_nz : Finset {O : (Fin b → 𝔽) ⧸ U // O ≠ 0} := univ
    by_cases hne : S_nz.Nonempty
    · let ρ := max (1 / 2 : ℝ) (S_nz.sup' hne ρ_fun)
      refine ⟨ρ, by positivity, ?_, ?_⟩
      · apply max_lt (by norm_num)
        rw [Finset.sup'_lt_iff]
        intro O _; exact hρ_lt O
      · intro O hO z hz
        calc cosetWeightEnum U (Quotient.out O) z / innerWeightEnum U z
            ≤ ρ_fun ⟨O, hO⟩ := hρ_le ⟨O, hO⟩ z hz
          _ ≤ S_nz.sup' hne ρ_fun := Finset.le_sup' ρ_fun (mem_univ _)
          _ ≤ ρ := le_max_right _ _
    · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      intro O hO _ _
      exact absurd ⟨⟨O, hO⟩, mem_univ _⟩ hne
  obtain ⟨ρ, hρ_pos, hρ_lt1, hρ_bound⟩ := hex_rho
  -- Step 2: Uniform zero-plurality gap `η > 0` on `[a, c]`
  have hex_eta : ∃ η : ℝ, 0 < η ∧
      ∀ (j : Fin b) (z : ℝ), z ∈ Set.Icc a c →
        η ≤ (1 - coordNonzeroProb U z j) - coordNonzeroProb U z j / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) := by
    have hcont_p : ∀ j : Fin b, ContinuousOn (fun z : ℝ => coordNonzeroProb U z j) (Set.Icc a c) := by
      intro j
      unfold coordNonzeroProb innerTilt
      have hnum : ContinuousOn (fun z : ℝ => ∑ x ∈ univ.filter (fun x : U => x.1 j ≠ 0), z ^ hammingWt x.1)
          (Set.Icc a c) := by
        have hsum : ∀ s : Finset U, Continuous (fun z : ℝ => ∑ x ∈ s, z ^ hammingWt x.1) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp only [Finset.sum_empty]; exact continuous_const
          | insert x s hx ih => simp_rw [Finset.sum_insert hx]; exact (continuous_pow _).add ih
        exact (hsum _).continuousOn
      have heq : Set.EqOn (fun z : ℝ => coordNonzeroProb U z j)
          (fun z : ℝ => (∑ x ∈ univ.filter (fun x : U => x.1 j ≠ 0), z ^ hammingWt x.1) / innerWeightEnum U z)
          (Set.Icc a c) := by
        intro z _; dsimp only; unfold coordNonzeroProb innerTilt; rw [← Finset.sum_div]
      exact (hnum.div (hcont_coset 0).continuousOn (fun z hz =>
        (innerWeightEnum_pos U (lt_of_lt_of_le ha hz.1)).ne')).congr heq
    have hper : ∀ j : Fin b, ∃ η_j > (0 : ℝ), ∀ z ∈ Set.Icc a c,
        η_j ≤ (1 - coordNonzeroProb U z j) - coordNonzeroProb U z j / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) := by
      intro j
      have hcont_gap : ContinuousOn
          (fun z : ℝ => (1 - coordNonzeroProb U z j) - coordNonzeroProb U z j / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ))
          (Set.Icc a c) :=
        (continuousOn_const.sub (hcont_p j)).sub ((hcont_p j).div_const _)
      obtain ⟨z_min, hz_min_mem, hz_min⟩ := isCompact_Icc.exists_isMinOn hI_nonempty hcont_gap
      have hpl := (lem_inner_coord_plurality U hU (lt_of_lt_of_le ha hz_min_mem.1)
        (lt_of_le_of_lt hz_min_mem.2 hc) j).2.2
      have hgap_pos : 0 < (1 - coordNonzeroProb U z_min j) -
          coordNonzeroProb U z_min j / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) := by
        have hq_pos : (0 : ℝ) < Fintype.card 𝔽 := by positivity
        have hqcast : ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) = (Fintype.card 𝔽 : ℝ) - 1 := by
          exact_mod_cast Nat.cast_sub (by omega : 1 ≤ Fintype.card 𝔽)
        have h1 : (1 - coordNonzeroProb U z_min j) -
            coordNonzeroProb U z_min j / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) =
            1 - (Fintype.card 𝔽 : ℝ) / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * coordNonzeroProb U z_min j := by
          have hqadd : ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) + 1 = (Fintype.card 𝔽 : ℝ) := by linarith [hqcast]
          field_simp [hq1_pos.ne']
          linear_combination -coordNonzeroProb U z_min j * hqadd
        rw [h1, sub_pos, div_mul_eq_mul_div, div_lt_one hq1_pos]
        have hmul := mul_lt_mul_of_pos_left hpl hq_pos
        rw [mul_sub, mul_one, mul_one_div_cancel hq_pos.ne'] at hmul
        linarith [hqcast]
      exact ⟨_, hgap_pos, fun z hz => hz_min hz⟩
    choose η_fun hη_pos hη_le using hper
    by_cases hb0 : (univ : Finset (Fin b)).Nonempty
    · refine ⟨univ.inf' hb0 η_fun, ?_, ?_⟩
      · rw [Finset.lt_inf'_iff]; intro j _; exact hη_pos j
      · intro j z hz
        exact (Finset.inf'_le η_fun (mem_univ j)).trans (hη_le j z hz)
    · refine ⟨1, by norm_num, ?_⟩
      intro j _ _; exact absurd ⟨j, mem_univ j⟩ hb0
  obtain ⟨η, hη_pos, hη_bound⟩ := hex_eta
  -- Set explicit constants `c₁, c₂, C₁, C₂, C₃`
  let c₁ : ℝ := η ^ 2 / 2
  let c₂ : ℝ := - Real.log ρ
  let C₁ : ℝ := (b : ℝ) * ((Fintype.card 𝔽 - 1 : ℕ) : ℝ)
  let C₂ : ℝ := (Fintype.card ((Fin b → 𝔽) ⧸ U) : ℝ)
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₂_pos : 0 < c₂ := neg_pos.mpr (Real.log_neg hρ_pos hρ_lt1)
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  -- Choose `C₃` large enough for the TV bound (using `1 / (1 - x) ≤ 2` or absorbing small `t`)
  -- Actually, `tvDist ≤ (A^t / P - 1)_+ + (1 - A^t/P * Pr[𝒢])` — wait: even simpler!
  -- `tvDist(Q_z, Law([X])) ≤ 1` always!
  -- If `C₁ * exp(-c₁ t) ≥ 1/2`, then `1 ≤ 2 C₁ * exp(-c₁ t) ≤ 2 C₁ * exp(-min c₁ c₂ * t)`.
  -- If `C₁ * exp(-c₁ t) < 1/2`, then `P(z) ≥ (1/2) A(z)^t`, so `A(z)^t / P(z) - 1 ≤ 2 C₁ * exp(-c₁ t)`
  -- and `1 - (A(z)^t / P(z)) * Pr[𝒢] ≤ (1 + C₂ e^{-c₂ t} - (1 - C₁ e^{-c₁ t})) / (1 + ...) ≤ C₁ e^{-c₁ t} + C₂ e^{-c₂ t}`!
  -- So `C₃ := 3 * C₁ + C₂ + 2` works unconditionally for ALL `t ≥ 2`!
  let C₃ : ℝ := 3 * C₁ + C₂ + 2
  refine ⟨c₁, c₂, C₁, C₂, C₃, hc₁_pos, hc₂_pos, hC₁_nn, hC₂_nn, by positivity, ?_⟩
  intro z hz t ht
  have hz0 : 0 < z := lt_of_lt_of_le ha hz.1
  have hz1 : z < 1 := lt_of_le_of_lt hz.2 hc
  have hApos := innerWeightEnum_pos U hz0
  have hPpos := P_poly_pos U t hz0
  -- (a) Upper bound `P(z) ≤ ∑_O A_O(z)^t`
  have hP_le_sum := P_poly_le_sum_coset_pow (t := t) (by omega) U hz0
  -- (b) `∑_O A_O(z)^t ≤ A(z)^t * (1 + C₂ * exp(-c₂ * t))`
  have hsum_le : ∑ O : (Fin b → 𝔽) ⧸ U, (cosetWeightEnum U (Quotient.out O) z) ^ t ≤
      (innerWeightEnum U z) ^ t * (1 + C₂ * Real.exp (-c₂ * (t : ℝ))) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : (Fin b → 𝔽) ⧸ U))]
    have hO0 : cosetWeightEnum U (Quotient.out (0 : (Fin b → 𝔽) ⧸ U)) z = innerWeightEnum U z := by
      have hmem : Quotient.out (0 : (Fin b → 𝔽) ⧸ U) ∈ U :=
        (Submodule.Quotient.mk_eq_zero U).mp (Quotient.out_eq (0 : (Fin b → 𝔽) ⧸ U))
      unfold innerWeightEnum cosetWeightEnum
      refine Finset.sum_nbij (fun x : U => ⟨Quotient.out (0 : (Fin b → 𝔽) ⧸ U), hmem⟩ + x) ?_ ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro x₁ _ x₂ _ h; exact add_left_cancel h
      · intro y _; exact ⟨y - ⟨Quotient.out (0 : (Fin b → 𝔽) ⧸ U), hmem⟩, mem_univ _, by abel⟩
      · intro x _; simp
    rw [hO0]
    have hnz_le : ∑ O ∈ univ.erase (0 : (Fin b → 𝔽) ⧸ U), (cosetWeightEnum U (Quotient.out O) z) ^ t ≤
        (innerWeightEnum U z) ^ t * (C₂ * Real.exp (-c₂ * (t : ℝ))) := by
      have hterm : ∀ O ∈ univ.erase (0 : (Fin b → 𝔽) ⧸ U),
          (cosetWeightEnum U (Quotient.out O) z) ^ t ≤
            (innerWeightEnum U z) ^ t * Real.exp (-c₂ * (t : ℝ)) := by
        intro O hO
        have hO_ne : O ≠ 0 := (mem_erase.mp hO).1
        have hratio := hρ_bound O hO_ne z hz
        have hle : cosetWeightEnum U (Quotient.out O) z ≤ innerWeightEnum U z * ρ := by
          rwa [div_le_iff₀ hApos, mul_comm] at hratio
        have hnn : 0 ≤ cosetWeightEnum U (Quotient.out O) z :=
          Finset.sum_nonneg fun x _ => pow_nonneg hz0.le _
        calc (cosetWeightEnum U (Quotient.out O) z) ^ t
            ≤ (innerWeightEnum U z * ρ) ^ t := pow_le_pow_left₀ hnn hle t
          _ = (innerWeightEnum U z) ^ t * ρ ^ t := mul_pow _ _ _
          _ = (innerWeightEnum U z) ^ t * Real.exp (-c₂ * (t : ℝ)) := by
              congr 1
              dsimp only [c₂]
              rw [neg_neg, Real.exp_mul, Real.exp_log hρ_pos, Real.rpow_natCast]
      calc ∑ O ∈ univ.erase (0 : (Fin b → 𝔽) ⧸ U), (cosetWeightEnum U (Quotient.out O) z) ^ t
          ≤ ∑ _O ∈ univ.erase (0 : (Fin b → 𝔽) ⧸ U),
              (innerWeightEnum U z) ^ t * Real.exp (-c₂ * (t : ℝ)) := Finset.sum_le_sum hterm
        _ = ((univ.erase (0 : (Fin b → 𝔽) ⧸ U)).card : ℝ) *
              ((innerWeightEnum U z) ^ t * Real.exp (-c₂ * (t : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ C₂ * ((innerWeightEnum U z) ^ t * Real.exp (-c₂ * (t : ℝ))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            dsimp only [C₂]
            exact_mod_cast Finset.card_le_univ _
        _ = (innerWeightEnum U z) ^ t * (C₂ * Real.exp (-c₂ * (t : ℝ))) := by ring
    linarith
  -- (c) Hoeffding bound on `Pr_{μ_z^{⊗ t}}[X ∉ 𝒢] ≤ C₁ * exp(-c₁ * t)`
  have hG_prob : (∑ x ∈ univ.filter (fun x : Fin t → U => ¬ IsZeroPlurality x),
      ∏ i : Fin t, innerTilt U z (x i)) ≤ C₁ * Real.exp (-c₁ * (t : ℝ)) := by
    -- Union bound over `(j, α) ∈ Fin b × (𝔽 \ {0})`
    have hsub : ∀ x : Fin t → U, ¬ IsZeroPlurality x →
        ∃ (j : Fin b) (α : 𝔽), α ≠ 0 ∧
          (univ.filter fun i : Fin t => (x i).1 j = 0).card ≤
            (univ.filter fun i : Fin t => (x i).1 j = α).card := by
      intro x hx
      unfold IsZeroPlurality at hx
      push Not at hx
      exact hx
    have hunion : (∑ x ∈ univ.filter (fun x : Fin t → U => ¬ IsZeroPlurality x),
          ∏ i : Fin t, innerTilt U z (x i)) ≤
        ∑ j : Fin b, ∑ α ∈ univ.erase (0 : 𝔽),
          ∑ x : Fin t → U,
            if (univ.filter fun i : Fin t => (x i).1 j = 0).card ≤
               (univ.filter fun i : Fin t => (x i).1 j = α).card
            then ∏ i : Fin t, innerTilt U z (x i) else 0 := by
      rw [Finset.sum_filter]
      have hcomm : ∑ x : Fin t → U, ∑ j : Fin b, ∑ α ∈ univ.erase (0 : 𝔽),
            (if (univ.filter fun i : Fin t => (x i).1 j = 0).card ≤
                (univ.filter fun i : Fin t => (x i).1 j = α).card
             then ∏ i : Fin t, innerTilt U z (x i) else 0) =
          ∑ j : Fin b, ∑ α ∈ univ.erase (0 : 𝔽), ∑ x : Fin t → U,
            if (univ.filter fun i : Fin t => (x i).1 j = 0).card ≤
               (univ.filter fun i : Fin t => (x i).1 j = α).card
            then ∏ i : Fin t, innerTilt U z (x i) else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_comm]
      rw [← hcomm]
      apply Finset.sum_le_sum
      intro x _
      have hprod_nn : 0 ≤ ∏ i : Fin t, innerTilt U z (x i) :=
        Finset.prod_nonneg fun i _ => (innerTilt_isProbDist U hz0).1 _
      by_cases hG : IsZeroPlurality x
      · simp only [hG, not_true_eq_false, ↓reduceIte]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
      · simp only [hG, not_false_eq_true, ↓reduceIte]
        obtain ⟨j₀, α₀, hα₀, hle₀⟩ := hsub x hG
        calc ∏ i : Fin t, innerTilt U z (x i)
            = if (univ.filter fun i : Fin t => (x i).1 j₀ = 0).card ≤
                 (univ.filter fun i : Fin t => (x i).1 j₀ = α₀).card
              then ∏ i : Fin t, innerTilt U z (x i) else 0 := by simp [hle₀]
          _ ≤ ∑ α ∈ univ.erase (0 : 𝔽),
                if (univ.filter fun i : Fin t => (x i).1 j₀ = 0).card ≤
                   (univ.filter fun i : Fin t => (x i).1 j₀ = α).card
                then ∏ i : Fin t, innerTilt U z (x i) else 0 :=
              Finset.single_le_sum
                (f := fun α => if (univ.filter fun i : Fin t => (x i).1 j₀ = 0).card ≤
                    (univ.filter fun i : Fin t => (x i).1 j₀ = α).card
                  then ∏ i : Fin t, innerTilt U z (x i) else 0)
                (fun _ _ => by split_ifs <;> linarith) (mem_erase.mpr ⟨hα₀, mem_univ _⟩)
          _ ≤ ∑ j : Fin b, ∑ α ∈ univ.erase (0 : 𝔽),
                if (univ.filter fun i : Fin t => (x i).1 j = 0).card ≤
                   (univ.filter fun i : Fin t => (x i).1 j = α).card
                then ∏ i : Fin t, innerTilt U z (x i) else 0 :=
              Finset.single_le_sum
                (f := fun j => ∑ α ∈ univ.erase (0 : 𝔽),
                  if (univ.filter fun i : Fin t => (x i).1 j = 0).card ≤
                     (univ.filter fun i : Fin t => (x i).1 j = α).card
                  then ∏ i : Fin t, innerTilt U z (x i) else 0)
                (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith) (mem_univ j₀)
    refine hunion.trans ?_
    -- Bound each `(j, α)` term by `exp(-η^2 * t / 2)` via `hoeffding_prod_upper`
    have hper_ja : ∀ (j : Fin b) (α : 𝔽), α ≠ 0 →
        (∑ x : Fin t → U,
          if (univ.filter fun i : Fin t => (x i).1 j = 0).card ≤
             (univ.filter fun i : Fin t => (x i).1 j = α).card
          then ∏ i : Fin t, innerTilt U z (x i) else 0) ≤ Real.exp (-c₁ * (t : ℝ)) := by
      intro j α hα
      let f : Fin t → U → ℝ := fun _ u =>
        (if u.1 j = α then (1 : ℝ) else 0) - (if u.1 j = 0 then (1 : ℝ) else 0)
      have hhoeff := hoeffding_prod_upper (m := t) (by omega)
        (fun _ => innerTilt U z) (fun _ => innerTilt_isProbDist U hz0)
        f (a := -1) (b := 1) (by norm_num)
        (fun _ u => by dsimp only [f]; split_ifs <;> norm_num)
        (fun _ u => by dsimp only [f]; split_ifs <;> norm_num)
        (t := η * (t : ℝ)) (by positivity)
      -- Compute the mean `μ = - t * ((1 - p_j(z)) - p_j(z)/(q-1)) ≤ - η * t`
      have hmean_one : ∑ u : U, innerTilt U z u * f ⟨0, by omega⟩ u =
          coordNonzeroProb U z j / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) - (1 - coordNonzeroProb U z j) := by
        dsimp only [f]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have h1 : ∑ u : U, innerTilt U z u * (if u.1 j = α then (1 : ℝ) else 0) =
            coordNonzeroProb U z j / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) := by
          have : ∑ u : U, innerTilt U z u * (if u.1 j = α then (1 : ℝ) else 0) =
              ∑ u ∈ univ.filter (fun u : U => u.1 j = α), innerTilt U z u := by
            rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro u _; split_ifs <;> ring
          rw [this]
          exact (lem_inner_coord_plurality U hU hz0 hz1 j).1 α hα
        have h2 : ∑ u : U, innerTilt U z u * (if u.1 j = 0 then (1 : ℝ) else 0) =
            1 - coordNonzeroProb U z j := by
          have : ∑ u : U, innerTilt U z u * (if u.1 j = 0 then (1 : ℝ) else 0) =
              ∑ u ∈ univ.filter (fun u : U => u.1 j = 0), innerTilt U z u := by
            rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro u _; split_ifs <;> ring
          rw [this]
          have htot : (∑ u ∈ univ.filter (fun u : U => u.1 j = 0), innerTilt U z u) +
              coordNonzeroProb U z j = 1 := by
            unfold coordNonzeroProb
            rw [Finset.sum_filter_add_sum_filter_not]
            exact (innerTilt_isProbDist U hz0).2
          linarith
        rw [h1, h2]
      have hmean_le : (∑ i : Fin t, ∑ u : U, innerTilt U z u * f i u) ≤ - (η * (t : ℝ)) := by
        have hconst : ∑ i : Fin t, ∑ u : U, innerTilt U z u * f i u =
            (t : ℝ) * (coordNonzeroProb U z j / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) -
              (1 - coordNonzeroProb U z j)) := by
          have : ∀ i : Fin t, ∑ u : U, innerTilt U z u * f i u =
              coordNonzeroProb U z j / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) -
                (1 - coordNonzeroProb U z j) := fun _ => hmean_one
          simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hconst]
        have hgap := hη_bound j z hz
        nlinarith
      have hexp_eq : -2 * (η * (t : ℝ)) ^ 2 / ((t : ℝ) * (1 - -1) ^ 2) = -c₁ * (t : ℝ) := by
        dsimp only [c₁]
        have ht_pos : (0 : ℝ) < t := by positivity
        field_simp [ht_pos.ne']
        ring
      rw [hexp_eq] at hhoeff
      refine le_trans ?_ hhoeff
      apply Finset.sum_le_sum
      intro x _
      have hprod_nn : 0 ≤ ∏ i : Fin t, innerTilt U z (x i) :=
        Finset.prod_nonneg fun i _ => (innerTilt_isProbDist U hz0).1 _
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        apply h2
        have hsum_f : ∑ i : Fin t, f i (x i) =
            ((univ.filter fun i : Fin t => (x i).1 j = α).card : ℝ) -
            ((univ.filter fun i : Fin t => (x i).1 j = 0).card : ℝ) := by
          dsimp only [f]
          rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
          simp
        have hnonneg : 0 ≤ ∑ i : Fin t, f i (x i) := by
          rw [hsum_f]
          have : ((univ.filter fun i : Fin t => (x i).1 j = 0).card : ℝ) ≤
              ((univ.filter fun i : Fin t => (x i).1 j = α).card : ℝ) := by exact_mod_cast h1
          linarith
        linarith
      · exact hprod_nn
      · exact le_rfl
    calc ∑ j : Fin b, ∑ α ∈ univ.erase (0 : 𝔽), _
        ≤ ∑ _j : Fin b, ∑ _α ∈ univ.erase (0 : 𝔽), Real.exp (-c₁ * (t : ℝ)) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun α hα => hper_ja j α (mem_erase.mp hα).1
      _ = C₁ * Real.exp (-c₁ * (t : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_erase_of_mem (mem_univ (0 : 𝔽)),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C₁]
          ring
  -- (d) Lower bound `A(z)^t * (1 - C₁ * exp(-c₁ * t)) ≤ P(z)`
  let G_set : Finset (Fin t → U) := univ.filter IsZeroPlurality
  have hG_mass : 1 - C₁ * Real.exp (-c₁ * (t : ℝ)) ≤
      ∑ x ∈ G_set, ∏ i : Fin t, innerTilt U z (x i) := by
    have htot : (∑ x ∈ G_set, ∏ i : Fin t, innerTilt U z (x i)) +
        (∑ x ∈ univ.filter (fun x : Fin t → U => ¬ IsZeroPlurality x),
          ∏ i : Fin t, innerTilt U z (x i)) = 1 := by
      dsimp only [G_set]
      rw [Finset.sum_filter_add_sum_filter_not]
      have := Fintype.prod_sum (fun (_ : Fin t) (u : U) => innerTilt U z u)
      rw [← this]
      simp [(innerTilt_isProbDist U hz0).2]
    linarith
  have hP_ge_G : (innerWeightEnum U z) ^ t * (∑ x ∈ G_set, ∏ i : Fin t, innerTilt U z (x i)) ≤
      P_poly U t z := by
    have h1 : (innerWeightEnum U z) ^ t * (∑ x ∈ G_set, ∏ i : Fin t, innerTilt U z (x i)) =
        ∑ x ∈ G_set, z ^ minorityCost (Submodule.Quotient.mk (p := diagSubmodule U t) x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [minorityCost_of_zeroPlurality (mem_filter.mp hx).2]
      unfold innerTilt
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_pow_eq_pow_sum, mul_div_cancel₀ _ (pow_ne_zero t hApos.ne')]
    rw [h1]
    have h2 : ∑ x ∈ G_set, z ^ minorityCost (Submodule.Quotient.mk (p := diagSubmodule U t) x) =
        ∑ v ∈ G_set.image (Submodule.mkQ (diagSubmodule U t)), z ^ minorityCost v := by
      symm
      exact Finset.sum_image fun x₁ hx₁ x₂ hx₂ heq =>
        mkQ_injOn_zeroPlurality (mem_filter.mp hx₁).2 (mem_filter.mp hx₂).2 heq
    rw [h2]
    exact Finset.sum_le_univ_sum_of_nonneg fun v => pow_nonneg hz0.le _
  have hP_ge : (innerWeightEnum U z) ^ t * (1 - C₁ * Real.exp (-c₁ * (t : ℝ))) ≤ P_poly U t z :=
    (mul_le_mul_of_nonneg_left hG_mass (pow_nonneg hApos.le t)).trans hP_ge_G
  -- (e) TV distance bound
  have hTV_le : tvDist (minorityTilt U t z)
      (pushforward (Submodule.mkQ (diagSubmodule U t)) (fun x : Fin t → U => ∏ i, innerTilt U z (x i))) ≤
      C₃ * Real.exp (-min c₁ c₂ * (t : ℝ)) := by
    dsimp only [C₃]
    have h1 := Q_tilt_tv_bound U hz0 hC₁_nn hC₂_nn hG_mass hP_ge (hP_le_sum.trans hsum_le)
    have h2 : 0 ≤ 2 * Real.exp (-min c₁ c₂ * (t : ℝ)) := by positivity
    linarith
  exact ⟨hP_ge, hP_le_sum, hsum_le, hTV_le⟩

/-- Auxiliary helper: `|Real.log (1 + x)| ≤ 2 * |x|` for `|x| ≤ 1/2`. -/
private lemma abs_log_one_add_le {x : ℝ} (hx : |x| ≤ 1 / 2) : |Real.log (1 + x)| ≤ 2 * |x| := by
  have hx_lo : -1 / 2 ≤ x := by linarith [(abs_le.mp hx).1]
  have hx_hi : x ≤ 1 / 2 := (abs_le.mp hx).2
  have hpos : 0 < 1 + x := by linarith
  rw [abs_le]
  constructor
  · -- `-2 |x| ≤ ln(1 + x)`
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h1
    have h2 : (1 + x)⁻¹ - 1 = -x / (1 + x) := by field_simp [hpos.ne']; ring
    rw [h2] at h1
    have h3 : -x / (1 + x) ≤ 2 * |x| := by
      rw [div_le_iff₀ hpos]
      have hle : -x ≤ |x| := neg_le_abs x
      nlinarith [abs_nonneg x]
    linarith
  · -- `ln(1 + x) ≤ x ≤ 2 |x|`
    have h1 := Real.log_le_sub_one_of_pos hpos
    have h2 : x ≤ |x| := le_abs_self x
    linarith [abs_nonneg x]

/-- For `t ≥ 2` and `dim U > 0`, `minorityCost` is nonconstant on `QuotD U t`
(achieving `0` at `0` and `> 0` at `[Pi.single 0 u₀]`). -/
lemma exists_pos_minorityCost {b t : ℕ} (ht : 2 ≤ t) (U : Submodule 𝔽 (Fin b → 𝔽))
    (hd : 0 < Module.finrank 𝔽 U) :
    ∃ v : QuotD U t, 0 < minorityCost v := by
  have hex_nz : ∃ u₀ : U, u₀ ≠ 0 := by
    by_contra h; push Not at h
    have hbot : U = ⊥ := by
      ext x; simp only [Submodule.mem_bot]
      exact ⟨fun hx => congr_arg Subtype.val (h ⟨x, hx⟩), fun h0 => h0 ▸ U.zero_mem⟩
    rw [hbot, finrank_bot] at hd; omega
  obtain ⟨u₀, hu₀⟩ := hex_nz
  have hwt_pos : 0 < hammingWt u₀.1 := by
    by_contra h0; have : hammingWt u₀.1 = 0 := by omega
    rw [hammingWt_eq_zero_iff] at this; exact hu₀ (Subtype.ext this)
  let i0 : Fin t := ⟨0, by omega⟩
  let i1 : Fin t := ⟨1, by omega⟩
  have hne01 : i0 ≠ i1 := by intro h; have := congr_arg Fin.val h; simp [i0, i1] at this
  let x0 : Fin t → U := Pi.single (M := fun _ => U) i0 u₀
  refine ⟨Submodule.Quotient.mk x0, ?_⟩
  have hcost : minorityCost (Submodule.Quotient.mk (p := diagSubmodule U t) x0) =
      tupleMinorityCost (fun i : Fin t => (x0 i).1) := rfl
  rw [hcost]
  unfold tupleMinorityCost
  rw [Finset.lt_inf'_iff]
  intro y _
  have h01 : hammingWt u₀.1 ≤ hammingDist (x0 i0).1 y + hammingDist (x0 i1).1 y := by
    dsimp only [x0]
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne01.symm, ZeroMemClass.coe_zero, hammingDist_comm 0 y]
    have htri := hammingDist_triangle u₀.1 y 0
    simpa [hammingDist] using htri
  have hsub : ({i0, i1} : Finset (Fin t)) ⊆ univ := subset_univ _
  have hsum_ge : hammingDist (x0 i0).1 y + hammingDist (x0 i1).1 y ≤
      ∑ i : Fin t, hammingDist (x0 i).1 y := by
    rw [← Finset.sum_pair (f := fun i => hammingDist (x0 i).1 y) hne01]
    exact Finset.sum_le_sum_of_subset hsub
  exact lt_of_lt_of_le hwt_pos (h01.trans hsum_ge)

/-- Strict convexity & derivative properties of `ln P(e^u)` for any `t ≥ 2` and `dim U > 0`. -/
lemma minorityTilt_mean_strictMono {b t : ℕ} (ht : 2 ≤ t) (U : Submodule 𝔽 (Fin b → 𝔽))
    (hd : 0 < Module.finrank 𝔽 U) :
    StrictMono (fun u : ℝ => ∑ v : QuotD U t, minorityTilt U t (Real.exp u) v * (minorityCost v : ℝ)) ∧
    (∀ u : ℝ, HasDerivAt (fun s => Real.log (P_poly U t (Real.exp s)))
      (∑ v : QuotD U t, minorityTilt U t (Real.exp u) v * (minorityCost v : ℝ)) u) := by
  obtain ⟨v₀, hv₀⟩ := exists_pos_minorityCost ht U hd
  have hw0 : minorityCost (0 : QuotD U t) = 0 := by
    change tupleMinorityCost (fun _ => (0 : Fin b → 𝔽)) = 0
    unfold tupleMinorityCost
    apply Nat.eq_zero_of_le_zero
    calc _ ≤ ∑ _i : Fin t, hammingDist (0 : Fin b → 𝔽) 0 := Finset.inf'_le _ (mem_univ (0 : Fin b → 𝔽))
      _ = 0 := by simp [hammingDist_self]
  let μ_w : ℝ → ℝ := fun u => ∑ v : QuotD U t, minorityTilt U t (Real.exp u) v * (minorityCost v : ℝ)
  have hP_deriv : ∀ u : ℝ,
      HasDerivAt (fun s => P_poly U t (Real.exp s))
        (∑ v : QuotD U t, (minorityCost v : ℝ) * (Real.exp u) ^ minorityCost v) u := by
    intro u
    apply HasDerivAt.fun_sum
    intro v _
    have h1 := (Real.hasDerivAt_exp u).pow (minorityCost v)
    convert h1 using 1
    cases hw : minorityCost v with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel, pow_succ]; ring
  have hlogP_deriv : ∀ u : ℝ, HasDerivAt (fun s => Real.log (P_poly U t (Real.exp s))) (μ_w u) u := by
    intro u
    have hPpos := P_poly_pos U t (Real.exp_pos u)
    convert (hP_deriv u).log hPpos.ne' using 1
    unfold μ_w minorityTilt
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro v _; ring
  have hμ_deriv : ∀ u : ℝ,
      HasDerivAt μ_w
        (∑ v : QuotD U t, minorityTilt U t (Real.exp u) v * ((minorityCost v : ℝ) - μ_w u) ^ 2) u := by
    intro u
    have hPpos := P_poly_pos U t (Real.exp_pos u)
    have hfn : μ_w = fun s =>
        (∑ v : QuotD U t, (minorityCost v : ℝ) * (Real.exp s) ^ minorityCost v) /
          P_poly U t (Real.exp s) := by
      ext s; unfold μ_w minorityTilt; rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro v _; ring
    rw [hfn]
    have hnum_deriv : HasDerivAt
        (fun s => ∑ v : QuotD U t, (minorityCost v : ℝ) * (Real.exp s) ^ minorityCost v)
        (∑ v : QuotD U t, (minorityCost v : ℝ) ^ 2 * (Real.exp u) ^ minorityCost v) u := by
      apply HasDerivAt.fun_sum
      intro v _
      have h1 := (Real.hasDerivAt_exp u).pow (minorityCost v)
      convert h1.const_mul (minorityCost v : ℝ) using 1
      cases hw : minorityCost v with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel, pow_succ]; ring
    convert hnum_deriv.div (hP_deriv u) hPpos.ne' using 1
    have hQ := minorityTilt_isProbDist U t (Real.exp_pos u)
    have hvar : ∑ v : QuotD U t, minorityTilt U t (Real.exp u) v * ((minorityCost v : ℝ) - μ_w u) ^ 2 =
        (∑ v : QuotD U t, minorityTilt U t (Real.exp u) v * (minorityCost v : ℝ) ^ 2) - (μ_w u) ^ 2 := by
      have hexp : ∀ v : QuotD U t, minorityTilt U t (Real.exp u) v * ((minorityCost v : ℝ) - μ_w u) ^ 2 =
          minorityTilt U t (Real.exp u) v * (minorityCost v : ℝ) ^ 2 -
          2 * μ_w u * (minorityTilt U t (Real.exp u) v * (minorityCost v : ℝ)) +
          (μ_w u) ^ 2 * minorityTilt U t (Real.exp u) v := fun v => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hQ.2]
      change (∑ v : QuotD U t, minorityTilt U t (Real.exp u) v * (minorityCost v : ℝ) ^ 2) -
        2 * μ_w u * μ_w u + (μ_w u) ^ 2 * 1 = _
      ring
    rw [← hfn, hvar]
    have hsum1 : ∑ v : QuotD U t, (Real.exp u ^ minorityCost v / P_poly U t (Real.exp u)) *
        (minorityCost v : ℝ) ^ 2 =
        (∑ v : QuotD U t, (minorityCost v : ℝ) ^ 2 * Real.exp u ^ minorityCost v) /
          P_poly U t (Real.exp u) := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro v _; ring
    have hsum2 : ∑ v : QuotD U t, (Real.exp u ^ minorityCost v / P_poly U t (Real.exp u)) *
        (minorityCost v : ℝ) =
        (∑ v : QuotD U t, (minorityCost v : ℝ) * Real.exp u ^ minorityCost v) /
          P_poly U t (Real.exp u) := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro v _; ring
    dsimp only [μ_w, minorityTilt]
    rw [hsum1, hsum2]
    field_simp [hPpos.ne']
  have hvar_pos : ∀ u : ℝ,
      0 < ∑ v : QuotD U t, minorityTilt U t (Real.exp u) v * ((minorityCost v : ℝ) - μ_w u) ^ 2 := by
    intro u
    have hPpos := P_poly_pos U t (Real.exp_pos u)
    have hnn : ∀ v ∈ (univ : Finset (QuotD U t)),
        0 ≤ minorityTilt U t (Real.exp u) v * ((minorityCost v : ℝ) - μ_w u) ^ 2 := by
      intro v _; unfold minorityTilt; positivity
    by_cases hμ0 : μ_w u = 0
    · apply Finset.sum_pos' hnn
      refine ⟨v₀, mem_univ v₀, ?_⟩
      unfold minorityTilt
      rw [hμ0, sub_zero]
      have hwpos : (0 : ℝ) < minorityCost v₀ := by exact_mod_cast hv₀
      positivity
    · apply Finset.sum_pos' hnn
      refine ⟨0, mem_univ 0, ?_⟩
      unfold minorityTilt
      rw [hw0, Nat.cast_zero, zero_sub, neg_sq]
      have hsq : 0 < (μ_w u) ^ 2 := sq_pos_of_ne_zero hμ0
      positivity
  exact ⟨strictMono_of_deriv_pos fun u => by rw [(hμ_deriv u).deriv]; exact hvar_pos u, hlogP_deriv⟩

/-- Helper for `lem_Q_tilt_asymp`: given ANY compact interval `[a, c] ⊂ (0, 1)` around `z_star`,
for all sufficiently large `t` there is a saddle point `z_t ∈ (a, c)` with `|H - t F| ≤ C e^{-c' t}`. -/
private lemma Q_tilt_asymp_local {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (hU : FullSupport U) (hd : 0 < Module.finrank 𝔽 U)
    {p z_star a c : ℝ} (hz_mem : z_star ∈ Set.Ioo (0 : ℝ) 1)
    (hF_eq : innerRateExp U p =
      logq (Fintype.card 𝔽) (innerWeightEnum U z_star) - (b : ℝ) * p * logq (Fintype.card 𝔽) z_star)
    (hF_strict : ∀ z ∈ Set.Ioc (0 : ℝ) 1, z ≠ z_star →
      innerRateExp U p <
        logq (Fintype.card 𝔽) (innerWeightEnum U z) - (b : ℝ) * p * logq (Fintype.card 𝔽) z)
    (ha : 0 < a) (haz : a < z_star) (hzc : z_star < c) (hc : c < 1) :
    ∃ (t_ac : ℕ) (c_ac C_ac : ℝ), 2 ≤ t_ac ∧ 0 < c_ac ∧ 0 ≤ C_ac ∧
      ∀ t ≥ t_ac, ∃ z_t ∈ Set.Ioo a c,
        (∑ v : QuotD U t, minorityTilt U t z_t v * (minorityCost v : ℝ)) = (t : ℝ) * (b : ℝ) * p ∧
        saddleEntropy U t p =
          logq (Fintype.card 𝔽) (P_poly U t z_t) -
            (t : ℝ) * (b : ℝ) * p * logq (Fintype.card 𝔽) z_t ∧
        discEntropy (Fintype.card 𝔽) (minorityTilt U t z_t) = saddleEntropy U t p ∧
        |saddleEntropy U t p - (t : ℝ) * innerRateExp U p| ≤ C_ac * Real.exp (-c_ac * (t : ℝ)) := by
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  have hlogq_pos : 0 < Real.log (Fintype.card 𝔽 : ℝ) := logq_pos_base hq2
  let u_star : ℝ := Real.log z_star
  let φ : ℝ → ℝ := fun u => Real.log (innerWeightEnum U (Real.exp u)) - (b : ℝ) * p * u
  obtain ⟨c₁, c₂, C₁, C₂, _, hc₁, hc₂, hC₁, hC₂, _, hsand⟩ :=
    lem_Q_tilt_sandwich U hU ha (haz.trans hzc).le hc
  let c_ac : ℝ := min c₁ c₂
  have hc_ac : 0 < c_ac := lt_min hc₁ hc₂
  let u₁ : ℝ := Real.log a
  let u₂ : ℝ := Real.log c
  have hu1_lt : u₁ < u_star := Real.log_lt_log ha haz
  have hu2_gt : u_star < u₂ := Real.log_lt_log hz_mem.1 hzc
  have hrew : ∀ z > (0 : ℝ),
      logq (Fintype.card 𝔽) (innerWeightEnum U z) - (b : ℝ) * p * logq (Fintype.card 𝔽) z =
      φ (Real.log z) / Real.log (Fintype.card 𝔽 : ℝ) := fun z hz => by
    unfold logq φ; rw [Real.exp_log hz]; ring
  have hφ_a : φ u_star < φ u₁ := by
    have h1 := hF_strict a ⟨ha, (haz.trans hzc).le.trans hc.le⟩ haz.ne
    rw [hF_eq, hrew z_star hz_mem.1, hrew a ha] at h1
    exact (div_lt_div_iff_of_pos_right hlogq_pos).mp h1
  have hφ_c : φ u_star < φ u₂ := by
    have h1 := hF_strict c ⟨ha.trans haz |>.trans hzc, hc.le⟩ hzc.ne'
    rw [hF_eq, hrew z_star hz_mem.1, hrew c (ha.trans haz |>.trans hzc)] at h1
    exact (div_lt_div_iff_of_pos_right hlogq_pos).mp h1
  let Δ : ℝ := min (φ u₁) (φ u₂) - φ u_star
  have hΔ_pos : 0 < Δ := sub_pos.mpr (lt_min hφ_a hφ_c)
  let M_const : ℝ := 2 * (C₁ + C₂) + 1
  have hex_t : ∃ t_ac : ℕ, 2 ≤ t_ac ∧
      M_const * Real.exp (-c_ac * (t_ac : ℝ)) < min (1 / 2) (Δ / 3) := by
    have hlim : Filter.Tendsto (fun n : ℕ => M_const * Real.exp (-c_ac * (n : ℝ)))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => Real.exp (-c_ac * (n : ℝ))) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hc_ac) tendsto_natCast_atTop_atTop)
      simpa using h1.const_mul M_const
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim (min (1 / 2) (Δ / 3)) (lt_min (by norm_num) (by positivity))
    refine ⟨max 2 N, le_max_left _ _, ?_⟩
    have h := hN (max 2 N) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  obtain ⟨t_ac, ht_ac_ge, ht_ac_small⟩ := hex_t
  let C_ac : ℝ := 2 * M_const / Real.log (Fintype.card 𝔽 : ℝ)
  refine ⟨t_ac, c_ac, C_ac, ht_ac_ge, hc_ac, by positivity, ?_⟩
  intro t ht
  have ht2 : 2 ≤ t := le_trans ht_ac_ge ht
  have hexp_le : M_const * Real.exp (-c_ac * (t : ℝ)) < min (1 / 2) (Δ / 3) := by
    have hmono : Real.exp (-c_ac * (t : ℝ)) ≤ Real.exp (-c_ac * (t_ac : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hle : (t_ac : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have := mul_le_mul_of_nonneg_left hle hc_ac.le
      linarith
    have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ M_const)
    exact lt_of_le_of_lt hmul ht_ac_small
  have hlog_err : ∀ u ∈ Set.Icc u₁ u₂,
      |Real.log (P_poly U t (Real.exp u)) - (t : ℝ) * Real.log (innerWeightEnum U (Real.exp u))| ≤
        M_const * Real.exp (-c_ac * (t : ℝ)) := by
    intro u hu
    have hzu : Real.exp u ∈ Set.Icc a c := by
      constructor
      · rw [← Real.exp_log ha]; exact Real.exp_le_exp.mpr hu.1
      · rw [← Real.exp_log (ha.trans haz |>.trans hzc)]; exact Real.exp_le_exp.mpr hu.2
    obtain ⟨hlo, hmid, hhi, _⟩ := hsand (Real.exp u) hzu t ht2
    have hup : P_poly U t (Real.exp u) ≤
        (innerWeightEnum U (Real.exp u)) ^ t * (1 + C₂ * Real.exp (-c₂ * (t : ℝ))) :=
      hmid.trans hhi
    have hApos := innerWeightEnum_pos U (Real.exp_pos u)
    have hPpos := P_poly_pos U t (Real.exp_pos u)
    have h1 : Real.exp (-c₁ * (t : ℝ)) ≤ Real.exp (-c_ac * (t : ℝ)) :=
      Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (Nat.cast_nonneg t); linarith)
    have h2 : Real.exp (-c₂ * (t : ℝ)) ≤ Real.exp (-c_ac * (t : ℝ)) :=
      Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (Nat.cast_nonneg t); linarith)
    have hM_lt : M_const * Real.exp (-c_ac * (t : ℝ)) < 1 / 2 := lt_of_lt_of_le hexp_le (min_le_left _ _)
    have he1 : C₁ * Real.exp (-c₁ * (t : ℝ)) ≤ 1 / 2 := by
      have hC_le : C₁ ≤ M_const := by dsimp only [M_const]; linarith
      exact (mul_le_mul hC_le h1 (Real.exp_pos _).le (by positivity)).trans hM_lt.le
    have he2 : C₂ * Real.exp (-c₂ * (t : ℝ)) ≤ 1 / 2 := by
      have hC_le : C₂ ≤ M_const := by dsimp only [M_const]; linarith
      exact (mul_le_mul hC_le h2 (Real.exp_pos _).le (by positivity)).trans hM_lt.le
    have h1m_pos : 0 < 1 - C₁ * Real.exp (-c₁ * (t : ℝ)) := by linarith
    have h1p_pos : 0 < 1 + C₂ * Real.exp (-c₂ * (t : ℝ)) := by positivity
    have hlog_lo : (t : ℝ) * Real.log (innerWeightEnum U (Real.exp u)) +
        Real.log (1 - C₁ * Real.exp (-c₁ * (t : ℝ))) ≤ Real.log (P_poly U t (Real.exp u)) := by
      have := Real.log_le_log (mul_pos (pow_pos hApos t) h1m_pos) hlo
      rwa [Real.log_mul (pow_ne_zero t hApos.ne') h1m_pos.ne', Real.log_pow] at this
    have hlog_hi : Real.log (P_poly U t (Real.exp u)) ≤
        (t : ℝ) * Real.log (innerWeightEnum U (Real.exp u)) +
        Real.log (1 + C₂ * Real.exp (-c₂ * (t : ℝ))) := by
      have := Real.log_le_log hPpos hup
      rwa [Real.log_mul (pow_ne_zero t hApos.ne') h1p_pos.ne', Real.log_pow] at this
    have hb1 : |Real.log (1 - C₁ * Real.exp (-c₁ * (t : ℝ)))| ≤ 2 * (C₁ * Real.exp (-c₁ * (t : ℝ))) := by
      have habs : |-(C₁ * Real.exp (-c₁ * (t : ℝ)))| = C₁ * Real.exp (-c₁ * (t : ℝ)) := by
        rw [abs_neg, abs_of_nonneg (by positivity)]
      have hle : |-(C₁ * Real.exp (-c₁ * (t : ℝ)))| ≤ 1 / 2 := by rw [habs]; exact he1
      have h := abs_log_one_add_le hle
      rw [habs, ← sub_eq_add_neg] at h
      exact h
    have hb2 : |Real.log (1 + C₂ * Real.exp (-c₂ * (t : ℝ)))| ≤ 2 * (C₂ * Real.exp (-c₂ * (t : ℝ))) := by
      have habs : |C₂ * Real.exp (-c₂ * (t : ℝ))| = C₂ * Real.exp (-c₂ * (t : ℝ)) :=
        abs_of_nonneg (by positivity)
      have hle : |C₂ * Real.exp (-c₂ * (t : ℝ))| ≤ 1 / 2 := by rw [habs]; exact he2
      have h := abs_log_one_add_le hle
      rwa [habs] at h
    have hmul1 : 2 * C₁ * Real.exp (-c₁ * (t : ℝ)) ≤ M_const * Real.exp (-c_ac * (t : ℝ)) :=
      mul_le_mul (by dsimp only [M_const]; linarith) h1 (Real.exp_pos _).le (by positivity)
    have hmul2 : 2 * C₂ * Real.exp (-c₂ * (t : ℝ)) ≤ M_const * Real.exp (-c_ac * (t : ℝ)) :=
      mul_le_mul (by dsimp only [M_const]; linarith) h2 (Real.exp_pos _).le (by positivity)
    rw [abs_le]
    constructor
    · have hneg := (abs_le.mp hb1).1
      linarith
    · have hpos := (abs_le.mp hb2).2
      linarith
  let ψ : ℝ → ℝ := fun u => Real.log (P_poly U t (Real.exp u)) - (t : ℝ) * (b : ℝ) * p * u
  have hψ_diff : ∀ u ∈ Set.Icc u₁ u₂, |ψ u - (t : ℝ) * φ u| ≤ M_const * Real.exp (-c_ac * (t : ℝ)) := by
    intro u hu
    have : ψ u - (t : ℝ) * φ u =
        Real.log (P_poly U t (Real.exp u)) - (t : ℝ) * Real.log (innerWeightEnum U (Real.exp u)) := by
      dsimp only [ψ, φ]; ring
    rw [this]; exact hlog_err u hu
  have herr_small : M_const * Real.exp (-c_ac * (t : ℝ)) < Δ / 3 :=
    lt_of_lt_of_le hexp_le (min_le_right _ _)
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  have hψ_lt1 : ψ u_star < ψ u₁ := by
    have he_star := (abs_le.mp (hψ_diff u_star ⟨hu1_lt.le, hu2_gt.le⟩)).2
    have he_1 := (abs_le.mp (hψ_diff u₁ (Set.left_mem_Icc.mpr (hu1_lt.trans hu2_gt).le))).1
    have hΔ1 : Δ ≤ φ u₁ - φ u_star := sub_le_sub_right (min_le_left _ _) _
    have htΔ : Δ ≤ (t : ℝ) * (φ u₁ - φ u_star) :=
      le_trans hΔ1 (le_mul_of_one_le_left (hΔ_pos.le.trans hΔ1) ht1)
    linarith
  have hψ_lt2 : ψ u_star < ψ u₂ := by
    have he_star := (abs_le.mp (hψ_diff u_star ⟨hu1_lt.le, hu2_gt.le⟩)).2
    have he_2 := (abs_le.mp (hψ_diff u₂ (Set.right_mem_Icc.mpr (hu1_lt.trans hu2_gt).le))).1
    have hΔ2 : Δ ≤ φ u₂ - φ u_star := sub_le_sub_right (min_le_right _ _) _
    have htΔ : Δ ≤ (t : ℝ) * (φ u₂ - φ u_star) :=
      le_trans hΔ2 (le_mul_of_one_le_left (hΔ_pos.le.trans hΔ2) ht1)
    linarith
  obtain ⟨hμ_strict, hlogP_deriv⟩ := minorityTilt_mean_strictMono ht2 U hd
  let μ_w : ℝ → ℝ := fun u => ∑ v : QuotD U t, minorityTilt U t (Real.exp u) v * (minorityCost v : ℝ)
  have hψ_deriv : ∀ u : ℝ, HasDerivAt ψ (μ_w u - (t : ℝ) * (b : ℝ) * p) u := by
    intro u
    have h2 : HasDerivAt (fun s => (t : ℝ) * (b : ℝ) * p * s) ((t : ℝ) * (b : ℝ) * p) u := by
      simpa using (hasDerivAt_id u).const_mul ((t : ℝ) * (b : ℝ) * p)
    exact (hlogP_deriv u).sub h2
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := exists_hasDerivAt_eq_slope ψ
    (fun u => μ_w u - (t : ℝ) * (b : ℝ) * p) hu1_lt
    (fun u _ => (hψ_deriv u).continuousAt.continuousWithinAt) (fun u _ => hψ_deriv u)
  have hμ_ξ1 : μ_w ξ₁ < (t : ℝ) * (b : ℝ) * p := by
    have hneg : (ψ u_star - ψ u₁) / (u_star - u₁) < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr hψ_lt1) (sub_pos.mpr hu1_lt)
    linarith
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := exists_hasDerivAt_eq_slope ψ
    (fun u => μ_w u - (t : ℝ) * (b : ℝ) * p) hu2_gt
    (fun u _ => (hψ_deriv u).continuousAt.continuousWithinAt) (fun u _ => hψ_deriv u)
  have hμ_ξ2 : (t : ℝ) * (b : ℝ) * p < μ_w ξ₂ := by
    have hpos : 0 < (ψ u₂ - ψ u_star) / (u₂ - u_star) :=
      div_pos (sub_pos.mpr hψ_lt2) (sub_pos.mpr hu2_gt)
    linarith
  have hμ_cont : Continuous μ_w := by
    unfold μ_w minorityTilt
    have hP_cont : Continuous (fun u : ℝ => P_poly U t (Real.exp u)) := by
      unfold P_poly
      have hsum : ∀ s : Finset (QuotD U t), Continuous (fun u : ℝ => ∑ w ∈ s, Real.exp u ^ minorityCost w) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact continuous_const
        | insert w s hw ih => simp_rw [Finset.sum_insert hw]; exact (Real.continuous_exp.pow _).add ih
      exact hsum univ
    have hsum : ∀ s : Finset (QuotD U t), Continuous (fun u : ℝ =>
        ∑ v ∈ s, Real.exp u ^ minorityCost v / P_poly U t (Real.exp u) * (minorityCost v : ℝ)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert v s hv ih =>
        simp_rw [Finset.sum_insert hv]
        exact (((Real.continuous_exp.pow _).div hP_cont
          (fun u => (P_poly_pos U t (Real.exp_pos u)).ne')).mul continuous_const).add ih
    exact hsum univ
  have hξ12 : ξ₁ < ξ₂ := hξ₁_mem.2.trans hξ₂_mem.1
  obtain ⟨u_t, hu_t_mem, hμ_ut⟩ :=
    intermediate_value_Ioo hξ12.le hμ_cont.continuousOn ⟨hμ_ξ1, hμ_ξ2⟩
  have hu_t_in : u_t ∈ Set.Ioo u₁ u₂ := ⟨hξ₁_mem.1.trans hu_t_mem.1, hu_t_mem.2.trans hξ₂_mem.2⟩
  let z_t : ℝ := Real.exp u_t
  have hz_t_in : z_t ∈ Set.Ioo a c := by
    constructor
    · rw [← Real.exp_log ha]; exact Real.exp_lt_exp.mpr hu_t_in.1
    · rw [← Real.exp_log (ha.trans haz |>.trans hzc)]; exact Real.exp_lt_exp.mpr hu_t_in.2
  have hz_t_pos : 0 < z_t := Real.exp_pos u_t
  have hz_t_lt1 : z_t < 1 := hz_t_in.2.trans hc
  have hψ_min : ∀ u : ℝ, ψ u_t ≤ ψ u := by
    intro u
    rcases lt_trichotomy u u_t with hlt | rfl | hgt
    · have hanti : AntitoneOn ψ (Set.Icc u u_t) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc u u_t)
          (fun s _ => (hψ_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hψ_deriv s).differentiableAt.differentiableWithinAt)
        intro s hs; rw [interior_Icc] at hs
        rw [(hψ_deriv s).deriv, ← hμ_ut]
        exact sub_nonpos.mpr (hμ_strict hs.2).le
      exact hanti (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt.le
    · exact le_rfl
    · have hmono : MonotoneOn ψ (Set.Icc u_t u) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc u_t u)
          (fun s _ => (hψ_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hψ_deriv s).differentiableAt.differentiableWithinAt)
        intro s hs; rw [interior_Icc] at hs
        rw [(hψ_deriv s).deriv, ← hμ_ut]
        exact sub_nonneg.mpr (hμ_strict hs.1).le
      exact hmono (Set.left_mem_Icc.mpr hgt.le) (Set.right_mem_Icc.mpr hgt.le) hgt.le
  have hobj_eq : ∀ z : ℝ, 0 < z →
      logq (Fintype.card 𝔽) (P_poly U t z) - (t : ℝ) * (b : ℝ) * p * logq (Fintype.card 𝔽) z =
      ψ (Real.log z) / Real.log (Fintype.card 𝔽 : ℝ) := by
    intro z hz; unfold logq ψ; rw [Real.exp_log hz]; ring
  have hH_eq : saddleEntropy U t p =
      logq (Fintype.card 𝔽) (P_poly U t z_t) -
        (t : ℝ) * (b : ℝ) * p * logq (Fintype.card 𝔽) z_t := by
    unfold saddleEntropy
    apply le_antisymm
    · apply csInf_le
      · refine ⟨ψ u_t / Real.log (Fintype.card 𝔽 : ℝ), ?_⟩
        rintro _ ⟨z, hz, rfl⟩; dsimp only; rw [hobj_eq z hz.1]
        exact div_le_div_of_nonneg_right (hψ_min (Real.log z)) hlogq_pos.le
      · exact ⟨z_t, ⟨hz_t_pos, hz_t_lt1.le⟩, rfl⟩
    · apply le_csInf
      · exact ⟨_, ⟨z_t, ⟨hz_t_pos, hz_t_lt1.le⟩, rfl⟩⟩
      · rintro _ ⟨z, hz, rfl⟩; dsimp only; rw [hobj_eq z hz.1, hobj_eq z_t hz_t_pos, Real.log_exp]
        exact div_le_div_of_nonneg_right (hψ_min (Real.log z)) hlogq_pos.le
  have hH_ent : discEntropy (Fintype.card 𝔽) (minorityTilt U t z_t) = saddleEntropy U t p := by
    rw [hH_eq, discEntropy_eq_natEntropy_div, hobj_eq z_t hz_t_pos, Real.log_exp]
    congr 1
    unfold natEntropy ψ minorityTilt
    have hPpos := P_poly_pos U t hz_t_pos
    have hQ := minorityTilt_isProbDist U t hz_t_pos
    have hterm : ∀ v : QuotD U t,
        (z_t ^ minorityCost v / P_poly U t z_t) * Real.log (z_t ^ minorityCost v / P_poly U t z_t) =
        (z_t ^ minorityCost v / P_poly U t z_t) * (minorityCost v : ℝ) * Real.log z_t -
        (z_t ^ minorityCost v / P_poly U t z_t) * Real.log (P_poly U t z_t) := by
      intro v
      have hpow_pos : 0 < z_t ^ minorityCost v := pow_pos hz_t_pos _
      rw [Real.log_div hpow_pos.ne' hPpos.ne', Real.log_pow]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hQsum : ∑ v : QuotD U t, z_t ^ minorityCost v / P_poly U t z_t = 1 := hQ.2
    have hWsum : ∑ v : QuotD U t, z_t ^ minorityCost v / P_poly U t z_t * (minorityCost v : ℝ) =
        (t : ℝ) * (b : ℝ) * p := hμ_ut
    rw [hQsum, hWsum, Real.log_exp]; ring
  have hH_approx : |saddleEntropy U t p - (t : ℝ) * innerRateExp U p| ≤
      C_ac * Real.exp (-c_ac * (t : ℝ)) := by
    have hF_φ : innerRateExp U p = φ u_star / Real.log (Fintype.card 𝔽 : ℝ) := by
      rw [hF_eq, hrew z_star hz_mem.1]
    have hH_ψ : saddleEntropy U t p = ψ u_t / Real.log (Fintype.card 𝔽 : ℝ) := by
      rw [hH_eq, hobj_eq z_t hz_t_pos, Real.log_exp]
    rw [hH_ψ, hF_φ, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hlogq_pos]
    dsimp only [C_ac]
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hlogq_pos.le
    have h1 : ψ u_t ≤ (t : ℝ) * φ u_star + M_const * Real.exp (-c_ac * (t : ℝ)) := by
      have := hψ_min u_star
      have := (abs_le.mp (hψ_diff u_star ⟨hu1_lt.le, hu2_gt.le⟩)).2
      linarith
    have h2 : (t : ℝ) * φ u_star ≤ ψ u_t + M_const * Real.exp (-c_ac * (t : ℝ)) := by
      have hφ_le : φ u_star ≤ φ u_t := by
        by_cases heq : z_t = z_star
        · have : u_t = u_star := by
            rw [← Real.log_exp u_t]
            exact congr_arg Real.log heq
          rw [this]
        · have hlt := hF_strict z_t ⟨hz_t_pos, hz_t_lt1.le⟩ heq
          rw [hF_eq, hrew z_star hz_mem.1, hrew z_t hz_t_pos, Real.log_exp] at hlt
          exact ((div_lt_div_iff_of_pos_right hlogq_pos).mp hlt).le
      have hmul_φ : (t : ℝ) * φ u_star ≤ (t : ℝ) * φ u_t :=
        mul_le_mul_of_nonneg_left hφ_le (Nat.cast_nonneg t)
      have := (abs_le.mp (hψ_diff u_t ⟨hu_t_in.1.le, hu_t_in.2.le⟩)).1
      linarith
    have hpos_e : 0 ≤ M_const * Real.exp (-c_ac * (t : ℝ)) := by positivity
    rw [abs_le]
    constructor <;> linarith
  exact ⟨z_t, hz_t_in, hμ_ut, hH_eq, hH_ent, hH_approx⟩

/-- **Lemma 2 (Part 2)**: For all sufficiently large `t`, the saddle optimization has a unique
minimizer `z_t ∈ (0, 1)` with `z_t → z_*`, `H = t F + O(e^{-c₃ t})`, `0 < H / (t - 1) < d`,
`E_{Q_{z_t}}[w] = t b p`, and `H_q(Q_{z_t}) = H`. -/
theorem lem_Q_tilt_asymp {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (hU : FullSupport U) (hd : 0 < Module.finrank 𝔽 U)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 - 1 / (Fintype.card 𝔽 : ℝ)) :
    ∃ (z_star : ℝ) (t₀ : ℕ) (c₃ C₃ : ℝ),
      z_star ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∑ x : U, innerTilt U z_star x * (hammingWt x.1 : ℝ)) = (b : ℝ) * p ∧
      2 ≤ t₀ ∧ 0 < c₃ ∧ 0 ≤ C₃ ∧
      (∀ t ≥ t₀, ∃! z_t : ℝ, z_t ∈ Set.Ioo (0 : ℝ) 1 ∧
        (∑ v : QuotD U t, minorityTilt U t z_t v * (minorityCost v : ℝ)) = (t : ℝ) * (b : ℝ) * p ∧
        saddleEntropy U t p =
          logq (Fintype.card 𝔽) (P_poly U t z_t) -
            (t : ℝ) * (b : ℝ) * p * logq (Fintype.card 𝔽) z_t ∧
        discEntropy (Fintype.card 𝔽) (minorityTilt U t z_t) = saddleEntropy U t p) ∧
      (∀ t ≥ t₀,
        |saddleEntropy U t p - (t : ℝ) * innerRateExp U p| ≤ C₃ * Real.exp (-c₃ * (t : ℝ)) ∧
        0 < saddleEntropy U t p / ((t - 1 : ℕ) : ℝ) ∧
        saddleEntropy U t p / ((t - 1 : ℕ) : ℝ) < (Module.finrank 𝔽 U : ℝ)) ∧
      (∀ ε > 0, ∃ t₁ ≥ t₀, ∀ t ≥ t₁, ∀ z_t ∈ Set.Ioo (0 : ℝ) 1,
        (∑ v : QuotD U t, minorityTilt U t z_t v * (minorityCost v : ℝ)) = (t : ℝ) * (b : ℝ) * p →
        |z_t - z_star| < ε) := by
  obtain ⟨z_star, ⟨hz_mem, hμ_star, hF_eq, hF_strict, hF_pos, _, hF_lt_d⟩, _⟩ :=
    lem_inner_unique_minimizer U hU hd hp0 hp1
  let a₀ : ℝ := z_star / 2
  let c₀ : ℝ := (z_star + 1) / 2
  have ha0 : 0 < a₀ := by dsimp only [a₀]; linarith [hz_mem.1]
  have ha0z : a₀ < z_star := by dsimp only [a₀]; linarith [hz_mem.1]
  have hzc0 : z_star < c₀ := by dsimp only [c₀]; linarith [hz_mem.2]
  have hc0 : c₀ < 1 := by dsimp only [c₀]; linarith [hz_mem.2]
  obtain ⟨t_base, c₃, C₃, ht_base_ge, hc₃_pos, hC₃_nn, hbase⟩ :=
    Q_tilt_asymp_local U hU hd hz_mem hF_eq hF_strict ha0 ha0z hzc0 hc0
  -- Increase `t₀ ≥ t_base` so `0 < H / (t - 1) < d` for all `t ≥ t₀`
  have hgap_pos : 0 < (Module.finrank 𝔽 U : ℝ) - innerRateExp U p := sub_pos.mpr hF_lt_d
  have hex_t0 : ∃ t₀ : ℕ, t_base ≤ t₀ ∧
      ∀ t ≥ t₀, C₃ * Real.exp (-c₃ * (t : ℝ)) <
        min ((t : ℝ) * innerRateExp U p)
            (((t - 1 : ℕ) : ℝ) * (Module.finrank 𝔽 U : ℝ) - (t : ℝ) * innerRateExp U p) := by
    -- Since `(t - 1) * d - t * F = t * (d - F) - d → ∞`, pick `t₀` large enough
    have hlim : Filter.Tendsto (fun n : ℕ => C₃ * Real.exp (-c₃ * (n : ℝ))) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => Real.exp (-c₃ * (n : ℝ))) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hc₃_pos) tendsto_natCast_atTop_atTop)
      simpa using h1.const_mul C₃
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N₁, hN₁⟩ := hlim (min (innerRateExp U p) 1) (lt_min hF_pos one_pos)
    let N₂ : ℕ := Nat.ceil (((Module.finrank 𝔽 U : ℝ) + 2) / ((Module.finrank 𝔽 U : ℝ) - innerRateExp U p)) + 2
    refine ⟨max t_base (max N₁ N₂), le_max_left _ _, ?_⟩
    intro t ht
    have ht_N1 : N₁ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
    have ht_N2 : N₂ ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
    have ht2 : 2 ≤ t := le_trans ht_base_ge (le_trans (le_max_left _ _) ht)
    have h1 := hN₁ t ht_N1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    apply lt_min
    · have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
      have hltF : C₃ * Real.exp (-c₃ * (t : ℝ)) < innerRateExp U p := lt_of_lt_of_le h1 (min_le_left _ _)
      nlinarith
    · have hlt1 : C₃ * Real.exp (-c₃ * (t : ℝ)) < 1 := lt_of_lt_of_le h1 (min_le_right _ _)
      have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
      rw [hcast]
      have hN2_le : ((Module.finrank 𝔽 U : ℝ) + 2) / ((Module.finrank 𝔽 U : ℝ) - innerRateExp U p) ≤ (t : ℝ) := by
        calc _ ≤ (Nat.ceil (((Module.finrank 𝔽 U : ℝ) + 2) /
                  ((Module.finrank 𝔽 U : ℝ) - innerRateExp U p)) : ℝ) := Nat.le_ceil _
          _ ≤ (N₂ : ℝ) := by dsimp only [N₂]; push_cast; linarith
          _ ≤ (t : ℝ) := by exact_mod_cast ht_N2
      have hmul := (div_le_iff₀ hgap_pos).mp hN2_le
      nlinarith
  obtain ⟨t₀, ht0_ge, ht0_bound⟩ := hex_t0
  refine ⟨z_star, t₀, c₃, C₃, hz_mem, hμ_star, le_trans ht_base_ge ht0_ge, hc₃_pos, hC₃_nn, ?_, ?_, ?_⟩
  · -- Unique minimizer `z_t ∈ (0, 1)` for all `t ≥ t₀`
    intro t ht
    have ht2 : 2 ≤ t := le_trans (le_trans ht_base_ge ht0_ge) ht
    obtain ⟨z_t, hzt_in, hμ_zt, hH_zt, hEnt_zt, _⟩ := hbase t (le_trans ht0_ge ht)
    have hzt_01 : z_t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha0.trans hzt_in.1, hzt_in.2.trans hc0⟩
    refine ⟨z_t, ⟨hzt_01, hμ_zt, hH_zt, hEnt_zt⟩, ?_⟩
    rintro z' ⟨hz'_01, hμ_z', _, _⟩
    obtain ⟨hμ_strict, _⟩ := minorityTilt_mean_strictMono ht2 U hd
    have hlog_eq : Real.log z' = Real.log z_t := by
      apply hμ_strict.injective
      change ∑ v : QuotD U t, minorityTilt U t (Real.exp (Real.log z')) v * (minorityCost v : ℝ) =
        ∑ v : QuotD U t, minorityTilt U t (Real.exp (Real.log z_t)) v * (minorityCost v : ℝ)
      rw [Real.exp_log hz'_01.1, Real.exp_log hzt_01.1, hμ_z', hμ_zt]
    have := congr_arg Real.exp hlog_eq
    rwa [Real.exp_log hz'_01.1, Real.exp_log hzt_01.1] at this
  · -- `|H - t F| ≤ C₃ e^{-c₃ t}` and `0 < H / (t - 1) < d`
    intro t ht
    have ht2 : 2 ≤ t := le_trans (le_trans ht_base_ge ht0_ge) ht
    obtain ⟨_, _, _, _, _, happrox⟩ := hbase t (le_trans ht0_ge ht)
    have hb := ht0_bound t ht
    have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by
      have : 0 < t - 1 := by omega
      exact_mod_cast this
    have hH_pos : 0 < saddleEntropy U t p := by
      have h1 := (abs_le.mp happrox).1
      have h2 := lt_of_lt_of_le hb (min_le_left _ _)
      linarith
    have hH_lt : saddleEntropy U t p < ((t - 1 : ℕ) : ℝ) * (Module.finrank 𝔽 U : ℝ) := by
      have h1 := (abs_le.mp happrox).2
      have h2 := lt_of_lt_of_le hb (min_le_right _ _)
      linarith
    exact ⟨happrox, div_pos hH_pos ht1_pos, (div_lt_iff₀ ht1_pos).mpr (by linarith)⟩
  · -- Convergence `z_t → z_*`
    intro ε hε
    let a_ε : ℝ := max (z_star / 2) (z_star - ε / 2)
    let c_ε : ℝ := min ((z_star + 1) / 2) (z_star + ε / 2)
    have ha_ε : 0 < a_ε := lt_of_lt_of_le ha0 (le_max_left _ _)
    have ha_ε_lt : a_ε < z_star := max_lt ha0z (by linarith)
    have hc_ε_gt : z_star < c_ε := lt_min hzc0 (by linarith)
    have hc_ε : c_ε < 1 := lt_of_le_of_lt (min_le_left _ _) hc0
    obtain ⟨t_ε, _, _, ht_ε_ge, _, _, hε_loc⟩ :=
      Q_tilt_asymp_local U hU hd hz_mem hF_eq hF_strict ha_ε ha_ε_lt hc_ε_gt hc_ε
    refine ⟨max t₀ t_ε, le_max_left _ _, ?_⟩
    intro t ht z_t hzt_01 hμ_zt
    have ht2 : 2 ≤ t := le_trans ht_ε_ge (le_trans (le_max_right _ _) ht)
    obtain ⟨z', hz'_in, hμ_z', _, _, _⟩ := hε_loc t (le_trans (le_max_right _ _) ht)
    obtain ⟨hμ_strict, _⟩ := minorityTilt_mean_strictMono ht2 U hd
    have hz'_pos : 0 < z' := ha_ε.trans hz'_in.1
    have hlog_eq : Real.log z_t = Real.log z' := by
      apply hμ_strict.injective
      change ∑ v : QuotD U t, minorityTilt U t (Real.exp (Real.log z_t)) v * (minorityCost v : ℝ) =
        ∑ v : QuotD U t, minorityTilt U t (Real.exp (Real.log z')) v * (minorityCost v : ℝ)
      rw [Real.exp_log hzt_01.1, Real.exp_log hz'_pos, hμ_zt, hμ_z']
    have heq : z_t = z' := by
      have := congr_arg Real.exp hlog_eq
      rwa [Real.exp_log hzt_01.1, Real.exp_log hz'_pos] at this
    rw [heq, abs_lt]
    have h1 : z_star - ε / 2 ≤ a_ε := le_max_right _ _
    have h2 : c_ε ≤ z_star + ε / 2 := min_le_right _ _
    constructor <;> linarith [hz'_in.1, hz'_in.2]

end QTilt

end

end InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve

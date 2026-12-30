import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.QTilt
import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.CombinatorialChains

/-!
# Section V: Excluding Smaller Affine Ranks

Formalizes:
- **Lemma 8 (`lem:pair-save`)**: Uniform pairwise-sum ball saving `≤ z_*^{-2} M_O^2 q^{-γ m}`.
- **Lemma 9(2) (`lem:tri-save`)**: Shifted-ball Cauchy-Schwarz saving `≤ z_*^{-1} M_O q^{-γ' m}`.
- **Proposition 2 (`prop:smaller-rank`)**: Exponential decay `O(e^{-c_{sr} m})` of feasible
  `(L+1)`-lists of affine rank `ℓ < L` uniformly for `0 ≤ k ≤ K + C log_q m`.
-/

open scoped BigOperators Classical
open Finset

namespace InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve

noncomputable section

section SmallerRank

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]

local instance (priority := low) instFintypeOfFiniteSR {α : Type*} [Finite α] : Fintype α := Fintype.ofFinite α

/-- Coset-contraction parameter `β ∈ (0, 1)` from eq. (27):
`β = √(max_{O' ≠ 0} A_{O'}(z_*) / A(z_*))` if `U ≠ ⊤`, and `1/2` if `U = ⊤`. -/
def cosetBeta {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (z_star : ℝ) : ℝ :=
  if h : (univ.filter fun O' : (Fin b → 𝔽) ⧸ U => O' ≠ 0).Nonempty then
    Real.sqrt ((univ.filter fun O' : (Fin b → 𝔽) ⧸ U => O' ≠ 0).sup' h
      fun O' => cosetWeightEnum U (Quotient.out O') z_star / innerWeightEnum U z_star)
  else 1 / 2

lemma cosetBeta_mem_Ioo {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    {z_star : ℝ} (hz0 : 0 < z_star) (hz1 : z_star < 1) :
    0 < cosetBeta U z_star ∧ cosetBeta U z_star < 1 := by
  unfold cosetBeta
  split_ifs with hne
  · have hApos := innerWeightEnum_pos U hz0
    have hsup_pos : 0 < (univ.filter fun O' : (Fin b → 𝔽) ⧸ U => O' ≠ 0).sup' hne
        (fun O' => cosetWeightEnum U (Quotient.out O') z_star / innerWeightEnum U z_star) := by
      obtain ⟨O₀, hO₀⟩ := hne
      have hpos0 : 0 < cosetWeightEnum U (Quotient.out O₀) z_star / innerWeightEnum U z_star := by
        apply div_pos _ hApos
        unfold cosetWeightEnum
        exact Finset.sum_pos (fun x _ => pow_pos hz0 _) ⟨0, mem_univ 0⟩
      exact lt_of_lt_of_le hpos0 (Finset.le_sup' (fun O' =>
        cosetWeightEnum U (Quotient.out O') z_star / innerWeightEnum U z_star) hO₀)
    have hsup_lt1 : (univ.filter fun O' : (Fin b → 𝔽) ⧸ U => O' ≠ 0).sup' hne
        (fun O' => cosetWeightEnum U (Quotient.out O') z_star / innerWeightEnum U z_star) < 1 := by
      rw [Finset.sup'_lt_iff]
      intro O' hO'
      have hnotU : Quotient.out O' ∉ U := by
        intro hmem; apply (mem_filter.mp hO').2
        rw [← Quotient.out_eq O']; exact (Submodule.Quotient.mk_eq_zero U).mpr hmem
      have hlt := lem_inner_coset_dominance U hz0 hz1 hnotU
      exact (div_lt_one hApos).mpr hlt
    exact ⟨Real.sqrt_pos.mpr hsup_pos, by rw [Real.sqrt_lt' one_pos]; simpa using hsup_lt1⟩
  · constructor <;> norm_num

lemma cosetWeightEnum_le_beta_sq {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    {z_star : ℝ} (hz0 : 0 < z_star) (O' : (Fin b → 𝔽) ⧸ U) (hO' : O' ≠ 0) :
    cosetWeightEnum U (Quotient.out O') z_star ≤ (cosetBeta U z_star) ^ 2 * innerWeightEnum U z_star := by
  have hApos := innerWeightEnum_pos U hz0
  have hne : (univ.filter fun O : (Fin b → 𝔽) ⧸ U => O ≠ 0).Nonempty :=
    ⟨O', mem_filter.mpr ⟨mem_univ O', hO'⟩⟩
  have hle : cosetWeightEnum U (Quotient.out O') z_star / innerWeightEnum U z_star ≤
      (univ.filter fun O : (Fin b → 𝔽) ⧸ U => O ≠ 0).sup' hne
        (fun O => cosetWeightEnum U (Quotient.out O) z_star / innerWeightEnum U z_star) :=
    Finset.le_sup' (fun O => cosetWeightEnum U (Quotient.out O) z_star / innerWeightEnum U z_star)
      (mem_filter.mpr ⟨mem_univ O', hO'⟩)
  have hnn : 0 ≤ (univ.filter fun O : (Fin b → 𝔽) ⧸ U => O ≠ 0).sup' hne
      (fun O => cosetWeightEnum U (Quotient.out O) z_star / innerWeightEnum U z_star) := by
    have h0 : 0 ≤ cosetWeightEnum U (Quotient.out O') z_star / innerWeightEnum U z_star :=
      div_nonneg (Finset.sum_nonneg fun x _ => pow_nonneg hz0.le _) hApos.le
    exact h0.trans hle
  unfold cosetBeta
  rw [dif_pos hne, Real.sq_sqrt hnn]
  exact (div_le_iff₀ hApos).mp hle

/-- Number of nonzero coset blocks `v(O) = |{i : Fin m | O i ≠ 0}|`. -/
def nonzeroCosetCount {b m : ℕ} {U : Submodule 𝔽 (Fin b → 𝔽)}
    (O : Fin m → (Fin b → 𝔽) ⧸ U) : ℕ :=
  (univ.filter fun i : Fin m => O i ≠ 0).card

/-- Coset budget `M_O = q^{m F} * β^{v(O)}` from eq. (28). -/
def cosetBudget {b m : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (p z_star : ℝ)
    (O : Fin m → (Fin b → 𝔽) ⧸ U) : ℝ :=
  ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * innerRateExp U p)) * (cosetBeta U z_star) ^ (nonzeroCosetCount O)

/-- Coset elements of `O = O_1 × ⋯ × O_m` inside `(Fin m → Fin b → 𝔽)`. -/
def cosetSet {b m : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (O : Fin m → (Fin b → 𝔽) ⧸ U) :
    Finset (Fin m → Fin b → 𝔽) :=
  univ.filter fun x => ∀ i : Fin m, Submodule.Quotient.mk (p := U) (x i) = O i

/-- Helper: `q^{m F} = A(z_*)^m * z_*^{-p b m}` when `F = log_q A(z_*) - b p log_q z_*`. -/
lemma q_pow_mF_eq {b m : ℕ} {U : Submodule 𝔽 (Fin b → 𝔽)} {p z_star : ℝ}
    (hz0 : 0 < z_star)
    (hF : innerRateExp U p =
      logq (Fintype.card 𝔽) (innerWeightEnum U z_star) - (b : ℝ) * p * logq (Fintype.card 𝔽) z_star) :
    (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * innerRateExp U p) =
      (innerWeightEnum U z_star) ^ m * z_star ^ (-p * (b : ℝ) * (m : ℝ)) := by
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  have hq_pos : (0 : ℝ) < Fintype.card 𝔽 := by positivity
  have hlogq_pos : 0 < Real.log (Fintype.card 𝔽 : ℝ) := logq_pos_base hq2
  have hApos := innerWeightEnum_pos U hz0
  rw [Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos hz0, hF]
  unfold logq
  have hexp : Real.log (Fintype.card 𝔽 : ℝ) *
      ((m : ℝ) * (Real.log (innerWeightEnum U z_star) / Real.log (Fintype.card 𝔽 : ℝ) -
        (b : ℝ) * p * (Real.log z_star / Real.log (Fintype.card 𝔽 : ℝ)))) =
      (m : ℝ) * Real.log (innerWeightEnum U z_star) + Real.log z_star * (-p * (b : ℝ) * (m : ℝ)) := by
    field_simp [hlogq_pos.ne']; ring
  rw [hexp, Real.exp_add, mul_comm (m : ℝ), Real.exp_mul, Real.exp_log hApos, Real.rpow_natCast]

/-- Helper: sum of `z_*^{wt(x_i)}` over `x_i ∈ O_i` equals `cosetWeightEnum U (Quotient.out O_i) z_*`. -/
lemma sum_coset_z_pow {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (O' : (Fin b → 𝔽) ⧸ U) (z : ℝ) :
    (∑ x ∈ univ.filter (fun x : Fin b → 𝔽 => Submodule.Quotient.mk (p := U) x = O'), z ^ hammingWt x) =
      cosetWeightEnum U (Quotient.out O') z := by
  unfold cosetWeightEnum
  symm
  refine Finset.sum_nbij (fun u : U => Quotient.out O' + u.1) ?_ ?_ ?_ ?_
  · intro u _
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
    rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero U).mpr u.2, add_zero, Submodule.Quotient.mk_out]
  · intro u₁ _ u₂ _ heq; exact Subtype.ext (add_left_cancel heq)
  · intro x hx
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hx
    have hmem : x - Quotient.out O' ∈ U := by
      rw [← Submodule.Quotient.eq]; rw [hx, Submodule.Quotient.mk_out]
    exact ⟨⟨x - Quotient.out O', hmem⟩, mem_univ _, by simp⟩
  · intro u _; rfl

/-- Helper: `cosetWeightEnum U (Quotient.out O') z = innerWeightEnum U z` when `O' = 0`. -/
lemma cosetWeightEnum_zero_coset {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (z : ℝ) :
    cosetWeightEnum U (Quotient.out (0 : (Fin b → 𝔽) ⧸ U)) z = innerWeightEnum U z := by
  rw [← sum_coset_z_pow U 0 z]
  unfold innerWeightEnum cosetWeightEnum
  symm
  refine Finset.sum_nbij (fun u : U => u.1) ?_ ?_ ?_ ?_
  · intro u _
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
    exact (Submodule.Quotient.mk_eq_zero U).mpr u.2
  · intro u₁ _ u₂ _ heq; exact Subtype.ext heq
  · intro x hx
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hx
    exact ⟨⟨x, (Submodule.Quotient.mk_eq_zero U).mp hx⟩, mem_univ _, rfl⟩
  · intro u _; simp

/-- Eq. (29): `|O ∩ B_q^n(0, R)| ≤ z_*^{-1} * M_O * β^{v(O)}`. -/
lemma ball_in_coset_le {b m : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    {p z_star : ℝ} (hp0 : 0 ≤ p) (hz0 : 0 < z_star) (hz1 : z_star < 1)
    (hF : innerRateExp U p =
      logq (Fintype.card 𝔽) (innerWeightEnum U z_star) - (b : ℝ) * p * logq (Fintype.card 𝔽) z_star)
    (O : Fin m → (Fin b → 𝔽) ⧸ U) :
    ((univ.filter fun x : Fin m → Fin b → 𝔽 =>
        (∀ i : Fin m, Submodule.Quotient.mk (p := U) (x i) = O i) ∧
        blockHammingWt x ≤ Nat.floor (p * (b * m : ℝ))).card : ℝ) ≤
      z_star⁻¹ * cosetBudget U p z_star O * (cosetBeta U z_star) ^ (nonzeroCosetCount O) := by
  let R : ℕ := Nat.floor (p * (b * m : ℝ))
  have hR_gt : p * (b * m : ℝ) - 1 < (R : ℝ) := by linarith [Nat.lt_floor_add_one (p * (b * m : ℝ))]
  have hApos := innerWeightEnum_pos U hz0
  have hprod_coset : (∑ x ∈ cosetSet U O, z_star ^ blockHammingWt x) =
      ∏ i : Fin m, cosetWeightEnum U (Quotient.out (O i)) z_star := by
    unfold cosetWeightEnum
    rw [Fintype.prod_sum]
    symm
    refine Finset.sum_nbij (fun (u : Fin m → U) (i : Fin m) => Quotient.out (O i) + (u i).1) ?_ ?_ ?_ ?_
    · intro u _
      simp only [Finset.mem_coe, cosetSet, mem_filter, mem_univ, true_and]
      intro i
      rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero U).mpr (u i).2, add_zero, Submodule.Quotient.mk_out]
    · intro u₁ _ u₂ _ heq
      funext i; exact Subtype.ext (add_left_cancel (congr_fun heq i))
    · intro x hx
      simp only [Finset.mem_coe, cosetSet, mem_filter, mem_univ, true_and] at hx
      refine ⟨fun i => ⟨x i - Quotient.out (O i), (Submodule.Quotient.eq U).mp (by rw [hx i, Submodule.Quotient.mk_out])⟩,
        mem_univ _, ?_⟩
      funext i; simp
    · intro u _
      unfold blockHammingWt; rw [Finset.prod_pow_eq_pow_sum]
  -- Bound `∏ i, A_{O_i}(z_*) ≤ A(z_*)^m * β^{2 v(O)}`
  have hprod_le : (∏ i : Fin m, cosetWeightEnum U (Quotient.out (O i)) z_star) ≤
      (innerWeightEnum U z_star) ^ m * (cosetBeta U z_star) ^ (2 * nonzeroCosetCount O) := by
    have hper : ∀ i : Fin m, cosetWeightEnum U (Quotient.out (O i)) z_star ≤
        innerWeightEnum U z_star * (if O i ≠ 0 then (cosetBeta U z_star) ^ 2 else 1) := by
      intro i
      by_cases h0 : O i = 0
      · rw [h0, if_neg (not_not.mpr rfl), mul_one, cosetWeightEnum_zero_coset]
      · rw [if_pos h0, mul_comm]; exact cosetWeightEnum_le_beta_sq U hz0 (O i) h0
    calc ∏ i : Fin m, cosetWeightEnum U (Quotient.out (O i)) z_star
        ≤ ∏ i : Fin m, (innerWeightEnum U z_star * (if O i ≠ 0 then (cosetBeta U z_star) ^ 2 else 1)) := by
          gcongr with i _
          · intro i _; unfold cosetWeightEnum; exact Finset.sum_nonneg fun x _ => pow_nonneg hz0.le _
          · exact hper i
      _ = (innerWeightEnum U z_star) ^ m *
            ∏ i : Fin m, (if O i ≠ 0 then (cosetBeta U z_star) ^ 2 else 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (innerWeightEnum U z_star) ^ m * (cosetBeta U z_star) ^ (2 * nonzeroCosetCount O) := by
          congr 1
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← pow_mul]
          rfl
  -- Now bound `|O ∩ B(0, R)| ≤ z_*^{-R} ∑_{x ∈ O} z_*^{wt(x)}`
  have hcard_le : ((univ.filter fun x : Fin m → Fin b → 𝔽 =>
        (∀ i : Fin m, Submodule.Quotient.mk (p := U) (x i) = O i) ∧
        blockHammingWt x ≤ R).card : ℝ) ≤
      z_star ^ (-(R : ℝ)) * ∑ x ∈ cosetSet U O, z_star ^ blockHammingWt x := by
    rw [Finset.mul_sum]
    calc ((univ.filter fun x : Fin m → Fin b → 𝔽 =>
            (∀ i : Fin m, Submodule.Quotient.mk (p := U) (x i) = O i) ∧
            blockHammingWt x ≤ R).card : ℝ)
        = ∑ _x ∈ univ.filter (fun x : Fin m → Fin b → 𝔽 =>
            (∀ i : Fin m, Submodule.Quotient.mk (p := U) (x i) = O i) ∧
            blockHammingWt x ≤ R), (1 : ℝ) := by simp
      _ ≤ ∑ x ∈ univ.filter (fun x : Fin m → Fin b → 𝔽 =>
            (∀ i : Fin m, Submodule.Quotient.mk (p := U) (x i) = O i) ∧
            blockHammingWt x ≤ R), z_star ^ (-(R : ℝ)) * z_star ^ blockHammingWt x := by
          apply Finset.sum_le_sum; intro x hx
          have hwt : blockHammingWt x ≤ R := (mem_filter.mp hx).2.2
          rw [← Real.rpow_natCast z_star (blockHammingWt x), ← Real.rpow_add hz0]
          have hexp : -(R : ℝ) + (blockHammingWt x : ℝ) ≤ 0 := by
            have : (blockHammingWt x : ℝ) ≤ (R : ℝ) := by exact_mod_cast hwt
            linarith
          exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hz0 hz1.le hexp
      _ ≤ ∑ x ∈ cosetSet U O, z_star ^ (-(R : ℝ)) * z_star ^ blockHammingWt x := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx; exact mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.1⟩
          · intro x _ _; exact mul_nonneg (Real.rpow_pos_of_pos hz0 _).le (pow_nonneg hz0.le _)
  have hzR_le : z_star ^ (-(R : ℝ)) ≤ z_star⁻¹ * z_star ^ (-p * (b : ℝ) * (m : ℝ)) := by
    rw [← Real.rpow_neg_one z_star, ← Real.rpow_add hz0]
    exact Real.rpow_le_rpow_of_exponent_ge hz0 hz1.le (by
      have hR_le : (R : ℝ) ≤ p * ((b : ℝ) * (m : ℝ)) := by
        simpa using Nat.floor_le (by positivity : (0 : ℝ) ≤ p * (b * m : ℝ))
      have : -p * (b : ℝ) * (m : ℝ) = -(p * ((b : ℝ) * (m : ℝ))) := by ring
      linarith)
  calc ((univ.filter fun x : Fin m → Fin b → 𝔽 =>
          (∀ i : Fin m, Submodule.Quotient.mk (p := U) (x i) = O i) ∧
          blockHammingWt x ≤ R).card : ℝ)
      ≤ z_star ^ (-(R : ℝ)) * ∑ x ∈ cosetSet U O, z_star ^ blockHammingWt x := hcard_le
    _ ≤ (z_star⁻¹ * z_star ^ (-p * (b : ℝ) * (m : ℝ))) *
          ((innerWeightEnum U z_star) ^ m * (cosetBeta U z_star) ^ (2 * nonzeroCosetCount O)) :=
        mul_le_mul hzR_le (hprod_coset ▸ hprod_le)
          (Finset.sum_nonneg fun x _ => pow_nonneg hz0.le _) (by positivity)
    _ = z_star⁻¹ * (((innerWeightEnum U z_star) ^ m * z_star ^ (-p * (b : ℝ) * (m : ℝ))) *
          (cosetBeta U z_star) ^ (nonzeroCosetCount O)) * (cosetBeta U z_star) ^ (nonzeroCosetCount O) := by
        rw [two_mul, pow_add]; ring
    _ = z_star⁻¹ * cosetBudget U p z_star O * (cosetBeta U z_star) ^ (nonzeroCosetCount O) := by
        rw [← q_pow_mF_eq hz0 hF]; rfl

set_option maxHeartbeats 800000 in
/-- **Lemma 8 (`lem:pair-save`)**: Uniform Pairwise-Sum Ball Saving.
There exists `γ = γ(q, U, p) > 0` such that for all `m ≥ 1`, every coset `O` of `U^m`,
all nonzero scalars `a₁, a₂ ∈ 𝔽ˣ`, and every shift `v : Fin m → Fin b → 𝔽`,
`|{(x, y) ∈ (O ∩ B(0, R))^2 : wt(a₁ x + a₂ y + v) ≤ R}| ≤ z_*^{-2} M_O^2 q^{-γ m}`. -/
theorem lem_pair_save {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (hU : FullSupport U) (hd : 0 < Module.finrank 𝔽 U)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 - 1 / (Fintype.card 𝔽 : ℝ)) :
    ∃ (z_star γ : ℝ),
      z_star ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < γ ∧
      innerRateExp U p =
        logq (Fintype.card 𝔽) (innerWeightEnum U z_star) - (b : ℝ) * p * logq (Fintype.card 𝔽) z_star ∧
      ∀ (m : ℕ), 1 ≤ m →
        ∀ (O : Fin m → (Fin b → 𝔽) ⧸ U) (a₁ a₂ : 𝔽ˣ) (v : Fin m → Fin b → 𝔽),
          ((univ.filter fun xy : (Fin m → Fin b → 𝔽) × (Fin m → Fin b → 𝔽) =>
              (∀ i : Fin m, Submodule.Quotient.mk (p := U) (xy.1 i) = O i) ∧
              (∀ i : Fin m, Submodule.Quotient.mk (p := U) (xy.2 i) = O i) ∧
              blockHammingWt xy.1 ≤ Nat.floor (p * (b * m : ℝ)) ∧
              blockHammingWt xy.2 ≤ Nat.floor (p * (b * m : ℝ)) ∧
              blockHammingWt (fun i => (a₁ : 𝔽) • xy.1 i + (a₂ : 𝔽) • xy.2 i + v i) ≤
                Nat.floor (p * (b * m : ℝ))).card : ℝ) ≤
            z_star⁻¹ ^ 2 * (cosetBudget U p z_star O) ^ 2 *
              (Fintype.card 𝔽 : ℝ) ^ (-γ * (m : ℝ)) := by
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  have hq_pos : (0 : ℝ) < Fintype.card 𝔽 := by positivity
  have hlogq_pos : 0 < Real.log (Fintype.card 𝔽 : ℝ) := logq_pos_base hq2
  have hq1_pos : (0 : ℝ) < (Fintype.card 𝔽 : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card 𝔽 := by exact_mod_cast hq2
    linarith
  obtain ⟨z_star, ⟨hz_mem, hμ_star, hF_eq, _, _, _, _⟩, _⟩ :=
    lem_inner_unique_minimizer U hU hd hp0 hp1
  have hz0 : 0 < z_star := hz_mem.1
  have hz1 : z_star < 1 := hz_mem.2
  have hApos := innerWeightEnum_pos U hz0
  obtain ⟨hβ0, hβ1⟩ := cosetBeta_mem_Ioo U hz0 hz1
  -- Coordinate error probabilities `p_j = coordNonzeroProb U z_star j ∈ (0, 1 - 1/q)`
  have hplur : ∀ j : Fin b,
      0 < coordNonzeroProb U z_star j ∧
      coordNonzeroProb U z_star j < 1 - 1 / (Fintype.card 𝔽 : ℝ) ∧
      (∀ α : 𝔽, α ≠ 0 →
        (∑ x ∈ univ.filter (fun x : U => x.1 j = α), innerTilt U z_star x) =
          coordNonzeroProb U z_star j / ((Fintype.card 𝔽 : ℝ) - 1)) ∧
      (∑ x ∈ univ.filter (fun x : U => x.1 j = 0), innerTilt U z_star x) =
        1 - coordNonzeroProb U z_star j := by
    intro j
    obtain ⟨hunif, hpj0, hpj1⟩ := lem_inner_coord_plurality U hU hz0 hz1 j
    have hzero : (∑ x ∈ univ.filter (fun x : U => x.1 j = 0), innerTilt U z_star x) =
        1 - coordNonzeroProb U z_star j := by
      have htot := Finset.sum_filter_add_sum_filter_not (univ : Finset U) (fun x : U => x.1 j = 0)
        (innerTilt U z_star)
      rw [(innerTilt_isProbDist U hz0).2] at htot
      have hne : ∑ x ∈ univ.filter (fun x : U => ¬ x.1 j = 0), innerTilt U z_star x =
          coordNonzeroProb U z_star j := rfl
      linarith
    refine ⟨hpj0, hpj1, fun α hα => ?_, hzero⟩
    have hcast : ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) = (Fintype.card 𝔽 : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← hcast]; exact hunif α hα
  -- `∑ j, p_j = b * p`
  have hsum_pj : ∑ j : Fin b, coordNonzeroProb U z_star j = (b : ℝ) * p := by
    rw [← hμ_star]
    have hwt : ∀ x : U, (hammingWt x.1 : ℝ) = ∑ j : Fin b, if x.1 j ≠ 0 then (1 : ℝ) else 0 := by
      intro x; unfold hammingWt; rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
    simp_rw [hwt, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    unfold coordNonzeroProb
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro x _; split_ifs <;> ring
  have hb_pos : 0 < b := by
    by_contra hb0
    have : b = 0 := by omega
    subst this
    have hbot : U = ⊥ := by
      ext x; simp only [Submodule.mem_bot]
      exact ⟨fun _ => funext fun i => i.elim0, fun h => h ▸ U.zero_mem⟩
    rw [hbot, finrank_bot] at hd; omega
  let Δ₀ : ℝ := ∑ j : Fin b, coordNonzeroProb U z_star j *
    (1 - (Fintype.card 𝔽 : ℝ) / ((Fintype.card 𝔽 : ℝ) - 1) * coordNonzeroProb U z_star j)
  have hΔ₀_pos : 0 < Δ₀ := by
    apply Finset.sum_pos
    · intro j _
      obtain ⟨hpj0, hpj1, _, _⟩ := hplur j
      have h1 : (Fintype.card 𝔽 : ℝ) / ((Fintype.card 𝔽 : ℝ) - 1) * coordNonzeroProb U z_star j < 1 := by
        rw [div_mul_eq_mul_div, div_lt_one hq1_pos]
        have : coordNonzeroProb U z_star j < ((Fintype.card 𝔽 : ℝ) - 1) / (Fintype.card 𝔽 : ℝ) := by
          have hrew : 1 - 1 / (Fintype.card 𝔽 : ℝ) = ((Fintype.card 𝔽 : ℝ) - 1) / (Fintype.card 𝔽 : ℝ) := by
            field_simp [hq_pos.ne']
          linarith
        exact (lt_div_iff₀ hq_pos).mp this |> fun h => by linarith
      exact mul_pos hpj0 (sub_pos.mpr h1)
    · exact ⟨⟨0, hb_pos⟩, mem_univ _⟩
  let δ₀ : ℝ := Δ₀ / (2 * ((b : ℝ) * p + Δ₀))
  have hδ₀_pos : 0 < δ₀ := by positivity
  let γ₁ : ℝ := 2 * δ₀ * logq (Fintype.card 𝔽) (cosetBeta U z_star)⁻¹
  let γ₂ : ℝ := Δ₀ ^ 2 / (2 * (b : ℝ) ^ 2 * Real.log (Fintype.card 𝔽 : ℝ))
  have hγ₁_pos : 0 < γ₁ := by
    dsimp only [γ₁, logq]
    have hlog_inv : 0 < Real.log (cosetBeta U z_star)⁻¹ := by
      rw [Real.log_inv]; linarith [Real.log_neg hβ0 hβ1]
    positivity
  have hγ₂_pos : 0 < γ₂ := by positivity
  let γ : ℝ := min γ₁ γ₂
  have hγ_pos : 0 < γ := lt_min hγ₁_pos hγ₂_pos
  refine ⟨z_star, γ, hz_mem, hγ_pos, hF_eq, ?_⟩
  intro m hm O a₁ a₂ v
  let R : ℕ := Nat.floor (p * (b * m : ℝ))
  have hR_le : (R : ℝ) ≤ p * (b * m : ℝ) := Nat.floor_le (by positivity)
  by_cases hv_big : δ₀ * (m : ℝ) ≤ (nonzeroCosetCount O : ℝ)
  · -- Case 1: `v(O) ≥ δ₀ m` — drop the 3rd constraint and square `ball_in_coset_le`!
    have hsub : (univ.filter fun xy : (Fin m → Fin b → 𝔽) × (Fin m → Fin b → 𝔽) =>
          (∀ i : Fin m, Submodule.Quotient.mk (p := U) (xy.1 i) = O i) ∧
          (∀ i : Fin m, Submodule.Quotient.mk (p := U) (xy.2 i) = O i) ∧
          blockHammingWt xy.1 ≤ R ∧ blockHammingWt xy.2 ≤ R ∧
          blockHammingWt (fun i => (a₁ : 𝔽) • xy.1 i + (a₂ : 𝔽) • xy.2 i + v i) ≤ R) ⊆
        (univ.filter fun x : Fin m → Fin b → 𝔽 =>
          (∀ i : Fin m, Submodule.Quotient.mk (p := U) (x i) = O i) ∧ blockHammingWt x ≤ R) ×ˢ
        (univ.filter fun y : Fin m → Fin b → 𝔽 =>
          (∀ i : Fin m, Submodule.Quotient.mk (p := U) (y i) = O i) ∧ blockHammingWt y ≤ R) := by
      intro xy hxy
      simp only [mem_filter, mem_univ, true_and, mem_product] at hxy ⊢
      exact ⟨⟨hxy.1, hxy.2.2.1⟩, ⟨hxy.2.1, hxy.2.2.2.1⟩⟩
    have hcard_le : ((univ.filter fun xy : (Fin m → Fin b → 𝔽) × (Fin m → Fin b → 𝔽) =>
          (∀ i : Fin m, Submodule.Quotient.mk (p := U) (xy.1 i) = O i) ∧
          (∀ i : Fin m, Submodule.Quotient.mk (p := U) (xy.2 i) = O i) ∧
          blockHammingWt xy.1 ≤ R ∧ blockHammingWt xy.2 ≤ R ∧
          blockHammingWt (fun i => (a₁ : 𝔽) • xy.1 i + (a₂ : 𝔽) • xy.2 i + v i) ≤ R).card : ℝ) ≤
        ((univ.filter fun x : Fin m → Fin b → 𝔽 =>
          (∀ i : Fin m, Submodule.Quotient.mk (p := U) (x i) = O i) ∧ blockHammingWt x ≤ R).card : ℝ) ^ 2 := by
      have h1 : _ ≤ _ := Finset.card_le_card hsub
      rw [Finset.card_product, ← sq] at h1
      exact_mod_cast h1
    have hball := ball_in_coset_le U hp0.le hz0 hz1 hF_eq O
    have hsq : ((univ.filter fun x : Fin m → Fin b → 𝔽 =>
          (∀ i : Fin m, Submodule.Quotient.mk (p := U) (x i) = O i) ∧ blockHammingWt x ≤ R).card : ℝ) ^ 2 ≤
        z_star⁻¹ ^ 2 * (cosetBudget U p z_star O) ^ 2 * (cosetBeta U z_star) ^ (2 * nonzeroCosetCount O) := by
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hball 2
      have hrew : (z_star⁻¹ * cosetBudget U p z_star O * (cosetBeta U z_star) ^ nonzeroCosetCount O) ^ 2 =
          z_star⁻¹ ^ 2 * (cosetBudget U p z_star O) ^ 2 * (cosetBeta U z_star) ^ (2 * nonzeroCosetCount O) := by
        rw [two_mul, pow_add]; ring
      linarith
    have hβ_pow : (cosetBeta U z_star) ^ (2 * nonzeroCosetCount O) ≤ (Fintype.card 𝔽 : ℝ) ^ (-γ * (m : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hβ0, Real.rpow_def_of_pos hq_pos]
      apply Real.exp_le_exp.mpr
      have hlogβ_neg : Real.log (cosetBeta U z_star) < 0 := Real.log_neg hβ0 hβ1
      have hγ_le : γ ≤ γ₁ := min_le_left _ _
      have hγ1_eq : Real.log (Fintype.card 𝔽 : ℝ) * (-γ₁ * (m : ℝ)) =
          Real.log (cosetBeta U z_star) * (2 * δ₀ * (m : ℝ)) := by
        dsimp only [γ₁, logq]; rw [Real.log_inv]; field_simp [hlogq_pos.ne']
      have h1 : Real.log (cosetBeta U z_star) * ((2 * nonzeroCosetCount O : ℕ) : ℝ) ≤
          Real.log (cosetBeta U z_star) * (2 * δ₀ * (m : ℝ)) := by
        have hcast : ((2 * nonzeroCosetCount O : ℕ) : ℝ) = 2 * (nonzeroCosetCount O : ℝ) := by push_cast; ring
        rw [hcast]
        exact mul_le_mul_of_nonpos_left (by linarith) hlogβ_neg.le
      have h2 : Real.log (Fintype.card 𝔽 : ℝ) * (-γ₁ * (m : ℝ)) ≤
          Real.log (Fintype.card 𝔽 : ℝ) * (-γ * (m : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hlogq_pos.le
        have := mul_le_mul_of_nonneg_right hγ_le (Nat.cast_nonneg m)
        linarith
      linarith
    calc _ ≤ z_star⁻¹ ^ 2 * (cosetBudget U p z_star O) ^ 2 * (cosetBeta U z_star) ^ (2 * nonzeroCosetCount O) :=
          hcard_le.trans hsq
      _ ≤ z_star⁻¹ ^ 2 * (cosetBudget U p z_star O) ^ 2 * (Fintype.card 𝔽 : ℝ) ^ (-γ * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hβ_pow (by positivity)
  · -- Case 2: `v(O) < δ₀ m` — product tilt `μ_O` + Hoeffding on `wt(a₁ X + a₂ Y + v)`!
    push Not at hv_big
    -- Parametrize `O_i` by `u_i : U ↦ Quotient.out (O i) + u_i.1` with distribution `μ_{O_i}` on `U`!
    let rep : Fin m → Fin b → 𝔽 := fun i => Quotient.out (O i)
    let μ_blk : Fin m → U × U → ℝ := fun i uv =>
      (z_star ^ hammingWt (rep i + uv.1.1) / cosetWeightEnum U (rep i) z_star) *
      (z_star ^ hammingWt (rep i + uv.2.1) / cosetWeightEnum U (rep i) z_star)
    have hA_blk_pos : ∀ i : Fin m, 0 < cosetWeightEnum U (rep i) z_star := by
      intro i; unfold cosetWeightEnum
      exact Finset.sum_pos (fun u _ => pow_pos hz0 _) ⟨0, mem_univ 0⟩
    have hμ_prob : ∀ i : Fin m, IsProbDist (μ_blk i) := by
      intro i
      refine ⟨fun uv => mul_nonneg (div_nonneg (pow_nonneg hz0.le _) (hA_blk_pos i).le)
          (div_nonneg (pow_nonneg hz0.le _) (hA_blk_pos i).le), ?_⟩
      dsimp only [μ_blk]
      rw [Fintype.sum_prod_type]
      have h1 : ∀ u : U, ∑ w : U, (z_star ^ hammingWt (rep i + u.1) / cosetWeightEnum U (rep i) z_star) *
            (z_star ^ hammingWt (rep i + w.1) / cosetWeightEnum U (rep i) z_star) =
          z_star ^ hammingWt (rep i + u.1) / cosetWeightEnum U (rep i) z_star := by
        intro u; rw [← Finset.mul_sum, ← Finset.sum_div]
        change _ * (cosetWeightEnum U (rep i) z_star / cosetWeightEnum U (rep i) z_star) = _
        rw [div_self (hA_blk_pos i).ne', mul_one]
      simp_rw [h1, ← Finset.sum_div]
      exact div_self (hA_blk_pos i).ne'
    -- Lower bound `μ_O(x) μ_O(y) ≥ M_O^{-2}` on `(O ∩ B(0, R))^2`
    have hM_pos : 0 < cosetBudget U p z_star O := by unfold cosetBudget; positivity
    have hprod_coset_le : ∏ i : Fin m, cosetWeightEnum U (rep i) z_star ≤
        (innerWeightEnum U z_star) ^ m * (cosetBeta U z_star) ^ (nonzeroCosetCount O) := by
      have hper : ∀ i : Fin m, cosetWeightEnum U (rep i) z_star ≤
          innerWeightEnum U z_star * (if O i ≠ 0 then cosetBeta U z_star else 1) := by
        intro i
        by_cases h0 : O i = 0
        · rw [h0, if_neg (not_not.mpr rfl), mul_one]; dsimp only [rep]; rw [h0, cosetWeightEnum_zero_coset]
        · rw [if_pos h0]
          have h1 := cosetWeightEnum_le_beta_sq U hz0 (O i) h0
          have h2 : (cosetBeta U z_star) ^ 2 ≤ cosetBeta U z_star := by nlinarith
          have h3 := mul_le_mul_of_nonneg_right h2 hApos.le
          linarith
      calc ∏ i : Fin m, cosetWeightEnum U (rep i) z_star
          ≤ ∏ i : Fin m, (innerWeightEnum U z_star * (if O i ≠ 0 then cosetBeta U z_star else 1)) := by
            gcongr with i _
            · intro i _; unfold cosetWeightEnum; exact Finset.sum_nonneg fun x _ => pow_nonneg hz0.le _
            · exact hper i
        _ = (innerWeightEnum U z_star) ^ m * (cosetBeta U z_star) ^ (nonzeroCosetCount O) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]; rfl
    -- Define block weight function `f i uv = hammingWt (a₁ (rep i + uv.1) + a₂ (rep i + uv.2) + v i)`
    let f_blk : Fin m → U × U → ℝ := fun i uv =>
      (hammingWt ((a₁ : 𝔽) • (rep i + uv.1.1) + (a₂ : 𝔽) • (rep i + uv.2.1) + v i) : ℝ)
    -- On every zero-coset block `O i = 0`, `E[f_blk i] ≥ b p + Δ₀`!
    have hmean_zero_blk : ∀ i : Fin m, O i = 0 →
        (b : ℝ) * p + Δ₀ ≤ ∑ uv : U × U, μ_blk i uv * f_blk i uv := by
      intro i hOi
      have hrep_in : rep i ∈ U := (Submodule.Quotient.mk_eq_zero U).mp (by dsimp only [rep]; rw [Submodule.Quotient.mk_out, hOi])
      let u_rep : U := ⟨rep i, hrep_in⟩
      -- Shift `(uv.1, uv.2) ↦ (uv.1 - u_rep, uv.2 - u_rep)` so `rep i + uv.1 = uv.1'`!
      have hshift_eq : ∑ uv : U × U, μ_blk i uv * f_blk i uv =
          ∑ uv : U × U, (innerTilt U z_star uv.1 * innerTilt U z_star uv.2) *
            (hammingWt ((a₁ : 𝔽) • uv.1.1 + (a₂ : 𝔽) • uv.2.1 + v i) : ℝ) := by
        let e : U × U ≃ U × U := Equiv.prodCongr (Equiv.addLeft u_rep) (Equiv.addLeft u_rep)
        rw [← Equiv.sum_comp e.symm]
        apply Finset.sum_congr rfl; intro uv _
        have h1 : rep i + (e.symm uv).1.1 = uv.1.1 := by
          change rep i + (-u_rep.1 + uv.1.1) = uv.1.1; dsimp only [u_rep]; abel
        have h2 : rep i + (e.symm uv).2.1 = uv.2.1 := by
          change rep i + (-u_rep.1 + uv.2.1) = uv.2.1; dsimp only [u_rep]; abel
        have hAeq : cosetWeightEnum U (rep i) z_star = innerWeightEnum U z_star := by
          dsimp only [rep]; rw [hOi, cosetWeightEnum_zero_coset]
        dsimp only [μ_blk, f_blk, innerTilt]
        rw [h1, h2, hAeq]
      rw [hshift_eq]
      -- Expand `hammingWt` by coordinate `j : Fin b` and show `Pr[a₁ X_j + a₂ Y_j + v_{i,j} ≠ 0] ≥ p̃_j`!
      have hwt_exp : ∀ x : Fin b → 𝔽, (hammingWt x : ℝ) = ∑ j : Fin b, if x j ≠ 0 then (1 : ℝ) else 0 := by
        intro x; unfold hammingWt; rw [Finset.card_filter, Nat.cast_sum]
        apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
      simp_rw [hwt_exp, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hper_j : ∀ j : Fin b,
          coordNonzeroProb U z_star j + coordNonzeroProb U z_star j *
            (1 - (Fintype.card 𝔽 : ℝ) / ((Fintype.card 𝔽 : ℝ) - 1) * coordNonzeroProb U z_star j) ≤
          ∑ uv : U × U, (innerTilt U z_star uv.1 * innerTilt U z_star uv.2) *
            (if ((a₁ : 𝔽) • uv.1.1 + (a₂ : 𝔽) • uv.2.1 + v i) j ≠ 0 then (1 : ℝ) else 0) := by
        intro j
        obtain ⟨hpj0, hpj1, hunif_j, hzero_j⟩ := hplur j
        let pj := coordNonzeroProb U z_star j
        -- Compute `Pr[a₁ X_j + a₂ Y_j = γ]` for any `γ : 𝔽`:
        -- `Pr[a₁ X_j = α]` is `1 - pj` if `α = 0`, else `pj / (q - 1)`!
        have hscale_prob : ∀ (a : 𝔽ˣ) (α : 𝔽),
            (∑ x ∈ univ.filter (fun x : U => (a : 𝔽) * x.1 j = α), innerTilt U z_star x) =
              if α = 0 then 1 - pj else pj / ((Fintype.card 𝔽 : ℝ) - 1) := by
          intro a α
          have hfilt : (univ.filter fun x : U => (a : 𝔽) * x.1 j = α) =
              (univ.filter fun x : U => x.1 j = ((a⁻¹ : 𝔽ˣ) : 𝔽) * α) := by
            ext x; simp only [mem_filter, mem_univ, true_and]
            constructor
            · intro h; rw [← h, ← mul_assoc]; simp
            · intro h; rw [h, ← mul_assoc]; simp
          rw [hfilt]
          by_cases hα0 : α = 0
          · subst hα0; simp [hzero_j, pj]
          · have hne : ((a⁻¹ : 𝔽ˣ) : 𝔽) * α ≠ 0 := mul_ne_zero a⁻¹.ne_zero hα0
            rw [if_neg hα0, hunif_j _ hne]
        -- Let `γ₀ = -(v i j)`. Then `Pr[a₁ X_j + a₂ Y_j + v_{i,j} ≠ 0] = 1 - Pr[a₁ X_j + a₂ Y_j = γ₀]`.
        let γ₀ : 𝔽 := -(v i j)
        have hcomp : ∑ uv : U × U, (innerTilt U z_star uv.1 * innerTilt U z_star uv.2) *
              (if ((a₁ : 𝔽) • uv.1.1 + (a₂ : 𝔽) • uv.2.1 + v i) j ≠ 0 then (1 : ℝ) else 0) =
            1 - ∑ uv : U × U, (innerTilt U z_star uv.1 * innerTilt U z_star uv.2) *
              (if (a₁ : 𝔽) * uv.1.1 j + (a₂ : 𝔽) * uv.2.1 j = γ₀ then (1 : ℝ) else 0) := by
          have htot : ∑ uv : U × U, innerTilt U z_star uv.1 * innerTilt U z_star uv.2 = 1 := by
            rw [Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum, (innerTilt_isProbDist U hz0).2, mul_one]
            exact (innerTilt_isProbDist U hz0).2
          have hadd : ∀ uv : U × U,
              (innerTilt U z_star uv.1 * innerTilt U z_star uv.2) *
                (if ((a₁ : 𝔽) • uv.1.1 + (a₂ : 𝔽) • uv.2.1 + v i) j ≠ 0 then (1 : ℝ) else 0) +
              (innerTilt U z_star uv.1 * innerTilt U z_star uv.2) *
                (if (a₁ : 𝔽) * uv.1.1 j + (a₂ : 𝔽) * uv.2.1 j = γ₀ then (1 : ℝ) else 0) =
              innerTilt U z_star uv.1 * innerTilt U z_star uv.2 := by
            intro uv
            have hiff : ((a₁ : 𝔽) • uv.1.1 + (a₂ : 𝔽) • uv.2.1 + v i) j = 0 ↔
                (a₁ : 𝔽) * uv.1.1 j + (a₂ : 𝔽) * uv.2.1 j = γ₀ := by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, γ₀]
              exact ⟨fun h => eq_neg_of_add_eq_zero_left h, fun h => by rw [h, neg_add_cancel]⟩
            by_cases h0 : (a₁ : 𝔽) * uv.1.1 j + (a₂ : 𝔽) * uv.2.1 j = γ₀
            · have h1 := hiff.mpr h0; rw [if_neg (not_not.mpr h1), if_pos h0]; ring
            · have h1 : ((a₁ : 𝔽) • uv.1.1 + (a₂ : 𝔽) • uv.2.1 + v i) j ≠ 0 := fun h => h0 (hiff.mp h)
              rw [if_pos h1, if_neg h0]; ring
          have hsum := Finset.sum_congr (s₁ := (univ : Finset (U × U))) rfl fun uv _ => hadd uv
          rw [Finset.sum_add_distrib, htot] at hsum
          linarith
        rw [hcomp]
        -- Compute `Pr[a₁ X_j + a₂ Y_j = γ₀] = ∑ α, Pr[a₁ X_j = α] * Pr[a₂ Y_j = γ₀ - α]`
        have hconv : ∑ uv : U × U, (innerTilt U z_star uv.1 * innerTilt U z_star uv.2) *
              (if (a₁ : 𝔽) * uv.1.1 j + (a₂ : 𝔽) * uv.2.1 j = γ₀ then (1 : ℝ) else 0) =
            ∑ α : 𝔽, (if α = 0 then 1 - pj else pj / ((Fintype.card 𝔽 : ℝ) - 1)) *
              (if γ₀ - α = 0 then 1 - pj else pj / ((Fintype.card 𝔽 : ℝ) - 1)) := by
          have hfib : ∑ uv : U × U, (innerTilt U z_star uv.1 * innerTilt U z_star uv.2) *
                (if (a₁ : 𝔽) * uv.1.1 j + (a₂ : 𝔽) * uv.2.1 j = γ₀ then (1 : ℝ) else 0) =
              ∑ α : 𝔽, ∑ x ∈ univ.filter (fun x : U => (a₁ : 𝔽) * x.1 j = α),
                ∑ y ∈ univ.filter (fun y : U => (a₂ : 𝔽) * y.1 j = γ₀ - α),
                  innerTilt U z_star x * innerTilt U z_star y := by
            rw [Fintype.sum_prod_type]
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : U => (a₁ : 𝔽) * x.1 j) (fun _ _ => mem_univ _)]
            apply Finset.sum_congr rfl; intro α _
            apply Finset.sum_congr rfl; intro x hx
            have hxα : (a₁ : 𝔽) * x.1 j = α := (mem_filter.mp hx).2
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro y _
            have hiff : (a₁ : 𝔽) * x.1 j + (a₂ : 𝔽) * y.1 j = γ₀ ↔ (a₂ : 𝔽) * y.1 j = γ₀ - α := by
              rw [hxα]; exact ⟨fun h => eq_sub_of_add_eq' h, fun h => by rw [h, add_sub_cancel]⟩
            by_cases hy : (a₂ : 𝔽) * y.1 j = γ₀ - α
            · rw [if_pos (hiff.mpr hy), if_pos hy, mul_one]
            · rw [if_neg (fun h => hy (hiff.mp h)), if_neg hy, mul_zero]
          rw [hfib]
          apply Finset.sum_congr rfl; intro α _
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hscale_prob a₁ α, hscale_prob a₂ (γ₀ - α)]
        rw [hconv]
        -- Upper bound `∑ α, f(α) * f(γ₀ - α) ≤ (1 - pj)^2 + (q - 1) * (pj / (q - 1))^2` (achieved at `γ₀ = 0`)!
        have hconv_le : ∑ α : 𝔽, (if α = 0 then 1 - pj else pj / ((Fintype.card 𝔽 : ℝ) - 1)) *
              (if γ₀ - α = 0 then 1 - pj else pj / ((Fintype.card 𝔽 : ℝ) - 1)) ≤
            (1 - pj) ^ 2 + pj ^ 2 / ((Fintype.card 𝔽 : ℝ) - 1) := by
          -- By Cauchy-Schwarz `∑ f(α) f(γ₀ - α) ≤ √(∑ f(α)^2) * √(∑ f(γ₀ - α)^2) = ∑ f(α)^2`!
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset 𝔽)
            (fun α => if α = 0 then 1 - pj else pj / ((Fintype.card 𝔽 : ℝ) - 1))
            (fun α => if γ₀ - α = 0 then 1 - pj else pj / ((Fintype.card 𝔽 : ℝ) - 1))
          have hsum_sq : ∑ α : 𝔽, (if α = 0 then 1 - pj else pj / ((Fintype.card 𝔽 : ℝ) - 1)) ^ 2 =
              (1 - pj) ^ 2 + pj ^ 2 / ((Fintype.card 𝔽 : ℝ) - 1) := by
            rw [← Finset.add_sum_erase _ _ (mem_univ (0 : 𝔽))]
            simp only [↓reduceIte]
            have hrest : ∀ α ∈ univ.erase (0 : 𝔽),
                (if α = 0 then 1 - pj else pj / ((Fintype.card 𝔽 : ℝ) - 1)) ^ 2 =
                (pj / ((Fintype.card 𝔽 : ℝ) - 1)) ^ 2 := fun α hα => by simp [(mem_erase.mp hα).1]
            rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem (mem_univ 0),
                Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
            field_simp [hq1_pos.ne']
          have hsum_sq2 : ∑ α : 𝔽, (if γ₀ - α = 0 then 1 - pj else pj / ((Fintype.card 𝔽 : ℝ) - 1)) ^ 2 =
              (1 - pj) ^ 2 + pj ^ 2 / ((Fintype.card 𝔽 : ℝ) - 1) := by
            let e_sub : 𝔽 ≃ 𝔽 := Equiv.subLeft γ₀
            rw [← hsum_sq, ← Equiv.sum_comp e_sub (fun β => (if β = 0 then 1 - pj else pj / ((Fintype.card 𝔽 : ℝ) - 1)) ^ 2)]
            rfl
          rw [hsum_sq, hsum_sq2, ← sq] at hcs
          have hnn_rhs : 0 ≤ (1 - pj) ^ 2 + pj ^ 2 / ((Fintype.card 𝔽 : ℝ) - 1) := by positivity
          have hnn_lhs : 0 ≤ ∑ α : 𝔽, (if α = 0 then 1 - pj else pj / ((Fintype.card 𝔽 : ℝ) - 1)) *
              (if γ₀ - α = 0 then 1 - pj else pj / ((Fintype.card 𝔽 : ℝ) - 1)) := by
            apply Finset.sum_nonneg; intro α _
            have h1 : 0 ≤ 1 - pj := by linarith [show 0 ≤ 1 / (Fintype.card 𝔽 : ℝ) by positivity]
            split_ifs <;> positivity
          nlinarith [sq_nonneg ((∑ α : 𝔽, (if α = 0 then 1 - pj else pj / ((Fintype.card 𝔽 : ℝ) - 1)) *
              (if γ₀ - α = 0 then 1 - pj else pj / ((Fintype.card 𝔽 : ℝ) - 1))) -
              ((1 - pj) ^ 2 + pj ^ 2 / ((Fintype.card 𝔽 : ℝ) - 1)))]
        have halg : 1 - ((1 - pj) ^ 2 + pj ^ 2 / ((Fintype.card 𝔽 : ℝ) - 1)) =
            pj + pj * (1 - (Fintype.card 𝔽 : ℝ) / ((Fintype.card 𝔽 : ℝ) - 1) * pj) := by
          field_simp [hq1_pos.ne']; ring
        linarith
      calc (b : ℝ) * p + Δ₀
          = ∑ j : Fin b, (coordNonzeroProb U z_star j + coordNonzeroProb U z_star j *
              (1 - (Fintype.card 𝔽 : ℝ) / ((Fintype.card 𝔽 : ℝ) - 1) * coordNonzeroProb U z_star j)) := by
            rw [Finset.sum_add_distrib, hsum_pj]
        _ ≤ _ := Finset.sum_le_sum fun j _ => hper_j j
    -- Sum expectations over all `m` blocks: `E[∑ f_blk i] ≥ (1 - δ₀) m (b p + Δ₀) = p b m + (1/2) Δ₀ m`
    have hmean_tot : (R : ℝ) + Δ₀ * (m : ℝ) / 2 ≤ ∑ i : Fin m, ∑ uv : U × U, μ_blk i uv * f_blk i uv := by
      have hzero_cnt : (1 - δ₀) * (m : ℝ) ≤ ((univ.filter fun i : Fin m => O i = 0).card : ℝ) := by
        have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (p := fun i => O i = 0)
        simp only [Finset.card_univ, Fintype.card_fin] at htot
        have hne_eq : (univ.filter fun i : Fin m => ¬ O i = 0).card = nonzeroCosetCount O := rfl
        rw [hne_eq] at htot
        have hcast : ((univ.filter fun i : Fin m => O i = 0).card : ℝ) + (nonzeroCosetCount O : ℝ) = (m : ℝ) := by
          exact_mod_cast htot
        linarith
      have h1 : (1 - δ₀) * (m : ℝ) * ((b : ℝ) * p + Δ₀) ≤
          ∑ i : Fin m, ∑ uv : U × U, μ_blk i uv * f_blk i uv := by
        calc (1 - δ₀) * (m : ℝ) * ((b : ℝ) * p + Δ₀)
            ≤ ((univ.filter fun i : Fin m => O i = 0).card : ℝ) * ((b : ℝ) * p + Δ₀) :=
              mul_le_mul_of_nonneg_right hzero_cnt (by positivity)
          _ = ∑ _i ∈ univ.filter (fun i : Fin m => O i = 0), ((b : ℝ) * p + Δ₀) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ univ.filter (fun i : Fin m => O i = 0), ∑ uv : U × U, μ_blk i uv * f_blk i uv :=
              Finset.sum_le_sum fun i hi => hmean_zero_blk i (mem_filter.mp hi).2
          _ ≤ ∑ i : Fin m, ∑ uv : U × U, μ_blk i uv * f_blk i uv := by
              apply Finset.sum_le_univ_sum_of_nonneg; intro i
              exact Finset.sum_nonneg fun uv _ => mul_nonneg ((hμ_prob i).1 uv) (Nat.cast_nonneg _)
      have h2 : (1 - δ₀) * ((b : ℝ) * p + Δ₀) = (b : ℝ) * p + Δ₀ / 2 := by
        dsimp only [δ₀]; field_simp [(by positivity : (0 : ℝ) < (b : ℝ) * p + Δ₀).ne']; ring
      nlinarith
    -- Apply `hoeffding_prod_lower` on `[0, b]` with deviation `t = Δ₀ * m / 2`!
    have hhoeff := hoeffding_prod_lower (m := m) (by omega) μ_blk hμ_prob f_blk (a := 0) (b := (b : ℝ))
      (by positivity)
      (fun i uv => Nat.cast_nonneg _)
      (fun i uv => by
        dsimp only [f_blk]
        have : hammingWt ((a₁ : 𝔽) • (rep i + uv.1.1) + (a₂ : 𝔽) • (rep i + uv.2.1) + v i) ≤ b :=
          (Finset.card_filter_le _ _).trans (by simp)
        exact_mod_cast this)
      (t := Δ₀ * (m : ℝ) / 2) (by positivity)
    -- Convert count to `M_O^2 * Pr_{μ_O}[∑ f_blk i ≤ R]`!
    have hcard_le_prob : ((univ.filter fun xy : (Fin m → Fin b → 𝔽) × (Fin m → Fin b → 𝔽) =>
          (∀ i : Fin m, Submodule.Quotient.mk (p := U) (xy.1 i) = O i) ∧
          (∀ i : Fin m, Submodule.Quotient.mk (p := U) (xy.2 i) = O i) ∧
          blockHammingWt xy.1 ≤ R ∧ blockHammingWt xy.2 ≤ R ∧
          blockHammingWt (fun i => (a₁ : 𝔽) • xy.1 i + (a₂ : 𝔽) • xy.2 i + v i) ≤ R).card : ℝ) ≤
        (cosetBudget U p z_star O) ^ 2 *
          (∑ z : Fin m → U × U,
            if (∑ i : Fin m, f_blk i (z i)) ≤ (R : ℝ) then ∏ i : Fin m, μ_blk i (z i) else 0) := by
      -- Map each valid `(x, y)` injectively to `z : Fin m → U × U` via `z i = (x i - rep i, y i - rep i)`
      let S_good := univ.filter fun xy : (Fin m → Fin b → 𝔽) × (Fin m → Fin b → 𝔽) =>
        (∀ i : Fin m, Submodule.Quotient.mk (p := U) (xy.1 i) = O i) ∧
        (∀ i : Fin m, Submodule.Quotient.mk (p := U) (xy.2 i) = O i) ∧
        blockHammingWt xy.1 ≤ R ∧ blockHammingWt xy.2 ≤ R ∧
        blockHammingWt (fun i => (a₁ : 𝔽) • xy.1 i + (a₂ : 𝔽) • xy.2 i + v i) ≤ R
      let T_good := univ.filter fun z : Fin m → U × U =>
        (∑ i : Fin m, hammingWt (rep i + (z i).1.1)) ≤ R ∧
        (∑ i : Fin m, hammingWt (rep i + (z i).2.1)) ≤ R ∧
        (∑ i : Fin m, f_blk i (z i)) ≤ (R : ℝ)
      have hcard_eq : S_good.card = T_good.card := by
        symm
        refine Finset.card_nbij (fun (z : Fin m → U × U) =>
            (fun i => rep i + (z i).1.1, fun i => rep i + (z i).2.1)) ?_ ?_ ?_
        · intro z hz
          simp only [Finset.mem_coe, T_good, S_good, mem_filter, mem_univ, true_and] at hz ⊢
          refine ⟨fun i => ?_, fun i => ?_, hz.1, hz.2.1, ?_⟩
          · rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero U).mpr (z i).1.2, add_zero]
            exact Quotient.out_eq (O i)
          · rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero U).mpr (z i).2.2, add_zero]
            exact Quotient.out_eq (O i)
          · have hsum_eq : (∑ i : Fin m, f_blk i (z i)) =
                (blockHammingWt (fun i => (a₁ : 𝔽) • (rep i + (z i).1.1) + (a₂ : 𝔽) • (rep i + (z i).2.1) + v i) : ℝ) := by
              unfold blockHammingWt; rw [Nat.cast_sum]
            rw [hsum_eq] at hz
            exact_mod_cast hz.2.2
        · intro z₁ _ z₂ _ heq
          funext i
          have h1 := congr_fun (congr_arg Prod.fst heq) i
          have h2 := congr_fun (congr_arg Prod.snd heq) i
          exact Prod.ext (Subtype.ext (add_left_cancel h1)) (Subtype.ext (add_left_cancel h2))
        · intro xy hxy
          simp only [Finset.mem_coe, T_good, S_good, mem_filter, mem_univ, true_and] at hxy ⊢
          let z : Fin m → U × U := fun i =>
            (⟨xy.1 i - rep i, (Submodule.Quotient.eq U).mp (by rw [hxy.1 i]; exact (Quotient.out_eq (O i)).symm)⟩,
             ⟨xy.2 i - rep i, (Submodule.Quotient.eq U).mp (by rw [hxy.2.1 i]; exact (Quotient.out_eq (O i)).symm)⟩)
          have hrew1 : ∀ i, rep i + (z i).1.1 = xy.1 i := fun i => by simp [z]
          have hrew2 : ∀ i, rep i + (z i).2.1 = xy.2 i := fun i => by simp [z]
          refine ⟨z, ?_, ?_⟩
          · simp only [Finset.mem_coe, T_good, mem_filter, mem_univ, true_and]
            refine ⟨?_, ?_, ?_⟩
            · simp_rw [hrew1]; exact hxy.2.2.1
            · simp_rw [hrew2]; exact hxy.2.2.2.1
            · have : (∑ i : Fin m, f_blk i (z i)) = (blockHammingWt (fun i => (a₁ : 𝔽) • xy.1 i + (a₂ : 𝔽) • xy.2 i + v i) : ℝ) := by
                unfold blockHammingWt; rw [Nat.cast_sum]; apply Finset.sum_congr rfl; intro i _
                dsimp only [f_blk]; rw [hrew1 i, hrew2 i]
              rw [this]; exact_mod_cast hxy.2.2.2.2
          · exact Prod.ext (funext hrew1) (funext hrew2)
      -- For every `z ∈ T_good`, `1 ≤ M_O^2 * ∏ i, μ_blk i (z i)`!
      have hper_z : ∀ z ∈ T_good, (1 : ℝ) ≤ (cosetBudget U p z_star O) ^ 2 * ∏ i : Fin m, μ_blk i (z i) := by
        intro z hz
        simp only [T_good, mem_filter, mem_univ, true_and] at hz
        have hprod_eq : ∏ i : Fin m, μ_blk i (z i) =
            (z_star ^ (∑ i : Fin m, hammingWt (rep i + (z i).1.1)) *
             z_star ^ (∑ i : Fin m, hammingWt (rep i + (z i).2.1))) /
            (∏ i : Fin m, cosetWeightEnum U (rep i) z_star) ^ 2 := by
          dsimp only [μ_blk]
          rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_div_distrib,
              Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
          ring
        rw [hprod_eq]
        have hden_pos : 0 < (∏ i : Fin m, cosetWeightEnum U (rep i) z_star) ^ 2 :=
          pow_pos (Finset.prod_pos fun i _ => hA_blk_pos i) 2
        have hden_le : (∏ i : Fin m, cosetWeightEnum U (rep i) z_star) ^ 2 ≤
            ((innerWeightEnum U z_star) ^ m * (cosetBeta U z_star) ^ (nonzeroCosetCount O)) ^ 2 :=
          pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => (hA_blk_pos i).le) hprod_coset_le 2
        have hnum_ge : z_star ^ (2 * p * (b : ℝ) * (m : ℝ)) ≤
            z_star ^ (∑ i : Fin m, hammingWt (rep i + (z i).1.1)) *
            z_star ^ (∑ i : Fin m, hammingWt (rep i + (z i).2.1)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hz0]
          apply Real.rpow_le_rpow_of_exponent_ge hz0 hz1.le
          have h1 : ((∑ i : Fin m, hammingWt (rep i + (z i).1.1) : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hz.1
          have h2 : ((∑ i : Fin m, hammingWt (rep i + (z i).2.1) : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hz.2.1
          nlinarith
        have hM2_eq : (cosetBudget U p z_star O) ^ 2 =
            ((innerWeightEnum U z_star) ^ m * (cosetBeta U z_star) ^ (nonzeroCosetCount O)) ^ 2 *
              z_star ^ (-(2 * p * (b : ℝ) * (m : ℝ))) := by
          unfold cosetBudget
          rw [q_pow_mF_eq hz0 hF_eq, mul_pow, mul_pow, ← Real.rpow_natCast (z_star ^ (-p * (b : ℝ) * (m : ℝ))) 2,
              ← Real.rpow_mul hz0.le]
          have : -p * (b : ℝ) * (m : ℝ) * (2 : ℕ) = -(2 * p * (b : ℝ) * (m : ℝ)) := by push_cast; ring
          rw [this]; ring
        have h1 : (1 : ℝ) ≤ (cosetBudget U p z_star O) ^ 2 *
            (z_star ^ (2 * p * (b : ℝ) * (m : ℝ)) /
              ((innerWeightEnum U z_star) ^ m * (cosetBeta U z_star) ^ (nonzeroCosetCount O)) ^ 2) := by
          rw [hM2_eq]
          have hpos_A : 0 < ((innerWeightEnum U z_star) ^ m * (cosetBeta U z_star) ^ (nonzeroCosetCount O)) ^ 2 := by
            positivity
          have hcancel : z_star ^ (-(2 * p * (b : ℝ) * (m : ℝ))) * z_star ^ (2 * p * (b : ℝ) * (m : ℝ)) = 1 := by
            rw [← Real.rpow_add hz0]; simp
          have hrew : ((innerWeightEnum U z_star) ^ m * (cosetBeta U z_star) ^ nonzeroCosetCount O) ^ 2 *
                z_star ^ (-(2 * p * (b : ℝ) * (m : ℝ))) *
                (z_star ^ (2 * p * (b : ℝ) * (m : ℝ)) /
                  ((innerWeightEnum U z_star) ^ m * (cosetBeta U z_star) ^ nonzeroCosetCount O) ^ 2) =
              z_star ^ (-(2 * p * (b : ℝ) * (m : ℝ))) * z_star ^ (2 * p * (b : ℝ) * (m : ℝ)) := by
            field_simp [hpos_A.ne']
          rw [hrew, hcancel]
        have hfrac : z_star ^ (2 * p * (b : ℝ) * (m : ℝ)) /
              ((innerWeightEnum U z_star) ^ m * (cosetBeta U z_star) ^ (nonzeroCosetCount O)) ^ 2 ≤
            (z_star ^ (∑ i : Fin m, hammingWt (rep i + (z i).1.1)) *
             z_star ^ (∑ i : Fin m, hammingWt (rep i + (z i).2.1))) /
            (∏ i : Fin m, cosetWeightEnum U (rep i) z_star) ^ 2 :=
          div_le_div₀ (by positivity) hnum_ge hden_pos hden_le
        exact h1.trans (mul_le_mul_of_nonneg_left hfrac (by positivity))
      change (S_good.card : ℝ) ≤ _
      rw [hcard_eq]
      calc (T_good.card : ℝ)
          = ∑ _z ∈ T_good, (1 : ℝ) := by simp
        _ ≤ ∑ z ∈ T_good, (cosetBudget U p z_star O) ^ 2 * ∏ i : Fin m, μ_blk i (z i) :=
            Finset.sum_le_sum hper_z
        _ = (cosetBudget U p z_star O) ^ 2 * ∑ z ∈ T_good, ∏ i : Fin m, μ_blk i (z i) := by
            rw [← Finset.mul_sum]
        _ ≤ (cosetBudget U p z_star O) ^ 2 *
              ∑ z : Fin m → U × U, if (∑ i : Fin m, f_blk i (z i)) ≤ (R : ℝ) then ∏ i : Fin m, μ_blk i (z i) else 0 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [← Finset.sum_filter]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro z hz; exact mem_filter.mpr ⟨mem_univ z, (mem_filter.mp hz).2.2.2⟩
            · intro z _ _; exact Finset.prod_nonneg fun i _ => (hμ_prob i).1 _
    have hexp_le : Real.exp (-2 * (Δ₀ * (m : ℝ) / 2) ^ 2 / ((m : ℝ) * ((b : ℝ) - 0) ^ 2)) ≤
        (Fintype.card 𝔽 : ℝ) ^ (-γ * (m : ℝ)) := by
      rw [Real.rpow_def_of_pos hq_pos]
      apply Real.exp_le_exp.mpr
      have hγ_le : γ ≤ γ₂ := min_le_right _ _
      have hlhs : -2 * (Δ₀ * (m : ℝ) / 2) ^ 2 / ((m : ℝ) * ((b : ℝ) - 0) ^ 2) =
          Real.log (Fintype.card 𝔽 : ℝ) * (-γ₂ * (m : ℝ)) := by
        dsimp only [γ₂]
        have hm_pos : (0 : ℝ) < m := by positivity
        have hb_rpos : (0 : ℝ) < b := by exact_mod_cast hb_pos
        field_simp [hm_pos.ne', hb_rpos.ne', hlogq_pos.ne']; ring
      rw [hlhs]
      apply mul_le_mul_of_nonneg_left _ hlogq_pos.le
      have := mul_le_mul_of_nonneg_right hγ_le (Nat.cast_nonneg m)
      linarith
    have hprob_le : (∑ z : Fin m → U × U,
          if (∑ i : Fin m, f_blk i (z i)) ≤ (R : ℝ) then ∏ i : Fin m, μ_blk i (z i) else 0) ≤
        Real.exp (-2 * (Δ₀ * (m : ℝ) / 2) ^ 2 / ((m : ℝ) * ((b : ℝ) - 0) ^ 2)) := by
      refine le_trans (Finset.sum_le_sum fun z _ => ?_) hhoeff
      have hnn : 0 ≤ ∏ i : Fin m, μ_blk i (z i) := Finset.prod_nonneg fun i _ => (hμ_prob i).1 _
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 (by linarith)
      · exact hnn
      · exact le_rfl
    have hzinv_ge1 : 1 ≤ z_star⁻¹ ^ 2 := by
      have : 1 ≤ z_star⁻¹ := (one_le_inv₀ hz0).mpr hz1.le
      nlinarith
    calc _ ≤ (cosetBudget U p z_star O) ^ 2 * (Fintype.card 𝔽 : ℝ) ^ (-γ * (m : ℝ)) :=
          hcard_le_prob.trans (mul_le_mul_of_nonneg_left (hprob_le.trans hexp_le) (by positivity))
      _ ≤ z_star⁻¹ ^ 2 * (cosetBudget U p z_star O) ^ 2 * (Fintype.card 𝔽 : ℝ) ^ (-γ * (m : ℝ)) := by
          have h1 : (cosetBudget U p z_star O) ^ 2 * (Fintype.card 𝔽 : ℝ) ^ (-γ * (m : ℝ)) =
              1 * ((cosetBudget U p z_star O) ^ 2 * (Fintype.card 𝔽 : ℝ) ^ (-γ * (m : ℝ))) := (one_mul _).symm
          rw [h1, mul_assoc]
          exact mul_le_mul_of_nonneg_right hzinv_ge1 (by positivity)

set_option maxHeartbeats 800000 in
/-- **Lemma 9(2) (`lem:tri-save`)**: Shifted-Ball Cauchy-Schwarz Saving.
For every `τ ∈ (0, 1)`, there exists `γ' = γ'(q, U, p, τ) > 0` such that for all `m ≥ 1`,
every coset `O` of `U^m`, every nonzero scalar `a ∈ 𝔽ˣ`, and every shift `v : Fin m → Fin b → 𝔽`
with `v i ∈ (1 - a) O i` (i.e. `a x + v ∈ O` whenever `x ∈ O`) and `wt(v) > τ b m`,
`|{x ∈ O : wt(x) ≤ R ∧ wt(a x + v) ≤ R}| ≤ z_*^{-1} M_O q^{-γ' m}`. -/
theorem lem_cs_shifted_ball {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (hU : FullSupport U) (hd : 0 < Module.finrank 𝔽 U)
    {p z_star τ : ℝ} (hp0 : 0 ≤ p) (hz0 : 0 < z_star) (hz1 : z_star < 1)
    (hF : innerRateExp U p =
      logq (Fintype.card 𝔽) (innerWeightEnum U z_star) - (b : ℝ) * p * logq (Fintype.card 𝔽) z_star)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∃ γ' > (0 : ℝ), ∀ (m : ℕ), 1 ≤ m →
      ∀ (O : Fin m → (Fin b → 𝔽) ⧸ U) (a : 𝔽ˣ) (v : Fin m → Fin b → 𝔽),
        (∀ i : Fin m, Submodule.Quotient.mk (p := U) (v i) = (1 - (a : 𝔽)) • O i) →
        τ * (b : ℝ) * (m : ℝ) < (blockHammingWt v : ℝ) →
        ((univ.filter fun x : Fin m → Fin b → 𝔽 =>
            (∀ i : Fin m, Submodule.Quotient.mk (p := U) (x i) = O i) ∧
            blockHammingWt x ≤ Nat.floor (p * (b * m : ℝ)) ∧
            blockHammingWt (fun i => (a : 𝔽) • x i + v i) ≤ Nat.floor (p * (b * m : ℝ))).card : ℝ) ≤
          z_star⁻¹ * cosetBudget U p z_star O * (Fintype.card 𝔽 : ℝ) ^ (-γ' * (m : ℝ)) := by
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  have hq_pos : (0 : ℝ) < Fintype.card 𝔽 := by positivity
  have hlogq_pos : 0 < Real.log (Fintype.card 𝔽 : ℝ) := logq_pos_base hq2
  have hApos := innerWeightEnum_pos U hz0
  obtain ⟨hβ0, hβ1⟩ := cosetBeta_mem_Ioo U hz0 hz1
  -- Strict Cauchy-Schwarz contraction on `U` for any `(a : 𝔽ˣ, v₀ ∈ U \ {0})`:
  -- `S(a, v₀) = ∑_{x ∈ U} z_*^{(wt(x) + wt(a x + v₀)) / 2} < A(z_*)`!
  have hstrict_U : ∀ (a : 𝔽ˣ) (v₀ : U), v₀ ≠ 0 →
      (∑ x : U, Real.sqrt (z_star ^ hammingWt x.1) * Real.sqrt (z_star ^ hammingWt ((a : 𝔽) • x.1 + v₀.1))) <
        innerWeightEnum U z_star := by
    intro a v₀ hv₀
    let f : U → ℝ := fun x => Real.sqrt (z_star ^ hammingWt x.1)
    let g : U → ℝ := fun x => Real.sqrt (z_star ^ hammingWt ((a : 𝔽) • x.1 + v₀.1))
    -- Note `∑ f^2 = ∑ g^2 = A(z_*)` because `x ↦ a x + v₀` is a bijection on `U`!
    have hf2 : ∑ x : U, f x ^ 2 = innerWeightEnum U z_star := by
      unfold innerWeightEnum cosetWeightEnum
      apply Finset.sum_congr rfl; intro x _
      dsimp only [f]; rw [Real.sq_sqrt (pow_nonneg hz0.le _), zero_add]
    have hg2 : ∑ x : U, g x ^ 2 = innerWeightEnum U z_star := by
      let e : U ≃ U :=
        { toFun := fun x => (a : 𝔽) • x + v₀
          invFun := fun y => ((a⁻¹ : 𝔽ˣ) : 𝔽) • (y - v₀)
          left_inv := fun x => by simp [smul_smul]
          right_inv := fun y => by simp [smul_sub, smul_smul] }
      rw [← hf2, ← Equiv.sum_comp e (fun x => f x ^ 2)]
      apply Finset.sum_congr rfl; intro x _
      dsimp only [f, g, e]; rfl
    -- By `∑ (f x - g x)^2 > 0`, `2 ∑ f g = ∑ f^2 + ∑ g^2 - ∑ (f - g)^2 < 2 A(z_*)`!
    have hdiff_pos : 0 < ∑ x : U, (f x - g x) ^ 2 := by
      apply Finset.sum_pos' (fun x _ => sq_nonneg _)
      refine ⟨0, mem_univ 0, ?_⟩
      apply sq_pos_of_ne_zero
      have hwt_pos : 0 < hammingWt v₀.1 := by
        by_contra h0; have : hammingWt v₀.1 = 0 := by omega
        rw [hammingWt_eq_zero_iff] at this; exact hv₀ (Subtype.ext this)
      have hf0 : f 0 = 1 := by dsimp only [f]; simp [hammingWt_zero]
      have hg0 : g 0 < 1 := by
        dsimp only [g]
        have h1 : (a : 𝔽) • (0 : U).1 + v₀.1 = v₀.1 := by simp
        rw [h1, Real.sqrt_lt' one_pos]
        simpa using pow_lt_one₀ hz0.le hz1 hwt_pos.ne'
      linarith
    have hident : ∑ x : U, (f x - g x) ^ 2 =
        (∑ x : U, f x ^ 2) + (∑ x : U, g x ^ 2) - 2 * ∑ x : U, f x * g x := by
      have h1 : ∀ x : U, (f x - g x) ^ 2 = f x ^ 2 + g x ^ 2 - 2 * (f x * g x) := fun _ => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hf2, hg2] at hident
    linarith
  -- Uniform constant `β₁ ∈ (0, 1)` over the finite set `𝔽ˣ × (U \ {0})`
  have hex_nz : ∃ u₀ : U, u₀ ≠ 0 := by
    by_contra h; push Not at h
    have hbot : U = ⊥ := by
      ext x; simp only [Submodule.mem_bot]
      exact ⟨fun hx => congr_arg Subtype.val (h ⟨x, hx⟩), fun h0 => h0 ▸ U.zero_mem⟩
    rw [hbot, finrank_bot] at hd; omega
  obtain ⟨u₀, hu₀⟩ := hex_nz
  let pairsNZ : Finset (𝔽ˣ × U) := univ.filter fun p => p.2 ≠ 0
  have hpairs_ne : pairsNZ.Nonempty := ⟨(1, u₀), mem_filter.mpr ⟨mem_univ _, hu₀⟩⟩
  let β₁ : ℝ := pairsNZ.sup' hpairs_ne fun av =>
    (∑ x : U, Real.sqrt (z_star ^ hammingWt x.1) *
      Real.sqrt (z_star ^ hammingWt ((av.1 : 𝔽) • x.1 + av.2.1))) / innerWeightEnum U z_star
  have hβ₁_pos : 0 < β₁ := by
    have hpos0 : 0 < (∑ x : U, Real.sqrt (z_star ^ hammingWt x.1) *
        Real.sqrt (z_star ^ hammingWt (((1 : 𝔽ˣ) : 𝔽) • x.1 + u₀.1))) / innerWeightEnum U z_star := by
      apply div_pos _ hApos
      exact Finset.sum_pos (fun x _ => mul_pos (Real.sqrt_pos.mpr (pow_pos hz0 _))
        (Real.sqrt_pos.mpr (pow_pos hz0 _))) ⟨0, mem_univ 0⟩
    exact lt_of_lt_of_le hpos0 (Finset.le_sup' (fun av : 𝔽ˣ × U =>
      (∑ x : U, Real.sqrt (z_star ^ hammingWt x.1) *
        Real.sqrt (z_star ^ hammingWt ((av.1 : 𝔽) • x.1 + av.2.1))) / innerWeightEnum U z_star)
      (mem_filter.mpr ⟨mem_univ ((1 : 𝔽ˣ), u₀), hu₀⟩))
  have hβ₁_lt1 : β₁ < 1 := by
    rw [Finset.sup'_lt_iff]
    intro av hav
    exact (div_lt_one hApos).mpr (hstrict_U av.1 av.2 (mem_filter.mp hav).2)
  let β_star : ℝ := max (cosetBeta U z_star) β₁
  have hβs_pos : 0 < β_star := lt_of_lt_of_le hβ0 (le_max_left _ _)
  have hβs_lt1 : β_star < 1 := max_lt hβ1 hβ₁_lt1
  let γ' : ℝ := τ * logq (Fintype.card 𝔽) β_star⁻¹
  have hγ'_pos : 0 < γ' := by
    dsimp only [γ', logq]
    have hlog_inv : 0 < Real.log β_star⁻¹ := by rw [Real.log_inv]; linarith [Real.log_neg hβs_pos hβs_lt1]
    positivity
  refine ⟨γ', hγ'_pos, ?_⟩
  intro m hm O a v hv_coset hv_wt
  let R : ℕ := Nat.floor (p * (b * m : ℝ))
  have hR_gt : p * (b * m : ℝ) - 1 < (R : ℝ) := by linarith [Nat.lt_floor_add_one (p * (b * m : ℝ))]
  let rep : Fin m → Fin b → 𝔽 := fun i => Quotient.out (O i)
  -- Blockwise CS factor `S_i = ∑_{u ∈ U} √(z_*^{wt(rep i + u)}) * √(z_*^{wt(a(rep i + u) + v i)})`
  let S_blk : Fin m → ℝ := fun i =>
    ∑ u : U, Real.sqrt (z_star ^ hammingWt (rep i + u.1)) *
      Real.sqrt (z_star ^ hammingWt ((a : 𝔽) • (rep i + u.1) + v i))
  have hS_nn : ∀ i : Fin m, 0 ≤ S_blk i := fun i =>
    Finset.sum_nonneg fun u _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  -- On every block `i`, `S_i ≤ A_{O_i}(z_*)` by Cauchy-Schwarz (since `x ↦ a x + v i` permutes `O_i`)!
  have hS_le_coset : ∀ i : Fin m, S_blk i ≤ cosetWeightEnum U (rep i) z_star := by
    intro i
    -- `a * rep i + v i - rep i ∈ U` since `mk (v i) = (1 - a) O i`
    have hshift_in : (a : 𝔽) • rep i + v i - rep i ∈ U := by
      rw [← Submodule.Quotient.mk_eq_zero U, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add,
          Submodule.Quotient.mk_smul, hv_coset i]
      have hrep_eq : Submodule.Quotient.mk (p := U) (rep i) = O i := Quotient.out_eq (O i)
      rw [hrep_eq, sub_smul, one_smul]; abel
    let w_shift : U := ⟨(a : 𝔽) • rep i + v i - rep i, hshift_in⟩
    let e_i : U ≃ U :=
      { toFun := fun u => (a : 𝔽) • u + w_shift
        invFun := fun y => ((a⁻¹ : 𝔽ˣ) : 𝔽) • (y - w_shift)
        left_inv := fun u => by simp [smul_smul]
        right_inv := fun y => by simp [smul_sub, smul_smul] }
    have hrew_i : ∀ u : U, (a : 𝔽) • (rep i + u.1) + v i = rep i + (e_i u).1 := by
      intro u
      change (a : 𝔽) • (rep i + u.1) + v i = rep i + ((a : 𝔽) • u.1 + ((a : 𝔽) • rep i + v i - rep i))
      rw [smul_add]; abel
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset U)
      (fun u => Real.sqrt (z_star ^ hammingWt (rep i + u.1)))
      (fun u => Real.sqrt (z_star ^ hammingWt ((a : 𝔽) • (rep i + u.1) + v i)))
    have hsq1 : ∑ u : U, (Real.sqrt (z_star ^ hammingWt (rep i + u.1))) ^ 2 = cosetWeightEnum U (rep i) z_star := by
      unfold cosetWeightEnum; apply Finset.sum_congr rfl; intro u _; exact Real.sq_sqrt (pow_nonneg hz0.le _)
    have hsq2 : ∑ u : U, (Real.sqrt (z_star ^ hammingWt ((a : 𝔽) • (rep i + u.1) + v i))) ^ 2 =
        cosetWeightEnum U (rep i) z_star := by
      simp_rw [hrew_i]
      rw [← hsq1, ← Equiv.sum_comp e_i (fun u => (Real.sqrt (z_star ^ hammingWt (rep i + u.1))) ^ 2)]
    rw [hsq1, hsq2, ← sq] at hcs
    have hA_i_nn : 0 ≤ cosetWeightEnum U (rep i) z_star := Finset.sum_nonneg fun u _ => pow_nonneg hz0.le _
    nlinarith [sq_nonneg (S_blk i - cosetWeightEnum U (rep i) z_star), hS_nn i]
  -- Stronger per-block bound: `S_i ≤ A(z_*) * β^{1[O_i ≠ 0]} * β_*^{1[v_i ≠ 0]}`!
  have hS_bound : ∀ i : Fin m, S_blk i ≤
      innerWeightEnum U z_star * (if O i ≠ 0 then cosetBeta U z_star else 1) *
        (if v i ≠ 0 then β_star else 1) := by
    intro i
    by_cases hOi : O i = 0
    · rw [hOi, if_neg (not_not.mpr rfl), mul_one]
      by_cases hvi : v i = 0
      · rw [if_neg (not_not.mpr hvi), mul_one]
        calc S_blk i ≤ cosetWeightEnum U (rep i) z_star := hS_le_coset i
          _ = innerWeightEnum U z_star := by dsimp only [rep]; rw [hOi, cosetWeightEnum_zero_coset]
      · rw [if_pos hvi]
        -- Since `O i = 0`, `v i ∈ U \ {0}` and `rep i ∈ U`, so shifting `u ↦ u - rep i` gives `S_i ≤ β₁ A(z_*) ≤ β_* A(z_*)`!
        have hv_inU : v i ∈ U := (Submodule.Quotient.mk_eq_zero U).mp (by rw [hv_coset i, hOi, smul_zero])
        have hrep_inU : rep i ∈ U := (Submodule.Quotient.mk_eq_zero U).mp (by dsimp only [rep]; rw [Submodule.Quotient.mk_out, hOi])
        let v_u : U := ⟨v i, hv_inU⟩
        let rep_u : U := ⟨rep i, hrep_inU⟩
        have hvu_nz : v_u ≠ 0 := fun h => hvi (congr_arg Subtype.val h)
        have hS_eq : S_blk i = ∑ u : U, Real.sqrt (z_star ^ hammingWt u.1) *
            Real.sqrt (z_star ^ hammingWt ((a : 𝔽) • u.1 + v_u.1)) := by
          dsimp only [S_blk]
          rw [← Equiv.sum_comp (Equiv.addLeft rep_u) (fun u => Real.sqrt (z_star ^ hammingWt u.1) *
              Real.sqrt (z_star ^ hammingWt ((a : 𝔽) • u.1 + v_u.1)))]
          rfl
        rw [hS_eq]
        have hle_β1 : (∑ u : U, Real.sqrt (z_star ^ hammingWt u.1) *
            Real.sqrt (z_star ^ hammingWt ((a : 𝔽) • u.1 + v_u.1))) / innerWeightEnum U z_star ≤ β₁ :=
          Finset.le_sup' (fun av : 𝔽ˣ × U => (∑ x : U, Real.sqrt (z_star ^ hammingWt x.1) *
            Real.sqrt (z_star ^ hammingWt ((av.1 : 𝔽) • x.1 + av.2.1))) / innerWeightEnum U z_star)
            (mem_filter.mpr ⟨mem_univ (a, v_u), hvu_nz⟩)
        have h1 := (div_le_iff₀ hApos).mp hle_β1
        calc _ ≤ β₁ * innerWeightEnum U z_star := h1
          _ ≤ β_star * innerWeightEnum U z_star := mul_le_mul_of_nonneg_right (le_max_right _ _) hApos.le
          _ = innerWeightEnum U z_star * β_star := mul_comm _ _
    · rw [if_pos hOi]
      have h1 : S_blk i ≤ (cosetBeta U z_star) ^ 2 * innerWeightEnum U z_star :=
        (hS_le_coset i).trans (cosetWeightEnum_le_beta_sq U hz0 (O i) hOi)
      by_cases hvi : v i = 0
      · rw [if_neg (not_not.mpr hvi), mul_one]
        have hβ_sq : (cosetBeta U z_star) ^ 2 ≤ cosetBeta U z_star := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hβ_sq hApos.le]
      · rw [if_pos hvi]
        have hβ_le : cosetBeta U z_star ≤ β_star := le_max_left _ _
        have h2 : (cosetBeta U z_star) ^ 2 ≤ cosetBeta U z_star * β_star := by
          rw [sq]; exact mul_le_mul_of_nonneg_left hβ_le hβ0.le
        have h3 := mul_le_mul_of_nonneg_right h2 hApos.le
        linarith
  -- At least `τ m` blocks have `v i ≠ 0` (since `wt(v) > τ b m` and each block has weight `≤ b`)
  have hnz_v_ge : τ * (m : ℝ) ≤ ((univ.filter fun i : Fin m => v i ≠ 0).card : ℝ) := by
    have hb_pos : 0 < b := by
      by_contra hb0; have : b = 0 := by omega
      subst this; simp [blockHammingWt, hammingWt] at hv_wt
    have hwt_le : blockHammingWt v ≤ (univ.filter fun i : Fin m => v i ≠ 0).card * b := by
      unfold blockHammingWt
      calc ∑ i : Fin m, hammingWt (v i)
          ≤ ∑ i : Fin m, if v i ≠ 0 then b else 0 := Finset.sum_le_sum fun i _ => by
              by_cases h0 : v i = 0
              · simp [h0, hammingWt_zero]
              · rw [if_pos h0]
                exact (Finset.card_filter_le _ _).trans (by simp)
        _ = (univ.filter fun i : Fin m => v i ≠ 0).card * b := by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hcast : (blockHammingWt v : ℝ) ≤ ((univ.filter fun i : Fin m => v i ≠ 0).card : ℝ) * (b : ℝ) := by
      exact_mod_cast hwt_le
    have hb_rpos : (0 : ℝ) < b := by exact_mod_cast hb_pos
    nlinarith
  -- Product bound `∏ S_i ≤ A(z_*)^m * β^{v(O)} * β_*^{τ m}`
  have hprod_S : ∏ i : Fin m, S_blk i ≤
      (innerWeightEnum U z_star) ^ m * (cosetBeta U z_star) ^ (nonzeroCosetCount O) *
        (Fintype.card 𝔽 : ℝ) ^ (-γ' * (m : ℝ)) := by
    calc ∏ i : Fin m, S_blk i
        ≤ ∏ i : Fin m, (innerWeightEnum U z_star * (if O i ≠ 0 then cosetBeta U z_star else 1) *
            (if v i ≠ 0 then β_star else 1)) := by
          gcongr with i _
          exact hS_bound i
      _ = (innerWeightEnum U z_star) ^ m * (cosetBeta U z_star) ^ (nonzeroCosetCount O) *
            β_star ^ (univ.filter fun i : Fin m => v i ≠ 0).card := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
              Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]; rfl
      _ ≤ (innerWeightEnum U z_star) ^ m * (cosetBeta U z_star) ^ (nonzeroCosetCount O) *
            (Fintype.card 𝔽 : ℝ) ^ (-γ' * (m : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hβs_pos, Real.rpow_def_of_pos hq_pos]
          apply Real.exp_le_exp.mpr
          have hlog_neg : Real.log β_star < 0 := Real.log_neg hβs_pos hβs_lt1
          have hrhs : Real.log (Fintype.card 𝔽 : ℝ) * (-γ' * (m : ℝ)) = Real.log β_star * (τ * (m : ℝ)) := by
            dsimp only [γ', logq]; rw [Real.log_inv]; field_simp [hlogq_pos.ne']
          rw [hrhs]
          exact mul_le_mul_of_nonpos_left hnz_v_ge hlog_neg.le
  -- Connect count to `z_*^{-R} * ∏ S_i`
  have hcard_le : ((univ.filter fun x : Fin m → Fin b → 𝔽 =>
        (∀ i : Fin m, Submodule.Quotient.mk (p := U) (x i) = O i) ∧
        blockHammingWt x ≤ R ∧
        blockHammingWt (fun i => (a : 𝔽) • x i + v i) ≤ R).card : ℝ) ≤
      z_star ^ (-(R : ℝ)) * ∏ i : Fin m, S_blk i := by
    have hprod_exp : ∏ i : Fin m, S_blk i =
        ∑ u : Fin m → U, ∏ i : Fin m,
          Real.sqrt (z_star ^ hammingWt (rep i + (u i).1)) *
          Real.sqrt (z_star ^ hammingWt ((a : 𝔽) • (rep i + (u i).1) + v i)) :=
      Fintype.prod_sum _
    rw [hprod_exp, Finset.mul_sum]
    -- Biject filtered `x` into `u : Fin m → U` via `x i = rep i + (u i).1`
    let T_good := univ.filter fun u : Fin m → U =>
      blockHammingWt (fun i => rep i + (u i).1) ≤ R ∧
      blockHammingWt (fun i => (a : 𝔽) • (rep i + (u i).1) + v i) ≤ R
    have hcard_eq : (univ.filter fun x : Fin m → Fin b → 𝔽 =>
          (∀ i : Fin m, Submodule.Quotient.mk (p := U) (x i) = O i) ∧
          blockHammingWt x ≤ R ∧
          blockHammingWt (fun i => (a : 𝔽) • x i + v i) ≤ R).card = T_good.card := by
      symm
      refine Finset.card_nbij (fun (u : Fin m → U) (i : Fin m) => rep i + (u i).1) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_coe, T_good, mem_filter, mem_univ, true_and] at hu ⊢
        refine ⟨fun i => ?_, hu.1, hu.2⟩
        rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero U).mpr (u i).2, add_zero]
        exact Quotient.out_eq (O i)
      · intro u₁ _ u₂ _ heq; funext i; exact Subtype.ext (add_left_cancel (congr_fun heq i))
      · intro x hx
        simp only [Finset.mem_coe, T_good, mem_filter, mem_univ, true_and] at hx ⊢
        let u : Fin m → U := fun i =>
          ⟨x i - rep i, (Submodule.Quotient.eq U).mp (by rw [hx.1 i]; exact (Quotient.out_eq (O i)).symm)⟩
        have hrew : (fun i => rep i + (u i).1) = x := funext fun i => by simp [u]
        have hrew' : ∀ i, rep i + (u i).1 = x i := fun i => congr_fun hrew i
        exact ⟨u, mem_filter.mpr ⟨mem_univ u, by simp_rw [hrew']; exact hx.2.1, by simp_rw [hrew']; exact hx.2.2⟩, hrew⟩
    rw [hcard_eq]
    calc (T_good.card : ℝ)
        = ∑ _u ∈ T_good, (1 : ℝ) := by simp
      _ ≤ ∑ u ∈ T_good, z_star ^ (-(R : ℝ)) * ∏ i : Fin m,
            (Real.sqrt (z_star ^ hammingWt (rep i + (u i).1)) *
             Real.sqrt (z_star ^ hammingWt ((a : 𝔽) • (rep i + (u i).1) + v i))) := by
          apply Finset.sum_le_sum; intro u hu
          simp only [T_good, mem_filter, mem_univ, true_and] at hu
          have hprod_sqrt : ∏ i : Fin m,
                (Real.sqrt (z_star ^ hammingWt (rep i + (u i).1)) *
                 Real.sqrt (z_star ^ hammingWt ((a : 𝔽) • (rep i + (u i).1) + v i))) =
              z_star ^ (((blockHammingWt (fun i => rep i + (u i).1) : ℝ) +
                (blockHammingWt (fun i => (a : 𝔽) • (rep i + (u i).1) + v i) : ℝ)) / 2) := by
            have hterm : ∀ i : Fin m,
                Real.sqrt (z_star ^ hammingWt (rep i + (u i).1)) *
                Real.sqrt (z_star ^ hammingWt ((a : 𝔽) • (rep i + (u i).1) + v i)) =
                z_star ^ (((hammingWt (rep i + (u i).1) : ℝ) +
                  (hammingWt ((a : 𝔽) • (rep i + (u i).1) + v i) : ℝ)) / 2) := by
              intro i
              rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
                  ← Real.rpow_mul hz0.le, ← Real.rpow_mul hz0.le, ← Real.rpow_add hz0]
              congr 1; ring
            simp_rw [hterm]
            rw [← Real.rpow_sum_of_pos hz0]
            congr 1
            unfold blockHammingWt
            rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib, Finset.sum_div]
          rw [hprod_sqrt, ← Real.rpow_add hz0]
          apply Real.one_le_rpow_of_pos_of_le_one_of_nonpos hz0 hz1.le
          have h1 : (blockHammingWt (fun i => rep i + (u i).1) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hu.1
          have h2 : (blockHammingWt (fun i => (a : 𝔽) • (rep i + (u i).1) + v i) : ℝ) ≤ (R : ℝ) := by
            exact_mod_cast hu.2
          linarith
      _ ≤ ∑ u : Fin m → U, z_star ^ (-(R : ℝ)) * ∏ i : Fin m,
            (Real.sqrt (z_star ^ hammingWt (rep i + (u i).1)) *
             Real.sqrt (z_star ^ hammingWt ((a : 𝔽) • (rep i + (u i).1) + v i))) :=
          Finset.sum_le_univ_sum_of_nonneg fun u => mul_nonneg (Real.rpow_pos_of_pos hz0 _).le
            (Finset.prod_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hzR_le : z_star ^ (-(R : ℝ)) ≤ z_star⁻¹ * z_star ^ (-p * (b : ℝ) * (m : ℝ)) := by
    rw [← Real.rpow_neg_one z_star, ← Real.rpow_add hz0]
    exact Real.rpow_le_rpow_of_exponent_ge hz0 hz1.le (by
      have hR_le : (R : ℝ) ≤ p * ((b : ℝ) * (m : ℝ)) := by
        simpa using Nat.floor_le (by positivity : (0 : ℝ) ≤ p * (b * m : ℝ))
      have : -p * (b : ℝ) * (m : ℝ) = -(p * ((b : ℝ) * (m : ℝ))) := by ring
      linarith)
  calc _ ≤ z_star ^ (-(R : ℝ)) * ∏ i : Fin m, S_blk i := hcard_le
    _ ≤ (z_star⁻¹ * z_star ^ (-p * (b : ℝ) * (m : ℝ))) *
          ((innerWeightEnum U z_star) ^ m * (cosetBeta U z_star) ^ (nonzeroCosetCount O) *
            (Fintype.card 𝔽 : ℝ) ^ (-γ' * (m : ℝ))) :=
        mul_le_mul hzR_le hprod_S (Finset.prod_nonneg fun i _ => hS_nn i) (by positivity)
    _ = z_star⁻¹ * (((innerWeightEnum U z_star) ^ m * z_star ^ (-p * (b : ℝ) * (m : ℝ))) *
          (cosetBeta U z_star) ^ (nonzeroCosetCount O)) * (Fintype.card 𝔽 : ℝ) ^ (-γ' * (m : ℝ)) := by ring
    _ = z_star⁻¹ * cosetBudget U p z_star O * (Fintype.card 𝔽 : ℝ) ^ (-γ' * (m : ℝ)) := by
        rw [← q_pow_mF_eq hz0 hF]; rfl

/-- Number of ordered linearly independent `j`-tuples in a finite-dimensional `𝔽`-vector space `V`:
`∏_{i < j} (q^{dim V} - q^i)`. -/
lemma card_linearIndependent_tuples {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V] [DecidableEq V]
    (j : ℕ) :
    (univ.filter fun f : Fin j → V => LinearIndependent 𝔽 f).card =
      ∏ i ∈ Finset.range j, (Fintype.card 𝔽 ^ Module.finrank 𝔽 V - Fintype.card 𝔽 ^ i) := by
  induction j with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    have huniv : (univ.filter fun f : Fin 0 → V => LinearIndependent 𝔽 f) = univ := by
      ext f; simp [linearIndependent_empty_type]
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
  | succ j ih =>
    rw [Finset.prod_range_succ, ← ih]
    -- Fiber over `f ∘ Fin.castSucc : Fin j → V`
    let S_succ := univ.filter fun f : Fin (j + 1) → V => LinearIndependent 𝔽 f
    let S_prev := univ.filter fun g : Fin j → V => LinearIndependent 𝔽 g
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun f : Fin (j + 1) → V => fun i : Fin j => f i.castSucc) (s := S_succ) (t := S_prev)
      (fun f hf => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2.comp Fin.castSucc (Fin.castSucc_injective j)⟩)
    rw [hfib]
    have hper : ∀ g ∈ S_prev,
        (S_succ.filter fun f => (fun i : Fin j => f i.castSucc) = g).card =
          Fintype.card 𝔽 ^ Module.finrank 𝔽 V - Fintype.card 𝔽 ^ j := by
      intro g hg
      have hgli : LinearIndependent 𝔽 g := (mem_filter.mp hg).2
      let W : Submodule 𝔽 V := Submodule.span 𝔽 (Set.range g)
      have hcard_V : Fintype.card V = Fintype.card 𝔽 ^ Module.finrank 𝔽 V :=
        Module.card_eq_pow_finrank (K := 𝔽) (V := V)
      have hrank_W : Module.finrank 𝔽 W = j := by
        rw [finrank_span_eq_card hgli, Fintype.card_fin]
      have hcard_W : (univ.filter fun v : V => v ∈ W).card = Fintype.card 𝔽 ^ j := by
        have h1 : (univ.filter fun v : V => v ∈ W).card = Fintype.card W := by
          rw [Fintype.card_subtype]
        rw [h1, Module.card_eq_pow_finrank (K := 𝔽) (V := W), hrank_W]
      have hbij : (S_succ.filter fun f => (fun i : Fin j => f i.castSucc) = g).card =
          (univ.filter fun v : V => v ∉ W).card := by
        refine Finset.card_nbij (fun f => f (Fin.last j)) ?_ ?_ ?_
        · intro f hf
          simp only [Finset.mem_coe, S_succ, mem_filter, mem_univ, true_and] at hf ⊢
          intro hmem
          -- If `f (Fin.last j) ∈ span (range g)`, then `f` is linearly dependent!
          have hmem' : f (Fin.last j) ∈ Submodule.span 𝔽 (f '' (Set.range (Fin.castSucc : Fin j → Fin (j + 1)))) := by
            rw [← Set.range_comp]; simpa [Function.comp_def, hf.2] using hmem
          have hnot := hf.1.notMem_span_image (s := Set.range (Fin.castSucc : Fin j → Fin (j + 1)))
            (by rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi)
          exact hnot hmem'
        · intro f₁ hf₁ f₂ hf₂ heq
          simp only [Finset.mem_coe, S_succ, mem_filter, mem_univ, true_and] at hf₁ hf₂
          funext k
          rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
          · exact (congr_fun hf₁.2 i).trans (congr_fun hf₂.2 i).symm
          · exact heq
        · intro v hv
          simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hv
          let f : Fin (j + 1) → V := Fin.snoc (α := fun _ => V) g v
          refine ⟨f, ?_, by simp [f]⟩
          simp only [Finset.mem_coe, S_succ, mem_filter, mem_univ, true_and]
          refine ⟨?_, funext fun i => by simp [f]⟩
          rw [Fintype.linearIndependent_iff]
          intro c hc
          rw [Fin.sum_univ_castSucc] at hc
          simp only [f, Fin.snoc_castSucc, Fin.snoc_last] at hc
          have hclast : c (Fin.last j) = 0 := by
            by_contra hne
            have hmem : v ∈ W := by
              have h1 : c (Fin.last j) • v = -(∑ i : Fin j, c i.castSucc • g i) := eq_neg_of_add_eq_zero_right hc
              have h2 : v = (c (Fin.last j))⁻¹ • -(∑ i : Fin j, c i.castSucc • g i) := by
                rw [← h1, inv_smul_smul₀ hne]
              rw [h2]
              exact W.smul_mem _ (W.neg_mem (W.sum_mem fun i _ => W.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)))
            exact hv hmem
          rw [hclast, zero_smul, add_zero] at hc
          intro k
          rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
          · exact Fintype.linearIndependent_iff.mp hgli (fun i => c i.castSucc) hc i
          · exact hclast
      rw [hbij]
      have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset V)) (p := fun v => v ∈ W)
      rw [Finset.card_univ, hcard_V, hcard_W] at htot
      omega
    rw [Finset.sum_congr rfl hper, Finset.sum_const, smul_eq_mul]

private lemma card_subspaces_mul_gl {E : Type*} [AddCommGroup E] [Module 𝔽 E] [Fintype E] [DecidableEq E]
    (j : ℕ) :
    (univ.filter fun C : Submodule 𝔽 E => Module.finrank 𝔽 C = j).card *
      (∏ i ∈ Finset.range j, (Fintype.card 𝔽 ^ j - Fintype.card 𝔽 ^ i)) =
    ∏ i ∈ Finset.range j, (Fintype.card 𝔽 ^ Module.finrank 𝔽 E - Fintype.card 𝔽 ^ i) := by
  rw [← card_linearIndependent_tuples (𝔽 := 𝔽) (V := E) j]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun g : Fin j → E => Submodule.span 𝔽 (Set.range g))
    (s := univ.filter fun g : Fin j → E => LinearIndependent 𝔽 g)
    (t := univ.filter fun C : Submodule 𝔽 E => Module.finrank 𝔽 C = j)
    (fun g hg => mem_filter.mpr ⟨mem_univ _, by rw [finrank_span_eq_card (mem_filter.mp hg).2, Fintype.card_fin]⟩)
  rw [hfib]
  have hper : ∀ C ∈ univ.filter (fun C : Submodule 𝔽 E => Module.finrank 𝔽 C = j),
      ((univ.filter fun g : Fin j → E => LinearIndependent 𝔽 g).filter
        fun g => Submodule.span 𝔽 (Set.range g) = C).card =
      ∏ i ∈ Finset.range j, (Fintype.card 𝔽 ^ j - Fintype.card 𝔽 ^ i) := by
    intro C hC
    have hCj : Module.finrank 𝔽 C = j := (mem_filter.mp hC).2
    have hcardC := card_linearIndependent_tuples (𝔽 := 𝔽) (V := C) j
    rw [hCj] at hcardC
    rw [← hcardC]
    symm
    refine Finset.card_nbij (fun (g : Fin j → C) (i : Fin j) => (g i).1) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hg ⊢
      have hli : LinearIndependent 𝔽 (fun i => (g i).1) :=
        LinearIndependent.map' hg C.subtype C.ker_subtype
      refine ⟨hli, ?_⟩
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (g i).2
      · rw [finrank_span_eq_card hli, Fintype.card_fin, hCj]
    · intro g₁ _ g₂ _ heq; funext i; exact Subtype.ext (congr_fun heq i)
    · intro g hg
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hg ⊢
      have hmem : ∀ i : Fin j, g i ∈ C := fun i => hg.2 ▸ Submodule.subset_span ⟨i, rfl⟩
      refine ⟨fun i => ⟨g i, hmem i⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
      exact LinearIndependent.of_comp C.subtype hg.1
  rw [Finset.sum_congr rfl hper, Finset.sum_const, smul_eq_mul]

/-- Exact Gaussian-binomial inclusion probability for a fixed `ℓ`-subspace `W ≤ V` inside a uniform
`k`-subspace of an `n`-dimensional `𝔽`-vector space `V` (`ℓ ≤ k ≤ n`):
`|{C ∈ kSubspaces(V, k) | W ≤ C}| / |kSubspaces(V, k)| = ∏_{i < ℓ} (q^k - q^i) / (q^n - q^i)`. -/
lemma subspace_incl_prob_exact {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V] [DecidableEq V]
    {k ℓ : ℕ} (hℓk : ℓ ≤ k) (hkn : k ≤ Module.finrank 𝔽 V)
    (W : Submodule 𝔽 V) (hW : Module.finrank 𝔽 W = ℓ) :
    (((univ.filter fun C : Submodule 𝔽 V => Module.finrank 𝔽 C = k ∧ W ≤ C).card : ℝ) /
      ((univ.filter fun C : Submodule 𝔽 V => Module.finrank 𝔽 C = k).card : ℝ)) =
      ∏ i ∈ Finset.range ℓ,
        ((Fintype.card 𝔽 : ℝ) ^ k - (Fintype.card 𝔽 : ℝ) ^ i) /
        ((Fintype.card 𝔽 : ℝ) ^ Module.finrank 𝔽 V - (Fintype.card 𝔽 : ℝ) ^ i) := by
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  -- Biject `{C ≤ V | finrank C = k ∧ W ≤ C}` with `{C' ≤ V ⧸ W | finrank C' = k - ℓ}`
  have hquot_card : (univ.filter fun C : Submodule 𝔽 V => Module.finrank 𝔽 C = k ∧ W ≤ C).card =
      (univ.filter fun C' : Submodule 𝔽 (V ⧸ W) => Module.finrank 𝔽 C' = k - ℓ).card := by
    refine Finset.card_nbij (fun C => C.map W.mkQ) ?_ ?_ ?_
    · intro C hC
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hC ⊢
      have hker : LinearMap.ker (W.mkQ.domRestrict C) = W.comap C.subtype := by
        ext ⟨x, hx⟩; simp [Submodule.Quotient.mk_eq_zero]
      have hdim_ker : Module.finrank 𝔽 (LinearMap.ker (W.mkQ.domRestrict C)) = ℓ := by
        rw [hker]
        have heq : (W.comap C.subtype).map C.subtype = W := by
          rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hC.2]
        rw [← hW]; conv_rhs => rw [← heq]
        exact (Submodule.finrank_map_subtype_eq C (W.comap C.subtype)).symm
      have hrn := LinearMap.finrank_range_add_finrank_ker (W.mkQ.domRestrict C)
      have hrange : LinearMap.range (W.mkQ.domRestrict C) = C.map W.mkQ := by
        ext y; simp [Submodule.mem_map]
      rw [hrange, hdim_ker, hC.1] at hrn
      omega
    · intro C₁ hC₁ C₂ hC₂ heq
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hC₁ hC₂
      have h1 := congr_arg (Submodule.comap W.mkQ) heq
      rw [Submodule.comap_map_eq, Submodule.comap_map_eq, Submodule.ker_mkQ,
          sup_eq_left.mpr hC₁.2, sup_eq_left.mpr hC₂.2] at h1
      exact h1
    · intro C' hC'
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hC'
      let C : Submodule 𝔽 V := C'.comap W.mkQ
      have hWC : W ≤ C := by
        intro w hw; simp [C, Submodule.mem_comap, (Submodule.Quotient.mk_eq_zero W).mpr hw]
      have hmap : C.map W.mkQ = C' := Submodule.map_comap_eq_of_surjective W.mkQ_surjective C'
      refine ⟨C, ?_, hmap⟩
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
      refine ⟨?_, hWC⟩
      have hker : LinearMap.ker (W.mkQ.domRestrict C) = W.comap C.subtype := by
        ext ⟨x, hx⟩; simp [Submodule.Quotient.mk_eq_zero]
      have hdim_ker : Module.finrank 𝔽 (LinearMap.ker (W.mkQ.domRestrict C)) = ℓ := by
        rw [hker]
        have heq : (W.comap C.subtype).map C.subtype = W := by
          rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hWC]
        rw [← hW]; conv_rhs => rw [← heq]
        exact (Submodule.finrank_map_subtype_eq C (W.comap C.subtype)).symm
      have hrn := LinearMap.finrank_range_add_finrank_ker (W.mkQ.domRestrict C)
      have hrange : LinearMap.range (W.mkQ.domRestrict C) = C' := by
        rw [← hmap]; ext y; simp [Submodule.mem_map]
      rw [hrange, hdim_ker, hC'] at hrn
      omega
  -- Combine `card_subspaces_mul_gl` on `V` and `V ⧸ W`!
  have hdim_quot : Module.finrank 𝔽 (V ⧸ W) = Module.finrank 𝔽 V - ℓ := by
    have := Submodule.finrank_quotient_add_finrank W; omega
  have hG_V := card_subspaces_mul_gl (𝔽 := 𝔽) (E := V) k
  have hG_Q := card_subspaces_mul_gl (𝔽 := 𝔽) (E := V ⧸ W) (k - ℓ)
  rw [hdim_quot] at hG_Q
  -- Cast both products to `ℝ` and cancel!
  have hcast_prod : ∀ (a b : ℕ), b ≤ a →
      ((∏ i ∈ Finset.range b, (Fintype.card 𝔽 ^ a - Fintype.card 𝔽 ^ i) : ℕ) : ℝ) =
      ∏ i ∈ Finset.range b, ((Fintype.card 𝔽 : ℝ) ^ a - (Fintype.card 𝔽 : ℝ) ^ i) := by
    intro a b hba
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl; intro i hi
    have hlt : i < a := lt_of_lt_of_le (Finset.mem_range.mp hi) hba
    have hle : Fintype.card 𝔽 ^ i ≤ Fintype.card 𝔽 ^ a := Nat.pow_le_pow_right (by omega) hlt.le
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]
  have hprod_pos : ∀ (a b : ℕ), b ≤ a →
      (0 : ℝ) < ∏ i ∈ Finset.range b, ((Fintype.card 𝔽 : ℝ) ^ a - (Fintype.card 𝔽 : ℝ) ^ i) := by
    intro a b hba
    apply Finset.prod_pos; intro i hi
    have hlt : i < a := lt_of_lt_of_le (Finset.mem_range.mp hi) hba
    have : (Fintype.card 𝔽 : ℝ) ^ i < (Fintype.card 𝔽 : ℝ) ^ a :=
      pow_lt_pow_right₀ (by exact_mod_cast (by omega : 1 < Fintype.card 𝔽)) hlt
    linarith
  have hG_V_R : ((univ.filter fun C : Submodule 𝔽 V => Module.finrank 𝔽 C = k).card : ℝ) *
      (∏ i ∈ Finset.range k, ((Fintype.card 𝔽 : ℝ) ^ k - (Fintype.card 𝔽 : ℝ) ^ i)) =
      ∏ i ∈ Finset.range k, ((Fintype.card 𝔽 : ℝ) ^ Module.finrank 𝔽 V - (Fintype.card 𝔽 : ℝ) ^ i) := by
    have h1 : (((univ.filter fun C : Submodule 𝔽 V => Module.finrank 𝔽 C = k).card *
        ∏ i ∈ Finset.range k, (Fintype.card 𝔽 ^ k - Fintype.card 𝔽 ^ i) : ℕ) : ℝ) =
        ((∏ i ∈ Finset.range k, (Fintype.card 𝔽 ^ Module.finrank 𝔽 V - Fintype.card 𝔽 ^ i) : ℕ) : ℝ) := by
      exact_mod_cast hG_V
    rw [Nat.cast_mul, hcast_prod k k le_rfl, hcast_prod _ k hkn] at h1
    exact h1
  have hG_Q_R : ((univ.filter fun C : Submodule 𝔽 V => Module.finrank 𝔽 C = k ∧ W ≤ C).card : ℝ) *
      (∏ i ∈ Finset.range (k - ℓ), ((Fintype.card 𝔽 : ℝ) ^ (k - ℓ) - (Fintype.card 𝔽 : ℝ) ^ i)) =
      ∏ i ∈ Finset.range (k - ℓ), ((Fintype.card 𝔽 : ℝ) ^ (Module.finrank 𝔽 V - ℓ) - (Fintype.card 𝔽 : ℝ) ^ i) := by
    rw [hquot_card]
    have h1 : (((univ.filter fun C' : Submodule 𝔽 (V ⧸ W) => Module.finrank 𝔽 C' = k - ℓ).card *
        ∏ i ∈ Finset.range (k - ℓ), (Fintype.card 𝔽 ^ (k - ℓ) - Fintype.card 𝔽 ^ i) : ℕ) : ℝ) =
        ((∏ i ∈ Finset.range (k - ℓ), (Fintype.card 𝔽 ^ (Module.finrank 𝔽 V - ℓ) - Fintype.card 𝔽 ^ i) : ℕ) : ℝ) := by
      exact_mod_cast hG_Q
    rw [Nat.cast_mul, hcast_prod (k - ℓ) (k - ℓ) le_rfl, hcast_prod (Module.finrank 𝔽 V - ℓ) (k - ℓ) (by omega)] at h1
    exact h1
  -- Shift product identity: `∏_{i < k} (q^a - q^i) = (∏_{i < ℓ} (q^a - q^i)) * q^{ℓ (k - ℓ)} * ∏_{j < k - ℓ} (q^{a - ℓ} - q^j)`
  have hshift_prod : ∀ (a : ℕ), k ≤ a →
      (∏ i ∈ Finset.range k, ((Fintype.card 𝔽 : ℝ) ^ a - (Fintype.card 𝔽 : ℝ) ^ i)) =
      (∏ i ∈ Finset.range ℓ, ((Fintype.card 𝔽 : ℝ) ^ a - (Fintype.card 𝔽 : ℝ) ^ i)) *
      ((Fintype.card 𝔽 : ℝ) ^ (ℓ * (k - ℓ))) *
      (∏ j ∈ Finset.range (k - ℓ), ((Fintype.card 𝔽 : ℝ) ^ (a - ℓ) - (Fintype.card 𝔽 : ℝ) ^ j)) := by
    intro a hka
    have hk_eq : k = ℓ + (k - ℓ) := (Nat.add_sub_cancel' hℓk).symm
    conv_lhs => rw [hk_eq]
    rw [Finset.prod_range_add]
    have h2 : ∏ j ∈ Finset.range (k - ℓ), ((Fintype.card 𝔽 : ℝ) ^ a - (Fintype.card 𝔽 : ℝ) ^ (ℓ + j)) =
        (Fintype.card 𝔽 : ℝ) ^ (ℓ * (k - ℓ)) *
        ∏ j ∈ Finset.range (k - ℓ), ((Fintype.card 𝔽 : ℝ) ^ (a - ℓ) - (Fintype.card 𝔽 : ℝ) ^ j) := by
      have hterm : ∀ j : ℕ, (Fintype.card 𝔽 : ℝ) ^ a - (Fintype.card 𝔽 : ℝ) ^ (ℓ + j) =
          (Fintype.card 𝔽 : ℝ) ^ ℓ * ((Fintype.card 𝔽 : ℝ) ^ (a - ℓ) - (Fintype.card 𝔽 : ℝ) ^ j) := by
        intro j
        rw [mul_sub, ← pow_add, ← pow_add, Nat.add_sub_cancel' (le_trans hℓk hka)]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul]
    rw [h2, mul_assoc]
  rw [Finset.prod_div_distrib]
  have hG_V_pos : (0 : ℝ) < (univ.filter fun C : Submodule 𝔽 V => Module.finrank 𝔽 C = k).card := by
    have h1 := hprod_pos (Module.finrank 𝔽 V) k hkn
    have h2 := hprod_pos k k le_rfl
    nlinarith
  have hp1 := hprod_pos (Module.finrank 𝔽 V) ℓ (le_trans hℓk hkn)
  have hp2 := hprod_pos (k - ℓ) (k - ℓ) le_rfl
  have hp3 := hprod_pos (Module.finrank 𝔽 V - ℓ) (k - ℓ) (by omega)
  have hqpow_pos : (0 : ℝ) < (Fintype.card 𝔽 : ℝ) ^ (ℓ * (k - ℓ)) := by positivity
  rw [div_eq_div_iff hG_V_pos.ne' hp1.ne']
  have hsV := hshift_prod (Module.finrank 𝔽 V) hkn
  have hsk := hshift_prod k le_rfl
  -- Multiply both sides by `q^{ℓ(k-ℓ)} * ∏_{j < k-ℓ} (q^{k-ℓ} - q^j) * ∏_{j < k-ℓ} (q^{n-ℓ} - q^j) > 0`!
  have hpos_fac : (0 : ℝ) < (Fintype.card 𝔽 : ℝ) ^ (ℓ * (k - ℓ)) *
      (∏ j ∈ Finset.range (k - ℓ), ((Fintype.card 𝔽 : ℝ) ^ (k - ℓ) - (Fintype.card 𝔽 : ℝ) ^ j)) *
      (∏ j ∈ Finset.range (k - ℓ), ((Fintype.card 𝔽 : ℝ) ^ (Module.finrank 𝔽 V - ℓ) - (Fintype.card 𝔽 : ℝ) ^ j)) := by
    positivity
  apply mul_right_cancel₀ hpos_fac.ne'
  calc ((univ.filter fun C : Submodule 𝔽 V => Module.finrank 𝔽 C = k ∧ W ≤ C).card : ℝ) *
        (∏ i ∈ Finset.range ℓ, ((Fintype.card 𝔽 : ℝ) ^ Module.finrank 𝔽 V - (Fintype.card 𝔽 : ℝ) ^ i)) *
        ((Fintype.card 𝔽 : ℝ) ^ (ℓ * (k - ℓ)) *
          (∏ j ∈ Finset.range (k - ℓ), ((Fintype.card 𝔽 : ℝ) ^ (k - ℓ) - (Fintype.card 𝔽 : ℝ) ^ j)) *
          (∏ j ∈ Finset.range (k - ℓ), ((Fintype.card 𝔽 : ℝ) ^ (Module.finrank 𝔽 V - ℓ) - (Fintype.card 𝔽 : ℝ) ^ j)))
      = (((univ.filter fun C : Submodule 𝔽 V => Module.finrank 𝔽 C = k ∧ W ≤ C).card : ℝ) *
          (∏ j ∈ Finset.range (k - ℓ), ((Fintype.card 𝔽 : ℝ) ^ (k - ℓ) - (Fintype.card 𝔽 : ℝ) ^ j))) *
        ((∏ i ∈ Finset.range ℓ, ((Fintype.card 𝔽 : ℝ) ^ Module.finrank 𝔽 V - (Fintype.card 𝔽 : ℝ) ^ i)) *
          (Fintype.card 𝔽 : ℝ) ^ (ℓ * (k - ℓ)) *
          (∏ j ∈ Finset.range (k - ℓ), ((Fintype.card 𝔽 : ℝ) ^ (Module.finrank 𝔽 V - ℓ) - (Fintype.card 𝔽 : ℝ) ^ j))) := by ring
    _ = (∏ j ∈ Finset.range (k - ℓ), ((Fintype.card 𝔽 : ℝ) ^ (Module.finrank 𝔽 V - ℓ) - (Fintype.card 𝔽 : ℝ) ^ j)) *
        (∏ i ∈ Finset.range k, ((Fintype.card 𝔽 : ℝ) ^ Module.finrank 𝔽 V - (Fintype.card 𝔽 : ℝ) ^ i)) := by
        rw [hG_Q_R, ← hsV]
    _ = (∏ j ∈ Finset.range (k - ℓ), ((Fintype.card 𝔽 : ℝ) ^ (Module.finrank 𝔽 V - ℓ) - (Fintype.card 𝔽 : ℝ) ^ j)) *
        (((univ.filter fun C : Submodule 𝔽 V => Module.finrank 𝔽 C = k).card : ℝ) *
          (∏ i ∈ Finset.range k, ((Fintype.card 𝔽 : ℝ) ^ k - (Fintype.card 𝔽 : ℝ) ^ i))) := by
        rw [← hG_V_R]
    _ = (∏ i ∈ Finset.range ℓ, ((Fintype.card 𝔽 : ℝ) ^ k - (Fintype.card 𝔽 : ℝ) ^ i)) *
        ((univ.filter fun C : Submodule 𝔽 V => Module.finrank 𝔽 C = k).card : ℝ) *
        ((Fintype.card 𝔽 : ℝ) ^ (ℓ * (k - ℓ)) *
          (∏ j ∈ Finset.range (k - ℓ), ((Fintype.card 𝔽 : ℝ) ^ (k - ℓ) - (Fintype.card 𝔽 : ℝ) ^ j)) *
          (∏ j ∈ Finset.range (k - ℓ), ((Fintype.card 𝔽 : ℝ) ^ (Module.finrank 𝔽 V - ℓ) - (Fintype.card 𝔽 : ℝ) ^ j))) := by
        rw [hsk]; ring

/-- Eq. (30): For any `ℓ`-subspace `W ≤ V` and `k ≤ dim V`,
`Pr[W ≤ C] ≤ q^{-(dim V - k) * ℓ}` (for ALL `ℓ`, including `ℓ > k` where `Pr = 0`). -/
lemma subspace_incl_prob_le {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V] [DecidableEq V]
    {k ℓ : ℕ} (hkn : k ≤ Module.finrank 𝔽 V)
    (W : Submodule 𝔽 V) (hW : Module.finrank 𝔽 W = ℓ) :
    (((univ.filter fun C : Submodule 𝔽 V => Module.finrank 𝔽 C = k ∧ W ≤ C).card : ℝ) /
      ((univ.filter fun C : Submodule 𝔽 V => Module.finrank 𝔽 C = k).card : ℝ)) ≤
      (Fintype.card 𝔽 : ℝ) ^ (-(((Module.finrank 𝔽 V - k : ℕ) : ℝ) * (ℓ : ℝ))) := by
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  have hq_pos : (0 : ℝ) < Fintype.card 𝔽 := by positivity
  by_cases hℓk : ℓ ≤ k
  · rw [subspace_incl_prob_exact hℓk hkn W hW]
    have hterm : ∀ i ∈ Finset.range ℓ,
        ((Fintype.card 𝔽 : ℝ) ^ k - (Fintype.card 𝔽 : ℝ) ^ i) /
        ((Fintype.card 𝔽 : ℝ) ^ Module.finrank 𝔽 V - (Fintype.card 𝔽 : ℝ) ^ i) ≤
        (Fintype.card 𝔽 : ℝ) ^ (-((Module.finrank 𝔽 V - k : ℕ) : ℝ)) := by
      intro i hi
      have hik : i < k := lt_of_lt_of_le (Finset.mem_range.mp hi) hℓk
      have hin : i < Module.finrank 𝔽 V := lt_of_lt_of_le hik hkn
      have hden_pos : (0 : ℝ) < (Fintype.card 𝔽 : ℝ) ^ Module.finrank 𝔽 V - (Fintype.card 𝔽 : ℝ) ^ i := by
        have : (Fintype.card 𝔽 : ℝ) ^ i < (Fintype.card 𝔽 : ℝ) ^ Module.finrank 𝔽 V :=
          pow_lt_pow_right₀ (by exact_mod_cast (by omega : 1 < Fintype.card 𝔽)) hin
        linarith
      have hpow_eq : (Fintype.card 𝔽 : ℝ) ^ (-((Module.finrank 𝔽 V - k : ℕ) : ℝ)) =
          (Fintype.card 𝔽 : ℝ) ^ k / (Fintype.card 𝔽 : ℝ) ^ Module.finrank 𝔽 V := by
        rw [Real.rpow_neg hq_pos.le, Real.rpow_natCast, eq_div_iff (pow_pos hq_pos _).ne']
        have : (Fintype.card 𝔽 : ℝ) ^ Module.finrank 𝔽 V =
            (Fintype.card 𝔽 : ℝ) ^ (Module.finrank 𝔽 V - k) * (Fintype.card 𝔽 : ℝ) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hkn]
        rw [this, ← mul_assoc, inv_mul_cancel₀ (pow_pos hq_pos _).ne', one_mul]
      rw [hpow_eq, div_le_div_iff₀ hden_pos (pow_pos hq_pos _)]
      have hle_kn : (Fintype.card 𝔽 : ℝ) ^ k ≤ (Fintype.card 𝔽 : ℝ) ^ Module.finrank 𝔽 V :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ Fintype.card 𝔽)) hkn
      have hqi_nn : (0 : ℝ) ≤ (Fintype.card 𝔽 : ℝ) ^ i := by positivity
      nlinarith
    calc ∏ i ∈ Finset.range ℓ,
          ((Fintype.card 𝔽 : ℝ) ^ k - (Fintype.card 𝔽 : ℝ) ^ i) /
          ((Fintype.card 𝔽 : ℝ) ^ Module.finrank 𝔽 V - (Fintype.card 𝔽 : ℝ) ^ i)
        ≤ ∏ _i ∈ Finset.range ℓ, (Fintype.card 𝔽 : ℝ) ^ (-((Module.finrank 𝔽 V - k : ℕ) : ℝ)) := by
          gcongr with i hi
          · intro i hi
            have hik : i < k := lt_of_lt_of_le (Finset.mem_range.mp hi) hℓk
            have hin : i < Module.finrank 𝔽 V := lt_of_lt_of_le hik hkn
            have h1 : (Fintype.card 𝔽 : ℝ) ^ i ≤ (Fintype.card 𝔽 : ℝ) ^ k :=
              pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ Fintype.card 𝔽)) hik.le
            have h2 : (Fintype.card 𝔽 : ℝ) ^ i < (Fintype.card 𝔽 : ℝ) ^ Module.finrank 𝔽 V :=
              pow_lt_pow_right₀ (by exact_mod_cast (by omega : 1 < Fintype.card 𝔽)) hin
            exact div_nonneg (by linarith) (by linarith)
          · exact hterm i hi
      _ = ((Fintype.card 𝔽 : ℝ) ^ (-((Module.finrank 𝔽 V - k : ℕ) : ℝ))) ^ ℓ := by
          rw [Finset.prod_const, Finset.card_range]
      _ = (Fintype.card 𝔽 : ℝ) ^ (-(((Module.finrank 𝔽 V - k : ℕ) : ℝ) * (ℓ : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; congr 1; ring
  · have hemp : (univ.filter fun C : Submodule 𝔽 V => Module.finrank 𝔽 C = k ∧ W ≤ C) = ∅ := by
      ext C; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      rintro ⟨hCk, hWC⟩
      have hle := Submodule.finrank_mono hWC
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    exact (Real.rpow_pos_of_pos hq_pos _).le

end SmallerRank

end

end InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve

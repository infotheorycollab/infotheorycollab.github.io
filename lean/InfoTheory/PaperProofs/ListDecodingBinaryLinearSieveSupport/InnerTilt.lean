import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.Appendix

/-!
# Section III (Part 1): Inner Coset Dominance and Coordinate Zero-Plurality

Formalizes **Lemma 1 (`lem:inner-tilt`)**:
1. Unique minimizer `z_* ∈ (0, 1)` of `log_q A(z) - b p log_q z`, characterized by
   `E_{μ_{z_*}}[wt(X)] = b p`, with `0 < F = H_q(μ_{z_*}) < d`.
2. Strict inner coset dominance `A_{y + U}(z) < A(z)` for every `z ∈ (0, 1)` and `y ∉ U`,
   proved via additive character orthogonality over `𝔽`.
3. Coordinate zero-plurality: under `X ~ μ_z`, `Pr[X_j = α] = p_j(z) / (q - 1)` for every
   `α ∈ 𝔽^×`, with `0 < p_j(z) < 1 - 1 / q`.
-/

open scoped BigOperators Classical
open Finset

namespace InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve

noncomputable section

section InnerTilt

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]

/-- Local `Fintype` instance on finite subtypes/submodules. -/
local instance instFintypeOfFiniteInner {α : Type*} [Finite α] : Fintype α := Fintype.ofFinite α

/-- Cardinality of a finite field is at least `2`. -/
lemma card_field_ge_two : 2 ≤ Fintype.card 𝔽 := by
  have h := Fintype.one_lt_card (α := 𝔽)
  omega

/-- Orthogonal complement `U^⊥ = {u : Fin b → 𝔽 | ∀ x ∈ U, ∑ j, u j * x j = 0}`. -/
def dualCode {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) : Submodule 𝔽 (Fin b → 𝔽) where
  carrier := {u | ∀ x ∈ U, ∑ j : Fin b, u j * x j = 0}
  add_mem' := by
    intro u v hu hv x hx
    simp only [Set.mem_ofPred_eq, Pi.add_apply, add_mul, Finset.sum_add_distrib] at hu hv ⊢
    rw [hu x hx, hv x hx, add_zero]
  zero_mem' := by intro x _; simp
  smul_mem' := by
    intro a u hu x hx
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at hu ⊢
    rw [hu x hx, mul_zero]

/-- If `y ∉ U`, there exists `u ∈ U^⊥` with `∑ j, u j * y j = 1`. -/
lemma exists_dual_dot_eq_one {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) {y : Fin b → 𝔽} (hy : y ∉ U) :
    ∃ u ∈ dualCode U, ∑ j : Fin b, u j * y j = 1 := by
  -- Use `Submodule.exists_isCompl` on `U` to project `y` onto a complement, then extract a dual vector.
  -- Equivalently, `U` and `𝔽 • y` are disjoint, so define a linear map on `U ⊔ 𝔽 • y` sending `U ↦ 0, y ↦ 1`,
  -- and extend to `Fin b → 𝔽`.
  have hdisj : Disjoint U (Submodule.span 𝔽 {y}) := by
    rw [Submodule.disjoint_def]
    intro z hzU hzS
    rcases Submodule.mem_span_singleton.mp hzS with ⟨a, rfl⟩
    by_cases ha0 : a = 0
    · simp [ha0]
    · exfalso
      have hyU : y ∈ U := by
        have := U.smul_mem a⁻¹ hzU
        rwa [inv_smul_smul₀ ha0] at this
      exact hy hyU
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (U ⊔ Submodule.span 𝔽 {y})
  -- Define a linear map `φ : Fin b → 𝔽 →ₗ[𝔽] 𝔽` vanishing on `U` with `φ y = 1`.
  let f1 : U →ₗ[𝔽] 𝔽 := 0
  let f2 : Submodule.span 𝔽 {y} →ₗ[𝔽] 𝔽 :=
    { toFun := fun z => Classical.choose (Submodule.mem_span_singleton.mp z.2)
      map_add' := by
        intro z₁ z₂
        have h1 := Classical.choose_spec (Submodule.mem_span_singleton.mp z₁.2)
        have h2 := Classical.choose_spec (Submodule.mem_span_singleton.mp z₂.2)
        have h12 := Classical.choose_spec (Submodule.mem_span_singleton.mp (z₁ + z₂).2)
        have hy0 : y ≠ 0 := fun h => hy (h ▸ U.zero_mem)
        have heq : (Classical.choose (Submodule.mem_span_singleton.mp (z₁ + z₂).2)) • y =
            (Classical.choose (Submodule.mem_span_singleton.mp z₁.2) +
              Classical.choose (Submodule.mem_span_singleton.mp z₂.2)) • y := by
          rw [add_smul, h1, h2, h12]; rfl
        exact smul_left_injective 𝔽 hy0 heq
      map_smul' := by
        intro a z
        have h1 := Classical.choose_spec (Submodule.mem_span_singleton.mp z.2)
        have h2 := Classical.choose_spec (Submodule.mem_span_singleton.mp (a • z).2)
        have hy0 : y ≠ 0 := fun h => hy (h ▸ U.zero_mem)
        have heq : (Classical.choose (Submodule.mem_span_singleton.mp (a • z).2)) • y =
            (a * Classical.choose (Submodule.mem_span_singleton.mp z.2)) • y := by
          rw [mul_smul, h1, h2]; rfl
        exact smul_left_injective 𝔽 hy0 heq }
  have hf2_y : f2 ⟨y, Submodule.subset_span (Set.mem_singleton y)⟩ = 1 := by
    have h1 := Classical.choose_spec
      (Submodule.mem_span_singleton.mp (Submodule.subset_span (Set.mem_singleton y) : y ∈ Submodule.span 𝔽 {y}))
    have hy0 : y ≠ 0 := fun h => hy (h ▸ U.zero_mem)
    apply smul_left_injective 𝔽 hy0
    change Classical.choose _ • y = (1 : 𝔽) • y
    rw [one_smul]; exact h1
  -- Combine `f1` and `f2` on `U ⊔ span {y}` via `LinearEquiv.ofBijective`
  let eq1 : (U × Submodule.span 𝔽 {y}) ≃ₗ[𝔽] ↥(U ⊔ Submodule.span 𝔽 {y}) :=
    LinearEquiv.ofBijective
      ((Submodule.inclusion le_sup_left).coprod (Submodule.inclusion le_sup_right))
      ⟨by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        rintro ⟨a, b⟩ hab
        rw [LinearMap.mem_ker] at hab
        have hsum : a.1 + b.1 = 0 := congr_arg Subtype.val hab
        have ha_eq : a.1 = -b.1 := eq_neg_of_add_eq_zero_left hsum
        have hbU : b.1 ∈ U := by
          have := U.neg_mem a.2
          rwa [ha_eq, neg_neg] at this
        have hb0 : b.1 = 0 := Submodule.disjoint_def.mp hdisj _ hbU b.2
        have ha0 : a.1 = 0 := by rw [ha_eq, hb0, neg_zero]
        exact Prod.ext (Subtype.ext ha0) (Subtype.ext hb0),
       by
        rintro ⟨z, hz⟩
        rcases Submodule.mem_sup.mp hz with ⟨a, ha, b, hb, rfl⟩
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩⟩
  let g1 : ↥(U ⊔ Submodule.span 𝔽 {y}) →ₗ[𝔽] 𝔽 := (f1.coprod f2).comp eq1.symm.toLinearMap
  let eq2 : (↥(U ⊔ Submodule.span 𝔽 {y}) × W) ≃ₗ[𝔽] (Fin b → 𝔽) :=
    Submodule.prodEquivOfIsCompl _ _ hW
  let φ : (Fin b → 𝔽) →ₗ[𝔽] 𝔽 := (g1.coprod (0 : W →ₗ[𝔽] 𝔽)).comp eq2.symm.toLinearMap
  have hφ_U : ∀ x ∈ U, φ x = 0 := by
    intro x hx
    have hmem : x ∈ U ⊔ Submodule.span 𝔽 {y} := Submodule.mem_sup_left hx
    have h2 : eq2.symm x = (⟨x, hmem⟩, 0) := by
      apply eq2.injective; rw [LinearEquiv.apply_symm_apply]; change x = x + 0; simp
    have h1 : eq1.symm ⟨x, hmem⟩ = (⟨x, hx⟩, 0) := by
      apply eq1.injective; rw [LinearEquiv.apply_symm_apply]; apply Subtype.ext; change x = x + 0; simp
    change g1 (eq2.symm x).1 + 0 = 0
    rw [h2, add_zero]
    change f1 (eq1.symm ⟨x, hmem⟩).1 + f2 (eq1.symm ⟨x, hmem⟩).2 = 0
    rw [h1]; simp [f1]
  have hφ_y : φ y = 1 := by
    have hy_sp : y ∈ Submodule.span 𝔽 {y} := Submodule.subset_span (Set.mem_singleton y)
    have hmem : y ∈ U ⊔ Submodule.span 𝔽 {y} := Submodule.mem_sup_right hy_sp
    have h2 : eq2.symm y = (⟨y, hmem⟩, 0) := by
      apply eq2.injective; rw [LinearEquiv.apply_symm_apply]; change y = y + 0; simp
    have h1 : eq1.symm ⟨y, hmem⟩ = (0, ⟨y, hy_sp⟩) := by
      apply eq1.injective; rw [LinearEquiv.apply_symm_apply]; apply Subtype.ext; change y = 0 + y; simp
    change g1 (eq2.symm y).1 + 0 = 1
    rw [h2, add_zero]
    change f1 (eq1.symm ⟨y, hmem⟩).1 + f2 (eq1.symm ⟨y, hmem⟩).2 = 1
    rw [h1]; simp [f1, hf2_y]
  refine ⟨fun j => φ (Pi.single j 1), ?_, ?_⟩
  · intro x hx
    have hx_eq : x = ∑ j : Fin b, x j • Pi.single j (1 : 𝔽) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have hdot : ∑ j : Fin b, φ (Pi.single j 1) * x j = φ x := by
      conv_rhs => rw [hx_eq]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [hdot, hφ_U x hx]
  · have hy_eq : y = ∑ j : Fin b, y j • Pi.single j (1 : 𝔽) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have hdot : ∑ j : Fin b, φ (Pi.single j 1) * y j = φ y := by
      conv_rhs => rw [hy_eq]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [hdot, hφ_y]

/-- Existence of a nontrivial additive character `χ : 𝔽 → ℂ` with `χ(0) = 1`, `χ(a + b) = χ(a) χ(b)`,
`χ(1) ≠ 1`, `‖χ(a)‖ = 1`, and `(χ(a)).re ≤ 1` (with `< 1` when `χ(a) ≠ 1`). -/
lemma exists_nontrivial_addChar :
    ∃ χ : 𝔽 → ℂ,
      χ 0 = 1 ∧
      (∀ a b, χ (a + b) = χ a * χ b) ∧
      χ 1 ≠ 1 ∧
      (∀ a, (χ a).re ≤ 1) ∧
      (∀ a, χ a ≠ 1 → (χ a).re < 1) ∧
      (∀ a, χ (-a) = star (χ a)) := by
  -- Construct a `ZMod p`-linear map `ℓ : 𝔽 →ₗ[ZMod p] ZMod p` with `ℓ 1 = 1` where `p = ringChar 𝔽`.
  let p := ringChar 𝔽
  haveI : CharP 𝔽 p := ringChar.charP 𝔽
  have hp_ne0 : p ≠ 0 := by
    intro hp0
    haveI : CharP 𝔽 0 := hp0 ▸ ringChar.charP 𝔽
    haveI : CharZero 𝔽 := CharP.charP_to_charZero 𝔽
    exact not_finite 𝔽
  have : NeZero p := ⟨hp_ne0⟩
  have hp_prime : Nat.Prime p := (CharP.char_is_prime_of_pos 𝔽 p).out
  haveI : Fact (Nat.Prime p) := ⟨hp_prime⟩
  letI : Algebra (ZMod p) 𝔽 := ZMod.algebra 𝔽 p
  -- Extend `1 ↦ 1` from `span (ZMod p) {1}` to `𝔽` using `Submodule.exists_isCompl`
  let S : Submodule (ZMod p) 𝔽 := Submodule.span (ZMod p) {(1 : 𝔽)}
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl S
  let fS : S →ₗ[ZMod p] ZMod p :=
    { toFun := fun z => Classical.choose (Submodule.mem_span_singleton.mp z.2)
      map_add' := by
        intro z₁ z₂
        have h1 := Classical.choose_spec (Submodule.mem_span_singleton.mp z₁.2)
        have h2 := Classical.choose_spec (Submodule.mem_span_singleton.mp z₂.2)
        have h12 := Classical.choose_spec (Submodule.mem_span_singleton.mp (z₁ + z₂).2)
        have heq : (Classical.choose (Submodule.mem_span_singleton.mp (z₁ + z₂).2)) • (1 : 𝔽) =
            (Classical.choose (Submodule.mem_span_singleton.mp z₁.2) +
              Classical.choose (Submodule.mem_span_singleton.mp z₂.2)) • (1 : 𝔽) := by
          rw [add_smul, h1, h2, h12]; rfl
        exact smul_left_injective (ZMod p) (one_ne_zero (α := 𝔽)) heq
      map_smul' := by
        intro a z
        have h1 := Classical.choose_spec (Submodule.mem_span_singleton.mp z.2)
        have h2 := Classical.choose_spec (Submodule.mem_span_singleton.mp (a • z).2)
        have heq : (Classical.choose (Submodule.mem_span_singleton.mp (a • z).2)) • (1 : 𝔽) =
            (a * Classical.choose (Submodule.mem_span_singleton.mp z.2)) • (1 : 𝔽) := by
          rw [mul_smul, h1, h2]; rfl
        exact smul_left_injective (ZMod p) (one_ne_zero (α := 𝔽)) heq }
  have hfS_1 : fS ⟨1, Submodule.subset_span (Set.mem_singleton 1)⟩ = 1 := by
    have h1 := Classical.choose_spec
      (Submodule.mem_span_singleton.mp (Submodule.subset_span (Set.mem_singleton (1 : 𝔽)) : (1 : 𝔽) ∈ S))
    apply smul_left_injective (ZMod p) (one_ne_zero (α := 𝔽))
    change Classical.choose _ • (1 : 𝔽) = (1 : ZMod p) • (1 : 𝔽)
    rw [one_smul]; exact h1
  let eqW : (S × W) ≃ₗ[ZMod p] 𝔽 := Submodule.prodEquivOfIsCompl S W hW
  let ℓ : 𝔽 →ₗ[ZMod p] ZMod p := (fS.coprod (0 : W →ₗ[ZMod p] ZMod p)).comp eqW.symm.toLinearMap
  have hℓ1 : ℓ 1 = 1 := by
    have h1S : (1 : 𝔽) ∈ S := Submodule.subset_span (Set.mem_singleton 1)
    have heq : eqW.symm 1 = (⟨1, h1S⟩, 0) := by
      apply eqW.injective; rw [LinearEquiv.apply_symm_apply]; change (1 : 𝔽) = 1 + 0; simp
    change fS (eqW.symm 1).1 + 0 = 1
    rw [heq, add_zero, hfS_1]
  let χ : 𝔽 → ℂ := fun a =>
    Complex.exp (2 * Real.pi * Complex.I * ((ℓ a).val : ℂ) / (p : ℂ))
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
  have hχ_re : ∀ a : 𝔽, (χ a).re = Real.cos (2 * Real.pi * ((ℓ a).val : ℝ) / (p : ℝ)) := by
    intro a
    have heq : (2 * Real.pi * Complex.I * ((ℓ a).val : ℂ) / (p : ℂ)) =
        (((2 * Real.pi * ((ℓ a).val : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [show χ a = Complex.exp _ from rfl, heq, Complex.exp_ofReal_mul_I_re]
  have hχ_mul : ∀ a b : 𝔽, χ (a + b) = χ a * χ b := by
    intro a b
    dsimp only [χ]
    rw [← Complex.exp_add, map_add]
    have hmod : ((ℓ a).val : ℤ) + ((ℓ b).val : ℤ) ≡ ((ℓ a + ℓ b).val : ℤ) [ZMOD p] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
    have hdiff : ((ℓ a + ℓ b).val : ℂ) = ((ℓ a).val : ℂ) + ((ℓ b).val : ℂ) + (p : ℂ) * (k : ℂ) := by
      have h1 : ((ℓ a + ℓ b).val : ℤ) = ((ℓ a).val : ℤ) + ((ℓ b).val : ℤ) + (p : ℤ) * k := by linarith
      exact_mod_cast h1
    have hexp_diff :
        2 * Real.pi * Complex.I * ((ℓ a + ℓ b).val : ℂ) / (p : ℂ) =
        (2 * Real.pi * Complex.I * ((ℓ a).val : ℂ) / (p : ℂ) +
          2 * Real.pi * Complex.I * ((ℓ b).val : ℂ) / (p : ℂ)) +
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
      have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
      rw [hdiff]
      field_simp [hpne]
    rw [hexp_diff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine ⟨χ, ?_, hχ_mul, ?_, ?_, ?_, ?_⟩
  · simp [χ]
  · -- `χ 1 ≠ 1`
    intro h1
    have hre := congr_arg Complex.re h1
    rw [hχ_re 1, hℓ1, Complex.one_re] at hre
    have hval : (1 : ZMod p).val = 1 := ZMod.val_one p
    rw [hval] at hre
    have hcos_lt : Real.cos (2 * Real.pi * (1 : ℝ) / (p : ℝ)) < 1 := by
      have hle := Real.cos_le_one (2 * Real.pi * (1 : ℝ) / (p : ℝ))
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exfalso
        rw [Real.cos_eq_one_iff] at h
        obtain ⟨k, hk⟩ := h
        have h1' : (k : ℝ) = 1 / (p : ℝ) := by
          have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
          have : (k : ℝ) * (2 * Real.pi) = (1 / (p : ℝ)) * (2 * Real.pi) := by
            rw [hk]; ring
          exact mul_right_cancel₀ hpi.ne' this
        have hk0 : (0 : ℝ) < k := by rw [h1']; positivity
        have hk1 : (k : ℝ) < 1 := by
          rw [h1', div_lt_one hp_pos]
          exact_mod_cast hp_prime.one_lt
        have hk_int0 : (0 : ℤ) < k := by exact_mod_cast hk0
        have hk_int1 : k < (1 : ℤ) := by exact_mod_cast hk1
        omega
    linarith
  · intro a
    rw [hχ_re a]
    exact Real.cos_le_one _
  · intro a ha
    rw [hχ_re a]
    have hle := Real.cos_le_one (2 * Real.pi * ((ℓ a).val : ℝ) / (p : ℝ))
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      have h0 : (ℓ a).val = 0 := by
        rw [Real.cos_eq_one_iff] at h
        obtain ⟨k, hk⟩ := h
        have hval_lt : (ℓ a).val < p := ZMod.val_lt (ℓ a)
        have h1' : (k : ℝ) = ((ℓ a).val : ℝ) / (p : ℝ) := by
          have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
          have : (k : ℝ) * (2 * Real.pi) = (((ℓ a).val : ℝ) / (p : ℝ)) * (2 * Real.pi) := by
            rw [hk]; ring
          exact mul_right_cancel₀ hpi.ne' this
        have hk0 : (0 : ℝ) ≤ k := by rw [h1']; positivity
        have hk1 : (k : ℝ) < 1 := by
          rw [h1', div_lt_one hp_pos]
          exact_mod_cast hval_lt
        have hk_int0 : (0 : ℤ) ≤ k := by exact_mod_cast hk0
        have hk_int1 : k < (1 : ℤ) := by exact_mod_cast hk1
        have hk_eq0 : k = 0 := by omega
        rw [hk_eq0, Int.cast_zero, eq_comm, div_eq_zero_iff] at h1'
        rcases h1' with h1' | h1'
        · exact_mod_cast h1'
        · linarith
      apply ha
      dsimp only [χ]
      rw [h0]
      simp
  · intro a
    have hprod : χ a * χ (-a) = 1 := by rw [← hχ_mul, add_neg_cancel]; simp [χ]
    have hnorm : Complex.normSq (χ a) = 1 := by
      have heq : (2 * Real.pi * Complex.I * ((ℓ a).val : ℂ) / (p : ℂ)) =
          (((2 * Real.pi * ((ℓ a).val : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [show χ a = Complex.exp _ from rfl, heq, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.normSq_add_mul_I,
          Real.cos_sq_add_sin_sq]
    have hmul_conj : χ a * star (χ a) = 1 := by
      change χ a * (starRingEnd ℂ) (χ a) = 1
      rw [Complex.mul_conj, hnorm]; simp
    have hne : χ a ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hprod; exact zero_ne_one hprod
    exact mul_left_cancel₀ hne (by rw [hprod, hmul_conj])

/-- Character sum over `𝔽`: `∑_{a : 𝔽} χ(c * a) = 0` for `c ≠ 0`. -/
private lemma char_sum_eq_zero {χ : 𝔽 → ℂ} (hadd : ∀ a b, χ (a + b) = χ a * χ b)
    (h1 : χ 1 ≠ 1) {c : 𝔽} (hc : c ≠ 0) :
    ∑ a : 𝔽, χ (c * a) = 0 := by
  have hshift : χ 1 * ∑ a : 𝔽, χ (c * a) = ∑ a : 𝔽, χ (c * a) := by
    rw [Finset.mul_sum]
    have hbij : ∑ a : 𝔽, χ 1 * χ (c * a) = ∑ a : 𝔽, χ (c * (c⁻¹ + a)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_add, mul_inv_cancel₀ hc, hadd]
    rw [hbij]
    exact Fintype.sum_equiv (Equiv.addLeft c⁻¹) _ _ (fun _ => rfl)
  have hsub : (χ 1 - 1) * ∑ a : 𝔽, χ (c * a) = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr h1)

/-- Fourier transform of `f_z(x) = z^{wt(x)}` factors over coordinates as
`(1 + (q-1)z)^{b - wt(u)} (1 - z)^{wt(u)}`. -/
private lemma fourier_hamming_factor {b : ℕ} {χ : 𝔽 → ℂ}
    (h0 : χ 0 = 1) (hadd : ∀ a b, χ (a + b) = χ a * χ b) (h1 : χ 1 ≠ 1)
    (z : ℝ) (u : Fin b → 𝔽) :
    (∑ x : Fin b → 𝔽, ((z : ℂ) ^ hammingWt x) * χ (∑ j : Fin b, u j * x j)) =
      (((1 + ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * z) ^ (b - hammingWt u) *
        (1 - z) ^ hammingWt u : ℝ) : ℂ) := by
  -- Express as a product over `j : Fin b`
  have hprod : (∑ x : Fin b → 𝔽, ((z : ℂ) ^ hammingWt x) * χ (∑ j : Fin b, u j * x j)) =
      ∏ j : Fin b, ∑ a : 𝔽, (if a = 0 then (1 : ℂ) else (z : ℂ)) * χ (u j * a) := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.prod_mul_distrib]
    congr 1
    · have hwt : ∏ j : Fin b, (if x j = 0 then (1 : ℂ) else (z : ℂ)) = (z : ℂ) ^ hammingWt x := by
        rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
        rfl
      exact hwt.symm
    · have hχ_sum : ∀ s : Finset (Fin b), χ (∑ j ∈ s, u j * x j) = ∏ j ∈ s, χ (u j * x j) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [h0]
        | insert j s hj ih =>
          rw [Finset.sum_insert hj, hadd, ih, Finset.prod_insert hj]
      exact hχ_sum univ
  rw [hprod]
  -- Evaluate each factor depending on `u j = 0` or `u j ≠ 0`
  have hfac : ∀ j : Fin b,
      (∑ a : 𝔽, (if a = 0 then (1 : ℂ) else (z : ℂ)) * χ (u j * a)) =
      if u j = 0 then ((1 + ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * z : ℝ) : ℂ)
      else ((1 - z : ℝ) : ℂ) := by
    intro j
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : 𝔽))]
    simp only [↓reduceIte, mul_zero, h0, one_mul]
    have herase : ∑ a ∈ univ.erase (0 : 𝔽),
        (if a = 0 then (1 : ℂ) else (z : ℂ)) * χ (u j * a) =
        (z : ℂ) * ∑ a ∈ univ.erase (0 : 𝔽), χ (u j * a) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      have ha0 : a ≠ 0 := (mem_erase.mp ha).1
      simp [ha0]
    rw [herase]
    split_ifs with huj
    · simp only [huj, zero_mul, h0, Finset.sum_const, Finset.card_erase_of_mem (mem_univ (0 : 𝔽)),
        Finset.card_univ, nsmul_eq_mul, mul_one]
      push_cast; ring
    · have hsum0 := char_sum_eq_zero hadd h1 huj
      rw [← Finset.add_sum_erase _ _ (mem_univ (0 : 𝔽)), mul_zero, h0] at hsum0
      have hneg1 : ∑ a ∈ univ.erase (0 : 𝔽), χ (u j * a) = -1 := eq_neg_of_add_eq_zero_right hsum0
      rw [hneg1]
      push_cast; ring
  simp_rw [hfac]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcard1 : (univ.filter fun j : Fin b => u j = 0).card = b - hammingWt u := by
    have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin b)))
      (p := fun j => u j = 0)
    simp only [Finset.card_univ, Fintype.card_fin] at htot
    change (univ.filter fun j : Fin b => u j = 0).card + hammingWt u = b at htot
    omega
  rw [hcard1]
  push_cast
  rfl

/-- Character orthogonality indicator for `U`: `∑_{u ∈ U^⊥} χ(u · x) = if x ∈ U then |U^⊥| else 0`. -/
private lemma dual_char_orthog {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    {χ : 𝔽 → ℂ} (h0 : χ 0 = 1) (hadd : ∀ a b, χ (a + b) = χ a * χ b) (h1 : χ 1 ≠ 1)
    (x : Fin b → 𝔽) :
    (∑ u : dualCode U, χ (∑ j : Fin b, u.1 j * x j)) =
      if x ∈ U then (Fintype.card (dualCode U) : ℂ) else 0 := by
  split_ifs with hx
  · have hterm : ∀ u : dualCode U, χ (∑ j : Fin b, u.1 j * x j) = 1 := by
      intro u
      rw [u.2 x hx, h0]
    simp [hterm]
  · obtain ⟨u₀, hu₀, hdot⟩ := exists_dual_dot_eq_one U hx
    have hshift : χ 1 * ∑ u : dualCode U, χ (∑ j : Fin b, u.1 j * x j) =
        ∑ u : dualCode U, χ (∑ j : Fin b, u.1 j * x j) := by
      rw [Finset.mul_sum]
      have hbij : ∑ u : dualCode U, χ 1 * χ (∑ j : Fin b, u.1 j * x j) =
          ∑ u : dualCode U, χ (∑ j : Fin b, ((⟨u₀, hu₀⟩ : dualCode U) + u).1 j * x j) := by
        apply Finset.sum_congr rfl
        intro u _
        have hsum : ∑ j : Fin b, ((⟨u₀, hu₀⟩ : dualCode U) + u).1 j * x j =
            1 + ∑ j : Fin b, u.1 j * x j := by
          simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, hdot]
        rw [hsum, hadd]
      rw [hbij]
      exact Fintype.sum_equiv (Equiv.addLeft (⟨u₀, hu₀⟩ : dualCode U)) _ _ (fun _ => rfl)
    have hsub : (χ 1 - 1) * ∑ u : dualCode U, χ (∑ j : Fin b, u.1 j * x j) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr h1)

/-- Fourier identity for coset weight enumerators (real part):
`|U^⊥| * A_{y + U}(z) = ∑_{u ∈ U^⊥} (χ(u · y)).re * f̂_z(u)`. -/
private lemma cosetWeightEnum_fourier {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    {χ : 𝔽 → ℂ} (h0 : χ 0 = 1) (hadd : ∀ a b, χ (a + b) = χ a * χ b) (h1 : χ 1 ≠ 1)
    (hneg : ∀ a, χ (-a) = star (χ a)) (y : Fin b → 𝔽) (z : ℝ) :
    (Fintype.card (dualCode U) : ℝ) * cosetWeightEnum U y z =
      ∑ u : dualCode U, (χ (∑ j : Fin b, u.1 j * y j)).re *
        ((1 + ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * z) ^ (b - hammingWt u.1) *
          (1 - z) ^ hammingWt u.1) := by
  -- Prove the complex identity first, then take real parts.
  have hC : ((Fintype.card (dualCode U) : ℝ) * cosetWeightEnum U y z : ℂ) =
      ∑ u : dualCode U, star (χ (∑ j : Fin b, u.1 j * y j)) *
        (((1 + ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * z) ^ (b - hammingWt u.1) *
          (1 - z) ^ hammingWt u.1 : ℝ) : ℂ) := by
    have hsum1 : ∑ u : dualCode U, star (χ (∑ j : Fin b, u.1 j * y j)) *
          (∑ x : Fin b → 𝔽, ((z : ℂ) ^ hammingWt x) * χ (∑ j : Fin b, u.1 j * x j)) =
        ∑ x : Fin b → 𝔽, ((z : ℂ) ^ hammingWt x) *
          ∑ u : dualCode U, χ (∑ j : Fin b, u.1 j * (x - y) j) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro u _
      have hsub : ∑ j : Fin b, u.1 j * (x - y) j =
          (∑ j : Fin b, u.1 j * x j) + -(∑ j : Fin b, u.1 j * y j) := by
        simp_rw [Pi.sub_apply, mul_sub]
        rw [Finset.sum_sub_distrib, sub_eq_add_neg]
      rw [hsub, hadd, hneg]
      ring
    simp_rw [← fourier_hamming_factor h0 hadd h1 z]
    rw [hsum1]
    simp_rw [dual_char_orthog U h0 hadd h1]
    -- Restrict sum over `x : Fin b → 𝔽` to `x - y ∈ U`, i.e., `x = y + w` for `w ∈ U`.
    have hfilter : (∑ x : Fin b → 𝔽, ((z : ℂ) ^ hammingWt x) *
          if x - y ∈ U then (Fintype.card (dualCode U) : ℂ) else 0) =
        (Fintype.card (dualCode U) : ℂ) * ∑ w : U, (z : ℂ) ^ hammingWt (y + w.1) := by
      rw [Finset.mul_sum]
      trans ∑ x ∈ univ.filter (fun x : Fin b → 𝔽 => x - y ∈ U),
          (Fintype.card (dualCode U) : ℂ) * (z : ℂ) ^ hammingWt x
      · rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        split_ifs <;> ring
      · symm
        refine Finset.sum_nbij (fun w : U => y + w.1) ?_ ?_ ?_ ?_
        · intro w _; simp [add_sub_cancel_left, w.2]
        · intro w₁ _ w₂ _ h
          ext j
          have := congr_fun (add_left_cancel h) j
          exact this
        · intro x hx
          have hmem : x - y ∈ U := (mem_filter.mp hx).2
          exact ⟨⟨x - y, hmem⟩, mem_univ _, by simp⟩
        · intro w _; rfl
    rw [hfilter]
    unfold cosetWeightEnum
    push_cast
    rfl
  have hre := congr_arg Complex.re hC
  have hre_lhs : (((Fintype.card (dualCode U) : ℝ) * cosetWeightEnum U y z : ℂ)).re =
      (Fintype.card (dualCode U) : ℝ) * cosetWeightEnum U y z := by
    norm_cast
  rw [hre_lhs, Complex.re_sum] at hre
  rw [hre]
  apply Finset.sum_congr rfl
  intro u _
  rw [Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rfl

/-- **Lemma 1 (Part 2)**: Strict inner coset dominance:
for every `z ∈ (0, 1)` and every nonzero coset `y + U ≠ U` (i.e. `y ∉ U`), `A_{y+U}(z) < A(z)`. -/
theorem lem_inner_coset_dominance {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) {y : Fin b → 𝔽} (hy : y ∉ U) :
    cosetWeightEnum U y z < innerWeightEnum U z := by
  obtain ⟨χ, h0, hadd, h1, hre_le, hre_lt, hneg⟩ := exists_nontrivial_addChar (𝔽 := 𝔽)
  have hcard_pos : (0 : ℝ) < Fintype.card (dualCode U) := by
    exact_mod_cast Fintype.card_pos (α := dualCode U)
  have hA_y := cosetWeightEnum_fourier U h0 hadd h1 hneg y z
  have hA_0 := cosetWeightEnum_fourier U h0 hadd h1 hneg 0 z
  have hchi0 : ∀ u : dualCode U, (χ (∑ j : Fin b, u.1 j * (0 : Fin b → 𝔽) j)).re = 1 := by
    intro u; simp [h0]
  simp_rw [hchi0, one_mul] at hA_0
  have hfhat_pos : ∀ u : dualCode U,
      0 < (1 + ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * z) ^ (b - hammingWt u.1) *
          (1 - z) ^ hammingWt u.1 := by
    intro u
    have h1z : 0 < 1 - z := sub_pos.mpr hz1
    have hqz : 0 < 1 + ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * z := by positivity
    positivity
  obtain ⟨u₀, hu₀, hdot⟩ := exists_dual_dot_eq_one U hy
  have hlt : (Fintype.card (dualCode U) : ℝ) * cosetWeightEnum U y z <
      (Fintype.card (dualCode U) : ℝ) * innerWeightEnum U z := by
    unfold innerWeightEnum
    rw [hA_y, hA_0]
    apply Finset.sum_lt_sum
    · intro u _
      have := hre_le (∑ j : Fin b, u.1 j * y j)
      nlinarith [hfhat_pos u]
    · refine ⟨⟨u₀, hu₀⟩, mem_univ _, ?_⟩
      have hre1 : (χ (∑ j : Fin b, u₀ j * y j)).re < 1 := by
        rw [hdot]; exact hre_lt 1 h1
      nlinarith [hfhat_pos ⟨u₀, hu₀⟩]
  exact lt_of_mul_lt_mul_left hlt hcard_pos.le

/-- Coordinate nonzero probability `p_j(z) = Pr_{X ~ μ_z}[X_j ≠ 0]`. -/
def coordNonzeroProb {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (z : ℝ) (j : Fin b) : ℝ :=
  ∑ x ∈ univ.filter (fun x : U => x.1 j ≠ 0), innerTilt U z x

/-- **Lemma 1 (Part 3)**: Coordinate zero-plurality and uniform nonzero marginals under `μ_z`. -/
theorem lem_inner_coord_plurality {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (hU : FullSupport U)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (j : Fin b) :
    (∀ α : 𝔽, α ≠ 0 →
      (∑ x ∈ univ.filter (fun x : U => x.1 j = α), innerTilt U z x) =
        coordNonzeroProb U z j / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ)) ∧
    0 < coordNonzeroProb U z j ∧
    coordNonzeroProb U z j < 1 - 1 / (Fintype.card 𝔽 : ℝ) := by
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  have hq1_pos : (0 : ℝ) < (Fintype.card 𝔽 - 1 : ℕ) := by
    have : 0 < Fintype.card 𝔽 - 1 := by omega
    exact_mod_cast this
  have hA_pos : 0 < innerWeightEnum U z := innerWeightEnum_pos U hz0
  -- Scaling symmetry: for any `α, β ≠ 0`, the fibers `{x : x j = α}` and `{x : x j = β}` have equal mass
  have hsym : ∀ α β : 𝔽, α ≠ 0 → β ≠ 0 →
      (∑ x ∈ univ.filter (fun x : U => x.1 j = α), innerTilt U z x) =
      (∑ x ∈ univ.filter (fun x : U => x.1 j = β), innerTilt U z x) := by
    intro α β hα hβ
    have hc : β * α⁻¹ ≠ 0 := mul_ne_zero hβ (inv_ne_zero hα)
    refine Finset.sum_nbij (fun x : U => (β * α⁻¹) • x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      change (β * α⁻¹) * x.1 j = β
      rw [hx, mul_assoc, inv_mul_cancel₀ hα, mul_one]
    · intro x₁ _ x₂ _ h
      have h' := congr_arg (fun z : U => (β * α⁻¹)⁻¹ • z) h
      dsimp only at h'
      rw [smul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, one_smul] at h'
      exact h'
    · intro y hy
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hy
      refine ⟨(α * β⁻¹) • y, ?_, ?_⟩
      · simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
        change (α * β⁻¹) * y.1 j = α
        rw [hy, mul_assoc, inv_mul_cancel₀ hβ, mul_one]
      · dsimp only
        rw [smul_smul]
        have : (β * α⁻¹) * (α * β⁻¹) = 1 := by field_simp
        rw [this, one_smul]
    · intro x _
      unfold innerTilt
      rw [show ((β * α⁻¹) • x).1 = (β * α⁻¹) • x.1 from rfl, hammingWt_smul hc]
  -- Part 3a: each nonzero symbol has probability `p_j(z) / (q - 1)`
  have hpart1 : ∀ α : 𝔽, α ≠ 0 →
      (∑ x ∈ univ.filter (fun x : U => x.1 j = α), innerTilt U z x) =
        coordNonzeroProb U z j / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) := by
    intro α hα
    have hdecomp : coordNonzeroProb U z j =
        ∑ β ∈ univ.erase (0 : 𝔽), ∑ x ∈ univ.filter (fun x : U => x.1 j = β), innerTilt U z x := by
      unfold coordNonzeroProb
      rw [← Finset.sum_biUnion]
      · congr 1
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_erase, and_true]
        constructor
        · intro hx; exact ⟨x.1 j, hx, rfl⟩
        · rintro ⟨β, hβ, rfl⟩; exact hβ
      · intro β₁ _ β₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [mem_filter, mem_univ, true_and] at hx1 hx2
        exact hne (hx1.symm.trans hx2)
    rw [hdecomp]
    have hconst : ∑ β ∈ univ.erase (0 : 𝔽),
        ∑ x ∈ univ.filter (fun x : U => x.1 j = β), innerTilt U z x =
        ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) *
        ∑ x ∈ univ.filter (fun x : U => x.1 j = α), innerTilt U z x := by
      have : ∀ β ∈ univ.erase (0 : 𝔽),
          (∑ x ∈ univ.filter (fun x : U => x.1 j = β), innerTilt U z x) =
          (∑ x ∈ univ.filter (fun x : U => x.1 j = α), innerTilt U z x) :=
        fun β hβ => hsym β α (mem_erase.mp hβ).1 hα
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_erase_of_mem (mem_univ (0 : 𝔽)),
          Finset.card_univ, nsmul_eq_mul]
    rw [hconst, mul_div_cancel_left₀ _ hq1_pos.ne']
  -- Part 3b: `0 < p_j(z)` by full support
  have hpos : 0 < coordNonzeroProb U z j := by
    obtain ⟨u, hu, huj⟩ := hU j
    unfold coordNonzeroProb
    apply Finset.sum_pos'
    · intro x _; unfold innerTilt; positivity
    · refine ⟨⟨u, hu⟩, mem_filter.mpr ⟨mem_univ _, huj⟩, ?_⟩
      unfold innerTilt; positivity
  -- Part 3c: `p_j(z) < 1 - 1/q` via character expectation `E[χ(X_j)] > 0`
  have hlt : coordNonzeroProb U z j < 1 - 1 / (Fintype.card 𝔽 : ℝ) := by
    obtain ⟨χ, h0, hadd, h1, _, _, _⟩ := exists_nontrivial_addChar (𝔽 := 𝔽)
    -- Compute `|U^⊥| * ∑_{x : U} z^{wt(x)} χ(x_j) = ∑_{u ∈ U^⊥} f̂_z(u + e_j) > 0`
    let ej : Fin b → 𝔽 := Pi.single (M := fun _ => 𝔽) j (1 : 𝔽)
    have hC : ((Fintype.card (dualCode U) : ℂ) *
        ∑ x : U, ((z : ℂ) ^ hammingWt x.1) * χ (x.1 j)) =
        ∑ u : dualCode U,
          (((1 + ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * z) ^ (b - hammingWt (u.1 + ej)) *
            (1 - z) ^ hammingWt (u.1 + ej) : ℝ) : ℂ) := by
      simp_rw [← fourier_hamming_factor h0 hadd h1 z]
      have hswap : ∑ u : dualCode U, ∑ x : Fin b → 𝔽,
            ((z : ℂ) ^ hammingWt x) * χ (∑ i : Fin b, (u.1 + ej) i * x i) =
          ∑ x : Fin b → 𝔽, ((z : ℂ) ^ hammingWt x) * χ (x j) *
            ∑ u : dualCode U, χ (∑ i : Fin b, u.1 i * x i) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        have hdot : ∑ i : Fin b, (u.1 + ej) i * x i =
            (∑ i : Fin b, u.1 i * x i) + x j := by
          simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          congr 1
          dsimp only [ej]
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne hij]
          · intro h0'; exact absurd (mem_univ _) h0'
        rw [hdot, hadd]
        ring
      rw [hswap]
      simp_rw [dual_char_orthog U h0 hadd h1]
      rw [Finset.mul_sum]
      trans ∑ x ∈ univ.filter (fun x : Fin b → 𝔽 => x ∈ U),
          (Fintype.card (dualCode U) : ℂ) * (((z : ℂ) ^ hammingWt x) * χ (x j))
      · refine Finset.sum_nbij (fun x : U => x.1) ?_ ?_ ?_ ?_
        · intro x _; simp [x.2]
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
        · intro x hx
          simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hx
          exact ⟨⟨x, hx⟩, mem_univ _, rfl⟩
        · intro x _; rfl
      · rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        split_ifs <;> ring
    -- On the other hand, evaluate `∑_{x : U} innerTilt U z x * χ(x_j) = 1 - q/(q-1) * p_j(z)`
    have hE : (∑ x : U, (innerTilt U z x : ℂ) * χ (x.1 j)) =
        ((1 - (Fintype.card 𝔽 : ℝ) / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * coordNonzeroProb U z j : ℝ) : ℂ) := by
      have hfib := Finset.sum_fiberwise_of_maps_to (g := fun x : U => x.1 j)
        (t := (univ : Finset 𝔽)) (s := (univ : Finset U))
        (f := fun x : U => (innerTilt U z x : ℂ) * χ (x.1 j)) (fun _ _ => mem_univ _)
      rw [← hfib, ← Finset.add_sum_erase _ _ (mem_univ (0 : 𝔽))]
      have hzero_term : ∑ x ∈ univ.filter (fun x : U => x.1 j = 0),
          (innerTilt U z x : ℂ) * χ (x.1 j) = ((1 - coordNonzeroProb U z j : ℝ) : ℂ) := by
        have h1' : ∀ x ∈ univ.filter (fun x : U => x.1 j = 0),
            (innerTilt U z x : ℂ) * χ (x.1 j) = (innerTilt U z x : ℂ) := by
          intro x hx; rw [(mem_filter.mp hx).2, h0, mul_one]
        rw [Finset.sum_congr rfl h1']
        have htot : (∑ x ∈ univ.filter (fun x : U => x.1 j = 0), innerTilt U z x) +
            coordNonzeroProb U z j = 1 := by
          unfold coordNonzeroProb
          rw [Finset.sum_filter_add_sum_filter_not]
          exact (innerTilt_isProbDist U hz0).2
        have hsub : (∑ x ∈ univ.filter (fun x : U => x.1 j = 0), innerTilt U z x) =
            1 - coordNonzeroProb U z j := by linarith
        rw [← Complex.ofReal_sum, hsub]
      have hnz_term : ∑ α ∈ univ.erase (0 : 𝔽),
          ∑ x ∈ univ.filter (fun x : U => x.1 j = α), (innerTilt U z x : ℂ) * χ (x.1 j) =
          -((coordNonzeroProb U z j / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
        have hstep : ∀ α ∈ univ.erase (0 : 𝔽),
            (∑ x ∈ univ.filter (fun x : U => x.1 j = α), (innerTilt U z x : ℂ) * χ (x.1 j)) =
            ((coordNonzeroProb U z j / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) : ℝ) : ℂ) * χ α := by
          intro α hα
          have h1' : ∀ x ∈ univ.filter (fun x : U => x.1 j = α),
              (innerTilt U z x : ℂ) * χ (x.1 j) = (innerTilt U z x : ℂ) * χ α := by
            intro x hx; rw [(mem_filter.mp hx).2]
          rw [Finset.sum_congr rfl h1', ← Finset.sum_mul, ← Complex.ofReal_sum,
              hpart1 α (mem_erase.mp hα).1]
        rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
        have hsum0 := char_sum_eq_zero hadd h1 (one_ne_zero (α := 𝔽))
        simp only [one_mul] at hsum0
        rw [← Finset.add_sum_erase _ _ (mem_univ (0 : 𝔽)), h0] at hsum0
        have hneg1 : ∑ α ∈ univ.erase (0 : 𝔽), χ α = -1 := eq_neg_of_add_eq_zero_right hsum0
        rw [hneg1]; ring
      rw [hzero_term, hnz_term]
      have hqcast : ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) + 1 = (Fintype.card 𝔽 : ℝ) := by
        have : (Fintype.card 𝔽 - 1) + 1 = Fintype.card 𝔽 := by omega
        exact_mod_cast this
      push_cast
      have hreal : (1 - coordNonzeroProb U z j) -
          coordNonzeroProb U z j / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) =
          1 - (Fintype.card 𝔽 : ℝ) / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * coordNonzeroProb U z j := by
        field_simp [hq1_pos.ne']
        nlinarith [hqcast]
      have := congr_arg (fun r : ℝ => (r : ℂ)) hreal
      push_cast at this
      linear_combination this
    -- Combine `hC` and `hE`, take real parts
    have hpos_rhs : 0 < ∑ u : dualCode U,
        (1 + ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * z) ^ (b - hammingWt (u.1 + ej)) *
        (1 - z) ^ hammingWt (u.1 + ej) := by
      apply Finset.sum_pos
      · intro u _
        have h1z : 0 < 1 - z := sub_pos.mpr hz1
        have hqz : 0 < 1 + ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * z := by positivity
        positivity
      · exact ⟨0, mem_univ _⟩
    have hlink : ∑ x : U, ((z : ℂ) ^ hammingWt x.1) * χ (x.1 j) =
        (innerWeightEnum U z : ℂ) * ∑ x : U, (innerTilt U z x : ℂ) * χ (x.1 j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      unfold innerTilt
      push_cast
      field_simp [(by exact_mod_cast hA_pos.ne' : (innerWeightEnum U z : ℂ) ≠ 0)]
    rw [hlink, hE] at hC
    have hre := congr_arg Complex.re hC
    have hre_lhs : ((Fintype.card (dualCode U) : ℂ) *
        ((innerWeightEnum U z : ℂ) *
          ((1 - (Fintype.card 𝔽 : ℝ) / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) *
            coordNonzeroProb U z j : ℝ) : ℂ))).re =
        (Fintype.card (dualCode U) : ℝ) * innerWeightEnum U z *
          (1 - (Fintype.card 𝔽 : ℝ) / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) *
            coordNonzeroProb U z j) := by
      have : ((Fintype.card (dualCode U) : ℂ) *
          ((innerWeightEnum U z : ℂ) *
            ((1 - (Fintype.card 𝔽 : ℝ) / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) *
              coordNonzeroProb U z j : ℝ) : ℂ))) =
          (((Fintype.card (dualCode U) : ℝ) * innerWeightEnum U z *
            (1 - (Fintype.card 𝔽 : ℝ) / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) *
              coordNonzeroProb U z j) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    have hre_rhs : (∑ u : dualCode U,
        (((1 + ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * z) ^ (b - hammingWt (u.1 + ej)) *
          (1 - z) ^ hammingWt (u.1 + ej) : ℝ) : ℂ)).re =
        ∑ u : dualCode U,
          (1 + ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * z) ^ (b - hammingWt (u.1 + ej)) *
          (1 - z) ^ hammingWt (u.1 + ej) := by
      rw [Complex.re_sum]
      simp only [Complex.ofReal_re]
    rw [hre_lhs, hre_rhs] at hre
    have hcard_pos : (0 : ℝ) < Fintype.card (dualCode U) := by
      exact_mod_cast Fintype.card_pos (α := dualCode U)
    have hpos_factor : 0 < 1 - (Fintype.card 𝔽 : ℝ) / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) *
        coordNonzeroProb U z j := by
      nlinarith [mul_pos hcard_pos hA_pos]
    have hq_pos : (0 : ℝ) < Fintype.card 𝔽 := by positivity
    have hqcast : ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) = (Fintype.card 𝔽 : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card 𝔽), Nat.cast_one]
    have h1 : (Fintype.card 𝔽 : ℝ) / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * coordNonzeroProb U z j < 1 := by
      linarith
    have h2 : coordNonzeroProb U z j < ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) / (Fintype.card 𝔽 : ℝ) := by
      rw [lt_div_iff₀ hq_pos]
      have hmul := mul_lt_mul_of_pos_right h1 hq1_pos
      have hlhs : ((Fintype.card 𝔽 : ℝ) / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * coordNonzeroProb U z j) *
          ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) = coordNonzeroProb U z j * (Fintype.card 𝔽 : ℝ) := by
        field_simp [hq1_pos.ne']
      linarith
    rw [hqcast, sub_div, div_self hq_pos.ne'] at h2
    exact h2
  exact ⟨hpart1, hpos, hlt⟩

/-- Under uniform `μ_1` on a full-support inner code `U ≤ 𝔽^b`, `E_{μ_1}[wt(X)] = b (1 - 1/q)`. -/
lemma inner_uniform_mean_wt {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (hU : FullSupport U) :
    (∑ x : U, innerTilt U 1 x * (hammingWt x.1 : ℝ)) =
      (b : ℝ) * (1 - 1 / (Fintype.card 𝔽 : ℝ)) := by
  have hA1 : innerWeightEnum U 1 = (Fintype.card U : ℝ) := by
    rw [innerWeightEnum_eq]; simp
  have hU_pos : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos (α := U)
  have hq_pos : (0 : ℝ) < Fintype.card 𝔽 := by positivity
  -- Swap sum over `x : U` and `j : Fin b`
  have hswap : (∑ x : U, innerTilt U 1 x * (hammingWt x.1 : ℝ)) =
      ∑ j : Fin b, ((univ.filter fun x : U => x.1 j ≠ 0).card : ℝ) / (Fintype.card U : ℝ) := by
    have hwt : ∀ x : U, (hammingWt x.1 : ℝ) = ∑ j : Fin b, if x.1 j ≠ 0 then (1 : ℝ) else 0 := by
      intro x
      unfold hammingWt
      rw [Finset.card_filter]
      push_cast
      rfl
    simp_rw [hwt, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    unfold innerTilt
    simp_rw [one_pow, hA1]
    have h1 : ∑ x : U, 1 / (Fintype.card U : ℝ) * (if x.1 j ≠ 0 then (1 : ℝ) else 0) =
        ∑ x ∈ univ.filter (fun x : U => x.1 j ≠ 0), (1 / (Fintype.card U : ℝ)) := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro x _; split_ifs <;> ring
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [hswap]
  have hcoord : ∀ j : Fin b,
      ((univ.filter fun x : U => x.1 j ≠ 0).card : ℝ) / (Fintype.card U : ℝ) =
      1 - 1 / (Fintype.card 𝔽 : ℝ) := by
    intro j
    -- The coordinate map `ev_j : U →ₗ[𝔽] 𝔽` is surjective by `FullSupport U`.
    let ev : U →ₗ[𝔽] 𝔽 :=
      { toFun := fun x => x.1 j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hsurj : Function.Surjective ev := by
      obtain ⟨u, hu, huj⟩ := hU j
      intro α
      refine ⟨(α * (u j)⁻¹) • ⟨u, hu⟩, ?_⟩
      change (α * (u j)⁻¹) * u j = α
      rw [mul_assoc, inv_mul_cancel₀ huj, mul_one]
    -- Every fiber has the same cardinality as `ker ev`, so `|U| = q * |ker ev|`.
    have hker_card : (univ.filter fun x : U => x.1 j = 0).card * Fintype.card 𝔽 = Fintype.card U := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := ev) (s := (univ : Finset U))
        (t := (univ : Finset 𝔽)) (fun _ _ => mem_univ _)
      have hsame : ∀ α : 𝔽, (univ.filter fun x : U => ev x = α).card =
          (univ.filter fun x : U => x.1 j = 0).card := by
        intro α
        obtain ⟨x₀, hx₀⟩ := hsurj α
        refine Finset.card_nbij (fun x : U => x - x₀) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
          have hsub : ev (x - x₀) = 0 := by rw [map_sub, hx, hx₀, sub_self]
          exact hsub
        · intro x₁ _ x₂ _ h; exact sub_left_injective h
        · intro y hy
          simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hy
          refine ⟨y + x₀, ?_, add_sub_cancel_right y x₀⟩
          simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
          rw [map_add, show ev y = 0 from hy, hx₀, zero_add]
      rw [Finset.sum_congr rfl (fun α _ => hsame α), Finset.sum_const, Finset.card_univ,
          smul_eq_mul, mul_comm] at hfib
      simpa using hfib.symm
    have hcomp : (univ.filter fun x : U => x.1 j = 0).card +
        (univ.filter fun x : U => x.1 j ≠ 0).card = Fintype.card U := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset U))
        (p := fun x => x.1 j = 0)
      simpa using this
    have hkerR : ((univ.filter fun x : U => x.1 j = 0).card : ℝ) * (Fintype.card 𝔽 : ℝ) =
        (Fintype.card U : ℝ) := by exact_mod_cast hker_card
    have hcompR : ((univ.filter fun x : U => x.1 j = 0).card : ℝ) +
        ((univ.filter fun x : U => x.1 j ≠ 0).card : ℝ) = (Fintype.card U : ℝ) := by
      exact_mod_cast hcomp
    have hnz : ((univ.filter fun x : U => x.1 j ≠ 0).card : ℝ) =
        (Fintype.card U : ℝ) * (1 - 1 / (Fintype.card 𝔽 : ℝ)) := by
      have hdiv : ((univ.filter fun x : U => x.1 j = 0).card : ℝ) =
          (Fintype.card U : ℝ) / (Fintype.card 𝔽 : ℝ) := by
        rw [eq_div_iff hq_pos.ne']; exact hkerR
      rw [hdiv] at hcompR
      have : (Fintype.card U : ℝ) * (1 - 1 / (Fintype.card 𝔽 : ℝ)) =
          (Fintype.card U : ℝ) - (Fintype.card U : ℝ) / (Fintype.card 𝔽 : ℝ) := by ring
      linarith
    rw [hnz, mul_div_cancel_left₀ _ hU_pos.ne']
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Lemma 1 (Part 1)**: Unique minimizer `z_* ∈ (0, 1)` of `log_q A(z) - b p log_q z`,
characterized by `E_{μ_{z_*}}[wt(X)] = b p`, with `0 < F = H_q(μ_{z_*}) < d`. -/
theorem lem_inner_unique_minimizer {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (hU : FullSupport U) (hd : 0 < Module.finrank 𝔽 U)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 - 1 / (Fintype.card 𝔽 : ℝ)) :
    ∃! z_star : ℝ, z_star ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∑ x : U, innerTilt U z_star x * (hammingWt x.1 : ℝ)) = (b : ℝ) * p ∧
      innerRateExp U p =
        logq (Fintype.card 𝔽) (innerWeightEnum U z_star) -
          (b : ℝ) * p * logq (Fintype.card 𝔽) z_star ∧
      (∀ z ∈ Set.Ioc (0 : ℝ) 1, z ≠ z_star →
        innerRateExp U p <
          logq (Fintype.card 𝔽) (innerWeightEnum U z) -
            (b : ℝ) * p * logq (Fintype.card 𝔽) z) ∧
      0 < innerRateExp U p ∧
      innerRateExp U p = discEntropy (Fintype.card 𝔽) (innerTilt U z_star) ∧
      innerRateExp U p < (Module.finrank 𝔽 U : ℝ) := by
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  have hlogq_pos : 0 < Real.log (Fintype.card 𝔽 : ℝ) := logq_pos_base hq2
  -- Note `b ≥ 1` because `finrank U > 0`
  have hb_pos : 0 < b := by
    by_contra hb0
    have hbeq : b = 0 := by omega
    subst hbeq
    have : Module.finrank 𝔽 U ≤ Module.finrank 𝔽 (Fin 0 → 𝔽) := Submodule.finrank_le U
    rw [Module.finrank_fin_fun] at this
    omega
  -- There exists a nonzero codeword `u₀ ∈ U`
  have hex_nz : ∃ u₀ : U, u₀ ≠ 0 := by
    by_contra h
    push Not at h
    have hbot : U = ⊥ := by
      ext x; simp only [Submodule.mem_bot]
      constructor
      · intro hx; exact congr_arg Subtype.val (h ⟨x, hx⟩)
      · rintro rfl; exact U.zero_mem
    rw [hbot, finrank_bot] at hd
    omega
  obtain ⟨u₀, hu₀⟩ := hex_nz
  have hwt_u0 : 0 < hammingWt u₀.1 := by
    by_contra h0
    have heq : hammingWt u₀.1 = 0 := by omega
    rw [hammingWt_eq_zero_iff] at heq
    exact hu₀ (Subtype.ext heq)
  -- Define `φ(u) = ln A(e^u) - b p u` and `μ_wt(u) = E_{μ_{e^u}}[wt(X)]`
  let φ : ℝ → ℝ := fun u => Real.log (innerWeightEnum U (Real.exp u)) - (b : ℝ) * p * u
  let μ_wt : ℝ → ℝ := fun u => ∑ x : U, innerTilt U (Real.exp u) x * (hammingWt x.1 : ℝ)
  have hA_deriv : ∀ u : ℝ,
      HasDerivAt (fun t => innerWeightEnum U (Real.exp t))
        (∑ x : U, (hammingWt x.1 : ℝ) * (Real.exp u) ^ hammingWt x.1) u := by
    intro u
    have hfn : (fun t => innerWeightEnum U (Real.exp t)) =
        fun t => ∑ x : U, (Real.exp t) ^ hammingWt x.1 := by
      ext t; exact innerWeightEnum_eq U (Real.exp t)
    rw [hfn]
    have hd_term : ∀ x : U,
        HasDerivAt (fun t => (Real.exp t) ^ hammingWt x.1)
          ((hammingWt x.1 : ℝ) * (Real.exp u) ^ hammingWt x.1) u := by
      intro x
      have h1 := (Real.hasDerivAt_exp u).pow (hammingWt x.1)
      convert h1 using 1
      cases hw : hammingWt x.1 with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel, pow_succ]; ring
    exact HasDerivAt.fun_sum fun x _ => hd_term x
  have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (μ_wt u - (b : ℝ) * p) u := by
    intro u
    have hApos := innerWeightEnum_pos U (Real.exp_pos u)
    have h1 := (hA_deriv u).log hApos.ne'
    have h2 : HasDerivAt (fun t => (b : ℝ) * p * t) ((b : ℝ) * p) u := by
      simpa using (hasDerivAt_id u).const_mul ((b : ℝ) * p)
    convert h1.sub h2 using 1
    unfold μ_wt innerTilt
    rw [Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    ring
  -- `μ_wt` has strictly positive derivative `Var(wt(X)) > 0`
  have hμ_deriv : ∀ u : ℝ,
      HasDerivAt μ_wt
        (∑ x : U, innerTilt U (Real.exp u) x * ((hammingWt x.1 : ℝ) - μ_wt u) ^ 2) u := by
    intro u
    have hApos := innerWeightEnum_pos U (Real.exp_pos u)
    have hfn : μ_wt = fun t =>
        (∑ x : U, (hammingWt x.1 : ℝ) * (Real.exp t) ^ hammingWt x.1) /
          innerWeightEnum U (Real.exp t) := by
      ext t
      unfold μ_wt innerTilt
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x _; ring
    rw [hfn]
    have hnum_deriv : HasDerivAt
        (fun t => ∑ x : U, (hammingWt x.1 : ℝ) * (Real.exp t) ^ hammingWt x.1)
        (∑ x : U, (hammingWt x.1 : ℝ) ^ 2 * (Real.exp u) ^ hammingWt x.1) u := by
      apply HasDerivAt.fun_sum
      intro x _
      have h1 := (Real.hasDerivAt_exp u).pow (hammingWt x.1)
      convert h1.const_mul (hammingWt x.1 : ℝ) using 1
      cases hw : hammingWt x.1 with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel, pow_succ]; ring
    have hq_deriv := hnum_deriv.div (hA_deriv u) hApos.ne'
    convert hq_deriv using 1
    -- Variance identity: `E[W^2] - E[W]^2 = ∑ P(x) (W(x) - E[W])^2`
    have hP := innerTilt_isProbDist U (Real.exp_pos u)
    have hvar : ∑ x : U, innerTilt U (Real.exp u) x * ((hammingWt x.1 : ℝ) - μ_wt u) ^ 2 =
        (∑ x : U, innerTilt U (Real.exp u) x * (hammingWt x.1 : ℝ) ^ 2) - (μ_wt u) ^ 2 := by
      have hexp : ∀ x : U, innerTilt U (Real.exp u) x * ((hammingWt x.1 : ℝ) - μ_wt u) ^ 2 =
          innerTilt U (Real.exp u) x * (hammingWt x.1 : ℝ) ^ 2 -
          2 * μ_wt u * (innerTilt U (Real.exp u) x * (hammingWt x.1 : ℝ)) +
          (μ_wt u) ^ 2 * innerTilt U (Real.exp u) x := fun x => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hP.2]
      change (∑ x : U, innerTilt U (Real.exp u) x * (hammingWt x.1 : ℝ) ^ 2) -
        2 * μ_wt u * μ_wt u + (μ_wt u) ^ 2 * 1 = _
      ring
    rw [← hfn, hvar]
    have hsum1 : ∑ x : U, (Real.exp u ^ hammingWt x.1 / innerWeightEnum U (Real.exp u)) *
        (hammingWt x.1 : ℝ) ^ 2 =
        (∑ x : U, (hammingWt x.1 : ℝ) ^ 2 * Real.exp u ^ hammingWt x.1) /
          innerWeightEnum U (Real.exp u) := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro x _; ring
    have hsum2 : ∑ x : U, (Real.exp u ^ hammingWt x.1 / innerWeightEnum U (Real.exp u)) *
        (hammingWt x.1 : ℝ) =
        (∑ x : U, (hammingWt x.1 : ℝ) * Real.exp u ^ hammingWt x.1) /
          innerWeightEnum U (Real.exp u) := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro x _; ring
    dsimp only [μ_wt, innerTilt]
    rw [hsum1, hsum2]
    field_simp [hApos.ne']
  have hvar_pos : ∀ u : ℝ,
      0 < ∑ x : U, innerTilt U (Real.exp u) x * ((hammingWt x.1 : ℝ) - μ_wt u) ^ 2 := by
    intro u
    have hApos := innerWeightEnum_pos U (Real.exp_pos u)
    have hterm_nn : ∀ x ∈ (univ : Finset U),
        0 ≤ innerTilt U (Real.exp u) x * ((hammingWt x.1 : ℝ) - μ_wt u) ^ 2 := by
      intro x _; unfold innerTilt; positivity
    -- Either `μ_wt u ≠ 0` (so `x = 0` gives positive term) or `μ_wt u = 0` (so `x = u₀` gives positive term)
    by_cases hμ0 : μ_wt u = 0
    · apply Finset.sum_pos' hterm_nn
      refine ⟨u₀, mem_univ u₀, ?_⟩
      unfold innerTilt
      rw [hμ0, sub_zero]
      have hw0 : (0 : ℝ) < hammingWt u₀.1 := by exact_mod_cast hwt_u0
      positivity
    · apply Finset.sum_pos' hterm_nn
      refine ⟨0, mem_univ 0, ?_⟩
      unfold innerTilt
      simp only [ZeroMemClass.coe_zero, hammingWt_zero, Nat.cast_zero, zero_sub, neg_sq]
      have hsq : 0 < (μ_wt u) ^ 2 := sq_pos_of_ne_zero hμ0
      positivity
  have hμ_strictMono : StrictMono μ_wt :=
    strictMono_of_deriv_pos fun u => by rw [(hμ_deriv u).deriv]; exact hvar_pos u
  -- Find `u_lo < 0` with `μ_wt u_lo < b * p`
  have hex_lo : ∃ u_lo < (0 : ℝ), μ_wt u_lo < (b : ℝ) * p := by
    let z₀ : ℝ := min (1 / 2) ((b : ℝ) * p / (2 * ((Fintype.card U : ℝ) * (b : ℝ) + 1)))
    have hz0_pos : 0 < z₀ := by positivity
    have hz0_lt1 : z₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨Real.log z₀, Real.log_neg hz0_pos hz0_lt1, ?_⟩
    unfold μ_wt innerTilt
    rw [Real.exp_log hz0_pos]
    have hA_ge1 : 1 ≤ innerWeightEnum U z₀ := by
      rw [innerWeightEnum_eq]
      calc (1 : ℝ) = z₀ ^ hammingWt (0 : U).1 := by simp [hammingWt_zero]
        _ ≤ ∑ x : U, z₀ ^ hammingWt x.1 :=
            Finset.single_le_sum (fun x _ => pow_nonneg hz0_pos.le _) (mem_univ 0)
    have hsum_le : ∑ x : U, z₀ ^ hammingWt x.1 / innerWeightEnum U z₀ * (hammingWt x.1 : ℝ) ≤
        (Fintype.card U : ℝ) * (b : ℝ) * z₀ := by
      calc ∑ x : U, z₀ ^ hammingWt x.1 / innerWeightEnum U z₀ * (hammingWt x.1 : ℝ)
          ≤ ∑ x : U, z₀ ^ hammingWt x.1 * (hammingWt x.1 : ℝ) := by
            apply Finset.sum_le_sum; intro x _
            have : z₀ ^ hammingWt x.1 / innerWeightEnum U z₀ ≤ z₀ ^ hammingWt x.1 :=
              div_le_self (pow_nonneg hz0_pos.le _) hA_ge1
            exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
        _ ≤ ∑ _x : U, (b : ℝ) * z₀ := by
            apply Finset.sum_le_sum; intro x _
            by_cases hw : hammingWt x.1 = 0
            · rw [hw]; simp; positivity
            · have hw1 : 1 ≤ hammingWt x.1 := by omega
              have hpow : z₀ ^ hammingWt x.1 ≤ z₀ := by
                simpa using pow_le_pow_of_le_one hz0_pos.le hz0_lt1.le hw1
              have hwle : (hammingWt x.1 : ℝ) ≤ b := by exact_mod_cast hammingWt_le x.1
              nlinarith
        _ = (Fintype.card U : ℝ) * (b : ℝ) * z₀ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hz0_le : z₀ ≤ (b : ℝ) * p / (2 * ((Fintype.card U : ℝ) * (b : ℝ) + 1)) := min_le_right _ _
    have hden_pos : 0 < 2 * ((Fintype.card U : ℝ) * (b : ℝ) + 1) := by positivity
    have h1 : (Fintype.card U : ℝ) * (b : ℝ) * z₀ ≤
        (Fintype.card U : ℝ) * (b : ℝ) * ((b : ℝ) * p / (2 * ((Fintype.card U : ℝ) * (b : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left hz0_le (by positivity)
    have h2 : (Fintype.card U : ℝ) * (b : ℝ) * ((b : ℝ) * p / (2 * ((Fintype.card U : ℝ) * (b : ℝ) + 1))) <
        (b : ℝ) * p := by
      have hbp_pos : 0 < (b : ℝ) * p := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hden_pos]
      nlinarith
    linarith
  obtain ⟨u_lo, hu_lo_neg, hμ_lo⟩ := hex_lo
  -- At `u = 0`, `μ_wt 0 = b (1 - 1/q) > b * p`
  have hμ_0 : (b : ℝ) * p < μ_wt 0 := by
    have h0 : μ_wt 0 = (b : ℝ) * (1 - 1 / (Fintype.card 𝔽 : ℝ)) := by
      simpa [μ_wt, Real.exp_zero] using inner_uniform_mean_wt U hU
    rw [h0]
    exact mul_lt_mul_of_pos_left hp1 (by positivity)
  -- Apply IVT on `[u_lo, 0]` to find `u_* ∈ (u_lo, 0)` with `μ_wt u_* = b * p`
  have hμ_cont : Continuous μ_wt := continuous_iff_continuousAt.mpr fun u => (hμ_deriv u).continuousAt
  have hivt := intermediate_value_Ioo hu_lo_neg.le hμ_cont.continuousOn
  obtain ⟨u_star, hu_star_mem, hμ_star⟩ := hivt ⟨hμ_lo, hμ_0⟩
  let z_star : ℝ := Real.exp u_star
  have hz_star_pos : 0 < z_star := Real.exp_pos u_star
  have hz_star_lt1 : z_star < 1 := by
    have : Real.exp u_star < Real.exp 0 := Real.exp_lt_exp.mpr hu_star_mem.2
    simpa [z_star] using this
  -- Strict global minimum of `φ` at `u_star`
  have hφ_strict_min : ∀ u : ℝ, u ≠ u_star → φ u_star < φ u := by
    intro u hu
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · -- On `[u, u_star]`, `φ' < 0` on `[u, u_star)`
      have hanti : StrictAntiOn φ (Set.Icc u u_star) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc u u_star)
          (fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt)
        intro t ht
        rw [interior_Icc] at ht
        rw [(hφ_deriv t).deriv, ← hμ_star]
        exact sub_neg.mpr (hμ_strictMono ht.2)
      exact hanti (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt
    · -- On `[u_star, u]`, `φ' > 0` on `(u_star, u]`
      have hmono : StrictMonoOn φ (Set.Icc u_star u) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc u_star u)
          (fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt)
        intro t ht
        rw [interior_Icc] at ht
        rw [(hφ_deriv t).deriv, ← hμ_star]
        exact sub_pos.mpr (hμ_strictMono ht.1)
      exact hmono (Set.left_mem_Icc.mpr hgt.le) (Set.right_mem_Icc.mpr hgt.le) hgt
  -- Relate `log_q A(z) - b p log_q z = φ(ln z) / ln q`
  have hobj_eq : ∀ z : ℝ, 0 < z →
      logq (Fintype.card 𝔽) (innerWeightEnum U z) -
        (b : ℝ) * p * logq (Fintype.card 𝔽) z = φ (Real.log z) / Real.log (Fintype.card 𝔽 : ℝ) := by
    intro z hz
    unfold logq φ
    rw [Real.exp_log hz]
    ring
  have hF_eq : innerRateExp U p =
      logq (Fintype.card 𝔽) (innerWeightEnum U z_star) -
        (b : ℝ) * p * logq (Fintype.card 𝔽) z_star := by
    unfold innerRateExp
    apply le_antisymm
    · apply csInf_le
      · refine ⟨φ u_star / Real.log (Fintype.card 𝔽 : ℝ), ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        dsimp only
        rw [hobj_eq z hz.1]
        by_cases heq : Real.log z = u_star
        · rw [heq]
        · exact (div_lt_div_of_pos_right (hφ_strict_min _ heq) hlogq_pos).le
      · exact ⟨z_star, ⟨hz_star_pos, hz_star_lt1.le⟩, rfl⟩
    · apply le_csInf
      · exact ⟨_, ⟨z_star, ⟨hz_star_pos, hz_star_lt1.le⟩, rfl⟩⟩
      · rintro _ ⟨z, hz, rfl⟩
        dsimp only
        rw [hobj_eq z hz.1, hobj_eq z_star hz_star_pos, Real.log_exp]
        by_cases heq : Real.log z = u_star
        · rw [heq]
        · exact (div_lt_div_of_pos_right (hφ_strict_min _ heq) hlogq_pos).le
  -- Show `innerRateExp U p = discEntropy q (innerTilt U z_star)`
  have hF_ent : innerRateExp U p = discEntropy (Fintype.card 𝔽) (innerTilt U z_star) := by
    rw [hF_eq, discEntropy_eq_natEntropy_div, hobj_eq z_star hz_star_pos, Real.log_exp]
    congr 1
    unfold natEntropy φ innerTilt
    have hApos := innerWeightEnum_pos U hz_star_pos
    have hP := innerTilt_isProbDist U hz_star_pos
    have hterm : ∀ x : U,
        (z_star ^ hammingWt x.1 / innerWeightEnum U z_star) *
          Real.log (z_star ^ hammingWt x.1 / innerWeightEnum U z_star) =
        (z_star ^ hammingWt x.1 / innerWeightEnum U z_star) * (hammingWt x.1 : ℝ) * Real.log z_star -
        (z_star ^ hammingWt x.1 / innerWeightEnum U z_star) * Real.log (innerWeightEnum U z_star) := by
      intro x
      have hpow_pos : 0 < z_star ^ hammingWt x.1 := pow_pos hz_star_pos _
      rw [Real.log_div hpow_pos.ne' hApos.ne', Real.log_pow]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hPsum : ∑ x : U, z_star ^ hammingWt x.1 / innerWeightEnum U z_star = 1 := hP.2
    have hWsum : ∑ x : U, z_star ^ hammingWt x.1 / innerWeightEnum U z_star * (hammingWt x.1 : ℝ) =
        (b : ℝ) * p := hμ_star
    rw [hPsum, hWsum, Real.log_exp]
    ring
  -- Show `0 < H_q(μ_{z_*}) < d`
  have hF_pos : 0 < innerRateExp U p := by
    rw [hF_ent, discEntropy_eq_natEntropy_div]
    apply div_pos _ hlogq_pos
    unfold natEntropy
    rw [neg_pos]
    have hApos := innerWeightEnum_pos U hz_star_pos
    have hP := innerTilt_isProbDist U hz_star_pos
    have hle1 : ∀ x : U, innerTilt U z_star x < 1 := by
      intro x
      have hpos_other : ∃ y : U, y ≠ x := by
        by_cases hx0 : x = 0
        · exact ⟨u₀, hx0 ▸ hu₀⟩
        · exact ⟨0, Ne.symm hx0⟩
      obtain ⟨y, hyx⟩ := hpos_other
      have hPy : 0 < innerTilt U z_star y := by unfold innerTilt; positivity
      have hsum : innerTilt U z_star x + innerTilt U z_star y ≤ 1 := by
        rw [← hP.2]
        have hsub : ({x, y} : Finset U) ⊆ univ := Finset.subset_univ _
        have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hP.1 z)
        rwa [Finset.sum_pair hyx.symm] at this
      linarith
    apply Finset.sum_neg
    · intro x _
      have hPx : 0 < innerTilt U z_star x := by unfold innerTilt; positivity
      exact mul_neg_of_pos_of_neg hPx (Real.log_neg hPx (hle1 x))
    · exact ⟨0, mem_univ 0⟩
  have hF_lt_d : innerRateExp U p < (Module.finrank 𝔽 U : ℝ) := by
    rw [hF_ent, discEntropy_eq_natEntropy_div]
    have hcardU : (Fintype.card U : ℝ) = (Fintype.card 𝔽 : ℝ) ^ Module.finrank 𝔽 U := by
      exact_mod_cast Module.card_eq_pow_finrank (K := 𝔽) (V := U)
    have hlogU : Real.log (Fintype.card U : ℝ) =
        (Module.finrank 𝔽 U : ℝ) * Real.log (Fintype.card 𝔽 : ℝ) := by
      rw [hcardU, Real.log_pow]
    rw [div_lt_iff₀ hlogq_pos, ← hlogU]
    apply natEntropy_lt_log_card_of_ne_uniform (innerTilt_isProbDist U hz_star_pos)
    intro heq
    have h0 := congr_fun heq 0
    have hu := congr_fun heq u₀
    have hsame : innerTilt U z_star 0 = innerTilt U z_star u₀ := h0.trans hu.symm
    unfold innerTilt at hsame
    have hApos := innerWeightEnum_pos U hz_star_pos
    have hpow_eq : z_star ^ hammingWt (0 : U).1 = z_star ^ hammingWt u₀.1 := by
      field_simp [hApos.ne'] at hsame
      exact hsame
    simp only [ZeroMemClass.coe_zero, hammingWt_zero, pow_zero] at hpow_eq
    have hpow_lt : z_star ^ hammingWt u₀.1 < 1 := pow_lt_one₀ hz_star_pos.le hz_star_lt1 hwt_u0.ne'
    linarith
  -- Assemble `∃!`
  refine ⟨z_star, ⟨⟨hz_star_pos, hz_star_lt1⟩, hμ_star, hF_eq, ?_, hF_pos, hF_ent, hF_lt_d⟩, ?_⟩
  · intro z hz hne
    rw [hF_eq, hobj_eq z hz.1, hobj_eq z_star hz_star_pos, Real.log_exp]
    have hlog_ne : Real.log z ≠ u_star := by
      intro h
      apply hne
      have := congr_arg Real.exp h
      rwa [Real.exp_log hz.1] at this
    exact div_lt_div_of_pos_right (hφ_strict_min _ hlog_ne) hlogq_pos
  · rintro z ⟨hz, hμz, _, _, _, _, _⟩
    have hlog_eq : Real.log z = u_star := by
      apply hμ_strictMono.injective
      change ∑ x : U, innerTilt U (Real.exp (Real.log z)) x * (hammingWt x.1 : ℝ) = μ_wt u_star
      rw [Real.exp_log hz.1, hμz, hμ_star]
    have := congr_arg Real.exp hlog_eq
    rwa [Real.exp_log hz.1] at this

end InnerTilt

end

end InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve

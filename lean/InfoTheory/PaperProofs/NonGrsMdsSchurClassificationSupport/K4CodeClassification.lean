import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.K4CodeSingular
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.WeierstrassDegree4Rank

/-!
# Case 4 and Strengthened Theorem 4: Full Classification of `[n, 4]_q` Non-GRS MDS Codes with `h(C) = 8`

This module completes the proof of **Theorem 4 (`thm:k4-code-class`)**:

1. `weierstrass_isElliptic_of_no_alg_singular`: any `WeierstrassCurve F` (over odd characteristic)
   with no singular affine point over `AlgebraicClosure F` has `W.IsElliptic` (`IsUnit W.Δ`).
2. `elim_case4A_flex`: Subcase 4A (smooth pencil cubic with flex `R₀`) is impossible by
   `psiZero_dep_of_sum_eq_zero`, `CitedHasseBound`, `elliptic_twoTorsion_card_le_four`, and
   `k4_elliptic_coset_necessity`.
3. `classify_case4B_nonflex`: Subcase 4B (smooth pencil cubic with non-flex `R₀`) produces a smooth
   elliptic curve `W/F` with `P_* = (x₀, 0)`, an index-two subgroup `H ≤ W(F)` with `t = -P_* ∉ H`,
   and a subset `A ⊆ H` of size `n ≤ M(q)` whose `psiPstar`-evaluation columns are equivalent to `S`.
4. `k4_code_classification`: the full iff classification of `[n, 4]_q` MDS codes with `h(C) = 8`
   for all lengths `(q + 7)/2 ≤ n` (with existence iff `n ≤ M(q)`).
-/

namespace InfoTheory.PaperProofs.NonGrsMdsSchurClassification

open Polynomial Finset

universe u

/-! ### Section 1: Monomial Equivalence Invariance and Smoothness → `W.IsElliptic` -/

section Helpers

variable {F : Type*} [Field F] [DecidableEq F]

/-- If `v, w : Fin n → Fin k → F` are related by a linear equiv `M : F^k ≃ₗ F^k`, a permutation
`σ`, and nonzero column scalings `s`, then `generatedCode v` and `generatedCode w` are monomially
equivalent. -/
lemma monomiallyEquivalent_generatedCode_of_equiv_scale {n k : ℕ}
    {v w : Fin n → Fin k → F} (M : (Fin k → F) ≃ₗ[F] (Fin k → F))
    (σ : Equiv.Perm (Fin n)) (s : Fin n → F) (hs : ∀ i, s i ≠ 0)
    (hrel : ∀ i, M (v (σ i)) = s i • w i) :
    MonomiallyEquivalent (generatedCode v) (generatedCode w) := by
  rw [← generatedCode_comp_equiv v M]
  refine ⟨σ, fun i => (s i)⁻¹, fun i => inv_ne_zero (hs i), fun c => ?_⟩
  let Φ : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
    { toFun := fun d i => (s i)⁻¹ * d (σ i)
      invFun := fun d j => s (σ.symm j) * d (σ.symm j)
      map_add' := fun x y => by funext i; simp [mul_add]
      map_smul' := fun a x => by funext i; simp; ring
      left_inv := fun d => by funext j; simp [hs]
      right_inv := fun d => by funext i; simp [hs] }
  have hmap : (generatedCode (fun i => M (v i))).map Φ.toLinearMap = generatedCode w := by
    rw [generatedCode, generatedCode, Submodule.map_span]
    congr 1; ext d; simp only [Set.mem_image, Set.mem_range, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      refine ⟨j, funext fun i => ?_⟩
      change w i j = (s i)⁻¹ * (M (v (σ i))) j
      rw [hrel i, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (hs i)]
    · rintro ⟨j, rfl⟩
      refine ⟨fun l => M (v l) j, ⟨j, rfl⟩, funext fun i => ?_⟩
      change (s i)⁻¹ * (M (v (σ i))) j = w i j
      rw [hrel i, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (hs i)]
  change c ∈ generatedCode (fun i => M (v i)) ↔ Φ c ∈ generatedCode w
  rw [← hmap, Submodule.mem_map_equiv]
  simp

/-- Linear equivalence of `F⁴` mapping any nonzero vector `v₀` to `![1, 0, 0, 0]`. -/
lemma exists_linearEquiv4_map_to_e0 {v₀ : Fin 4 → F} (hv₀ : v₀ ≠ 0) :
    ∃ M : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F), M v₀ = ![1, 0, 0, 0] := by
  obtain ⟨k0, hk0⟩ := Function.ne_iff.mp hv₀
  change v₀ k0 ≠ 0 at hk0
  fin_cases k0
  · let MinvLin : (Fin 4 → F) →ₗ[F] (Fin 4 → F) :=
      { toFun := fun u => ![u 0 * v₀ 0, u 1 + u 0 * v₀ 1, u 2 + u 0 * v₀ 2, u 3 + u 0 * v₀ 3]
        map_add' := fun x y => by funext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c x => by funext i; fin_cases i <;> simp <;> ring }
    have hinj : Function.Injective MinvLin := by
      rw [injective_iff_map_eq_zero]; intro u hu
      have h0 := congrFun hu 0; have h1 := congrFun hu 1; have h2 := congrFun hu 2; have h3 := congrFun hu 3
      simp [MinvLin] at h0 h1 h2 h3
      have hu0 : u 0 = 0 := h0.resolve_right hk0
      rw [hu0, zero_mul, add_zero] at h1 h2 h3; funext i; fin_cases i <;> assumption
    let Minv := LinearEquiv.ofBijective MinvLin ⟨hinj, LinearMap.surjective_of_injective hinj⟩
    refine ⟨Minv.symm, Minv.injective ?_⟩
    rw [Minv.apply_symm_apply]; change v₀ = MinvLin ![1, 0, 0, 0]
    funext i; fin_cases i <;> simp [MinvLin]
  · let MinvLin : (Fin 4 → F) →ₗ[F] (Fin 4 → F) :=
      { toFun := fun u => ![u 1 + u 0 * v₀ 0, u 0 * v₀ 1, u 2 + u 0 * v₀ 2, u 3 + u 0 * v₀ 3]
        map_add' := fun x y => by funext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c x => by funext i; fin_cases i <;> simp <;> ring }
    have hinj : Function.Injective MinvLin := by
      rw [injective_iff_map_eq_zero]; intro u hu
      have h0 := congrFun hu 0; have h1 := congrFun hu 1; have h2 := congrFun hu 2; have h3 := congrFun hu 3
      simp [MinvLin] at h0 h1 h2 h3
      have hu0 : u 0 = 0 := h1.resolve_right hk0
      rw [hu0, zero_mul, add_zero] at h0 h2 h3; funext i; fin_cases i <;> assumption
    let Minv := LinearEquiv.ofBijective MinvLin ⟨hinj, LinearMap.surjective_of_injective hinj⟩
    refine ⟨Minv.symm, Minv.injective ?_⟩
    rw [Minv.apply_symm_apply]; change v₀ = MinvLin ![1, 0, 0, 0]
    funext i; fin_cases i <;> simp [MinvLin]
  · let MinvLin : (Fin 4 → F) →ₗ[F] (Fin 4 → F) :=
      { toFun := fun u => ![u 1 + u 0 * v₀ 0, u 2 + u 0 * v₀ 1, u 0 * v₀ 2, u 3 + u 0 * v₀ 3]
        map_add' := fun x y => by funext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c x => by funext i; fin_cases i <;> simp <;> ring }
    have hinj : Function.Injective MinvLin := by
      rw [injective_iff_map_eq_zero]; intro u hu
      have h0 := congrFun hu 0; have h1 := congrFun hu 1; have h2 := congrFun hu 2; have h3 := congrFun hu 3
      simp [MinvLin] at h0 h1 h2 h3
      have hu0 : u 0 = 0 := h2.resolve_right hk0
      rw [hu0, zero_mul, add_zero] at h0 h1 h3; funext i; fin_cases i <;> assumption
    let Minv := LinearEquiv.ofBijective MinvLin ⟨hinj, LinearMap.surjective_of_injective hinj⟩
    refine ⟨Minv.symm, Minv.injective ?_⟩
    rw [Minv.apply_symm_apply]; change v₀ = MinvLin ![1, 0, 0, 0]
    funext i; fin_cases i <;> simp [MinvLin]
  · let MinvLin : (Fin 4 → F) →ₗ[F] (Fin 4 → F) :=
      { toFun := fun u => ![u 1 + u 0 * v₀ 0, u 2 + u 0 * v₀ 1, u 3 + u 0 * v₀ 2, u 0 * v₀ 3]
        map_add' := fun x y => by funext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c x => by funext i; fin_cases i <;> simp <;> ring }
    have hinj : Function.Injective MinvLin := by
      rw [injective_iff_map_eq_zero]; intro u hu
      have h0 := congrFun hu 0; have h1 := congrFun hu 1; have h2 := congrFun hu 2; have h3 := congrFun hu 3
      simp [MinvLin] at h0 h1 h2 h3
      have hu0 : u 0 = 0 := h3.resolve_right hk0
      rw [hu0, zero_mul, add_zero] at h0 h1 h2; funext i; fin_cases i <;> assumption
    let Minv := LinearEquiv.ofBijective MinvLin ⟨hinj, LinearMap.surjective_of_injective hinj⟩
    refine ⟨Minv.symm, Minv.injective ?_⟩
    rw [Minv.apply_symm_apply]; change v₀ = MinvLin ![1, 0, 0, 0]
    funext i; fin_cases i <;> simp [MinvLin]

/-- Over a field `F` with `2 ≠ 0`, any `WeierstrassCurve F` with no singular affine point over
`K = AlgebraicClosure F` is elliptic (`W.IsElliptic`, i.e., `IsUnit W.Δ`). -/
theorem weierstrass_isElliptic_of_no_alg_singular {F : Type u} [Field F]
    (h2 : (2 : F) ≠ 0) (W : WeierstrassCurve F)
    (hsmooth : ∀ x y : AlgebraicClosure F,
      let f := algebraMap F (AlgebraicClosure F)
      ¬ (y ^ 2 + (f W.a₁ * x + f W.a₃) * y - (x ^ 3 + f W.a₂ * x ^ 2 + f W.a₄ * x + f W.a₆) = 0 ∧
         2 * y + f W.a₁ * x + f W.a₃ = 0 ∧
         f W.a₁ * y - (3 * x ^ 2 + 2 * f W.a₂ * x + f W.a₄) = 0)) :
    W.IsElliptic := by
  let K := AlgebraicClosure F
  let f : F →+* K := algebraMap F K
  have h2K : (2 : K) ≠ 0 := fun h0 => h2 (f.injective (by simpa [map_ofNat] using h0))
  have h4K : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2K h2K
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  intro hΔ0
  -- Define the monic depressed-in-y cubic `g(X) = X^3 + (b₂/4) X^2 + (b₄/2) X + (b₆/4)` over `K`
  let c₂ : K := f W.b₂ / 4
  let c₁ : K := f W.b₄ / 2
  let c₀ : K := f W.b₆ / 4
  let g : K[X] := X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀
  have hg_deg : g.natDegree = 3 := by dsimp only [g]; compute_degree!
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hg_deg]
    simp only [g, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  -- Split `g = (X - C r₁)(X - C r₂)(X - C r₃)` over `K = AlgebraicClosure F`
  obtain ⟨r₁, hr1⟩ := IsAlgClosed.exists_root g (by
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0, natDegree_zero] at hg_deg; omega), hg_deg]; norm_num)
  obtain ⟨g₁, hg1⟩ := Polynomial.dvd_iff_isRoot.mpr hr1
  have hg1_ne : g₁ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hg1; rw [hg1, natDegree_zero] at hg_deg; omega
  have hg1_deg : g₁.natDegree = 2 := by
    have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r₁) hg1_ne
    rw [← hg1, hg_deg, natDegree_X_sub_C] at this; omega
  obtain ⟨r₂, hr2⟩ := IsAlgClosed.exists_root g₁ (by
    rw [Polynomial.degree_eq_natDegree hg1_ne, hg1_deg]; norm_num)
  obtain ⟨g₂, hg2⟩ := Polynomial.dvd_iff_isRoot.mpr hr2
  have hg2_ne : g₂ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hg2; rw [hg2, natDegree_zero] at hg1_deg; omega
  have hg2_deg : g₂.natDegree = 1 := by
    have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r₂) hg2_ne
    rw [← hg2, hg1_deg, natDegree_X_sub_C] at this; omega
  have hg2_lc : g₂.coeff 1 = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hg1
    rw [hg_monic.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_sub_C, one_mul,
        hg2, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_sub_C, one_mul,
        Polynomial.leadingCoeff, hg2_deg] at hlc
    exact hlc.symm
  let r₃ : K := -g₂.coeff 0
  have hg2_eq : g₂ = X - C r₃ := by
    ext n; rcases n with _ | _ | n
    · simp [r₃]
    · simp [hg2_lc]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g₂.natDegree < n + 2)]
      simp [coeff_X, coeff_C]
  have hg_split : g = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
    rw [hg1, hg2, hg2_eq]; ring
  have hg_exp : (X - C r₁) * (X - C r₂) * (X - C r₃) =
      X ^ 3 + C (-(r₁ + r₂ + r₃)) * X ^ 2 + C (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * X + C (-(r₁ * r₂ * r₃)) := by
    simp only [map_neg, map_add, map_mul]; ring
  have hc2 : c₂ = -(r₁ + r₂ + r₃) := by
    have := congrArg (fun p : K[X] => p.coeff 2) (hg_split.trans hg_exp)
    simp only [g, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
    simpa using this
  have hc1 : c₁ = r₁ * r₂ + r₁ * r₃ + r₂ * r₃ := by
    have := congrArg (fun p : K[X] => p.coeff 1) (hg_split.trans hg_exp)
    simp only [g, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
    simpa using this
  have hc0 : c₀ = -(r₁ * r₂ * r₃) := by
    have := congrArg (fun p : K[X] => p.coeff 0) (hg_split.trans hg_exp)
    simp only [g, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
    simpa using this
  -- Relate `W.Δ` to `16 * ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃))^2`
  have hb2 : f W.b₂ = 4 * c₂ := by dsimp only [c₂]; field_simp [h4K]
  have hb4 : f W.b₄ = 2 * c₁ := by dsimp only [c₁]; field_simp [h2K]
  have hb6 : f W.b₆ = 4 * c₀ := by dsimp only [c₀]; field_simp [h4K]
  have hb8 : 4 * f W.b₈ = f W.b₂ * f W.b₆ - (f W.b₄) ^ 2 := by
    have h := congrArg f (show 4 * W.b₈ = W.b₂ * W.b₆ - W.b₄ ^ 2 by
      simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring)
    simpa only [map_mul, map_sub, map_pow, map_ofNat] using h
  have hΔ_id : 4 * f W.Δ = 64 * ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2 := by
    have hΔdef : f W.Δ = -(f W.b₂) ^ 2 * f W.b₈ - 8 * (f W.b₄) ^ 3 - 27 * (f W.b₆) ^ 2 +
        9 * f W.b₂ * f W.b₄ * f W.b₆ := by
      simp only [WeierstrassCurve.Δ, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
    rw [hΔdef]
    have h4b8 : -(f W.b₂) ^ 2 * (4 * f W.b₈) = -(f W.b₂) ^ 2 * (f W.b₂ * f W.b₆ - (f W.b₄) ^ 2) := by rw [hb8]
    calc 4 * (-(f W.b₂) ^ 2 * f W.b₈ - 8 * (f W.b₄) ^ 3 - 27 * (f W.b₆) ^ 2 + 9 * f W.b₂ * f W.b₄ * f W.b₆)
        = -(f W.b₂) ^ 2 * (4 * f W.b₈) - 32 * (f W.b₄) ^ 3 - 108 * (f W.b₆) ^ 2 + 36 * f W.b₂ * f W.b₄ * f W.b₆ := by ring
      _ = -(f W.b₂) ^ 2 * (f W.b₂ * f W.b₆ - (f W.b₄) ^ 2) - 32 * (f W.b₄) ^ 3 -
            108 * (f W.b₆) ^ 2 + 36 * f W.b₂ * f W.b₄ * f W.b₆ := by rw [h4b8]
      _ = 64 * ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2 := by rw [hb2, hb4, hb6, hc2, hc1, hc0]; ring
  rw [hΔ0, map_zero, mul_zero] at hΔ_id
  have h64 : (64 : K) ≠ 0 := by
    have : (64 : K) = 4 * 4 * 4 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero h4K h4K) h4K
  have hdisc0 : (r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃) = 0 :=
    eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hΔ_id.symm).resolve_left h64)
  -- Extract a double root `x₀` of `g`
  have hdouble : ∃ x₀ : K, g.eval x₀ = 0 ∧ 3 * x₀ ^ 2 + 2 * c₂ * x₀ + c₁ = 0 := by
    rcases mul_eq_zero.mp hdisc0 with h123 | h23
    · rcases mul_eq_zero.mp h123 with h12 | h13
      · have hr12 : r₁ = r₂ := sub_eq_zero.mp h12
        exact ⟨r₁, by rw [hg_split]; simp, by rw [hc2, hc1, hr12]; ring⟩
      · have hr13 : r₁ = r₃ := sub_eq_zero.mp h13
        exact ⟨r₁, by rw [hg_split]; simp, by rw [hc2, hc1, hr13]; ring⟩
    · have hr23 : r₂ = r₃ := sub_eq_zero.mp h23
      exact ⟨r₂, by rw [hg_split]; simp, by rw [hc2, hc1, hr23]; ring⟩
  obtain ⟨x₀, hgx0, hg'x0⟩ := hdouble
  let y₀ : K := -(f W.a₁ * x₀ + f W.a₃) / 2
  apply hsmooth x₀ y₀
  have hW_b2 : f W.b₂ = (f W.a₁) ^ 2 + 4 * f W.a₂ := by
    simp only [WeierstrassCurve.b₂, map_add, map_mul, map_pow, map_ofNat]
  have hW_b4 : f W.b₄ = 2 * f W.a₄ + f W.a₁ * f W.a₃ := by
    simp only [WeierstrassCurve.b₄, map_add, map_mul, map_ofNat]
  have hW_b6 : f W.b₆ = (f W.a₃) ^ 2 + 4 * f W.a₆ := by
    simp only [WeierstrassCurve.b₆, map_add, map_mul, map_pow, map_ofNat]
  refine ⟨?_, ?_, ?_⟩
  · have hgx0' : x₀ ^ 3 + c₂ * x₀ ^ 2 + c₁ * x₀ + c₀ = 0 := by simpa [g] using hgx0
    have h4eq : 4 * (y₀ ^ 2 + (f W.a₁ * x₀ + f W.a₃) * y₀ -
        (x₀ ^ 3 + f W.a₂ * x₀ ^ 2 + f W.a₄ * x₀ + f W.a₆)) =
        -4 * (x₀ ^ 3 + c₂ * x₀ ^ 2 + c₁ * x₀ + c₀) := by
      dsimp only [y₀, c₂, c₁, c₀]; rw [hW_b2, hW_b4, hW_b6]; field_simp [h2K, h4K]; ring
    rw [hgx0', mul_zero] at h4eq
    exact (mul_eq_zero.mp h4eq).resolve_left h4K
  · dsimp only [y₀]; field_simp [h2K]; ring
  · have h2eq : 2 * (f W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * f W.a₂ * x₀ + f W.a₄)) =
        -2 * (3 * x₀ ^ 2 + 2 * c₂ * x₀ + c₁) := by
      dsimp only [y₀, c₂, c₁]; rw [hW_b2, hW_b4]; field_simp [h2K, h4K]; ring
    rw [hg'x0, mul_zero] at h2eq
    exact (mul_eq_zero.mp h2eq).resolve_left h2K

end Helpers

/-! ### Section 2: Subcase 4A (Flex Exclusion) and Subcase 4B (Non-Flex Classification) -/

section Case4

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]

set_option maxHeartbeats 1200000 in
/-- **Subcase 4A (Flex exclusion):** A smooth pencil cubic `F = L₁ B₂ - L₂ B₁` in standard
flex coordinates (`R₀ = ![0, 1, 0]`, tangent line `z = 0`, `L₁ = ![0, 0, 1]`, `L₂ = ![1, 0, 0]`)
cannot arise from an arc `S ⊂ F⁴` with `P = ![1, 0, 0, 0] ∈ S` and `(q + 7)/2 ≤ |S|`. -/
private theorem elim_case4A_flex
    (hodd : Odd (Fintype.card F)) (hq : 205 ≤ Fintype.card F)
    (hHR3 : HypothesisHR3.{u}) (hHasse : CitedHasseBound F)
    {S : Finset (Fin 4 → F)} (harc : IsArc F S) (hP : (![1, 0, 0, 0] : Fin 4 → F) ∈ S)
    (hS : (Fintype.card F + 7) / 2 ≤ S.card)
    (B₁ B₂ : Quadric F 3)
    (hQ1 : ∀ v ∈ S, v 0 * v 3 + evalQuadric B₁ (projFromE0 v) = 0)
    (hQ2 : ∀ v ∈ S, v 0 * v 1 + evalQuadric B₂ (projFromE0 v) = 0)
    (hFsmooth : ∀ u : Fin 3 → AlgebraicClosure F,
      ¬ ((Cubic3.pencilCubic ![0, 0, 1] ![1, 0, 0] B₁ B₂).map
          (algebraMap F (AlgebraicClosure F))).IsSingularAt u)
    (hc300 : (Cubic3.pencilCubic ![0, 0, 1] ![1, 0, 0] B₁ B₂).c300 ≠ 0)
    (hc021 : (Cubic3.pencilCubic ![0, 0, 1] ![1, 0, 0] B₁ B₂).c021 ≠ 0)
    (hc210 : (Cubic3.pencilCubic ![0, 0, 1] ![1, 0, 0] B₁ B₂).c210 = 0)
    (hc120 : (Cubic3.pencilCubic ![0, 0, 1] ![1, 0, 0] B₁ B₂).c120 = 0)
    (hc030 : (Cubic3.pencilCubic ![0, 0, 1] ![1, 0, 0] B₁ B₂).c030 = 0) : False := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hodd
  let F0 := Cubic3.pencilCubic ![0, 0, 1] ![1, 0, 0] B₁ B₂
  -- `c₁ := F0.c021 ≠ 0`, `c₂ := F0.c300 ≠ 0`. Scale `(x, y, z) ← (c₁ x, c₁ y, -c₂ z)` so `F0` becomes
  -- `(-c₁^3 c₂) * (y^2 z + a₁ x y z + a₃ y z^2 - (x^3 + a₂ x^2 z + a₄ x z^2 + a₆ z^3))`.
  let c₁ : F := F0.c021
  let c₂ : F := F0.c300
  have hc1_ne : c₁ ≠ 0 := hc021
  have hc2_ne : c₂ ≠ 0 := hc300
  let s0 : F := -(c₁ ^ 3 * c₂)
  have hs0_ne : s0 ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 3 hc1_ne) hc2_ne)
  -- Coefficients of the Weierstrass curve `W`
  let W : WeierstrassCurve F :=
    { a₁ := F0.c111 / c₁
      a₂ := -F0.c201 / c₁
      a₃ := -(F0.c012 * c₂) / c₁ ^ 2
      a₄ := (F0.c102 * c₂) / c₁ ^ 2
      a₆ := -(F0.c003 * c₂ ^ 2) / c₁ ^ 3 }
  -- Verify `F0(c₁ x, c₁ y, -c₂ z) = s0 * (y^2 z + a₁ x y z + a₃ y z^2 - (x^3 + a₂ x^2 z + a₄ x z^2 + a₆ z^3))`
  have hF0_W : ∀ x y z : F,
      F0.eval ![c₁ * x, c₁ * y, -c₂ * z] =
        s0 * (y ^ 2 * z + W.a₁ * x * y * z + W.a₃ * y * z ^ 2 -
          (x ^ 3 + W.a₂ * x ^ 2 * z + W.a₄ * x * z ^ 2 + W.a₆ * z ^ 3)) := by
    intro x y z
    dsimp only [F0, W, s0, c₁, c₂]
    simp only [Cubic3.eval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hc210, hc120, hc030]
    field_simp [hc021, hc300]; ring
  -- `W.IsElliptic` from smoothness of `F0` over `AlgebraicClosure F`!
  have hW_ell : W.IsElliptic := by
    apply weierstrass_isElliptic_of_no_alg_singular h2 W
    intro x y; dsimp only; rintro ⟨heq, hdy, hdx⟩
    let K := AlgebraicClosure F
    let f : F →+* K := algebraMap F K
    let u : Fin 3 → K := ![f c₁ * x, f c₁ * y, -f c₂]
    suffices h : (F0.map f).IsSingularAt u from hFsmooth u h
    have hfc1 : f c₁ ≠ 0 := fun h => hc1_ne (f.injective (by simpa using h))
    have hfc2 : f c₂ ≠ 0 := fun h => hc2_ne (f.injective (by simpa using h))
    have hfs0 : f s0 ≠ 0 := fun h => hs0_ne (f.injective (by simpa using h))
    have hu_ne : u ≠ 0 := fun h0 => hfc2 (neg_eq_zero.mp (by simpa [u] using congrFun h0 2))
    have hF0_W_K : ∀ a b c : K,
        (F0.map f).eval ![f c₁ * a, f c₁ * b, -f c₂ * c] =
          f s0 * (b ^ 2 * c + f W.a₁ * a * b * c + f W.a₃ * b * c ^ 2 -
            (a ^ 3 + f W.a₂ * a ^ 2 * c + f W.a₄ * a * c ^ 2 + f W.a₆ * c ^ 3)) := by
      intro a b c
      have ha1 : f W.a₁ = f F0.c111 / f c₁ := by simp [W]
      have ha2 : f W.a₂ = -f F0.c201 / f c₁ := by simp [W]
      have ha3 : f W.a₃ = -(f F0.c012 * f c₂) / (f c₁) ^ 2 := by simp [W]
      have ha4 : f W.a₄ = (f F0.c102 * f c₂) / (f c₁) ^ 2 := by simp [W]
      have ha6 : f W.a₆ = -(f F0.c003 * (f c₂) ^ 2) / (f c₁) ^ 3 := by simp [W]
      have hs0' : f s0 = -((f c₁) ^ 3 * f c₂) := by simp [s0]
      rw [ha1, ha2, ha3, ha4, ha6, hs0']
      dsimp only [F0, c₁, c₂] at hfc1 hfc2 ⊢
      simp only [Cubic3.eval, Cubic3.map, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hc210, hc120, hc030, map_zero]
      field_simp [hfc1, hfc2]; ring
    have hev0 : (F0.map f).eval u = 0 := by
      have h := hF0_W_K x y 1; simp only [mul_one, one_pow] at h
      change (F0.map f).eval u = f s0 * _ at h
      rw [h]; linear_combination f s0 * heq
    have hd0_0 : (F0.map f).d0 u = 0 := by
      have h : f c₁ * (F0.map f).d0 u = f s0 * (f W.a₁ * y - (3 * x ^ 2 + 2 * f W.a₂ * x + f W.a₄)) := by
        have ha1 : f W.a₁ = f F0.c111 / f c₁ := by simp [W]
        have ha2 : f W.a₂ = -f F0.c201 / f c₁ := by simp [W]
        have ha4 : f W.a₄ = (f F0.c102 * f c₂) / (f c₁) ^ 2 := by simp [W]
        have hs0' : f s0 = -((f c₁) ^ 3 * f c₂) := by simp [s0]
        rw [ha1, ha2, ha4, hs0']
        dsimp only [u, F0, c₁, c₂] at hfc1 hfc2 ⊢
        simp only [Cubic3.d0, Cubic3.map, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hc210, hc120, hc030, map_zero]
        field_simp [hfc1, hfc2]; ring
      rw [hdx, mul_zero] at h; exact (mul_eq_zero.mp h).resolve_left hfc1
    have hd1_0 : (F0.map f).d1 u = 0 := by
      have h : f c₁ * (F0.map f).d1 u = f s0 * (2 * y + f W.a₁ * x + f W.a₃) := by
        have ha1 : f W.a₁ = f F0.c111 / f c₁ := by simp [W]
        have ha3 : f W.a₃ = -(f F0.c012 * f c₂) / (f c₁) ^ 2 := by simp [W]
        have hs0' : f s0 = -((f c₁) ^ 3 * f c₂) := by simp [s0]
        rw [ha1, ha3, hs0']
        dsimp only [u, F0, c₁, c₂] at hfc1 hfc2 ⊢
        simp only [Cubic3.d1, Cubic3.map, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hc210, hc120, hc030, map_zero]
        field_simp [hfc1, hfc2]; ring
      rw [hdy, mul_zero] at h; exact (mul_eq_zero.mp h).resolve_left hfc1
    have hd2_0 : (F0.map f).d2 u = 0 := by
      have h : (-f c₂) * (F0.map f).d2 u =
          f s0 * (y ^ 2 + f W.a₁ * x * y + 2 * f W.a₃ * y - (f W.a₂ * x ^ 2 + 2 * f W.a₄ * x + 3 * f W.a₆)) := by
        have ha1 : f W.a₁ = f F0.c111 / f c₁ := by simp [W]
        have ha2 : f W.a₂ = -f F0.c201 / f c₁ := by simp [W]
        have ha3 : f W.a₃ = -(f F0.c012 * f c₂) / (f c₁) ^ 2 := by simp [W]
        have ha4 : f W.a₄ = (f F0.c102 * f c₂) / (f c₁) ^ 2 := by simp [W]
        have ha6 : f W.a₆ = -(f F0.c003 * (f c₂) ^ 2) / (f c₁) ^ 3 := by simp [W]
        have hs0' : f s0 = -((f c₁) ^ 3 * f c₂) := by simp [s0]
        rw [ha1, ha2, ha3, ha4, ha6, hs0']
        dsimp only [u, F0, c₁, c₂] at hfc1 hfc2 ⊢
        simp only [Cubic3.d2, Cubic3.map, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hc210, hc120, hc030, map_zero]
        field_simp [hfc1, hfc2]; ring
      have hrhs : y ^ 2 + f W.a₁ * x * y + 2 * f W.a₃ * y -
          (f W.a₂ * x ^ 2 + 2 * f W.a₄ * x + 3 * f W.a₆) = 0 := by
        linear_combination 3 * heq - y * hdy - x * hdx
      rw [hrhs, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hfc2)
    exact ⟨hu_ne, hev0, hd0_0, hd1_0, hd2_0⟩
  letI : W.IsElliptic := hW_ell
  -- From `F0 = z B₂ - x B₁` at `z = 0`: `B₁(x, y, 0) = -c₂ x²`, so `B1_00 = -c₂, B1_01 = 0, B1_11 = 0`!
  have hB1_00 : B₁ ⟨(0, 0), by decide⟩ = -c₂ := by
    have h := Cubic3.pencilCubic_eval ![0, 0, 1] ![1, 0, 0] B₁ B₂ ![1, 0, 0]
    rw [Cubic3.evalQuadric_three_expand, Cubic3.evalQuadric_three_expand] at h
    simp [Fin.sum_univ_three, Cubic3.eval] at h
    dsimp only [c₂, F0]; linear_combination h
  have hB1_01 : B₁ ⟨(0, 1), by decide⟩ = 0 := by
    have h := Cubic3.pencilCubic_eval ![0, 0, 1] ![1, 0, 0] B₁ B₂ ![1, 1, 0]
    have h' := Cubic3.pencilCubic_eval ![0, 0, 1] ![1, 0, 0] B₁ B₂ ![1, -1, 0]
    rw [Cubic3.evalQuadric_three_expand, Cubic3.evalQuadric_three_expand] at h h'
    simp [Fin.sum_univ_three, Cubic3.eval, hc210, hc120, hc030] at h h'
    have : 2 * B₁ ⟨(0, 1), by decide⟩ = 0 := by linear_combination h - h'
    exact (mul_eq_zero.mp this).resolve_left h2
  have hB1_11 : B₁ ⟨(1, 1), by decide⟩ = 0 := by
    have h := Cubic3.pencilCubic_eval ![0, 0, 1] ![1, 0, 0] B₁ B₂ ![1, 1, 0]
    rw [Cubic3.evalQuadric_three_expand, Cubic3.evalQuadric_three_expand] at h
    simp [Fin.sum_univ_three, Cubic3.eval, hc210, hc120, hc030, hB1_00, hB1_01] at h
    dsimp only [c₂, F0] at h; linear_combination h
  -- Every `v ∈ S.erase P` has `v 3 ≠ 0`
  have hv3_ne : ∀ v ∈ S.erase ![1, 0, 0, 0], v 3 ≠ 0 := by
    intro v hv hv3
    have hvS := (Finset.mem_erase.mp hv).2
    have h1 := hQ1 v hvS; have h2' := hQ2 v hvS
    have hFv : F0.eval (projFromE0 v) = 0 := by
      rw [Cubic3.pencilCubic_eval]
      have hL1 : ∑ i : Fin 3, (![0, 0, 1] : Fin 3 → F) i * projFromE0 v i = v 3 := by
        simp [Fin.sum_univ_three, projFromE0]
      have hL2 : ∑ i : Fin 3, (![1, 0, 0] : Fin 3 → F) i * projFromE0 v i = v 1 := by
        simp [Fin.sum_univ_three, projFromE0]
      rw [hL1, hL2]; linear_combination v 3 * h2' - v 1 * h1
    simp [F0, Cubic3.eval, projFromE0, hv3, hc210, hc120, hc030] at hFv
    have hv1 : v 1 = 0 := hFv.resolve_left hc300
    -- Now `projFromE0 v = ![0, v 2, 0]`, with `v 2 ≠ 0` (since `projFromE0 v ≠ 0`)
    have hv2 : v 2 ≠ 0 := by
      intro hv2; apply projFromE0_ne_zero_of_mem_erase harc hP hv
      funext i; fin_cases i <;> simp [projFromE0, hv1, hv2, hv3]
    -- `hQ1` and `hQ2` give `B₁(0, v 2, 0) = 0` and `B₂(0, v 2, 0) = 0`, making `![0, 1, 0]` singular on `F0`!
    rw [hv3, mul_zero, zero_add] at h1; rw [hv1, mul_zero, zero_add] at h2'
    have hB1_e1 : evalQuadric B₁ ![0, 1, 0] = 0 := by
      have hp : projFromE0 v = v 2 • ![0, 1, 0] := by funext i; fin_cases i <;> simp [projFromE0, hv1, hv3]
      rw [hp, evalQuadric_smul] at h1; exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hv2)
    have hB2_e1 : evalQuadric B₂ ![0, 1, 0] = 0 := by
      have hp : projFromE0 v = v 2 • ![0, 1, 0] := by funext i; fin_cases i <;> simp [projFromE0, hv1, hv3]
      rw [hp, evalQuadric_smul] at h2'; exact (mul_eq_zero.mp h2').resolve_left (pow_ne_zero 2 hv2)
    have hsing : F0.IsSingularAt ![0, 1, 0] :=
      Cubic3.pencilCubic_singular_of_common_zero ![0, 0, 1] ![1, 0, 0] B₁ B₂
        (fun h => by have := congrFun h 1; simp at this)
        (by simp [Fin.sum_univ_three]) (by simp [Fin.sum_univ_three]) hB1_e1 hB2_e1
    apply hFsmooth ![0, 1, 0]
    let f := algebraMap F (AlgebraicClosure F)
    refine ⟨fun h => by have := congrFun h 1; simp at this, ?_, ?_, ?_, ?_⟩
    · have := congrArg f hsing.2.1; simpa [Cubic3.eval, Cubic3.map] using this
    · have := congrArg f hsing.2.2.1; simpa [Cubic3.d0, Cubic3.map, map_ofNat] using this
    · have := congrArg f hsing.2.2.2.1; simpa [Cubic3.d1, Cubic3.map, map_ofNat] using this
    · have := congrArg f hsing.2.2.2.2; simpa [Cubic3.d2, Cubic3.map, map_ofNat] using this
  -- Build the linear equiv `M : F⁴ ≃ₗ F⁴` sending `P ↦ ![1,0,0,0] = psiZero W 0` and each
  -- `v ∈ S.erase P` to `(-v 3 / c₂) • psiZero W (.some x y _)`!
  let β := B₁ ⟨(0, 2), by decide⟩; let γ := B₁ ⟨(1, 2), by decide⟩; let δ := B₁ ⟨(2, 2), by decide⟩
  let Mlin : (Fin 4 → F) →ₗ[F] (Fin 4 → F) :=
    { toFun := fun v =>
        ![-(v 0 + β * v 1 + γ * v 2 + δ * v 3) / c₁ ^ 2,
          v 1 / c₁,
          v 2 / c₁,
          v 3 / (-c₂)]
      map_add' := fun x y => by funext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a x => by funext i; fin_cases i <;> simp <;> ring }
  have hMinj : Function.Injective Mlin := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have h0 := congrFun hv 0; have h1 := congrFun hv 1; have h2' := congrFun hv 2; have h3 := congrFun hv 3
    simp [Mlin] at h0 h1 h2' h3
    have hv1 : v 1 = 0 := h1.resolve_right hc1_ne
    have hv2 : v 2 = 0 := h2'.resolve_right hc1_ne
    have hv3 : v 3 = 0 := h3.resolve_right hc2_ne
    rw [hv1, hv2, hv3] at h0; simp at h0
    have hv0 : v 0 = 0 := h0.resolve_right hc1_ne
    funext i; fin_cases i <;> assumption
  let M : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F) :=
    LinearEquiv.ofBijective Mlin ⟨hMinj, LinearMap.surjective_of_injective hMinj⟩
  -- Map each `v ∈ S` to a point `pt v ∈ W.toAffine.Point` with `M v = scale v • psiZero W (pt v)`
  have hpt_exists : ∀ v ∈ S, ∃ (Q : W.toAffine.Point) (c : F), c ≠ 0 ∧ M v = c • psiZero W Q := by
    intro v hv
    by_cases hvP : v = ![1, 0, 0, 0]
    · subst hvP
      refine ⟨0, -(1 : F) / c₁ ^ 2, div_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 2 hc1_ne), ?_⟩
      funext i; fin_cases i <;> simp [M, Mlin, psiZero]
    · have hv' : v ∈ S.erase ![1, 0, 0, 0] := Finset.mem_erase.mpr ⟨hvP, hv⟩
      have hv3 : v 3 ≠ 0 := hv3_ne v hv'
      let z : F := v 3 / (-c₂)
      have hz : z ≠ 0 := div_ne_zero hv3 (neg_ne_zero.mpr hc2_ne)
      let x : F := (v 1 / c₁) / z
      let y : F := (v 2 / c₁) / z
      have h1 := hQ1 v hv; have h2' := hQ2 v hv
      have hFv : F0.eval (projFromE0 v) = 0 := by
        rw [Cubic3.pencilCubic_eval]
        have hL1 : ∑ i : Fin 3, (![0, 0, 1] : Fin 3 → F) i * projFromE0 v i = v 3 := by
          simp [Fin.sum_univ_three, projFromE0]
        have hL2 : ∑ i : Fin 3, (![1, 0, 0] : Fin 3 → F) i * projFromE0 v i = v 1 := by
          simp [Fin.sum_univ_three, projFromE0]
        rw [hL1, hL2]; linear_combination v 3 * h2' - v 1 * h1
      have hproj_eq : projFromE0 v = z • ![c₁ * x, c₁ * y, -c₂ * 1] := by
        funext i; fin_cases i
        · simp [projFromE0, x]; field_simp [hc1_ne, hz]
        · simp [projFromE0, y]; field_simp [hc1_ne, hz]
        · simp [projFromE0, z]; field_simp [hc2_ne]
      have hWeq : W.toAffine.Equation x y := by
        rw [hproj_eq, Cubic3.eval_smul, hF0_W] at hFv
        have h0 := (mul_eq_zero.mp ((mul_eq_zero.mp hFv).resolve_left (pow_ne_zero 3 hz))).resolve_left hs0_ne
        rw [WeierstrassCurve.Affine.equation_iff]
        simp only [mul_one, one_pow] at h0; linear_combination h0
      have hWns : W.toAffine.Nonsingular x y := W.toAffine.equation_iff_nonsingular.mp hWeq
      refine ⟨.some x y hWns, z, hz, ?_⟩
      -- Check `M v = z • ![x^2, x, y, 1]`
      have hv0_rel : v 0 + β * v 1 + γ * v 2 + δ * v 3 = c₂ * v 1 ^ 2 / v 3 := by
        rw [Cubic3.evalQuadric_three_expand] at h1
        simp only [projFromE0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, hB1_00, hB1_01, hB1_11] at h1
        dsimp only [β, γ, δ]; field_simp [hv3]; linear_combination h1
      funext i; fin_cases i
      · change -(v 0 + β * v 1 + γ * v 2 + δ * v 3) / c₁ ^ 2 = z * x ^ 2
        rw [hv0_rel]; dsimp only [x, z]; field_simp [hc1_ne, hc2_ne, hv3]
      · change v 1 / c₁ = z * x; dsimp only [x]; field_simp [hz]
      · change v 2 / c₁ = z * y; dsimp only [y]; field_simp [hz]
      · change v 3 / (-c₂) = z * 1; dsimp only [z]; ring
  choose pt sc hpt using hpt_exists
  -- `pt` is injective on `S` (since `M '' S` is an arc!)
  have harcM : IsArc F (S.image M) := harc.map_linearEquiv M
  have hpt_inj : Set.InjOn (fun v => if h : v ∈ S then pt v h else 0) (S : Set (Fin 4 → F)) := by
    intro v₁ hv₁ v₂ hv₂ h12
    have hv₁' : v₁ ∈ S := hv₁; have hv₂' : v₂ ∈ S := hv₂
    simp only [dif_pos hv₁', dif_pos hv₂'] at h12
    by_contra hne
    have hsub : ({M v₁, M v₂} : Finset (Fin 4 → F)) ⊆ S.image M := by
      intro z hz; simp at hz; rcases hz with rfl | rfl <;> exact Finset.mem_image_of_mem M (by assumption)
    have hMne : M v₁ ≠ M v₂ := fun h => hne (M.injective h)
    have hli := harcM {M v₁, M v₂} hsub (by rw [Finset.card_pair hMne]; omega)
    let x1 : ({M v₁, M v₂} : Finset (Fin 4 → F)) := ⟨M v₁, by simp⟩
    let x2 : ({M v₁, M v₂} : Finset (Fin 4 → F)) := ⟨M v₂, by simp⟩
    have hxne : x1 ≠ x2 := fun h => hMne (congrArg (fun z : ({M v₁, M v₂} : Finset (Fin 4 → F)) => z.1) h)
    have huniv : (Finset.univ : Finset ({M v₁, M v₂} : Finset (Fin 4 → F))) = {x1, x2} := by
      ext ⟨z, hz⟩; simp [x1, x2] at hz ⊢; exact ⟨fun h => h.imp id Eq.symm, fun h => h.imp id Eq.symm⟩
    have hprop : M v₁ = (sc v₁ hv₁' / sc v₂ hv₂') • M v₂ := by
      rw [(hpt v₁ hv₁').2, (hpt v₂ hv₂').2, h12, smul_smul, div_mul_cancel₀ _ (hpt v₂ hv₂').1]
    have h0' := Fintype.linearIndependent_iff.mp hli (fun z => if z = x1 then 1 else -(sc v₁ hv₁' / sc v₂ hv₂')) (by
      rw [huniv, Finset.sum_pair hxne]
      simp only [ite_true, ite_false, hxne.symm, one_smul, neg_smul]
      change M v₁ + -((sc v₁ hv₁' / sc v₂ hv₂') • M v₂) = 0; rw [← sub_eq_add_neg, sub_eq_zero]; exact hprop) x1
    simp at h0'
  letI : Finite W.toAffine.Point := finite_ellipticPoint F W
  letI : Fintype W.toAffine.Point := Fintype.ofFinite _
  let A : Finset W.toAffine.Point := S.image (fun v => if h : v ∈ S then pt v h else 0)
  have hA_card : (Fintype.card F + 7) / 2 ≤ A.card := by
    dsimp only [A]; rw [Finset.card_image_of_injOn hpt_inj]; exact hS
  -- `0 ∉ restrictedSumset A 4` by `psiZero_dep_of_sum_eq_zero` and `harcM`!
  have h0_not_sum : (0 : W.toAffine.Point) ∉ restrictedSumset A 4 := by
    rintro ⟨B, hBA, hBcard, hBsum⟩
    -- Extract the 4 distinct elements of `B`
    obtain ⟨Q₁, Q₂, Q₃, Q₄, h12, h13, h14, h23, h24, h34, hBeq⟩ := Finset.card_eq_four.mp hBcard
    have hsum4 : Q₁ + Q₂ + Q₃ + Q₄ = 0 := by
      rw [hBeq] at hBsum
      simp [Finset.sum_insert, h12, h13, h14, h23, h24, h34] at hBsum
      abel_nf at hBsum ⊢; exact hBsum
    have hdep := psiZero_dep_of_sum_eq_zero W Q₁ Q₂ Q₃ Q₄ h12 h13 h14 h23 h24 h34 hsum4
    apply hdep
    -- Lift `Q₁..Q₄ ∈ A` back to 4 distinct elements `v₁..v₄ ∈ S` whose `M v_i` are LI!
    have hlift : ∀ Q ∈ B, ∃ v ∈ S, ∃ c : F, c ≠ 0 ∧ M v = c • psiZero W Q := by
      intro Q hQ
      obtain ⟨v, hvS, hptv⟩ := Finset.mem_image.mp (hBA hQ)
      simp only [dif_pos hvS] at hptv
      exact ⟨v, hvS, sc v hvS, (hpt v hvS).1, hptv ▸ (hpt v hvS).2⟩
    obtain ⟨v₁, hv1, c₁', hc1', hM1⟩ := hlift Q₁ (by rw [hBeq]; simp)
    obtain ⟨v₂, hv2, c₂', hc2', hM2⟩ := hlift Q₂ (by rw [hBeq]; simp)
    obtain ⟨v₃, hv3, c₃', hc3', hM3⟩ := hlift Q₃ (by rw [hBeq]; simp)
    obtain ⟨v₄, hv4, c₄', hc4', hM4⟩ := hlift Q₄ (by rw [hBeq]; simp)
    -- `M v₁, ..., M v₄` are distinct (else their `psiZero` are proportional, contradicting `Q_i` distinct?
    -- Better: `v_i` are distinct because `pt v_i = Q_i` and `Q_i` are distinct!)
    have hv_ne : ∀ (a b : Fin 4 → F) (ha : a ∈ S) (hb : b ∈ S) (Qa Qb : W.toAffine.Point)
        (ca cb : F), ca ≠ 0 → cb ≠ 0 → M a = ca • psiZero W Qa → M b = cb • psiZero W Qb →
        Qa ≠ Qb → M a ≠ M b := by
      intro a b ha hb Qa Qb ca cb hca hcb hMa hMb hQne hMab
      -- Wait: if `M a = M b` then `a = b`, so `ca • psiZero Qa = cb • psiZero Qb`!
      -- Even simpler: `psiZero W` is never proportional for distinct points? Wait: if `Qa = 0` and `Qb = some x y`
      -- then `psiZero 0 = ![1,0,0,0]` and `psiZero (some x y) = ![x^2, x, y, 1]` (last coord 0 vs 1, never proportional!);
      -- if both affine, last coord is `1`, so `ca = cb`, hence `x1 = x2, y1 = y2`, so `Qa = Qb`!
      have hprop : ca • psiZero W Qa = cb • psiZero W Qb := hMa.symm.trans (hMab.trans hMb)
      cases Qa with
      | zero =>
        cases Qb with
        | zero => exact hQne rfl
        | some x y h =>
          have := congrFun hprop 3; simp [psiZero] at this; exact hcb this.symm
      | some x1 y1 h1 =>
        cases Qb with
        | zero =>
          have := congrFun hprop 3; simp [psiZero] at this; exact hca this
        | some x2 y2 h2 =>
          have h3 := congrFun hprop 3; have h1' := congrFun hprop 1; have h2' := congrFun hprop 2
          simp [psiZero] at h1' h2' h3
          subst h3
          have hx : x1 = x2 := mul_left_cancel₀ hca h1'
          have hy : y1 = y2 := mul_left_cancel₀ hca h2'
          subst hx; subst hy; exact hQne rfl
    have hm12 := hv_ne v₁ v₂ hv1 hv2 Q₁ Q₂ c₁' c₂' hc1' hc2' hM1 hM2 h12
    have hm13 := hv_ne v₁ v₃ hv1 hv3 Q₁ Q₃ c₁' c₃' hc1' hc3' hM1 hM3 h13
    have hm14 := hv_ne v₁ v₄ hv1 hv4 Q₁ Q₄ c₁' c₄' hc1' hc4' hM1 hM4 h14
    have hm23 := hv_ne v₂ v₃ hv2 hv3 Q₂ Q₃ c₂' c₃' hc2' hc3' hM2 hM3 h23
    have hm24 := hv_ne v₂ v₄ hv2 hv4 Q₂ Q₄ c₂' c₄' hc2' hc4' hM2 hM4 h24
    have hm34 := hv_ne v₃ v₄ hv3 hv4 Q₃ Q₄ c₃' c₄' hc3' hc4' hM3 hM4 h34
    let U : Finset (Fin 4 → F) := {M v₁, M v₂, M v₃, M v₄}
    have hUsub : U ⊆ S.image M := by
      intro z hz; simp [U] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem M (by assumption)
    have hUcard : U.card ≤ 4 := by
      dsimp only [U]; rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [hm12, hm13, hm14, hm23, hm24, hm34]
    have hliU := harcM U hUsub hUcard
    rw [Fintype.linearIndependent_iff]; intro a ha i
    let cs : Fin 4 → F := ![c₁', c₂', c₃', c₄']
    let ms : Fin 4 → U := ![⟨M v₁, by simp [U]⟩, ⟨M v₂, by simp [U]⟩, ⟨M v₃, by simp [U]⟩, ⟨M v₄, by simp [U]⟩]
    have hms_bij : Function.Bijective ms := by
      refine ⟨fun j₁ j₂ hj => ?_, fun ⟨z, hz⟩ => ?_⟩
      · have hj' := congrArg Subtype.val hj
        fin_cases j₁ <;> fin_cases j₂ <;> simp only [ms, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hj' ⊢
        all_goals first | rfl | exact absurd hj' hm12 | exact absurd hj' hm13 | exact absurd hj' hm14 |
          exact absurd hj' hm23 | exact absurd hj' hm24 | exact absurd hj' hm34 |
          exact absurd hj'.symm hm12 | exact absurd hj'.symm hm13 | exact absurd hj'.symm hm14 |
          exact absurd hj'.symm hm23 | exact absurd hj'.symm hm24 | exact absurd hj'.symm hm34
      · simp [U] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    let e4 : Fin 4 ≃ U := Equiv.ofBijective ms hms_bij
    have haU : ∑ u : U, (a (e4.symm u) / cs (e4.symm u)) • u.1 = 0 := by
      rw [← e4.sum_comp]
      convert ha using 1
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [Equiv.symm_apply_apply]
      simp only [e4, Equiv.ofBijective_apply, ms, cs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, hM1, hM2, hM3, hM4, smul_smul,
        div_mul_cancel₀ _ hc1', div_mul_cancel₀ _ hc2', div_mul_cancel₀ _ hc3', div_mul_cancel₀ _ hc4']
    have h0 := Fintype.linearIndependent_iff.mp hliU (fun u => a (e4.symm u) / cs (e4.symm u)) haU (e4 i)
    rw [Equiv.symm_apply_apply] at h0
    fin_cases i
    · exact (div_eq_zero_iff.mp h0).resolve_right hc1'
    · exact (div_eq_zero_iff.mp h0).resolve_right hc2'
    · exact (div_eq_zero_iff.mp h0).resolve_right hc3'
    · exact (div_eq_zero_iff.mp h0).resolve_right hc4'
  -- Apply `k4_elliptic_coset_necessity`: forces `IsIndexTwoCosetAvoiding A 4 0`, impossible!
  have h2tor : Nat.card (twoTorsion W.toAffine.Point) ≤ 4 := elliptic_twoTorsion_card_le_four hodd W
  have hHi : Fintype.card W.toAffine.Point ≤ Fintype.card F + 1 + Nat.sqrt (4 * Fintype.card F) := by
    rw [← Nat.card_eq_fintype_card]; exact hHasse W hW_ell
  have hcos := (k4_elliptic_coset_necessity hHR3 hodd hq h2tor hHi A hA_card 0).mp h0_not_sum
  obtain ⟨H, a, hidx, -, havoid⟩ := hcos
  -- Since `H.index = 2`, `2 • a ∈ H`, so `4 • a ∈ H`, hence `0 - 4 • a = -(4 • a) ∈ H`, contradicting `havoid`!
  have h2a : (2 : ℕ) • a ∈ H := by
    have hq2 : Fintype.card (W.toAffine.Point ⧸ H) = 2 := by
      rw [← Nat.card_eq_fintype_card]; exact hidx
    have hord := addOrderOf_dvd_card (x := (a : W.toAffine.Point ⧸ H))
    rw [hq2] at hord
    have h0 : (2 : ℕ) • (a : W.toAffine.Point ⧸ H) = 0 := by
      obtain ⟨k, hk⟩ := hord
      rw [hk, mul_comm, mul_nsmul', addOrderOf_nsmul_eq_zero, smul_zero]
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0
    exact h0
  have h4a : (4 : ℕ) • a ∈ H := by
    have : (4 : ℕ) • a = (2 : ℕ) • a + (2 : ℕ) • a := by abel
    rw [this]; exact H.add_mem h2a h2a
  exact havoid (by rw [zero_sub]; exact H.neg_mem h4a)

set_option maxHeartbeats 1600000 in
/-- **Subcase 4B (Non-flex classification):** A smooth pencil cubic `F = x₁ B₂ - x₂ B₁` in standard
non-flex coordinates (`R₀ = ![0, 0, 1]`, `T₀ = ![0, 1, 0]`, tangent line `x₁ = 0`, `F(0, x₂, x₃) = x₂² x₃`,
`a = F.c102 ≠ 0`) produces a smooth elliptic curve `W/F`, `P_* = (x₀, 0)`, an index-two subgroup
`H ≤ W(F)` with `targetPoint W x₀ hPstar ∉ H`, and `A ⊆ H` with `|A| = |S| ≤ M(q)` such that `S`
is equivalent (via `GL(4, F)` and nonzero column scalings) to `psiPstar W x₀ hPstar '' A`. -/
private theorem classify_case4B_nonflex
    (hodd : Odd (Fintype.card F)) (hq : 205 ≤ Fintype.card F)
    (hHR3 : HypothesisHR3.{u}) (hHasse : CitedHasseBound F)
    {S : Finset (Fin 4 → F)} (harc : IsArc F S) (hP : (![1, 0, 0, 0] : Fin 4 → F) ∈ S)
    (hS : (Fintype.card F + 7) / 2 ≤ S.card)
    (B₁ B₂ : Quadric F 3)
    (hQ1 : ∀ v ∈ S, v 0 * v 1 + evalQuadric B₁ (projFromE0 v) = 0)
    (hQ2 : ∀ v ∈ S, v 0 * v 2 + evalQuadric B₂ (projFromE0 v) = 0)
    (hFsmooth : ∀ u : Fin 3 → AlgebraicClosure F,
      ¬ ((Cubic3.pencilCubic ![1, 0, 0] ![0, 1, 0] B₁ B₂).map
          (algebraMap F (AlgebraicClosure F))).IsSingularAt u)
    (hc021 : (Cubic3.pencilCubic ![1, 0, 0] ![0, 1, 0] B₁ B₂).c021 = 1)
    (hc102 : (Cubic3.pencilCubic ![1, 0, 0] ![0, 1, 0] B₁ B₂).c102 ≠ 0)
    (hc030 : (Cubic3.pencilCubic ![1, 0, 0] ![0, 1, 0] B₁ B₂).c030 = 0)
    (hc012 : (Cubic3.pencilCubic ![1, 0, 0] ![0, 1, 0] B₁ B₂).c012 = 0)
    (hc003 : (Cubic3.pencilCubic ![1, 0, 0] ![0, 1, 0] B₁ B₂).c003 = 0) :
    ∃ (W : WeierstrassCurve F) (hW : W.IsElliptic) (x₀ : F)
      (hPstar : W.toAffine.Nonsingular x₀ 0)
      (H : AddSubgroup W.toAffine.Point) (A : Finset W.toAffine.Point)
      (M : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F)),
      H.index = 2 ∧ targetPoint W x₀ hPstar ∉ H ∧
      (∀ P ∈ A, P ∈ H) ∧ A.card = S.card ∧
      (∀ v ∈ S, ∃ P ∈ A, ∃ c : F, c ≠ 0 ∧ M v = c • psiPstar W x₀ hPstar P) ∧
      (∀ P ∈ A, ∃ v ∈ S, ∃ c : F, c ≠ 0 ∧ M v = c • psiPstar W x₀ hPstar P) := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hodd
  let F0 := Cubic3.pencilCubic ![1, 0, 0] ![0, 1, 0] B₁ B₂
  let a : F := F0.c102; let c : F := F0.c111; let d : F := F0.c201
  let e : F := F0.c120; let f0 : F := F0.c210; let g : F := F0.c300
  have ha_ne : a ≠ 0 := hc102
  have hF0_exp : ∀ x₁ x₂ x₃ : F, F0.eval ![x₁, x₂, x₃] =
      (x₃ + e * x₁) * x₂ ^ 2 + (c * x₁ * x₃ + f0 * x₁ ^ 2) * x₂ +
        (a * x₁ * x₃ ^ 2 + d * x₁ ^ 2 * x₃ + g * x₁ ^ 3) := by
    intro x₁ x₂ x₃
    dsimp only [F0, a, c, d, e, f0, g]
    simp only [Cubic3.eval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hc021, hc030, hc012, hc003]
    ring
  -- Define the monic Weierstrass curve `W(x, y) = y^2 + (-c x + a f0) y - (x - a e)(x^2 - d x + a g)`
  let x₀ : F := a * e
  let W : WeierstrassCurve F :=
    { a₁ := -c
      a₂ := -(d + x₀)
      a₃ := a * f0
      a₄ := a * (g + d * e)
      a₆ := -(a ^ 2 * e * g) }
  have hW_eq_form : ∀ x y : F,
      y ^ 2 + (W.a₁ * x + W.a₃) * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) =
        y ^ 2 + (-c * x + a * f0) * y - (x - x₀) * (x ^ 2 - d * x + a * g) := by
    intro x y; dsimp only [W, x₀]; ring
  -- Verify `W.IsElliptic` via `weierstrass_isElliptic_of_no_alg_singular`!
  have hW_ell : W.IsElliptic := by
    apply weierstrass_isElliptic_of_no_alg_singular h2 W
    intro x y; dsimp only; rintro ⟨heq, hdy, hdx⟩
    let K := AlgebraicClosure F
    let f : F →+* K := algebraMap F K
    have hfa : f a ≠ 0 := fun h => ha_ne (f.injective (by simpa using h))
    have hF0_K : ∀ x₁ x₂ x₃ : K, (F0.map f).eval ![x₁, x₂, x₃] =
        (x₃ + f e * x₁) * x₂ ^ 2 + (f c * x₁ * x₃ + f f0 * x₁ ^ 2) * x₂ +
          (f a * x₁ * x₃ ^ 2 + f d * x₁ ^ 2 * x₃ + f g * x₁ ^ 3) := by
      intro x₁ x₂ x₃
      dsimp only [F0, a, c, d, e, f0, g]
      simp only [Cubic3.eval, Cubic3.map, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hc021, hc030, hc012, hc003,
        map_one, map_zero]
      ring
    by_cases hx : x = f x₀
    · subst hx
      have hW_at_x0 : y ^ 2 + f a * (f f0 - f c * f e) * y = 0 := by
        have h1 : y ^ 2 + (f W.a₁ * f x₀ + f W.a₃) * y -
            ((f x₀) ^ 3 + f W.a₂ * (f x₀) ^ 2 + f W.a₄ * f x₀ + f W.a₆) =
            y ^ 2 + f a * (f f0 - f c * f e) * y := by
          dsimp only [W, x₀]; simp only [map_neg, map_add, map_mul, map_pow]; ring
        linear_combination heq - h1
      have hdy_at_x0 : 2 * y + f a * (f f0 - f c * f e) = 0 := by
        have h1 : 2 * y + f W.a₁ * f x₀ + f W.a₃ = 2 * y + f a * (f f0 - f c * f e) := by
          dsimp only [W, x₀]; simp only [map_neg, map_add, map_mul]; ring
        linear_combination hdy - h1
      have hy0 : y = 0 := by
        have : y ^ 2 = 0 := by linear_combination -hW_at_x0 + y * hdy_at_x0
        exact eq_zero_of_pow_eq_zero this
      have hfc_eq : f f0 - f c * f e = 0 := by
        rw [hy0, mul_zero, zero_add] at hdy_at_x0
        exact (mul_eq_zero.mp hdy_at_x0).resolve_left hfa
      have hquad0 : f a * (f e) ^ 2 - f d * f e + f g = 0 := by
        rw [hy0] at hdx
        have h1 : f W.a₁ * 0 - (3 * (f x₀) ^ 2 + 2 * f W.a₂ * f x₀ + f W.a₄) =
            -f a * (f a * (f e) ^ 2 - f d * f e + f g) := by
          dsimp only [W, x₀]; simp only [map_neg, map_add, map_mul, map_pow]; ring
        rw [h1] at hdx
        exact (mul_eq_zero.mp hdx).resolve_left (neg_ne_zero.mpr hfa)
      let qY : K[X] := X ^ 2 + C (f c) * X + C (f d - 2 * f a * f e)
      have hqY_deg : qY.natDegree = 2 := by dsimp only [qY]; compute_degree!
      obtain ⟨Y, hY⟩ := IsAlgClosed.exists_root qY (by
        rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0, natDegree_zero] at hqY_deg; omega), hqY_deg]; norm_num)
      have hY_eq : Y ^ 2 + f c * Y + (f d - 2 * f a * f e) = 0 := by
        simpa [qY, Polynomial.IsRoot.def] using hY
      suffices hsing : (F0.map f).IsSingularAt ![1, Y, -f e] from hFsmooth ![1, Y, -f e] hsing
      refine ⟨fun h => by have := congrFun h 0; simp at this, ?_, ?_, ?_, ?_⟩
      · rw [hF0_K]; linear_combination Y * hfc_eq + hquad0
      · dsimp only [F0, a, c, d, e, f0, g] at hY_eq hfc_eq hquad0 ⊢
        simp only [Cubic3.d0, Cubic3.map, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hc021, hc030, hc012, hc003,
          map_one, map_zero]
        linear_combination f (Cubic3.pencilCubic ![1, 0, 0] ![0, 1, 0] B₁ B₂).c120 * hY_eq + 2 * Y * hfc_eq + 3 * hquad0
      · dsimp only [F0, a, c, d, e, f0, g] at hfc_eq ⊢
        simp only [Cubic3.d1, Cubic3.map, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hc021, hc030, hc012, hc003,
          map_one, map_zero]
        linear_combination hfc_eq
      · dsimp only [F0, a, c, d, e, f0, g] at hY_eq ⊢
        simp only [Cubic3.d2, Cubic3.map, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hc021, hc030, hc012, hc003,
          map_one, map_zero]
        linear_combination hY_eq
    · -- Away from `x = x₀`: `![1, -y / (x - x₀), -x / a]` is a singular point of `F0.map f`!
      have hxx0 : x - f x₀ ≠ 0 := sub_ne_zero.mpr hx
      let Y : K := -y / (x - f x₀)
      let Xv : K := -x / f a
      suffices hsing : (F0.map f).IsSingularAt ![1, Y, Xv] from hFsmooth ![1, Y, Xv] hsing
      have hW_eq' : y ^ 2 + (-f c * x + f a * f f0) * y - (x - f x₀) * (x ^ 2 - f d * x + f a * f g) = 0 := by
        have h1 : y ^ 2 + (f W.a₁ * x + f W.a₃) * y - (x ^ 3 + f W.a₂ * x ^ 2 + f W.a₄ * x + f W.a₆) =
            y ^ 2 + (-f c * x + f a * f f0) * y - (x - f x₀) * (x ^ 2 - f d * x + f a * f g) := by
          dsimp only [W, x₀]; simp only [map_neg, map_add, map_mul, map_pow]; ring
        linear_combination heq - h1
      have hdy' : 2 * y - f c * x + f a * f f0 = 0 := by
        dsimp only [W] at hdy; simp only [map_neg, map_mul] at hdy; linear_combination hdy
      have hdx' : -f c * y - (3 * x ^ 2 - 2 * (f d + f x₀) * x + f a * (f g + f d * f e)) = 0 := by
        dsimp only [W] at hdx; simp only [map_neg, map_add, map_mul] at hdx; linear_combination hdx
      have hev0 : (F0.map f).eval ![1, Y, Xv] = 0 := by
        rw [hF0_K]
        have hxx0' : x - f a * f e ≠ 0 := by simpa [x₀, map_mul] using hxx0
        have hmul : (f a) ^ 2 * (x - f x₀) *
            ((Xv + f e * 1) * Y ^ 2 + (f c * 1 * Xv + f f0 * 1 ^ 2) * Y +
              (f a * 1 * Xv ^ 2 + f d * 1 ^ 2 * Xv + f g * 1 ^ 3)) =
            -(y ^ 2 + (-f c * x + f a * f f0) * y - (x - f x₀) * (x ^ 2 - f d * x + f a * f g)) * f a := by
          dsimp only [Y, Xv, x₀]; simp only [map_mul]; field_simp [hfa, hxx0']; ring
        rw [hW_eq', neg_zero, zero_mul] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (pow_ne_zero 2 hfa) hxx0)
      have hd1_0 : (F0.map f).d1 ![1, Y, Xv] = 0 := by
        have hxx0' : x - f a * f e ≠ 0 := by simpa [x₀, map_mul] using hxx0
        have hmul : f a * (f c * Xv + f f0 + 2 * Y * Xv + 2 * f e * Y) =
            2 * y - f c * x + f a * f f0 := by
          dsimp only [Y, Xv, x₀]; simp only [map_mul]; field_simp [hfa, hxx0']; ring
        have hmul' : f a * (f c * 1 * Xv + f f0 * 1 ^ 2 + 2 * 1 * Y * Xv + 2 * f e * 1 * Y) =
            2 * y - f c * x + f a * f f0 := by linear_combination hmul
        have heq_d1 : (F0.map f).d1 ![1, Y, Xv] =
            f c * 1 * Xv + f f0 * 1 ^ 2 + 2 * 1 * Y * Xv + 2 * f e * 1 * Y := by
          dsimp only [F0, a, c, d, e, f0, g]
          simp only [Cubic3.d1, Cubic3.map, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hc021, hc030, hc012, hc003,
            map_one, map_zero]
          ring
        rw [heq_d1]
        rw [hdy'] at hmul'; exact (mul_eq_zero.mp hmul').resolve_left hfa
      have hd2_0 : (F0.map f).d2 ![1, Y, Xv] = 0 := by
        have hxx0' : x - f a * f e ≠ 0 := by simpa [x₀, map_mul] using hxx0
        have heq_d2 : (F0.map f).d2 ![1, Y, Xv] =
            f d * 1 ^ 2 + f c * 1 * Y + 2 * f a * 1 * Xv + 1 * Y ^ 2 := by
          dsimp only [F0, a, c, d, e, f0, g]
          simp only [Cubic3.d2, Cubic3.map, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hc021, hc030, hc012, hc003,
            map_one, map_zero]
          ring
        rw [heq_d2]
        have hmul : f a * (x - f x₀) ^ 2 *
            (f d * 1 ^ 2 + f c * 1 * Y + 2 * f a * 1 * Xv + 1 * Y ^ 2) =
            f a * ((x - f x₀) * (-f c * y - (3 * x ^ 2 - 2 * (f d + f x₀) * x + f a * (f g + f d * f e))) -
              (y ^ 2 + (-f c * x + f a * f f0) * y - (x - f x₀) * (x ^ 2 - f d * x + f a * f g)) +
              y * (2 * y - f c * x + f a * f f0)) := by
          dsimp only [Y, Xv, x₀]; simp only [map_mul]; field_simp [hfa, hxx0']; ring
        rw [hdx', hW_eq', hdy'] at hmul; simp only [mul_zero, add_zero, sub_zero] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hfa (pow_ne_zero 2 hxx0))
      have hd0_0 : (F0.map f).d0 ![1, Y, Xv] = 0 := by
        -- Compute directly: `d0 = 3 * eval - Y * d1 - Xv * d2` holds as a polynomial identity in ALL chars!
        have heul := Cubic3.euler_identity (F0.map f) ![1, Y, Xv]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, one_mul, hev0, hd1_0, hd2_0, mul_zero, add_zero] at heul
        exact heul
      exact ⟨fun h => by have := congrFun h 0; simp at this, hev0, hd0_0, hd1_0, hd2_0⟩
  letI : W.IsElliptic := hW_ell
  have hPstar_eq : W.toAffine.Equation x₀ 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]; dsimp only [W, x₀]; ring
  have hPstar : W.toAffine.Nonsingular x₀ 0 := W.toAffine.equation_iff_nonsingular.mp hPstar_eq
  -- From `F0 = x₁ B₂ - x₂ B₁` at `x₁ = 0`: `B₁(0, x₂, x₃) = -x₂ x₃`
  have hB1_11 : B₁ ⟨(1, 1), by decide⟩ = 0 := by
    have h := Cubic3.pencilCubic_eval ![1, 0, 0] ![0, 1, 0] B₁ B₂ ![0, 1, 0]
    rw [Cubic3.evalQuadric_three_expand, Cubic3.evalQuadric_three_expand] at h
    simp [Fin.sum_univ_three, Cubic3.eval, hc030] at h; exact h
  have hB1_22 : B₁ ⟨(2, 2), by decide⟩ = 0 := by
    have h := Cubic3.pencilCubic_eval ![1, 0, 0] ![0, 1, 0] B₁ B₂ ![0, 1, 1]
    have h' := Cubic3.pencilCubic_eval ![1, 0, 0] ![0, 1, 0] B₁ B₂ ![0, 1, -1]
    rw [Cubic3.evalQuadric_three_expand, Cubic3.evalQuadric_three_expand] at h h'
    simp [Fin.sum_univ_three, Cubic3.eval, hc021, hc030, hc012, hc003, hB1_11] at h h'
    have : 2 * B₁ ⟨(2, 2), by decide⟩ = 0 := by linear_combination h + h'
    exact (mul_eq_zero.mp this).resolve_left h2
  have hB1_12 : B₁ ⟨(1, 2), by decide⟩ = -1 := by
    have h := Cubic3.pencilCubic_eval ![1, 0, 0] ![0, 1, 0] B₁ B₂ ![0, 1, 1]
    rw [Cubic3.evalQuadric_three_expand, Cubic3.evalQuadric_three_expand] at h
    simp [Fin.sum_univ_three, Cubic3.eval, hc021, hc030, hc012, hc003, hB1_11, hB1_22] at h
    linear_combination h
  -- Define `M : F⁴ ≃ₗ F⁴` performing the two row ops `x₀ ← x₀ + β₁ x₁ + β₂ x₂ + β₃ x₃`, `x₀ ← x₀ + e x₂`,
  -- and the coordinate scaling `(a, 1, -1, -a)`!
  let β₁ := B₁ ⟨(0, 0), by decide⟩; let β₂ := B₁ ⟨(0, 1), by decide⟩; let β₃ := B₁ ⟨(0, 2), by decide⟩
  let Mlin : (Fin 4 → F) →ₗ[F] (Fin 4 → F) :=
    { toFun := fun v => ![a * (v 0 + β₁ * v 1 + (β₂ + e) * v 2 + β₃ * v 3), v 1, -v 2, -a * v 3]
      map_add' := fun x y => by funext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by funext i; fin_cases i <;> simp <;> ring }
  have hMinj : Function.Injective Mlin := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have h0 := congrFun hv 0; have h1 := congrFun hv 1; have h2' := congrFun hv 2; have h3 := congrFun hv 3
    simp [Mlin] at h0 h1 h2' h3
    have hv3 : v 3 = 0 := h3.resolve_left ha_ne
    rw [h1, h2', hv3] at h0; simp at h0
    have hv0 : v 0 = 0 := h0.resolve_left ha_ne
    funext i; fin_cases i <;> assumption
  let M : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F) :=
    LinearEquiv.ofBijective Mlin ⟨hMinj, LinearMap.surjective_of_injective hMinj⟩
  -- For `B₂' = B₂ + x₂(β₁ x₁ + β₂ x₂ + β₃ x₃)`, verify `x₁ B₂' = F0 - x₂² x₃`!
  have hB2_id : ∀ x₁ x₂ x₃ : F,
      x₁ * (evalQuadric B₂ ![x₁, x₂, x₃] - x₂ * (β₁ * x₁ + β₂ * x₂ + β₃ * x₃)) =
        F0.eval ![x₁, x₂, x₃] - x₂ ^ 2 * x₃ := by
    intro x₁ x₂ x₃
    have h := Cubic3.pencilCubic_eval ![1, 0, 0] ![0, 1, 0] B₁ B₂ ![x₁, x₂, x₃]
    have hL1 : ∑ i : Fin 3, (![1, 0, 0] : Fin 3 → F) i * (![x₁, x₂, x₃] : Fin 3 → F) i = x₁ := by
      simp [Fin.sum_univ_three]
    have hL2 : ∑ i : Fin 3, (![0, 1, 0] : Fin 3 → F) i * (![x₁, x₂, x₃] : Fin 3 → F) i = x₂ := by
      simp [Fin.sum_univ_three]
    rw [hL1, hL2] at h
    have hB1e : evalQuadric B₁ ![x₁, x₂, x₃] = x₁ * (β₁ * x₁ + β₂ * x₂ + β₃ * x₃) - x₂ * x₃ := by
      rw [Cubic3.evalQuadric_three_expand]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, hB1_11, hB1_12, hB1_22]
      dsimp only [β₁, β₂, β₃]; ring
    rw [hB1e] at h
    dsimp only [F0]; linear_combination -h
  have hB2_explicit : ∀ x₁ x₂ x₃ : F,
      evalQuadric B₂ ![x₁, x₂, x₃] - x₂ * (β₁ * x₁ + β₂ * x₂ + β₃ * x₃) =
        e * x₂ ^ 2 + (c * x₃ + f0 * x₁) * x₂ + (a * x₃ ^ 2 + d * x₁ * x₃ + g * x₁ ^ 2) := by
    intro x₁ x₂ x₃
    by_cases hx1 : x₁ = 0
    · have h00 : B₂ ⟨(0, 0), by decide⟩ = g := by
        have h := hB2_id 1 0 0
        rw [hF0_exp, Cubic3.evalQuadric_three_expand] at h
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at h
        linear_combination h
      have h1 := hB2_id 1 x₂ x₃; have h2' := hB2_id (-1) x₂ x₃
      rw [hF0_exp] at h1 h2'
      rw [Cubic3.evalQuadric_three_expand] at h1 h2' ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at h1 h2' ⊢
      rw [hx1]
      have havg : 2 * (B₂ ⟨(1, 1), by decide⟩ * x₂ ^ 2 + B₂ ⟨(1, 2), by decide⟩ * x₂ * x₃ +
          B₂ ⟨(2, 2), by decide⟩ * x₃ ^ 2 - x₂ * (β₂ * x₂ + β₃ * x₃)) =
          2 * (e * x₂ ^ 2 + c * x₃ * x₂ + a * x₃ ^ 2) := by
        linear_combination h1 - h2' - 2 * h00
      have hsub : 2 * ((B₂ ⟨(1, 1), by decide⟩ * x₂ ^ 2 + B₂ ⟨(1, 2), by decide⟩ * x₂ * x₃ +
          B₂ ⟨(2, 2), by decide⟩ * x₃ ^ 2 - x₂ * (β₂ * x₂ + β₃ * x₃)) -
          (e * x₂ ^ 2 + c * x₃ * x₂ + a * x₃ ^ 2)) = 0 := by linear_combination havg
      have h0 := (mul_eq_zero.mp hsub).resolve_left h2
      linear_combination h0
    · apply mul_left_cancel₀ hx1
      rw [hB2_id, hF0_exp]; ring
  -- Map each `v ∈ S` to `pt v ∈ W.toAffine.Point` with `M v = sc v • psiPstar W x₀ hPstar (pt v)`
  have hpt_exists : ∀ v ∈ S, ∃ (Q : W.toAffine.Point) (c' : F), c' ≠ 0 ∧ M v = c' • psiPstar W x₀ hPstar Q := by
    intro v hv
    by_cases hvP : v = ![1, 0, 0, 0]
    · subst hvP
      refine ⟨0, a, ha_ne, ?_⟩
      funext i; fin_cases i <;> simp [M, Mlin, psiPstar]
    · have hv' : v ∈ S.erase ![1, 0, 0, 0] := Finset.mem_erase.mpr ⟨hvP, hv⟩
      have h1 := hQ1 v hv; have h2' := hQ2 v hv
      have hFv : F0.eval (projFromE0 v) = 0 := by
        rw [Cubic3.pencilCubic_eval]
        have hL1 : ∑ i : Fin 3, (![1, 0, 0] : Fin 3 → F) i * projFromE0 v i = v 1 := by
          simp [Fin.sum_univ_three, projFromE0]
        have hL2 : ∑ i : Fin 3, (![0, 1, 0] : Fin 3 → F) i * projFromE0 v i = v 2 := by
          simp [Fin.sum_univ_three, projFromE0]
        rw [hL1, hL2]; linear_combination v 1 * h2' - v 2 * h1
      -- Rewrite `h1` and `h2'` in terms of `u0 := v 0 + β₁ v 1 + β₂ v 2 + β₃ v 3`
      let u0 : F := v 0 + β₁ * v 1 + β₂ * v 2 + β₃ * v 3
      have hu0_1 : u0 * v 1 - v 2 * v 3 = 0 := by
        rw [Cubic3.evalQuadric_three_expand] at h1
        simp only [projFromE0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, hB1_11, hB1_12, hB1_22] at h1
        dsimp only [u0, β₁, β₂, β₃]; linear_combination h1
      have hu0_2 : u0 * v 2 + (e * v 2 ^ 2 + (c * v 3 + f0 * v 1) * v 2 +
          (a * v 3 ^ 2 + d * v 1 * v 3 + g * v 1 ^ 2)) = 0 := by
        have hb := hB2_explicit (v 1) (v 2) (v 3)
        change evalQuadric B₂ (projFromE0 v) - v 2 * (β₁ * v 1 + β₂ * v 2 + β₃ * v 3) = _ at hb
        dsimp only [u0]; linear_combination h2' - hb
      by_cases hv1 : v 1 = 0
      · have hv2 : v 2 ≠ 0 := by
          intro hv2
          have hv3 : v 3 ≠ 0 := by
            intro hv3; apply projFromE0_ne_zero_of_mem_erase harc hP hv'
            funext i; fin_cases i <;> simp [projFromE0, hv1, hv2, hv3]
          rw [hv1, hv2] at hu0_2; simp at hu0_2
          exact hu0_2.elim ha_ne hv3
        have hv3 : v 3 = 0 := by
          have h := hF0_exp 0 (v 2) (v 3)
          have h' : F0.eval ![0, v 2, v 3] = 0 := by simpa [projFromE0, hv1] using hFv
          rw [h'] at h; simp at h; exact h.resolve_right hv2
        rw [hv1, hv3] at hu0_2
        have hu0_e : u0 + e * v 2 = 0 := by
          have : v 2 * (u0 + e * v 2) = 0 := by linear_combination hu0_2
          exact (mul_eq_zero.mp this).resolve_left hv2
        refine ⟨targetPoint W x₀ hPstar, -v 2, neg_ne_zero.mpr hv2, ?_⟩
        have hpsi_t : psiPstar W x₀ hPstar (targetPoint W x₀ hPstar) = ![0, 0, 1, 0] := by
          simp [psiPstar, targetPoint]
        rw [hpsi_t]
        funext i; fin_cases i
        · change a * (v 0 + β₁ * v 1 + (β₂ + e) * v 2 + β₃ * v 3) = (-v 2) * 0
          have : v 0 + β₁ * v 1 + (β₂ + e) * v 2 + β₃ * v 3 = u0 + e * v 2 := by dsimp only [u0]; ring
          rw [this, hu0_e, mul_zero, mul_zero]
        · change v 1 = (-v 2) * 0; rw [hv1, mul_zero]
        · change -v 2 = (-v 2) * 1; ring
        · change -a * v 3 = (-v 2) * 0; rw [hv3, mul_zero, mul_zero]
      · -- `v 1 ≠ 0`: set `Y = v 2 / v 1`, `X = v 3 / v 1`, `x = -a * X`, `y = a * (X + e) * Y`
        let Y : F := v 2 / v 1
        let Xv : F := v 3 / v 1
        have hF1YX : (Xv + e) * Y ^ 2 + (c * Xv + f0) * Y + (a * Xv ^ 2 + d * Xv + g) = 0 := by
          have h := hF0_exp (v 1) (v 2) (v 3)
          change F0.eval (projFromE0 v) = _ at h
          rw [hFv] at h
          have hmul : v 1 ^ 3 * ((Xv + e) * Y ^ 2 + (c * Xv + f0) * Y + (a * Xv ^ 2 + d * Xv + g)) = 0 := by
            dsimp only [Y, Xv]; field_simp [hv1]; linear_combination -h
          exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hv1)
        have hu0_eq : u0 = v 1 * (Xv * Y) := by
          dsimp only [Y, Xv]; field_simp [hv1]; linear_combination hu0_1
        by_cases hXe : Xv + e = 0
        · -- `Xv = -e` → `x = a e = x₀`, maps to `P_* = (x₀, 0)` (and `P_* ≠ targetPoint` since `f0 - c e ≠ 0`)!
          have hXv_e : Xv = -e := eq_neg_of_add_eq_zero_left hXe
          rw [hXe, zero_mul, zero_add, hXv_e] at hF1YX
          -- If `f0 - c e = 0`, then `a e^2 - d e + g = 0`, contradicting `hPstar` (nonsingularity of `W` at `(x₀, 0)`)!
          have hfce_ne : f0 - c * e ≠ 0 := by
            intro h0
            have hq0 : a * e ^ 2 - d * e + g = 0 := by
              have : (c * -e + f0) * Y + (a * (-e) ^ 2 + d * -e + g) =
                  (f0 - c * e) * Y + (a * e ^ 2 - d * e + g) := by ring
              rw [this, h0, zero_mul, zero_add] at hF1YX; exact hF1YX
            -- Contradicts `W.toAffine.Nonsingular x₀ 0`!
            have hns := (WeierstrassCurve.Affine.nonsingular_iff' x₀ 0).mp hPstar |>.2
            have hx_zero : -(3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * 0) = 0 := by
              dsimp only [W, x₀]; linear_combination -a * hq0
            have hy_zero : 2 * 0 + W.a₁ * x₀ + W.a₃ = 0 := by
              dsimp only [W, x₀]; linear_combination a * h0
            rcases hns with hx_ne | hy_ne
            · exact hx_ne (by linear_combination hx_zero)
            · exact hy_ne (by linear_combination hy_zero)
          have hPstar_ne_t : WeierstrassCurve.Affine.Point.some x₀ 0 hPstar ≠ targetPoint W x₀ hPstar := by
            intro heq
            dsimp only [targetPoint] at heq
            rw [WeierstrassCurve.Affine.Point.neg_some] at heq
            have hy := (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp heq |>.2
            have : W.toAffine.negY x₀ 0 = -(a * (f0 - c * e)) := by
              simp [WeierstrassCurve.Affine.negY, W, x₀]; ring
            rw [this] at hy
            exact hfce_ne ((mul_eq_zero.mp (neg_eq_zero.mp hy.symm)).resolve_left ha_ne)
          have hY_val : Y = -(a * e ^ 2 - d * e + g) / (f0 - c * e) := by
            rw [eq_div_iff hfce_ne]; linear_combination hF1YX
          have hslope : (x₀ ^ 2 + qCoeffU W x₀ * x₀ + qCoeffV W x₀) / (W.a₁ * x₀ + W.a₃) = -Y := by
            rw [hY_val]; dsimp only [qCoeffU, qCoeffV, W, x₀]
            have hden : -c * (a * e) + a * f0 = a * (f0 - c * e) := by ring
            rw [hden]; field_simp [ha_ne, hfce_ne]; ring
          refine ⟨.some x₀ 0 hPstar, v 1, hv1, ?_⟩
          rw [psiPstar_Pstar_of_ne W x₀ hPstar hPstar_ne_t, hslope]
          funext i; fin_cases i
          · change a * (v 0 + β₁ * v 1 + (β₂ + e) * v 2 + β₃ * v 3) = v 1 * 0
            have h0 : v 0 + β₁ * v 1 + (β₂ + e) * v 2 + β₃ * v 3 = v 1 * ((Xv + e) * Y) := by
              have h1' : v 0 + β₁ * v 1 + (β₂ + e) * v 2 + β₃ * v 3 = u0 + e * v 2 := by dsimp only [u0]; ring
              rw [h1', hu0_eq]; dsimp only [Y]; field_simp [hv1]
            rw [h0, hXe, zero_mul, mul_zero, mul_zero]
          · change v 1 = v 1 * 1; ring
          · change -v 2 = v 1 * -Y; dsimp only [Y]; field_simp [hv1]
          · change -a * v 3 = v 1 * x₀
            have hv3_eq : v 3 = v 1 * (-e) := by rw [← hXv_e]; dsimp only [Xv]; field_simp [hv1]
            rw [hv3_eq]; dsimp only [x₀]; ring
        · -- `Xv + e ≠ 0` → `x = -a * Xv ≠ x₀`, `y = a * (Xv + e) * Y`
          let x : F := -a * Xv
          let y : F := a * (Xv + e) * Y
          have hxx0 : x ≠ x₀ := by
            intro h0; apply hXe
            have : a * (Xv + e) = 0 := by dsimp only [x, x₀] at h0; linear_combination -h0
            exact (mul_eq_zero.mp this).resolve_left ha_ne
          have hWeq : W.toAffine.Equation x y := by
            rw [WeierstrassCurve.Affine.equation_iff]
            have hmul : (y ^ 2 + W.a₁ * x * y + W.a₃ * y) - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) =
                a ^ 2 * (Xv + e) * ((Xv + e) * Y ^ 2 + (c * Xv + f0) * Y + (a * Xv ^ 2 + d * Xv + g)) := by
              dsimp only [W, x, y, x₀]; ring
            rw [hF1YX, mul_zero] at hmul; linear_combination hmul
          have hWns : W.toAffine.Nonsingular x y := W.toAffine.equation_iff_nonsingular.mp hWeq
          refine ⟨.some x y hWns, v 1, hv1, ?_⟩
          rw [psiPstar_some_of_ne W x₀ hPstar hWns hxx0]
          funext i; fin_cases i
          · change a * (v 0 + β₁ * v 1 + (β₂ + e) * v 2 + β₃ * v 3) = v 1 * y
            have h1' : v 0 + β₁ * v 1 + (β₂ + e) * v 2 + β₃ * v 3 = u0 + e * v 2 := by dsimp only [u0]; ring
            rw [h1', hu0_eq]; dsimp only [y, Y]; field_simp [hv1]
          · change v 1 = v 1 * 1; ring
          · change -v 2 = v 1 * (y / (x - x₀))
            have hden : x - x₀ = -a * (Xv + e) := by dsimp only [x, x₀]; ring
            rw [hden]; dsimp only [y, Y]; field_simp [ha_ne, hXe, hv1]
          · change -a * v 3 = v 1 * x; dsimp only [x, Xv]; field_simp [hv1]
  choose pt sc hpt using hpt_exists
  -- `pt` is injective on `S` (since `M '' S` is an arc!)
  have harcM : IsArc F (S.image M) := harc.map_linearEquiv M
  have hpt_inj : Set.InjOn (fun v => if h : v ∈ S then pt v h else 0) (S : Set (Fin 4 → F)) := by
    intro v₁ hv₁ v₂ hv₂ h12
    have hv₁' : v₁ ∈ S := hv₁; have hv₂' : v₂ ∈ S := hv₂
    simp only [dif_pos hv₁', dif_pos hv₂'] at h12
    by_contra hne
    have hsub : ({M v₁, M v₂} : Finset (Fin 4 → F)) ⊆ S.image M := by
      intro z hz; simp at hz; rcases hz with rfl | rfl <;> exact Finset.mem_image_of_mem M (by assumption)
    have hMne : M v₁ ≠ M v₂ := fun h => hne (M.injective h)
    have hli := harcM {M v₁, M v₂} hsub (by rw [Finset.card_pair hMne]; omega)
    let x1 : ({M v₁, M v₂} : Finset (Fin 4 → F)) := ⟨M v₁, by simp⟩
    let x2 : ({M v₁, M v₂} : Finset (Fin 4 → F)) := ⟨M v₂, by simp⟩
    have hxne : x1 ≠ x2 := fun h => hMne (congrArg (fun z : ({M v₁, M v₂} : Finset (Fin 4 → F)) => z.1) h)
    have huniv : (Finset.univ : Finset ({M v₁, M v₂} : Finset (Fin 4 → F))) = {x1, x2} := by
      ext ⟨z, hz⟩; simp [x1, x2] at hz ⊢; exact ⟨fun h => h.imp id Eq.symm, fun h => h.imp id Eq.symm⟩
    have hprop : M v₁ = (sc v₁ hv₁' / sc v₂ hv₂') • M v₂ := by
      rw [(hpt v₁ hv₁').2, (hpt v₂ hv₂').2, h12, smul_smul, div_mul_cancel₀ _ (hpt v₂ hv₂').1]
    have h0' := Fintype.linearIndependent_iff.mp hli (fun z => if z = x1 then 1 else -(sc v₁ hv₁' / sc v₂ hv₂')) (by
      rw [huniv, Finset.sum_pair hxne]
      simp only [ite_true, ite_false, hxne.symm, one_smul, neg_smul]
      change M v₁ + -((sc v₁ hv₁' / sc v₂ hv₂') • M v₂) = 0; rw [← sub_eq_add_neg, sub_eq_zero]; exact hprop) x1
    simp at h0'
  letI : Finite W.toAffine.Point := finite_ellipticPoint F W
  letI : Fintype W.toAffine.Point := Fintype.ofFinite _
  let A : Finset W.toAffine.Point := S.image (fun v => if h : v ∈ S then pt v h else 0)
  have hA_card : A.card = S.card := Finset.card_image_of_injOn hpt_inj
  -- `0 ∈ A` because `P = ![1, 0, 0, 0] ∈ S` maps to `0` (`M P = a • ![1, 0, 0, 0] = a • psiPstar 0`)!
  have h0_mem_A : (0 : W.toAffine.Point) ∈ A := by
    refine Finset.mem_image.mpr ⟨![1, 0, 0, 0], hP, ?_⟩
    simp only [dif_pos hP]
    have hMP : M ![1, 0, 0, 0] = a • ![1, 0, 0, 0] := by
      funext i; fin_cases i <;> simp [M, Mlin]
    have hptP := (hpt ![1, 0, 0, 0] hP).2
    rw [hMP] at hptP
    -- Only `Q = 0` has `psiPstar W x₀ hPstar Q` proportional to `![1, 0, 0, 0]`!
    by_contra hQne
    have h0 := congrFun hptP 0; have h1 := congrFun hptP 1; have h2' := congrFun hptP 2
    cases hQ : pt ![1, 0, 0, 0] hP with
    | zero => exact hQne hQ
    | some x y h =>
      rw [hQ] at hptP
      by_cases ht : WeierstrassCurve.Affine.Point.some x y h = targetPoint W x₀ hPstar
      · have := congrFun hptP 2; simp [psiPstar, ht] at this; exact (hpt ![1, 0, 0, 0] hP).1 this.symm
      · have h1 := congrFun hptP 1
        dsimp only [Pi.smul_apply, smul_eq_mul, psiPstar] at h1
        rw [if_neg ht] at h1
        by_cases hx : x = x₀
        · rw [if_pos hx] at h1; simp at h1; exact (hpt ![1, 0, 0, 0] hP).1 h1.symm
        · rw [if_neg hx] at h1; simp at h1; exact (hpt ![1, 0, 0, 0] hP).1 h1.symm
  -- `targetPoint W x₀ hPstar ∉ restrictedSumset A 4` by `psiPstar_dep_of_sum_eq_target` and `harcM`!
  have ht_not_sum : targetPoint W x₀ hPstar ∉ restrictedSumset A 4 := by
    rintro ⟨B, hBA, hBcard, hBsum⟩
    obtain ⟨Q₁, Q₂, Q₃, Q₄, h12, h13, h14, h23, h24, h34, hBeq⟩ := Finset.card_eq_four.mp hBcard
    have hsum4 : Q₁ + Q₂ + Q₃ + Q₄ = targetPoint W x₀ hPstar := by
      rw [hBeq] at hBsum
      simp [Finset.sum_insert, h12, h13, h14, h23, h24, h34] at hBsum
      abel_nf at hBsum ⊢; exact hBsum
    have hdep := psiPstar_dep_of_sum_eq_target W x₀ hPstar Q₁ Q₂ Q₃ Q₄ h12 h13 h14 h23 h24 h34 hsum4
    apply hdep
    have hlift : ∀ Q ∈ B, ∃ v ∈ S, ∃ c' : F, c' ≠ 0 ∧ M v = c' • psiPstar W x₀ hPstar Q := by
      intro Q hQ
      obtain ⟨v, hvS, hptv⟩ := Finset.mem_image.mp (hBA hQ)
      simp only [dif_pos hvS] at hptv
      exact ⟨v, hvS, sc v hvS, (hpt v hvS).1, hptv ▸ (hpt v hvS).2⟩
    obtain ⟨v₁, hv1, c₁', hc1', hM1⟩ := hlift Q₁ (by rw [hBeq]; simp)
    obtain ⟨v₂, hv2, c₂', hc2', hM2⟩ := hlift Q₂ (by rw [hBeq]; simp)
    obtain ⟨v₃, hv3, c₃', hc3', hM3⟩ := hlift Q₃ (by rw [hBeq]; simp)
    obtain ⟨v₄, hv4, c₄', hc4', hM4⟩ := hlift Q₄ (by rw [hBeq]; simp)
    -- `psiPstar` of distinct points are never proportional (so `M v_i` are distinct)!
    have hv_ne : ∀ (a' b' : Fin 4 → F) (Qa Qb : W.toAffine.Point) (ca cb : F),
        ca ≠ 0 → cb ≠ 0 → M a' = ca • psiPstar W x₀ hPstar Qa → M b' = cb • psiPstar W x₀ hPstar Qb →
        Qa ≠ Qb → M a' ≠ M b' := by
      intro a' b' Qa Qb ca cb hca hcb hMa hMb hQne hMab
      have hprop : ca • psiPstar W x₀ hPstar Qa = cb • psiPstar W x₀ hPstar Qb := hMa.symm.trans (hMab.trans hMb)
      have h1 := psiPstar_not_proportional W x₀ hPstar (P := Qa) (Q := Qb) (c := cb / ca)
        (div_ne_zero hcb hca) (by
          rw [← inv_smul_smul₀ hca (psiPstar W x₀ hPstar Qa), hprop, smul_smul]
          congr 1; ring)
      exact hQne h1
    have hm12 := hv_ne v₁ v₂ Q₁ Q₂ c₁' c₂' hc1' hc2' hM1 hM2 h12
    have hm13 := hv_ne v₁ v₃ Q₁ Q₃ c₁' c₃' hc1' hc3' hM1 hM3 h13
    have hm14 := hv_ne v₁ v₄ Q₁ Q₄ c₁' c₄' hc1' hc4' hM1 hM4 h14
    have hm23 := hv_ne v₂ v₃ Q₂ Q₃ c₂' c₃' hc2' hc3' hM2 hM3 h23
    have hm24 := hv_ne v₂ v₄ Q₂ Q₄ c₂' c₄' hc2' hc4' hM2 hM4 h24
    have hm34 := hv_ne v₃ v₄ Q₃ Q₄ c₃' c₄' hc3' hc4' hM3 hM4 h34
    let U : Finset (Fin 4 → F) := {M v₁, M v₂, M v₃, M v₄}
    have hUsub : U ⊆ S.image M := by
      intro z hz; simp [U] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem M (by assumption)
    have hUcard : U.card ≤ 4 := by
      dsimp only [U]; rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [hm12, hm13, hm14, hm23, hm24, hm34]
    have hliU := harcM U hUsub hUcard
    rw [Fintype.linearIndependent_iff]; intro coef hcoef i
    let cs : Fin 4 → F := ![c₁', c₂', c₃', c₄']
    let ms : Fin 4 → U := ![⟨M v₁, by simp [U]⟩, ⟨M v₂, by simp [U]⟩, ⟨M v₃, by simp [U]⟩, ⟨M v₄, by simp [U]⟩]
    have hms_bij : Function.Bijective ms := by
      refine ⟨fun j₁ j₂ hj => ?_, fun ⟨z, hz⟩ => ?_⟩
      · have hj' := congrArg Subtype.val hj
        fin_cases j₁ <;> fin_cases j₂ <;> simp only [ms, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hj' ⊢
        all_goals first | rfl | exact absurd hj' hm12 | exact absurd hj' hm13 | exact absurd hj' hm14 |
          exact absurd hj' hm23 | exact absurd hj' hm24 | exact absurd hj' hm34 |
          exact absurd hj'.symm hm12 | exact absurd hj'.symm hm13 | exact absurd hj'.symm hm14 |
          exact absurd hj'.symm hm23 | exact absurd hj'.symm hm24 | exact absurd hj'.symm hm34
      · simp [U] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    let e4 : Fin 4 ≃ U := Equiv.ofBijective ms hms_bij
    have haU : ∑ u : U, (coef (e4.symm u) / cs (e4.symm u)) • u.1 = 0 := by
      rw [← e4.sum_comp]
      convert hcoef using 1
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [Equiv.symm_apply_apply]
      simp only [e4, Equiv.ofBijective_apply, ms, cs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, hM1, hM2, hM3, hM4, smul_smul,
        div_mul_cancel₀ _ hc1', div_mul_cancel₀ _ hc2', div_mul_cancel₀ _ hc3', div_mul_cancel₀ _ hc4']
    have h0 := Fintype.linearIndependent_iff.mp hliU (fun u => coef (e4.symm u) / cs (e4.symm u)) haU (e4 i)
    rw [Equiv.symm_apply_apply] at h0
    fin_cases i
    · exact (div_eq_zero_iff.mp h0).resolve_right hc1'
    · exact (div_eq_zero_iff.mp h0).resolve_right hc2'
    · exact (div_eq_zero_iff.mp h0).resolve_right hc3'
    · exact (div_eq_zero_iff.mp h0).resolve_right hc4'
  -- Apply `k4_elliptic_coset_necessity`: `A ⊆ a₀ + H`, `H.index = 2`, `targetPoint ∉ 4•a₀ + H = H`
  have h2tor : Nat.card (twoTorsion W.toAffine.Point) ≤ 4 := elliptic_twoTorsion_card_le_four hodd W
  have hHi : Fintype.card W.toAffine.Point ≤ Fintype.card F + 1 + Nat.sqrt (4 * Fintype.card F) := by
    rw [← Nat.card_eq_fintype_card]; exact hHasse W hW_ell
  have hcos := (k4_elliptic_coset_necessity hHR3 hodd hq h2tor hHi A (hA_card ▸ hS)
    (targetPoint W x₀ hPstar)).mp ht_not_sum
  obtain ⟨H, a₀, hidx, hA_cos, ht_avoid⟩ := hcos
  -- Since `0 ∈ A`, `0 - a₀ ∈ H`, so `a₀ ∈ H` and hence `A ⊆ H` and `targetPoint ∉ H`!
  have ha0_mem : a₀ ∈ H := by
    have h0 := hA_cos 0 h0_mem_A
    rw [zero_sub] at h0; exact H.neg_mem_iff.mp h0
  have hAH : ∀ Q ∈ A, Q ∈ H := by
    intro Q hQ
    have h1 := hA_cos Q hQ
    have h2' := H.add_mem h1 ha0_mem
    simpa [sub_add_cancel] using h2'
  have ht_not_H : targetPoint W x₀ hPstar ∉ H := by
    intro htH
    apply ht_avoid
    have h4a0 : (4 : ℕ) • a₀ ∈ H := H.nsmul_mem ha0_mem 4
    exact H.sub_mem htH h4a0
  refine ⟨W, hW_ell, x₀, hPstar, H, A, M, hidx, ht_not_H, hAH, hA_card, ?_, ?_⟩
  · intro v hv
    exact ⟨pt v hv, Finset.mem_image.mpr ⟨v, hv, by simp [dif_pos hv]⟩, sc v hv, (hpt v hv).1, (hpt v hv).2⟩
  · intro Q hQ
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hQ
    simp only [dif_pos hv]
    exact ⟨v, hv, sc v hv, (hpt v hv).1, (hpt v hv).2⟩

/-! ### Section 3: Combining Case 4A and Case 4B for Any Smooth Pencil Cubic -/

set_option maxHeartbeats 1200000 in
/-- **Only-if classification for an arc `S ⊂ F⁴` with `P = ![1,0,0,0] ∈ S`, `(q+7)/2 ≤ |S|`,
and `h(S) = 8`.** -/
theorem classify_k4_arc_schur_eight
    (hodd : Odd (Fintype.card F)) (hq : 205 ≤ Fintype.card F)
    (hHR3 : HypothesisHR3.{u}) (hHasse : CitedHasseBound F)
    {S : Finset (Fin 4 → F)} (harc : IsArc F S) (hP : (![1, 0, 0, 0] : Fin 4 → F) ∈ S)
    (hS : (Fintype.card F + 7) / 2 ≤ S.card)
    (hrank : Module.finrank F (quadraticEvaluation (fun x : S => x.1)).range = 8) :
    ∃ (W : WeierstrassCurve F) (hW : W.IsElliptic) (x₀ : F)
      (hPstar : W.toAffine.Nonsingular x₀ 0)
      (H : AddSubgroup W.toAffine.Point) (A : Finset W.toAffine.Point)
      (M : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F)),
      H.index = 2 ∧ targetPoint W x₀ hPstar ∉ H ∧
      (∀ P ∈ A, P ∈ H) ∧ A.card = S.card ∧
      (∀ v ∈ S, ∃ P ∈ A, ∃ c : F, c ≠ 0 ∧ M v = c • psiPstar W x₀ hPstar P) ∧
      (∀ P ∈ A, ∃ v ∈ S, ∃ c : F, c ≠ 0 ∧ M v = c • psiPstar W x₀ hPstar P) := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hodd
  let K := AlgebraicClosure F
  let f : F →+* K := algebraMap F K
  have h2K : (2 : K) ≠ 0 := fun h0 => h2 (f.injective (by simpa [map_ofNat] using h0))
  -- Step 1: Extract two linearly independent quadrics `Q₁, Q₂ ∈ ker(quadraticEvaluation S)` (nullity = 2)
  have hker_dim : Module.finrank F (quadraticEvaluation (fun x : S => x.1)).ker = 2 := by
    have hrn := quadraticEvaluation_rank_nullity (fun x : S => x.1)
    have h10 : Fintype.card (QuadraticMonomial 4) = 10 := by decide
    rw [h10, hrank] at hrn; omega
  let bker := (Module.finBasis F (quadraticEvaluation (fun x : S => x.1)).ker).reindex (finCongr hker_dim)
  let Q₁ : Quadric F 4 := (bker 0).1
  let Q₂ : Quadric F 4 := (bker 1).1
  have hQ1 : ∀ v ∈ S, evalQuadric Q₁ v = 0 := fun v hv => congrFun (LinearMap.mem_ker.mp (bker 0).2) ⟨v, hv⟩
  have hQ2 : ∀ v ∈ S, evalQuadric Q₂ v = 0 := fun v hv => congrFun (LinearMap.mem_ker.mp (bker 1).2) ⟨v, hv⟩
  have hQ_li : LinearIndependent F ![Q₁, Q₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hsub : c 0 • bker 0 + c 1 • bker 1 = 0 := Subtype.ext (by simpa [Fin.sum_univ_two, Q₁, Q₂] using hc)
    exact Fintype.linearIndependent_iff.mp bker.linearIndependent c (by simpa [Fin.sum_univ_two] using hsub) i
  -- Step 2: By `pencil_cubic_smooth`, `L₁, L₂` are LI and `F0 = pencilCubic L₁ L₂ B₁ B₂` is smooth over `K`
  obtain ⟨hL_li, hF_ne, hF_irr, hF_smooth⟩ :=
    pencil_cubic_smooth hodd hq hHR3 harc hP hS hrank Q₁ Q₂ hQ_li hQ1 hQ2
  let L₁ := quadric4L Q₁; let L₂ := quadric4L Q₂
  let B₁ := quadric4B Q₁; let B₂ := quadric4B Q₂
  let F0 := Cubic3.pencilCubic L₁ L₂ B₁ B₂
  -- `R₀ = L₁ × L₂ ≠ 0` lies on `F0 = 0`, and `∇F0(R₀) ≠ 0` defines the tangent line `ℓ₀`
  let R₀ : Fin 3 → F := ![L₁ 1 * L₂ 2 - L₁ 2 * L₂ 1, L₁ 2 * L₂ 0 - L₁ 0 * L₂ 2, L₁ 0 * L₂ 1 - L₁ 1 * L₂ 0]
  have hR0_L1 : ∑ j : Fin 3, L₁ j * R₀ j = 0 := by simp [R₀, Fin.sum_univ_three]; ring
  have hR0_L2 : ∑ j : Fin 3, L₂ j * R₀ j = 0 := by simp [R₀, Fin.sum_univ_three]; ring
  have hR0_ne : R₀ ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0; have h01 := congrFun h0 1; have h02 := congrFun h0 2
    simp [R₀] at h00 h01 h02
    have hL1_ne : L₁ ≠ 0 := by
      intro hz; have := Fintype.linearIndependent_iff.mp hL_li ![1, 0] (by simp [Fin.sum_univ_two]; exact hz) 0
      simp at this
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hL1_ne
    have hdep : L₂ = (L₂ j / L₁ j) • L₁ := by
      funext i; fin_cases j <;> fin_cases i <;> simp at hj ⊢ <;> field_simp [hj]
      all_goals first | linear_combination h00 | linear_combination -h00 |
        linear_combination h01 | linear_combination -h01 |
        linear_combination h02 | linear_combination -h02 | ring
    have hsum_dep : ∑ k : Fin 2, (![L₂ j / L₁ j, (-1 : F)] k) • ![L₁, L₂] k = 0 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul]
      rw [← hdep, add_neg_cancel]
    have := Fintype.linearIndependent_iff.mp hL_li ![L₂ j / L₁ j, -1] hsum_dep 1
    simp at this
  have hR0_F : F0.eval R₀ = 0 := by rw [Cubic3.pencilCubic_eval, hR0_L1, hR0_L2]; ring
  let gR0 : Fin 3 → F := ![F0.d0 R₀, F0.d1 R₀, F0.d2 R₀]
  have hgR0_ne : gR0 ≠ 0 := by
    intro h0
    have hd0 : F0.d0 R₀ = 0 := by simpa [gR0] using congrFun h0 0
    have hd1 : F0.d1 R₀ = 0 := by simpa [gR0] using congrFun h0 1
    have hd2 : F0.d2 R₀ = 0 := by simpa [gR0] using congrFun h0 2
    apply hF_smooth (fun i => f (R₀ i))
    refine ⟨fun hz => hR0_ne (funext fun i => f.injective (by simpa using congrFun hz i)), ?_, ?_, ?_, ?_⟩
    · have := congrArg f hR0_F; simpa [Cubic3.eval, Cubic3.map] using this
    · have := congrArg f hd0; simpa [Cubic3.d0, Cubic3.map, map_ofNat] using this
    · have := congrArg f hd1; simpa [Cubic3.d1, Cubic3.map, map_ofNat] using this
    · have := congrArg f hd2; simpa [Cubic3.d2, Cubic3.map, map_ofNat] using this
  have hgR0_R0 : ∑ j : Fin 3, gR0 j * R₀ j = 0 := by
    have heul := Cubic3.euler_identity F0 R₀
    rw [hR0_F, mul_zero] at heul
    simp only [gR0, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination heul
  -- Pick `u₀ ∈ ker(gR0)` linearly independent of `R₀`, and `w₀` with `gR0 · w₀ = 1`
  obtain ⟨k0, hk0⟩ := Function.ne_iff.mp hgR0_ne
  change gR0 k0 ≠ 0 at hk0
  let w₀ : Fin 3 → F := (gR0 k0)⁻¹ • Pi.single k0 1
  have hgw0 : ∑ j : Fin 3, gR0 j * w₀ j = 1 := by
    simp only [w₀, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ k0]; simp [hk0]
  -- Pick `u₀` orthogonal to `gR0` and LI from `R₀`: since `dim ker(gR0) = 2`, pick `u₀ ∈ ker(gR0) \ F ∙ R₀`
  have hu0_exists : ∃ u₀ : Fin 3 → F, (∑ j : Fin 3, gR0 j * u₀ j = 0) ∧ LinearIndependent F ![R₀, u₀] := by
    let gMap : (Fin 3 → F) →ₗ[F] F :=
      { toFun := fun v => ∑ j : Fin 3, gR0 j * v j
        map_add' := fun x y => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring }
    let ker_g : Submodule F (Fin 3 → F) := LinearMap.ker gMap
    have hdim_ker : Module.finrank F ker_g = 2 := by
      have hsurj : Function.Surjective gMap := by
        intro y; refine ⟨y • w₀, ?_⟩
        change ∑ j : Fin 3, gR0 j * (y * w₀ j) = y
        have : ∑ j : Fin 3, gR0 j * (y * w₀ j) = y * (∑ j : Fin 3, gR0 j * w₀ j) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [this, hgw0, mul_one]
      have h1 := LinearMap.finrank_range_add_finrank_ker gMap
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
          Module.finrank_fin_fun] at h1
      change 1 + Module.finrank F ker_g = 3 at h1
      omega
    have hR0_mem : R₀ ∈ ker_g := hgR0_R0
    have hspan_lt : Submodule.span F {R₀} < ker_g := by
      refine lt_of_le_of_ne (Submodule.span_le.mpr (by simpa using hR0_mem)) ?_
      intro heq
      have h1 : Module.finrank F (Submodule.span F {R₀}) = 1 := finrank_span_singleton hR0_ne
      rw [heq, hdim_ker] at h1; omega
    obtain ⟨u₀, hu0_mem, hu0_not⟩ := SetLike.exists_of_lt hspan_lt
    refine ⟨u₀, hu0_mem, ?_⟩
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hsum : c 0 • R₀ + c 1 • u₀ = 0 := by simpa [Fin.sum_univ_two] using hc
    by_cases hc1 : c 1 = 0
    · rw [hc1, zero_smul, add_zero] at hsum
      have hc0 := (smul_eq_zero.mp hsum).resolve_right hR0_ne
      fin_cases i <;> assumption
    · exfalso; apply hu0_not
      rw [Submodule.mem_span_singleton]
      refine ⟨-(c 0 / c 1), ?_⟩
      funext j; have hj := congrFun hsum j; simp at hj
      have hj' : c 1 * u₀ j = -(c 0 * R₀ j) := by linear_combination hj
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hc1]; linear_combination -hj'
  obtain ⟨u₀, hgu0, hRu_li⟩ := hu0_exists
  -- Expand `F0(s R₀ + t u₀) = t^2 (α s + β t)`
  let α : F := R₀ 0 * F0.d0 u₀ + R₀ 1 * F0.d1 u₀ + R₀ 2 * F0.d2 u₀
  let β : F := F0.eval u₀
  have hF0_tang : ∀ s t : F, F0.eval (s • R₀ + t • u₀) = t ^ 2 * (α * s + β * t) := fun s t => by
    rw [Cubic3.eval_linear_comb, hR0_F]
    have h0 : u₀ 0 * F0.d0 R₀ + u₀ 1 * F0.d1 R₀ + u₀ 2 * F0.d2 R₀ = 0 := by
      simp only [gR0, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hgu0
      linear_combination hgu0
    rw [h0]; dsimp only [α, β]; ring
  -- `(α, β) ≠ (0, 0)`, else the tangent line `ℓ₀` divides `F0`!
  have hαβ_ne : α ≠ 0 ∨ β ≠ 0 := by
    by_contra h0; push_neg at h0
    have hliK : LinearIndependent K ![fun i => f (R₀ i), fun i => f (u₀ i)] := by
      rw [Fintype.linearIndependent_iff]; intro c hc i
      -- Linear independence over `F` implies linear independence over `K` (2×3 rank = 2, some 2×2 minor ≠ 0!)
      have hminor : ∃ j₁ j₂ : Fin 3, R₀ j₁ * u₀ j₂ - R₀ j₂ * u₀ j₁ ≠ 0 := by
        by_contra hall; push_neg at hall
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hR0_ne
        change R₀ j ≠ 0 at hj
        have hdep : u₀ = (u₀ j / R₀ j) • R₀ := by
          funext r; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hj]
          linear_combination hall j r
        have hsum_dep : ∑ k : Fin 2, (![u₀ j / R₀ j, (-1 : F)] k) • ![R₀, u₀] k = 0 := by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul]
          rw [← hdep, add_neg_cancel]
        have := Fintype.linearIndependent_iff.mp hRu_li ![u₀ j / R₀ j, -1] hsum_dep 1
        simp at this
      obtain ⟨j₁, j₂, hdet⟩ := hminor
      have hfdet : f (R₀ j₁) * f (u₀ j₂) - f (R₀ j₂) * f (u₀ j₁) ≠ 0 := fun h =>
        hdet (f.injective (by simpa [map_sub, map_mul] using h))
      have h1 := congrFun hc j₁; have h2' := congrFun hc j₂
      simp [Fin.sum_univ_two] at h1 h2'
      have hc0 : c 0 = 0 := by
        have : (f (R₀ j₁) * f (u₀ j₂) - f (R₀ j₂) * f (u₀ j₁)) * c 0 = 0 := by
          linear_combination f (u₀ j₂) * h1 - f (u₀ j₁) * h2'
        exact (mul_eq_zero.mp this).resolve_left hfdet
      have hc1 : c 1 = 0 := by
        have : (f (R₀ j₁) * f (u₀ j₂) - f (R₀ j₂) * f (u₀ j₁)) * c 1 = 0 := by
          linear_combination f (R₀ j₁) * h2' - f (R₀ j₂) * h1
        exact (mul_eq_zero.mp this).resolve_left hfdet
      fin_cases i <;> assumption
    have hvanK : ∀ s t : K, (F0.map f).eval (s • (fun i => f (R₀ i)) + t • (fun i => f (u₀ i))) = 0 := by
      intro s t
      rw [Cubic3.eval_linear_comb]
      have hR0_FK : (F0.map f).eval (fun i => f (R₀ i)) = 0 := by
        have := congrArg f hR0_F; simpa [Cubic3.eval, Cubic3.map] using this
      have hβK : (F0.map f).eval (fun i => f (u₀ i)) = 0 := by
        have := congrArg f h0.2; simpa [β, Cubic3.eval, Cubic3.map] using this
      have hguK : f (u₀ 0) * (F0.map f).d0 (fun i => f (R₀ i)) +
          f (u₀ 1) * (F0.map f).d1 (fun i => f (R₀ i)) +
          f (u₀ 2) * (F0.map f).d2 (fun i => f (R₀ i)) = 0 := by
        have := congrArg f hgu0
        simp only [gR0, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_add, map_mul, map_zero] at this
        have hd0 : (F0.map f).d0 (fun i => f (R₀ i)) = f (F0.d0 R₀) := by simp [Cubic3.d0, Cubic3.map, map_ofNat]
        have hd1 : (F0.map f).d1 (fun i => f (R₀ i)) = f (F0.d1 R₀) := by simp [Cubic3.d1, Cubic3.map, map_ofNat]
        have hd2 : (F0.map f).d2 (fun i => f (R₀ i)) = f (F0.d2 R₀) := by simp [Cubic3.d2, Cubic3.map, map_ofNat]
        rw [hd0, hd1, hd2]; linear_combination this
      have hαK : f (R₀ 0) * (F0.map f).d0 (fun i => f (u₀ i)) +
          f (R₀ 1) * (F0.map f).d1 (fun i => f (u₀ i)) +
          f (R₀ 2) * (F0.map f).d2 (fun i => f (u₀ i)) = 0 := by
        have := congrArg f h0.1
        simp only [α, map_add, map_mul, map_zero] at this
        have hd0 : (F0.map f).d0 (fun i => f (u₀ i)) = f (F0.d0 u₀) := by simp [Cubic3.d0, Cubic3.map, map_ofNat]
        have hd1 : (F0.map f).d1 (fun i => f (u₀ i)) = f (F0.d1 u₀) := by simp [Cubic3.d1, Cubic3.map, map_ofNat]
        have hd2 : (F0.map f).d2 (fun i => f (u₀ i)) = f (F0.d2 u₀) := by simp [Cubic3.d2, Cubic3.map, map_ofNat]
        rw [hd0, hd1, hd2]; linear_combination this
      rw [hR0_FK, hβK, hguK, hαK]; ring
    have hF0K_ne : F0.map f ≠ 0 := by
      have hmk : ∀ C : Cubic3 F, C.map f = 0 → C = 0 := fun C hz => by
        cases C
        simp only [Cubic3.map, Cubic3.zero_eq_zero, Cubic3.zero, Cubic3.mk.injEq] at hz ⊢
        rcases hz with ⟨h1, h2', h3, h4, h5, h6, h7, h8, h9, h10⟩
        exact ⟨f.injective (h1.trans (map_zero f).symm), f.injective (h2'.trans (map_zero f).symm),
          f.injective (h3.trans (map_zero f).symm), f.injective (h4.trans (map_zero f).symm),
          f.injective (h5.trans (map_zero f).symm), f.injective (h6.trans (map_zero f).symm),
          f.injective (h7.trans (map_zero f).symm), f.injective (h8.trans (map_zero f).symm),
          f.injective (h9.trans (map_zero f).symm), f.injective (h10.trans (map_zero f).symm)⟩
      exact fun hz => hF_ne (hmk F0 hz)
    obtain ⟨M, CK, hM_ne, hCK_ne, hfac⟩ := Cubic3.factors_of_vanish_plane h2K hF0K_ne hliK hvanK
    exact hF_irr M CK hM_ne hCK_ne hfac
  -- Helper: changing `(x₁, x₂, x₃)` by `T` and changing basis of `(Q₁, Q₂)` preserves smoothness of `F`!
  -- Now split on `α = 0` (Subcase 4A: flex, impossible) vs `α ≠ 0` (Subcase 4B: non-flex)!
  by_cases hα : α = 0
  · -- **SUBCASE 4A: `α = 0` (`β ≠ 0`)**
    exfalso
    have hβ : β ≠ 0 := hαβ_ne.resolve_left (not_not.mpr hα)
    -- `T : F³ ≃ₗ F³` mapping `e₀ ↦ u₀`, `e₁ ↦ R₀`, `e₂ ↦ w₀`
    let Tlin : (Fin 3 → F) →ₗ[F] (Fin 3 → F) :=
      { toFun := fun v => v 0 • u₀ + v 1 • R₀ + v 2 • w₀
        map_add' := fun x y => by funext i; simp; ring
        map_smul' := fun c x => by funext i; simp; ring }
    have hTinj : Function.Injective Tlin := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have hgv : ∑ j : Fin 3, gR0 j * (Tlin v) j = 0 := by rw [hv]; simp
      have hv2 : v 2 = 0 := by
        have : ∑ j : Fin 3, gR0 j * (Tlin v) j =
            v 0 * (∑ j, gR0 j * u₀ j) + v 1 * (∑ j, gR0 j * R₀ j) + v 2 * (∑ j, gR0 j * w₀ j) := by
          simp only [Tlin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [this, hgu0, hgR0_R0, hgw0] at hgv; linear_combination hgv
      have h01 : v 1 • R₀ + v 0 • u₀ = 0 := by
        have := hv; simp only [Tlin, LinearMap.coe_mk, AddHom.coe_mk, hv2, zero_smul, add_zero] at this
        rw [add_comm]; exact this
      have hv1 := Fintype.linearIndependent_iff.mp hRu_li ![v 1, v 0] (by simpa [Fin.sum_univ_two] using h01) 0
      have hv0 := Fintype.linearIndependent_iff.mp hRu_li ![v 1, v 0] (by simpa [Fin.sum_univ_two] using h01) 1
      simp at hv0 hv1; funext i; fin_cases i <;> assumption
    let T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) :=
      LinearEquiv.ofBijective Tlin ⟨hTinj, LinearMap.surjective_of_injective hTinj⟩
    let M4 := liftEquiv3to4 T
    let S1 := S.image M4.symm
    have hP1 : (![1, 0, 0, 0] : Fin 4 → F) ∈ S1 := by
      refine Finset.mem_image.mpr ⟨![1, 0, 0, 0], hP, ?_⟩
      apply M4.injective; rw [M4.apply_symm_apply]
      have h0 : projFromE0 (![1, 0, 0, 0] : Fin 4 → F) = 0 := by funext i; fin_cases i <;> rfl
      funext i; fin_cases i <;> simp [M4, liftEquiv3to4, h0]
    have harc1 : IsArc F S1 := harc.map_linearEquiv M4.symm
    have hS1_card : S1.card = S.card := Finset.card_image_of_injective S M4.symm.injective
    let L1s : Fin 3 → F := fun j => ∑ i, L₁ i * T (Pi.single j 1) i
    let L2s : Fin 3 → F := fun j => ∑ i, L₂ i * T (Pi.single j 1) i
    let B1s := pullbackQuadric3 B₁ T
    let B2s := pullbackQuadric3 B₂ T
    have hL1s_eval : ∀ u, ∑ j, L1s j * u j = ∑ i, L₁ i * T u i := fun u => by
      have hu : u = ∑ j : Fin 3, u j • Pi.single j (1 : F) := by funext k; simp [Pi.single_apply]
      conv_rhs => rw [hu, map_sum]
      simp only [L1s, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have hL2s_eval : ∀ u, ∑ j, L2s j * u j = ∑ i, L₂ i * T u i := fun u => by
      have hu : u = ∑ j : Fin 3, u j • Pi.single j (1 : F) := by funext k; simp [Pi.single_apply]
      conv_rhs => rw [hu, map_sum]
      simp only [L2s, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have hL1s_1 : L1s 1 = 0 := by
      have h := hL1s_eval ![0, 1, 0]
      conv_lhs at h => simp only [Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, mul_one, zero_add, add_zero]
      have hT1 : T ![0, 1, 0] = R₀ := by change Tlin ![0, 1, 0] = R₀; simp [Tlin]
      rw [h, hT1]; exact hR0_L1
    have hL2s_1 : L2s 1 = 0 := by
      have h := hL2s_eval ![0, 1, 0]
      conv_lhs at h => simp only [Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, mul_one, zero_add, add_zero]
      have hT1 : T ![0, 1, 0] = R₀ := by change Tlin ![0, 1, 0] = R₀; simp [Tlin]
      rw [h, hT1]; exact hR0_L2
    have hdet : L1s 2 * L2s 0 - L1s 0 * L2s 2 ≠ 0 := by
      intro h0
      have hL1s_ne : L1s ≠ 0 := by
        intro hz
        have h1 : L₁ = 0 := funext fun k => by
          have := hL1s_eval (T.symm (Pi.single k 1))
          rw [T.apply_symm_apply] at this; simp [hz, Pi.single_apply] at this; exact this.symm
        have := Fintype.linearIndependent_iff.mp hL_li ![1, 0] (by simp [Fin.sum_univ_two]; exact h1) 0
        simp at this
      have hdep : L2s 2 • L1s + (-L1s 2) • L2s = 0 := by
        funext i; fin_cases i
        · simp; linear_combination -h0
        · simp [hL1s_1, hL2s_1]
        · simp; ring
      have hdep0 : L2s 0 • L1s + (-L1s 0) • L2s = 0 := by
        funext i; fin_cases i
        · simp; ring
        · simp [hL1s_1, hL2s_1]
        · simp; linear_combination h0
      have hLs_li : LinearIndependent F ![L1s, L2s] := by
        rw [Fintype.linearIndependent_iff]; intro c hc i
        have hrel : c 0 • L₁ + c 1 • L₂ = 0 := funext fun k => by
          have hall : ∀ u : Fin 3 → F, c 0 * (∑ j, L1s j * u j) + c 1 * (∑ j, L2s j * u j) = 0 := fun u => by
            have hsum : c 0 * (∑ j, L1s j * u j) + c 1 * (∑ j, L2s j * u j) =
                ∑ j : Fin 3, (c 0 * L1s j + c 1 * L2s j) * u j := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [hsum]; refine Finset.sum_eq_zero fun j _ => ?_
            have hj := congrFun hc j; simp [Fin.sum_univ_two] at hj; rw [hj, zero_mul]
          have hspec := hall (T.symm (Pi.single k 1))
          rw [hL1s_eval, hL2s_eval, T.apply_symm_apply] at hspec; simpa [Pi.single_apply] using hspec
        exact Fintype.linearIndependent_iff.mp hL_li c (by simpa [Fin.sum_univ_two] using hrel) i
      have hc0 := Fintype.linearIndependent_iff.mp hLs_li ![L2s 2, -L1s 2] (by simpa [Fin.sum_univ_two] using hdep) 1
      have hc1 := Fintype.linearIndependent_iff.mp hLs_li ![L2s 0, -L1s 0] (by simpa [Fin.sum_univ_two] using hdep0) 1
      simp at hc0 hc1
      exact hL1s_ne (funext fun i => by fin_cases i <;> simp [hL1s_1, hc0, hc1])
    -- Change basis of `(Q₁, Q₂)` so `L₁' = ![0, 0, 1]` and `L₂' = ![1, 0, 0]`!
    let B1' : Quadric F 3 := (L2s 0 / (L1s 2 * L2s 0 - L1s 0 * L2s 2)) • B1s +
      (-L1s 0 / (L1s 2 * L2s 0 - L1s 0 * L2s 2)) • B2s
    let B2' : Quadric F 3 := (-L2s 2 / (L1s 2 * L2s 0 - L1s 0 * L2s 2)) • B1s +
      (L1s 2 / (L1s 2 * L2s 0 - L1s 0 * L2s 2)) • B2s
    have hS1_Q1 : ∀ v ∈ S1, v 0 * v 3 + evalQuadric B1' (projFromE0 v) = 0 := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      have hproj : T (projFromE0 (M4.symm w)) = projFromE0 w := by
        have hmw := M4.apply_symm_apply w; funext i; fin_cases i
        · exact congrFun hmw 1
        · exact congrFun hmw 2
        · exact congrFun hmw 3
      have hv0 : M4.symm w 0 = w 0 := congrFun (M4.apply_symm_apply w) 0
      have hq1 : M4.symm w 0 * (∑ j, L1s j * projFromE0 (M4.symm w) j) + evalQuadric B1s (projFromE0 (M4.symm w)) = 0 := by
        rw [hv0, hL1s_eval, evalQuadric_pullbackQuadric3 h2, hproj, ← evalQuadric4_of_vanish_e0 Q₁ (hQ1 ![1,0,0,0] hP) w]
        exact hQ1 w hw
      have hq2 : M4.symm w 0 * (∑ j, L2s j * projFromE0 (M4.symm w) j) + evalQuadric B2s (projFromE0 (M4.symm w)) = 0 := by
        rw [hv0, hL2s_eval, evalQuadric_pullbackQuadric3 h2, hproj, ← evalQuadric4_of_vanish_e0 Q₂ (hQ2 ![1,0,0,0] hP) w]
        exact hQ2 w hw
      have hlin : (L2s 0 / (L1s 2 * L2s 0 - L1s 0 * L2s 2)) * (∑ j, L1s j * projFromE0 (M4.symm w) j) +
          (-L1s 0 / (L1s 2 * L2s 0 - L1s 0 * L2s 2)) * (∑ j, L2s j * projFromE0 (M4.symm w) j) = M4.symm w 3 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
        simp only [Fin.sum_univ_three, projFromE0, hL1s_1, hL2s_1, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        ring
      have hBq : evalQuadric B1' (projFromE0 (M4.symm w)) =
          (L2s 0 / (L1s 2 * L2s 0 - L1s 0 * L2s 2)) * evalQuadric B1s (projFromE0 (M4.symm w)) +
          (-L1s 0 / (L1s 2 * L2s 0 - L1s 0 * L2s 2)) * evalQuadric B2s (projFromE0 (M4.symm w)) := by
        simp only [B1', evalQuadric, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      rw [hBq, ← hlin]
      linear_combination (L2s 0 / (L1s 2 * L2s 0 - L1s 0 * L2s 2)) * hq1 +
        (-L1s 0 / (L1s 2 * L2s 0 - L1s 0 * L2s 2)) * hq2
    have hS1_Q2 : ∀ v ∈ S1, v 0 * v 1 + evalQuadric B2' (projFromE0 v) = 0 := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      have hproj : T (projFromE0 (M4.symm w)) = projFromE0 w := by
        have hmw := M4.apply_symm_apply w; funext i; fin_cases i
        · exact congrFun hmw 1
        · exact congrFun hmw 2
        · exact congrFun hmw 3
      have hv0 : M4.symm w 0 = w 0 := congrFun (M4.apply_symm_apply w) 0
      have hq1 : M4.symm w 0 * (∑ j, L1s j * projFromE0 (M4.symm w) j) + evalQuadric B1s (projFromE0 (M4.symm w)) = 0 := by
        rw [hv0, hL1s_eval, evalQuadric_pullbackQuadric3 h2, hproj, ← evalQuadric4_of_vanish_e0 Q₁ (hQ1 ![1,0,0,0] hP) w]
        exact hQ1 w hw
      have hq2 : M4.symm w 0 * (∑ j, L2s j * projFromE0 (M4.symm w) j) + evalQuadric B2s (projFromE0 (M4.symm w)) = 0 := by
        rw [hv0, hL2s_eval, evalQuadric_pullbackQuadric3 h2, hproj, ← evalQuadric4_of_vanish_e0 Q₂ (hQ2 ![1,0,0,0] hP) w]
        exact hQ2 w hw
      have hlin : (-L2s 2 / (L1s 2 * L2s 0 - L1s 0 * L2s 2)) * (∑ j, L1s j * projFromE0 (M4.symm w) j) +
          (L1s 2 / (L1s 2 * L2s 0 - L1s 0 * L2s 2)) * (∑ j, L2s j * projFromE0 (M4.symm w) j) = M4.symm w 1 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
        simp only [Fin.sum_univ_three, projFromE0, hL1s_1, hL2s_1, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        ring
      have hBq : evalQuadric B2' (projFromE0 (M4.symm w)) =
          (-L2s 2 / (L1s 2 * L2s 0 - L1s 0 * L2s 2)) * evalQuadric B1s (projFromE0 (M4.symm w)) +
          (L1s 2 / (L1s 2 * L2s 0 - L1s 0 * L2s 2)) * evalQuadric B2s (projFromE0 (M4.symm w)) := by
        simp only [B2', evalQuadric, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      rw [hBq, ← hlin]
      linear_combination (-L2s 2 / (L1s 2 * L2s 0 - L1s 0 * L2s 2)) * hq1 +
        (L1s 2 / (L1s 2 * L2s 0 - L1s 0 * L2s 2)) * hq2
    -- `F1' = pencilCubic ![0,0,1] ![1,0,0] B1' B2'` equals `(L1s 2 * L2s 0 - L1s 0 * L2s 2)⁻¹ * (F0 ∘ T)`!
    let F1' := Cubic3.pencilCubic ![0, 0, 1] ![1, 0, 0] B1' B2'
    have hF1'_eval : ∀ v : Fin 3 → F, F1'.eval v = (L1s 2 * L2s 0 - L1s 0 * L2s 2)⁻¹ * F0.eval (T v) := by
      intro v
      rw [Cubic3.pencilCubic_eval, Cubic3.pencilCubic_eval, ← hL1s_eval, ← hL2s_eval,
          ← evalQuadric_pullbackQuadric3 h2 B₁ T, ← evalQuadric_pullbackQuadric3 h2 B₂ T]
      have hBq1 : evalQuadric B1' v =
          (L2s 0 / (L1s 2 * L2s 0 - L1s 0 * L2s 2)) * evalQuadric B1s v +
          (-L1s 0 / (L1s 2 * L2s 0 - L1s 0 * L2s 2)) * evalQuadric B2s v := by
        simp only [B1', evalQuadric, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      have hBq2 : evalQuadric B2' v =
          (-L2s 2 / (L1s 2 * L2s 0 - L1s 0 * L2s 2)) * evalQuadric B1s v +
          (L1s 2 / (L1s 2 * L2s 0 - L1s 0 * L2s 2)) * evalQuadric B2s v := by
        simp only [B2', evalQuadric, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      rw [hBq1, hBq2]; simp [Fin.sum_univ_three, hL1s_1, hL2s_1]; field_simp [hdet]; ring
    -- Smoothness of `F1'` over `K` follows from smoothness of `F0` over `K`!
    have hF1'_smooth : ∀ u : Fin 3 → K, ¬ (F1'.map f).IsSingularAt u := by
      intro u hu
      have hF1'_K : ∀ v : Fin 3 → K, (F1'.map f).eval v =
          f (L1s 2 * L2s 0 - L1s 0 * L2s 2)⁻¹ * (F0.map f).eval (extendEquiv3 T v) := by
        intro v
        have h1 := pencilCubic_pullback_eval_alg h2 (L₁ := L₁) (L₂ := L₂) (B₁ := B₁) (B₂ := B₂) T v
        change ((Cubic3.pencilCubic L1s L2s B1s B2s).map f).eval v = _ at h1
        rw [← h1]
        have hmap_pc : ∀ (A₁ A₂ : Fin 3 → F) (D₁ D₂ : Quadric F 3),
            ((Cubic3.pencilCubic A₁ A₂ D₁ D₂).map f).eval v =
              (∑ i, f (A₁ i) * v i) * evalQuadric (fun p => f (D₂ p)) v -
              (∑ i, f (A₂ i) * v i) * evalQuadric (fun p => f (D₁ p)) v := fun A₁ A₂ D₁ D₂ => by
          have h := Cubic3.pencilCubic_eval (fun i => f (A₁ i)) (fun i => f (A₂ i))
            (fun p => f (D₁ p)) (fun p => f (D₂ p)) v
          convert h using 1; simp only [Cubic3.pencilCubic, Cubic3.map, Cubic3.eval, map_sub, map_add, map_mul]
        rw [hmap_pc, hmap_pc]
        have hBq1 : evalQuadric (fun p => f (B1' p)) v =
            f (L2s 0 / (L1s 2 * L2s 0 - L1s 0 * L2s 2)) * evalQuadric (fun p => f (B1s p)) v +
            f (-L1s 0 / (L1s 2 * L2s 0 - L1s 0 * L2s 2)) * evalQuadric (fun p => f (B2s p)) v := by
          simp only [B1', evalQuadric, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
            add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
        have hBq2 : evalQuadric (fun p => f (B2' p)) v =
            f (-L2s 2 / (L1s 2 * L2s 0 - L1s 0 * L2s 2)) * evalQuadric (fun p => f (B1s p)) v +
            f (L1s 2 / (L1s 2 * L2s 0 - L1s 0 * L2s 2)) * evalQuadric (fun p => f (B2s p)) v := by
          simp only [B2', evalQuadric, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
            add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
        rw [hBq1, hBq2]
        have hfdet : f (L1s 2) * f (L2s 0) - f (L1s 0) * f (L2s 2) ≠ 0 := by
          have : f (L1s 2 * L2s 0 - L1s 0 * L2s 2) ≠ 0 := fun h => hdet (f.injective (by simpa using h))
          simpa [map_sub, map_mul] using this
        have hL1_1K : f (L1s 1) = 0 := by rw [hL1s_1, map_zero]
        have hL2_1K : f (L2s 1) = 0 := by rw [hL2s_1, map_zero]
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, map_zero, map_one, map_inv₀, map_div₀, map_neg,
          map_sub, map_mul, hL1_1K, hL2_1K, zero_mul, one_mul, zero_add, add_zero]
        field_simp [hfdet]; ring
      let TK := extendEquiv3 T
      have hTKu_ne : TK u ≠ 0 := fun h => hu.1 (TK.injective (by simpa using h))
      have hinv_ne : f (L1s 2 * L2s 0 - L1s 0 * L2s 2)⁻¹ ≠ 0 :=
        fun h => inv_ne_zero hdet (f.injective (by simpa using h))
      have hev0 : (F0.map f).eval (TK u) = 0 := by
        have h := hF1'_K u; rw [hu.2.1] at h; exact (mul_eq_zero.mp h.symm).resolve_left hinv_ne
      have hd_lin : ∀ w : Fin 3 → K,
          w 0 * (F0.map f).d0 (TK u) + w 1 * (F0.map f).d1 (TK u) + w 2 * (F0.map f).d2 (TK u) = 0 := by
        intro w
        let v := TK.symm w
        have hA := hF1'_K ((1 : K) • u + (1 : K) • v)
        have hB := hF1'_K ((1 : K) • u + (-1 : K) • v)
        rw [map_add, map_smul, map_smul, TK.apply_symm_apply] at hA hB
        rw [Cubic3.eval_linear_comb, Cubic3.eval_linear_comb] at hA hB
        rw [hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2, hev0] at hA hB
        have hv_eq := hF1'_K v; rw [TK.apply_symm_apply] at hv_eq
        have h2mul : 2 * f (L1s 2 * L2s 0 - L1s 0 * L2s 2)⁻¹ *
            (w 0 * (F0.map f).d0 (TK u) + w 1 * (F0.map f).d1 (TK u) + w 2 * (F0.map f).d2 (TK u)) = 0 := by
          linear_combination hB - hA + 2 * hv_eq
        exact (mul_eq_zero.mp h2mul).resolve_left (mul_ne_zero h2K hinv_ne)
      exact hF_smooth (TK u) ⟨hTKu_ne, hev0, by simpa using hd_lin ![1, 0, 0],
        by simpa using hd_lin ![0, 1, 0], by simpa using hd_lin ![0, 0, 1]⟩
    -- Check the flex coefficients of `F1'` from `F1'(x, y, 0) = det⁻¹ * β * x^3` and `F1'(0, 1, 1) = det⁻¹ * ...`
    have hF1'_z0 : ∀ x y : F, F1'.eval ![x, y, 0] = (L1s 2 * L2s 0 - L1s 0 * L2s 2)⁻¹ * (β * x ^ 3) := by
      intro x y
      rw [hF1'_eval]
      have hTxy : T ![x, y, 0] = y • R₀ + x • u₀ := by change Tlin ![x, y, 0] = _; simp [Tlin]; abel
      rw [hTxy, hF0_tang, hα]; ring
    have hc300 : F1'.c300 ≠ 0 := by
      have h := hF1'_z0 1 0; simp [Cubic3.eval] at h
      rw [h]; exact mul_ne_zero (inv_ne_zero hdet) hβ
    have hc030 : F1'.c030 = 0 := by have h := hF1'_z0 0 1; simpa [Cubic3.eval] using h
    have hc210 : F1'.c210 = 0 := by
      have h1 := hF1'_z0 1 1; have h2' := hF1'_z0 1 (-1)
      simp [Cubic3.eval, hc030] at h1 h2'
      have : 2 * F1'.c210 = 0 := by linear_combination h1 - h2'
      exact (mul_eq_zero.mp this).resolve_left h2
    have hc120 : F1'.c120 = 0 := by
      have h1 := hF1'_z0 1 1; have h0 := hF1'_z0 1 0
      simp [Cubic3.eval, hc030, hc210] at h1 h0
      linear_combination h1 - h0
    have hc021 : F1'.c021 ≠ 0 := by
      -- If `F1'.c021 = 0`, then `F1'` is singular at `![0, 1, 0]`, contradicting `hF1'_smooth`!
      intro h0
      apply hF1'_smooth ![0, 1, 0]
      refine ⟨fun h => by have := congrFun h 1; simp at this, ?_, ?_, ?_, ?_⟩
      · simp [Cubic3.eval, Cubic3.map, hc030]
      · simp [Cubic3.d0, Cubic3.map, hc120]
      · simp [Cubic3.d1, Cubic3.map, hc030]
      · simp [Cubic3.d2, Cubic3.map, h0]
    exact elim_case4A_flex hodd hq hHR3 hHasse harc1 hP1 (hS1_card ▸ hS) B1' B2' hS1_Q1 hS1_Q2
      hF1'_smooth hc300 hc021 hc210 hc120 hc030
  · -- **SUBCASE 4B: `α ≠ 0` (non-flex!)**
    -- `T₀ = -β • R₀ + α • u₀ ∈ E(F) \ {R₀}` lies on `ℓ₀`
    let T₀ : Fin 3 → F := (-β) • R₀ + α • u₀
    have hT0_F : F0.eval T₀ = 0 := by rw [hF0_tang]; ring
    have hT0_g : ∑ j : Fin 3, gR0 j * T₀ j = 0 := by
      have : ∑ j : Fin 3, gR0 j * T₀ j = (-β) * (∑ j, gR0 j * R₀ j) + α * (∑ j, gR0 j * u₀ j) := by
        simp only [T₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [this, hgR0_R0, hgu0]; ring
    -- `T : F³ ≃ₗ F³` mapping `e₀ ↦ w₀`, `e₁ ↦ T₀`, `e₂ ↦ R₀`
    let Tlin : (Fin 3 → F) →ₗ[F] (Fin 3 → F) :=
      { toFun := fun v => v 0 • w₀ + v 1 • T₀ + v 2 • R₀
        map_add' := fun x y => by funext i; simp; ring
        map_smul' := fun c x => by funext i; simp; ring }
    have hTinj : Function.Injective Tlin := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have hgv : ∑ j : Fin 3, gR0 j * (Tlin v) j = 0 := by rw [hv]; simp
      have hv0 : v 0 = 0 := by
        have : ∑ j : Fin 3, gR0 j * (Tlin v) j =
            v 0 * (∑ j, gR0 j * w₀ j) + v 1 * (∑ j, gR0 j * T₀ j) + v 2 * (∑ j, gR0 j * R₀ j) := by
          simp only [Tlin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [this, hgw0, hT0_g, hgR0_R0] at hgv; linear_combination hgv
      have h12 : (v 2 - β * v 1) • R₀ + (α * v 1) • u₀ = 0 := by
        have := hv; simp only [Tlin, LinearMap.coe_mk, AddHom.coe_mk, hv0, zero_smul, zero_add] at this
        funext i; have hi := congrFun this i; simp [T₀] at hi ⊢; linear_combination hi
      have hc0 := Fintype.linearIndependent_iff.mp hRu_li ![v 2 - β * v 1, α * v 1]
        (by simpa [Fin.sum_univ_two] using h12) 0
      have hc1 := Fintype.linearIndependent_iff.mp hRu_li ![v 2 - β * v 1, α * v 1]
        (by simpa [Fin.sum_univ_two] using h12) 1
      simp at hc0 hc1
      have hv1 : v 1 = 0 := hc1.resolve_left hα
      have hv2 : v 2 = 0 := by rw [hv1, mul_zero, sub_zero] at hc0; exact hc0
      funext i; fin_cases i <;> assumption
    let T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) :=
      LinearEquiv.ofBijective Tlin ⟨hTinj, LinearMap.surjective_of_injective hTinj⟩
    let M4 := liftEquiv3to4 T
    let S1 := S.image M4.symm
    have hP1 : (![1, 0, 0, 0] : Fin 4 → F) ∈ S1 := by
      refine Finset.mem_image.mpr ⟨![1, 0, 0, 0], hP, ?_⟩
      apply M4.injective; rw [M4.apply_symm_apply]
      have h0 : projFromE0 (![1, 0, 0, 0] : Fin 4 → F) = 0 := by funext i; fin_cases i <;> rfl
      funext i; fin_cases i <;> simp [M4, liftEquiv3to4, h0]
    have harc1 : IsArc F S1 := harc.map_linearEquiv M4.symm
    have hS1_card : S1.card = S.card := Finset.card_image_of_injective S M4.symm.injective
    let L1s : Fin 3 → F := fun j => ∑ i, L₁ i * T (Pi.single j 1) i
    let L2s : Fin 3 → F := fun j => ∑ i, L₂ i * T (Pi.single j 1) i
    let B1s := pullbackQuadric3 B₁ T
    let B2s := pullbackQuadric3 B₂ T
    have hL1s_eval : ∀ u, ∑ j, L1s j * u j = ∑ i, L₁ i * T u i := fun u => by
      have hu : u = ∑ j : Fin 3, u j • Pi.single j (1 : F) := by funext k; simp [Pi.single_apply]
      conv_rhs => rw [hu, map_sum]
      simp only [L1s, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have hL2s_eval : ∀ u, ∑ j, L2s j * u j = ∑ i, L₂ i * T u i := fun u => by
      have hu : u = ∑ j : Fin 3, u j • Pi.single j (1 : F) := by funext k; simp [Pi.single_apply]
      conv_rhs => rw [hu, map_sum]
      simp only [L2s, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have hL1s_2 : L1s 2 = 0 := by
      have h := hL1s_eval ![0, 0, 1]
      conv_lhs at h => simp only [Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, mul_one, zero_add, add_zero]
      have hT2 : T ![0, 0, 1] = R₀ := by change Tlin ![0, 0, 1] = R₀; simp [Tlin]
      rw [h, hT2]; exact hR0_L1
    have hL2s_2 : L2s 2 = 0 := by
      have h := hL2s_eval ![0, 0, 1]
      conv_lhs at h => simp only [Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, mul_one, zero_add, add_zero]
      have hT2 : T ![0, 0, 1] = R₀ := by change Tlin ![0, 0, 1] = R₀; simp [Tlin]
      rw [h, hT2]; exact hR0_L2
    have hdet : L1s 0 * L2s 1 - L1s 1 * L2s 0 ≠ 0 := by
      intro h0
      have hL1s_ne : L1s ≠ 0 := by
        intro hz
        have h1 : L₁ = 0 := funext fun k => by
          have := hL1s_eval (T.symm (Pi.single k 1))
          rw [T.apply_symm_apply] at this; simp [hz, Pi.single_apply] at this; exact this.symm
        have := Fintype.linearIndependent_iff.mp hL_li ![1, 0] (by simp [Fin.sum_univ_two]; exact h1) 0
        simp at this
      have hLs_li : LinearIndependent F ![L1s, L2s] := by
        rw [Fintype.linearIndependent_iff]; intro c hc i
        have hrel : c 0 • L₁ + c 1 • L₂ = 0 := funext fun k => by
          have hall : ∀ u : Fin 3 → F, c 0 * (∑ j, L1s j * u j) + c 1 * (∑ j, L2s j * u j) = 0 := fun u => by
            have hsum : c 0 * (∑ j, L1s j * u j) + c 1 * (∑ j, L2s j * u j) =
                ∑ j : Fin 3, (c 0 * L1s j + c 1 * L2s j) * u j := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [hsum]; refine Finset.sum_eq_zero fun j _ => ?_
            have hj := congrFun hc j; simp [Fin.sum_univ_two] at hj; rw [hj, zero_mul]
          have hspec := hall (T.symm (Pi.single k 1))
          rw [hL1s_eval, hL2s_eval, T.apply_symm_apply] at hspec; simpa [Pi.single_apply] using hspec
        exact Fintype.linearIndependent_iff.mp hL_li c (by simpa [Fin.sum_univ_two] using hrel) i
      have hdep0 : L2s 1 • L1s + (-L1s 1) • L2s = 0 := by
        funext i; fin_cases i
        · simp; linear_combination h0
        · simp; ring
        · simp [hL1s_2, hL2s_2]
      have hdep1 : L2s 0 • L1s + (-L1s 0) • L2s = 0 := by
        funext i; fin_cases i
        · simp; ring
        · simp; linear_combination -h0
        · simp [hL1s_2, hL2s_2]
      have hc0 := Fintype.linearIndependent_iff.mp hLs_li ![L2s 1, -L1s 1] (by simpa [Fin.sum_univ_two] using hdep0) 1
      have hc1 := Fintype.linearIndependent_iff.mp hLs_li ![L2s 0, -L1s 0] (by simpa [Fin.sum_univ_two] using hdep1) 1
      simp at hc0 hc1
      exact hL1s_ne (funext fun i => by fin_cases i <;> simp [hL1s_2, hc0, hc1])
    -- Change basis of `(Q₁, Q₂)` so `L₁' = ![1, 0, 0]`, `L₂' = ![0, 1, 0]`, and also scale `B1', B2'` by `b⁻¹`
    -- so that `F1'.c021 = 1`! Note `F0(T(0, x₂, x₃)) = F0(x₂ T₀ + x₃ R₀) = (α x₂)^2 * (α x₃) = α^3 x₂^2 x₃`!
    let b : F := α ^ 3 / (L1s 0 * L2s 1 - L1s 1 * L2s 0)
    have hb_ne : b ≠ 0 := div_ne_zero (pow_ne_zero 3 hα) hdet
    let B1' : Quadric F 3 := (b⁻¹ * L2s 1 / (L1s 0 * L2s 1 - L1s 1 * L2s 0)) • B1s +
      (b⁻¹ * (-L1s 1) / (L1s 0 * L2s 1 - L1s 1 * L2s 0)) • B2s
    let B2' : Quadric F 3 := (b⁻¹ * (-L2s 0) / (L1s 0 * L2s 1 - L1s 1 * L2s 0)) • B1s +
      (b⁻¹ * L1s 0 / (L1s 0 * L2s 1 - L1s 1 * L2s 0)) • B2s
    -- Scale the `0`-th coordinate of `S1` by `b` (`M_b : v ↦ ![b * v 0, v 1, v 2, v 3]`) so that
    -- `v' 0 * v' 1 + evalQuadric B1' = 0` and `v' 0 * v' 2 + evalQuadric B2' = 0`!
    let MbLin : (Fin 4 → F) →ₗ[F] (Fin 4 → F) :=
      { toFun := fun v => ![b * v 0, v 1, v 2, v 3]
        map_add' := fun x y => by funext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r x => by funext i; fin_cases i <;> simp <;> ring }
    have hMbinj : Function.Injective MbLin := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have h0 := congrFun hv 0; have h1 := congrFun hv 1; have h2' := congrFun hv 2; have h3 := congrFun hv 3
      simp [MbLin] at h0 h1 h2' h3
      have hv0 : v 0 = 0 := h0.resolve_left hb_ne
      funext i; fin_cases i <;> assumption
    let Mb : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F) :=
      LinearEquiv.ofBijective MbLin ⟨hMbinj, LinearMap.surjective_of_injective hMbinj⟩
    -- Actually, `b⁻¹ * v 0 * v 1 + B1' = 0` ↔ `(b⁻¹ * v 0) * v 1 + B1' = 0`, so use `Mb.symm` on `S1`!
    -- Wait: `Mb.symm ![1, 0, 0, 0] = ![b⁻¹, 0, 0, 0]`, not `![1, 0, 0, 0]`, so use `S2` = `S1.image Mb.symm` with `![1,0,0,0]` rescaled?
    -- EVEN SIMPLER: scale `(x₁, x₂, x₃)`? No, `v 0 * v 1 + B1' = 0` for `v = ![b⁻¹ * w 0, w 1, w 2, w 3]` means
    -- `v ∈ S2` where `S2 = insert ![1, 0, 0, 0] ((S1.erase ![1, 0, 0, 0]).image Mb.symm)`!
    -- Even better: `Mb.symm ![1,0,0,0] = b⁻¹ • ![1,0,0,0]`, and `![1,0,0,0]` ALREADY satisfies `v 0 * v 1 + B1'(0) = 0`!
    -- Let `Mb_inv` send `v ↦ ![b⁻¹ * v 0, v 1, v 2, v 3]`; then on `S1` with `![1, 0, 0, 0]` replaced by `b • Mb_inv ![1,0,0,0] = ![1,0,0,0]`,
    -- `S2` is an arc of the exact same size with `![1,0,0,0] ∈ S2`!
    -- Even cleaner: just scale `M_all` at the end! Note `Mb.symm` scales `v 0` by `b⁻¹`, so `v = Mb.symm w` satisfies:
    have hS1_Q1 : ∀ w ∈ S1, (b⁻¹ * w 0) * w 1 + evalQuadric B1' (projFromE0 w) = 0 := by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      have hproj : T (projFromE0 (M4.symm v)) = projFromE0 v := by
        have hmw := M4.apply_symm_apply v; funext i; fin_cases i
        · exact congrFun hmw 1
        · exact congrFun hmw 2
        · exact congrFun hmw 3
      have hv0 : M4.symm v 0 = v 0 := congrFun (M4.apply_symm_apply v) 0
      have hq1 : M4.symm v 0 * (∑ j, L1s j * projFromE0 (M4.symm v) j) + evalQuadric B1s (projFromE0 (M4.symm v)) = 0 := by
        rw [hv0, hL1s_eval, evalQuadric_pullbackQuadric3 h2, hproj, ← evalQuadric4_of_vanish_e0 Q₁ (hQ1 ![1,0,0,0] hP) v]
        exact hQ1 v hv
      have hq2 : M4.symm v 0 * (∑ j, L2s j * projFromE0 (M4.symm v) j) + evalQuadric B2s (projFromE0 (M4.symm v)) = 0 := by
        rw [hv0, hL2s_eval, evalQuadric_pullbackQuadric3 h2, hproj, ← evalQuadric4_of_vanish_e0 Q₂ (hQ2 ![1,0,0,0] hP) v]
        exact hQ2 v hv
      have hlin : (b⁻¹ * L2s 1 / (L1s 0 * L2s 1 - L1s 1 * L2s 0)) * (∑ j, L1s j * projFromE0 (M4.symm v) j) +
          (b⁻¹ * (-L1s 1) / (L1s 0 * L2s 1 - L1s 1 * L2s 0)) * (∑ j, L2s j * projFromE0 (M4.symm v) j) =
          b⁻¹ * M4.symm v 1 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
        simp only [Fin.sum_univ_three, projFromE0, hL1s_2, hL2s_2, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        ring
      have hBq : evalQuadric B1' (projFromE0 (M4.symm v)) =
          (b⁻¹ * L2s 1 / (L1s 0 * L2s 1 - L1s 1 * L2s 0)) * evalQuadric B1s (projFromE0 (M4.symm v)) +
          (b⁻¹ * (-L1s 1) / (L1s 0 * L2s 1 - L1s 1 * L2s 0)) * evalQuadric B2s (projFromE0 (M4.symm v)) := by
        simp only [B1', evalQuadric, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      rw [hBq]
      have hmul : (b⁻¹ * M4.symm v 0) * M4.symm v 1 = M4.symm v 0 * (b⁻¹ * M4.symm v 1) := by ring
      rw [hmul, ← hlin]
      linear_combination (b⁻¹ * L2s 1 / (L1s 0 * L2s 1 - L1s 1 * L2s 0)) * hq1 +
        (b⁻¹ * (-L1s 1) / (L1s 0 * L2s 1 - L1s 1 * L2s 0)) * hq2
    have hS1_Q2 : ∀ w ∈ S1, (b⁻¹ * w 0) * w 2 + evalQuadric B2' (projFromE0 w) = 0 := by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      have hproj : T (projFromE0 (M4.symm v)) = projFromE0 v := by
        have hmw := M4.apply_symm_apply v; funext i; fin_cases i
        · exact congrFun hmw 1
        · exact congrFun hmw 2
        · exact congrFun hmw 3
      have hv0 : M4.symm v 0 = v 0 := congrFun (M4.apply_symm_apply v) 0
      have hq1 : M4.symm v 0 * (∑ j, L1s j * projFromE0 (M4.symm v) j) + evalQuadric B1s (projFromE0 (M4.symm v)) = 0 := by
        rw [hv0, hL1s_eval, evalQuadric_pullbackQuadric3 h2, hproj, ← evalQuadric4_of_vanish_e0 Q₁ (hQ1 ![1,0,0,0] hP) v]
        exact hQ1 v hv
      have hq2 : M4.symm v 0 * (∑ j, L2s j * projFromE0 (M4.symm v) j) + evalQuadric B2s (projFromE0 (M4.symm v)) = 0 := by
        rw [hv0, hL2s_eval, evalQuadric_pullbackQuadric3 h2, hproj, ← evalQuadric4_of_vanish_e0 Q₂ (hQ2 ![1,0,0,0] hP) v]
        exact hQ2 v hv
      have hlin : (b⁻¹ * (-L2s 0) / (L1s 0 * L2s 1 - L1s 1 * L2s 0)) * (∑ j, L1s j * projFromE0 (M4.symm v) j) +
          (b⁻¹ * L1s 0 / (L1s 0 * L2s 1 - L1s 1 * L2s 0)) * (∑ j, L2s j * projFromE0 (M4.symm v) j) =
          b⁻¹ * M4.symm v 2 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
        simp only [Fin.sum_univ_three, projFromE0, hL1s_2, hL2s_2, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        ring
      have hBq : evalQuadric B2' (projFromE0 (M4.symm v)) =
          (b⁻¹ * (-L2s 0) / (L1s 0 * L2s 1 - L1s 1 * L2s 0)) * evalQuadric B1s (projFromE0 (M4.symm v)) +
          (b⁻¹ * L1s 0 / (L1s 0 * L2s 1 - L1s 1 * L2s 0)) * evalQuadric B2s (projFromE0 (M4.symm v)) := by
        simp only [B2', evalQuadric, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      rw [hBq]
      have hmul : (b⁻¹ * M4.symm v 0) * M4.symm v 2 = M4.symm v 0 * (b⁻¹ * M4.symm v 2) := by ring
      rw [hmul, ← hlin]
      linear_combination (b⁻¹ * (-L2s 0) / (L1s 0 * L2s 1 - L1s 1 * L2s 0)) * hq1 +
        (b⁻¹ * L1s 0 / (L1s 0 * L2s 1 - L1s 1 * L2s 0)) * hq2
    -- Build `S2 = insert ![1,0,0,0] ((S1.erase ![1,0,0,0]).image Mb.symm)` (or just `S1.image (fun w => if w = ![1,0,0,0] then w else Mb.symm w)`)
    let scaleFun : (Fin 4 → F) → F := fun w => if w = ![1, 0, 0, 0] then b else 1
    have hsc_ne : ∀ w ∈ S1.image Mb.symm, (if w = Mb.symm ![1, 0, 0, 0] then b else 1) ≠ 0 := by
      intro w _; split_ifs <;> [exact hb_ne; exact one_ne_zero]
    let S2 := (S1.image Mb.symm).image (fun w => (if w = Mb.symm ![1, 0, 0, 0] then b else 1) • w)
    have harc_mb : IsArc F (S1.image Mb.symm) := harc1.map_linearEquiv Mb.symm
    obtain ⟨hS2_inj, harc2⟩ := IsArc.rescale (by decide : 2 ≤ 4) harc_mb _ hsc_ne
    have hS2_card : S2.card = S.card := by
      dsimp only [S2]
      rw [Finset.card_image_of_injOn hS2_inj, Finset.card_image_of_injective _ Mb.symm.injective, hS1_card]
    have hMb_e0 : b • Mb.symm ![1, 0, 0, 0] = ![1, 0, 0, 0] := by
      apply Mb.injective; rw [map_smul, Mb.apply_symm_apply]
      change b • ![1, 0, 0, 0] = MbLin ![1, 0, 0, 0]
      funext i; fin_cases i <;> simp [MbLin]
    have hP2 : (![1, 0, 0, 0] : Fin 4 → F) ∈ S2 := by
      refine Finset.mem_image.mpr ⟨Mb.symm ![1, 0, 0, 0], Finset.mem_image_of_mem _ hP1, ?_⟩
      simp [hMb_e0]
    have hS2_Q1 : ∀ v ∈ S2, v 0 * v 1 + evalQuadric B1' (projFromE0 v) = 0 := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      by_cases huP : u = ![1, 0, 0, 0]
      · subst huP; simp only [ite_true, hMb_e0]; simp only [projFromE0, evalQuadric,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add]
        refine Finset.sum_eq_zero fun i _ => ?_
        rcases i with ⟨⟨r, s⟩, _⟩; fin_cases r <;> fin_cases s <;> simp
      · have hne : Mb.symm u ≠ Mb.symm ![1, 0, 0, 0] := fun h => huP (Mb.symm.injective h)
        simp only [hne, ↓reduceIte, one_smul]
        have hMb_u : Mb.symm u = ![b⁻¹ * u 0, u 1, u 2, u 3] := by
          apply Mb.injective; rw [Mb.apply_symm_apply]
          change u = MbLin ![b⁻¹ * u 0, u 1, u 2, u 3]
          funext i; fin_cases i <;> simp [MbLin, hb_ne]
        have hproj : projFromE0 (Mb.symm u) = projFromE0 u := by
          rw [hMb_u]; funext i; fin_cases i <;> rfl
        have hu0 : Mb.symm u 0 = b⁻¹ * u 0 := by rw [hMb_u]; rfl
        have hu1 : Mb.symm u 1 = u 1 := by rw [hMb_u]; rfl
        rw [hu0, hu1, hproj]; exact hS1_Q1 u hu
    have hS2_Q2 : ∀ v ∈ S2, v 0 * v 2 + evalQuadric B2' (projFromE0 v) = 0 := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      by_cases huP : u = ![1, 0, 0, 0]
      · subst huP; simp only [ite_true, hMb_e0]; simp only [projFromE0, evalQuadric,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add]
        refine Finset.sum_eq_zero fun i _ => ?_
        rcases i with ⟨⟨r, s⟩, _⟩; fin_cases r <;> fin_cases s <;> simp
      · have hne : Mb.symm u ≠ Mb.symm ![1, 0, 0, 0] := fun h => huP (Mb.symm.injective h)
        simp only [hne, ↓reduceIte, one_smul]
        have hMb_u : Mb.symm u = ![b⁻¹ * u 0, u 1, u 2, u 3] := by
          apply Mb.injective; rw [Mb.apply_symm_apply]
          change u = MbLin ![b⁻¹ * u 0, u 1, u 2, u 3]
          funext i; fin_cases i <;> simp [MbLin, hb_ne]
        have hproj : projFromE0 (Mb.symm u) = projFromE0 u := by
          rw [hMb_u]; funext i; fin_cases i <;> rfl
        have hu0 : Mb.symm u 0 = b⁻¹ * u 0 := by rw [hMb_u]; rfl
        have hu2 : Mb.symm u 2 = u 2 := by rw [hMb_u]; rfl
        rw [hu0, hu2, hproj]; exact hS1_Q2 u hu
    -- Verify `F1' = pencilCubic ![1, 0, 0] ![0, 1, 0] B1' B2'` equals `(b * det)⁻¹ * (F0 ∘ T)` = `α⁻³ * (F0 ∘ T)`!
    let F1' := Cubic3.pencilCubic ![1, 0, 0] ![0, 1, 0] B1' B2'
    have hF1'_eval : ∀ v : Fin 3 → F, F1'.eval v = (α ^ 3)⁻¹ * F0.eval (T v) := by
      intro v
      rw [Cubic3.pencilCubic_eval, Cubic3.pencilCubic_eval, ← hL1s_eval, ← hL2s_eval,
          ← evalQuadric_pullbackQuadric3 h2 B₁ T, ← evalQuadric_pullbackQuadric3 h2 B₂ T]
      have hBq1 : evalQuadric B1' v =
          (b⁻¹ * L2s 1 / (L1s 0 * L2s 1 - L1s 1 * L2s 0)) * evalQuadric B1s v +
          (b⁻¹ * (-L1s 1) / (L1s 0 * L2s 1 - L1s 1 * L2s 0)) * evalQuadric B2s v := by
        simp only [B1', evalQuadric, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      have hBq2 : evalQuadric B2' v =
          (b⁻¹ * (-L2s 0) / (L1s 0 * L2s 1 - L1s 1 * L2s 0)) * evalQuadric B1s v +
          (b⁻¹ * L1s 0 / (L1s 0 * L2s 1 - L1s 1 * L2s 0)) * evalQuadric B2s v := by
        simp only [B2', evalQuadric, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      rw [hBq1, hBq2]; dsimp only [b]; simp [Fin.sum_univ_three, hL1s_2, hL2s_2]
      field_simp [hdet, hα]; ring
    have hF1'_smooth : ∀ u : Fin 3 → K, ¬ (F1'.map f).IsSingularAt u := by
      intro u hu
      have hF1'_K : ∀ v : Fin 3 → K, (F1'.map f).eval v =
          f (α ^ 3)⁻¹ * (F0.map f).eval (extendEquiv3 T v) := by
        intro v
        have h1 := pencilCubic_pullback_eval_alg h2 (L₁ := L₁) (L₂ := L₂) (B₁ := B₁) (B₂ := B₂) T v
        change ((Cubic3.pencilCubic L1s L2s B1s B2s).map f).eval v = _ at h1
        rw [← h1]
        have hmap_pc : ∀ (A₁ A₂ : Fin 3 → F) (D₁ D₂ : Quadric F 3),
            ((Cubic3.pencilCubic A₁ A₂ D₁ D₂).map f).eval v =
              (∑ i, f (A₁ i) * v i) * evalQuadric (fun p => f (D₂ p)) v -
              (∑ i, f (A₂ i) * v i) * evalQuadric (fun p => f (D₁ p)) v := fun A₁ A₂ D₁ D₂ => by
          have h := Cubic3.pencilCubic_eval (fun i => f (A₁ i)) (fun i => f (A₂ i))
            (fun p => f (D₁ p)) (fun p => f (D₂ p)) v
          convert h using 1; simp only [Cubic3.pencilCubic, Cubic3.map, Cubic3.eval, map_sub, map_add, map_mul]
        rw [hmap_pc, hmap_pc]
        have hBq1 : evalQuadric (fun p => f (B1' p)) v =
            f (b⁻¹ * L2s 1 / (L1s 0 * L2s 1 - L1s 1 * L2s 0)) * evalQuadric (fun p => f (B1s p)) v +
            f (b⁻¹ * (-L1s 1) / (L1s 0 * L2s 1 - L1s 1 * L2s 0)) * evalQuadric (fun p => f (B2s p)) v := by
          simp only [B1', evalQuadric, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
            add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
        have hBq2 : evalQuadric (fun p => f (B2' p)) v =
            f (b⁻¹ * (-L2s 0) / (L1s 0 * L2s 1 - L1s 1 * L2s 0)) * evalQuadric (fun p => f (B1s p)) v +
            f (b⁻¹ * L1s 0 / (L1s 0 * L2s 1 - L1s 1 * L2s 0)) * evalQuadric (fun p => f (B2s p)) v := by
          simp only [B2', evalQuadric, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
            add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
        rw [hBq1, hBq2]
        have hfdet : f (L1s 0) * f (L2s 1) - f (L1s 1) * f (L2s 0) ≠ 0 := by
          have : f (L1s 0 * L2s 1 - L1s 1 * L2s 0) ≠ 0 := fun h => hdet (f.injective (by simpa using h))
          simpa [map_sub, map_mul] using this
        have hfα : f α ≠ 0 := fun h => hα (f.injective (by simpa using h))
        have hL1_2K : f (L1s 2) = 0 := by rw [hL1s_2, map_zero]
        have hL2_2K : f (L2s 2) = 0 := by rw [hL2s_2, map_zero]
        dsimp only [b]
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, map_zero, map_one, map_inv₀, map_div₀, map_neg,
          map_sub, map_mul, map_pow, hL1_2K, hL2_2K, zero_mul, one_mul, zero_add, add_zero]
        field_simp [hfdet, hfα]; ring
      let TK := extendEquiv3 T
      have hTKu_ne : TK u ≠ 0 := fun h => hu.1 (TK.injective (by simpa using h))
      have hinv_ne : f (α ^ 3)⁻¹ ≠ 0 := fun h => inv_ne_zero (pow_ne_zero 3 hα) (f.injective (by simpa using h))
      have hev0 : (F0.map f).eval (TK u) = 0 := by
        have h := hF1'_K u; rw [hu.2.1] at h; exact (mul_eq_zero.mp h.symm).resolve_left hinv_ne
      have hd_lin : ∀ w : Fin 3 → K,
          w 0 * (F0.map f).d0 (TK u) + w 1 * (F0.map f).d1 (TK u) + w 2 * (F0.map f).d2 (TK u) = 0 := by
        intro w
        let v := TK.symm w
        have hA := hF1'_K ((1 : K) • u + (1 : K) • v)
        have hB := hF1'_K ((1 : K) • u + (-1 : K) • v)
        rw [map_add, map_smul, map_smul, TK.apply_symm_apply] at hA hB
        rw [Cubic3.eval_linear_comb, Cubic3.eval_linear_comb] at hA hB
        rw [hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2, hev0] at hA hB
        have hv_eq := hF1'_K v; rw [TK.apply_symm_apply] at hv_eq
        have h2mul : 2 * f (α ^ 3)⁻¹ *
            (w 0 * (F0.map f).d0 (TK u) + w 1 * (F0.map f).d1 (TK u) + w 2 * (F0.map f).d2 (TK u)) = 0 := by
          linear_combination hB - hA + 2 * hv_eq
        exact (mul_eq_zero.mp h2mul).resolve_left (mul_ne_zero h2K hinv_ne)
      exact hF_smooth (TK u) ⟨hTKu_ne, hev0, by simpa using hd_lin ![1, 0, 0],
        by simpa using hd_lin ![0, 1, 0], by simpa using hd_lin ![0, 0, 1]⟩
    -- Check the non-flex coefficients of `F1'`: `F1'(0, x₂, x₃) = x₂² x₃` and `c102 ≠ 0`!
    have hF1'_x0 : ∀ x₂ x₃ : F, F1'.eval ![0, x₂, x₃] = x₂ ^ 2 * x₃ := by
      intro x₂ x₃
      rw [hF1'_eval]
      have hTx : T ![0, x₂, x₃] = (x₃ - β * x₂) • R₀ + (α * x₂) • u₀ := by
        change Tlin ![0, x₂, x₃] = _; funext i; simp [Tlin, T₀]; ring
      rw [hTx, hF0_tang]; field_simp [hα]; ring
    have hc030 : F1'.c030 = 0 := by have h := hF1'_x0 1 0; simpa [Cubic3.eval] using h
    have hc003 : F1'.c003 = 0 := by have h := hF1'_x0 0 1; simpa [Cubic3.eval] using h
    have hc021 : F1'.c021 = 1 := by
      have h1 := hF1'_x0 1 1; have h2' := hF1'_x0 1 (-1)
      simp [Cubic3.eval, hc030, hc003] at h1 h2'
      have : 2 * F1'.c021 = 2 := by linear_combination h1 - h2'
      have : 2 * (F1'.c021 - 1) = 0 := by linear_combination this
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)
    have hc012 : F1'.c012 = 0 := by
      have h1 := hF1'_x0 1 1; simp [Cubic3.eval, hc030, hc003, hc021] at h1; linear_combination h1
    have hc102 : F1'.c102 ≠ 0 := by
      intro h0
      apply hF1'_smooth ![0, 0, 1]
      refine ⟨fun h => by have := congrFun h 2; simp at this, ?_, ?_, ?_, ?_⟩
      · simp [Cubic3.eval, Cubic3.map, hc003]
      · simp [Cubic3.d0, Cubic3.map, h0]
      · simp [Cubic3.d1, Cubic3.map, hc012]
      · simp [Cubic3.d2, Cubic3.map, hc003]
    -- Apply `classify_case4B_nonflex` to `S2`!
    obtain ⟨W, hW, x₀, hPstar, H, A, M2, hidx, htH, hAH, hAcard, hS2_to_A, hA_to_S2⟩ :=
      classify_case4B_nonflex hodd hq hHR3 hHasse harc2 hP2 (hS2_card ▸ hS) B1' B2' hS2_Q1 hS2_Q2
        hF1'_smooth hc021 hc102 hc030 hc012 hc003
    -- Compose `M_tot = M2 ∘ Mb.symm ∘ M4.symm`!
    let M_tot : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F) := M4.symm.trans (Mb.symm.trans M2)
    refine ⟨W, hW, x₀, hPstar, H, A, M_tot, hidx, htH, hAH, hAcard.trans hS2_card, ?_, ?_⟩
    · intro v hv
      let u := M4.symm v
      have hu : u ∈ S1 := Finset.mem_image_of_mem _ hv
      by_cases hvP : v = ![1, 0, 0, 0]
      · subst hvP
        have huP : u = ![1, 0, 0, 0] := by
          dsimp only [u]; apply M4.injective; rw [M4.apply_symm_apply]
          have h0 : projFromE0 (![1, 0, 0, 0] : Fin 4 → F) = 0 := by funext i; fin_cases i <;> rfl
          funext i; fin_cases i <;> simp [M4, liftEquiv3to4, h0]
        obtain ⟨Q, hQA, c', hc', hM2⟩ := hS2_to_A ![1, 0, 0, 0] hP2
        refine ⟨Q, hQA, b⁻¹ * c', mul_ne_zero (inv_ne_zero hb_ne) hc', ?_⟩
        change M2 (Mb.symm u) = (b⁻¹ * c') • psiPstar W x₀ hPstar Q
        rw [huP, ← inv_smul_smul₀ hb_ne (Mb.symm ![1, 0, 0, 0]), hMb_e0, map_smul, hM2, smul_smul]
      · have huP : u ≠ ![1, 0, 0, 0] := by
          intro h0; apply hvP
          have h1 : M4 u = M4 ![1, 0, 0, 0] := congrArg M4 h0
          rw [M4.apply_symm_apply] at h1
          have h0' : projFromE0 (![1, 0, 0, 0] : Fin 4 → F) = 0 := by funext i; fin_cases i <;> rfl
          rw [h1]; funext i; fin_cases i <;> simp [M4, liftEquiv3to4, h0']
        have hmem2 : Mb.symm u ∈ S2 := by
          refine Finset.mem_image.mpr ⟨Mb.symm u, Finset.mem_image_of_mem _ hu, ?_⟩
          have hne : Mb.symm u ≠ Mb.symm ![1, 0, 0, 0] := fun h => huP (Mb.symm.injective h)
          simp [hne]
        exact hS2_to_A (Mb.symm u) hmem2
    · intro Q hQA
      obtain ⟨z, hzS2, c', hc', hM2⟩ := hA_to_S2 Q hQA
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hzS2
      obtain ⟨u, huS1, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp huS1
      by_cases hne : Mb.symm (M4.symm v) = Mb.symm ![1, 0, 0, 0]
      · simp only [hne, ↓reduceIte] at hM2
        refine ⟨v, hvS, b⁻¹ * c', mul_ne_zero (inv_ne_zero hb_ne) hc', ?_⟩
        change M2 (Mb.symm (M4.symm v)) = _
        rw [hne, ← inv_smul_smul₀ hb_ne (Mb.symm ![1, 0, 0, 0]), map_smul, hM2, smul_smul]
      · simp only [hne, ↓reduceIte, one_smul] at hM2
        exact ⟨v, hvS, c', hc', hM2⟩

/-! ### Section 4: Strengthened Theorem 4 (Full Iff Classification at `(q + 7)/2 ≤ n ≤ M(q)`) -/

/-- **Strengthened Theorem 4 (`thm:k4-code-class`):**
Let `q = p^m ≥ 205` be an odd prime power, and assume `(HR3)`, Hasse's bound, and Waterhouse's
Theorem 4.1. For every `n ≥ (q + 7)/2`:
- **(a)** A `[n, 4]_q` linear code `C` is MDS with Schur-square dimension `h(C) = 8` if and only if
  `C` is monomially equivalent to the `psiPstar`-evaluation code of a subset `A ⊆ H` (`|A| = n`)
  of an index-two subgroup `H ≤ W(F_q)` of an elliptic curve `W/F_q` with `P_* = (x₀, 0) ∈ W(F_q)`
  and `targetPoint W x₀ hPstar = -P_* ∉ H`.
- **(b)** Such codes exist if and only if `n ≤ M(q) = waterhouseHalfMaxOrder q p m`. -/
theorem k4_code_classification
    (hHR3 : HypothesisHR3.{u}) (hHasse : CitedHasseBound F)
    {p m : ℕ} [CharP F p] (hp : p.Prime) (hpodd : Odd p) (hq_pow : Fintype.card F = p ^ m)
    (hq : 205 ≤ Fintype.card F) (hWaterhouse : CitedWaterhouseEvenTraces F p m)
    {n : ℕ} (hn_lo : (Fintype.card F + 7) / 2 ≤ n) :
    (∀ C : Submodule F (Fin n → F),
      (IsMDSCode C 4 ∧ Module.finrank F (C * C) = 8) ↔
        ∃ (W : WeierstrassCurve F) (hW : W.IsElliptic) (x₀ : F)
          (hPstar : W.toAffine.Nonsingular x₀ 0)
          (H : AddSubgroup W.toAffine.Point) (A : Finset W.toAffine.Point)
          (e : Fin n ≃ A),
          H.index = 2 ∧ targetPoint W x₀ hPstar ∉ H ∧
          (∀ P ∈ A, P ∈ H) ∧
          MonomiallyEquivalent C (generatedCode (fun i => psiPstar W x₀ hPstar (e i).1))) ∧
    ((∃ C : Submodule F (Fin n → F), IsMDSCode C 4 ∧ Module.finrank F (C * C) = 8) ↔
      n ≤ waterhouseHalfMaxOrder (Fintype.card F) p m) := by
  classical
  have hodd : Odd (Fintype.card F) := hq_pow ▸ hpodd.pow
  have hpart_a : ∀ C : Submodule F (Fin n → F),
      (IsMDSCode C 4 ∧ Module.finrank F (C * C) = 8) ↔
        ∃ (W : WeierstrassCurve F) (hW : W.IsElliptic) (x₀ : F)
          (hPstar : W.toAffine.Nonsingular x₀ 0)
          (H : AddSubgroup W.toAffine.Point) (A : Finset W.toAffine.Point)
          (e : Fin n ≃ A),
          H.index = 2 ∧ targetPoint W x₀ hPstar ∉ H ∧
          (∀ P ∈ A, P ∈ H) ∧
          MonomiallyEquivalent C (generatedCode (fun i => psiPstar W x₀ hPstar (e i).1)) := by
    intro C
    constructor
    · -- **Only if:**
      rintro ⟨hmds, hschur⟩
      obtain ⟨v, hv_inj, hv_arc, hv_gen⟩ := exists_arc_columns_of_isMDSCode (by omega) (by omega) hmds
      have hn0 : 0 < n := by omega
      let i0 : Fin n := ⟨0, hn0⟩
      have hv0_ne : v i0 ≠ 0 := by
        intro h0
        have hli := hv_arc {v i0} (by intro z hz; simp at hz; subst hz; exact Finset.mem_image_of_mem v (Finset.mem_univ _)) (by simp)
        have := Fintype.linearIndependent_iff.mp hli (fun _ => 1) (by simp [h0]) ⟨v i0, by simp⟩
        simp at this
      obtain ⟨M0, hM0⟩ := exists_linearEquiv4_map_to_e0 hv0_ne
      let v' : Fin n → Fin 4 → F := fun i => M0 (v i)
      let S : Finset (Fin 4 → F) := Finset.univ.image v'
      have hv'_inj : Function.Injective v' := M0.injective.comp hv_inj
      have hS_card : S.card = n := by
        dsimp only [S]; rw [Finset.card_image_of_injective _ hv'_inj, Finset.card_fin]
      have hP : (![1, 0, 0, 0] : Fin 4 → F) ∈ S := Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, hM0⟩
      have hS_arc : IsArc F S := by
        have hSeq : S = (Finset.univ.image v).image M0 := by
          ext x; simp [S, v']
        rw [hSeq]; exact hv_arc.map_linearEquiv M0
      have hrank : Module.finrank F (quadraticEvaluation (fun x : S => x.1)).range = 8 := by
        have hgen' : generatedCode v' = C := (generatedCode_comp_equiv v M0).trans hv_gen
        have h1 : Module.finrank F (quadraticEvaluation v').range = Module.finrank F (C * C) := by
          rw [← hgen', quadraticEvaluation_range_eq_schurSquare]
        -- Relate `quadraticEvaluation (fun x : S => x.1)` to `quadraticEvaluation v'` via `eS : Fin n ≃ S`
        let eS : Fin n ≃ S := Equiv.ofBijective (fun i => ⟨v' i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
          ⟨fun i j h => hv'_inj (congrArg Subtype.val h),
           fun ⟨x, hx⟩ => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨i, rfl⟩⟩
        let ΦS : (S → F) ≃ₗ[F] (Fin n → F) := LinearEquiv.funCongrLeft F F eS
        have hcomp : (quadraticEvaluation v').range =
            (quadraticEvaluation (fun x : S => x.1)).range.map ΦS.toLinearMap := by
          ext g; simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
          constructor
          · rintro ⟨Q, rfl⟩; exact ⟨_, ⟨Q, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨Q, rfl⟩, rfl⟩; exact ⟨Q, rfl⟩
        rw [← LinearEquiv.finrank_map_eq ΦS, ← hcomp, h1, hschur]
      obtain ⟨W, hW, x₀, hPstar, H, A, M, hidx, htH, hAH, hAcard, hStoA, -⟩ :=
        classify_k4_arc_schur_eight hodd hq hHR3 hHasse hS_arc hP (hS_card ▸ hn_lo) hrank
      letI : W.IsElliptic := hW
      -- Build bijection `e : Fin n ≃ A` from `hStoA`
      have hmap_ex : ∀ i : Fin n, ∃ P : A, ∃ c : F, c ≠ 0 ∧ M (v' i) = c • psiPstar W x₀ hPstar P.1 := by
        intro i
        obtain ⟨P, hPA, c, hc, hMeq⟩ := hStoA (v' i) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        exact ⟨⟨P, hPA⟩, c, hc, hMeq⟩
      choose fA sc hsc using hmap_ex
      have hfA_inj : Function.Injective fA := by
        intro i j hij
        by_contra hne
        have hMne : M (v' i) ≠ M (v' j) := fun h => hne (hv'_inj (M.injective h))
        have harcM : IsArc F (S.image M) := hS_arc.map_linearEquiv M
        have hsub : ({M (v' i), M (v' j)} : Finset (Fin 4 → F)) ⊆ S.image M := by
          intro z hz; simp at hz; rcases hz with rfl | rfl <;>
            exact Finset.mem_image_of_mem M (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hli := harcM {M (v' i), M (v' j)} hsub (by rw [Finset.card_pair hMne]; omega)
        let x1 : ({M (v' i), M (v' j)} : Finset (Fin 4 → F)) := ⟨M (v' i), by simp⟩
        let x2 : ({M (v' i), M (v' j)} : Finset (Fin 4 → F)) := ⟨M (v' j), by simp⟩
        have hxne : x1 ≠ x2 := fun h => hMne (congrArg (fun z : ({M (v' i), M (v' j)} : Finset (Fin 4 → F)) => z.1) h)
        have huniv : (Finset.univ : Finset ({M (v' i), M (v' j)} : Finset (Fin 4 → F))) = {x1, x2} := by
          ext ⟨z, hz⟩; simp [x1, x2] at hz ⊢; exact ⟨fun h => h.imp id Eq.symm, fun h => h.imp id Eq.symm⟩
        have hprop : M (v' i) = (sc i / sc j) • M (v' j) := by
          rw [(hsc i).2, (hsc j).2, hij, smul_smul, div_mul_cancel₀ _ (hsc j).1]
        have h0' := Fintype.linearIndependent_iff.mp hli (fun z => if z = x1 then 1 else -(sc i / sc j)) (by
          rw [huniv, Finset.sum_pair hxne]
          simp only [ite_true, ite_false, hxne.symm, one_smul, neg_smul]
          change M (v' i) + -((sc i / sc j) • M (v' j)) = 0; rw [← sub_eq_add_neg, sub_eq_zero]; exact hprop) x1
        simp at h0'
      have hcard_eq : Fintype.card (Fin n) = Fintype.card A := by
        rw [Fintype.card_fin, Fintype.card_coe, hAcard, hS_card]
      let e : Fin n ≃ A := Equiv.ofBijective fA
        ⟨hfA_inj, (Fintype.bijective_iff_injective_and_card fA).mpr ⟨hfA_inj, hcard_eq⟩ |>.2⟩
      refine ⟨W, hW, x₀, hPstar, H, A, e, hidx, htH, hAH, ?_⟩
      rw [← hv_gen, ← generatedCode_comp_equiv v M0]
      exact monomiallyEquivalent_generatedCode_of_equiv_scale M (Equiv.refl _) sc (fun i => (hsc i).1)
        (fun i => (hsc i).2)
    · -- **If:**
      rintro ⟨W, hW, x₀, hPstar, H, A, e, -, htH, hAH, hmeq⟩
      letI : W.IsElliptic := hW
      have hA_card : A.card = n := by
        have := Fintype.card_congr e; rw [Fintype.card_fin, Fintype.card_coe] at this; exact this.symm
      obtain ⟨himg_card, harc_A⟩ := psiPstar_subset_isArc W x₀ hPstar H htH A hAH
      let w : Fin n → Fin 4 → F := fun i => psiPstar W x₀ hPstar (e i).1
      have hw_inj : Function.Injective w := fun i j hij =>
        e.injective (Subtype.ext (psiPstar_not_proportional W x₀ hPstar one_ne_zero (by simpa [w] using hij)))
      have hw_img : Finset.univ.image w = A.image (psiPstar W x₀ hPstar) := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, w]
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨(e i).1, (e i).2, rfl⟩
        · rintro ⟨P, hPA, rfl⟩; exact ⟨e.symm ⟨P, hPA⟩, by simp⟩
      have hmds_w : IsMDSCode (generatedCode w) 4 :=
        isMDSCode_generatedCode_of_isArc (by omega) w hw_inj (hw_img ▸ harc_A)
      have hschur_w : Module.finrank F (generatedCode w * generatedCode w) = 8 := by
        rw [← quadraticEvaluation_range_eq_schurSquare]
        have h23 : 23 ≤ A.card := by omega
        have hrk := psiPstar_subset_schurRank_eq_eight W x₀ hPstar H htH A hAH h23
        let ΦA : (A → F) ≃ₗ[F] (Fin n → F) := LinearEquiv.funCongrLeft F F e
        have hcomp : (quadraticEvaluation w).range =
            (quadraticEvaluation (fun P : A => psiPstar W x₀ hPstar P.1)).range.map ΦA.toLinearMap := by
          ext g; simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
          constructor
          · rintro ⟨Q, rfl⟩; exact ⟨_, ⟨Q, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨Q, rfl⟩, rfl⟩; exact ⟨Q, rfl⟩
        rw [hcomp, LinearEquiv.finrank_map_eq, hrk]
      exact ⟨hmeq.symm.isMDSCode hmds_w, hmeq.schurSquare_finrank.trans hschur_w⟩
  refine ⟨hpart_a, ?_⟩
  constructor
  · rintro ⟨C, hmds, hschur⟩
    obtain ⟨W, hW, x₀, hPstar, H, A, e, hidx, -, hAH, -⟩ := (hpart_a C).mp ⟨hmds, hschur⟩
    letI : W.IsElliptic := hW
    letI : Finite W.toAffine.Point := finite_ellipticPoint F W
    letI : Fintype W.toAffine.Point := Fintype.ofFinite _
    have hA_card : A.card = n := by
      have := Fintype.card_congr e; rw [Fintype.card_fin, Fintype.card_coe] at this; exact this.symm
    have hmul := H.index_mul_card
    rw [hidx] at hmul
    have hEven : Even (Nat.card W.toAffine.Point) := ⟨Nat.card H, by omega⟩
    have hmax := (maximum_even_elliptic_order F hp hpodd hq_pow hWaterhouse).2
      ⟨hEven, W, hW, rfl⟩
    have hAleH : A.card ≤ Nat.card H := by
      have hinj : Function.Injective (fun P : A => (⟨P.1, hAH P.1 P.2⟩ : H)) :=
        fun P Q h => Subtype.ext (congrArg (fun x : H => x.1) h)
      have := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_coe, ← Nat.card_eq_fintype_card (α := H)] at this; exact this
    omega
  · intro hn_hi
    obtain ⟨W, hW, x₀, hPstar, H, A, e, hidx, htH, hAH, -, -⟩ :=
      theorem4_existence hp hpodd hq_pow hq hWaterhouse hn_lo hn_hi
    refine ⟨generatedCode (fun i => psiPstar W x₀ hPstar (e i).1), ?_⟩
    exact (hpart_a _).mpr ⟨W, hW, x₀, hPstar, H, A, e, hidx, htH, hAH,
      ⟨Equiv.refl _, fun _ => 1, fun _ => one_ne_zero, fun _ => by simp⟩⟩

end Case4

end InfoTheory.PaperProofs.NonGrsMdsSchurClassification

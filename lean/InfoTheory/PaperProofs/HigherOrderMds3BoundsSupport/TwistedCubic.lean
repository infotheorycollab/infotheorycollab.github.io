import InfoTheory.PaperProofs.HigherOrderMds3BoundsSupport.GeomChar
import Mathlib.Data.Finset.Powerset
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Theorem 3: Twisted-Cubic Projection Obstructions

Formalizes Theorem 3 of the manuscript:
1. `twistedCubic`: `D(t) = (1 : t : t^2 : t^3)`, `D(∞) = (0 : 0 : 0 : 1)`.
2. `sym3Matrix`, `sym3Matrix_det` (`det(Sym^3(A)) = (det A)^6` in every characteristic),
   and `PGL_2`-equivariance of `IsProjectedMds3`.
3. `thm3_rational_chord`: `C(n - 1, 2) ≤ 2(q - 1)`.
4. `thm3_imaginary_chord`: `C(n, 2) ≤ 2(q + 1)` (including `γ = 0`, i.e., `O = D(α)`).
5. `thm3_rational_tangent`: `C(n - 1, 2) ≤ 2q`, and `2(q - 1)` in characteristic 2.
6. `thm3_odd_conjugate_tangent`: `2n ≤ q + 5` (and `C(n, 2) ≤ 2(q + 1)` if `O = D(α)`).
7. `thm3_quadratic_ext_quartic_lower_bound`: `Q = q^2 = Ω(n^4)` in cases (1)–(3).
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.HigherOrderMds3Bounds

universe u v

section TwistedCubicDefs

variable {L : Type u} [Field L]

/-- The twisted cubic `D : ℙ¹(L) → L⁴`, sending `some t ↦ (1, t, t², t³)` and
`none ↦ (0, 0, 0, 1)`. -/
def twistedCubic : Option L → (Fin 4 → L)
  | none => ![0, 0, 0, 1]
  | some t => ![1, t, t ^ 2, t ^ 3]

/-- `Sym³` matrix acting on `(T₀³, T₀² T₁, T₀ T₁², T₁³)` by substituting
`(T₀, T₁) ↦ (d T₀ + c T₁, b T₀ + a T₁)` so the twisted cubic transforms covariantly in EVERY
characteristic (NO factor of `3` in the determinant!). -/
def sym3Action (a b c d : L) : Matrix (Fin 4) (Fin 4) L :=
  !![d ^ 3, 3 * c * d ^ 2, 3 * c ^ 2 * d, c ^ 3;
     b * d ^ 2, a * d ^ 2 + 2 * b * c * d, 2 * a * c * d + b * c ^ 2, a * c ^ 2;
     b ^ 2 * d, 2 * a * b * d + b ^ 2 * c, a ^ 2 * d + 2 * a * b * c, a ^ 2 * c;
     b ^ 3, 3 * a * b ^ 2, 3 * a ^ 2 * b, a ^ 3]

/-- `sym3Action a b c d` has determinant `(a*d - b*c)^6` in EVERY characteristic! -/
theorem sym3Action_det (a b c d : L) :
    (sym3Action a b c d).det = (a * d - b * c) ^ 6 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [sym3Action, Matrix.det_fin_three, Fin.succAbove]
  ring

/-- `sym3Action a b c d` transforms the homogeneous twisted cubic `(T₀³, T₀² T₁, T₀ T₁², T₁³)`
covariantly to `((d T₀ + c T₁)³, (d T₀ + c T₁)² (b T₀ + a T₁), ..., (b T₀ + a T₁)³)`. -/
theorem sym3Action_mulVec (a b c d T0 T1 : L) :
    (sym3Action a b c d).mulVec ![T0 ^ 3, T0 ^ 2 * T1, T0 * T1 ^ 2, T1 ^ 3] =
      ![(d * T0 + c * T1) ^ 3,
        (d * T0 + c * T1) ^ 2 * (b * T0 + a * T1),
        (d * T0 + c * T1) * (b * T0 + a * T1) ^ 2,
        (b * T0 + a * T1) ^ 3] := by
  ext i
  fin_cases i <;>
    simp [sym3Action, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    ring

/-- Invertible linear equivalence induced by `sym3Action a b c d` when `a * d - b * c ≠ 0`. -/
noncomputable def sym3Equiv (a b c d : L) (hdet : a * d - b * c ≠ 0) :
    (Fin 4 → L) ≃ₗ[L] (Fin 4 → L) := by
  have hd : (sym3Action a b c d).det ≠ 0 := by
    rw [sym3Action_det]; exact pow_ne_zero 6 hdet
  have hli : Function.Injective (sym3Action a b c d).mulVecLin := by
    have hcols := Matrix.linearIndependent_cols_of_det_ne_zero hd
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have hsum : ∑ j : Fin 4, x j • (sym3Action a b c d).col j = 0 := by
      ext i
      have hi := congrFun hx i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm] using hi
    exact funext (Fintype.linearIndependent_iff.mp hcols x hsum)
  exact LinearEquiv.ofBijective (sym3Action a b c d).mulVecLin
    ⟨hli, (LinearMap.injective_iff_surjective (f := (sym3Action a b c d).mulVecLin)).mp hli⟩

/-- Action of `sym3Action a b c d` on `twistedCubic t` gives a nonzero scalar multiple of
`twistedCubic (φ t)` where `φ(t) = (a * t + b) / (c * t + d)`. -/
noncomputable def mobius (a b c d : L) : Option L → Option L := by
  classical
  exact fun
    | none => if c = 0 then none else some (a / c)
    | some t => if c * t + d = 0 then none else some ((a * t + b) / (c * t + d))

theorem sym3Action_twistedCubic (a b c d : L) (hdet : a * d - b * c ≠ 0) (t : Option L) :
    ∃ s : L, s ≠ 0 ∧
      (sym3Action a b c d).mulVec (twistedCubic t) = s • twistedCubic (mobius a b c d t) := by
  classical
  cases t with
  | none =>
    have h := sym3Action_mulVec a b c d 0 1
    simp only [zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
      zero_mul, one_pow, mul_one, zero_add] at h
    have heq_in : (![0, 0, 0, 1] : Fin 4 → L) = twistedCubic none := rfl
    rw [heq_in] at h
    by_cases hc : c = 0
    · have ha : a ≠ 0 := by intro ha; apply hdet; simp [ha, hc]
      refine ⟨a ^ 3, pow_ne_zero 3 ha, ?_⟩
      rw [h]; simp [mobius, hc, twistedCubic]
    · refine ⟨c ^ 3, pow_ne_zero 3 hc, ?_⟩
      rw [h]; simp only [mobius, hc, ↓reduceIte, twistedCubic]
      ext i; fin_cases i <;> (simp [div_pow]; try (field_simp [hc]; try ring))
  | some u =>
    have h := sym3Action_mulVec a b c d 1 u
    have heq_in : (![1 ^ 3, 1 ^ 2 * u, 1 * u ^ 2, u ^ 3] : Fin 4 → L) = twistedCubic (some u) := by
      ext i; fin_cases i <;> simp [twistedCubic]
    rw [heq_in] at h
    simp only [mul_one] at h
    by_cases hcd : c * u + d = 0
    · have hab : a * u + b ≠ 0 := by
        intro hab
        apply hdet
        have h1 : d = -c * u := by linear_combination hcd
        have h2 : b = -a * u := by linear_combination hab
        rw [h1, h2]; ring
      refine ⟨(a * u + b) ^ 3, pow_ne_zero 3 hab, ?_⟩
      rw [h]; simp only [mobius, hcd, ↓reduceIte, twistedCubic]
      have hcd' : d + c * u = 0 := by linear_combination hcd
      ext i; fin_cases i <;> simp [hcd', add_comm]
    · refine ⟨(c * u + d) ^ 3, pow_ne_zero 3 hcd, ?_⟩
      rw [h]; simp only [mobius, hcd, ↓reduceIte, twistedCubic]
      have hswap : d + c * u = c * u + d := add_comm _ _
      have hswap' : b + a * u = a * u + b := add_comm _ _
      rw [hswap, hswap']
      set x := c * u + d
      set y := a * u + b
      ext i; fin_cases i <;> (dsimp; field_simp [hcd])

theorem mobius_injective (a b c d : L) (hdet : a * d - b * c ≠ 0) :
    Function.Injective (mobius a b c d) := by
  classical
  intro t1 t2 heq
  cases t1 with
  | none =>
    cases t2 with
    | none => rfl
    | some u =>
      simp only [mobius] at heq
      by_cases hc : c = 0
      · have hd : d ≠ 0 := fun hd => hdet (by simp [hc, hd])
        simp [hc, hd] at heq
      · simp only [hc, ↓reduceIte] at heq
        by_cases hcd : c * u + d = 0
        · simp only [hcd, ↓reduceIte] at heq; cases heq
        · simp only [hcd, ↓reduceIte, Option.some.injEq] at heq
          rw [div_eq_div_iff hc hcd] at heq
          exfalso; apply hdet; linear_combination heq
  | some u =>
    cases t2 with
    | none =>
      simp only [mobius] at heq
      by_cases hc : c = 0
      · have hd : d ≠ 0 := fun hd => hdet (by simp [hc, hd])
        simp [hc, hd] at heq
      · simp only [hc, ↓reduceIte] at heq
        by_cases hcd : c * u + d = 0
        · simp only [hcd, ↓reduceIte] at heq; cases heq
        · simp only [hcd, ↓reduceIte, Option.some.injEq] at heq
          rw [div_eq_div_iff hcd hc] at heq
          exfalso; apply hdet; linear_combination -heq
    | some v =>
      simp only [mobius] at heq
      by_cases h1 : c * u + d = 0 <;> by_cases h2 : c * v + d = 0
      · have hc : c ≠ 0 := fun hc => by rw [hc, zero_mul, zero_add] at h1; exact hdet (by simp [hc, h1])
        congr 1; apply mul_left_cancel₀ hc; linear_combination h1 - h2
      · simp [h1, h2] at heq
      · simp [h1, h2] at heq
      · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at heq
        rw [div_eq_div_iff h1 h2] at heq
        have hfac : (a * d - b * c) * (u - v) = 0 := by linear_combination heq
        congr 1; exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hdet)

/-- Predicate: projecting `D(S)` from center `O ∈ L⁴ \ {0}` yields an `[n, 3]_L` `MDS(3)` code
(via some surjective linear map `π : L⁴ →ₗ[L] L³` with `π O = 0`). -/
def IsProjectedMds3 {n : ℕ} (O : Fin 4 → L) (pts : Fin n → Option L) : Prop :=
  ∃ π : (Fin 4 → L) →ₗ[L] (Fin 3 → L),
    Function.Surjective π ∧ π O = 0 ∧ IsMds3 (fun i => π (twistedCubic (pts i)))

/-- Any two surjective linear maps `π₁, π₂ : L⁴ →ₗ[L] L³` vanishing on the same nonzero vector `O`
differ by an invertible linear map `e : L³ ≃ₗ[L] L³`. -/
theorem projection_unique_up_to_equiv (O : Fin 4 → L) (hO : O ≠ 0)
    (π₁ π₂ : (Fin 4 → L) →ₗ[L] (Fin 3 → L))
    (hs1 : Function.Surjective π₁) (hs2 : Function.Surjective π₂)
    (hk1 : π₁ O = 0) (hk2 : π₂ O = 0) :
    ∃ e : (Fin 3 → L) ≃ₗ[L] (Fin 3 → L), ∀ v : Fin 4 → L, e (π₁ v) = π₂ v := by
  have hker_eq : LinearMap.ker π₁ = LinearMap.ker π₂ := by
    have hdim1 : Module.finrank L (LinearMap.ker π₁) = 1 := by
      have h := LinearMap.finrank_range_add_finrank_ker π₁
      rw [LinearMap.range_eq_top.mpr hs1, finrank_top] at h
      simp [Module.finrank_pi_fintype] at h
      omega
    have hdim2 : Module.finrank L (LinearMap.ker π₂) = 1 := by
      have h := LinearMap.finrank_range_add_finrank_ker π₂
      rw [LinearMap.range_eq_top.mpr hs2, finrank_top] at h
      simp [Module.finrank_pi_fintype] at h
      omega
    have hspan_le1 : Submodule.span L {O} ≤ LinearMap.ker π₁ :=
      Submodule.span_le.mpr (by rintro _ rfl; exact hk1)
    have hspan_le2 : Submodule.span L {O} ≤ LinearMap.ker π₂ :=
      Submodule.span_le.mpr (by rintro _ rfl; exact hk2)
    have hdim_s : Module.finrank L (Submodule.span L {O}) = 1 :=
      finrank_span_singleton hO
    have he1 := Submodule.eq_of_le_of_finrank_eq hspan_le1 (by omega)
    have he2 := Submodule.eq_of_le_of_finrank_eq hspan_le2 (by omega)
    exact he1.symm.trans he2
  let e1 := LinearMap.quotKerEquivOfSurjective π₁ hs1
  let e2 := LinearMap.quotKerEquivOfSurjective π₂ hs2
  let e := e1.symm.trans ((Submodule.quotEquivOfEq _ _ hker_eq).trans e2)
  refine ⟨e, fun v => ?_⟩
  have hv : e1 (Submodule.Quotient.mk v) = π₁ v := rfl
  rw [← hv]
  simp [e, e2]

/-- Projectivity `sym3Action` preserves `IsProjectedMds3`. -/
theorem isProjectedMds3_sym3 {n : ℕ} (a b c d : L) (hdet : a * d - b * c ≠ 0)
    (O : Fin 4 → L) (pts : Fin n → Option L) (h : IsProjectedMds3 O pts) :
    IsProjectedMds3 ((sym3Action a b c d).mulVec O) (fun i => mobius a b c d (pts i)) := by
  obtain ⟨π, hsurj, hO, hmds3⟩ := h
  let E := sym3Equiv a b c d hdet
  let π' : (Fin 4 → L) →ₗ[L] (Fin 3 → L) := π.comp E.symm.toLinearMap
  have hs' : Function.Surjective π' := hsurj.comp E.symm.surjective
  have hO' : π' ((sym3Action a b c d).mulVec O) = 0 := by
    change π (E.symm (E O)) = 0
    rw [E.symm_apply_apply, hO]
  have hsc : ∀ i, ∃ s : L, s ≠ 0 ∧
      (sym3Action a b c d).mulVec (twistedCubic (pts i)) =
        s • twistedCubic (mobius a b c d (pts i)) := fun i =>
    sym3Action_twistedCubic a b c d hdet (pts i)
  choose sc hsc_ne hsc_eq using hsc
  refine ⟨π', hs', hO', ?_⟩
  have hcol : (fun i => π' (twistedCubic (mobius a b c d (pts i)))) =
      (fun i => (sc i)⁻¹ • π (twistedCubic (pts i))) := by
    ext i r
    have he := congrArg π' (hsc_eq i)
    simp only [map_smul, Pi.smul_apply, smul_eq_mul] at he
    have hlhs : π' ((sym3Action a b c d).mulVec (twistedCubic (pts i))) =
        π (twistedCubic (pts i)) := by
      change π (E.symm (E (twistedCubic (pts i)))) = _
      rw [E.symm_apply_apply]
    rw [hlhs] at he
    have := congrArg (fun x => (sc i)⁻¹ * x) (congrFun he r)
    change (sc i)⁻¹ * π (twistedCubic (pts i)) r = (sc i)⁻¹ * (sc i * π' (twistedCubic (mobius a b c d (pts i))) r) at this
    rw [← mul_assoc, inv_mul_cancel₀ (hsc_ne i), one_mul] at this
    exact this.symm
  rw [hcol]
  exact isMdsL_scale_cols _ (fun i => (sc i)⁻¹) (fun i => inv_ne_zero (hsc_ne i)) hmds3

/-- Helper: in an `[n, 3]_L` `MDS(3)` code, if a collection of pairwise-disjoint 2-subsets
all have secants containing the same nonzero vector `P ∈ L³`, then at most `2` such pairs exist. -/
theorem at_most_two_disjoint_concurrent_secants {n : ℕ} (g : Fin n → Fin 3 → L)
    (hmds3 : IsMds3 g) (hn : 3 ≤ n) (P : Fin 3 → L) (hP : P ≠ 0)
    (pairs : Finset (Finset (Fin n)))
    (hcard : ∀ A ∈ pairs, A.card = 2)
    (hdisj : (pairs : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hmem : ∀ A ∈ pairs, P ∈ colSpan g A) :
    pairs.card ≤ 2 := by
  by_contra hgt
  obtain ⟨sub, hsub, hsub_card⟩ := Finset.exists_subset_card_eq (show 3 ≤ pairs.card by omega)
  obtain ⟨A1, A2, A3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hsub_card
  have hm1 : A1 ∈ pairs := hsub (by simp)
  have hm2 : A2 ∈ pairs := hsub (by simp)
  have hm3 : A3 ∈ pairs := hsub (by simp)
  have hsec := (mds3_k3_iff_arc_no_concurrent_secants g hn).mp hmds3 |>.2
  have hbot := hsec A1 A2 A3 (hcard A1 hm1) (hcard A2 hm2) (hcard A3 hm3)
    (hdisj hm1 hm2 h12) (hdisj hm1 hm3 h13) (hdisj hm2 hm3 h23)
  have hPin : P ∈ colSpan g A1 ⊓ colSpan g A2 ⊓ colSpan g A3 :=
    ⟨⟨hmem A1 hm1, hmem A2 hm2⟩, hmem A3 hm3⟩
  rw [hbot] at hPin
  exact hP hPin

/-- Helper: given an injective map `f : Fin n → L` whose projected points are `MDS(3)` for
`π_chord γ (X) = (X₁, X₂, X₃ - γ X₀)` (where `0 ∉ range f`), the number of unordered pairs
with a fixed product `p ∈ L*` is at most `2`. -/
private theorem chord_pairs_fixed_prod_le_two {n : ℕ} [DecidableEq L] (hn : 4 ≤ n) (γ : L)
    (f : Fin n → L) (hf_inj : Function.Injective f) (hf_nz : ∀ i, f i ≠ 0)
    (hmds3 : IsMds3 (fun i => ![f i, f i ^ 2, f i ^ 3 - γ])) (p : L) :
    (((Finset.univ : Finset (Fin n)).powersetCard 2).filter
      (fun A => ∃ i j, A = {i, j} ∧ f i * f j = p)).card ≤ 2 := by
  set pairs := ((Finset.univ : Finset (Fin n)).powersetCard 2).filter
    (fun A => ∃ i j, A = {i, j} ∧ f i * f j = p)
  by_cases hp0 : p = 0
  · have : pairs = ∅ := by
      ext A; simp only [pairs, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      rintro _ ⟨i, j, _, hij⟩
      exact (mul_ne_zero (hf_nz i) (hf_nz j)) (hij.trans hp0)
    simp [this]
  · -- Scale column `i` by `(f i)⁻¹` to get `(1, f i, (f i)² - γ / f i)`
    let g : Fin n → Fin 3 → L := fun i => ![1, f i, f i ^ 2 - γ / f i]
    have hg_mds3 : IsMds3 g := by
      have heq : g = fun i => (f i)⁻¹ • ![f i, f i ^ 2, f i ^ 3 - γ] := by
        ext i r; fin_cases r <;> simp [g] <;> field_simp [hf_nz i]
      rw [heq]
      exact isMdsL_scale_cols _ (fun i => (f i)⁻¹) (fun i => inv_ne_zero (hf_nz i)) hmds3
    let P : Fin 3 → L := ![1, γ / p, γ ^ 2 / p ^ 2 - p]
    have hP_ne : P ≠ 0 := fun h0 => by
      have := congrFun h0 0; simp [P] at this
    apply at_most_two_disjoint_concurrent_secants g hg_mds3 (by omega) P hP_ne pairs
    · intro A hA; exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
    · -- Two distinct pairs with product `p` are disjoint!
      intro A1 h1 A2 h2 hne
      change Disjoint A1 A2
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨i1, j1, rfl, hp1⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨i2, j2, rfl, hp2⟩ := (Finset.mem_filter.mp h2).2
      have hpair_eq : ∀ {a b c d : Fin n}, f a * f b = p → f c * f d = p →
          x ∈ ({a, b} : Finset (Fin n)) → x ∈ ({c, d} : Finset (Fin n)) →
          ({a, b} : Finset (Fin n)) = {c, d} := by
        intro a b c d hab hcd hxa hxc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxc
        rcases hxa with rfl | rfl <;> rcases hxc with rfl | rfl
        · have : f b = f d := mul_left_cancel₀ (hf_nz x) (hab.trans hcd.symm)
          rw [hf_inj this]
        · have : f b = f c := mul_left_cancel₀ (hf_nz x) (by linear_combination hab - hcd)
          rw [hf_inj this, Finset.pair_comm]
        · have : f a = f d := mul_left_cancel₀ (hf_nz x) (by linear_combination hab - hcd)
          rw [hf_inj this, Finset.pair_comm]
        · have : f a = f c := mul_left_cancel₀ (hf_nz x) (by linear_combination hab - hcd)
          rw [hf_inj this]
      exact hne (hpair_eq hp1 hp2 hx1 hx2)
    · -- `P ∈ span {g i, g j}` whenever `i ≠ j` and `f i * f j = p`!
      intro A hA
      have hA_card : A.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
      obtain ⟨i, j, rfl, hpij⟩ := (Finset.mem_filter.mp hA).2
      have hij : i ≠ j := by intro he; subst he; simp at hA_card
      have hf_ne : f i ≠ f j := fun h => hij (hf_inj h)
      have hsub_ne : f j - f i ≠ 0 := sub_ne_zero.mpr hf_ne.symm
      -- Explicit linear combination: `α * g i + β * g j = P`
      -- where `α = (f j - γ / p) / (f j - f i)` and `β = (γ / p - f i) / (f j - f i)`!
      let α : L := (f j - γ / p) / (f j - f i)
      let β : L := (γ / p - f i) / (f j - f i)
      have hcomb : α • g i + β • g j = P := by
        ext r; fin_cases r
        · change α * 1 + β * 1 = 1
          dsimp only [α, β]; field_simp [hsub_ne]; ring
        · change α * f i + β * f j = γ / p
          dsimp only [α, β]; field_simp [hsub_ne]; ring
        · change α * (f i ^ 2 - γ / f i) + β * (f j ^ 2 - γ / f j) = γ ^ 2 / p ^ 2 - p
          dsimp only [α, β]; rw [← hpij]; field_simp [hsub_ne, hf_nz i, hf_nz j]; ring
      rw [← hcomb]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (mem_colSpan_of_mem g (by simp)))
        (Submodule.smul_mem _ _ (mem_colSpan_of_mem g (by simp)))

/-- Helper: given an injective map `f : Fin n → L` whose projected points are `MDS(3)` for
`π_tangent γ (X) = (X₀, X₁, X₃ - γ X₂)`, the number of unordered pairs with a fixed sum `s ∈ L`
is at most `2`. -/
private theorem tangent_pairs_fixed_sum_le_two {n : ℕ} [DecidableEq L] (hn : 4 ≤ n) (γ : L)
    (f : Fin n → L) (hf_inj : Function.Injective f)
    (hmds3 : IsMds3 (fun i => ![1, f i, f i ^ 3 - γ * f i ^ 2])) (s : L) :
    (((Finset.univ : Finset (Fin n)).powersetCard 2).filter
      (fun A => ∃ i j, A = {i, j} ∧ f i + f j = s)).card ≤ 2 := by
  set pairs := ((Finset.univ : Finset (Fin n)).powersetCard 2).filter
    (fun A => ∃ i j, A = {i, j} ∧ f i + f j = s)
  let g : Fin n → Fin 3 → L := fun i => ![1, f i, f i ^ 3 - γ * f i ^ 2]
  let P : Fin 3 → L := ![1, γ - s, (γ - s) * (s ^ 2 - γ * s)]
  have hP_ne : P ≠ 0 := fun h0 => by
    have := congrFun h0 0; simp [P] at this
  apply at_most_two_disjoint_concurrent_secants g hmds3 (by omega) P hP_ne pairs
  · intro A hA; exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
  · intro A1 h1 A2 h2 hne
    change Disjoint A1 A2
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨i1, j1, rfl, hs1⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨i2, j2, rfl, hs2⟩ := (Finset.mem_filter.mp h2).2
    have hpair_eq : ∀ {a b c d : Fin n}, f a + f b = s → f c + f d = s →
        x ∈ ({a, b} : Finset (Fin n)) → x ∈ ({c, d} : Finset (Fin n)) →
        ({a, b} : Finset (Fin n)) = {c, d} := by
      intro a b c d hab hcd hxa hxc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxc
      rcases hxa with rfl | rfl <;> rcases hxc with rfl | rfl
      · rw [hf_inj (by linear_combination hab - hcd : f b = f d)]
      · rw [hf_inj (by linear_combination hab - hcd : f b = f c), Finset.pair_comm]
      · rw [hf_inj (by linear_combination hab - hcd : f a = f d), Finset.pair_comm]
      · rw [hf_inj (by linear_combination hab - hcd : f a = f c)]
    exact hne (hpair_eq hs1 hs2 hx1 hx2)
  · intro A hA
    have hA_card : A.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
    obtain ⟨i, j, rfl, hsij⟩ := (Finset.mem_filter.mp hA).2
    have hij : i ≠ j := by intro he; subst he; simp at hA_card
    have hsub_ne : f j - f i ≠ 0 := sub_ne_zero.mpr (fun h => hij (hf_inj h.symm))
    let α : L := (f j - (γ - s)) / (f j - f i)
    let β : L := ((γ - s) - f i) / (f j - f i)
    have hcomb : α • g i + β • g j = P := by
      ext r; fin_cases r
      · change α * 1 + β * 1 = 1
        dsimp only [α, β]; field_simp [hsub_ne]; ring
      · change α * f i + β * f j = γ - s
        dsimp only [α, β]; field_simp [hsub_ne]; ring
      · change α * (f i ^ 3 - γ * f i ^ 2) + β * (f j ^ 3 - γ * f j ^ 2) =
          (γ - s) * (s ^ 2 - γ * s)
        dsimp only [α, β]; rw [← hsij]; field_simp [hsub_ne]; ring
    rw [← hcomb]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (mem_colSpan_of_mem g (by simp)))
      (Submodule.smul_mem _ _ (mem_colSpan_of_mem g (by simp)))

/-- Helper: double-count pairs mapped into a finite set `T` when each fiber has size `≤ 2`. -/
private theorem card_powersetCard_two_le_two_mul {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (T : Finset β) (key : Finset α → β)
    (hmem : ∀ A ∈ s.powersetCard 2, key A ∈ T)
    (hfiber : ∀ t ∈ T, ((s.powersetCard 2).filter (fun A => key A = t)).card ≤ 2) :
    s.card.choose 2 ≤ 2 * T.card := by
  have hpart : (s.powersetCard 2).card =
      ∑ t ∈ T, ((s.powersetCard 2).filter (fun A => key A = t)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext A
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hA => ⟨key A, hmem A hA, hA, rfl⟩, fun ⟨_, _, hA, _⟩ => hA⟩
    · intro t1 _ t2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro A h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [← Finset.card_powersetCard, hpart]
  calc ∑ t ∈ T, ((s.powersetCard 2).filter (fun A => key A = t)).card
      ≤ ∑ _t ∈ T, 2 := Finset.sum_le_sum hfiber
    _ = 2 * T.card := by simp [mul_comm]

end TwistedCubicDefs

section Theorem3

/-- Map `Option F → Option K` via an algebra embedding `algebraMap F K`. -/
def liftOpt {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K] :
    Option F → Option K
  | none => none
  | some t => some (algebraMap F K t)

theorem liftOpt_injective {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K] :
    Function.Injective (liftOpt (F := F) (K := K)) := by
  intro a b h
  cases a <;> cases b <;> simp only [liftOpt, Option.some.injEq, reduceCtorEq] at h ⊢
  exact (algebraMap F K).injective h

/-- Helper: given `t₁ ≠ t₂ : Option F`, construct `a, b, c, d ∈ F` with `ad - bc ≠ 0` such that
`mobius a b c d t₁ = some 0` and `mobius a b c d t₂ = none`. -/
private theorem exists_mobius_to_zero_infty {F : Type u} [Field F]
    {t₁ t₂ : Option F} (hne : t₁ ≠ t₂) :
    ∃ a b c d : F, a * d - b * c ≠ 0 ∧
      mobius a b c d t₁ = some 0 ∧ mobius a b c d t₂ = none := by
  cases t₁ with
  | none =>
    cases t₂ with
    | none => exact absurd rfl hne
    | some v =>
      refine ⟨0, 1, 1, -v, by simp, ?_, ?_⟩
      · simp [mobius]
      · simp [mobius]
  | some u =>
    cases t₂ with
    | none =>
      refine ⟨1, -u, 0, 1, by simp, ?_, ?_⟩
      · simp [mobius]
      · simp [mobius]
    | some v =>
      have huv : u ≠ v := fun h => hne (by rw [h])
      refine ⟨1, -u, 1, -v, by simpa [sub_eq_add_neg, add_comm] using sub_ne_zero.mpr huv, ?_, ?_⟩
      · have : u + -v ≠ 0 := by intro h; exact huv (by linear_combination h)
        simp [mobius, this]
      · simp [mobius]

/-- Helper: given `t₀ : Option F`, construct `a, b, c, d ∈ F` with `ad - bc ≠ 0` such that
`mobius a b c d t₀ = none`. -/
private theorem exists_mobius_to_infty {F : Type u} [Field F] (t₀ : Option F) :
    ∃ a b c d : F, a * d - b * c ≠ 0 ∧ mobius a b c d t₀ = none := by
  cases t₀ with
  | none => exact ⟨1, 0, 0, 1, by simp, by simp [mobius]⟩
  | some u => exact ⟨0, 1, 1, -u, by simp, by simp [mobius]⟩

/-- Helper: if `O ≠ D(0), D(∞)` lies on `span {D(0), D(∞)}`, then `O` scales to `![1, 0, 0, γ]`
with `γ ≠ 0`. -/
private theorem chord_center_form {L : Type u} [Field L] {O : Fin 4 → L}
    (hO_mem : O ∈ Submodule.span L {twistedCubic (some (0 : L)), twistedCubic none})
    (hO_ne0 : ∀ c : L, O ≠ c • twistedCubic (some 0))
    (hO_ne_inf : ∀ c : L, O ≠ c • twistedCubic none) :
    ∃ c γ : L, c ≠ 0 ∧ γ ≠ 0 ∧ O = c • ![1, 0, 0, γ] := by
  rw [Submodule.mem_span_pair] at hO_mem
  obtain ⟨c, d, hcd⟩ := hO_mem
  have hc : c ≠ 0 := by
    intro hc0; subst hc0
    exact hO_ne_inf d (by simpa using hcd.symm)
  have hd : d ≠ 0 := by
    intro hd0; subst hd0
    exact hO_ne0 c (by simpa using hcd.symm)
  refine ⟨c, d / c, hc, div_ne_zero hd hc, ?_⟩
  rw [← hcd]; ext i; fin_cases i <;> simp [twistedCubic, mul_div_cancel₀ _ hc]

/-- **Theorem 3(1) (Rational chord obstruction):**
If projection of `D(S)` (`S ⊆ ℙ¹(F)`, `|S| = n ≥ 4`) from a center `O ∈ ℙ³(K) \ D(F)` lying on
an `F`-rational chord `D(t₁)D(t₂)` yields an `[n, 3]_K` `MDS(3)` code, then
`C(n - 1, 2) ≤ 2(q - 1)`. -/
theorem thm3_rational_chord {F : Type u} {K : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Algebra F K] {n : ℕ} (hn : 4 ≤ n)
    (pts : Fin n → Option F) (hpts_inj : Function.Injective pts)
    (t₁ t₂ : Option F) (ht12 : t₁ ≠ t₂)
    (O : Fin 4 → K) (hO_ne : O ≠ 0)
    (hO_chord : O ∈ Submodule.span K {twistedCubic (liftOpt t₁), twistedCubic (liftOpt t₂)})
    (hO_not_D : ∀ t : Option F, ∀ c : K, O ≠ c • twistedCubic (liftOpt t))
    (hproj : IsProjectedMds3 O (fun i => liftOpt (pts i))) :
    (n - 1).choose 2 ≤ 2 * (Fintype.card F - 1) := by
  obtain ⟨a, b, c, d, hdet, hm1, hm2⟩ := exists_mobius_to_zero_infty ht12
  let aK := algebraMap F K a; let bK := algebraMap F K b
  let cK := algebraMap F K c; let dK := algebraMap F K d
  have hdetK : aK * dK - bK * cK ≠ 0 := by
    have : aK * dK - bK * cK = algebraMap F K (a * d - b * c) := by simp [aK, bK, cK, dK]
    rw [this]; exact (map_ne_zero (algebraMap F K)).mpr hdet
  have hmob_comm : ∀ t : Option F, mobius aK bK cK dK (liftOpt t) = liftOpt (mobius a b c d t) := by
    intro t; cases t with
    | none =>
      simp only [mobius, liftOpt]
      by_cases hc : c = 0
      · simp [hc, cK]
      · have hcK : cK ≠ 0 := (map_ne_zero (algebraMap F K)).mpr hc
        simp [hc, hcK, aK, cK]
    | some u =>
      simp only [mobius, liftOpt]
      have hcd_eq : cK * algebraMap F K u + dK = algebraMap F K (c * u + d) := by simp [cK, dK]
      by_cases hcd : c * u + d = 0
      · simp [hcd, hcd_eq]
      · have hcdK : cK * algebraMap F K u + dK ≠ 0 := by
          rw [hcd_eq]; exact (map_ne_zero (algebraMap F K)).mpr hcd
        simp [hcd, hcdK, aK, bK, cK, dK]
  have hproj' := isProjectedMds3_sym3 aK bK cK dK hdetK O (fun i => liftOpt (pts i)) hproj
  set pts' : Fin n → Option F := fun i => mobius a b c d (pts i)
  have hpts'_inj : Function.Injective pts' := (mobius_injective a b c d hdet).comp hpts_inj
  have hmob_pts : (fun i => mobius aK bK cK dK (liftOpt (pts i))) = (fun i => liftOpt (pts' i)) :=
    funext fun i => hmob_comm (pts i)
  rw [hmob_pts] at hproj'
  -- The transformed center `O' = Sym³(φ)(O)` lies on `span {D(0), D(∞)}` and avoids both!
  set O' := (sym3Action aK bK cK dK).mulVec O
  have hO'_mem : O' ∈ Submodule.span K {twistedCubic (some (0 : K)), twistedCubic none} := by
    rw [Submodule.mem_span_pair] at hO_chord ⊢
    obtain ⟨u, v, huv⟩ := hO_chord
    obtain ⟨s1, _, hs1⟩ := sym3Action_twistedCubic aK bK cK dK hdetK (liftOpt t₁)
    obtain ⟨s2, _, hs2⟩ := sym3Action_twistedCubic aK bK cK dK hdetK (liftOpt t₂)
    rw [hmob_comm t₁, hm1, show liftOpt (some (0 : F)) = some (0 : K) by simp [liftOpt]] at hs1
    rw [hmob_comm t₂, hm2, show liftOpt (none : Option F) = (none : Option K) from rfl] at hs2
    refine ⟨u * s1, v * s2, ?_⟩
    change (u * s1) • twistedCubic (some 0) + (v * s2) • twistedCubic none =
      (sym3Action aK bK cK dK).mulVec O
    symm
    rw [← huv, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    change u • (sym3Action aK bK cK dK).mulVec (twistedCubic (liftOpt t₁)) +
      v • (sym3Action aK bK cK dK).mulVec (twistedCubic (liftOpt t₂)) = _
    rw [hs1, hs2, smul_smul, smul_smul]
  have hO'_ne : ∀ (t : Option F) (s : K), O' ≠ s • twistedCubic (liftOpt (mobius a b c d t)) := by
    intro t s heq
    obtain ⟨r, hr, hr_eq⟩ := sym3Action_twistedCubic aK bK cK dK hdetK (liftOpt t)
    rw [hmob_comm t] at hr_eq
    have hinj := (sym3Equiv aK bK cK dK hdetK).injective
    have : (sym3Action aK bK cK dK).mulVec O =
        (sym3Action aK bK cK dK).mulVec ((s / r) • twistedCubic (liftOpt t)) := by
      change O' = _
      rw [heq, Matrix.mulVec_smul, hr_eq, smul_smul, div_mul_cancel₀ _ hr]
    exact hO_not_D t (s / r) (hinj this)
  have hO'_ne0 : ∀ s : K, O' ≠ s • twistedCubic (some (0 : K)) := fun s => by
    have := hO'_ne t₁ s; rw [hm1] at this; simpa [liftOpt] using this
  have hO'_ne_inf : ∀ s : K, O' ≠ s • twistedCubic none := fun s => by
    have := hO'_ne t₂ s; rw [hm2] at this; exact this
  obtain ⟨scO, γ, hscO, hγ, hO'_eq⟩ := chord_center_form hO'_mem hO'_ne0 hO'_ne_inf
  -- Canonical projection `π₀ : (X₀, X₁, X₂, X₃) ↦ (X₁, X₂, X₃ - γ X₀)` vanishes at `O'`.
  let π0 : (Fin 4 → K) →ₗ[K] (Fin 3 → K) :=
    { toFun := fun v => ![v 1, v 2, v 3 - γ * v 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v => by ext i; fin_cases i <;> simp <;> ring }
  have hs0 : Function.Surjective π0 := fun w =>
    ⟨![0, w 0, w 1, w 2], by ext i; fin_cases i <;> simp [π0]⟩
  have hk0 : π0 O' = 0 := by rw [hO'_eq]; ext i; fin_cases i <;> (simp [π0]; try ring)
  have hO'_nz : O' ≠ 0 := fun h0 => by
    have := congrFun (h0.symm.trans hO'_eq) 0; simp at this; exact hscO this.symm
  obtain ⟨π, hsurj, hk, hmds3⟩ := hproj'
  obtain ⟨e, he⟩ := projection_unique_up_to_equiv O' hO'_nz π π0 hsurj hs0 hk hk0
  have hmds0 : IsMds3 (fun i => π0 (twistedCubic (liftOpt (pts' i)))) := by
    have : (fun i => π0 (twistedCubic (liftOpt (pts' i)))) =
        (fun i => e (π (twistedCubic (liftOpt (pts' i))))) := funext fun i => (he _).symm
    rw [this]; exact isMdsL_comp_linearEquiv _ e hmds3
  -- Both `some 0` and `none` map to `![0, 0, 1]`, so at most one index maps into `{some 0, none}`!
  have hbad_le : (Finset.univ.filter (fun i : Fin n => pts' i = some 0 ∨ pts' i = none)).card ≤ 1 := by
    classical
    by_contra hgt
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_le hgt)
    have hdep : π0 (twistedCubic (liftOpt (pts' i))) =
        (if pts' i = some 0 then -γ else 1) • (if pts' j = some 0 then (-γ)⁻¹ else 1) •
          π0 (twistedCubic (liftOpt (pts' j))) := by
      have hpt : ∀ t : Option F, t = some 0 ∨ t = none →
          π0 (twistedCubic (liftOpt t)) = (if t = some 0 then -γ else 1) • (![0, 0, 1] : Fin 3 → K) := by
        rintro t (rfl | rfl)
        · ext r; fin_cases r <;> simp [π0, twistedCubic, liftOpt]
        · ext r; fin_cases r <;> simp [π0, twistedCubic, liftOpt]
      rw [hpt _ (Finset.mem_filter.mp hi).2, hpt _ (Finset.mem_filter.mp hj).2, smul_smul]
      by_cases hjt : pts' j = some 0
      · simp only [hjt, ↓reduceIte]
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hγ), mul_one]
      · simp [hjt]
    set s := (if pts' i = some 0 then -γ else 1) * (if pts' j = some 0 then (-γ)⁻¹ else 1)
    have hli := isMds_linearIndependent_of_le _ (mds3_implies_mds _ hmds0) (by omega)
      (show ({i, j} : Finset (Fin n)).card ≤ 3 by exact Finset.card_le_two.trans (by norm_num))
    have hsum : ∑ x : ({i, j} : Finset (Fin n)),
        (if x.1 = i then (1 : K) else -s) • π0 (twistedCubic (liftOpt (pts' x.1))) = 0 := by
      have h1 : ∑ x : ({i, j} : Finset (Fin n)),
          (if x.1 = i then (1 : K) else -s) • π0 (twistedCubic (liftOpt (pts' x.1))) =
          ∑ x ∈ ({i, j} : Finset (Fin n)),
            (if x = i then (1 : K) else -s) • π0 (twistedCubic (liftOpt (pts' x))) := by
        simpa using Finset.sum_coe_sort ({i, j} : Finset (Fin n))
          (fun x => (if x = i then (1 : K) else -s) • π0 (twistedCubic (liftOpt (pts' x))))
      rw [h1, Finset.sum_pair hij]
      simp only [if_true, if_neg (Ne.symm hij), one_smul, neg_smul]
      rw [hdep, smul_smul]
      exact add_neg_cancel _
    have hz := Fintype.linearIndependent_iff.mp hli _ hsum ⟨i, by simp⟩
    simp at hz
  -- Let `S' = {i : Fin n | pts' i = some u ∧ u ≠ 0}` (`|S'| ≥ n - 1`).
  set good := Finset.univ.filter (fun i : Fin n => ¬ (pts' i = some 0 ∨ pts' i = none))
  have hgood_card : n - 1 ≤ good.card := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i => pts' i = some 0 ∨ pts' i = none)
    rw [Finset.card_fin] at this
    change (Finset.univ.filter (fun i : Fin n => pts' i = some 0 ∨ pts' i = none)).card +
      good.card = n at this
    omega
  have hgood_val : ∀ i : good, ∃ u : F, u ≠ 0 ∧ pts' i.1 = some u := fun i => by
    have hi := (Finset.mem_filter.mp i.2).2
    push Not at hi
    cases h : pts' i.1 with
    | none => exact absurd h hi.2
    | some u =>
      refine ⟨u, fun hu => hi.1 (by rw [h, hu]), rfl⟩
  choose f hf_nz hf_eq using hgood_val
  have hf_inj : Function.Injective f := fun i j heq =>
    Subtype.ext (hpts'_inj (by rw [hf_eq i, hf_eq j, heq]))
  let e : Fin good.card ≃ good := good.equivFin.symm
  classical
  have hmds_good : IsMds3 (fun i : Fin good.card =>
      ![algebraMap F K (f (e i)), (algebraMap F K (f (e i))) ^ 2,
        (algebraMap F K (f (e i))) ^ 3 - γ]) := by
    have hcomp := isMdsL_comp_injective _ (fun i : Fin good.card => (e i).1)
      (fun a b h => e.injective (Subtype.ext h)) hmds0
    have hfun : (fun i : Fin good.card =>
        ![algebraMap F K (f (e i)), (algebraMap F K (f (e i))) ^ 2,
          (algebraMap F K (f (e i))) ^ 3 - γ]) =
        (fun i => π0 (twistedCubic (liftOpt (pts' i)))) ∘ (fun i : Fin good.card => (e i).1) := by
      ext i r
      change _ = π0 (twistedCubic (liftOpt (pts' (e i).1))) r
      rw [hf_eq (e i)]
      fin_cases r <;> simp [π0, twistedCubic, liftOpt]
    rwa [hfun]
  by_cases hgood4 : 4 ≤ good.card
  · have hbound := card_powersetCard_two_le_two_mul
      (Finset.univ : Finset (Fin good.card))
      ((Finset.univ.erase (0 : F)).image (algebraMap F K))
      (fun A =>
        if h : ∃ i j : Fin good.card, A = {i, j} then
          algebraMap F K (f (e h.choose) * f (e h.choose_spec.choose))
        else 0)
      (by
        intro A hA
        obtain ⟨i, j, _, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hA).2
        have hex : ∃ a b : Fin good.card, ({i, j} : Finset _) = {a, b} := ⟨i, j, rfl⟩
        rw [dif_pos hex]
        refine Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
          ⟨mul_ne_zero (hf_nz _) (hf_nz _), Finset.mem_univ _⟩))
      (by
        intro p _
        refine (Finset.card_le_card ?_).trans
          (chord_pairs_fixed_prod_le_two hgood4 γ
            (fun i => algebraMap F K (f (e i)))
            ((algebraMap F K).injective.comp (hf_inj.comp e.injective))
            (fun i => (map_ne_zero (algebraMap F K)).mpr (hf_nz _)) hmds_good p)
        intro A hA
        obtain ⟨hAp, hkey⟩ := Finset.mem_filter.mp hA
        obtain ⟨i, j, _, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hAp).2
        have hex : ∃ a b : Fin good.card, ({i, j} : Finset _) = {a, b} := ⟨i, j, rfl⟩
        rw [dif_pos hex] at hkey
        exact Finset.mem_filter.mpr ⟨hAp, hex.choose, hex.choose_spec.choose,
          hex.choose_spec.choose_spec, by rwa [map_mul] at hkey⟩)
    have hT_card : ((Finset.univ.erase (0 : F)).image (algebraMap F K)).card = Fintype.card F - 1 := by
      rw [Finset.card_image_of_injective _ (algebraMap F K).injective,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    rw [Finset.card_fin, hT_card] at hbound
    exact (Nat.choose_le_choose 2 hgood_card).trans hbound
  · have hn4 : n = 4 := by omega
    have hq_ge3 : 3 ≤ Fintype.card F := by
      have hcard := Fintype.card_le_of_injective pts hpts_inj
      simp only [Fintype.card_fin, Fintype.card_option] at hcard
      omega
    subst hn4; norm_num; omega

/-- Norm-one subgroup `U_{q+1} = {u ∈ L* | u^{q+1} = 1}` has cardinality at most `q + 1`. -/
theorem normOne_finset_card_le {L : Type u} [Field L] [DecidableEq L] (q : ℕ)
    (S : Finset L) (hS : ∀ u ∈ S, u ^ (q + 1) = 1) :
    S.card ≤ q + 1 := by
  let P : Polynomial L := Polynomial.X ^ (q + 1) - 1
  have hP_ne : P ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial L => p.coeff (q + 1)) h0
    simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_one] at this
  have hsub : S ⊆ P.roots.toFinset := fun u hu =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr (by simp [P, hS u hu]))
  calc S.card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ q + 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans ?_
        simp [Polynomial.natDegree_X_pow]

/-- **Theorem 3(2) (Imaginary chord obstruction):**
If `α ∈ L` satisfies `α^q ≠ α` and `α^(q^2) = α` (i.e., `α ∈ F_{q^2} \ F_q`), and projection
of `D(S)` (`|S| = n ≥ 4`) from a center `O` on the chord `D(α)D(α^q)` (allowing `O = D(α)`
or `O = D(α^q)`) yields an `[n, 3]_L` `MDS(3)` code, then `C(n, 2) ≤ 2(q + 1)`. -/
theorem thm3_imaginary_chord {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] [DecidableEq L] [Algebra F L] {n : ℕ} (hn : 4 ≤ n)
    (pts : Fin n → Option F) (hpts_inj : Function.Injective pts)
    (α : L) (hα_notF : α ^ Fintype.card F ≠ α)
    (hα_quad : α ^ (Fintype.card F ^ 2) = α)
    (O : Fin 4 → L) (hO_ne : O ≠ 0)
    (hO_chord : O ∈ Submodule.span L {twistedCubic (some α), twistedCubic (some (α ^ Fintype.card F))})
    (hproj : IsProjectedMds3 O (fun i => liftOpt (pts i))) :
    n.choose 2 ≤ 2 * (Fintype.card F + 1) := by
  set q := Fintype.card F
  have hsub_ne : α - α ^ q ≠ 0 := sub_ne_zero.mpr hα_notF.symm
  -- Apply `φ(t) = (t - α) / (t - α^q)` (or swap `α, α^q` if `O = D(α^q)`).
  have hswap_or : ∃ β : L, β ^ q ≠ β ∧ β ^ (q ^ 2) = β ∧
      O ∈ Submodule.span L {twistedCubic (some β), twistedCubic (some (β ^ q))} ∧
      ∀ s : L, O ≠ s • twistedCubic (some (β ^ q)) := by
    by_cases hO_aq : ∃ s : L, O = s • twistedCubic (some (α ^ q))
    · refine ⟨α ^ q, ?_, ?_, ?_, ?_⟩
      · rw [← pow_mul, ← sq, hα_quad]; exact hα_notF.symm
      · rw [← pow_mul, show q * q ^ 2 = q ^ 2 * q by ring, pow_mul, hα_quad]
      · rw [show (α ^ q) ^ q = α by rw [← pow_mul, ← sq, hα_quad]]
        simpa [Set.pair_comm] using hO_chord
      · intro s heq
        rw [show (α ^ q) ^ q = α by rw [← pow_mul, ← sq, hα_quad]] at heq
        obtain ⟨s0, hs0⟩ := hO_aq
        have hs_eq : s • twistedCubic (some α) = s0 • twistedCubic (some (α ^ q)) := heq.symm.trans hs0
        have h0 := congrFun hs_eq 0; have h1 := congrFun hs_eq 1
        simp only [Pi.smul_apply, smul_eq_mul, twistedCubic, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_one] at h0 h1
        have hs_ne : s0 ≠ 0 := fun h => hO_ne (by rw [hs0, h, zero_smul])
        rw [h0] at h1
        exact hα_notF (mul_left_cancel₀ hs_ne h1.symm)
    · push Not at hO_aq
      exact ⟨α, hα_notF, hα_quad, hO_chord, hO_aq⟩
  obtain ⟨β, hβ_notF, hβ_quad, hO_ch', hO_ne_bq⟩ := hswap_or
  have hβ_sub_ne : β - β ^ q ≠ 0 := sub_ne_zero.mpr hβ_notF.symm
  have hdet : (1 : L) * (-β ^ q) - (-β) * 1 ≠ 0 := by
    have : (1 : L) * (-β ^ q) - (-β) * 1 = β - β ^ q := by ring
    rwa [this]
  have hproj' := isProjectedMds3_sym3 1 (-β) 1 (-β ^ q) hdet O (fun i => liftOpt (pts i)) hproj
  set O' := (sym3Action 1 (-β) 1 (-β ^ q)).mulVec O
  -- Every `t ∈ Option F` maps to `some u` with `u ≠ 0` and `u^(q + 1) = 1`!
  have hmob_in_U : ∀ t : Option F, ∃ u : L,
      mobius 1 (-β) 1 (-β ^ q) (liftOpt t) = some u ∧ u ≠ 0 ∧ u ^ (q + 1) = 1 := by
    intro t
    cases t with
    | none =>
      refine ⟨1, by simp [mobius, liftOpt], one_ne_zero, one_pow _⟩
    | some x =>
      have hx_q : (algebraMap F L x) ^ q = algebraMap F L x := by
        rw [← map_pow, FiniteField.pow_card]
      have hx_ne_b : algebraMap F L x - β ≠ 0 := fun h0 => by
        have hxb : algebraMap F L x = β := sub_eq_zero.mp h0
        rw [← hxb] at hβ_notF; exact hβ_notF hx_q
      have hx_ne_bq : algebraMap F L x - β ^ q ≠ 0 := fun h0 => by
        have hxb : algebraMap F L x = β ^ q := sub_eq_zero.mp h0
        have := congrArg (· ^ q) hxb
        rw [hx_q, ← pow_mul, ← sq, hβ_quad] at this
        exact hβ_notF (hxb.symm.trans this)
      set u := (algebraMap F L x - β) / (algebraMap F L x - β ^ q)
      refine ⟨u, ?_, div_ne_zero hx_ne_b hx_ne_bq, ?_⟩
      · simp only [mobius, liftOpt, one_mul]
        have hden : algebraMap F L x + -β ^ q ≠ 0 := by simpa [sub_eq_add_neg] using hx_ne_bq
        rw [if_neg hden]
        congr 1; simp [u, sub_eq_add_neg]
      · obtain ⟨h, hp, hqc⟩ := FiniteField.card F (ringChar F)
        haveI : CharP F (ringChar F) := ringChar.charP F
        haveI : CharP L (ringChar F) := charP_of_injective_ringHom (algebraMap F L).injective _
        haveI : Fact (ringChar F).Prime := ⟨hp⟩
        have hfrob : ∀ y z : L, (y - z) ^ q = y ^ q - z ^ q := fun y z => by
          dsimp only [q]; rw [hqc, sub_pow_char_pow]
        have hu_q' : u ^ q = (algebraMap F L x - β ^ q) / (algebraMap F L x - β) := by
          dsimp only [u]
          rw [div_pow, hfrob, hfrob, hx_q, ← pow_mul, ← sq, hβ_quad]
        rw [pow_succ, hu_q']
        dsimp only [u]
        field_simp [hx_ne_b, hx_ne_bq]
  choose f hf_mob hf_nz hf_U using fun i : Fin n => hmob_in_U (pts i)
  have hf_inj : Function.Injective f := fun i j heq => by
    have h1 := hf_mob i; have h2 := hf_mob j
    rw [heq] at h1
    have hopt := mobius_injective 1 (-β) 1 (-β ^ q) hdet (h1.trans h2.symm)
    exact hpts_inj (liftOpt_injective hopt)
  -- Show `O'` scales to `![1, 0, 0, γ]` (allowing `γ = 0`!).
  have hO'_form : ∃ sc γ : L, sc ≠ 0 ∧ O' = sc • ![1, 0, 0, γ] := by
    rw [Submodule.mem_span_pair] at hO_ch'
    obtain ⟨c1, c2, hc12⟩ := hO_ch'
    have hc1 : c1 ≠ 0 := fun h0 => by
      subst h0; exact hO_ne_bq c2 (by simpa using hc12.symm)
    obtain ⟨s1, hs1, hs1_eq⟩ := sym3Action_twistedCubic 1 (-β) 1 (-β ^ q) hdet (some β)
    obtain ⟨s2, hs2, hs2_eq⟩ := sym3Action_twistedCubic 1 (-β) 1 (-β ^ q) hdet (some (β ^ q))
    have hm1 : mobius 1 (-β) 1 (-β ^ q) (some β) = some 0 := by
      simp [mobius, show β + -β ^ q ≠ 0 by simpa [sub_eq_add_neg] using hβ_sub_ne]
    have hm2 : mobius 1 (-β) 1 (-β ^ q) (some (β ^ q)) = none := by
      simp [mobius]
    rw [hm1] at hs1_eq; rw [hm2] at hs2_eq
    refine ⟨c1 * s1, (c2 * s2) / (c1 * s1), mul_ne_zero hc1 hs1, ?_⟩
    have hO'eq : O' = (c1 * s1) • twistedCubic (some 0) + (c2 * s2) • twistedCubic none := by
      dsimp only [O']; rw [← hc12, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        hs1_eq, hs2_eq, smul_smul, smul_smul]
    rw [hO'eq]; ext r; fin_cases r <;> simp [twistedCubic, mul_div_cancel₀ _ (mul_ne_zero hc1 hs1)]
  obtain ⟨scO, γ, hscO, hO'_eq⟩ := hO'_form
  let π0 : (Fin 4 → L) →ₗ[L] (Fin 3 → L) :=
    { toFun := fun v => ![v 1, v 2, v 3 - γ * v 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v => by ext i; fin_cases i <;> simp <;> ring }
  have hs0 : Function.Surjective π0 := fun w =>
    ⟨![0, w 0, w 1, w 2], by ext i; fin_cases i <;> simp [π0]⟩
  have hk0 : π0 O' = 0 := by rw [hO'_eq]; ext i; fin_cases i <;> (simp [π0]; try ring)
  have hO'_nz : O' ≠ 0 := fun h0 => by
    have := congrFun (h0.symm.trans hO'_eq) 0; simp at this; exact hscO this.symm
  obtain ⟨π, hsurj, hk, hmds3⟩ := hproj'
  obtain ⟨e, he⟩ := projection_unique_up_to_equiv O' hO'_nz π π0 hsurj hs0 hk hk0
  have hmds0 : IsMds3 (fun i : Fin n => ![f i, f i ^ 2, f i ^ 3 - γ]) := by
    have : (fun i : Fin n => ![f i, f i ^ 2, f i ^ 3 - γ]) =
        (fun i => e (π (twistedCubic (mobius 1 (-β) 1 (-β ^ q) (liftOpt (pts i)))))) := by
      ext i r
      rw [he, hf_mob i]
      fin_cases r <;> simp [π0, twistedCubic]
    rw [this]; exact isMdsL_comp_linearEquiv _ e hmds3
  -- Products of pairs in `range f` lie in `U = {u | u^(q+1) = 1}` of size `≤ q + 1`.
  set U : Finset L := ((Finset.univ : Finset (Fin n)).powersetCard 2).image (fun A =>
    if h : ∃ i j : Fin n, A = {i, j} then f h.choose * f h.choose_spec.choose else 1)
  have hU_card : U.card ≤ q + 1 := by
    apply normOne_finset_card_le q U
    intro u hu
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨i, j, _, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hA).2
    have hex : ∃ a b : Fin n, ({i, j} : Finset (Fin n)) = {a, b} := ⟨i, j, rfl⟩
    rw [dif_pos hex, mul_pow, hf_U, hf_U, one_mul]
  have hbound := card_powersetCard_two_le_two_mul
    (Finset.univ : Finset (Fin n)) U
    (fun A => if h : ∃ i j : Fin n, A = {i, j} then f h.choose * f h.choose_spec.choose else 1)
    (fun A hA => Finset.mem_image_of_mem _ hA)
    (fun p _ => by
      refine (Finset.card_le_card ?_).trans
        (chord_pairs_fixed_prod_le_two hn γ f hf_inj hf_nz hmds0 p)
      intro A hA
      obtain ⟨hAp, hkey⟩ := Finset.mem_filter.mp hA
      obtain ⟨i, j, _, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hAp).2
      have hex : ∃ a b : Fin n, ({i, j} : Finset (Fin n)) = {a, b} := ⟨i, j, rfl⟩
      rw [dif_pos hex] at hkey
      exact Finset.mem_filter.mpr ⟨hAp, hex.choose, hex.choose_spec.choose,
        hex.choose_spec.choose_spec, hkey⟩)
  rw [Finset.card_fin] at hbound
  omega

/-- **Theorem 3(3) (Rational tangent obstruction):**
If `O ∈ ℙ³(K) \ D(F)` lies on the tangent line to `D` at an `F`-rational point `D(t₀)`
and projection of `D(S)` (`|S| = n ≥ 4`) yields an `[n, 3]_K` `MDS(3)` code, then
`C(n - 1, 2) ≤ 2q`, and in characteristic `2`, `C(n - 1, 2) ≤ 2(q - 1)`. -/
theorem thm3_rational_tangent {F : Type u} {K : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [DecidableEq K] [Algebra F K] {n : ℕ} (hn : 4 ≤ n)
    (pts : Fin n → Option F) (hpts_inj : Function.Injective pts)
    (t₀ : Option F) (O : Fin 4 → K) (hO_ne : O ≠ 0)
    (hO_tan : ∀ (a b c d : F) (hdet : a * d - b * c ≠ 0), mobius a b c d t₀ = none →
      ∃ sc γ : K, sc ≠ 0 ∧
        (sym3Action (algebraMap F K a) (algebraMap F K b)
          (algebraMap F K c) (algebraMap F K d)).mulVec O = sc • ![0, 0, 1, γ])
    (hproj : IsProjectedMds3 O (fun i => liftOpt (pts i))) :
    (n - 1).choose 2 ≤ if ringChar F = 2 then 2 * (Fintype.card F - 1) else 2 * Fintype.card F := by
  obtain ⟨a, b, c, d, hdet, hm0⟩ := exists_mobius_to_infty t₀
  let aK := algebraMap F K a; let bK := algebraMap F K b
  let cK := algebraMap F K c; let dK := algebraMap F K d
  have hdetK : aK * dK - bK * cK ≠ 0 := by
    have : aK * dK - bK * cK = algebraMap F K (a * d - b * c) := by simp [aK, bK, cK, dK]
    rw [this]; exact (map_ne_zero (algebraMap F K)).mpr hdet
  have hmob_comm : ∀ t : Option F, mobius aK bK cK dK (liftOpt t) = liftOpt (mobius a b c d t) := by
    intro t; cases t with
    | none =>
      simp only [mobius, liftOpt]
      by_cases hc : c = 0
      · simp [hc, cK]
      · simp [hc, (map_ne_zero (algebraMap F K)).mpr hc, aK, cK]
    | some u =>
      simp only [mobius, liftOpt]
      have hcd_eq : cK * algebraMap F K u + dK = algebraMap F K (c * u + d) := by simp [cK, dK]
      by_cases hcd : c * u + d = 0
      · simp [hcd, hcd_eq]
      · have hcdK : cK * algebraMap F K u + dK ≠ 0 := by
          rw [hcd_eq]; exact (map_ne_zero (algebraMap F K)).mpr hcd
        simp [hcd, hcdK, aK, bK, cK, dK]
  have hproj' := isProjectedMds3_sym3 aK bK cK dK hdetK O (fun i => liftOpt (pts i)) hproj
  set pts' : Fin n → Option F := fun i => mobius a b c d (pts i)
  have hpts'_inj : Function.Injective pts' := (mobius_injective a b c d hdet).comp hpts_inj
  have hmob_pts : (fun i => mobius aK bK cK dK (liftOpt (pts i))) = (fun i => liftOpt (pts' i)) :=
    funext fun i => hmob_comm (pts i)
  rw [hmob_pts] at hproj'
  obtain ⟨scO, γ, hscO, hO'_eq⟩ := hO_tan a b c d hdet hm0
  set O' := (sym3Action aK bK cK dK).mulVec O
  let π0 : (Fin 4 → K) →ₗ[K] (Fin 3 → K) :=
    { toFun := fun v => ![v 0, v 1, v 3 - γ * v 2]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v => by ext i; fin_cases i <;> simp <;> ring }
  have hs0 : Function.Surjective π0 := fun w =>
    ⟨![w 0, w 1, 0, w 2], by ext i; fin_cases i <;> simp [π0]⟩
  have hk0 : π0 O' = 0 := by rw [hO'_eq]; ext i; fin_cases i <;> (simp [π0]; try ring)
  have hO'_nz : O' ≠ 0 := fun h0 => by
    have := congrFun (h0.symm.trans hO'_eq) 2; simp at this; exact hscO this.symm
  obtain ⟨π, hsurj, hk, hmds3⟩ := hproj'
  obtain ⟨e, he⟩ := projection_unique_up_to_equiv O' hO'_nz π π0 hsurj hs0 hk hk0
  have hmds0 : IsMds3 (fun i => π0 (twistedCubic (liftOpt (pts' i)))) := by
    have : (fun i => π0 (twistedCubic (liftOpt (pts' i)))) =
        (fun i => e (π (twistedCubic (liftOpt (pts' i))))) := funext fun i => (he _).symm
    rw [this]; exact isMdsL_comp_linearEquiv _ e hmds3
  set good := Finset.univ.filter (fun i : Fin n => pts' i ≠ none)
  have hbad_le : (Finset.univ.filter (fun i : Fin n => pts' i = none)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact hpts'_inj ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  have hgood_card : n - 1 ≤ good.card := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i => pts' i = none)
    rw [Finset.card_fin] at this
    change (Finset.univ.filter (fun i : Fin n => pts' i = none)).card + good.card = n at this
    omega
  have hgood_val : ∀ i : good, ∃ u : F, pts' i.1 = some u := fun i => by
    cases h : pts' i.1 with
    | none => exact absurd h (Finset.mem_filter.mp i.2).2
    | some u => exact ⟨u, rfl⟩
  choose f hf_eq using hgood_val
  have hf_inj : Function.Injective f := fun i j heq =>
    Subtype.ext (hpts'_inj (by rw [hf_eq i, hf_eq j, heq]))
  let eG : Fin good.card ≃ good := good.equivFin.symm
  have hmds_good : IsMds3 (fun i : Fin good.card =>
      ![1, algebraMap F K (f (eG i)),
        (algebraMap F K (f (eG i))) ^ 3 - γ * (algebraMap F K (f (eG i))) ^ 2]) := by
    have hcomp := isMdsL_comp_injective _ (fun i : Fin good.card => (eG i).1)
      (fun a b h => eG.injective (Subtype.ext h)) hmds0
    have hfun : (fun i : Fin good.card =>
        ![1, algebraMap F K (f (eG i)),
          (algebraMap F K (f (eG i))) ^ 3 - γ * (algebraMap F K (f (eG i))) ^ 2]) =
        (fun i => π0 (twistedCubic (liftOpt (pts' i)))) ∘ (fun i : Fin good.card => (eG i).1) := by
      ext i r
      change _ = π0 (twistedCubic (liftOpt (pts' (eG i).1))) r
      rw [hf_eq (eG i)]
      fin_cases r <;> simp [π0, twistedCubic, liftOpt]
    rwa [hfun]
  by_cases hgood4 : 4 ≤ good.card
  · by_cases hc2 : ringChar F = 2
    · rw [if_pos hc2]
      haveI : CharP F 2 := hc2 ▸ ringChar.charP F
      have hbound := card_powersetCard_two_le_two_mul
        (Finset.univ : Finset (Fin good.card))
        ((Finset.univ.erase (0 : F)).image (algebraMap F K))
        (fun A =>
          if h : ∃ i j : Fin good.card, A = {i, j} then
            algebraMap F K (f (eG h.choose) + f (eG h.choose_spec.choose))
          else 0)
        (by
          intro A hA
          have hAc := (Finset.mem_powersetCard.mp hA).2
          obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hAc
          have hex : ∃ a b : Fin good.card, ({i, j} : Finset _) = {a, b} := ⟨i, j, rfl⟩
          rw [dif_pos hex]
          have hne : hex.choose ≠ hex.choose_spec.choose := by
            intro he
            have hspec : ({i, j} : Finset _) = {hex.choose, hex.choose_spec.choose} :=
              hex.choose_spec.choose_spec
            have hpair : ({i, j} : Finset _) = {hex.choose} := by
              rw [← he] at hspec; simpa using hspec
            have : ({i, j} : Finset _).card = 1 := by rw [hpair]; simp
            omega
          have hsum_ne : f (eG hex.choose) + f (eG hex.choose_spec.choose) ≠ 0 := fun h0 => by
            have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
            have hfeq : f (eG hex.choose) = f (eG hex.choose_spec.choose) := by
              have := congrArg (· + f (eG hex.choose_spec.choose)) h0
              simp only [add_assoc, ← two_mul, h2, zero_mul, add_zero, zero_add] at this
              exact this
            exact hne (eG.injective (hf_inj hfeq))
          exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hsum_ne, Finset.mem_univ _⟩))
        (by
          intro s _
          refine (Finset.card_le_card ?_).trans
            (tangent_pairs_fixed_sum_le_two hgood4 γ
              (fun i => algebraMap F K (f (eG i)))
              ((algebraMap F K).injective.comp (hf_inj.comp eG.injective)) hmds_good s)
          intro A hA
          obtain ⟨hAp, hkey⟩ := Finset.mem_filter.mp hA
          obtain ⟨i, j, _, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hAp).2
          have hex : ∃ a b : Fin good.card, ({i, j} : Finset _) = {a, b} := ⟨i, j, rfl⟩
          rw [dif_pos hex] at hkey
          exact Finset.mem_filter.mpr ⟨hAp, hex.choose, hex.choose_spec.choose,
            hex.choose_spec.choose_spec, by rwa [map_add] at hkey⟩)
      have hT_card : ((Finset.univ.erase (0 : F)).image (algebraMap F K)).card = Fintype.card F - 1 := by
        rw [Finset.card_image_of_injective _ (algebraMap F K).injective,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      rw [Finset.card_fin, hT_card] at hbound
      exact (Nat.choose_le_choose 2 hgood_card).trans hbound
    · rw [if_neg hc2]
      have hbound := card_powersetCard_two_le_two_mul
        (Finset.univ : Finset (Fin good.card))
        ((Finset.univ : Finset F).image (algebraMap F K))
        (fun A =>
          if h : ∃ i j : Fin good.card, A = {i, j} then
            algebraMap F K (f (eG h.choose) + f (eG h.choose_spec.choose))
          else 0)
        (by
          intro A hA
          obtain ⟨i, j, _, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hA).2
          have hex : ∃ a b : Fin good.card, ({i, j} : Finset _) = {a, b} := ⟨i, j, rfl⟩
          rw [dif_pos hex]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
        (by
          intro s _
          refine (Finset.card_le_card ?_).trans
            (tangent_pairs_fixed_sum_le_two hgood4 γ
              (fun i => algebraMap F K (f (eG i)))
              ((algebraMap F K).injective.comp (hf_inj.comp eG.injective)) hmds_good s)
          intro A hA
          obtain ⟨hAp, hkey⟩ := Finset.mem_filter.mp hA
          obtain ⟨i, j, _, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hAp).2
          have hex : ∃ a b : Fin good.card, ({i, j} : Finset _) = {a, b} := ⟨i, j, rfl⟩
          rw [dif_pos hex] at hkey
          exact Finset.mem_filter.mpr ⟨hAp, hex.choose, hex.choose_spec.choose,
            hex.choose_spec.choose_spec, by rwa [map_add] at hkey⟩)
      have hT_card : ((Finset.univ : Finset F).image (algebraMap F K)).card = Fintype.card F := by
        rw [Finset.card_image_of_injective _ (algebraMap F K).injective, Finset.card_univ]
      rw [Finset.card_fin, hT_card] at hbound
      exact (Nat.choose_le_choose 2 hgood_card).trans hbound
  · have hn4 : n = 4 := by omega
    have hq_ge3 : 3 ≤ Fintype.card F := by
      have hcard := Fintype.card_le_of_injective pts hpts_inj
      simp only [Fintype.card_fin, Fintype.card_option] at hcard
      omega
    subst hn4
    split_ifs <;> (norm_num; omega)

/-- **Theorem 3(4) (Odd-`q` conjugate-tangent obstruction):**
When `q = |F|` is odd, `α ∈ L` satisfies `α^q ≠ α` and `α^(q^2) = α`, and `O ≠ D(α)` lies on
the tangent line at `D(α)`, then `2 * n ≤ q + 5` (i.e., `n ≤ (q + 5)/2`).
(When `O = D(α)`, `thm3_imaginary_chord` gives `C(n, 2) ≤ 2(q + 1)`.) -/
theorem thm3_odd_conjugate_tangent {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] [DecidableEq L] [Algebra F L] {n : ℕ} (hn : 4 ≤ n)
    (hodd : Odd (Fintype.card F))
    (pts : Fin n → Option F) (hpts_inj : Function.Injective pts)
    (α : L) (hα_notF : α ^ Fintype.card F ≠ α)
    (hα_quad : α ^ (Fintype.card F ^ 2) = α)
    (O : Fin 4 → L) (hO_ne : O ≠ 0)
    (hO_tan : ∃ sc γ : L, sc ≠ 0 ∧
      (sym3Action 1 (-α ^ Fintype.card F) 1 (-α)).mulVec O = sc • ![0, 0, 1, γ])
    (hproj : IsProjectedMds3 O (fun i => liftOpt (pts i))) :
    2 * n ≤ Fintype.card F + 5 := by
  set q := Fintype.card F
  have hdet : (1 : L) * (-α) - (-α ^ q) * 1 ≠ 0 := by
    have : (1 : L) * (-α) - (-α ^ q) * 1 = α ^ q - α := by ring
    rw [this]; exact sub_ne_zero.mpr hα_notF
  have hproj' := isProjectedMds3_sym3 1 (-α ^ q) 1 (-α) hdet O (fun i => liftOpt (pts i)) hproj
  set O' := (sym3Action 1 (-α ^ q) 1 (-α)).mulVec O
  obtain ⟨scO, γ, hscO, hO'_eq⟩ := hO_tan
  obtain ⟨h, hp, hqc⟩ := FiniteField.card F (ringChar F)
  haveI : CharP F (ringChar F) := ringChar.charP F
  haveI : CharP L (ringChar F) := charP_of_injective_ringHom (algebraMap F L).injective _
  haveI : Fact (ringChar F).Prime := ⟨hp⟩
  have h2_ne : (2 : L) ≠ 0 := by
    intro h2
    have h2F : (2 : F) = 0 := (algebraMap F L).injective (by rw [map_ofNat, map_zero, h2])
    have hdvd2 : ringChar F ∣ 2 := (CharP.cast_eq_zero_iff F (ringChar F) 2).mp h2F
    have hrc2 : ringChar F = 2 :=
      (Nat.prime_two.eq_one_or_self_of_dvd (ringChar F) hdvd2).resolve_left hp.ne_one
    have hev : Even q := by
      have hq2 : q = 2 ^ h.1 := by change Fintype.card F = 2 ^ h.1; rwa [hrc2] at hqc
      rw [hq2]
      exact ⟨2 ^ (h.1 - 1), by
        rw [← two_mul, ← pow_succ', show h.1 - 1 + 1 = h.1 by have := h.2; omega]⟩
    exact Nat.not_even_iff_odd.mpr hodd hev
  have hfrob : ∀ y z : L, (y - z) ^ q = y ^ q - z ^ q := fun y z => by
    dsimp only [q]; rw [hqc, sub_pow_char_pow]
  -- Every `t ∈ Option F` maps to `some u` with `u ≠ 0` and `u^(q + 1) = 1`.
  have hmob_in_U : ∀ t : Option F, ∃ u : L,
      mobius 1 (-α ^ q) 1 (-α) (liftOpt t) = some u ∧ u ≠ 0 ∧ u ^ (q + 1) = 1 := by
    intro t; cases t with
    | none => exact ⟨1, by simp [mobius, liftOpt], one_ne_zero, one_pow _⟩
    | some x =>
      have hx_q : (algebraMap F L x) ^ q = algebraMap F L x := by
        rw [← map_pow, FiniteField.pow_card]
      have hx_ne_a : algebraMap F L x - α ≠ 0 := fun h0 => by
        have := sub_eq_zero.mp h0; rw [← this] at hα_notF; exact hα_notF hx_q
      have hx_ne_aq : algebraMap F L x - α ^ q ≠ 0 := fun h0 => by
        have hxb := sub_eq_zero.mp h0
        have := congrArg (· ^ q) hxb
        rw [hx_q, ← pow_mul, ← sq, hα_quad] at this
        exact hα_notF (hxb.symm.trans this)
      set u := (algebraMap F L x - α ^ q) / (algebraMap F L x - α)
      refine ⟨u, ?_, div_ne_zero hx_ne_aq hx_ne_a, ?_⟩
      · simp only [mobius, liftOpt, one_mul]
        rw [if_neg (by simpa [sub_eq_add_neg] using hx_ne_a)]
        congr 1; simp [u, sub_eq_add_neg]
      · rw [pow_succ]
        have hu_q : u ^ q = (algebraMap F L x - α) / (algebraMap F L x - α ^ q) := by
          dsimp only [u]; rw [div_pow, hfrob, hfrob, hx_q, ← pow_mul, ← sq, hα_quad]
        rw [hu_q]; dsimp only [u]; field_simp [hx_ne_a, hx_ne_aq]
  choose f hf_mob hf_nz hf_U using fun i : Fin n => hmob_in_U (pts i)
  have hf_inj : Function.Injective f := fun i j heq => by
    have h1 := hf_mob i; have h2 := hf_mob j
    rw [heq] at h1
    exact hpts_inj (liftOpt_injective (mobius_injective 1 (-α ^ q) 1 (-α) hdet (h1.trans h2.symm)))
  let π0 : (Fin 4 → L) →ₗ[L] (Fin 3 → L) :=
    { toFun := fun v => ![v 0, v 1, v 3 - γ * v 2]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v => by ext i; fin_cases i <;> simp <;> ring }
  have hs0 : Function.Surjective π0 := fun w =>
    ⟨![w 0, w 1, 0, w 2], by ext i; fin_cases i <;> simp [π0]⟩
  have hk0 : π0 O' = 0 := by rw [hO'_eq]; ext i; fin_cases i <;> (simp [π0]; try ring)
  have hO'_nz : O' ≠ 0 := fun h0 => by
    have := congrFun (h0.symm.trans hO'_eq) 2; simp at this; exact hscO this.symm
  obtain ⟨π, hsurj, hk, hmds3⟩ := hproj'
  obtain ⟨e, he⟩ := projection_unique_up_to_equiv O' hO'_nz π π0 hsurj hs0 hk hk0
  have hmds0 : IsMds3 (fun i : Fin n => ![1, f i, f i ^ 3 - γ * f i ^ 2]) := by
    have : (fun i : Fin n => ![1, f i, f i ^ 3 - γ * f i ^ 2]) =
        (fun i => e (π (twistedCubic (mobius 1 (-α ^ q) 1 (-α) (liftOpt (pts i)))))) := by
      ext i r; rw [he, hf_mob i]; fin_cases r <;> simp [π0, twistedCubic]
    rw [this]; exact isMdsL_comp_linearEquiv _ e hmds3
  -- At most 2 antipodal pairs `{i, j}` with `f i + f j = 0` exist in `Fin n`!
  set antipodes := ((Finset.univ : Finset (Fin n)).powersetCard 2).filter
    (fun A => ∃ i j, A = {i, j} ∧ f i + f j = 0)
  have hanti_le : antipodes.card ≤ 2 := tangent_pairs_fixed_sum_le_two hn γ f hf_inj hmds0 0
  -- Form `S_union = {f i, -f i : i ∈ Fin n} ⊆ U_{q+1}`. Every element of `S_union` satisfies `u^(q+1) = 1`.
  set S_pos := Finset.univ.image f
  set S_neg := S_pos.image (fun x => -x)
  set S_union := S_pos ∪ S_neg
  have hU_le : S_union.card ≤ q + 1 := by
    apply normOne_finset_card_le q S_union
    intro u hu
    rcases Finset.mem_union.mp hu with h1 | h2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1; exact hf_U i
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      have hev : Even (q + 1) := hodd.add_one
      rw [hev.neg_pow, hf_U i]
  -- Inclusion-exclusion: `|S_pos ∪ S_neg| = |S_pos| + |S_neg| - |S_pos ∩ S_neg| = 2n - 2 * antipodes.card`!
  have hpos_card : S_pos.card = n := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hneg_card : S_neg.card = n := by
    rw [Finset.card_image_of_injective _ neg_injective, hpos_card]
  have hinter_card : (S_pos ∩ S_neg).card = 2 * antipodes.card := by
    have hinter_eq : S_pos ∩ S_neg =
        ((Finset.univ : Finset (Fin n)).filter (fun i => ∃ j : Fin n, f i + f j = 0)).image f := by
      ext u
      simp only [Finset.mem_inter, S_pos, S_neg, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_filter]
      constructor
      · rintro ⟨⟨i, rfl⟩, ⟨_, ⟨j, rfl⟩, hji⟩⟩
        exact ⟨i, ⟨j, by linear_combination -hji⟩, rfl⟩
      · rintro ⟨i, ⟨j, hij⟩, rfl⟩
        exact ⟨⟨i, rfl⟩, ⟨f j, ⟨j, rfl⟩, by linear_combination -hij⟩⟩
    rw [hinter_eq, Finset.card_image_of_injective _ hf_inj]
    -- Double-count incidences `(i, A)` with `i ∈ A`, `A ∈ antipodes`.
    have hsum : ∑ A ∈ antipodes, A.card =
        ((Finset.univ : Finset (Fin n)).filter (fun i => ∃ j : Fin n, f i + f j = 0)).card := by
      have hdisj : (antipodes : Set (Finset (Fin n))).PairwiseDisjoint id := by
        intro A1 h1 A2 h2 hne
        change Disjoint A1 A2
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨i1, j1, rfl, hs1⟩ := (Finset.mem_filter.mp h1).2
        obtain ⟨i2, j2, rfl, hs2⟩ := (Finset.mem_filter.mp h2).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        apply hne
        rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
        · rw [hf_inj (by linear_combination hs1 - hs2 : f j1 = f j2)]
        · rw [hf_inj (by linear_combination hs1 - hs2 : f j1 = f i2), Finset.pair_comm]
        · rw [hf_inj (by linear_combination hs1 - hs2 : f i1 = f j2), Finset.pair_comm]
        · rw [hf_inj (by linear_combination hs1 - hs2 : f i1 = f i2)]
      have hbi := Finset.card_biUnion hdisj
      simp only [id_eq] at hbi
      rw [← hbi]
      congr 1; ext i
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_filter, Finset.mem_univ, true_and, antipodes,
        Finset.mem_powersetCard]
      constructor
      · rintro ⟨A, ⟨_, a, b, rfl, hab⟩, hi⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ⟨b, hab⟩
        · exact ⟨a, by linear_combination hab⟩
      · rintro ⟨j, hij⟩
        have hne : i ≠ j := by
          intro he; subst he
          have : (2 : L) * f i = 0 := by linear_combination hij
          exact (mul_eq_zero.mp this).elim h2_ne (hf_nz i)
        exact ⟨{i, j}, ⟨⟨Finset.subset_univ _, Finset.card_pair hne⟩, i, j, rfl, hij⟩, by simp⟩
    have hcard_two : ∑ A ∈ antipodes, A.card = 2 * antipodes.card := by
      rw [Finset.sum_congr rfl fun A hA => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2,
          Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hu_eq := Finset.card_union_add_card_inter S_pos S_neg
  change S_union.card + (S_pos ∩ S_neg).card = S_pos.card + S_neg.card at hu_eq
  omega

/-- Quartic field-size barrier for quadratic extensions `Q = q^2` in cases (1)–(3) of Theorem 3:
whenever `C(n - 1, 2) ≤ 2q`, `Q = q^2` satisfies `((n - 1) * (n - 2))^2 ≤ 16 * Q`! -/
theorem thm3_quadratic_ext_quartic_lower_bound {n q Q : ℕ} (hQ : Q = q ^ 2)
    (h : (n - 1).choose 2 ≤ 2 * q) :
    ((n - 1) * (n - 2)) ^ 2 ≤ 16 * Q := by
  have h1 : (n - 1) * (n - 2) ≤ 4 * q := by
    have hch := Nat.choose_two_right (n - 1)
    rw [show n - 1 - 1 = n - 2 by omega] at hch
    have hdvd : 2 ∣ (n - 1) * (n - 2) :=
      even_iff_two_dvd.mp (by
        have := Nat.even_mul_pred_self (n - 1)
        rwa [show n - 1 - 1 = n - 2 by omega] at this)
    rw [hch] at h
    have := Nat.mul_le_mul_left 2 h
    rw [Nat.mul_div_cancel' hdvd] at this
    nlinarith
  rw [hQ]
  calc ((n - 1) * (n - 2)) ^ 2
      = ((n - 1) * (n - 2)) * ((n - 1) * (n - 2)) := sq _
    _ ≤ (4 * q) * (4 * q) := Nat.mul_le_mul h1 h1
    _ = 16 * q ^ 2 := by ring

end Theorem3

end InfoTheory.PaperProofs.HigherOrderMds3Bounds

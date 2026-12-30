import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.Basic

/-!
# Section III (Part 4): Exact Stabilizer Classification

Formalizes **Lemma 4 (`lem:stabilizer`)**:
For `t = r + 1 ≥ 3` (i.e. `r ≥ 2`), `0 < dim U`, and `z ∈ (0, 1)`, the stabilizer
`Stab(Q_z) = {A ∈ GL_r(𝔽) : A_* Q_z = Q_z}` consists precisely of the linear automorphisms
induced on `D = U^t / diag(U) ≅ U^r` by permuting the `t` coordinates and multiplying by a
uniform nonzero scalar `α ∈ 𝔽ˣ`. In particular, `|Stab(Q_z)| = (q - 1) t!`.
-/

open scoped BigOperators Classical
open Finset

namespace InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve

noncomputable section

section Stabilizer

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]

local instance instFintypeOfFiniteStab {α : Type*} [Finite α] : Fintype α := Fintype.ofFinite α

/-- Right action of a matrix `A : Matrix (Fin r) (Fin r) 𝔽` on `U^r`:
`(v A)_j = ∑ i, A i j • v i`. -/
def matRightActU {b r : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (A : Matrix (Fin r) (Fin r) 𝔽) : (Fin r → U) →ₗ[𝔽] (Fin r → U) where
  toFun v j := ∑ i : Fin r, A i j • v i
  map_add' v w := by ext j k; simp [smul_add, Finset.sum_add_distrib]
  map_smul' c v := by ext j k; simp [smul_comm c, Finset.smul_sum]

/-- Right action of `A ∈ GL_r(𝔽)` on `U^r` as a linear equivalence. -/
def glRightActU {b r : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (A : Matrix.GeneralLinearGroup (Fin r) 𝔽) : (Fin r → U) ≃ₗ[𝔽] (Fin r → U) :=
  LinearEquiv.ofLinear (matRightActU U A.1) (matRightActU U (A⁻¹).1)
    (by
      apply LinearMap.ext; intro v; funext j; apply Subtype.ext; funext k
      have hmul : (A⁻¹).1 * A.1 = 1 := congr_arg Units.val (inv_mul_cancel A)
      simp only [LinearMap.comp_apply, LinearMap.id_apply, matRightActU, LinearMap.coe_mk,
        AddHom.coe_mk]
      change (∑ i : Fin r, A.1 i j • ∑ l : Fin r, (A⁻¹).1 l i • v l).1 k = (v j).1 k
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ l : Fin r, ∑ i : Fin r, A.1 i j * ((A⁻¹).1 l i * (v l).1 k) =
          (((A⁻¹).1 * A.1) l j) * (v l).1 k := by
        intro l
        rw [Matrix.mul_apply, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _; ring
      simp_rw [hterm, hmul, Matrix.one_apply]
      simp)
    (by
      apply LinearMap.ext; intro v; funext j; apply Subtype.ext; funext k
      have hmul : A.1 * (A⁻¹).1 = 1 := congr_arg Units.val (mul_inv_cancel A)
      simp only [LinearMap.comp_apply, LinearMap.id_apply, matRightActU, LinearMap.coe_mk,
        AddHom.coe_mk]
      change (∑ i : Fin r, (A⁻¹).1 i j • ∑ l : Fin r, A.1 l i • v l).1 k = (v j).1 k
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ l : Fin r, ∑ i : Fin r, (A⁻¹).1 i j * (A.1 l i * (v l).1 k) =
          ((A.1 * (A⁻¹).1) l j) * (v l).1 k := by
        intro l
        rw [Matrix.mul_apply, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _; ring
      simp_rw [hterm, hmul, Matrix.one_apply]
      simp)

/-- Right action of `A ∈ GL_r(𝔽)` on `D = QuotD U (r + 1)` transported via `quotDEquiv U r`. -/
def glRightActD {b r : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (A : Matrix.GeneralLinearGroup (Fin r) 𝔽) : QuotD U (r + 1) ≃ₗ[𝔽] QuotD U (r + 1) :=
  (quotDEquiv U r).trans ((glRightActU U A).trans (quotDEquiv U r).symm)

/-- The stabilizer `Stab(Q_z) = {A ∈ GL_r(𝔽) : A_* Q_z = Q_z}`. -/
def stabQ {b r : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (z : ℝ) :
    Finset (Matrix.GeneralLinearGroup (Fin r) 𝔽) :=
  univ.filter fun A =>
    pushforward (glRightActD U A) (minorityTilt U (r + 1) z) = minorityTilt U (r + 1) z

/-- Linear map on `D = U^{r+1} / diag(U)` induced by `(α, π) ∈ 𝔽ˣ × S_{r+1}`. -/
def permScaleMap {b r : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (α : 𝔽ˣ) (π : Equiv.Perm (Fin (r + 1))) : QuotD U (r + 1) →ₗ[𝔽] QuotD U (r + 1) :=
  Submodule.liftQ (diagSubmodule U (r + 1))
    ((Submodule.mkQ (diagSubmodule U (r + 1))).comp
      ({ toFun := fun x i => (α : 𝔽) • x (π.symm i)
         map_add' := fun x y => by funext i; apply Subtype.ext; funext j; simp [smul_add]
         map_smul' := fun c x => by
           funext i; apply Subtype.ext; funext j
           simp only [Pi.smul_apply, SetLike.val_smul, smul_eq_mul, RingHom.id_apply]; ring } :
        (Fin (r + 1) → U) →ₗ[𝔽] (Fin (r + 1) → U)))
    (by
      rintro x ⟨u, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
      exact ⟨(α : 𝔽) • u, rfl⟩)

/-- Linear automorphism of `D = U^{r+1} / diag(U)` induced by `(α, π) ∈ 𝔽ˣ × S_{r+1}`:
`[x_1, ..., x_t] ↦ [α x_{π⁻¹(1)}, ..., α x_{π⁻¹(t)}]`. -/
def permScaleAutD {b r : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (α : 𝔽ˣ) (π : Equiv.Perm (Fin (r + 1))) : QuotD U (r + 1) ≃ₗ[𝔽] QuotD U (r + 1) :=
  LinearEquiv.ofLinear (permScaleMap U α π) (permScaleMap U α⁻¹ π⁻¹)
    (by
      apply LinearMap.ext; intro v
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      change Submodule.Quotient.mk (fun i => (α : 𝔽) • (((α⁻¹ : 𝔽ˣ) : 𝔽) • x (π (π.symm i)))) =
        Submodule.Quotient.mk x
      congr 1; funext i; simp [smul_smul])
    (by
      apply LinearMap.ext; intro v
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      change Submodule.Quotient.mk (fun i => ((α⁻¹ : 𝔽ˣ) : 𝔽) • ((α : 𝔽) • x (π.symm (π i)))) =
        Submodule.Quotient.mk x
      congr 1; funext i; simp [smul_smul])

/-- Explicit matrix in `GL_r(𝔽)` corresponding to `(α, π) ∈ 𝔽ˣ × S_{r+1}`. -/
def permScaleMat {r : ℕ} (α : 𝔽ˣ) (π : Equiv.Perm (Fin (r + 1))) :
    Matrix (Fin r) (Fin r) 𝔽 :=
  fun i j =>
    (α : 𝔽) * ((if π.symm j.castSucc = i.castSucc then (1 : 𝔽) else 0) -
               (if π.symm (Fin.last r) = i.castSucc then (1 : 𝔽) else 0))

/-- Action of `permScaleMat α π` on `U^r` agrees with `permScaleAutD U α π` via `quotDEquiv U r`. -/
lemma quotDEquiv_permScaleAutD {b r : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (α : 𝔽ˣ) (π : Equiv.Perm (Fin (r + 1))) (v : QuotD U (r + 1)) :
    quotDEquiv U r (permScaleAutD U α π v) = matRightActU U (permScaleMat α π) (quotDEquiv U r v) := by
  have hv : v = Submodule.Quotient.mk (canonicalRep U r v) := (mk_canonicalRep U r v).symm
  conv_lhs => rw [hv]
  funext j
  change (α : 𝔽) • canonicalRep U r v (π.symm j.castSucc) -
      (α : 𝔽) • canonicalRep U r v (π.symm (Fin.last r)) =
    ∑ i : Fin r, permScaleMat α π i j • quotDEquiv U r v i
  have hsnoc : ∀ k : Fin (r + 1), canonicalRep U r v k =
      ∑ i : Fin r, (if k = i.castSucc then (1 : 𝔽) else 0) • quotDEquiv U r v i := by
    intro k
    rcases Fin.eq_castSucc_or_eq_last k with ⟨i₀, rfl⟩ | rfl
    · rw [Finset.sum_eq_single i₀]
      · simp [canonicalRep, Fin.snoc_castSucc]
      · intro i _ hne
        have : i₀.castSucc ≠ i.castSucc := fun h => hne (Fin.castSucc_injective r h).symm
        simp [this]
      · intro h; exact absurd (mem_univ _) h
    · simp [canonicalRep, Fin.snoc_last, (Fin.castSucc_ne_last _).symm]
  rw [hsnoc (π.symm j.castSucc), hsnoc (π.symm (Fin.last r)),
      Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [permScaleMat, smul_smul, ← sub_smul]
  congr 1; ring

/-- `permScaleMat α π` is invertible with inverse `permScaleMat α⁻¹ π⁻¹`. -/
def permScaleGL {r : ℕ} (α : 𝔽ˣ) (π : Equiv.Perm (Fin (r + 1))) :
    Matrix.GeneralLinearGroup (Fin r) 𝔽 where
  val := permScaleMat α π
  inv := permScaleMat α⁻¹ π⁻¹
  val_inv := by
    let U1 : Submodule 𝔽 (Fin 1 → 𝔽) := ⊤
    have hcomp2 : ∀ v : QuotD U1 (r + 1),
        matRightActU U1 (permScaleMat α⁻¹ π⁻¹)
          (matRightActU U1 (permScaleMat α π) (quotDEquiv U1 r v)) =
        quotDEquiv U1 r v := by
      intro v
      rw [← quotDEquiv_permScaleAutD, ← quotDEquiv_permScaleAutD]
      congr 1
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      change Submodule.Quotient.mk (fun i => ((α⁻¹ : 𝔽ˣ) : 𝔽) • ((α : 𝔽) • x (π.symm (π i)))) =
        Submodule.Quotient.mk x
      congr 1; funext i; simp [smul_smul]
    ext l j
    let u1 : U1 := ⟨fun _ => 1, Submodule.mem_top⟩
    let v0 : Fin r → U1 := fun i => if i = l then u1 else 0
    have h2 := congr_arg (fun f : Fin r → U1 => (f j).1 0)
      (hcomp2 ((quotDEquiv U1 r).symm v0))
    simp only [LinearEquiv.apply_symm_apply, matRightActU, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h2
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hlhs2 : ∑ i : Fin r, permScaleMat α⁻¹ π⁻¹ i j * ∑ k : Fin r, permScaleMat α π k i * (v0 k).1 0 =
        ∑ i : Fin r, permScaleMat α π l i * permScaleMat α⁻¹ π⁻¹ i j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single l]
      · simp [v0, u1, mul_comm]
      · intro k _ hkl; simp [v0, hkl]
      · intro h0; exact absurd (mem_univ _) h0
    rw [hlhs2] at h2
    by_cases hlj : l = j
    · subst hlj; simp [v0, u1] at h2 ⊢; exact h2
    · simp [v0, hlj, Ne.symm hlj] at h2 ⊢; exact h2
  inv_val := by
    let U1 : Submodule 𝔽 (Fin 1 → 𝔽) := ⊤
    have hcomp : ∀ v : QuotD U1 (r + 1),
        matRightActU U1 (permScaleMat α π)
          (matRightActU U1 (permScaleMat α⁻¹ π⁻¹) (quotDEquiv U1 r v)) =
        quotDEquiv U1 r v := by
      intro v
      rw [← quotDEquiv_permScaleAutD, ← quotDEquiv_permScaleAutD]
      congr 1
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      change Submodule.Quotient.mk (fun i => (α : 𝔽) • (((α⁻¹ : 𝔽ˣ) : 𝔽) • x (π (π.symm i)))) =
        Submodule.Quotient.mk x
      congr 1; funext i; simp [smul_smul]
    ext l j
    let u1 : U1 := ⟨fun _ => 1, Submodule.mem_top⟩
    let v0 : Fin r → U1 := fun i => if i = l then u1 else 0
    have h := congr_arg (fun f : Fin r → U1 => (f j).1 0)
      (hcomp ((quotDEquiv U1 r).symm v0))
    simp only [LinearEquiv.apply_symm_apply, matRightActU, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hlhs : ∑ i : Fin r, permScaleMat α π i j * ∑ k : Fin r, permScaleMat α⁻¹ π⁻¹ k i * (v0 k).1 0 =
        ∑ i : Fin r, permScaleMat α⁻¹ π⁻¹ l i * permScaleMat α π i j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single l]
      · simp [v0, u1, mul_comm]
      · intro k _ hkl; simp [v0, hkl]
      · intro h0; exact absurd (mem_univ _) h0
    rw [hlhs] at h
    by_cases hlj : l = j
    · subst hlj; simp [v0, u1] at h ⊢; exact h
    · simp [v0, hlj, Ne.symm hlj] at h ⊢; exact h

lemma glRightActD_permScaleGL {b r : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (α : 𝔽ˣ) (π : Equiv.Perm (Fin (r + 1))) (v : QuotD U (r + 1)) :
    glRightActD U (permScaleGL α π) v = permScaleAutD U α π v := by
  apply (quotDEquiv U r).injective
  rw [quotDEquiv_permScaleAutD]
  simp [glRightActD, glRightActU, permScaleGL]

/-- `permScaleAutD U α π` preserves `minorityCost`. -/
lemma minorityCost_permScaleAutD {b r : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (α : 𝔽ˣ) (π : Equiv.Perm (Fin (r + 1))) (v : QuotD U (r + 1)) :
    minorityCost (permScaleAutD U α π v) = minorityCost v := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  change tupleMinorityCost (fun i => ((α : 𝔽) • x (π.symm i)).1) =
    tupleMinorityCost (fun i => (x i).1)
  unfold tupleMinorityCost
  apply le_antisymm
  · rw [Finset.inf'_le_iff]
    obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_inf' univ_nonempty
      (fun y : Fin b → 𝔽 => ∑ i : Fin (r + 1), hammingDist (x i).1 y)
    refine ⟨(α : 𝔽) • y, mem_univ _, ?_⟩
    rw [hy]
    apply le_of_eq
    have h1 : ∀ i : Fin (r + 1),
        hammingDist ((α : 𝔽) • (x (π.symm i)).1) ((α : 𝔽) • y) = hammingDist (x (π.symm i)).1 y := by
      intro i
      unfold hammingDist
      rw [← smul_sub, hammingWt_smul α.ne_zero]
    simp_rw [SetLike.val_smul, h1]
    exact Equiv.sum_comp π.symm (fun i => hammingDist (x i).1 y)
  · rw [Finset.inf'_le_iff]
    obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_inf' univ_nonempty
      (fun y : Fin b → 𝔽 => ∑ i : Fin (r + 1), hammingDist ((α : 𝔽) • x (π.symm i)).1 y)
    refine ⟨((α⁻¹ : 𝔽ˣ) : 𝔽) • y, mem_univ _, ?_⟩
    rw [hy]
    apply le_of_eq
    have h1 : ∀ i : Fin (r + 1),
        hammingDist (x i).1 (((α⁻¹ : 𝔽ˣ) : 𝔽) • y) = hammingDist ((α : 𝔽) • x i).1 y := by
      intro i
      unfold hammingDist
      rw [← hammingWt_smul α.ne_zero, smul_sub, smul_smul, Units.mul_inv, one_smul]
      rfl
    simp_rw [SetLike.val_smul, h1]
    exact (Equiv.sum_comp π.symm (fun i => hammingDist ((α : 𝔽) • x i).1 y)).symm

/-- **Lemma 4 (`lem:stabilizer`)**: Exact Stabilizer Classification.
For `r ≥ 2` (`t = r + 1 ≥ 3`), `0 < dim U`, and `z ∈ (0, 1)`, `Stab(Q_z)` is precisely the
image of the injective map `permScaleGL : 𝔽ˣ × S_{r+1} → GL_r(𝔽)`, and
`|Stab(Q_z)| = (q - 1) (r + 1)!`. -/
theorem lem_stabilizer {b r : ℕ} (hr : 2 ≤ r) (U : Submodule 𝔽 (Fin b → 𝔽))
    (hd : 0 < Module.finrank 𝔽 U) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    (∀ A : Matrix.GeneralLinearGroup (Fin r) 𝔽,
      A ∈ stabQ (r := r) U z ↔ ∃ (α : 𝔽ˣ) (π : Equiv.Perm (Fin (r + 1))), A = permScaleGL α π) ∧
    (stabQ (r := r) U z).card = (Fintype.card 𝔽 - 1) * Nat.factorial (r + 1) := by
  -- Pick a nonzero codeword `u₀ ∈ U`
  have hex_nz : ∃ u₀ : U, u₀ ≠ 0 := by
    by_contra h; push Not at h
    have hbot : U = ⊥ := by
      ext x; simp only [Submodule.mem_bot]
      exact ⟨fun hx => congr_arg Subtype.val (h ⟨x, hx⟩), fun h0 => h0 ▸ U.zero_mem⟩
    rw [hbot, finrank_bot] at hd; omega
  obtain ⟨u₀, hu₀⟩ := hex_nz
  have hwt_u0 : 0 < hammingWt u₀.1 := by
    by_contra h0
    have : hammingWt u₀.1 = 0 := by omega
    rw [hammingWt_eq_zero_iff] at this
    exact hu₀ (Subtype.ext this)
  -- Helper: `A ∈ stabQ U z ↔ ∀ v, minorityCost (glRightActD U A v) = minorityCost v`
  have hstab_iff_w : ∀ A : Matrix.GeneralLinearGroup (Fin r) 𝔽,
      A ∈ stabQ U z ↔ ∀ v : QuotD U (r + 1), minorityCost (glRightActD U A v) = minorityCost v := by
    intro A
    unfold stabQ
    simp only [mem_filter, mem_univ, true_and]
    have hPpos := P_poly_pos U (r + 1) hz0
    have hpf : ∀ v : QuotD U (r + 1),
        pushforward (glRightActD U A) (minorityTilt U (r + 1) z) (glRightActD U A v) =
          minorityTilt U (r + 1) z v := by
      intro v
      unfold pushforward
      have : univ.filter (fun x => glRightActD U A x = glRightActD U A v) = {v} := by
        ext x; simp [(glRightActD U A).injective.eq_iff]
      rw [this, Finset.sum_singleton]
    constructor
    · intro hEq v
      have hv := congr_fun hEq (glRightActD U A v)
      rw [hpf v] at hv
      unfold minorityTilt at hv
      have hpow : z ^ minorityCost v = z ^ minorityCost (glRightActD U A v) :=
        (div_left_inj₀ hPpos.ne').mp hv
      -- Since `0 < z < 1`, `z^a = z^b → a = b`
      have hinj : Function.Injective (fun n : ℕ => z ^ n) :=
        (pow_right_strictAnti₀ hz0 hz1).injective
      exact (hinj hpow).symm
    · intro hw
      funext w
      obtain ⟨v, rfl⟩ := (glRightActD U A).surjective w
      rw [hpf v]
      unfold minorityTilt
      rw [hw v]
  -- Part A: every `permScaleGL α π` lies in `stabQ U z`
  have hmem_perm : ∀ (α : 𝔽ˣ) (π : Equiv.Perm (Fin (r + 1))), permScaleGL α π ∈ stabQ U z := by
    intro α π
    rw [hstab_iff_w]
    intro v
    rw [glRightActD_permScaleGL, minorityCost_permScaleAutD]
  -- Part B: injectivity of `(α, π) ↦ permScaleGL α π` for `r ≥ 2`
  have hinj_perm : Function.Injective (fun p : 𝔽ˣ × Equiv.Perm (Fin (r + 1)) => permScaleGL p.1 p.2) := by
    rintro ⟨α₁, π₁⟩ ⟨α₂, π₂⟩ heq
    -- Both act identically on `QuotD U (r + 1)`
    have hact : ∀ v : QuotD U (r + 1), permScaleAutD U α₁ π₁ v = permScaleAutD U α₂ π₂ v := by
      intro v
      dsimp only at heq
      rw [← glRightActD_permScaleGL, ← glRightActD_permScaleGL, heq]
    -- Apply to singleton `s_k = [Pi.single k u₀]` for each `k : Fin (r + 1)`
    have hpt : ∀ k : Fin (r + 1), π₁ k = π₂ k ∧ α₁ = α₂ := by
      intro k
      let s : Fin (r + 1) → U := Pi.single (M := fun _ => U) k u₀
      have hmk := hact (Submodule.Quotient.mk s)
      have hdiff : (fun i => (α₁ : 𝔽) • s (π₁.symm i)) - (fun i => (α₂ : 𝔽) • s (π₂.symm i)) ∈
          diagSubmodule U (r + 1) := (Submodule.Quotient.eq _).mp hmk
      rcases hdiff with ⟨c, hc⟩
      -- Since `r + 1 ≥ 3`, pick `l : Fin (r + 1)` with `l ≠ π₁ k` and `l ≠ π₂ k`
      have hex_l : ∃ l : Fin (r + 1), l ≠ π₁ k ∧ l ≠ π₂ k := by
        have hcard : (univ \ ({π₁ k, π₂ k} : Finset (Fin (r + 1)))).card > 0 := by
          have h1 : ({π₁ k, π₂ k} : Finset (Fin (r + 1))).card ≤ 2 := Finset.card_le_two
          have h2 : (univ \ ({π₁ k, π₂ k} : Finset (Fin (r + 1)))).card =
              (r + 1) - ({π₁ k, π₂ k} : Finset (Fin (r + 1))).card := by
            rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨l, hl⟩ := Finset.card_pos.mp hcard
        have hnot : l ∉ ({π₁ k, π₂ k} : Finset (Fin (r + 1))) := (mem_sdiff.mp hl).2
        simp only [mem_insert, mem_singleton, not_or] at hnot
        exact ⟨l, hnot.1, hnot.2⟩
      obtain ⟨l, hl1, hl2⟩ := hex_l
      have hc0 : c = 0 := by
        have h := congr_fun hc l
        have h1 : π₁.symm l ≠ k := fun heq => hl1 (by rw [← heq, Equiv.apply_symm_apply])
        have h2 : π₂.symm l ≠ k := fun heq => hl2 (by rw [← heq, Equiv.apply_symm_apply])
        simpa [s, Pi.single_apply, h1, h2] using h.symm
      -- Now evaluate at `π₁ k`: `(α₁ : 𝔽) • u₀ - (α₂ : 𝔽) • s (π₂.symm (π₁ k)) = 0`
      have hpk := congr_fun hc (π₁ k)
      rw [hc0] at hpk
      have h1 : (α₁ : 𝔽) • u₀ = (α₂ : 𝔽) • s (π₂.symm (π₁ k)) := by
        have : (α₁ : 𝔽) • s (π₁.symm (π₁ k)) - (α₂ : 𝔽) • s (π₂.symm (π₁ k)) = 0 := hpk
        simpa [s] using sub_eq_zero.mp this
      by_cases hπ : π₂.symm (π₁ k) = k
      · have hπeq : π₁ k = π₂ k := calc
            π₁ k = π₂ (π₂.symm (π₁ k)) := (Equiv.apply_symm_apply π₂ (π₁ k)).symm
            _ = π₂ k := by rw [hπ]
        rw [hπ] at h1
        simp only [s, Pi.single_eq_same] at h1
        exact ⟨hπeq, Units.ext (smul_left_injective 𝔽 hu₀ h1)⟩
      · exfalso
        simp only [s, Pi.single_eq_of_ne hπ, smul_zero] at h1
        exact hu₀ ((smul_eq_zero.mp h1).resolve_left α₁.ne_zero)
    have hπ_eq : π₁ = π₂ := Equiv.ext fun k => (hpt k).1
    have hα_eq : α₁ = α₂ := (hpt 0).2
    exact Prod.ext hα_eq hπ_eq
  -- Part C: every `A ∈ stabQ U z` equals `permScaleGL α π` for some `α, π`
  have hsurj_perm : ∀ A ∈ stabQ U z,
      ∃ (α : 𝔽ˣ) (π : Equiv.Perm (Fin (r + 1))), A = permScaleGL α π := by
    intro A hA
    have hwA : ∀ v : QuotD U (r + 1), minorityCost (glRightActD U A v) = minorityCost v :=
      (hstab_iff_w A).mp hA
    -- Embed `𝔽^{r+1} / ⟨1⟩` into `QuotD U (r+1)` via `c ↦ [fun i => c i • u₀]`
    let emb : (Fin (r + 1) → 𝔽) → QuotD U (r + 1) := fun c =>
      Submodule.Quotient.mk (fun i => c i • u₀)
    -- Compute `minorityCost (emb c) = wt(u₀) * (t - max_γ |{i | c i = γ}|)`
    have hcost_emb : ∀ c : Fin (r + 1) → 𝔽,
        minorityCost (emb c) =
          hammingWt u₀.1 * ((r + 1) - univ.sup' univ_nonempty
            (fun γ : 𝔽 => (univ.filter fun i : Fin (r + 1) => c i = γ).card)) := by
      intro c
      change tupleMinorityCost (fun i => (c i • u₀).1) = _
      rw [tupleMinorityCost_eq_sum_coord]
      have hterm : ∀ j : Fin b,
          (r + 1) - univ.sup' univ_nonempty
            (fun α : 𝔽 => (univ.filter fun i : Fin (r + 1) => c i * u₀.1 j = α).card) =
          if u₀.1 j = 0 then 0 else
            (r + 1) - univ.sup' univ_nonempty
              (fun γ : 𝔽 => (univ.filter fun i : Fin (r + 1) => c i = γ).card) := by
        intro j
        split_ifs with hj
        · have hsup : univ.sup' univ_nonempty
              (fun α : 𝔽 => (univ.filter fun i : Fin (r + 1) => c i * u₀.1 j = α).card) = r + 1 := by
            apply le_antisymm
            · rw [Finset.sup'_le_iff]; intro α _
              exact (Finset.card_filter_le _ _).trans (by simp)
            · calc r + 1 = (univ.filter fun i : Fin (r + 1) => c i * u₀.1 j = 0).card := by
                    simp [hj]
                _ ≤ _ := Finset.le_sup' (fun α : 𝔽 =>
                    (univ.filter fun i : Fin (r + 1) => c i * u₀.1 j = α).card) (mem_univ 0)
          rw [hsup, Nat.sub_self]
        · congr 1
          apply le_antisymm
          · rw [Finset.sup'_le_iff]; intro α _
            have hfilt : (univ.filter fun i : Fin (r + 1) => c i * u₀.1 j = α) =
                (univ.filter fun i : Fin (r + 1) => c i = α * (u₀.1 j)⁻¹) := by
              ext i; simp only [mem_filter, mem_univ, true_and]
              exact ⟨fun h => by rw [← h, mul_assoc, mul_inv_cancel₀ hj, mul_one],
                     fun h => by rw [h, mul_assoc, inv_mul_cancel₀ hj, mul_one]⟩
            rw [hfilt]
            exact Finset.le_sup' (fun γ : 𝔽 =>
              (univ.filter fun i : Fin (r + 1) => c i = γ).card) (mem_univ _)
          · rw [Finset.sup'_le_iff]; intro γ _
            have hfilt : (univ.filter fun i : Fin (r + 1) => c i = γ) =
                (univ.filter fun i : Fin (r + 1) => c i * u₀.1 j = γ * u₀.1 j) := by
              ext i; simp only [mem_filter, mem_univ, true_and]
              exact ⟨fun h => by rw [h], fun h => mul_right_cancel₀ hj h⟩
            rw [hfilt]
            exact Finset.le_sup' (fun α : 𝔽 =>
              (univ.filter fun i : Fin (r + 1) => c i * u₀.1 j = α).card) (mem_univ _)
      simp_rw [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
      rfl
    -- Classification of `emb c` with `minorityCost (emb c) = hammingWt u₀.1`:
    -- Since `r + 1 ≥ 3`, `c` must take a single value `γ` on `r` indices and another value on `1` index!
    have hmin_class : ∀ c : Fin (r + 1) → 𝔽,
        minorityCost (emb c) = hammingWt u₀.1 →
        ∃ (k : Fin (r + 1)) (α : 𝔽ˣ), emb c = emb (Pi.single k (α : 𝔽)) := by
      intro c hc
      rw [hcost_emb] at hc
      have hsup_eq : univ.sup' univ_nonempty
          (fun γ : 𝔽 => (univ.filter fun i : Fin (r + 1) => c i = γ).card) = r := by
        have hle : univ.sup' univ_nonempty
            (fun γ : 𝔽 => (univ.filter fun i : Fin (r + 1) => c i = γ).card) ≤ r + 1 := by
          rw [Finset.sup'_le_iff]; intro γ _; exact (Finset.card_filter_le _ _).trans (by simp)
        have h1 : (r + 1) - univ.sup' univ_nonempty
            (fun γ : 𝔽 => (univ.filter fun i : Fin (r + 1) => c i = γ).card) = 1 :=
          Nat.eq_of_mul_eq_mul_left hwt_u0 (by simpa using hc)
        omega
      obtain ⟨γ, _, hγ⟩ := Finset.exists_mem_eq_sup' univ_nonempty
        (fun γ : 𝔽 => (univ.filter fun i : Fin (r + 1) => c i = γ).card)
      have hγ_card : (univ.filter fun i : Fin (r + 1) => c i = γ).card = r := hγ.symm.trans hsup_eq
      have hcomp_card : (univ.filter fun i : Fin (r + 1) => c i ≠ γ).card = 1 := by
        have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (r + 1))))
          (p := fun i => c i = γ)
        simp only [Finset.card_univ, Fintype.card_fin, hγ_card] at htot
        have heq_f : (univ.filter fun i : Fin (r + 1) => ¬ c i = γ) =
            (univ.filter fun i : Fin (r + 1) => c i ≠ γ) := rfl
        rw [heq_f] at htot
        omega
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcomp_card
      have hk_ne : c k ≠ γ := by
        have : k ∈ univ.filter (fun i : Fin (r + 1) => c i ≠ γ) := by rw [hk]; simp
        exact (mem_filter.mp this).2
      have hother : ∀ i : Fin (r + 1), i ≠ k → c i = γ := by
        intro i hi
        by_contra hne
        have : i ∈ univ.filter (fun i : Fin (r + 1) => c i ≠ γ) := mem_filter.mpr ⟨mem_univ i, hne⟩
        rw [hk, mem_singleton] at this
        exact hi this
      refine ⟨k, Units.mk0 (c k - γ) (sub_ne_zero.mpr hk_ne), ?_⟩
      apply (Submodule.Quotient.eq _).mpr
      refine ⟨γ • u₀, ?_⟩
      funext i
      by_cases hik : i = k
      · subst hik
        apply Subtype.ext; funext j
        simp only [Pi.sub_apply, Pi.single_eq_same, Units.val_mk0, Submodule.coe_sub, SetLike.val_smul,
          Pi.smul_apply, smul_eq_mul]
        ring
      · simp [Pi.single_eq_of_ne hik, hother i hik]
    -- Also `glRightActD U A` preserves the subspace `range emb` (since `A` is scalar on `U^r`)
    have hact_emb : ∀ c : Fin (r + 1) → 𝔽,
        ∃ c' : Fin (r + 1) → 𝔽, glRightActD U A (emb c) = emb c' := by
      intro c
      let v : Fin r → 𝔽 := fun i => c i.castSucc - c (Fin.last r)
      let v' : Fin r → 𝔽 := fun j => ∑ i : Fin r, A.1 i j * v i
      refine ⟨Fin.snoc (α := fun _ => 𝔽) v' 0, ?_⟩
      apply (quotDEquiv U r).injective
      funext j
      have h1 : quotDEquiv U r (emb c) = fun i => v i • u₀ := by
        funext i; apply Subtype.ext; funext j
        change c i.castSucc * u₀.1 j - c (Fin.last r) * u₀.1 j = (c i.castSucc - c (Fin.last r)) * u₀.1 j
        ring
      have h2 : quotDEquiv U r (emb (Fin.snoc (α := fun _ => 𝔽) v' 0)) = fun i => v' i • u₀ := by
        funext i
        change Fin.snoc (α := fun _ => 𝔽) v' 0 i.castSucc • u₀ -
            Fin.snoc (α := fun _ => 𝔽) v' 0 (Fin.last r) • u₀ = v' i • u₀
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      rw [h2]
      have hgl : quotDEquiv U r (glRightActD U A (emb c)) = matRightActU U A.1 (quotDEquiv U r (emb c)) := by
        simp [glRightActD, glRightActU]
      rw [hgl, h1]
      change ∑ i : Fin r, A.1 i j • (v i • u₀) = (∑ i : Fin r, A.1 i j * v i) • u₀
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl; intro i _; rw [smul_smul]
    -- Each singleton `emb (Pi.single k 1)` has cost `hammingWt u₀.1`
    have hcost_single : ∀ k : Fin (r + 1), minorityCost (emb (Pi.single k 1)) = hammingWt u₀.1 := by
      intro k
      rw [hcost_emb]
      have hsup : univ.sup' univ_nonempty
          (fun γ : 𝔽 => (univ.filter fun i : Fin (r + 1) => Pi.single (M := fun _ => 𝔽) k (1 : 𝔽) i = γ).card) = r := by
        apply le_antisymm
        · rw [Finset.sup'_le_iff]; intro γ _
          by_cases hγ0 : γ = 0
          · subst hγ0
            have hfilt : (univ.filter fun i : Fin (r + 1) => Pi.single (M := fun _ => 𝔽) k (1 : 𝔽) i = 0) =
                univ.erase k := by
              ext i; simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
              by_cases hik : i = k
              · simp [hik]
              · simp [Pi.single_eq_of_ne hik, hik]
            rw [hfilt, Finset.card_erase_of_mem (mem_univ k), Finset.card_univ, Fintype.card_fin]
            omega
          · by_cases hγ1 : γ = 1
            · subst hγ1
              have hfilt : (univ.filter fun i : Fin (r + 1) => Pi.single (M := fun _ => 𝔽) k (1 : 𝔽) i = 1) = {k} := by
                ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton]
                by_cases hik : i = k
                · simp [hik]
                · simp [Pi.single_eq_of_ne hik, hik]
              rw [hfilt, Finset.card_singleton]; omega
            · have hfilt : (univ.filter fun i : Fin (r + 1) => Pi.single (M := fun _ => 𝔽) k (1 : 𝔽) i = γ) = ∅ := by
                ext i; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
                by_cases hik : i = k
                · simp [hik, Ne.symm hγ1]
                · simp [Pi.single_eq_of_ne hik, Ne.symm hγ0]
              rw [hfilt, Finset.card_empty]; omega
        · calc r = (univ.filter fun i : Fin (r + 1) => Pi.single (M := fun _ => 𝔽) k (1 : 𝔽) i = 0).card := by
                have hfilt : (univ.filter fun i : Fin (r + 1) => Pi.single (M := fun _ => 𝔽) k (1 : 𝔽) i = 0) =
                    univ.erase k := by
                  ext i; simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
                  by_cases hik : i = k <;> simp [hik, Pi.single_apply]
                rw [hfilt, Finset.card_erase_of_mem (mem_univ k), Finset.card_univ, Fintype.card_fin]
                omega
            _ ≤ _ := Finset.le_sup' (fun γ : 𝔽 =>
                (univ.filter fun i : Fin (r + 1) => Pi.single (M := fun _ => 𝔽) k (1 : 𝔽) i = γ).card) (mem_univ 0)
      rw [hsup, Nat.add_sub_cancel_left, mul_one]
    -- For each `k : Fin (r + 1)`, `glRightActD U A (emb (Pi.single k 1)) = emb (Pi.single (π_fun k) (α_fun k))`
    have hmap_single : ∀ k : Fin (r + 1),
        ∃ (k' : Fin (r + 1)) (α : 𝔽ˣ),
          glRightActD U A (emb (Pi.single k 1)) = emb (Pi.single k' (α : 𝔽)) := by
      intro k
      obtain ⟨c', hc'⟩ := hact_emb (Pi.single k 1)
      have hcost : minorityCost (emb c') = hammingWt u₀.1 := by
        rw [← hc', hwA, hcost_single k]
      obtain ⟨k', α, hk'⟩ := hmin_class c' hcost
      exact ⟨k', α, hc'.trans hk'⟩
    choose π_fun α_fun hπ_α using hmap_single
    -- `π_fun` is injective (since `glRightActD U A` is injective and `emb (Pi.single k 1) ≠ 0`)
    have hπ_inj : Function.Injective π_fun := by
      intro k₁ k₂ heq
      by_contra hne
      -- Then `glRightActD U A (emb (Pi.single k₁ 1)) = ((α₁/α₂) • glRightActD U A (emb (Pi.single k₂ 1)))`
      have hscale : ∀ (k : Fin (r + 1)) (a : 𝔽), emb (Pi.single k a) = a • emb (Pi.single k 1) := by
        intro k a
        change Submodule.Quotient.mk (fun i => Pi.single (M := fun _ => 𝔽) k a i • u₀) =
          Submodule.Quotient.mk (fun i => a • (Pi.single (M := fun _ => 𝔽) k (1 : 𝔽) i • u₀))
        congr 1; funext i; by_cases hik : i = k <;> simp [hik, smul_smul]
      have h1 : glRightActD U A (emb (Pi.single k₁ 1)) = (α_fun k₁ : 𝔽) • emb (Pi.single (π_fun k₂) 1) := by
        rw [hπ_α k₁, heq, hscale]
      have h2 : glRightActD U A (emb (Pi.single k₂ 1)) = (α_fun k₂ : 𝔽) • emb (Pi.single (π_fun k₂) 1) := by
        rw [hπ_α k₂, hscale]
      have hlin : glRightActD U A (emb (Pi.single k₁ 1) - ((α_fun k₁ : 𝔽) * ((α_fun k₂)⁻¹ : 𝔽ˣ)) • emb (Pi.single k₂ 1)) = 0 := by
        rw [map_sub, map_smul, h1, h2, smul_smul]
        have : ((α_fun k₁ : 𝔽) * ((α_fun k₂)⁻¹ : 𝔽ˣ)) * (α_fun k₂ : 𝔽) = (α_fun k₁ : 𝔽) := by
          rw [mul_assoc]; simp
        rw [this, sub_self]
      have hker : emb (Pi.single k₁ 1) = ((α_fun k₁ : 𝔽) * ((α_fun k₂)⁻¹ : 𝔽ˣ)) • emb (Pi.single k₂ 1) :=
        sub_eq_zero.mp ((glRightActD U A).injective (by simpa using hlin))
      -- Impossible since `r + 1 ≥ 3` and `k₁ ≠ k₂`
      rw [← hscale] at hker
      rcases (Submodule.Quotient.eq _).mp hker with ⟨c, hc⟩
      have hex_l : ∃ l : Fin (r + 1), l ≠ k₁ ∧ l ≠ k₂ := by
        have hcard : (univ \ ({k₁, k₂} : Finset (Fin (r + 1)))).card > 0 := by
          have h1' : ({k₁, k₂} : Finset (Fin (r + 1))).card ≤ 2 := Finset.card_le_two
          have h2' : (univ \ ({k₁, k₂} : Finset (Fin (r + 1)))).card =
              (r + 1) - ({k₁, k₂} : Finset (Fin (r + 1))).card := by
            rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨l, hl⟩ := Finset.card_pos.mp hcard
        have hnot : l ∉ ({k₁, k₂} : Finset (Fin (r + 1))) := (mem_sdiff.mp hl).2
        simp only [mem_insert, mem_singleton, not_or] at hnot
        exact ⟨l, hnot.1, hnot.2⟩
      obtain ⟨l, hl1, hl2⟩ := hex_l
      have hc0 : c = 0 := by simpa [Pi.single_eq_of_ne hl1, Pi.single_eq_of_ne hl2] using (congr_fun hc l).symm
      have hk1 := congr_fun hc k₁
      rw [hc0] at hk1
      simp only [Pi.sub_apply, Pi.single_eq_same, one_smul, Pi.single_eq_of_ne hne, zero_smul,
        sub_zero] at hk1
      exact hu₀ hk1
    let π : Equiv.Perm (Fin (r + 1)) := Equiv.ofBijective π_fun (Finite.injective_iff_bijective.mp hπ_inj)
    -- Since `∑ k, emb (Pi.single k 1) = 0`, linearity gives `∑ k, α_fun k • emb (Pi.single (π k) 1) = 0`,
    -- forcing `α_fun k = α_fun 0` for all `k`!
    have hsum0 : ∑ k : Fin (r + 1), emb (Pi.single k 1) = 0 := by
      have h1 : ∑ k : Fin (r + 1), emb (Pi.single k 1) =
          Submodule.Quotient.mk (p := diagSubmodule U (r + 1)) (fun _ => u₀) := by
        change ∑ k : Fin (r + 1), Submodule.mkQ (diagSubmodule U (r + 1))
            (fun i => Pi.single (M := fun _ => 𝔽) k (1 : 𝔽) i • u₀) =
          Submodule.mkQ (diagSubmodule U (r + 1)) (fun _ => u₀)
        rw [← map_sum]
        congr 1; funext i
        simp [Finset.sum_apply, Pi.single_apply]
      rw [h1, Submodule.Quotient.mk_eq_zero]
      exact ⟨u₀, rfl⟩
    have hsum_img : ∑ k : Fin (r + 1), emb (Pi.single (π k) (α_fun k : 𝔽)) = 0 := by
      have := congr_arg (glRightActD U A) hsum0
      rw [map_sum, map_zero] at this
      simpa [hπ_α, π] using this
    have hα_const : ∀ k : Fin (r + 1), α_fun k = α_fun 0 := by
      have hmk0 : Submodule.Quotient.mk (p := diagSubmodule U (r + 1))
          (fun i => (α_fun (π.symm i) : 𝔽) • u₀) = 0 := by
        rw [← hsum_img]
        change Submodule.mkQ (diagSubmodule U (r + 1)) (fun i => (α_fun (π.symm i) : 𝔽) • u₀) =
          ∑ k : Fin (r + 1), Submodule.mkQ (diagSubmodule U (r + 1))
            (fun i => Pi.single (M := fun _ => 𝔽) (π k) (α_fun k : 𝔽) i • u₀)
        rw [← map_sum]
        congr 1; funext i
        simp only [Finset.sum_apply]
        rw [Finset.sum_eq_single (π.symm i)]
        · simp
        · intro k _ hne
          have : π k ≠ i := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
          simp [Pi.single_eq_of_ne this.symm]
        · intro h0; exact absurd (mem_univ _) h0
      rw [Submodule.Quotient.mk_eq_zero] at hmk0
      rcases hmk0 with ⟨c, hc⟩
      intro k
      have hk := congr_fun hc (π k)
      have h0 := congr_fun hc (π 0)
      simp only [Equiv.symm_apply_apply] at hk h0
      exact Units.ext (smul_left_injective 𝔽 hu₀ (hk.trans h0.symm))
    let α : 𝔽ˣ := α_fun 0
    refine ⟨α, π, ?_⟩
    -- Prove `A = permScaleGL α π` by checking both agree on `emb (Pi.single i.castSucc 1)` for `i : Fin r`
    apply Units.ext
    ext i j
    have hagree : glRightActD U A (emb (Pi.single i.castSucc 1)) =
        glRightActD U (permScaleGL α π) (emb (Pi.single i.castSucc 1)) := by
      rw [hπ_α i.castSucc, hα_const i.castSucc, glRightActD_permScaleGL]
      change Submodule.Quotient.mk (fun m => Pi.single (M := fun _ => 𝔽) (π i.castSucc) (α : 𝔽) m • u₀) =
        Submodule.Quotient.mk (fun m => (α : 𝔽) • (Pi.single (M := fun _ => 𝔽) i.castSucc (1 : 𝔽) (π.symm m) • u₀))
      congr 1; funext m
      by_cases hm : m = π i.castSucc
      · subst hm; simp
      · have hm' : π.symm m ≠ i.castSucc := fun h => hm (by rw [← h, Equiv.apply_symm_apply])
        simp [Pi.single_eq_of_ne hm, Pi.single_eq_of_ne hm']
    have hqeq := congr_arg (fun w => quotDEquiv U r w j) hagree
    have hsingle_q : quotDEquiv U r (emb (Pi.single i.castSucc 1)) = Pi.single i u₀ := by
      funext l
      change Pi.single (M := fun _ => 𝔽) i.castSucc (1 : 𝔽) l.castSucc • u₀ -
          Pi.single (M := fun _ => 𝔽) i.castSucc (1 : 𝔽) (Fin.last r) • u₀ = Pi.single (M := fun _ => U) i u₀ l
      have hne_last : (Fin.last r) ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
      rw [Pi.single_eq_of_ne hne_last, zero_smul, sub_zero]
      by_cases hli : l = i
      · subst hli; simp
      · have : l.castSucc ≠ i.castSucc := fun h => hli (Fin.castSucc_injective r h)
        simp [Pi.single_eq_of_ne this, Pi.single_eq_of_ne hli]
    have hLHS : quotDEquiv U r (glRightActD U A (emb (Pi.single i.castSucc 1))) j = A.1 i j • u₀ := by
      have hgl : quotDEquiv U r (glRightActD U A (emb (Pi.single i.castSucc 1))) =
          matRightActU U A.1 (quotDEquiv U r (emb (Pi.single i.castSucc 1))) := by simp [glRightActD, glRightActU]
      rw [hgl, hsingle_q]
      change ∑ l : Fin r, A.1 l j • Pi.single (M := fun _ => U) i u₀ l = A.1 i j • u₀
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli; simp [Pi.single_eq_of_ne hli]
      · intro h0; exact absurd (mem_univ _) h0
    have hRHS : quotDEquiv U r (glRightActD U (permScaleGL α π) (emb (Pi.single i.castSucc 1))) j =
        (permScaleGL α π).1 i j • u₀ := by
      have hgl : quotDEquiv U r (glRightActD U (permScaleGL α π) (emb (Pi.single i.castSucc 1))) =
          matRightActU U (permScaleGL α π).1 (quotDEquiv U r (emb (Pi.single i.castSucc 1))) := by simp [glRightActD, glRightActU]
      rw [hgl, hsingle_q]
      change ∑ l : Fin r, (permScaleGL α π).1 l j • Pi.single (M := fun _ => U) i u₀ l = (permScaleGL α π).1 i j • u₀
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli; simp [Pi.single_eq_of_ne hli]
      · intro h0; exact absurd (mem_univ _) h0
    rw [hLHS, hRHS] at hqeq
    exact smul_left_injective 𝔽 hu₀ hqeq
  -- Combine into classification + cardinality `(q - 1) * (r + 1)!`
  have hiff : ∀ A : Matrix.GeneralLinearGroup (Fin r) 𝔽,
      A ∈ stabQ U z ↔ ∃ (α : 𝔽ˣ) (π : Equiv.Perm (Fin (r + 1))), A = permScaleGL α π := by
    intro A
    exact ⟨hsurj_perm A, by rintro ⟨α, π, rfl⟩; exact hmem_perm α π⟩
  refine ⟨hiff, ?_⟩
  have hset_eq : stabQ U z = univ.image (fun p : 𝔽ˣ × Equiv.Perm (Fin (r + 1)) => permScaleGL p.1 p.2) := by
    ext A
    rw [hiff, mem_image]
    constructor
    · rintro ⟨α, π, rfl⟩; exact ⟨(α, π), mem_univ _, rfl⟩
    · rintro ⟨⟨α, π⟩, _, rfl⟩; exact ⟨α, π, rfl⟩
  rw [hset_eq, Finset.card_image_of_injective _ hinj_perm, Finset.card_univ, Fintype.card_prod,
      Fintype.card_units, Fintype.card_perm, Fintype.card_fin]

end Stabilizer

end

end InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve

import InfoTheory.PaperProofs.MdsConjectureDerivativeMinorsSupport.Defs
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.CharP.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Characteristic-p Derivative-Minor Schur Polynomial and Moment Identity (Section III, Lemma 3)

This module defines:
- `derivExpSet p e` and `derivExp p e`: the `D = (p - 1)(e + 1)` exponents `0 ≤ i < p(e + 1)`
  with `p ∤ (i + 1)`;
- `vandermondeMvPoly D` and `derivDetMvPoly p e` in `MvPolynomial (Fin D) F`;
- `derivSchurPoly p e : MvPolynomial (Fin D) F`, proved to be symmetric, nonzero, of individual
  degree at most `e`, with degenerations `c = 1` at `e = 0` and `c = V` at `p = 2`;
- `derivSchurEval p e (C : Finset F) : F`, independent of ordering;
- **Lemma 3 (`deriv_minor_moment_identity`)**: `∑_{b ∈ A} h(b) c(A \ {b}) = 0` for every
  `(D + 1)`-subset `A ⊂ F` and `h ∈ F[T]` of degree `≤ e`.
-/

namespace InfoTheory.PaperProofs.MdsConjectureDerivativeMinors

open scoped BigOperators

section Exponents

/-- The dimension parameter `D(p, e) = (p - 1) * (e + 1)`. -/
def derivDim (p e : ℕ) : ℕ := (p - 1) * (e + 1)

/-- The exponent set `I = {0 ≤ i < p(e + 1) | p ∤ (i + 1)}`. -/
def derivExpSet (p e : ℕ) : Finset ℕ :=
  (Finset.range (p * (e + 1))).filter (fun i => ¬ p ∣ (i + 1))

lemma derivExpSet_card (p e : ℕ) (hp : 1 ≤ p) :
    (derivExpSet p e).card = derivDim p e := by
  unfold derivExpSet derivDim
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.range (p * (e + 1))) (p := fun i => p ∣ (i + 1))
  rw [Finset.card_range] at hpart
  have hdiv : ((Finset.range (p * (e + 1))).filter (fun i => p ∣ (i + 1))).card = e + 1 := by
    have heq : (Finset.range (p * (e + 1))).filter (fun i => p ∣ (i + 1)) =
        (Finset.range (e + 1)).image (fun k => p * (k + 1) - 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hi, ⟨m, hm⟩⟩
        have hmpos : 1 ≤ m := by
          by_contra h0
          have hm0 : m = 0 := by omega
          rw [hm0, mul_zero] at hm
          omega
        refine ⟨m - 1, ?_, ?_⟩
        · have : p * m ≤ p * (e + 1) := by omega
          have hmle : m ≤ e + 1 := Nat.le_of_mul_le_mul_left this (by omega)
          omega
        · have : m - 1 + 1 = m := by omega
          rw [this, ← hm]
          omega
      · rintro ⟨k, hk, rfl⟩
        have hpos : 1 ≤ p * (k + 1) := Nat.mul_pos (by omega) (Nat.succ_pos k)
        constructor
        · have : p * (k + 1) ≤ p * (e + 1) := Nat.mul_le_mul_left p (by omega)
          omega
        · refine ⟨k + 1, ?_⟩
          omega
    rw [heq, Finset.card_image_of_injective, Finset.card_range]
    intro k₁ k₂ h
    dsimp only at h
    have h1 : 1 ≤ p * (k₁ + 1) := Nat.mul_pos (by omega) (Nat.succ_pos k₁)
    have h2 : 1 ≤ p * (k₂ + 1) := Nat.mul_pos (by omega) (Nat.succ_pos k₂)
    have hmul : p * (k₁ + 1) = p * (k₂ + 1) := by omega
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) hmul
    omega
  have hprod : p * (e + 1) = (p - 1) * (e + 1) + (e + 1) := by
    have : p = (p - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  omega

/-- The strictly increasing enumeration `i_1 < i_2 < ... < i_D` of `derivExpSet p e`. -/
def derivExp (p e : ℕ) (hp : 1 ≤ p) : Fin (derivDim p e) ↪o ℕ :=
  (derivExpSet p e).orderEmbOfFin (derivExpSet_card p e hp)

lemma derivExp_mem (p e : ℕ) (hp : 1 ≤ p) (a : Fin (derivDim p e)) :
    derivExp p e hp a ∈ derivExpSet p e :=
  (derivExpSet p e).orderEmbOfFin_mem (derivExpSet_card p e hp) a

lemma derivExp_le (p e : ℕ) (hp : 2 ≤ p) (a : Fin (derivDim p e)) :
    derivExp p e (by omega) a ≤ derivDim p e + e - 1 := by
  have hmem := derivExp_mem p e (by omega) a
  simp only [derivExpSet, Finset.mem_filter, Finset.mem_range] at hmem
  have hne : derivExp p e (by omega) a ≠ p * (e + 1) - 1 := by
    intro hEq
    apply hmem.2
    refine ⟨e + 1, ?_⟩
    have : 1 ≤ p * (e + 1) := Nat.mul_pos (by omega) (Nat.succ_pos e)
    omega
  have hD : p * (e + 1) = derivDim p e + e + 1 := by
    unfold derivDim
    have : p = (p - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  omega

lemma derivExp_e_zero (p : ℕ) (hp : 2 ≤ p) (a : Fin (derivDim p 0)) :
    derivExp p 0 (by omega) a = a.val := by
  have hset : derivExpSet p 0 = Finset.range (p - 1) := by
    ext i
    simp only [derivExpSet, Finset.mem_filter, Finset.mem_range, zero_add, mul_one]
    constructor
    · rintro ⟨hi, hndiv⟩
      by_contra hge
      have hi_eq : i = p - 1 := by omega
      apply hndiv
      rw [hi_eq, Nat.sub_add_cancel (by omega)]
    · intro hi
      refine ⟨by omega, ?_⟩
      intro hdvd
      have hle : p ≤ i + 1 := Nat.le_of_dvd (Nat.succ_pos i) hdvd
      omega
  have hcard : (derivExpSet p 0).card = p - 1 := by rw [hset, Finset.card_range]
  have heq : (derivExp p 0 (by omega) : Fin (derivDim p 0) → ℕ) =
      fun j => j.val := by
    have h1 : ∀ j : Fin (derivDim p 0), derivExp p 0 (by omega) j < derivDim p 0 := by
      intro j
      have hm := derivExp_mem p 0 (by omega) j
      rw [hset, Finset.mem_range] at hm
      simpa [derivDim] using hm
    -- A strictly increasing map Fin n → Fin n is the identity
    have hmono : StrictMono (fun j : Fin (derivDim p 0) =>
        (⟨derivExp p 0 (by omega) j, h1 j⟩ : Fin (derivDim p 0))) :=
      fun _ _ h => (derivExp p 0 (by omega)).strictMono h
    have hid := hmono.id_le
    have hle : ∀ j : Fin (derivDim p 0), derivExp p 0 (by omega) j ≤ j.val := by
      intro j
      -- By induction from top down or via `Finset.card`
      have hsub : (Finset.Iic j).image (derivExp p 0 (by omega)) ⊆
          Finset.range (derivExp p 0 (by omega) j + 1) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
        rw [Finset.mem_range]
        have hk' : k ≤ j := Finset.mem_Iic.mp hk
        exact Nat.lt_succ_of_le ((derivExp p 0 (by omega)).monotone hk')
      -- Actually, easier: `hmono` on `Fin n` is surjective so it's `id`!
      have hbij : Function.Bijective (fun j : Fin (derivDim p 0) =>
          (⟨derivExp p 0 (by omega) j, h1 j⟩ : Fin (derivDim p 0))) :=
        (Finite.injective_iff_bijective).mp hmono.injective
      -- Any order-preserving bijection Fin n → Fin n is id
      have hge_all : ∀ k : Fin (derivDim p 0), k.val ≤ derivExp p 0 (by omega) k :=
        fun k => hid k
      by_contra hlt
      push Not at hlt
      have hsub2 : (Finset.Ici j).image (fun k : Fin (derivDim p 0) =>
          (⟨derivExp p 0 (by omega) k, h1 k⟩ : Fin (derivDim p 0))) ⊆
          Finset.Ici (⟨derivExp p 0 (by omega) j, h1 j⟩ : Fin (derivDim p 0)) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
        exact Finset.mem_Ici.mpr (hmono.monotone (Finset.mem_Ici.mp hk))
      have hle2 := Finset.card_le_card hsub2
      rw [Finset.card_image_of_injective _ hmono.injective] at hle2
      simp only [Fin.card_Ici] at hle2
      have hjlt : j.val < derivDim p 0 := j.isLt
      have hflt : derivExp p 0 (by omega) j < derivDim p 0 := h1 j
      omega
    funext j
    exact le_antisymm (hle j) (hid j)
  exact congr_fun heq a

lemma derivExp_p_two (e : ℕ) (a : Fin (derivDim 2 e)) :
    derivExp 2 e (by omega) a = 2 * a.val := by
  have hset : derivExpSet 2 e = (Finset.range (e + 1)).image (fun k => 2 * k) := by
    ext i
    simp only [derivExpSet, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hi, hndiv⟩
      refine ⟨i / 2, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨by omega, by omega⟩
  have hcard : derivDim 2 e = e + 1 := by simp [derivDim]
  -- Both `derivExp 2 e` and `fun j => 2 * j.val` are strictly monotone maps with the same range `derivExpSet 2 e`
  let f : Fin (derivDim 2 e) ↪o ℕ :=
    ⟨⟨fun j => 2 * j.val, fun j₁ j₂ h => by dsimp only at h; exact Fin.ext (by omega)⟩, fun {j₁ j₂} => by
      change 2 * j₁.val ≤ 2 * j₂.val ↔ j₁ ≤ j₂
      exact ⟨fun h => Fin.le_iff_val_le_val.mpr (by omega),
        fun h => by have := Fin.le_iff_val_le_val.mp h; omega⟩⟩
  have hrange : Set.range f = (derivExpSet 2 e : Set ℕ) := by
    ext i
    simp only [Set.mem_range, Finset.mem_coe, hset, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j.val, by have := j.isLt; omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, by omega⟩, rfl⟩
  have hrange2 : Set.range (derivExp 2 e (by omega)) = (derivExpSet 2 e : Set ℕ) := by
    ext i
    simp only [Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨j, rfl⟩; exact derivExp_mem 2 e (by omega) j
    · intro hi
      exact ⟨(Finset.orderIsoOfFin (derivExpSet 2 e) (derivExpSet_card 2 e (by omega))).symm ⟨i, hi⟩,
        by simp [derivExp, Finset.orderEmbOfFin]⟩
  have heq : derivExp 2 e (by omega) = f := by
    apply RelEmbedding.ext
    intro j
    -- Two strictly monotone functions Fin n → ℕ with the same range are equal
    have hbij : ∀ k : Fin (derivDim 2 e), ∃ m : Fin (derivDim 2 e), derivExp 2 e (by omega) k = f m := by
      intro k
      have hm : derivExp 2 e (by omega) k ∈ Set.range f := by
        rw [hrange]; exact derivExp_mem 2 e (by omega) k
      rcases hm with ⟨m, hm⟩
      exact ⟨m, hm.symm⟩
    let g : Fin (derivDim 2 e) → Fin (derivDim 2 e) := fun k => (hbij k).choose
    have hg : ∀ k, derivExp 2 e (by omega) k = f (g k) := fun k => (hbij k).choose_spec
    have hg_mono : StrictMono g := by
      intro k₁ k₂ hlt
      have h1 : f (g k₁) < f (g k₂) := by rw [← hg k₁, ← hg k₂]; exact (derivExp 2 e (by omega)).strictMono hlt
      exact f.strictMono.lt_iff_lt.mp h1
    have hg_id : g = id := by
      funext k
      have hge : k ≤ g k := hg_mono.id_le k
      have hle : g k ≤ k := by
        have hsub : (Finset.Ici k).image g ⊆ Finset.Ici (g k) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨m, hm, rfl⟩
          exact Finset.mem_Ici.mpr (hg_mono.monotone (Finset.mem_Ici.mp hm))
        have hcard_le := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hg_mono.injective] at hcard_le
        simp only [Fin.card_Ici] at hcard_le
        exact Fin.le_iff_val_le_val.mpr (by omega)
      exact le_antisymm hle hge
    rw [hg j, hg_id]; rfl
  exact congr_fun (congr_arg DFunLike.coe heq) a

end Exponents

section MvPolyDivisibility

variable {F : Type*} [Field F]

/-- Multivariate Vandermonde polynomial `V(X_0, ..., X_{D-1}) = ∏_{i < j} (X_j - X_i)`. -/
noncomputable def vandermondeMvPoly (F : Type*) [CommRing F] (D : ℕ) : MvPolynomial (Fin D) F :=
  ∏ i : Fin D, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i)

/-- The `D × D` derivative-minor determinant polynomial `det(X_b^{i_a})`. -/
noncomputable def derivDetMvPoly (F : Type*) [CommRing F] (p e : ℕ) (hp : 1 ≤ p) :
    MvPolynomial (Fin (derivDim p e)) F :=
  Matrix.det (Matrix.of fun a b : Fin (derivDim p e) => MvPolynomial.X b ^ derivExp p e hp a)

/-- Substitution map `X_j ↦ X_i`, `X_k ↦ X_k` (`k ≠ j`). -/
noncomputable def mergeVar {D : ℕ} (i j : Fin D) : MvPolynomial (Fin D) F →ₐ[F] MvPolynomial (Fin D) F :=
  MvPolynomial.aeval (fun k : Fin D => if k = j then MvPolynomial.X i else MvPolynomial.X k)

/-- If `P` vanishes under substituting `X_j ↦ X_i` (`i ≠ j`), then `(X_j - X_i) ∣ P`. -/
lemma X_sub_X_dvd_of_mergeVar_eq_zero {D : ℕ} {i j : Fin D} (hij : i ≠ j)
    (P : MvPolynomial (Fin D) F) (hP : mergeVar i j P = 0) :
    (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin D) F) ∣ P := by
  let e : Fin D ≃ Option {k : Fin D // k ≠ j} :=
    { toFun := fun k => if hk : k = j then none else some ⟨k, hk⟩
      invFun := fun o => Option.elim o j Subtype.val
      left_inv := fun k => by by_cases hk : k = j <;> simp [hk]
      right_inv := fun o => by cases o with | none => simp | some x => simp [x.2] }
  let φ : MvPolynomial (Fin D) F ≃ₐ[F] Polynomial (MvPolynomial {k : Fin D // k ≠ j} F) :=
    (MvPolynomial.renameEquiv F e).trans (MvPolynomial.optionEquivLeft F {k : Fin D // k ≠ j})
  let r : MvPolynomial {k : Fin D // k ≠ j} F := MvPolynomial.X ⟨i, hij⟩
  -- Show `(φ P).eval r = 0`
  have heval : (φ P).eval r = 0 := by
    let ψ : MvPolynomial {k : Fin D // k ≠ j} F →ₐ[F] MvPolynomial (Fin D) F :=
      MvPolynomial.rename Subtype.val
    have hψ_inj : Function.Injective ψ := MvPolynomial.rename_injective Subtype.val Subtype.val_injective
    apply hψ_inj
    rw [map_zero]
    have hcomp : ψ ((φ P).eval r) = mergeVar i j P := by
      let L : MvPolynomial (Fin D) F →+* MvPolynomial (Fin D) F :=
        ψ.toRingHom.comp ((Polynomial.evalRingHom r).comp φ.toRingHom)
      change L P = (mergeVar i j).toRingHom P
      have hEq : L = (mergeVar i j).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [L, φ, ψ, mergeVar]
        · intro k
          by_cases hk : k = j
          · subst hk; simp [L, φ, ψ, e, r, mergeVar]
          · simp [L, φ, ψ, e, r, mergeVar, hk]
      rw [hEq]
    rw [hcomp, hP]
  have hdvd : (Polynomial.X - Polynomial.C r) ∣ φ P := Polynomial.dvd_iff_isRoot.mpr heval
  rcases hdvd with ⟨Q, hQ⟩
  refine ⟨φ.symm Q, ?_⟩
  apply φ.injective
  rw [map_mul, AlgEquiv.apply_symm_apply, hQ]
  congr 1
  simp [φ, e, r, hij]

/-- Elementary product divisibility: if `(X_b - X_a) ∣ P` for every `(a, b) ∈ S` with `a < b`,
then `(∏_{(a, b) ∈ S} (X_b - X_a)) ∣ P`. -/
lemma prod_X_sub_X_dvd {D : ℕ} (S : Finset (Fin D × Fin D))
    (hS : ∀ e ∈ S, e.1 < e.2) (P : MvPolynomial (Fin D) F)
    (hdvd : ∀ e ∈ S, (MvPolynomial.X e.2 - MvPolynomial.X e.1 : MvPolynomial (Fin D) F) ∣ P) :
    (∏ e ∈ S, (MvPolynomial.X e.2 - MvPolynomial.X e.1 : MvPolynomial (Fin D) F)) ∣ P := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S' hp ih =>
    have hp_lt : p.1 < p.2 := hS p (Finset.mem_insert_self p S')
    have hS' : ∀ e ∈ S', e.1 < e.2 := fun e he => hS e (Finset.mem_insert_of_mem he)
    have hdvd' : ∀ e ∈ S', (MvPolynomial.X (R := F) e.2 - MvPolynomial.X (R := F) e.1) ∣ P :=
      fun e he => hdvd e (Finset.mem_insert_of_mem he)
    rcases ih hS' hdvd' with ⟨Q, hQ⟩
    have hmergeP : mergeVar p.1 p.2 P = 0 := by
      rcases hdvd p (Finset.mem_insert_self p S') with ⟨R, hR⟩
      rw [hR, map_mul]
      have h0 : mergeVar p.1 p.2 (MvPolynomial.X (R := F) p.2 - MvPolynomial.X (R := F) p.1) = 0 := by
        simp [mergeVar, ne_of_lt hp_lt]
      rw [h0, zero_mul]
    rw [hQ, map_mul] at hmergeP
    have hprod_ne : mergeVar p.1 p.2 (∏ e ∈ S', (MvPolynomial.X (R := F) e.2 - MvPolynomial.X (R := F) e.1)) ≠ 0 := by
      rw [map_prod]
      refine Finset.prod_ne_zero_iff.mpr fun e he => ?_
      have he_lt : e.1 < e.2 := hS' e he
      have hne_pair : e ≠ p := fun h => hp (h ▸ he)
      simp only [mergeVar, map_sub, MvPolynomial.aeval_X]
      let a' : Fin D := if e.1 = p.2 then p.1 else e.1
      let b' : Fin D := if e.2 = p.2 then p.1 else e.2
      have hab' : a' ≠ b' := by
        intro hEq
        by_cases h1 : e.1 = p.2 <;> by_cases h2 : e.2 = p.2
        · exact ne_of_lt he_lt (h1.trans h2.symm)
        · simp only [a', b', h1, h2, ↓reduceIte] at hEq
          have : p.2 < p.1 := h1 ▸ hEq ▸ he_lt
          exact not_lt_of_gt hp_lt this
        · simp only [a', b', h1, h2, ↓reduceIte] at hEq
          exact hne_pair (Prod.ext hEq h2)
        · simp only [a', b', h1, h2, ↓reduceIte] at hEq
          exact ne_of_lt he_lt hEq
      have hsub : ((if e.2 = p.2 then MvPolynomial.X p.1 else MvPolynomial.X e.2) -
          (if e.1 = p.2 then MvPolynomial.X p.1 else MvPolynomial.X e.1) : MvPolynomial (Fin D) F) =
          MvPolynomial.X b' - MvPolynomial.X a' := by
        simp only [a', b']; split_ifs <;> rfl
      rw [hsub]
      intro h0
      have hcoeff := congr_arg (fun f : MvPolynomial (Fin D) F => f.coeff (Finsupp.single b' 1)) h0
      simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_X', AddMonoidAlgebra.coeff_zero] at hcoeff
      have hne_fs : Finsupp.single a' 1 ≠ Finsupp.single b' 1 := by
        intro hfs
        have := congr_arg (fun f : Fin D →₀ ℕ => f a') hfs
        simp [hab'] at this
      simp [hne_fs] at hcoeff
    have hmergeQ : mergeVar p.1 p.2 Q = 0 := (mul_eq_zero.mp hmergeP).resolve_left hprod_ne
    rcases X_sub_X_dvd_of_mergeVar_eq_zero (ne_of_lt hp_lt) Q hmergeQ with ⟨Q', hQ'⟩
    refine ⟨Q', ?_⟩
    rw [Finset.prod_insert hp, hQ, hQ']
    ring

lemma vandermondeMvPoly_eq_prod_pairs (D : ℕ) :
    vandermondeMvPoly F D =
      ∏ e ∈ (Finset.univ : Finset (Fin D × Fin D)).filter (fun e => e.1 < e.2),
        (MvPolynomial.X e.2 - MvPolynomial.X e.1) := by
  unfold vandermondeMvPoly
  have hsig : (∏ i : Fin D, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin D) F)) =
      ∏ x ∈ (Finset.univ : Finset (Fin D)).sigma (fun i => Finset.Ioi i),
        (MvPolynomial.X x.2 - MvPolynomial.X x.1) :=
    (Finset.prod_sigma (Finset.univ : Finset (Fin D)) (fun i => Finset.Ioi i)
      (fun x => (MvPolynomial.X x.2 - MvPolynomial.X x.1 : MvPolynomial (Fin D) F))).symm
  rw [hsig]
  refine Finset.prod_bij
    (fun (x : Σ _ : Fin D, Fin D) _ => (x.1, x.2))
    (fun x hx => by
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    (fun x₁ _ x₂ _ h => by
      cases x₁; cases x₂; simp at h; rcases h with ⟨rfl, rfl⟩; rfl)
    (fun e he => by
      have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2
      exact ⟨⟨e.1, e.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr hlt⟩, rfl⟩)
    (fun _ _ => rfl)

lemma vandermondeMvPoly_ne_zero (D : ℕ) : vandermondeMvPoly F D ≠ 0 := by
  rw [vandermondeMvPoly_eq_prod_pairs]
  refine Finset.prod_ne_zero_iff.mpr fun e he => ?_
  have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2
  intro h0
  have hcoeff := congr_arg (fun f : MvPolynomial (Fin D) F => f.coeff (Finsupp.single e.2 1)) h0
  simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_X', AddMonoidAlgebra.coeff_zero] at hcoeff
  have hne_fs : Finsupp.single e.1 1 ≠ Finsupp.single e.2 1 := by
    intro hfs
    have := congr_arg (fun f : Fin D →₀ ℕ => f e.1) hfs
    simp [ne_of_lt hlt] at this
  simp [hne_fs] at hcoeff

/-- `V(X_0, ..., X_{D-1})` divides `det(X_b^{i_a})` in `MvPolynomial (Fin D) F`. -/
lemma vandermondeMvPoly_dvd_derivDetMvPoly (p e : ℕ) (hp : 1 ≤ p) :
    vandermondeMvPoly F (derivDim p e) ∣ derivDetMvPoly F p e hp := by
  rw [vandermondeMvPoly_eq_prod_pairs]
  refine prod_X_sub_X_dvd _ (fun x hx => (Finset.mem_filter.mp hx).2) _ fun x hx => ?_
  have hlt : x.1 < x.2 := (Finset.mem_filter.mp hx).2
  refine X_sub_X_dvd_of_mergeVar_eq_zero (ne_of_lt hlt) _ ?_
  unfold derivDetMvPoly
  change (mergeVar x.1 x.2).toRingHom (Matrix.det _) = 0
  rw [RingHom.map_det]
  refine Matrix.det_zero_of_column_eq (ne_of_lt hlt) fun a => ?_
  simp [mergeVar, ne_of_lt hlt]

end MvPolyDivisibility

section DerivSchurPoly

variable {F : Type*} [Field F]

/-- The characteristic-`p` derivative-minor Schur polynomial `c(X_0, ..., X_{D-1})` in
`MvPolynomial (Fin D) F` (Eq. (6) of the paper). -/
noncomputable def derivSchurPoly (F : Type*) [Field F] (p e : ℕ) (hp : 1 ≤ p) :
    MvPolynomial (Fin (derivDim p e)) F :=
  (vandermondeMvPoly_dvd_derivDetMvPoly (F := F) p e hp).choose

lemma derivSchurPoly_mul_vandermonde (p e : ℕ) (hp : 1 ≤ p) :
    vandermondeMvPoly F (derivDim p e) * derivSchurPoly F p e hp = derivDetMvPoly F p e hp :=
  (vandermondeMvPoly_dvd_derivDetMvPoly (F := F) p e hp).choose_spec.symm

lemma vandermondeMvPoly_eq_det (D : ℕ) :
    vandermondeMvPoly F D = Matrix.det (Matrix.vandermonde (fun j : Fin D => (MvPolynomial.X j : MvPolynomial (Fin D) F))) := by
  rw [Matrix.det_vandermonde]
  rfl

/-- `derivSchurPoly` is symmetric under all permutations of its `D` variables. -/
lemma derivSchurPoly_symmetric (p e : ℕ) (hp : 1 ≤ p) (σ : Equiv.Perm (Fin (derivDim p e))) :
    MvPolynomial.rename σ (derivSchurPoly F p e hp) = derivSchurPoly F p e hp := by
  have hV : MvPolynomial.rename σ (vandermondeMvPoly F (derivDim p e)) =
      (Equiv.Perm.sign σ : MvPolynomial (Fin (derivDim p e)) F) * vandermondeMvPoly F (derivDim p e) := by
    rw [vandermondeMvPoly_eq_det]
    change (MvPolynomial.rename σ).toRingHom (Matrix.det _) = _
    rw [RingHom.map_det]
    have hmat : (MvPolynomial.rename σ).toRingHom.mapMatrix
        (Matrix.vandermonde (fun j : Fin (derivDim p e) => (MvPolynomial.X j : MvPolynomial (Fin (derivDim p e)) F))) =
        (Matrix.vandermonde (fun j : Fin (derivDim p e) => (MvPolynomial.X j : MvPolynomial (Fin (derivDim p e)) F))).submatrix σ id := by
      ext i j; simp [Matrix.vandermonde]
    rw [hmat, Matrix.det_permute]
  have hD : MvPolynomial.rename σ (derivDetMvPoly F p e hp) =
      (Equiv.Perm.sign σ : MvPolynomial (Fin (derivDim p e)) F) * derivDetMvPoly F p e hp := by
    unfold derivDetMvPoly
    change (MvPolynomial.rename σ).toRingHom (Matrix.det _) = _
    rw [RingHom.map_det]
    have hmat : (MvPolynomial.rename σ).toRingHom.mapMatrix
        (Matrix.of fun a b : Fin (derivDim p e) => (MvPolynomial.X b : MvPolynomial (Fin (derivDim p e)) F) ^ derivExp p e hp a) =
        (Matrix.of fun a b : Fin (derivDim p e) => (MvPolynomial.X b : MvPolynomial (Fin (derivDim p e)) F) ^ derivExp p e hp a).submatrix id σ := by
      ext a b; simp
    rw [hmat, Matrix.det_permute']
  have hmul := congr_arg (MvPolynomial.rename σ) (derivSchurPoly_mul_vandermonde (F := F) p e hp)
  rw [map_mul, hV, hD, ← derivSchurPoly_mul_vandermonde (F := F) p e hp] at hmul
  have hsign_ne : (Equiv.Perm.sign σ : MvPolynomial (Fin (derivDim p e)) F) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  have hfac_ne : (Equiv.Perm.sign σ : MvPolynomial (Fin (derivDim p e)) F) *
      vandermondeMvPoly F (derivDim p e) ≠ 0 :=
    mul_ne_zero hsign_ne (vandermondeMvPoly_ne_zero (derivDim p e))
  rw [mul_assoc] at hmul
  exact mul_left_cancel₀ hfac_ne (by simpa [mul_assoc] using hmul)

/-- `derivSchurPoly` is a nonzero formal polynomial. -/
lemma derivSchurPoly_ne_zero (p e : ℕ) (hp : 1 ≤ p) :
    derivSchurPoly F p e hp ≠ 0 := by
  intro h0
  have hdet0 : derivDetMvPoly F p e hp = 0 := by
    rw [← derivSchurPoly_mul_vandermonde (F := F) p e hp, h0, mul_zero]
  let m : Fin (derivDim p e) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun b => derivExp p e hp b)
  have hcoeff : (derivDetMvPoly F p e hp).coeff m = 1 := by
    unfold derivDetMvPoly
    rw [Matrix.det_apply, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (derivDim p e)))]
    · simp only [Equiv.Perm.sign_one, Units.val_one, one_smul, Equiv.Perm.coe_one, id_eq, Matrix.of_apply]
      have hprod : (∏ a : Fin (derivDim p e), (MvPolynomial.X a : MvPolynomial (Fin (derivDim p e)) F) ^ derivExp p e hp a) =
          MvPolynomial.monomial m (1 : F) := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype]
        · refine Finset.prod_congr rfl fun a _ => by simp [m]
        · intro a; simp
      rw [hprod, MvPolynomial.coeff_monomial, if_pos rfl]
    · intro σ _ hσ
      simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
      have hprod : (∏ i : Fin (derivDim p e), (MvPolynomial.X i : MvPolynomial (Fin (derivDim p e)) F) ^ derivExp p e hp (σ i)) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun b => derivExp p e hp (σ b))) (1 : F) := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype]
        · refine Finset.prod_congr rfl fun a _ => by simp
        · intro a; simp
      have hsignC : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin (derivDim p e)) F) =
          MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : F) := by simp
      rw [hprod, hsignC, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, if_neg]
      · simp
      · intro hEq
        apply hσ
        exact Equiv.ext fun a => by
          have ha : (derivExp p e hp) (σ a) = (derivExp p e hp) a := congr_arg (fun f : Fin (derivDim p e) →₀ ℕ => f a) hEq
          exact (derivExp p e hp).injective ha
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdet0, AddMonoidAlgebra.coeff_zero] at hcoeff
  exact zero_ne_one hcoeff

/-- Individual degree bound: `deg_{X_b}(c) ≤ e` for every `b : Fin D`. -/
lemma derivSchurPoly_degreeOf_le (p e : ℕ) (hp : 2 ≤ p) (b : Fin (derivDim p e)) :
    (derivSchurPoly F p e (by omega)).degreeOf b ≤ e := by
  let D := derivDim p e
  have hDpos : 1 ≤ D := by
    unfold D derivDim
    exact Nat.mul_pos (by omega) (Nat.succ_pos e)
  let eVar : Fin D ≃ Option {k : Fin D // k ≠ b} :=
    { toFun := fun k => if hk : k = b then none else some ⟨k, hk⟩
      invFun := fun o => Option.elim o b Subtype.val
      left_inv := fun k => by by_cases hk : k = b <;> simp [hk]
      right_inv := fun o => by cases o with | none => simp | some x => simp [x.2] }
  let φ : MvPolynomial (Fin D) F ≃ₐ[F] Polynomial (MvPolynomial {k : Fin D // k ≠ b} F) :=
    (MvPolynomial.renameEquiv F eVar).trans (MvPolynomial.optionEquivLeft F {k : Fin D // k ≠ b})
  have hdeg_le_iff : ∀ (P : MvPolynomial (Fin D) F) (d : ℕ),
      P.degreeOf b ≤ d ↔ (φ P).natDegree ≤ d := by
    intro P d
    rw [MvPolynomial.degreeOf_le_iff, Polynomial.natDegree_le_iff_coeff_eq_zero]
    constructor
    · intro hP n hn
      ext m
      have hcoeff : ((φ P).coeff n).coeff m =
          P.coeff (Finsupp.equivFunOnFinite.symm (fun k =>
            if hk : k = b then n else m ⟨k, hk⟩)) := by
        simp only [φ, AlgEquiv.trans_apply, MvPolynomial.optionEquivLeft_coeff_coeff,
          MvPolynomial.renameEquiv_apply]
        -- Compute coeff of `rename eVar P` at `Finsupp.optionElim n m`
        let s : Fin D →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun k =>
          if hk : k = b then n else m ⟨k, hk⟩)
        have hmap : Finsupp.mapDomain eVar s = Finsupp.optionElim n m := by
          ext o
          rw [Finsupp.mapDomain_equiv_apply]
          cases o with
          | none => simp [eVar, s]
          | some x => simp [eVar, s, x.2]
        rw [← hmap, MvPolynomial.coeff_rename_mapDomain eVar eVar.injective]
      rw [hcoeff, MvPolynomial.coeff_zero]
      by_contra hne
      have hmem : Finsupp.equivFunOnFinite.symm (fun k => if hk : k = b then n else m ⟨k, hk⟩) ∈ P.support :=
        MvPolynomial.mem_support_iff.mpr hne
      have hle := hP _ hmem
      simp at hle
      omega
    · intro hφ m hm
      by_contra hgt
      push_neg at hgt
      have h0 := hφ (m b) hgt
      let m' : {k : Fin D // k ≠ b} →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun k => m k.1)
      have hcoeff : ((φ P).coeff (m b)).coeff m' = P.coeff m := by
        simp only [φ, AlgEquiv.trans_apply, MvPolynomial.optionEquivLeft_coeff_coeff,
          MvPolynomial.renameEquiv_apply]
        have hmap : Finsupp.mapDomain eVar m = Finsupp.optionElim (m b) m' := by
          ext o
          rw [Finsupp.mapDomain_equiv_apply]
          cases o with
          | none => simp [eVar]
          | some x => simp [eVar, m']
        rw [← hmap, MvPolynomial.coeff_rename_mapDomain eVar eVar.injective]
      rw [h0, MvPolynomial.coeff_zero] at hcoeff
      exact MvPolynomial.mem_support_iff.mp hm hcoeff.symm
  have hdeg_eq : ∀ P : MvPolynomial (Fin D) F, P.degreeOf b = (φ P).natDegree := by
    intro P
    exact le_antisymm ((hdeg_le_iff P _).mpr le_rfl) ((hdeg_le_iff P _).mp le_rfl)
  -- `φ(V) * φ(c) = φ(derivDet)` in `Polynomial (MvPolynomial {k // k ≠ b} F)` (an integral domain)
  have hmul : φ (vandermondeMvPoly F D) * φ (derivSchurPoly F p e (by omega)) =
      φ (derivDetMvPoly F p e (by omega)) := by
    rw [← map_mul, derivSchurPoly_mul_vandermonde]
  have hV_ne : φ (vandermondeMvPoly F D) ≠ 0 :=
    (map_ne_zero_iff φ φ.injective).mpr (vandermondeMvPoly_ne_zero D)
  have hc_ne : φ (derivSchurPoly F p e (by omega)) ≠ 0 :=
    (map_ne_zero_iff φ φ.injective).mpr (derivSchurPoly_ne_zero p e (by omega))
  have hdeg_add : (φ (derivDetMvPoly F p e (by omega))).natDegree =
      (φ (vandermondeMvPoly F D)).natDegree + (φ (derivSchurPoly F p e (by omega))).natDegree := by
    rw [← hmul, Polynomial.natDegree_mul hV_ne hc_ne]
  -- Bound `deg_b(derivDet) ≤ D + e - 1`
  have hdet_deg : (derivDetMvPoly F p e (by omega)).degreeOf b ≤ D + e - 1 := by
    rw [MvPolynomial.degreeOf_le_iff]
    intro m hm
    unfold derivDetMvPoly at hm
    rw [Matrix.det_apply] at hm
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨σ, _, hσ⟩
    simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul] at hσ
    have hprod_eq : (∏ i : Fin D, (MvPolynomial.X i : MvPolynomial (Fin D) F) ^ derivExp p e (by omega) (σ i)) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun k => derivExp p e (by omega) (σ k))) (1 : F) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype]
      · refine Finset.prod_congr rfl fun a _ => by simp
      · intro a; simp
    have hsignC : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin D) F) =
        MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : F) := by simp
    rw [hprod_eq, hsignC, MvPolynomial.C_mul_monomial, mul_one] at hσ
    have hm_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hσ)
    rw [hm_eq]
    exact derivExp_le p e hp (σ b)
  -- Compute `natDegree (φ (vandermondeMvPoly F D)) = D - 1`
  have hV_deg : (φ (vandermondeMvPoly F D)).natDegree = D - 1 := by
    rw [vandermondeMvPoly_eq_prod_pairs, map_prod]
    let pairs := (Finset.univ : Finset (Fin D × Fin D)).filter (fun x => x.1 < x.2)
    have hne : ∀ x ∈ pairs, φ (MvPolynomial.X x.2 - MvPolynomial.X x.1) ≠ 0 := by
      intro x hx
      have hlt : x.1 < x.2 := (Finset.mem_filter.mp hx).2
      refine (map_ne_zero_iff φ φ.injective).mpr fun h0 => ?_
      have hcoeff := congr_arg (fun f : MvPolynomial (Fin D) F => f.coeff (Finsupp.single x.2 1)) h0
      simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_X', AddMonoidAlgebra.coeff_zero] at hcoeff
      have hne_fs : Finsupp.single x.1 1 ≠ Finsupp.single x.2 1 := by
        intro hfs
        have := congr_arg (fun f : Fin D →₀ ℕ => f x.1) hfs
        simp [ne_of_lt hlt] at this
      simp [hne_fs] at hcoeff
    rw [Polynomial.natDegree_prod _ _ hne]
    have hdeg_pair : ∀ x ∈ pairs,
        (φ (MvPolynomial.X x.2 - MvPolynomial.X x.1)).natDegree =
          if x.1 = b ∨ x.2 = b then 1 else 0 := by
      intro x hx
      have hlt : x.1 < x.2 := (Finset.mem_filter.mp hx).2
      by_cases h1 : x.1 = b
      · subst h1
        have h2 : x.2 ≠ x.1 := ne_of_gt hlt
        simp only [φ, AlgEquiv.trans_apply, map_sub, MvPolynomial.renameEquiv_apply,
          MvPolynomial.rename_X, eVar, Equiv.coe_fn_mk, h2, ↓reduceDIte,
          MvPolynomial.optionEquivLeft_X_some, MvPolynomial.optionEquivLeft_X_none,
          true_or, ↓reduceIte]
        rw [← neg_sub, Polynomial.natDegree_neg]
        exact Polynomial.natDegree_X_sub_C _
      · by_cases h2 : x.2 = b
        · subst h2
          simp only [φ, AlgEquiv.trans_apply, map_sub, MvPolynomial.renameEquiv_apply,
            MvPolynomial.rename_X, eVar, Equiv.coe_fn_mk, h1, ↓reduceDIte,
            MvPolynomial.optionEquivLeft_X_some, MvPolynomial.optionEquivLeft_X_none,
            or_true, ↓reduceIte]
          exact Polynomial.natDegree_X_sub_C _
        · rw [if_neg (by tauto)]
          have hφ_sub : φ (MvPolynomial.X x.2 - MvPolynomial.X x.1) =
              Polynomial.C (MvPolynomial.X ⟨x.2, h2⟩ - MvPolynomial.X ⟨x.1, h1⟩) := by
            rw [map_sub, map_sub]
            simp [φ, eVar, h1, h2]
          rw [hφ_sub, Polynomial.natDegree_C]
    rw [Finset.sum_congr rfl hdeg_pair, Finset.sum_boole, Nat.cast_id]
    have hcard : (pairs.filter (fun x => x.1 = b ∨ x.2 = b)).card = D - 1 := by
      have hbij : (pairs.filter (fun x => x.1 = b ∨ x.2 = b)).card = (Finset.univ.erase b).card := by
        refine Finset.card_bij
          (fun x hx => if x.1 = b then x.2 else x.1)
          (fun x hx => by
            have hx' := Finset.mem_filter.mp hx
            have hlt : x.1 < x.2 := (Finset.mem_filter.mp hx'.1).2
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ _⟩
            split_ifs with h1
            · subst h1; exact ne_of_gt hlt
            · exact h1)
          (fun x₁ hx₁ x₂ hx₂ hEq => by
            have h1 := (Finset.mem_filter.mp hx₁).2
            have h2 := (Finset.mem_filter.mp hx₂).2
            have hlt1 : x₁.1 < x₁.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).2
            have hlt2 : x₂.1 < x₂.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).2
            by_cases c1 : x₁.1 = b <;> by_cases c2 : x₂.1 = b <;> simp only [c1, c2, ↓reduceIte] at hEq
            · exact Prod.ext (c1.trans c2.symm) hEq
            · have hc2 : x₂.2 = b := h2.resolve_left c2
              exact absurd (lt_trans hlt1 (hEq ▸ hlt2)) (by rw [c1, hc2]; exact lt_irrefl b)
            · have hc1 : x₁.2 = b := h1.resolve_left c1
              exact absurd (lt_trans hlt2 (hEq.symm ▸ hlt1)) (by rw [c2, hc1]; exact lt_irrefl b)
            · have hc1 : x₁.2 = b := h1.resolve_left c1
              have hc2 : x₂.2 = b := h2.resolve_left c2
              exact Prod.ext hEq (hc1.trans hc2.symm))
          (fun k hk => by
            have hne : k ≠ b := (Finset.mem_erase.mp hk).1
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · refine ⟨(k, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Or.inr rfl⟩, ?_⟩
              simp [hne]
            · refine ⟨(b, k), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Or.inl rfl⟩, ?_⟩
              simp)
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
    exact hcard
  rw [hdeg_eq (derivSchurPoly F p e (by omega))]
  rw [hdeg_eq (derivDetMvPoly F p e (by omega))] at hdet_deg
  omega

/-- Degeneration at `e = 0`: `derivSchurPoly F p 0 = 1`. -/
lemma derivSchurPoly_e_zero (p : ℕ) (hp : 2 ≤ p) :
    derivSchurPoly F p 0 (by omega) = 1 := by
  have hdet : derivDetMvPoly F p 0 (by omega) = vandermondeMvPoly F (derivDim p 0) := by
    rw [vandermondeMvPoly_eq_det, ← Matrix.det_transpose]
    unfold derivDetMvPoly
    congr 1
    ext a b
    simp [Matrix.vandermonde, derivExp_e_zero p hp a]
  have hmul := derivSchurPoly_mul_vandermonde (F := F) p 0 (by omega)
  rw [hdet] at hmul
  exact mul_left_cancel₀ (vandermondeMvPoly_ne_zero (derivDim p 0)) (by simpa using hmul)

/-- Degeneration at `p = 2` (in characteristic 2): `derivSchurPoly F 2 e = vandermondeMvPoly`. -/
lemma derivSchurPoly_char_two [CharP F 2] (e : ℕ) :
    derivSchurPoly F 2 e (by omega) = vandermondeMvPoly F (derivDim 2 e) := by
  have hdet : derivDetMvPoly F 2 e (by omega) =
      vandermondeMvPoly F (derivDim 2 e) * vandermondeMvPoly F (derivDim 2 e) := by
    unfold derivDetMvPoly
    have hmat : (Matrix.of fun a b : Fin (derivDim 2 e) =>
        (MvPolynomial.X b : MvPolynomial (Fin (derivDim 2 e)) F) ^ derivExp 2 e (by omega) a) =
        (Matrix.vandermonde (fun b : Fin (derivDim 2 e) => (MvPolynomial.X b : MvPolynomial (Fin (derivDim 2 e)) F) ^ 2)).transpose := by
      ext a b
      simp [Matrix.vandermonde, derivExp_p_two e a, pow_mul]
    rw [hmat, Matrix.det_transpose, Matrix.det_vandermonde]
    unfold vandermondeMvPoly
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    -- In characteristic 2, `a^2 - b^2 = (a - b) * (a - b)`
    have h2 : (2 : MvPolynomial (Fin (derivDim 2 e)) F) = 0 := by
      have hF2 : (2 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 2
      have hC : MvPolynomial.C (σ := Fin (derivDim 2 e)) (2 : F) = 0 := by rw [hF2, map_zero]
      simpa only [map_ofNat] using hC
    calc
      (MvPolynomial.X j : MvPolynomial (Fin (derivDim 2 e)) F) ^ 2 - MvPolynomial.X i ^ 2
          = (MvPolynomial.X j - MvPolynomial.X i) * (MvPolynomial.X j - MvPolynomial.X i) +
              2 * MvPolynomial.X i * (MvPolynomial.X j - MvPolynomial.X i) := by ring
      _ = (MvPolynomial.X j - MvPolynomial.X i) * (MvPolynomial.X j - MvPolynomial.X i) := by
          rw [h2, zero_mul, zero_mul, add_zero]
  have hmul := derivSchurPoly_mul_vandermonde (F := F) 2 e (by omega)
  rw [hdet] at hmul
  exact mul_left_cancel₀ (vandermondeMvPoly_ne_zero (derivDim 2 e)) hmul

/-- Evaluation `c(C)` of `derivSchurPoly` on a `D`-element subset `C ⊆ F` (independent of
ordering by symmetry). Returns `0` if `C.card ≠ D`. -/
noncomputable def derivSchurEval [DecidableEq F] (p e : ℕ) (hp : 1 ≤ p) (C : Finset F) : F :=
  if hC : C.card = derivDim p e then
    MvPolynomial.aeval (fun j : Fin (derivDim p e) => ((C.equivFinOfCardEq hC).symm j).1)
      (derivSchurPoly F p e hp)
  else 0

/-- For ANY bijection `g : Fin D → F` with image `C`, `aeval g (derivSchurPoly p e) = derivSchurEval p e C`. -/
lemma derivSchurEval_eq_aeval [DecidableEq F] (p e : ℕ) (hp : 1 ≤ p)
    (C : Finset F) (g : Fin (derivDim p e) → F)
    (hg_inj : Function.Injective g) (hg_img : Finset.univ.image g = C) :
    derivSchurEval p e hp C = MvPolynomial.aeval g (derivSchurPoly F p e hp) := by
  have hC : C.card = derivDim p e := by
    rw [← hg_img, Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
  unfold derivSchurEval
  rw [dif_pos hC]
  let eC : Fin (derivDim p e) ≃ C := (C.equivFinOfCardEq hC).symm
  let eG : Fin (derivDim p e) ≃ C :=
    Equiv.ofBijective (fun j => ⟨g j, hg_img ▸ Finset.mem_image_of_mem g (Finset.mem_univ j)⟩)
      ⟨fun j₁ j₂ h => hg_inj (congr_arg Subtype.val h),
       fun y => by
        have hy : y.1 ∈ Finset.univ.image g := hg_img.symm ▸ y.2
        rcases Finset.mem_image.mp hy with ⟨j, _, hj⟩
        exact ⟨j, Subtype.ext hj⟩⟩
  let σ : Equiv.Perm (Fin (derivDim p e)) := eC.trans eG.symm
  have hcomp : (fun j : Fin (derivDim p e) => (eC j).1) = g ∘ σ := by
    ext j
    have h1 : eG (σ j) = eC j := by simp [σ]
    exact (congr_arg Subtype.val h1).symm
  rw [hcomp, ← MvPolynomial.aeval_rename, derivSchurPoly_symmetric]

/-- Evaluation determinant identity: `V(g) * c(C) = det(g_b^{i_a})`. -/
lemma derivSchurEval_mul_vandermonde [DecidableEq F] (p e : ℕ) (hp : 1 ≤ p)
    (C : Finset F) (g : Fin (derivDim p e) → F)
    (hg_inj : Function.Injective g) (hg_img : Finset.univ.image g = C) :
    (∏ i : Fin (derivDim p e), ∏ j ∈ Finset.Ioi i, (g j - g i)) * derivSchurEval p e hp C =
      Matrix.det (fun a b : Fin (derivDim p e) => g b ^ derivExp p e hp a) := by
  rw [derivSchurEval_eq_aeval p e hp C g hg_inj hg_img]
  have h := congr_arg (MvPolynomial.aeval g) (derivSchurPoly_mul_vandermonde (F := F) p e hp)
  rw [map_mul] at h
  convert h using 1
  · congr 1
    unfold vandermondeMvPoly
    simp [map_prod, map_sub]
  · unfold derivDetMvPoly
    change Matrix.det _ = (MvPolynomial.aeval g).toRingHom (Matrix.det _)
    rw [RingHom.map_det]
    congr 1; ext a b; simp

lemma derivSchurEval_e_zero [DecidableEq F] (p : ℕ) (hp : 2 ≤ p)
    (C : Finset F) (hC : C.card = derivDim p 0) :
    derivSchurEval (F := F) p 0 (by omega) C = 1 := by
  unfold derivSchurEval
  rw [dif_pos hC, derivSchurPoly_e_zero p hp, map_one]

lemma derivSchurEval_char_two_ne_zero [DecidableEq F] [CharP F 2] (e : ℕ)
    (C : Finset F) (hC : C.card = derivDim 2 e) :
    derivSchurEval (F := F) 2 e (by omega) C ≠ 0 := by
  unfold derivSchurEval
  rw [dif_pos hC, derivSchurPoly_char_two e]
  unfold vandermondeMvPoly
  simp only [map_prod, map_sub, MvPolynomial.aeval_X]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  have hne : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
  exact sub_ne_zero.mpr (fun hEq => hne (((C.equivFinOfCardEq hC).symm.injective (Subtype.ext hEq)).symm))

end DerivSchurPoly

section Lemma3

variable {F : Type*} [Field F] [DecidableEq F]

/-- **Lemma 3 (Derivative-Minor Moment Identity):**
In characteristic `p > 0`, for any `e ≥ 0`, any `(D + 1)`-subset `A ⊂ F`, and any polynomial
`h ∈ F[T]` of degree at most `e`, `∑_{b ∈ A} h(b) c(A \ {b}) = 0`. -/
theorem deriv_minor_moment_identity (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] (e : ℕ)
    (A : Finset F) (hA : A.card = derivDim p e + 1)
    (h : Polynomial F) (hh : h.natDegree ≤ e) :
    ∑ b ∈ A, h.eval b * derivSchurEval (F := F) p e (Nat.Prime.one_le Fact.out) (A.erase b) = 0 := by
  have hp2 : 2 ≤ p := Nat.Prime.two_le Fact.out
  have hp1 : 1 ≤ p := by omega
  let D := derivDim p e
  let aEquiv : Fin (D + 1) ≃ A := (A.equivFinOfCardEq hA).symm
  let a : Fin (D + 1) → F := fun u => (aEquiv u).1
  have ha_inj : Function.Injective a := fun u v hEq => aEquiv.injective (Subtype.ext hEq)
  let PA : Polynomial F := ∏ u : Fin (D + 1), (Polynomial.X - Polynomial.C (a u))
  let Q : Polynomial F := Polynomial.derivative (h * PA)
  -- Show `Q` lies in `span_F {T^i : i ∈ derivExpSet p e}`
  have hdeg_hPA : (h * PA).natDegree ≤ p * (e + 1) := by
    have hPA_deg : PA.natDegree = D + 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun u _ => Polynomial.monic_X_sub_C _)]
      simp
    have hmul := Polynomial.natDegree_mul_le (p := h) (q := PA)
    have hD : p * (e + 1) = D + e + 1 := by
      unfold D derivDim
      have : p = (p - 1) + 1 := by omega
      conv_lhs => rw [this]
      ring
    omega
  have hQ_coeff_zero : ∀ k : ℕ, k ∉ derivExpSet p e → Q.coeff k = 0 := by
    intro k hk
    rw [Polynomial.coeff_derivative]
    simp only [derivExpSet, Finset.mem_filter, Finset.mem_range, not_and, not_not] at hk
    by_cases hlt : k < p * (e + 1)
    · have hdvd : p ∣ (k + 1) := hk hlt
      have hcast : ((k + 1 : ℕ) : F) = 0 := (CharP.cast_eq_zero_iff F p (k + 1)).mpr hdvd
      rw [← Nat.cast_succ, hcast, mul_zero]
    · have hgt : (h * PA).natDegree < k + 1 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  have hQ_eval : ∀ x : F, Q.eval x = ∑ i : Fin D, Q.coeff (derivExp p e hp1 i) * x ^ derivExp p e hp1 i := by
    intro x
    have hQ_deg : Q.natDegree < p * (e + 1) := by
      have hpos : 1 ≤ p * (e + 1) := Nat.mul_pos (by omega) (Nat.succ_pos e)
      have hle : Q.natDegree ≤ p * (e + 1) - 1 :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk =>
          hQ_coeff_zero k (by simp [derivExpSet]; omega)
      omega
    rw [Polynomial.eval_eq_sum_range' hQ_deg]
    have hsub : derivExpSet p e ⊆ Finset.range (p * (e + 1)) := Finset.filter_subset _ _
    rw [← Finset.sum_subset hsub (fun k _ hk => by rw [hQ_coeff_zero k hk, zero_mul])]
    let emb := derivExp p e hp1
    have hset_eq : derivExpSet p e = Finset.univ.map emb.toEmbedding := by
      ext k
      simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
      constructor
      · intro hk
        exact ⟨(Finset.orderIsoOfFin (derivExpSet p e) (derivExpSet_card p e hp1)).symm ⟨k, hk⟩,
          by simp [emb, derivExp, Finset.orderEmbOfFin]⟩
      · rintro ⟨i, rfl⟩
        exact derivExp_mem p e hp1 i
    rw [hset_eq, Finset.sum_map]
    rfl
  -- Bordered `(D + 1) × (D + 1)` matrix `M`: row 0 is `Q(a_u)`, rows `1..D` are `a_u^{i_r}`
  let M : Matrix (Fin (D + 1)) (Fin (D + 1)) F :=
    fun r u => Fin.cases (Q.eval (a u)) (fun i => a u ^ derivExp p e hp1 i) r
  have hdetM : Matrix.det M = 0 := by
    -- Nonzero vector `w` with `Mᵀ *ᵥ w = 0`: `w 0 = -1`, `w i.succ = Q.coeff (i_r)`
    let w : Fin (D + 1) → F := Fin.cases (-1) (fun i => Q.coeff (derivExp p e hp1 i))
    have hw_ne : w ≠ 0 := by
      intro h0
      have h := congr_fun h0 0
      simp [w] at h
    have hmv : M.transpose.mulVec w = 0 := by
      ext u
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
      rw [Fin.sum_univ_succ]
      simp only [M, w, Fin.cases_zero, Fin.cases_succ, mul_neg, mul_one]
      rw [hQ_eval (a u), neg_add_eq_zero]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hdetT : Matrix.det M.transpose = 0 := by
      by_contra hne
      exact hw_ne (Matrix.eq_zero_of_mulVec_eq_zero hne hmv)
    rwa [Matrix.det_transpose] at hdetT
  -- Expand `det M` along row 0 using `Matrix.det_succ_row_zero`
  rw [Matrix.det_succ_row_zero] at hdetM
  -- Compute `Q(a_u) = h(a_u) * ∏_{v ≠ u} (a_u - a_v)`
  have hQ_au : ∀ u : Fin (D + 1),
      Q.eval (a u) = h.eval (a u) * ∏ v ∈ Finset.univ.erase u, (a u - a v) := by
    intro u
    have hPA_split : PA = (Polynomial.X - Polynomial.C (a u)) *
        ∏ v ∈ Finset.univ.erase u, (Polynomial.X - Polynomial.C (a v)) := by
      unfold PA
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
    have hPA_eval : PA.eval (a u) = 0 := by
      rw [hPA_split, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, zero_mul]
    have hPA_deriv : (Polynomial.derivative PA).eval (a u) =
        ∏ v ∈ Finset.univ.erase u, (a u - a v) := by
      rw [hPA_split, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, Polynomial.eval_one, one_mul,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
      simp [Polynomial.eval_prod]
    simp only [Q, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      hPA_eval, mul_zero, zero_add, hPA_deriv]
  -- Vandermonde product `V(a) = ∏_{v < w} (a w - a v) ≠ 0`
  let Va : F := ∏ v : Fin (D + 1), ∏ w ∈ Finset.Ioi v, (a w - a v)
  have hVa_ne : Va ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun v _ => Finset.prod_ne_zero_iff.mpr fun w hw => ?_
    exact sub_ne_zero.mpr (fun hEq => ne_of_lt (Finset.mem_Ioi.mp hw) (ha_inj hEq.symm))
  -- For each `u`, `(-1)^u * (∏_{v ≠ u} (a u - a v)) * V(u.succAbove) = (-1)^D * Va`
  have hV_split : ∀ u : Fin (D + 1),
      ((-1 : F) ^ u.val) * (∏ v ∈ Finset.univ.erase u, (a u - a v)) *
        (∏ i : Fin D, ∏ j ∈ Finset.Ioi i, (a (u.succAbove j) - a (u.succAbove i))) =
        (-1 : F) ^ D * Va := by
    intro u
    have hV_sub : (∏ i : Fin D, ∏ j ∈ Finset.Ioi i, (a (u.succAbove j) - a (u.succAbove i))) =
        ∏ v ∈ Finset.univ.erase u, ∏ w ∈ (Finset.Ioi v).erase u, (a w - a v) := by
      have himg : Finset.univ.erase u = Finset.univ.map u.succAboveEmb := by
        ext v; simp [Fin.exists_succAbove_eq_iff]
      rw [himg, Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Fin.succAboveEmb_apply]
      have hIoi : (Finset.Ioi (u.succAbove i)).erase u = (Finset.Ioi i).map u.succAboveEmb := by
        ext w
        simp only [Finset.mem_erase, Finset.mem_Ioi, Finset.mem_map, Fin.succAboveEmb_apply]
        constructor
        · rintro ⟨hne, hlt⟩
          rcases Fin.exists_succAbove_eq hne with ⟨j, rfl⟩
          exact ⟨j, u.succAbove_lt_succAbove_iff.mp hlt, rfl⟩
        · rintro ⟨j, hlt, rfl⟩
          exact ⟨u.succAbove_ne j, u.succAbove_lt_succAbove_iff.mpr hlt⟩
      rw [hIoi, Finset.prod_map]; rfl
    have hVa_eq : Va = (∏ v ∈ Finset.Iio u, (a u - a v)) * (∏ w ∈ Finset.Ioi u, (a w - a u)) *
        (∏ v ∈ Finset.univ.erase u, ∏ w ∈ (Finset.Ioi v).erase u, (a w - a v)) := by
      unfold Va
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
      have hinner : ∀ v ∈ Finset.univ.erase u,
          (∏ w ∈ Finset.Ioi v, (a w - a v)) =
            (if v < u then a u - a v else 1) * ∏ w ∈ (Finset.Ioi v).erase u, (a w - a v) := by
        intro v _
        by_cases hvu : v < u
        · rw [if_pos hvu, ← Finset.mul_prod_erase (Finset.Ioi v) _ (Finset.mem_Ioi.mpr hvu)]
        · rw [if_neg hvu, one_mul, Finset.erase_eq_of_notMem (by simp [hvu])]
      rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib]
      have hlt_prod : (∏ v ∈ Finset.univ.erase u, if v < u then a u - a v else 1) =
          ∏ v ∈ Finset.Iio u, (a u - a v) := by
        rw [← Finset.prod_filter]
        congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
          and_true, Finset.mem_Iio]
        exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
      rw [hlt_prod]; ring
    have hpart : Finset.univ.erase u = Finset.Iio u ∪ Finset.Ioi u := by
      ext v
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_Iio, Finset.mem_Ioi]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint (Finset.Iio u) (Finset.Ioi u) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact absurd (lt_trans (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)) (lt_irrefl v)
    have hprod_erase : (∏ v ∈ Finset.univ.erase u, (a u - a v)) =
        (∏ v ∈ Finset.Iio u, (a u - a v)) * ((-1 : F) ^ (D - u.val) * ∏ w ∈ Finset.Ioi u, (a w - a u)) := by
      rw [hpart, Finset.prod_union hdisj]
      congr 1
      calc
        (∏ w ∈ Finset.Ioi u, (a u - a w)) = ∏ w ∈ Finset.Ioi u, ((-1 : F) * (a w - a u)) := by
          refine Finset.prod_congr rfl fun w _ => by ring
        _ = (-1 : F) ^ (Finset.Ioi u).card * ∏ w ∈ Finset.Ioi u, (a w - a u) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
        _ = (-1 : F) ^ (D - u.val) * ∏ w ∈ Finset.Ioi u, (a w - a u) := by
          congr 2; have := Fin.card_Ioi u; omega
    have hu_le : u.val ≤ D := Nat.le_of_lt_succ u.isLt
    have hsign_mul : (-1 : F) ^ u.val * (-1 : F) ^ (D - u.val) = (-1 : F) ^ D := by
      rw [← pow_add, Nat.add_sub_cancel' hu_le]
    rw [hV_sub, hprod_erase, hVa_eq]
    calc
      (-1 : F) ^ u.val * ((∏ v ∈ Finset.Iio u, (a u - a v)) * ((-1 : F) ^ (D - u.val) * ∏ w ∈ Finset.Ioi u, (a w - a u))) *
          (∏ v ∈ Finset.univ.erase u, ∏ w ∈ (Finset.Ioi v).erase u, (a w - a v))
          = ((-1 : F) ^ u.val * (-1 : F) ^ (D - u.val)) *
              ((∏ v ∈ Finset.Iio u, (a u - a v)) * (∏ w ∈ Finset.Ioi u, (a w - a u)) *
                ∏ v ∈ Finset.univ.erase u, ∏ w ∈ (Finset.Ioi v).erase u, (a w - a v)) := by ring
      _ = (-1 : F) ^ D * ((∏ v ∈ Finset.Iio u, (a u - a v)) * (∏ w ∈ Finset.Ioi u, (a w - a u)) *
            ∏ v ∈ Finset.univ.erase u, ∏ w ∈ (Finset.Ioi v).erase u, (a w - a v)) := by rw [hsign_mul]
  -- Now simplify `hdetM` to `((-1)^D * Va) * ∑ u, h(a u) * c(A.erase (a u)) = 0`
  have hsum_eq : (∑ u : Fin (D + 1), (-1 : F) ^ u.val * M 0 u *
      Matrix.det (M.submatrix Fin.succ u.succAbove)) =
      ((-1 : F) ^ D * Va) * ∑ u : Fin (D + 1), h.eval (a u) * derivSchurEval p e hp1 (A.erase (a u)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have himg_u : Finset.univ.image (fun j : Fin D => a (u.succAbove j)) = A.erase (a u) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨fun h => u.succAbove_ne j (ha_inj h), (aEquiv (u.succAbove j)).2⟩
      · rintro ⟨hne, hyA⟩
        let v := aEquiv.symm ⟨y, hyA⟩
        have hvu : v ≠ u := fun h => hne (by simpa [v, a] using congr_arg a h)
        rcases Fin.exists_succAbove_eq hvu with ⟨j, hj⟩
        refine ⟨j, ?_⟩
        rw [hj]
        simp [v, a]
    have hsub_det : Matrix.det (M.submatrix Fin.succ u.succAbove) =
        (∏ i : Fin D, ∏ j ∈ Finset.Ioi i, (a (u.succAbove j) - a (u.succAbove i))) *
          derivSchurEval p e hp1 (A.erase (a u)) := by
      exact (derivSchurEval_mul_vandermonde p e hp1 (A.erase (a u))
        (fun j => a (u.succAbove j)) (ha_inj.comp u.succAbove_right_injective) himg_u).symm
    have hM0 : M 0 u = h.eval (a u) * ∏ v ∈ Finset.univ.erase u, (a u - a v) := by
      simpa [M] using hQ_au u
    rw [hM0, hsub_det, ← hV_split u]
    ring
  rw [hsum_eq] at hdetM
  have hfac_ne : (-1 : F) ^ D * Va ≠ 0 := mul_ne_zero (pow_ne_zero D (by norm_num)) hVa_ne
  have hsum0 : ∑ u : Fin (D + 1), h.eval (a u) * derivSchurEval p e hp1 (A.erase (a u)) = 0 :=
    (mul_eq_zero.mp hdetM).resolve_left hfac_ne
  -- Reindex sum from `Fin (D + 1)` to `A`
  have hA_eq : A = Finset.univ.image a := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hy; exact ⟨aEquiv.symm ⟨y, hy⟩, by simp [a]⟩
    · rintro ⟨u, rfl⟩; exact (aEquiv u).2
  have hsum_A : ∑ b ∈ A, h.eval b * derivSchurEval (F := F) p e hp1 (A.erase b) =
      ∑ u : Fin (D + 1), h.eval (a u) * derivSchurEval (F := F) p e hp1 (A.erase (a u)) := by
    rw [← Finset.sum_image (f := fun b => h.eval b * derivSchurEval (F := F) p e hp1 (A.erase b))
      (fun u _ v _ h => ha_inj h), ← hA_eq]
  rw [hsum_A]
  exact hsum0

end Lemma3

end InfoTheory.PaperProofs.MdsConjectureDerivativeMinors


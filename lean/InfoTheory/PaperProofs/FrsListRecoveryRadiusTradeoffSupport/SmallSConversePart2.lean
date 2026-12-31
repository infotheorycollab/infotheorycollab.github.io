/-
Copyright (c) 2026 Information Theory Collaboration. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.SmallSConverse

/-!
# Theorem 4 (`thm:small-s`), Part 2: `s = 2` Subfield-Coset Converses in Characteristic 2

This module formalizes Part 2 of Theorem 4 (`thm:small-s`) of the paper:
for infinitely many blocklengths `n`, powers of two `q = 2^(r*t) = Θ_{R,a}(n)`, and valid
evaluation points `α : Fin n → F` with pairwise distinct `{α i, γ * α i}`, `FRS_{q, γ, 2}[n, ⌊2Rn⌋]`
fails list-recoverability strictly below `Φ_{ℓ,a}(R)`:
1. `(ℓ, a) = (2, 3)` on `0 < R < 1/8` at radius `3/4 - 2*R + O(1/n) = Φ_{2,3}(R) - 7/8*R + O(1/n)`;
2. `(ℓ, a) = (3, 2)` on `0 < R < 3/29` at radius `2/3 - 16/9*R + O(1/n) = Φ_{3,2}(R) - 4/9*R + O(1/n)`;
3. `(ℓ, a) = (2, a)` (`a ≥ 3`, `M = 2^a`) on `0 < R < 1/M` at radius `1 - 2/M - 2*R + O(1/n) < Φ_{2,a}(R)`.

Moreover, `s2_to_s1_projection` (proved in `SmallSConverse.lean`) immediately projects every `s = 2`
counterexample onto its `2n` scalar coordinates to give an `s = 1` plain Reed–Solomon counterexample
at length `2n`, unchanged rate `R`, and no larger miss fraction.
-/

namespace InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff

open scoped BigOperators
open Polynomial

/-! ### 1. Cycle Packing of Disjoint Adjacent Coset Pairs and Quadratic Subfield-Coset Polynomials -/

section S2Helpers

/-- Maximal packing of disjoint adjacent pairs `{e, e + 1}` in `ZMod N` (`N ≥ 3`):
any valid packing `A` (`Disjoint A (A.image (· + 1))`) extends to a valid packing `P ⊇ A`
with `N ≤ 3 * P.card`. -/
lemma maximal_adj_packing (N : ℕ) [NeZero N] (hN : 3 ≤ N) (A : Finset (ZMod N))
    (hA : Disjoint A (A.image (· + 1))) :
    ∃ P : Finset (ZMod N), A ⊆ P ∧ Disjoint P (P.image (· + 1)) ∧ N ≤ 3 * P.card := by
  classical
  let S_all : Finset (Finset (ZMod N)) :=
    (Finset.univ : Finset (ZMod N)).powerset.filter fun P =>
      A ⊆ P ∧ Disjoint P (P.image (· + 1))
  have hAne : S_all.Nonempty := ⟨A, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.Subset.rfl, hA⟩⟩
  obtain ⟨P, hPmem, hPmax⟩ := Finset.exists_max_image S_all Finset.card hAne
  have hAP : A ⊆ P := (Finset.mem_filter.mp hPmem).2.1
  have hPdisj : Disjoint P (P.image (· + 1)) := (Finset.mem_filter.mp hPmem).2.2
  refine ⟨P, hAP, hPdisj, ?_⟩
  let U := P ∪ P.image (· + 1)
  have hadd1_inj : Function.Injective (fun e : ZMod N => e + 1) := fun _ _ h => add_right_cancel h
  have hU_card : U.card = 2 * P.card := by
    rw [Finset.card_union_of_disjoint hPdisj, Finset.card_image_of_injective _ hadd1_inj]; omega
  -- Every e ∉ U must satisfy e + 1 ∈ P (else insert e P is a strictly larger valid packing!)
  have h1_ne0 : (1 : ZMod N) ≠ 0 := by
    intro h
    have hdvd : N ∣ 1 := (ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using h)
    have := Nat.le_of_dvd (by omega) hdvd; omega
  have hsub : (Finset.univ \ U).image (· + 1) ⊆ P := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨e, he, rfl⟩
    have he_notU : e ∉ U := (Finset.mem_sdiff.mp he).2
    have he_notP : e ∉ P := fun h => he_notU (Finset.mem_union_left _ h)
    have he_notP1 : e ∉ P.image (· + 1) := fun h => he_notU (Finset.mem_union_right _ h)
    by_contra h1_notP
    let P' := insert e P
    have hP'_disj : Disjoint P' (P'.image (· + 1)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [Finset.image_insert] at hz2
      rcases Finset.mem_insert.mp hz1 with rfl | hzP <;>
        rcases Finset.mem_insert.mp hz2 with hze | hzP1
      · exact h1_ne0 (add_left_cancel (by simpa using hze.symm : z + 1 = z + 0))
      · exact he_notP1 hzP1
      · exact h1_notP (hze ▸ hzP)
      · exact Finset.disjoint_left.mp hPdisj hzP hzP1
    have hP'_mem : P' ∈ S_all := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hAP.trans (Finset.subset_insert e P), hP'_disj⟩
    have hle := hPmax P' hP'_mem
    rw [Finset.card_insert_of_notMem he_notP] at hle; omega
  have hle_P : (Finset.univ \ U).card ≤ P.card := by
    rw [← Finset.card_image_of_injective _ hadd1_inj]
    exact Finset.card_le_card hsub
  have hdiff : (Finset.univ \ U).card = N - U.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card]
  omega

/-- Characteristic-2 quadratic subfield-coset polynomials `g_u` and `h_v`:
`g_u(X) = (1 + w) * φ(u) * X^d + w * φ(u)^2` and
`h_v(X) = X^(2d) + (1 + w) * (c₀ + φ(v)) * X^d + w * (c₀ + φ(v))^2`. -/
noncomputable def gPoly {F : Type*} [Field F] {m : ℕ} (w : F) (φ : (Fin m → ZMod 2) →+ F)
    (d : ℕ) (u : Fin m → ZMod 2) : Polynomial F :=
  Polynomial.C ((1 + w) * φ u) * Polynomial.X ^ d + Polynomial.C (w * (φ u) ^ 2)

noncomputable def hPoly {F : Type*} [Field F] {m : ℕ} (w c₀ : F) (φ : (Fin m → ZMod 2) →+ F)
    (d : ℕ) (v : Fin m → ZMod 2) : Polynomial F :=
  Polynomial.X ^ (2 * d) + Polynomial.C ((1 + w) * (c₀ + φ v)) * Polynomial.X ^ d +
    Polynomial.C (w * (c₀ + φ v) ^ 2)

lemma gPoly_mem_degreeLT {F : Type*} [Field F] {m : ℕ} {w : F} {φ : (Fin m → ZMod 2) →+ F}
    {d k : ℕ} (hdk : 2 * d < k) (u : Fin m → ZMod 2) :
    gPoly w φ d u ∈ Polynomial.degreeLT F k := by
  have hk_pos : 0 < k := by omega
  have hXd : (Polynomial.X ^ d : Polynomial F) ∈ Polynomial.degreeLT F k := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]; exact_mod_cast (by omega : d < k)
  have hC : ∀ c : F, Polynomial.C c ∈ Polynomial.degreeLT F k := fun c => by
    rw [Polynomial.mem_degreeLT]; exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast hk_pos)
  apply (Polynomial.degreeLT F k).add_mem _ (hC _)
  by_cases hc : (1 + w) * φ u = 0
  · simp [hc]
  · rw [Polynomial.mem_degreeLT] at hXd ⊢
    exact lt_of_le_of_lt (Polynomial.degree_mul_le _ _)
      (by rw [Polynomial.degree_C hc, zero_add]; exact hXd)

lemma hPoly_mem_degreeLT {F : Type*} [Field F] {m : ℕ} {w c₀ : F} {φ : (Fin m → ZMod 2) →+ F}
    {d k : ℕ} (hdk : 2 * d < k) (v : Fin m → ZMod 2) :
    hPoly w c₀ φ d v ∈ Polynomial.degreeLT F k := by
  have hk_pos : 0 < k := by omega
  have hX2d : (Polynomial.X ^ (2 * d) : Polynomial F) ∈ Polynomial.degreeLT F k := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]; exact_mod_cast hdk
  have hXd : (Polynomial.X ^ d : Polynomial F) ∈ Polynomial.degreeLT F k := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]; exact_mod_cast (by omega : d < k)
  have hC : ∀ c : F, Polynomial.C c ∈ Polynomial.degreeLT F k := fun c => by
    rw [Polynomial.mem_degreeLT]; exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast hk_pos)
  apply (Polynomial.degreeLT F k).add_mem _ (hC _)
  apply (Polynomial.degreeLT F k).add_mem hX2d
  by_cases hc : (1 + w) * (c₀ + φ v) = 0
  · simp [hc]
  · rw [Polynomial.mem_degreeLT] at hXd ⊢
    exact lt_of_le_of_lt (Polynomial.degree_mul_le _ _)
      (by rw [Polynomial.degree_C hc, zero_add]; exact hXd)

lemma gPoly_ne_hPoly {F : Type*} [Field F] {m : ℕ} {w c₀ : F} {φ : (Fin m → ZMod 2) →+ F}
    {d : ℕ} (hd : 0 < d) (u v : Fin m → ZMod 2) :
    gPoly w φ d u ≠ hPoly w c₀ φ d v := by
  intro heq
  have h2d := congrArg (fun P => P.coeff (2 * d)) heq
  simp only [gPoly, hPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_C, show 2 * d ≠ d by omega, show 2 * d ≠ 0 by omega, ite_false, ite_true,
    mul_zero, add_zero, zero_add] at h2d
  exact zero_ne_one h2d

lemma gPoly_injective {F : Type*} [Field F] {m : ℕ} {w : F} (hw : 1 + w ≠ 0)
    {φ : (Fin m → ZMod 2) →+ F} (hφ : Function.Injective φ) {d : ℕ} (hd : 0 < d) :
    Function.Injective (gPoly w φ d) := by
  intro u₁ u₂ heq
  have hcd := congrArg (fun P => P.coeff d) heq
  simp only [gPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_C, show d ≠ 0 by omega, ite_false, ite_true, mul_one, add_zero] at hcd
  exact hφ (mul_left_cancel₀ hw hcd)

lemma hPoly_injective {F : Type*} [Field F] {m : ℕ} {w c₀ : F} (hw : 1 + w ≠ 0)
    {φ : (Fin m → ZMod 2) →+ F} (hφ : Function.Injective φ) {d : ℕ} (hd : 0 < d) :
    Function.Injective (hPoly w c₀ φ d) := by
  intro v₁ v₂ heq
  have hcd := congrArg (fun P => P.coeff d) heq
  simp only [hPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_C, show d ≠ 2 * d by omega, show d ≠ 0 by omega, ite_false, ite_true,
    zero_add, mul_one, add_zero] at hcd
  exact hφ (add_left_cancel (mul_left_cancel₀ hw hcd))

/-- **Exact Char-2 Folded-Block Collision Identity**:
Whenever `CharP F 2`, `x^d = c₀ + φ(u + v)` and `(γ * x)^d = w * (c₀ + φ(u + v))`,
the folded evaluations of `hPoly w c₀ φ d v` and `gPoly w φ d u` coincide at both coordinates! -/
lemma hPoly_eq_gPoly_on_block {F : Type*} [Field F] [hchar2 : CharP F 2] {m : ℕ}
    {w c₀ γ x : F} {φ : (Fin m → ZMod 2) →+ F} {d : ℕ}
    (u v : Fin m → ZMod 2)
    (hx0 : x ^ d = c₀ + φ (u + v)) (hx1 : (γ * x) ^ d = w * (c₀ + φ (u + v))) :
    (fun j : Fin 2 => (hPoly w c₀ φ d v).eval (γ ^ j.val * x)) =
    (fun j : Fin 2 => (gPoly w φ d u).eval (γ ^ j.val * x)) := by
  have hadd_self : ∀ a : F, a + a = 0 := fun a => by
    rw [← two_mul, show (2 : F) = ((2 : ℕ) : F) by norm_num, CharP.cast_eq_zero F 2, zero_mul]
  have hsq : ∀ a b : F, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    rw [add_sq, show (2 : F) = ((2 : ℕ) : F) by norm_num, CharP.cast_eq_zero F 2, zero_mul, zero_mul, add_zero]
  have hdiff_zero : ∀ y : F, (y ^ d = c₀ + φ (u + v) ∨ y ^ d = w * (c₀ + φ (u + v))) →
      (hPoly w c₀ φ d v).eval y = (gPoly w φ d u).eval y := by
    intro y hy
    have hsum : (hPoly w c₀ φ d v).eval y + (gPoly w φ d u).eval y =
        (y ^ d + (c₀ + φ (u + v))) * (y ^ d + w * (c₀ + φ (u + v))) := by
      simp only [hPoly, gPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, map_add]
      have hpow2 : y ^ (2 * d) = (y ^ d) ^ 2 := by rw [mul_comm, pow_mul]
      rw [hpow2]
      have hsq_uv : (c₀ + (φ u + φ v)) ^ 2 = (c₀ + φ v) ^ 2 + (φ u) ^ 2 := by
        rw [show c₀ + (φ u + φ v) = (c₀ + φ v) + φ u by ring, hsq]
      rw [show (y ^ d + (c₀ + (φ u + φ v))) * (y ^ d + w * (c₀ + (φ u + φ v))) =
            (y ^ d) ^ 2 + (1 + w) * (c₀ + (φ u + φ v)) * y ^ d + w * (c₀ + (φ u + φ v)) ^ 2 by ring]
      rw [hsq_uv]; ring
    have hrhs0 : (y ^ d + (c₀ + φ (u + v))) * (y ^ d + w * (c₀ + φ (u + v))) = 0 := by
      rcases hy with h0 | h1
      · rw [h0, hadd_self, zero_mul]
      · rw [h1, hadd_self, mul_zero]
    have hsum0 : (hPoly w c₀ φ d v).eval y + (gPoly w φ d u).eval y = 0 := hsum.trans hrhs0
    exact add_right_cancel (hsum0.trans (hadd_self ((gPoly w φ d u).eval y)).symm)
  funext j; fin_cases j
  · simp only [pow_zero, one_mul]; exact hdiff_zero x (Or.inl hx0)
  · simp only [pow_one]; exact hdiff_zero (γ * x) (Or.inr hx1)

set_option maxHeartbeats 1200000 in
/-- Shared characteristic-2 `s = 2` subfield-coset algebraic setup for any `k_W ≥ 2` and `0 < R < 1/2`. -/
lemma s2_char2_setup (k_W : ℕ) (hkW : 2 ≤ k_W) (R : ℝ) (hR0 : 0 < R)
    (hR_D0 : R < 1 / ((2 ^ (k_W + 1) : ℕ) : ℝ)) :
    ∃ (C_q : ℝ), 0 < C_q ∧
      ∀ N₀ : ℕ, ∃ (n d : ℕ) (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
        (γ w c₀ : F) (α : Fin n → F) (φ : (Fin (k_W + 1) → ZMod 2) →+ F)
        (G : (Fin (k_W + 1) → ZMod 2) → Finset (Fin n)),
        N₀ ≤ n ∧
        CharP F 2 ∧
        (Fintype.card F : ℝ) ≤ C_q * (n : ℝ) ∧
        ValidFRS F 2 n (Nat.floor (2 * R * (n : ℝ))) γ α ∧
        20 ≤ d ∧
        2 ^ (k_W + 1) * d < n ∧
        2 * d < Nat.floor (2 * R * (n : ℝ)) ∧
        R * (n : ℝ) - 2 ≤ (d : ℝ) ∧
        (d : ℝ) < R * (n : ℝ) ∧
        1 + w ≠ 0 ∧
        Function.Injective φ ∧
        (∀ x y, x ≠ y → Disjoint (G x) (G y)) ∧
        (∀ x, (G x).card = d) ∧
        (∀ x, ∀ i ∈ G x, (α i) ^ d = c₀ + φ x ∧ (γ * α i) ^ d = w * (c₀ + φ x)) := by
  classical
  let D₀ : ℕ := 2 ^ (k_W + 1)
  have hD₀_ge8 : 8 ≤ D₀ := by
    have : 2 ^ 3 ≤ 2 ^ (k_W + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp [D₀]; omega
  have hR_half : R < 1 / 2 := by
    have hD0_r : (8 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hD₀_ge8
    have : 1 / ((2 ^ (k_W + 1) : ℕ) : ℝ) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hD0_r
    linarith
  -- Choose r large enough that 2^r > D₀^2, k_W + 1 ≤ r, and 3 / R < 2^r - 1
  have hex_r : ∃ r : ℕ, k_W + 1 ≤ r ∧ D₀ ^ 2 < 2 ^ r ∧ 3 / R < ((2 ^ r - 1 : ℕ) : ℝ) := by
    let B := max (k_W + 1) (max (D₀ ^ 2 + 2) (Nat.ceil (3 / R) + 2))
    refine ⟨B, le_max_left _ _, ?_, ?_⟩
    · have h1 : B < 2 ^ B := Nat.lt_two_pow_self
      have h2 : D₀ ^ 2 + 2 ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
      omega
    · have h1 : B < 2 ^ B := Nat.lt_two_pow_self
      have h2 : Nat.ceil (3 / R) + 2 ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
      have h3 : Nat.ceil (3 / R) < 2 ^ B - 1 := by omega
      have h4 : (Nat.ceil (3 / R) : ℝ) < ((2 ^ B - 1 : ℕ) : ℝ) := by exact_mod_cast h3
      have h5 : 3 / R ≤ (Nat.ceil (3 / R) : ℝ) := Nat.le_ceil (3 / R)
      linarith
  rcases hex_r with ⟨r, hr_kW, hr_D0, hr_R⟩
  let N_d : ℕ := 2 ^ r - 1
  have hNd_ge64 : 64 ≤ N_d := by
    have : 64 ≤ D₀ ^ 2 := by nlinarith
    dsimp [N_d]; omega
  haveI : NeZero N_d := ⟨by omega⟩
  have hNd_gt_3R : 3 / R < (N_d : ℝ) := hr_R
  refine ⟨(N_d : ℝ) * R + 2, by positivity, ?_⟩
  intro N₀
  -- Choose t ≥ 1 so that d = (2^(r*t) - 1) / N_d is large enough
  let D_min : ℕ := max (N₀ + 20) (max (Nat.ceil (20 / R) + 20)
    (Nat.ceil (20 / (R * ((N_d : ℝ) / 3 - 1 / R))) + 20))
  have hex_t : ∃ t : ℕ, 1 ≤ t ∧ D_min ≤ (2 ^ (r * t) - 1) / N_d := by
    let t := max 1 (N_d * (D_min + 1) + 2)
    have hlt : N_d * D_min + N_d < 2 ^ (r * t) := by
      have h1 : r * t < 2 ^ (r * t) := Nat.lt_two_pow_self
      have h2 : t ≤ r * t := Nat.le_mul_of_pos_left t (by omega)
      have h3 : N_d * (D_min + 1) + 2 ≤ t := le_max_right _ _
      have h4 : N_d * (D_min + 1) = N_d * D_min + N_d := by ring
      omega
    have hdvd : N_d ∣ 2 ^ (r * t) - 1 := pow_sub_one_dvd_pow_mul_sub_one 2 r t
    have hmul : N_d * ((2 ^ (r * t) - 1) / N_d) = 2 ^ (r * t) - 1 := Nat.mul_div_cancel' hdvd
    refine ⟨t, le_max_left _ _, ?_⟩
    by_contra hlt'; push Not at hlt'
    have : N_d * ((2 ^ (r * t) - 1) / N_d) + N_d ≤ N_d * D_min := by nlinarith
    omega
  rcases hex_t with ⟨t, ht1, hd_ge⟩
  have hrt_pos : 0 < r * t := Nat.mul_pos (by omega) (by omega)
  let F := GaloisField 2 (r * t)
  letI : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = 2 ^ (r * t) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 (r * t) (by omega)
  have hcharF : CharP F 2 := inferInstance
  let q := Fintype.card F
  let d := (q - 1) / N_d
  have hdvd : N_d ∣ q - 1 := by dsimp [q]; rw [hcardF]; exact pow_sub_one_dvd_pow_mul_sub_one 2 r t
  have hq_eq : N_d * d = q - 1 := Nat.mul_div_cancel' hdvd
  have hd_ge' : D_min ≤ d := by dsimp [d, q]; rw [hcardF]; exact hd_ge
  let n := Nat.floor (((d + 1 : ℕ) : ℝ) / R) + 1
  let k := Nat.floor (2 * R * (n : ℝ))
  have hd_ge20 : 20 ≤ d := le_trans (le_trans (by omega : 20 ≤ N₀ + 20) (le_max_left _ _)) hd_ge'
  have hn_ge_N0 : N₀ ≤ n := by
    have h1 : (d + 1 : ℝ) < ((d + 1 : ℕ) : ℝ) / R := by
      rw [lt_div_iff₀ hR0]; push_cast; nlinarith
    have h2 : d + 1 ≤ Nat.floor (((d + 1 : ℕ) : ℝ) / R) :=
      Nat.le_floor (by push_cast at h1 ⊢; linarith)
    have : N₀ + 20 ≤ d := le_trans (le_max_left _ _) hd_ge'
    dsimp [n]; omega
  have hRn_ge : ((d + 1 : ℕ) : ℝ) < R * (n : ℝ) := by
    have hlt := Nat.lt_floor_add_one (((d + 1 : ℕ) : ℝ) / R)
    have h1 := mul_lt_mul_of_pos_left hlt hR0
    have heq : R * (((d + 1 : ℕ) : ℝ) / R) = ((d + 1 : ℕ) : ℝ) := mul_div_cancel₀ _ (ne_of_gt hR0)
    have hncast : (n : ℝ) = (Nat.floor (((d + 1 : ℕ) : ℝ) / R) : ℝ) + 1 := by dsimp [n]; push_cast; rfl
    rw [hncast]; linarith
  have hRn_le : R * (n : ℝ) ≤ ((d + 1 : ℕ) : ℝ) + R := by
    have hle := Nat.floor_le (div_nonneg (Nat.cast_nonneg (d + 1)) (le_of_lt hR0))
    have h1 := mul_le_mul_of_nonneg_left hle (le_of_lt hR0)
    have heq : R * (((d + 1 : ℕ) : ℝ) / R) = ((d + 1 : ℕ) : ℝ) := mul_div_cancel₀ _ (ne_of_gt hR0)
    have hncast : (n : ℝ) = (Nat.floor (((d + 1 : ℕ) : ℝ) / R) : ℝ) + 1 := by dsimp [n]; push_cast; rfl
    rw [hncast]; linarith
  have hk_gt_2d : 2 * d < k := by
    have : 2 * d + 2 ≤ k := Nat.le_floor (by push_cast at hRn_ge ⊢; linarith)
    omega
  have hd_lb : R * (n : ℝ) - 2 ≤ (d : ℝ) := by push_cast at hRn_le; linarith
  have hd_lt_Rn : (d : ℝ) < R * (n : ℝ) := by push_cast at hRn_ge; linarith
  -- Primitive root γ and w = γ^d
  obtain ⟨γ, hγ_ne, hγ_gen⟩ := exists_prim_root F
  have hq_pos : 1 < q := by dsimp [q]; rw [hcardF]; exact one_lt_pow₀ (by omega) (by omega)
  have hγ_inj : Function.Injective (fun j : Fin (q - 1) => γ ^ j.val) := by
    intro a b hab
    have hord : orderOf γ = q - 1 := hγ_gen
    by_contra hne
    have hlt : a.val < b.val ∨ b.val < a.val := lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    rcases hlt with h | h
    · have hpow1 : γ ^ (b.val - a.val) = 1 := by
        have h1 : γ ^ a.val * γ ^ (b.val - a.val) = γ ^ a.val * 1 := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt h), mul_one]; exact hab.symm
        exact mul_left_cancel₀ (pow_ne_zero _ hγ_ne) h1
      have hdvd' := orderOf_dvd_of_pow_eq_one hpow1; rw [hord] at hdvd'
      have := Nat.le_of_dvd (by omega) hdvd'; omega
    · have hpow1 : γ ^ (a.val - b.val) = 1 := by
        have h1 : γ ^ b.val * γ ^ (a.val - b.val) = γ ^ b.val * 1 := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt h), mul_one]; exact hab
        exact mul_left_cancel₀ (pow_ne_zero _ hγ_ne) h1
      have hdvd' := orderOf_dvd_of_pow_eq_one hpow1; rw [hord] at hdvd'
      have := Nat.le_of_dvd (by omega) hdvd'; omega
  let w : F := γ ^ d
  have hw_ne0 : w ≠ 0 := pow_ne_zero d hγ_ne
  have hw_pow : w ^ N_d = 1 := by
    dsimp [w]; rw [← pow_mul]
    have hpow : d * N_d = orderOf γ := by rw [mul_comm, hq_eq]; exact hγ_gen.symm
    rw [hpow]; exact pow_orderOf_eq_one γ
  have hw_inj : Function.Injective (fun e : ZMod N_d => w ^ e.val) := by
    intro a b hab
    have h1 : γ ^ (d * a.val) = γ ^ (d * b.val) := by simpa [w, pow_mul] using hab
    have hlt1 : d * a.val < q - 1 := by rw [← hq_eq]; have := a.val_lt; nlinarith
    have hlt2 : d * b.val < q - 1 := by rw [← hq_eq]; have := b.val_lt; nlinarith
    have h2 := congrArg Fin.val (hγ_inj (a₁ := ⟨_, hlt1⟩) (a₂ := ⟨_, hlt2⟩) h1)
    dsimp only at h2
    have hval : a.val = b.val := by nlinarith
    exact (ZMod.val_injective N_d) hval
  have hw_ne1 : w ≠ 1 := by
    intro h
    have h1 : w ^ (1 : ZMod N_d).val = w ^ (0 : ZMod N_d).val := by
      have hv1 : (1 : ZMod N_d).val = 1 := ZMod.val_one_eq_one_mod N_d |> fun h' => by rw [h', Nat.one_mod_eq_one.mpr (by omega)]
      simp [hv1, h]
    have h01 := hw_inj h1
    have hv1 : (1 : ZMod N_d).val = 1 := ZMod.val_one_eq_one_mod N_d |> fun h' => by rw [h', Nat.one_mod_eq_one.mpr (by omega)]
    have := congrArg ZMod.val h01; simp [hv1] at this
  have h1w_ne0 : 1 + w ≠ 0 := by
    intro h
    have hadd_self : (1 : F) + 1 = 0 := by
      rw [← two_mul, show (2 : F) = ((2 : ℕ) : F) by norm_num, CharP.cast_eq_zero F 2, zero_mul]
    exact hw_ne1 (add_left_cancel (h.trans hadd_self.symm))
  -- ZMod-2 subspace K_r = {x : F | x^(2^r) = x} of cardinality 2^r and finrank r
  let K_r : Submodule (ZMod 2) F := {
    carrier := {x : F | x ^ (2 ^ r) = x}
    zero_mem' := zero_pow (by positivity)
    add_mem' := fun {a b} ha hb => by
      change (a + b) ^ (2 ^ r) = a + b
      rw [add_pow_char_pow (p := 2) a b r, ha, hb]
    smul_mem' := fun c {a} ha => by
      fin_cases c
      · change ((0 : ZMod 2) • a) ^ (2 ^ r) = (0 : ZMod 2) • a
        rw [zero_smul, zero_pow (by positivity)]
      · change ((1 : ZMod 2) • a) ^ (2 ^ r) = (1 : ZMod 2) • a
        rw [one_smul]; exact ha
  }
  have hKr_set : (Finset.univ.filter fun x : F => x ∈ K_r) =
      insert (0 : F) ((Finset.univ : Finset (ZMod N_d)).image fun e => w ^ e.val) := by
    let P_Kr : Polynomial F := Polynomial.X ^ (2 ^ r) - Polynomial.X
    have hP_ne0 : P_Kr ≠ 0 := fun h => by
      have hc := congrArg (fun P => P.coeff (2 ^ r)) h
      have h2r : 2 ^ r ≠ 1 := by
        have : 8 ≤ 2 ^ r := by nlinarith
        omega
      simp [P_Kr, Polynomial.coeff_X, h2r.symm] at hc
    have hP_deg : P_Kr.natDegree ≤ 2 ^ r := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (Polynomial.natDegree_X_pow_le _) ?_)
      have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      exact le_trans Polynomial.natDegree_X_le this
    have hsub : insert (0 : F) ((Finset.univ : Finset (ZMod N_d)).image fun e => w ^ e.val) ⊆
        Finset.univ.filter fun x : F => x ∈ K_r := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact K_r.zero_mem
      · rcases Finset.mem_image.mp hx' with ⟨e, _, rfl⟩
        change (w ^ e.val) ^ (2 ^ r) = w ^ e.val
        have h2r_eq : 2 ^ r = N_d + 1 := by dsimp [N_d]; have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega
        rw [h2r_eq, pow_succ, ← pow_mul, mul_comm e.val N_d, pow_mul, hw_pow, one_pow, one_mul]
    have hcard_lhs : (insert (0 : F) ((Finset.univ : Finset (ZMod N_d)).image fun e => w ^ e.val)).card = 2 ^ r := by
      have h0_not : (0 : F) ∉ (Finset.univ : Finset (ZMod N_d)).image fun e => w ^ e.val := by
        intro h; rcases Finset.mem_image.mp h with ⟨e, _, he⟩
        exact pow_ne_zero _ hw_ne0 he
      rw [Finset.card_insert_of_notMem h0_not, Finset.card_image_of_injective _ hw_inj,
          Finset.card_univ, ZMod.card]
      dsimp [N_d]; have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega
    have hcard_rhs : (Finset.univ.filter fun x : F => x ∈ K_r).card ≤ 2 ^ r := by
      have hroots : ∀ x ∈ Finset.univ.filter (fun x : F => x ∈ K_r), x ∈ P_Kr.roots := fun x hx => by
        rw [Polynomial.mem_roots hP_ne0, Polynomial.IsRoot.def]
        simp only [P_Kr, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
        exact (Finset.mem_filter.mp hx).2
      calc (Finset.univ.filter fun x : F => x ∈ K_r).card
          ≤ P_Kr.roots.toFinset.card := Finset.card_le_card fun x hx => Multiset.mem_toFinset.mpr (hroots x hx)
        _ ≤ P_Kr.roots.card := Multiset.toFinset_card_le _
        _ ≤ P_Kr.natDegree := Polynomial.card_roots' P_Kr
        _ ≤ 2 ^ r := hP_deg
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hKr_card : Fintype.card K_r = 2 ^ r := by
    rw [Fintype.card_subtype, hKr_set]
    have h0_not : (0 : F) ∉ (Finset.univ : Finset (ZMod N_d)).image fun e => w ^ e.val := by
      intro h; rcases Finset.mem_image.mp h with ⟨e, _, he⟩
      exact pow_ne_zero _ hw_ne0 he
    rw [Finset.card_insert_of_notMem h0_not, Finset.card_image_of_injective _ hw_inj,
        Finset.card_univ, ZMod.card]
    dsimp [N_d]; have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega
  have hKr_finrank : Module.finrank (ZMod 2) K_r = r := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := K_r)
    rw [hKr_card, ZMod.card] at h1
    exact (Nat.pow_right_injective (by omega : 2 ≤ 2) h1).symm
  -- Build injective ZMod 2-linear embedding φ : (Fin (k_W + 1) → ZMod 2) →+ F into K_r
  let bKr : Module.Basis (Fin r) (ZMod 2) K_r := Module.finBasisOfFinrankEq (ZMod 2) K_r hKr_finrank
  let φ_lin : (Fin (k_W + 1) → ZMod 2) →ₗ[ZMod 2] K_r :=
    LinearMap.lsum (ZMod 2) (fun _ => ZMod 2) (ZMod 2) fun j : Fin (k_W + 1) =>
      LinearMap.toSpanSingleton (ZMod 2) K_r (bKr ⟨j.val, lt_of_lt_of_le j.isLt hr_kW⟩)
  let φ : (Fin (k_W + 1) → ZMod 2) →+ F := (K_r.subtype.comp φ_lin).toAddMonoidHom
  have hφ_mem : ∀ x, φ x ∈ K_r := fun x => (φ_lin x).property
  have hφ_inj : Function.Injective φ := by
    have hlin_inj : Function.Injective φ_lin := by
      rw [injective_iff_map_eq_zero]; intro x hx
      have hsum0 : ∑ j : Fin (k_W + 1), x j • bKr ⟨j.val, lt_of_lt_of_le j.isLt hr_kW⟩ = 0 := by
        simpa [φ_lin] using hx
      have hli := bKr.linearIndependent.comp (fun j : Fin (k_W + 1) => (⟨j.val, lt_of_lt_of_le j.isLt hr_kW⟩ : Fin r))
        (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))
      have hzero := (Fintype.linearIndependent_iff.mp hli) x hsum0
      funext j; exact hzero j
    exact Subtype.val_injective.comp hlin_inj
  -- Choose shift c₀ ∈ K_r avoiding F_bad = {(φ x + w * φ y) / (1 + w) | x, y}
  let W_fin : Finset (Fin (k_W + 1) → ZMod 2) := Finset.univ
  have hW_card : W_fin.card = D₀ := by simp [W_fin, D₀]
  let F_bad : Finset F := (W_fin ×ˢ W_fin).image fun p => (φ p.1 + w * φ p.2) / (1 + w)
  have hbad_lt : F_bad.card < (Finset.univ.filter fun x : F => x ∈ K_r).card := by
    have h1 : F_bad.card ≤ (W_fin ×ˢ W_fin).card := Finset.card_image_le
    rw [Finset.card_product, hW_card] at h1
    have h2 : (Finset.univ.filter fun x : F => x ∈ K_r).card = 2 ^ r := by
      rw [← Fintype.card_subtype]; exact hKr_card
    have : D₀ * D₀ = D₀ ^ 2 := (sq D₀).symm
    omega
  have hex_c0 : ∃ c₀ ∈ Finset.univ.filter (fun x : F => x ∈ K_r), c₀ ∉ F_bad := by
    by_contra hall; push Not at hall
    have hsub : Finset.univ.filter (fun x : F => x ∈ K_r) ⊆ F_bad := hall
    have := Finset.card_le_card hsub; omega
  rcases hex_c0 with ⟨c₀, hc0_Kr_mem, hc0_not_bad⟩
  have hc0_Kr : c₀ ∈ K_r := (Finset.mem_filter.mp hc0_Kr_mem).2
  have hc_ne0 : ∀ x, c₀ + φ x ≠ 0 := by
    intro x h0
    apply hc0_not_bad
    refine Finset.mem_image.mpr ⟨(x, x), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    have hadd_self : ∀ a : F, a + a = 0 := fun a => by
      rw [← two_mul, show (2 : F) = ((2 : ℕ) : F) by norm_num, CharP.cast_eq_zero F 2, zero_mul]
    have hc0_eq : c₀ = φ x := add_right_cancel (h0.trans (hadd_self (φ x)).symm)
    rw [hc0_eq]; field_simp [h1w_ne0]
  have hc_disj_w : ∀ x y, c₀ + φ x ≠ w * (c₀ + φ y) := by
    intro x y heq
    apply hc0_not_bad
    refine Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    have hadd_self : ∀ a : F, a + a = 0 := fun a => by
      rw [← two_mul, show (2 : F) = ((2 : ℕ) : F) by norm_num, CharP.cast_eq_zero F 2, zero_mul]
    have h1 : (1 + w) * c₀ = φ x + w * φ y := by
      have hsum : (c₀ + φ x) + w * (c₀ + φ y) = 0 := by rw [heq, hadd_self]
      have h2 : (1 + w) * c₀ + (φ x + w * φ y) = 0 := by linear_combination hsum
      exact add_right_cancel (h2.trans (hadd_self (φ x + w * φ y)).symm)
    rw [← h1, mul_div_cancel_left₀ _ h1w_ne0]
  -- Map each x : Fin (k_W + 1) → ZMod 2 to the unique e(x) : ZMod N_d with w^(e x).val = c₀ + φ x
  have hex_e : ∀ x, ∃ e : ZMod N_d, w ^ e.val = c₀ + φ x := by
    intro x
    have hmem : c₀ + φ x ∈ Finset.univ.filter (fun z : F => z ∈ K_r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, K_r.add_mem hc0_Kr (hφ_mem x)⟩
    rw [hKr_set] at hmem
    rcases Finset.mem_insert.mp hmem with h0 | hpow
    · exact absurd h0 (hc_ne0 x)
    · rcases Finset.mem_image.mp hpow with ⟨e, _, he⟩
      exact ⟨e, he⟩
  let eOf : (Fin (k_W + 1) → ZMod 2) → ZMod N_d := fun x => (hex_e x).choose
  have heOf_spec : ∀ x, w ^ (eOf x).val = c₀ + φ x := fun x => (hex_e x).choose_spec
  have heOf_inj : Function.Injective eOf := fun x y h =>
    hφ_inj (add_left_cancel ((heOf_spec x).symm.trans ((congrArg (fun e : ZMod N_d => w ^ e.val) h).trans (heOf_spec y))))
  have hw_succ : ∀ e : ZMod N_d, w ^ (e + 1).val = w * w ^ e.val := by
    intro e
    have hval : (e + 1).val = (e.val + 1) % N_d := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
    rw [hval]
    by_cases hlt : e.val + 1 < N_d
    · rw [Nat.mod_eq_of_lt hlt, pow_succ']
    · have heq : e.val + 1 = N_d := by have := e.val_lt; omega
      calc w ^ ((e.val + 1) % N_d) = w ^ (N_d % N_d) := by rw [heq]
        _ = 1 := by simp
        _ = w ^ N_d := hw_pow.symm
        _ = w ^ (e.val + 1) := by rw [heq]
        _ = w * w ^ e.val := pow_succ' w e.val
  let A_cos : Finset (ZMod N_d) := Finset.univ.image eOf
  have hA_disj : Disjoint A_cos (A_cos.image (· + 1)) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨e', he', heq⟩
    rcases Finset.mem_image.mp he' with ⟨y, _, rfl⟩
    have h1 : c₀ + φ x = w * (c₀ + φ y) := by
      rw [← heOf_spec x, ← heOf_spec y, ← hw_succ, heq]
    exact hc_disj_w x y h1
  -- Extend A_cos to a maximal packing P_cos ⊇ A_cos with N_d ≤ 3 * P_cos.card
  obtain ⟨P_cos, hAP, hP_disj, hP_card⟩ := maximal_adj_packing N_d (by omega) A_cos hA_disj
  -- Verify n ≤ P_cos.card * d (using 3 / R < N_d and D_min ≤ d)
  have hn_le_Pd : n ≤ P_cos.card * d := by
    have h1R_lt : 1 / R < (N_d : ℝ) / 3 := by
      have : 3 * (1 / R) < (N_d : ℝ) := by rw [mul_one_div]; exact hNd_gt_3R
      linarith
    have hgap_pos : 0 < R * ((N_d : ℝ) / 3 - 1 / R) := mul_pos hR0 (by linarith)
    have hd_big : 20 / (R * ((N_d : ℝ) / 3 - 1 / R)) ≤ (d : ℝ) := by
      have h1 : Nat.ceil (20 / (R * ((N_d : ℝ) / 3 - 1 / R))) ≤ d :=
        le_trans (by omega : Nat.ceil (20 / (R * ((N_d : ℝ) / 3 - 1 / R))) ≤
            Nat.ceil (20 / (R * ((N_d : ℝ) / 3 - 1 / R))) + 20)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hd_ge'))
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have h20 : 20 ≤ (d : ℝ) * (R * ((N_d : ℝ) / 3 - 1 / R)) := (div_le_iff₀ hgap_pos).mp hd_big
    have hR_prod : (d : ℝ) * (R * ((N_d : ℝ) / 3 - 1 / R)) = R * ((N_d : ℝ) / 3 * (d : ℝ)) - (d : ℝ) := by
      field_simp [ne_of_gt hR0]
    have hP_ge : (N_d : ℝ) / 3 ≤ (P_cos.card : ℝ) := by
      have : (N_d : ℝ) ≤ 3 * (P_cos.card : ℝ) := by exact_mod_cast hP_card
      linarith
    have hRn_le_P : R * (n : ℝ) ≤ R * ((P_cos.card : ℝ) * (d : ℝ)) := by
      have h1 : R * (n : ℝ) ≤ (d : ℝ) + 1 + R := by push_cast at hRn_le; linarith
      have h2 : (N_d : ℝ) / 3 * (d : ℝ) ≤ (P_cos.card : ℝ) * (d : ℝ) :=
        mul_le_mul_of_nonneg_right hP_ge (Nat.cast_nonneg d)
      have h3 : R * ((N_d : ℝ) / 3 * (d : ℝ)) ≤ R * ((P_cos.card : ℝ) * (d : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (le_of_lt hR0)
      linarith
    have hle_r : (n : ℝ) ≤ (P_cos.card : ℝ) * (d : ℝ) := le_of_mul_le_mul_left hRn_le_P hR0
    exact_mod_cast hle_r
  -- Order P_cos with A_cos first: enumerate A_cos by x : Fin (k_W + 1) → ZMod 2, then P_cos \ A_cos
  let P_extra : Finset (ZMod N_d) := P_cos \ A_cos
  have hP_split : D₀ + P_extra.card = P_cos.card := by
    have hAc : A_cos.card = D₀ := by rw [Finset.card_image_of_injective _ heOf_inj]; exact hW_card
    have hsdiff : P_extra.card = P_cos.card - A_cos.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAP]
    have hle : A_cos.card ≤ P_cos.card := Finset.card_le_card hAP
    omega
  let eW : Fin D₀ ≃ (Fin (k_W + 1) → ZMod 2) := (Fintype.equivFinOfCardEq (by simp [D₀])).symm
  let eEx : Fin P_extra.card ≃ {z : ZMod N_d // z ∈ P_extra} := (Fintype.equivFinOfCardEq (by simp)).symm
  let cosetOf : Fin P_cos.card → ZMod N_d := fun m =>
    if hm : m.val < D₀ then eOf (eW ⟨m.val, hm⟩)
    else (eEx ⟨m.val - D₀, by omega⟩).val
  have hcoset_mem : ∀ m : Fin P_cos.card, cosetOf m ∈ P_cos := fun m => by
    dsimp only [cosetOf]; split_ifs with hm
    · exact hAP (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · exact (Finset.mem_sdiff.mp (eEx ⟨m.val - D₀, by omega⟩).property).1
  have hcoset_inj : Function.Injective cosetOf := by
    intro m₁ m₂ heq
    dsimp only [cosetOf] at heq
    split_ifs at heq with h1 h2 h3
    · have := eW.injective (heOf_inj heq); exact Fin.ext (by simpa using congrArg Fin.val this)
    · exfalso
      have hmemA : (eEx ⟨m₂.val - D₀, by omega⟩).val ∈ A_cos :=
        heq ▸ Finset.mem_image_of_mem eOf (Finset.mem_univ (eW ⟨m₁.val, h1⟩))
      exact (Finset.mem_sdiff.mp (eEx ⟨m₂.val - D₀, by omega⟩).property).2 hmemA
    · exfalso
      have hmemA : (eEx ⟨m₁.val - D₀, by omega⟩).val ∈ A_cos :=
        heq.symm ▸ Finset.mem_image_of_mem eOf (Finset.mem_univ (eW ⟨m₂.val, h3⟩))
      exact (Finset.mem_sdiff.mp (eEx ⟨m₁.val - D₀, by omega⟩).property).2 hmemA
    · have := eEx.injective (Subtype.ext heq); exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
  -- Define α(i) = γ ^ ((cosetOf (i / d)).val + N_d * (i % d))
  have hdiv_lt_P : ∀ i : Fin n, i.val / d < P_cos.card := fun i =>
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_of_lt_of_le i.isLt hn_le_Pd)
  let α : Fin n → F := fun i => γ ^ ((cosetOf ⟨i.val / d, hdiv_lt_P i⟩).val + N_d * (i.val % d))
  -- Verify ValidFRS F 2 n k γ α!
  have hvalid : ValidFRS F 2 n k γ α := {
    hs := by omega
    hn := by dsimp [n]; omega
    hk_pos := by omega
    hk_le := by
      have hle_r : 2 * R * (n : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by push_cast; nlinarith
      exact Nat.floor_le_of_le hle_r
    hq := by
      have h2P : 2 * P_cos.card ≤ N_d := by
        have hU : (P_cos ∪ P_cos.image (· + 1)).card = 2 * P_cos.card := by
          rw [Finset.card_union_of_disjoint hP_disj, Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)]; omega
        have hle : (P_cos ∪ P_cos.image (· + 1)).card ≤ N_d := by
          simpa [ZMod.card] using Finset.card_le_univ (P_cos ∪ P_cos.image (· + 1))
        omega
      have : 2 * n ≤ N_d * d := by nlinarith
      dsimp [q] at hq_eq; omega
    hγ_ne := hγ_ne
    hγ_gen := hγ_gen
    hα_ne := fun i => pow_ne_zero _ hγ_ne
    hdistinct := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h => by
      -- Compare γ^((cosetOf(i/d)).val + j + N_d*(i%d)) in Fˣ; first take d-th power to get w^(cosetOf(i/d) + j)!
      have hpow_d : (γ ^ j₁.val * α i₁) ^ d = (γ ^ j₂.val * α i₂) ^ d := congrArg (· ^ d) h
      have hcalc : ∀ (i : Fin n) (j : Fin 2), (γ ^ j.val * α i) ^ d =
          w ^ (cosetOf ⟨i.val / d, hdiv_lt_P i⟩ + (j.val : ZMod N_d)).val := by
        intro i j
        have hpow_ord : N_d * d = orderOf γ := by rw [hq_eq]; exact hγ_gen.symm
        have h1 : (γ ^ j.val * α i) ^ d = w ^ j.val * w ^ (cosetOf ⟨i.val / d, hdiv_lt_P i⟩).val := by
          dsimp [α, w]
          rw [mul_pow, ← pow_mul, mul_comm j.val d, pow_mul]
          congr 1
          rw [← pow_mul, add_mul, pow_add, mul_comm ((cosetOf ⟨i.val / d, hdiv_lt_P i⟩).val) d, pow_mul,
              show N_d * (i.val % d) * d = (N_d * d) * (i.val % d) by ring,
              pow_mul, hpow_ord, pow_orderOf_eq_one, one_pow, mul_one]
        rw [h1]
        fin_cases j
        · simp
        · simp only [Fin.val_one, pow_one, Nat.cast_one]; exact (hw_succ _).symm
      rw [hcalc i₁ j₁, hcalc i₂ j₂] at hpow_d
      have hz_eq : cosetOf ⟨i₁.val / d, hdiv_lt_P i₁⟩ + (j₁.val : ZMod N_d) =
          cosetOf ⟨i₂.val / d, hdiv_lt_P i₂⟩ + (j₂.val : ZMod N_d) := hw_inj hpow_d
      have hj_eq : j₁ = j₂ := by
        fin_cases j₁ <;> fin_cases j₂
        · rfl
        · exfalso
          simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one, Nat.cast_one] at hz_eq
          have hmem : cosetOf ⟨i₁.val / d, hdiv_lt_P i₁⟩ ∈ P_cos.image (· + 1) := by
            rw [hz_eq]; exact Finset.mem_image_of_mem (· + 1) (hcoset_mem _)
          exact Finset.disjoint_left.mp hP_disj (hcoset_mem _) hmem
        · exfalso
          simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one, Nat.cast_one] at hz_eq
          have hmem : cosetOf ⟨i₂.val / d, hdiv_lt_P i₂⟩ ∈ P_cos.image (· + 1) := by
            rw [← hz_eq]; exact Finset.mem_image_of_mem (· + 1) (hcoset_mem _)
          exact Finset.disjoint_left.mp hP_disj (hcoset_mem _) hmem
        · rfl
      subst hj_eq
      have hcos_eq : cosetOf ⟨i₁.val / d, hdiv_lt_P i₁⟩ = cosetOf ⟨i₂.val / d, hdiv_lt_P i₂⟩ :=
        add_right_cancel hz_eq
      have hdiv_eq : i₁.val / d = i₂.val / d := congrArg Fin.val (hcoset_inj hcos_eq)
      -- Now cancel γ^j₁.val from h and compare exponents mod q - 1!
      have hα_eq : α i₁ = α i₂ := mul_left_cancel₀ (pow_ne_zero _ hγ_ne) h
      have hlt1 : (cosetOf ⟨i₁.val / d, hdiv_lt_P i₁⟩).val + N_d * (i₁.val % d) < q - 1 := by
        rw [← hq_eq]; have := (cosetOf ⟨i₁.val / d, hdiv_lt_P i₁⟩).val_lt; have := Nat.mod_lt i₁.val (by omega : 0 < d); nlinarith
      have hlt2 : (cosetOf ⟨i₂.val / d, hdiv_lt_P i₂⟩).val + N_d * (i₂.val % d) < q - 1 := by
        rw [← hq_eq]; have := (cosetOf ⟨i₂.val / d, hdiv_lt_P i₂⟩).val_lt; have := Nat.mod_lt i₂.val (by omega : 0 < d); nlinarith
      have hexp := congrArg Fin.val (hγ_inj (a₁ := ⟨_, hlt1⟩) (a₂ := ⟨_, hlt2⟩) hα_eq)
      dsimp only at hexp
      rw [hcos_eq] at hexp
      have hmod_eq : i₁.val % d = i₂.val % d := by
        have h1 : N_d * (i₁.val % d) = N_d * (i₂.val % d) := Nat.add_left_cancel hexp
        exact Nat.eq_of_mul_eq_mul_left (by omega) h1
      exact Prod.ext (Fin.ext (by
        have h1 := Nat.div_add_mod i₁.val d; have h2 := Nat.div_add_mod i₂.val d
        rw [hdiv_eq, hmod_eq] at h1; exact h1.symm.trans h2)) rfl
  }
  have hq_le : (Fintype.card F : ℝ) ≤ ((N_d : ℝ) * R + 2) * (n : ℝ) := by
    have hq1 : q = N_d * d + 1 := by rw [hq_eq, Nat.sub_add_cancel (le_of_lt hq_pos)]
    have h1 : (q : ℝ) = (N_d : ℝ) * (d : ℝ) + 1 := by exact_mod_cast hq1
    have h3 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hvalid.hn
    change (q : ℝ) ≤ _; nlinarith
  -- D₀ * d < n follows from R < 1 / D₀ and d < R * n
  have hD0d_lt_n : D₀ * d < n := by
    have hD0_pos : (0 : ℝ) < (D₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (D₀ : ℝ) * R < 1 := by
      have := (lt_div_iff₀ hD0_pos).mp (by dsimp [D₀]; exact hR_D0)
      linarith
    have h2 : ((D₀ * d : ℕ) : ℝ) * R < R * (n : ℝ) := by
      push_cast; nlinarith
    have h3 : ((D₀ * d : ℕ) : ℝ) < (n : ℝ) :=
      lt_of_mul_lt_mul_right (by linarith : ((D₀ * d : ℕ) : ℝ) * R < (n : ℝ) * R) (le_of_lt hR0)
    exact_mod_cast h3
  -- Define the D₀ disjoint block groups G x = {i : Fin n | i.val / d = (eW.symm x).val}
  let G : (Fin (k_W + 1) → ZMod 2) → Finset (Fin n) := fun x =>
    Finset.univ.filter fun i : Fin n => i.val / d = (eW.symm x).val
  have hG_disj : ∀ x y, x ≠ y → Disjoint (G x) (G y) := by
    intro x y hxy; rw [Finset.disjoint_left]; intro i hx hy
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hy).2
    exact hxy (eW.symm.injective (Fin.ext (h1.symm.trans h2)))
  have hG_card : ∀ x, (G x).card = d := by
    intro x
    let a := (eW.symm x).val
    have ha : a < D₀ := (eW.symm x).isLt
    have hbij : (Finset.univ : Finset (Fin d)).image
        (fun u : Fin d => (⟨a * d + u.val, by
          have : a * d + u.val < D₀ * d := by nlinarith [u.isLt]
          omega⟩ : Fin n)) = G x := by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, G, Finset.mem_filter]
      constructor
      · rintro ⟨u, rfl⟩
        change (a * d + u.val) / d = a
        rw [Nat.mul_comm a d, Nat.mul_add_div (by omega), Nat.div_eq_of_lt u.isLt, add_zero]
      · intro hdiv
        refine ⟨⟨i.val % d, Nat.mod_lt _ (by omega)⟩, Fin.ext ?_⟩
        have := Nat.div_add_mod i.val d; rw [hdiv] at this; linarith
    rw [← hbij, Finset.card_image_of_injective _ (fun u v h => Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_fin]
  have hG_pow : ∀ x, ∀ i ∈ G x, (α i) ^ d = c₀ + φ x ∧ (γ * α i) ^ d = w * (c₀ + φ x) := by
    intro x i hi
    have hdiv : i.val / d = (eW.symm x).val := (Finset.mem_filter.mp hi).2
    have hcos_eq : cosetOf ⟨i.val / d, hdiv_lt_P i⟩ = eOf x := by
      dsimp only [cosetOf]
      have hlt : i.val / d < D₀ := hdiv ▸ (eW.symm x).isLt
      rw [dif_pos hlt]
      have heq : (⟨i.val / d, hlt⟩ : Fin D₀) = eW.symm x := Fin.ext hdiv
      rw [heq, Equiv.apply_symm_apply]
    have hpow_ord : N_d * d = orderOf γ := by rw [hq_eq]; exact hγ_gen.symm
    have hαd : (α i) ^ d = c₀ + φ x := by
      dsimp only [α]
      rw [hcos_eq, ← pow_mul, add_mul, pow_add, mul_comm (eOf x).val d, pow_mul,
          show N_d * (i.val % d) * d = (N_d * d) * (i.val % d) by ring,
          pow_mul, hpow_ord, pow_orderOf_eq_one, one_pow, mul_one]
      exact heOf_spec x
    refine ⟨hαd, ?_⟩
    rw [mul_pow, hαd]
  exact ⟨n, d, F, inferInstance, inferInstance, inferInstance, γ, w, c₀, α, φ, G,
    hn_ge_N0, hcharF, hq_le, hvalid, hd_ge20, hD0d_lt_n, hk_gt_2d, hd_lb, hd_lt_Rn,
    h1w_ne0, hφ_inj, hG_disj, hG_card, hG_pow⟩

end S2Helpers

/-! ### 2. Theorem 4, Part 2: `(2, 3)`, `(3, 2)`, and General `(2, a)` (`a ≥ 3`) at `s = 2` (and `s = 1` Projection) -/

section Theorem4Part2

set_option maxHeartbeats 800000 in
/-- **Theorem 4, Part 2, Case `(2, 3)`**:
For every `0 < R < 1/8`, there exist `C_q, C_err > 0` such that for every `N₀ : ℕ`, there exist
`n ≥ N₀`, a char-2 field `F` with `|F| ≤ C_q * n`, generator `γ`, and valid `α : Fin n → F`
such that `FRS_{q, γ, 2}[n, ⌊2Rn⌋]` fails `(3/4 - 2*R + C_err/n, 2, 7)`-list-recoverability
(and projecting onto the `2n` scalar coordinates fails `s = 1` at the same rate and radius). -/
theorem theorem_small_s_part2_23 (R : ℝ) (hR0 : 0 < R) (hR_ub : R < 1 / 8) :
    ∃ (C_q C_err : ℝ), 0 < C_q ∧ 0 < C_err ∧
      ∀ N₀ : ℕ, ∃ (n : ℕ) (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
        (γ : F) (α : Fin n → F),
        N₀ ≤ n ∧ CharP F 2 ∧ (Fintype.card F : ℝ) ≤ C_q * (n : ℝ) ∧
        ValidFRS F 2 n (Nat.floor (2 * R * (n : ℝ))) γ α ∧
        ¬ IsFRSListRecoverable F 2 n (Nat.floor (2 * R * (n : ℝ))) γ α
            (3 / 4 - 2 * R + C_err / (n : ℝ)) 2 7 ∧
        (∃ α' : Fin (2 * n) → F,
          ValidFRS F 1 (2 * n) (Nat.floor (2 * R * (n : ℝ))) γ α' ∧
          ¬ IsFRSListRecoverable F 1 (2 * n) (Nat.floor (2 * R * (n : ℝ))) γ α'
              (3 / 4 - 2 * R + C_err / (n : ℝ)) 2 7) := by
  classical
  obtain ⟨C_q, hCq_pos, hsetup⟩ := s2_char2_setup 2 (by omega) R hR0 (by norm_num; exact hR_ub)
  refine ⟨C_q, 10, hCq_pos, by norm_num, fun N₀ => ?_⟩
  obtain ⟨n, d, F, _, _, _, γ, w, c₀, α, φ, G,
    hn_ge, hchar2, hq_le, hvalid, hd20, h8d_lt, hk_gt, hd_lb, _, h1w, hφ_inj, hG_disj, hG_card, hG_pow⟩ :=
    hsetup N₀
  -- W₀ = {u : Fin 3 → ZMod 2 | u 2 = 0} (4 elements), V_h = {v : Fin 3 → ZMod 2 | v 1 = 0} (4 elements)
  let uOf : Fin 4 → (Fin 3 → ZMod 2) := fun i =>
    ![((i.val % 2 : ℕ) : ZMod 2), ((i.val / 2 : ℕ) : ZMod 2), 0]
  let vOf : Fin 4 → (Fin 3 → ZMod 2) := fun i =>
    ![((i.val % 2 : ℕ) : ZMod 2), 0, ((i.val / 2 : ℕ) : ZMod 2)]
  have hu_inj : Function.Injective uOf := by
    intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)
  have hv_inj : Function.Injective vOf := by
    intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)
  let msgs : Fin 8 → Polynomial F := fun m =>
    if hm : m.val < 4 then gPoly w φ d (uOf ⟨m.val, hm⟩)
    else hPoly w c₀ φ d (vOf ⟨m.val - 4, by omega⟩)
  have hmsgs_inj : Function.Injective msgs := by
    intro a b hab
    dsimp only [msgs] at hab
    split_ifs at hab with ha hb
    · exact Fin.ext (by simpa using congrArg Fin.val (hu_inj (gPoly_injective h1w hφ_inj (by omega) hab)))
    · exact absurd hab (gPoly_ne_hPoly (by omega) _ _)
    · exact absurd hab.symm (gPoly_ne_hPoly (by omega) _ _)
    · have := hv_inj (hPoly_injective h1w hφ_inj (by omega) hab)
      exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
  have hmsgs_deg : ∀ m : Fin 8, msgs m ∈ Polynomial.degreeLT F (Nat.floor (2 * R * (n : ℝ))) := by
    intro m; dsimp only [msgs]; split_ifs
    · exact gPoly_mem_degreeLT hk_gt _
    · exact hPoly_mem_degreeLT hk_gt _
  -- B_struct = biUnion of all 8 groups G x
  let B_struct : Finset (Fin n) := Finset.univ.biUnion G
  have hB_card : B_struct.card = 8 * d := by
    rw [Finset.card_biUnion (fun x _ y _ hxy => hG_disj x y hxy)]
    simp only [hG_card, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      ZMod.card, Finset.prod_const, smul_eq_mul]; norm_num
  -- On each group G x, list the 2 folded symbols of h_{v₀(x)} and h_{v₁(x)} where v₀(x) = ![0, 0, x 2], v₁(x) = ![1, 0, x 2]!
  let v0 : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) := fun x => ![0, 0, x 2]
  let v1 : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) := fun x => ![1, 0, x 2]
  let S_struct : Fin n → Finset (Fin 2 → F) := fun i =>
    if hi : ∃ x, i ∈ G x then
      {frsCodeword (s := 2) γ α (hPoly w c₀ φ d (v0 hi.choose)) i,
       frsCodeword (s := 2) γ α (hPoly w c₀ φ d (v1 hi.choose)) i}
    else ∅
  have hS_struct_card : ∀ i ∈ B_struct, (S_struct i).card ≤ 2 := fun i _ => by
    dsimp only [S_struct]; split_ifs; exact Finset.card_le_two; simp
  have hS_struct_eq : ∀ x, ∀ i ∈ G x, S_struct i =
      {frsCodeword (s := 2) γ α (hPoly w c₀ φ d (v0 x)) i,
       frsCodeword (s := 2) γ α (hPoly w c₀ φ d (v1 x)) i} := by
    intro x i hi
    have hex : ∃ y, i ∈ G y := ⟨x, hi⟩
    dsimp only [S_struct]; rw [dif_pos hex]
    have hxy : hex.choose = x := by
      by_contra hne
      exact Finset.disjoint_left.mp (hG_disj hex.choose x hne) hex.choose_spec hi
    rw [hxy]
  -- Every message m : Fin 8 receives at least 4 * d hits on B_struct!
  have hv_mem_all : ∀ j r : Fin 4, vOf r = v0 (uOf j + vOf r) ∨ vOf r = v1 (uOf j + vOf r) := by
    intro j r; fin_cases j <;> fin_cases r <;> decide
  have hstruct_4d : ∀ m : Fin 8,
      4 * d ≤ (B_struct.filter fun i => frsCodeword (s := 2) γ α (msgs m) i ∈ S_struct i).card := by
    intro m
    by_cases hm : m.val < 4
    · -- gPoly (uOf j): hit on the 4 groups G (uOf j + vOf r) for r : Fin 4!
      let j : Fin 4 := ⟨m.val, hm⟩
      have hsub : (Finset.univ : Finset (Fin 4)).biUnion (fun r => G (uOf j + vOf r)) ⊆
          B_struct.filter fun i => frsCodeword (s := 2) γ α (msgs m) i ∈ S_struct i := by
        intro i hi
        rcases Finset.mem_biUnion.mp hi with ⟨r, _, hir⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨uOf j + vOf r, Finset.mem_univ _, hir⟩, ?_⟩
        rw [hS_struct_eq _ i hir]
        have hcoll := hPoly_eq_gPoly_on_block (F := F) (w := w) (c₀ := c₀) (γ := γ) (φ := φ) (d := d)
          (uOf j) (vOf r) (hG_pow _ i hir).1 (hG_pow _ i hir).2
        have hmsg_eq : msgs m = gPoly w φ d (uOf j) := by dsimp [msgs, j]; rw [dif_pos hm]
        rw [hmsg_eq]
        have hcw : frsCodeword (s := 2) γ α (gPoly w φ d (uOf j)) i =
            frsCodeword (s := 2) γ α (hPoly w c₀ φ d (vOf r)) i := hcoll.symm
        rw [hcw]
        rcases hv_mem_all j r with h0 | h1
        · exact Finset.mem_insert.mpr (Or.inl (congrArg (fun v => frsCodeword (s := 2) γ α (hPoly w c₀ φ d v) i) h0))
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
            (congrArg (fun v => frsCodeword (s := 2) γ α (hPoly w c₀ φ d v) i) h1))
      have hcard_u : ((Finset.univ : Finset (Fin 4)).biUnion (fun r => G (uOf j + vOf r))).card = 4 * d := by
        rw [Finset.card_biUnion (fun r₁ _ r₂ _ hne => hG_disj _ _ (fun h => hne (hv_inj (add_left_cancel h))))]
        simp [hG_card]
      exact hcard_u ▸ Finset.card_le_card hsub
    · -- hPoly (vOf r): hit on the 4 groups G (uOf j + vOf r) for j : Fin 4!
      let r : Fin 4 := ⟨m.val - 4, by omega⟩
      have hsub : (Finset.univ : Finset (Fin 4)).biUnion (fun j => G (uOf j + vOf r)) ⊆
          B_struct.filter fun i => frsCodeword (s := 2) γ α (msgs m) i ∈ S_struct i := by
        intro i hi
        rcases Finset.mem_biUnion.mp hi with ⟨j, _, hir⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨uOf j + vOf r, Finset.mem_univ _, hir⟩, ?_⟩
        rw [hS_struct_eq _ i hir]
        have hmsg_eq : msgs m = hPoly w c₀ φ d (vOf r) := by dsimp [msgs, r]; rw [dif_neg hm]
        rw [hmsg_eq]
        rcases hv_mem_all j r with h0 | h1
        · exact Finset.mem_insert.mpr (Or.inl (congrArg (fun v => frsCodeword (s := 2) γ α (hPoly w c₀ φ d v) i) h0))
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
            (congrArg (fun v => frsCodeword (s := 2) γ α (hPoly w c₀ φ d v) i) h1))
      have hcard_v : ((Finset.univ : Finset (Fin 4)).biUnion (fun j => G (uOf j + vOf r))).card = 4 * d := by
        rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne => hG_disj _ _ (fun h => hne (hu_inj (add_right_cancel h))))]
        simp [hG_card]
      exact hcard_v ▸ Finset.card_le_card hsub
  -- Cyclic fill on the remaining n - 8d blocks with extra m = (n - 8d) / 4!
  let extra : Fin 8 → ℕ := fun _ => (n - 8 * d) / 4
  have hextra_le : ∀ m : Fin 8, extra m ≤ n - B_struct.card := fun _ => by rw [hB_card]; dsimp [extra]; omega
  have hextra_sum : ∑ m : Fin 8, extra m ≤ 2 * (n - B_struct.card) := by
    rw [hB_card]; simp only [extra, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
  obtain ⟨S, hS_card, hS_hits⟩ :=
    cyclic_fill_exists (γ := γ) (α := α) msgs B_struct S_struct hS_struct_card extra hextra_le hextra_sum
  have hfail2 : ¬ IsFRSListRecoverable F 2 n (Nat.floor (2 * R * (n : ℝ))) γ α
      (3 / 4 - 2 * R + 10 / (n : ℝ)) 2 7 := by
    unfold IsFRSListRecoverable; push Not
    refine ⟨S, hS_card, Finset.univ.image msgs, ?_, ?_, ?_⟩
    · intro f hf; rcases Finset.mem_image.mp hf with ⟨m, _, rfl⟩; exact hmsgs_deg m
    · intro f hf; rcases Finset.mem_image.mp hf with ⟨m, _, rfl⟩
      have hhit_lb : 4 * d + (n - 8 * d) / 4 ≤ frsHitCount (frsCodeword (s := 2) γ α (msgs m)) S :=
        le_trans (Nat.add_le_add_right (hstruct_4d m) _) (hS_hits m)
      have hadd := frsMissCount_add_frsHitCount (frsCodeword (s := 2) γ α (msgs m)) S
      have hmiss_nat : 4 * frsMissCount (frsCodeword (s := 2) γ α (msgs m)) S + 8 * d ≤ 3 * n + 4 := by omega
      have hmiss_r : (4 : ℝ) * (frsMissCount (frsCodeword (s := 2) γ α (msgs m)) S : ℝ) + 8 * (d : ℝ) ≤ 3 * (n : ℝ) + 4 := by
        exact_mod_cast hmiss_nat
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hvalid.hn
      have heq : (3 / 4 - 2 * R + 10 / (n : ℝ)) * (n : ℝ) = (3 / 4 - 2 * R) * (n : ℝ) + 10 := by
        field_simp [ne_of_gt hn_pos]
      linarith
    · rw [Finset.card_image_of_injective _ hmsgs_inj, Finset.card_fin]; omega
  exact ⟨n, F, inferInstance, inferInstance, inferInstance, γ, α,
    hn_ge, hchar2, hq_le, hvalid, hfail2, s2_to_s1_projection hvalid hfail2⟩

private def xOf32 (i : Fin 4) : Fin 3 → ZMod 2 :=
  ![((i.val % 2 : ℕ) : ZMod 2), ((i.val / 2 : ℕ) : ZMod 2), 0]

private def vStar32 : Fin 3 → ZMod 2 := ![0, 0, 1]

private def omitPerm32 : Fin 4 → Fin 4 := ![0, 2, 3, 1]

private def listOf32 (x : Fin 3 → ZMod 2) : Finset (Fin 3 → ZMod 2) :=
  if x 2 = 0 then
    let j : Fin 4 := ⟨(x 0).val + 2 * (x 1).val, by have := (x 0).val_lt; have := (x 1).val_lt; omega⟩
    (Finset.univ.erase (omitPerm32 j)).image xOf32
  else
    let j : Fin 4 := ⟨(x 0).val + 2 * (x 1).val, by have := (x 0).val_lt; have := (x 1).val_lt; omega⟩
    {vStar32, xOf32 j, xOf32 ⟨(j.val + 1) % 4, Nat.mod_lt _ (by omega)⟩}

private lemma hitGroups32_card (m : Fin 9) :
    (Finset.univ.filter fun x : Fin 3 → ZMod 2 =>
      if h4 : m.val < 4 then (x + xOf32 ⟨m.val, h4⟩) ∈ listOf32 x
      else if h8 : m.val < 8 then xOf32 ⟨m.val - 4, by omega⟩ ∈ listOf32 x
      else vStar32 ∈ listOf32 x).card =
    if 4 ≤ m.val ∧ m.val < 8 then 5 else 4 := by
  fin_cases m <;> decide

set_option maxHeartbeats 800000 in
/-- **Theorem 4, Part 2, Case `(3, 2)`**:
For every `0 < R < 3/29`, there exist `C_q, C_err > 0` such that for every `N₀ : ℕ`, there exist
`n ≥ N₀`, a char-2 field `F` with `|F| ≤ C_q * n`, generator `γ`, and valid `α : Fin n → F`
such that `FRS_{q, γ, 2}[n, ⌊2Rn⌋]` fails `(2/3 - 16/9*R + C_err/n, 3, 8)`-list-recoverability
(and its `s = 1` length-`2n` projection fails at the same rate and radius). -/
theorem theorem_small_s_part2_32 (R : ℝ) (hR0 : 0 < R) (hR_ub : R < 3 / 29) :
    ∃ (C_q C_err : ℝ), 0 < C_q ∧ 0 < C_err ∧
      ∀ N₀ : ℕ, ∃ (n : ℕ) (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
        (γ : F) (α : Fin n → F),
        N₀ ≤ n ∧ CharP F 2 ∧ (Fintype.card F : ℝ) ≤ C_q * (n : ℝ) ∧
        ValidFRS F 2 n (Nat.floor (2 * R * (n : ℝ))) γ α ∧
        ¬ IsFRSListRecoverable F 2 n (Nat.floor (2 * R * (n : ℝ))) γ α
            (2 / 3 - 16 / 9 * R + C_err / (n : ℝ)) 3 8 ∧
        (∃ α' : Fin (2 * n) → F,
          ValidFRS F 1 (2 * n) (Nat.floor (2 * R * (n : ℝ))) γ α' ∧
          ¬ IsFRSListRecoverable F 1 (2 * n) (Nat.floor (2 * R * (n : ℝ))) γ α'
              (2 / 3 - 16 / 9 * R + C_err / (n : ℝ)) 3 8) := by
  classical
  obtain ⟨C_q, hCq_pos, hsetup⟩ := s2_char2_setup 2 (by omega) R hR0 (by norm_num; linarith)
  refine ⟨C_q, 10, hCq_pos, by norm_num, fun N₀ => ?_⟩
  obtain ⟨n, d, F, _, _, _, γ, w, c₀, α, φ, G,
    hn_ge, hchar2, hq_le, hvalid, hd20, h8d_lt, hk_gt, hd_lb, hd_lt_Rn, h1w, hφ_inj, hG_disj, hG_card, hG_pow⟩ :=
    hsetup N₀
  -- W₀ = {x_0, x_1, x_2, x_3} (bit 2 = 0), v* = ![0, 0, 1]
  let xOf : Fin 4 → (Fin 3 → ZMod 2) := xOf32
  let vStar : Fin 3 → ZMod 2 := vStar32
  have hx_inj : Function.Injective xOf := by
    intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)
  have hx_ne_vStar : ∀ i : Fin 4, xOf i ≠ vStar := by
    intro i; fin_cases i <;> decide
  -- 9 messages: 0..3 are g_{xOf i}, 4..7 are h_{xOf i}, 8 is h_{vStar}
  let msgs : Fin 9 → Polynomial F := fun m =>
    if h4 : m.val < 4 then gPoly w φ d (xOf ⟨m.val, h4⟩)
    else if h8 : m.val < 8 then hPoly w c₀ φ d (xOf ⟨m.val - 4, by omega⟩)
    else hPoly w c₀ φ d vStar
  have hmsgs_inj : Function.Injective msgs := by
    intro a b hab
    dsimp only [msgs] at hab
    split_ifs at hab with ha4 hb4 hb8 ha8 hb8'
    · exact Fin.ext (by simpa using congrArg Fin.val (hx_inj (gPoly_injective h1w hφ_inj (by omega) hab)))
    · exact absurd hab (gPoly_ne_hPoly (by omega) _ _)
    · exact absurd hab (gPoly_ne_hPoly (by omega) _ _)
    · exact absurd hab.symm (gPoly_ne_hPoly (by omega) _ _)
    · have := hx_inj (hPoly_injective h1w hφ_inj (by omega) hab)
      exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
    · exact absurd (hPoly_injective h1w hφ_inj (by omega) hab) (hx_ne_vStar _)
    · exact absurd hab.symm (gPoly_ne_hPoly (by omega) _ _)
    · exact absurd (hPoly_injective h1w hφ_inj (by omega) hab).symm (hx_ne_vStar _)
    · exact Fin.ext (by omega)
  have hmsgs_deg : ∀ m : Fin 9, msgs m ∈ Polynomial.degreeLT F (Nat.floor (2 * R * (n : ℝ))) := by
    intro m; dsimp only [msgs]; split_ifs
    · exact gPoly_mem_degreeLT hk_gt _
    · exact hPoly_mem_degreeLT hk_gt _
    · exact hPoly_mem_degreeLT hk_gt _
  let B_struct : Finset (Fin n) := Finset.univ.biUnion G
  have hB_card : B_struct.card = 8 * d := by
    rw [Finset.card_biUnion (fun x _ y _ hxy => hG_disj x y hxy)]
    simp only [hG_card, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      ZMod.card, Finset.prod_const, smul_eq_mul]; norm_num
  -- Omission permutation π = (0, 2, 3, 1) on Fin 4
  let listOf : (Fin 3 → ZMod 2) → Finset (Fin 3 → ZMod 2) := listOf32
  have hlist_card : ∀ x, (listOf x).card ≤ 3 := by
    intro x; dsimp only [listOf, listOf32]; split_ifs
    · calc ((Finset.univ.erase _).image xOf32).card ≤ (Finset.univ.erase _).card := Finset.card_image_le
        _ = 3 := by simp
    · exact le_trans (Finset.card_insert_le _ _) (by
        have h2 : ({xOf32 ⟨(x 0).val + 2 * (x 1).val, by have := (x 0).val_lt; have := (x 1).val_lt; omega⟩,
            xOf32 ⟨((x 0).val + 2 * (x 1).val + 1) % 4, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 3 → ZMod 2)).card ≤ 2 :=
          Finset.card_le_two
        omega)
  let S_struct : Fin n → Finset (Fin 2 → F) := fun i =>
    if hi : ∃ x, i ∈ G x then
      (listOf hi.choose).image (fun v => frsCodeword (s := 2) γ α (hPoly w c₀ φ d v) i)
    else ∅
  have hS_struct_card : ∀ i ∈ B_struct, (S_struct i).card ≤ 3 := fun i _ => by
    dsimp only [S_struct]; split_ifs
    · exact le_trans Finset.card_image_le (hlist_card _)
    · simp
  have hS_struct_eq : ∀ x, ∀ i ∈ G x, S_struct i =
      (listOf x).image (fun v => frsCodeword (s := 2) γ α (hPoly w c₀ φ d v) i) := by
    intro x i hi
    have hex : ∃ y, i ∈ G y := ⟨x, hi⟩
    dsimp only [S_struct]; rw [dif_pos hex]
    have hxy : hex.choose = x := by
      by_contra hne
      exact Finset.disjoint_left.mp (hG_disj hex.choose x hne) hex.choose_spec hi
    rw [hxy]
  -- Structured hit counts: msgs 0..3 get 4d, msgs 4..7 get 5d, msg 8 gets 4d!
  let structTarget : Fin 9 → ℕ := fun m => if 4 ≤ m.val ∧ m.val < 8 then 5 * d else 4 * d
  have hstruct_lb : ∀ m : Fin 9,
      structTarget m ≤ (B_struct.filter fun i => frsCodeword (s := 2) γ α (msgs m) i ∈ S_struct i).card := by
    intro m
    -- Helper: for each m, exhibit the Finset of groups x ∈ (Fin 3 → ZMod 2) where msgs m is hit!
    let hitGroups : Finset (Fin 3 → ZMod 2) :=
      Finset.univ.filter fun x =>
        if h4 : m.val < 4 then (x + xOf ⟨m.val, h4⟩) ∈ listOf x
        else if h8 : m.val < 8 then xOf ⟨m.val - 4, by omega⟩ ∈ listOf x
        else vStar ∈ listOf x
    have hhit_sub : hitGroups.biUnion G ⊆
        B_struct.filter fun i => frsCodeword (s := 2) γ α (msgs m) i ∈ S_struct i := by
      intro i hi
      rcases Finset.mem_biUnion.mp hi with ⟨x, hx, hix⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, hix⟩, ?_⟩
      rw [hS_struct_eq x i hix]
      have hcond := (Finset.mem_filter.mp hx).2
      dsimp only [msgs]
      split_ifs at hcond ⊢ with h4 h8
      · -- gPoly (xOf j) collides with hPoly (x + xOf j) on G x since xOf j + (x + xOf j) = x in ZMod 2!
        have hsum_x : xOf ⟨m.val, h4⟩ + (x + xOf ⟨m.val, h4⟩) = x := by
          funext t; change xOf ⟨m.val, h4⟩ t + (x t + xOf ⟨m.val, h4⟩ t) = x t
          have : ∀ a : ZMod 2, a + a = 0 := by decide
          calc xOf ⟨m.val, h4⟩ t + (x t + xOf ⟨m.val, h4⟩ t)
              = x t + (xOf ⟨m.val, h4⟩ t + xOf ⟨m.val, h4⟩ t) := by ring
            _ = x t := by rw [this, add_zero]
        have hcoll := hPoly_eq_gPoly_on_block (F := F) (w := w) (c₀ := c₀) (γ := γ) (φ := φ) (d := d)
          (xOf ⟨m.val, h4⟩) (x + xOf ⟨m.val, h4⟩) (hsum_x.symm ▸ (hG_pow x i hix).1) (hsum_x.symm ▸ (hG_pow x i hix).2)
        have hcw : frsCodeword (s := 2) γ α (gPoly w φ d (xOf ⟨m.val, h4⟩)) i =
            frsCodeword (s := 2) γ α (hPoly w c₀ φ d (x + xOf ⟨m.val, h4⟩)) i := hcoll.symm
        rw [hcw]; exact Finset.mem_image_of_mem _ hcond
      · exact Finset.mem_image_of_mem _ hcond
      · exact Finset.mem_image_of_mem _ hcond
    have hcard_hg : hitGroups.card = if 4 ≤ m.val ∧ m.val < 8 then 5 else 4 := by
      convert hitGroups32_card m
    have hcard_bi : (hitGroups.biUnion G).card = structTarget m := by
      rw [Finset.card_biUnion (fun x _ y _ hxy => hG_disj x y hxy)]
      simp only [hG_card, Finset.sum_const, smul_eq_mul, hcard_hg, structTarget]
      split_ifs <;> rfl
    exact hcard_bi ▸ Finset.card_le_card hhit_sub
  -- Cyclic fill with H = (3 * n + 16 * d) / 9!
  let H : ℕ := (3 * n + 16 * d) / 9
  have h5d_le_H : 5 * d ≤ H := by
    -- Need 45 * d ≤ 3 * n + 16 * d ↔ 29 * d ≤ 3 * n, true since R < 3 / 29!
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (29 * d : ℝ) * R < 3 * (d : ℝ) := by nlinarith
    have h2 : (29 * d : ℝ) * R < 3 * (R * (n : ℝ)) := by nlinarith
    have h3 : (29 * d : ℝ) < 3 * (n : ℝ) := lt_of_mul_lt_mul_right (by linarith : (29 * d : ℝ) * R < (3 * (n : ℝ)) * R) (le_of_lt hR0)
    have hnat : 29 * d < 3 * n := by exact_mod_cast h3
    dsimp [H]; omega
  have hH4d_le : H - 4 * d ≤ n - 8 * d := by
    -- Need H + 4 * d ≤ n ↔ 3 * n + 16 * d + 36 * d ≤ 9 * n ↔ 52 * d ≤ 6 * n ↔ 26 * d ≤ 3 * n, true since R < 3 / 29 < 3 / 26!
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (26 * d : ℝ) * R < 3 * (d : ℝ) := by nlinarith
    have h2 : (26 * d : ℝ) * R < 3 * (R * (n : ℝ)) := by nlinarith
    have h3 : (26 * d : ℝ) < 3 * (n : ℝ) := lt_of_mul_lt_mul_right (by linarith : (26 * d : ℝ) * R < (3 * (n : ℝ)) * R) (le_of_lt hR0)
    have hnat : 26 * d < 3 * n := by exact_mod_cast h3
    dsimp [H]; omega
  let extra : Fin 9 → ℕ := fun m => H - structTarget m
  have hextra_le : ∀ m : Fin 9, extra m ≤ n - B_struct.card := fun m => by
    rw [hB_card]; dsimp [extra, structTarget]; split_ifs <;> omega
  have hextra_sum : ∑ m : Fin 9, extra m ≤ 3 * (n - B_struct.card) := by
    rw [hB_card]
    have hsum_eq : ∑ m : Fin 9, extra m = 5 * (H - 4 * d) + 4 * (H - 5 * d) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, extra, structTarget, Fin.val_zero,
        Fin.val_succ, zero_add, add_zero]
      norm_num
      omega
    dsimp [H] at hsum_eq ⊢; omega
  obtain ⟨S, hS_card, hS_hits⟩ :=
    cyclic_fill_exists (γ := γ) (α := α) msgs B_struct S_struct hS_struct_card extra hextra_le hextra_sum
  have hfail2 : ¬ IsFRSListRecoverable F 2 n (Nat.floor (2 * R * (n : ℝ))) γ α
      (2 / 3 - 16 / 9 * R + 10 / (n : ℝ)) 3 8 := by
    unfold IsFRSListRecoverable; push Not
    refine ⟨S, hS_card, Finset.univ.image msgs, ?_, ?_, ?_⟩
    · intro f hf; rcases Finset.mem_image.mp hf with ⟨m, _, rfl⟩; exact hmsgs_deg m
    · intro f hf; rcases Finset.mem_image.mp hf with ⟨m, _, rfl⟩
      have hhit_lb : H ≤ frsHitCount (frsCodeword (s := 2) γ α (msgs m)) S := by
        have h1 := le_trans (Nat.add_le_add_right (hstruct_lb m) (extra m)) (hS_hits m)
        have hle : structTarget m ≤ H := by dsimp [structTarget]; split_ifs <;> omega
        dsimp [extra] at h1; omega
      have hadd := frsMissCount_add_frsHitCount (frsCodeword (s := 2) γ α (msgs m)) S
      have hmiss_nat : 9 * frsMissCount (frsCodeword (s := 2) γ α (msgs m)) S + 16 * d ≤ 6 * n + 9 := by
        dsimp [H] at hhit_lb; omega
      have hmiss_r : (9 : ℝ) * (frsMissCount (frsCodeword (s := 2) γ α (msgs m)) S : ℝ) + 16 * (d : ℝ) ≤ 6 * (n : ℝ) + 9 := by
        exact_mod_cast hmiss_nat
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hvalid.hn
      have heq : (2 / 3 - 16 / 9 * R + 10 / (n : ℝ)) * (n : ℝ) = (2 / 3 - 16 / 9 * R) * (n : ℝ) + 10 := by
        field_simp [ne_of_gt hn_pos]
      linarith
    · rw [Finset.card_image_of_injective _ hmsgs_inj, Finset.card_fin]; omega
  exact ⟨n, F, inferInstance, inferInstance, inferInstance, γ, α,
    hn_ge, hchar2, hq_le, hvalid, hfail2, s2_to_s1_projection hvalid hfail2⟩

set_option maxHeartbeats 1200000 in
/-- **Theorem 4, Part 2, General `(2, a)` (`a ≥ 3`, `M = 2^a`)**:
For every `a ≥ 3` (`M = 2^a`) and `0 < R < 1 / M`, there exist `C_q, C_err > 0` such that for
every `N₀ : ℕ`, there exist `n ≥ N₀`, a char-2 field `F` with `|F| ≤ C_q * n`, generator `γ`,
and valid `α : Fin n → F` such that `FRS_{q, γ, 2}[n, ⌊2Rn⌋]` fails
`(1 - 2/M - 2*R + C_err/n, 2, M - 1)`-list-recoverability (strictly below `Φ_{2,a}(R)`),
and its `s = 1` length-`2n` projection fails at the same rate and radius. -/
theorem theorem_small_s_part2_2a (a : ℕ) (ha : 3 ≤ a) (R : ℝ) (hR0 : 0 < R)
    (hR_ub : R < 1 / ((2 ^ a : ℕ) : ℝ)) :
    (1 - 2 / ((2 ^ a : ℕ) : ℝ) - 2 * R < Phi 2 a R) ∧
    ∃ (C_q C_err : ℝ), 0 < C_q ∧ 0 < C_err ∧
      ∀ N₀ : ℕ, ∃ (n : ℕ) (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
        (γ : F) (α : Fin n → F),
        N₀ ≤ n ∧ CharP F 2 ∧ (Fintype.card F : ℝ) ≤ C_q * (n : ℝ) ∧
        ValidFRS F 2 n (Nat.floor (2 * R * (n : ℝ))) γ α ∧
        ¬ IsFRSListRecoverable F 2 n (Nat.floor (2 * R * (n : ℝ))) γ α
            (1 - 2 / ((2 ^ a : ℕ) : ℝ) - 2 * R + C_err / (n : ℝ)) 2 (2 ^ a - 1) ∧
        (∃ α' : Fin (2 * n) → F,
          ValidFRS F 1 (2 * n) (Nat.floor (2 * R * (n : ℝ))) γ α' ∧
          ¬ IsFRSListRecoverable F 1 (2 * n) (Nat.floor (2 * R * (n : ℝ))) γ α'
              (1 - 2 / ((2 ^ a : ℕ) : ℝ) - 2 * R + C_err / (n : ℝ)) 2 (2 ^ a - 1)) := by
  classical
  -- First check 1 - 2/M - 2*R < Phi 2 a R = (1 - 2/M) * (1 - a/(a-1) * R)
  have hstrict_Phi : 1 - 2 / ((2 ^ a : ℕ) : ℝ) - 2 * R < Phi 2 a R := by
    unfold Phi
    have ha_r : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hM_ge8 : (8 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_right (by omega : 1 ≤ 2) ha : 2 ^ 3 ≤ 2 ^ a)
    have h1 : (a : ℝ) / ((a : ℝ) - 1) ≤ 3 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hpos : 0 < (a : ℝ) / ((a : ℝ) - 1) := div_pos (by linarith) (by linarith)
    have h2 : (1 - (2 : ℝ) / ((2 ^ a : ℕ) : ℝ)) * ((a : ℝ) / ((a : ℝ) - 1)) < 2 := by
      have hlt1 : 1 - (2 : ℝ) / ((2 ^ a : ℕ) : ℝ) < 1 := by
        have : 0 < (2 : ℝ) / ((2 ^ a : ℕ) : ℝ) := by positivity
        linarith
      nlinarith
    have hmul_div : (a : ℝ) * R / ((a : ℝ) - 1) = (a : ℝ) / ((a : ℝ) - 1) * R := by ring
    push_cast at h2 ⊢
    rw [hmul_div]; nlinarith
  refine ⟨hstrict_Phi, ?_⟩
  by_cases ha3 : a = 3
  · subst ha3
    obtain ⟨C_q, C_err, hCq, hCerr, h23⟩ := theorem_small_s_part2_23 R hR0 (by norm_num at hR_ub; exact hR_ub)
    refine ⟨C_q, C_err, hCq, hCerr, fun N₀ => ?_⟩
    obtain ⟨n, F, _, _, _, γ, α, hn, hc, hq, hv, hf2, hf1⟩ := h23 N₀
    refine ⟨n, F, inferInstance, inferInstance, inferInstance, γ, α, hn, hc, hq, hv, ?_, ?_⟩
    · convert hf2 using 2; norm_num
    · rcases hf1 with ⟨α', hv', hf1'⟩
      exact ⟨α', hv', by convert hf1' using 2; norm_num⟩
  · -- a ≥ 4: decompose W_+ = H₀ ⊕ F_2 w_0 ⊕ F_2 v* with H₀ ≃ F_{2^(a-2)} and ζ ∈ F_{2^(a-2)} \ {0, 1}
    have ha4 : 4 ≤ a := by omega
    let m := a - 2
    have hm2 : 2 ≤ m := by omega
    have hm_eq : (a - 1) + 1 = a := by omega
    -- Construct a ZMod 2-linear automorphism ζ_map on (Fin m → ZMod 2) such that BOTH ζ_map and id + ζ_map are bijective!
    let K := GaloisField 2 m
    letI : Fintype K := Fintype.ofFinite K
    have hK_card : Fintype.card K = 2 ^ m := by
      rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 m (by omega)
    have hK_finrank : Module.finrank (ZMod 2) K = m := by
      have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
      rw [hK_card, ZMod.card] at h1
      exact (Nat.pow_right_injective (by omega : 2 ≤ 2) h1).symm
    let bK : Module.Basis (Fin m) (ZMod 2) K := Module.finBasisOfFinrankEq (ZMod 2) K hK_finrank
    have hex_zeta : ∃ ζ : K, ζ ≠ 0 ∧ ζ ≠ 1 := by
      have h4le : 4 ≤ (Finset.univ : Finset K).card := by
        rw [Finset.card_univ, hK_card]
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm2
      have hlt : ({(0 : K), 1} : Finset K).card < (Finset.univ : Finset K).card :=
        lt_of_le_of_lt Finset.card_le_two (lt_of_lt_of_le (by norm_num) h4le)
      obtain ⟨ζ, _, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨ζ, fun h => hnot (h ▸ Finset.mem_insert_self _ _),
        fun h => hnot (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    rcases hex_zeta with ⟨ζ, hζ0, hζ1⟩
    have h1ζ0 : (1 : K) + ζ ≠ 0 := by
      intro h
      have hcharK : CharP K 2 := inferInstance
      have hadd1 : (1 : K) + 1 = 0 := by
        rw [← two_mul, show (2 : K) = ((2 : ℕ) : K) by norm_num, CharP.cast_eq_zero K 2, zero_mul]
      exact hζ1 (add_left_cancel (h.trans hadd1.symm))
    let eK : K ≃ₗ[ZMod 2] (Fin m → ZMod 2) := bK.equivFun
    let ζ_map : (Fin m → ZMod 2) →+ (Fin m → ZMod 2) :=
      { toFun := fun y => eK (ζ * eK.symm y)
        map_zero' := by simp
        map_add' := fun y₁ y₂ => by rw [map_add, mul_add, map_add] }
    have hζ_bij : Function.Bijective ζ_map := by
      refine (Fintype.bijective_iff_injective_and_card ζ_map).mpr ⟨?_, rfl⟩
      intro y₁ y₂ h
      exact eK.symm.injective (mul_left_cancel₀ hζ0 (eK.injective h))
    have h1ζ_bij : Function.Bijective (fun y => y + ζ_map y) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro y₁ y₂ h
      have h1 : eK ((1 + ζ) * eK.symm y₁) = eK ((1 + ζ) * eK.symm y₂) := by
        simpa [ζ_map, add_mul, one_mul, map_add] using h
      exact eK.symm.injective (mul_left_cancel₀ h1ζ0 (eK.injective h1))
    let oneH : Fin m → ZMod 2 := eK 1
    have honeH_ne0 : oneH ≠ 0 := fun h => one_ne_zero (eK.injective (h.trans (map_zero eK).symm))
    -- Apply s2_char2_setup at k_W = a - 1 (so k_W + 1 = a, D₀ = 2^a = M)
    obtain ⟨C_q, hCq_pos, hsetup⟩ := s2_char2_setup (a - 1) (by omega) R hR0
      (by rwa [hm_eq])
    refine ⟨C_q, 10, hCq_pos, by norm_num, fun N₀ => ?_⟩
    obtain ⟨n, d, F, _, _, _, γ, w, c₀, α, φ, G,
      hn_ge, hchar2, hq_le, hvalid, hd20, hMd_lt, hk_gt, hd_lb, _, h1w, hφ_inj, hG_disj, hG_card, hG_pow⟩ :=
      hsetup N₀
    -- Decompose x : Fin ((a - 1) + 1) → ZMod 2 into (y : Fin m → ZMod 2, β : ZMod 2, γb : ZMod 2)
    let pack : (Fin m → ZMod 2) → ZMod 2 → ZMod 2 → (Fin ((a - 1) + 1) → ZMod 2) := fun y β γb i =>
      if h1 : i.val < m then y ⟨i.val, h1⟩
      else if i.val = m then β
      else γb
    let yOf : (Fin ((a - 1) + 1) → ZMod 2) → (Fin m → ZMod 2) := fun x j => x ⟨j.val, by omega⟩
    let βOf : (Fin ((a - 1) + 1) → ZMod 2) → ZMod 2 := fun x => x ⟨m, by omega⟩
    let γOf : (Fin ((a - 1) + 1) → ZMod 2) → ZMod 2 := fun x => x ⟨m + 1, by omega⟩
    have hpack_add : ∀ y₁ y₂ β₁ β₂ γ₁ γ₂,
        pack y₁ β₁ γ₁ + pack y₂ β₂ γ₂ = pack (y₁ + y₂) (β₁ + β₂) (γ₁ + γ₂) := by
      intro y₁ y₂ β₁ β₂ γ₁ γ₂; funext i; dsimp [pack]; split_ifs <;> rfl
    have hpack_unpack : ∀ x, pack (yOf x) (βOf x) (γOf x) = x := by
      intro x; funext i; dsimp [pack, yOf, βOf, γOf]
      split_ifs with h1 h2
      · rfl
      · exact congrArg x (Fin.ext h2.symm)
      · exact congrArg x (Fin.ext (by dsimp; have := i.isLt; omega))
    have hpack_inj : ∀ y₁ y₂ β₁ β₂ γ₁ γ₂,
        pack y₁ β₁ γ₁ = pack y₂ β₂ γ₂ → y₁ = y₂ ∧ β₁ = β₂ ∧ γ₁ = γ₂ := by
      intro y₁ y₂ β₁ β₂ γ₁ γ₂ h
      refine ⟨funext fun j => ?_, ?_, ?_⟩
      · have := congrFun h ⟨j.val, by omega⟩; simp [pack, j.isLt] at this; exact this
      · have := congrFun h ⟨m, by omega⟩; simp [pack] at this; exact this
      · have := congrFun h ⟨m + 1, by omega⟩; simp [pack, show ¬ m + 1 < m by omega, show m + 1 ≠ m by omega] at this; exact this
    -- Messages: W₀ = {pack y β 0} (size 2^(a-1)) and V_h = {pack y 0 γb} (size 2^(a-1))
    let M := 2 ^ a
    let half := 2 ^ (a - 1)
    have hM_half : 2 * half = M := by
      dsimp [M, half]; rw [← pow_succ', show a - 1 + 1 = a by omega]
    let eHalf : Fin half ≃ ((Fin m → ZMod 2) × ZMod 2) :=
      (Fintype.equivFinOfCardEq (by
        simp [half, m]; rw [← pow_succ, show a - 2 + 1 = a - 1 by omega])).symm
    let msgs : Fin M → Polynomial F := fun idx =>
      if h : idx.val < half then
        let p := eHalf ⟨idx.val, h⟩
        gPoly w φ d (pack p.1 p.2 0)
      else
        let p := eHalf ⟨idx.val - half, by omega⟩
        hPoly w c₀ φ d (pack p.1 0 p.2)
    have hmsgs_inj : Function.Injective msgs := by
      intro i₁ i₂ h
      dsimp only [msgs] at h
      split_ifs at h with h1 h2
      · have hp := hpack_inj _ _ _ _ _ _ (gPoly_injective h1w hφ_inj (by omega) h)
        have he := eHalf.injective (Prod.ext hp.1 hp.2.1)
        exact Fin.ext (by simpa using congrArg Fin.val he)
      · exact absurd h (gPoly_ne_hPoly (by omega) _ _)
      · exact absurd h.symm (gPoly_ne_hPoly (by omega) _ _)
      · have hp := hpack_inj _ _ _ _ _ _ (hPoly_injective h1w hφ_inj (by omega) h)
        have he := eHalf.injective (Prod.ext hp.1 hp.2.2)
        exact Fin.ext (by have := congrArg Fin.val he; dsimp at this; omega)
    have hmsgs_deg : ∀ idx : Fin M, msgs idx ∈ Polynomial.degreeLT F (Nat.floor (2 * R * (n : ℝ))) := by
      intro idx; dsimp only [msgs]; split_ifs
      · exact gPoly_mem_degreeLT hk_gt _
      · exact hPoly_mem_degreeLT hk_gt _
    let B_struct : Finset (Fin n) := Finset.univ.biUnion G
    have hB_card : B_struct.card = M * d := by
      rw [Finset.card_biUnion (fun x _ y _ hxy => hG_disj x y hxy)]
      simp only [hG_card, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
        ZMod.card, Finset.prod_const, smul_eq_mul, M, hm_eq]
    -- On each G x, list {h_{pack (ζ y) 0 γ}, h_{pack (ζ y + oneH) 0 γ}} (size ≤ 2)
    let v0 : (Fin ((a - 1) + 1) → ZMod 2) → (Fin ((a - 1) + 1) → ZMod 2) :=
      fun x => pack (ζ_map (yOf x)) 0 (γOf x)
    let v1 : (Fin ((a - 1) + 1) → ZMod 2) → (Fin ((a - 1) + 1) → ZMod 2) :=
      fun x => pack (ζ_map (yOf x) + oneH) 0 (γOf x)
    let S_struct : Fin n → Finset (Fin 2 → F) := fun i =>
      if hi : ∃ x, i ∈ G x then
        {frsCodeword (s := 2) γ α (hPoly w c₀ φ d (v0 hi.choose)) i,
         frsCodeword (s := 2) γ α (hPoly w c₀ φ d (v1 hi.choose)) i}
      else ∅
    have hS_struct_card : ∀ i ∈ B_struct, (S_struct i).card ≤ 2 := fun i _ => by
      dsimp only [S_struct]; split_ifs; exact Finset.card_le_two; simp
    have hS_struct_eq : ∀ x, ∀ i ∈ G x, S_struct i =
        {frsCodeword (s := 2) γ α (hPoly w c₀ φ d (v0 x)) i,
         frsCodeword (s := 2) γ α (hPoly w c₀ φ d (v1 x)) i} := by
      intro x i hi
      have hex : ∃ y, i ∈ G y := ⟨x, hi⟩
      dsimp only [S_struct]; rw [dif_pos hex]
      have hxy : hex.choose = x := by
        by_contra hne
        exact Finset.disjoint_left.mp (hG_disj hex.choose x hne) hex.choose_spec hi
      rw [hxy]
    -- Every message idx : Fin M receives at least 4 * d hits on B_struct!
    have hstruct_4d : ∀ idx : Fin M,
        4 * d ≤ (B_struct.filter fun i => frsCodeword (s := 2) γ α (msgs idx) i ∈ S_struct i).card := by
      intro idx
      have hadd_self_z2 : ∀ z : ZMod 2, z + z = 0 := by decide
      by_cases h : idx.val < half
      · -- gPoly (pack u β 0): hit on the 4 groups x = pack y β γb where
        -- (1 + ζ) y = u (for γb ∈ {0, 1}, via v0) and (1 + ζ) y = u + oneH (for γb ∈ {0, 1}, via v1)!
        let u := (eHalf ⟨idx.val, h⟩).1
        let β := (eHalf ⟨idx.val, h⟩).2
        obtain ⟨y₀, hy₀⟩ := h1ζ_bij.2 u
        obtain ⟨y₁, hy₁⟩ := h1ζ_bij.2 (u + oneH)
        have hy_ne : y₀ ≠ y₁ := fun heq => by
          rw [heq] at hy₀
          have h0 : u = u + oneH := hy₀.symm.trans hy₁
          exact honeH_ne0 (add_left_cancel (by simpa using h0.symm : u + oneH = u + 0))
        let xs : Fin 4 → (Fin ((a - 1) + 1) → ZMod 2) :=
          ![pack y₀ β 0, pack y₀ β 1, pack y₁ β 0, pack y₁ β 1]
        have hxs_inj : Function.Injective xs := by
          intro r₁ r₂ heq
          have h01 : (0 : ZMod 2) ≠ 1 := by decide
          fin_cases r₁ <;> fin_cases r₂ <;> dsimp [xs] at heq
          all_goals first
            | rfl
            | exact absurd (hpack_inj _ _ _ _ _ _ heq).1 hy_ne
            | exact absurd (hpack_inj _ _ _ _ _ _ heq).1.symm hy_ne
            | exact absurd (hpack_inj _ _ _ _ _ _ heq).2.2 h01
            | exact absurd (hpack_inj _ _ _ _ _ _ heq).2.2.symm h01
        have hsub : (Finset.univ : Finset (Fin 4)).biUnion (fun r => G (xs r)) ⊆
            B_struct.filter fun i => frsCodeword (s := 2) γ α (msgs idx) i ∈ S_struct i := by
          intro i hi
          rcases Finset.mem_biUnion.mp hi with ⟨r, _, hir⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨xs r, Finset.mem_univ _, hir⟩, ?_⟩
          rw [hS_struct_eq _ i hir]
          have hmsg_eq : msgs idx = gPoly w φ d (pack u β 0) := by dsimp [msgs, u, β]; rw [dif_pos h]
          rw [hmsg_eq]
          have hyOf_pack : ∀ y b c, yOf (pack y b c) = y := fun y b c => by
            funext j; simp [yOf, pack, j.isLt]
          have hγOf_pack : ∀ y b c, γOf (pack y b c) = c := fun y b c => by
            simp [γOf, pack, show ¬ m + 1 < m by omega, show m + 1 ≠ m by omega]
          have hadd_y : ∀ y c, y + ζ_map y = u → pack u β 0 + v0 (pack y β c) = pack y β c := by
            intro y c hy
            dsimp [v0]; rw [hyOf_pack, hγOf_pack, hpack_add, add_zero, zero_add]
            congr 1; funext j
            have hj := congrFun hy j; dsimp at hj
            calc u j + ζ_map y j = (y j + ζ_map y j) + ζ_map y j := by rw [← hj]
              _ = y j + (ζ_map y j + ζ_map y j) := by ring
              _ = y j := by rw [hadd_self_z2, add_zero]
          have hadd_y1 : ∀ y c, y + ζ_map y = u + oneH → pack u β 0 + v1 (pack y β c) = pack y β c := by
            intro y c hy
            dsimp [v1]; rw [hyOf_pack, hγOf_pack, hpack_add, add_zero, zero_add]
            congr 1; funext j
            have hj := congrFun hy j; dsimp at hj
            calc u j + (ζ_map y j + oneH j) = (u j + oneH j) + ζ_map y j := by ring
              _ = (y j + ζ_map y j) + ζ_map y j := by rw [← hj]
              _ = y j + (ζ_map y j + ζ_map y j) := by ring
              _ = y j := by rw [hadd_self_z2, add_zero]
          fin_cases r
          · dsimp [xs] at hir ⊢
            have hcoll := hPoly_eq_gPoly_on_block (F := F) (w := w) (c₀ := c₀) (γ := γ) (φ := φ) (d := d)
              (pack u β 0) (v0 (pack y₀ β 0))
              ((hadd_y y₀ 0 hy₀).symm ▸ (hG_pow _ i hir).1) ((hadd_y y₀ 0 hy₀).symm ▸ (hG_pow _ i hir).2)
            exact Finset.mem_insert.mpr (Or.inl hcoll.symm)
          · dsimp [xs] at hir ⊢
            have hcoll := hPoly_eq_gPoly_on_block (F := F) (w := w) (c₀ := c₀) (γ := γ) (φ := φ) (d := d)
              (pack u β 0) (v0 (pack y₀ β 1))
              ((hadd_y y₀ 1 hy₀).symm ▸ (hG_pow _ i hir).1) ((hadd_y y₀ 1 hy₀).symm ▸ (hG_pow _ i hir).2)
            exact Finset.mem_insert.mpr (Or.inl hcoll.symm)
          · dsimp [xs] at hir ⊢
            have hcoll := hPoly_eq_gPoly_on_block (F := F) (w := w) (c₀ := c₀) (γ := γ) (φ := φ) (d := d)
              (pack u β 0) (v1 (pack y₁ β 0))
              ((hadd_y1 y₁ 0 hy₁).symm ▸ (hG_pow _ i hir).1) ((hadd_y1 y₁ 0 hy₁).symm ▸ (hG_pow _ i hir).2)
            exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hcoll.symm)
          · dsimp [xs] at hir ⊢
            have hcoll := hPoly_eq_gPoly_on_block (F := F) (w := w) (c₀ := c₀) (γ := γ) (φ := φ) (d := d)
              (pack u β 0) (v1 (pack y₁ β 1))
              ((hadd_y1 y₁ 1 hy₁).symm ▸ (hG_pow _ i hir).1) ((hadd_y1 y₁ 1 hy₁).symm ▸ (hG_pow _ i hir).2)
            exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hcoll.symm)
        have hcard_xs : ((Finset.univ : Finset (Fin 4)).biUnion (fun r => G (xs r))).card = 4 * d := by
          rw [Finset.card_biUnion (fun r₁ _ r₂ _ hne => hG_disj _ _ (fun heq => hne (hxs_inj heq)))]
          simp [hG_card]
        exact hcard_xs ▸ Finset.card_le_card hsub
      · -- hPoly (pack v 0 γb): hit on the 4 groups x = pack y β γb where
        -- ζ y = v (for β ∈ {0, 1}, via v0) and ζ y = v + oneH (for β ∈ {0, 1}, via v1)!
        let v := (eHalf ⟨idx.val - half, by omega⟩).1
        let γb := (eHalf ⟨idx.val - half, by omega⟩).2
        obtain ⟨y₀, hy₀⟩ := hζ_bij.2 v
        obtain ⟨y₁, hy₁⟩ := hζ_bij.2 (v + oneH)
        have hy_ne : y₀ ≠ y₁ := fun heq => by
          rw [heq] at hy₀
          have h0 : v = v + oneH := hy₀.symm.trans hy₁
          exact honeH_ne0 (add_left_cancel (by simpa using h0.symm : v + oneH = v + 0))
        let xs : Fin 4 → (Fin ((a - 1) + 1) → ZMod 2) :=
          ![pack y₀ 0 γb, pack y₀ 1 γb, pack y₁ 0 γb, pack y₁ 1 γb]
        have hxs_inj : Function.Injective xs := by
          intro r₁ r₂ heq
          have h01 : (0 : ZMod 2) ≠ 1 := by decide
          fin_cases r₁ <;> fin_cases r₂ <;> dsimp [xs] at heq
          all_goals first
            | rfl
            | exact absurd (hpack_inj _ _ _ _ _ _ heq).1 hy_ne
            | exact absurd (hpack_inj _ _ _ _ _ _ heq).1.symm hy_ne
            | exact absurd (hpack_inj _ _ _ _ _ _ heq).2.1 h01
            | exact absurd (hpack_inj _ _ _ _ _ _ heq).2.1.symm h01
        have hsub : (Finset.univ : Finset (Fin 4)).biUnion (fun r => G (xs r)) ⊆
            B_struct.filter fun i => frsCodeword (s := 2) γ α (msgs idx) i ∈ S_struct i := by
          intro i hi
          rcases Finset.mem_biUnion.mp hi with ⟨r, _, hir⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨xs r, Finset.mem_univ _, hir⟩, ?_⟩
          rw [hS_struct_eq _ i hir]
          have hmsg_eq : msgs idx = hPoly w c₀ φ d (pack v 0 γb) := by dsimp [msgs, v, γb]; rw [dif_neg h]
          rw [hmsg_eq]
          have hyOf_pack : ∀ y b c, yOf (pack y b c) = y := fun y b c => by
            funext j; simp [yOf, pack, j.isLt]
          have hγOf_pack : ∀ y b c, γOf (pack y b c) = c := fun y b c => by
            simp [γOf, pack, show ¬ m + 1 < m by omega, show m + 1 ≠ m by omega]
          have hv0_eq : ∀ b, v0 (pack y₀ b γb) = pack v 0 γb := fun b => by
            dsimp [v0]; rw [hyOf_pack, hγOf_pack, hy₀]
          have hv1_eq : ∀ b, v1 (pack y₁ b γb) = pack v 0 γb := fun b => by
            dsimp [v1]; rw [hyOf_pack, hγOf_pack, hy₁]
            congr 1; funext j; change (v j + oneH j) + oneH j = v j
            rw [add_assoc, hadd_self_z2, add_zero]
          fin_cases r
          · dsimp [xs] at hir ⊢; rw [hv0_eq 0]; exact Finset.mem_insert_self _ _
          · dsimp [xs] at hir ⊢; rw [hv0_eq 1]; exact Finset.mem_insert_self _ _
          · dsimp [xs] at hir ⊢; rw [hv1_eq 0]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · dsimp [xs] at hir ⊢; rw [hv1_eq 1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hcard_xs : ((Finset.univ : Finset (Fin 4)).biUnion (fun r => G (xs r))).card = 4 * d := by
          rw [Finset.card_biUnion (fun r₁ _ r₂ _ hne => hG_disj _ _ (fun heq => hne (hxs_inj heq)))]
          simp [hG_card]
        exact hcard_xs ▸ Finset.card_le_card hsub
    -- Cyclic fill on the remaining n - M * d blocks with extra idx = (2 * (n - M * d)) / M!
    let extra : Fin M → ℕ := fun _ => (2 * (n - M * d)) / M
    have hM_ge16 : 16 ≤ M := by
      dsimp [M]; exact Nat.pow_le_pow_right (by omega : 1 ≤ 2) ha4
    have hextra_le : ∀ idx : Fin M, extra idx ≤ n - B_struct.card := fun _ => by
      rw [hB_card]; dsimp [extra]
      have h1 : 2 * (n - M * d) ≤ M * (n - M * d) := Nat.mul_le_mul_right _ (by omega)
      exact Nat.div_le_of_le_mul h1
    have hextra_sum : ∑ idx : Fin M, extra idx ≤ 2 * (n - B_struct.card) := by
      rw [hB_card]; simp only [extra, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact Nat.mul_div_le (2 * (n - M * d)) M
    obtain ⟨S, hS_card, hS_hits⟩ :=
      cyclic_fill_exists (γ := γ) (α := α) msgs B_struct S_struct hS_struct_card extra hextra_le hextra_sum
    have hfail2 : ¬ IsFRSListRecoverable F 2 n (Nat.floor (2 * R * (n : ℝ))) γ α
        (1 - 2 / (M : ℝ) - 2 * R + 10 / (n : ℝ)) 2 (M - 1) := by
      unfold IsFRSListRecoverable; push Not
      refine ⟨S, hS_card, Finset.univ.image msgs, ?_, ?_, ?_⟩
      · intro f hf; rcases Finset.mem_image.mp hf with ⟨idx, _, rfl⟩; exact hmsgs_deg idx
      · intro f hf; rcases Finset.mem_image.mp hf with ⟨idx, _, rfl⟩
        have hhit_lb : 4 * d + (2 * (n - M * d)) / M ≤ frsHitCount (frsCodeword (s := 2) γ α (msgs idx)) S :=
          le_trans (Nat.add_le_add_right (hstruct_4d idx) _) (hS_hits idx)
        have hadd := frsMissCount_add_frsHitCount (frsCodeword (s := 2) γ α (msgs idx)) S
        have hMd_le_n : M * d ≤ n := by dsimp [M]; rw [← hm_eq]; omega
        have hdiv_ge : 2 * (n - M * d) ≤ M * ((2 * (n - M * d)) / M) + M := by
          have := Nat.div_add_mod (2 * (n - M * d)) M
          have := Nat.mod_lt (2 * (n - M * d)) (by omega : 0 < M); omega
        have hM_hit : 2 * n + 2 * M * d ≤ M * frsHitCount (frsCodeword (s := 2) γ α (msgs idx)) S + M := by
          have h1 : M * (4 * d) + M * ((2 * (n - M * d)) / M) ≤ M * frsHitCount (frsCodeword (s := 2) γ α (msgs idx)) S := by
            rw [← mul_add]; exact Nat.mul_le_mul_left M hhit_lb
          have h2 : M * (4 * d) = 4 * (M * d) := by ring
          have h3 : 2 * (n - M * d) + 2 * (M * d) = 2 * n := by omega
          have h4 : 2 * M * d = 2 * (M * d) := by ring
          omega
        have hmiss_nat : M * frsMissCount (frsCodeword (s := 2) γ α (msgs idx)) S + 2 * n + 2 * M * d ≤ M * n + M := by
          have hmul : M * frsMissCount (frsCodeword (s := 2) γ α (msgs idx)) S +
              M * frsHitCount (frsCodeword (s := 2) γ α (msgs idx)) S = M * n := by
            rw [← mul_add, hadd]
          omega
        have hmiss_r : (M : ℝ) * (frsMissCount (frsCodeword (s := 2) γ α (msgs idx)) S : ℝ) +
            2 * (n : ℝ) + 2 * (M : ℝ) * (d : ℝ) ≤ (M : ℝ) * (n : ℝ) + (M : ℝ) := by
          exact_mod_cast hmiss_nat
        have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hvalid.hn
        have hbound_M : (M : ℝ) * (frsMissCount (frsCodeword (s := 2) γ α (msgs idx)) S : ℝ) ≤
            (M : ℝ) * ((1 - 2 / (M : ℝ) - 2 * R + 10 / (n : ℝ)) * (n : ℝ)) := by
          have hrew : (M : ℝ) * ((1 - 2 / (M : ℝ) - 2 * R + 10 / (n : ℝ)) * (n : ℝ)) =
              (M : ℝ) * (n : ℝ) - 2 * (n : ℝ) - 2 * (M : ℝ) * (R * (n : ℝ)) + 10 * (M : ℝ) := by
            field_simp [ne_of_gt hM_pos, ne_of_gt hn_pos]
          rw [hrew]; nlinarith
        exact le_of_mul_le_mul_left hbound_M hM_pos
      · rw [Finset.card_image_of_injective _ hmsgs_inj, Finset.card_fin]; omega
    exact ⟨n, F, inferInstance, inferInstance, inferInstance, γ, α,
      hn_ge, hchar2, hq_le, hvalid, hfail2, s2_to_s1_projection hvalid hfail2⟩

end Theorem4Part2

end InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff

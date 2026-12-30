import Mathlib
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.Core

open scoped BigOperators

namespace InfoTheory.PaperProofs.Ldc3QueryBlocklengthBounds

/-! ### Section 6: Unified Golden-Ratio Barrier for Local-Kernel and Pairwise-Independent
    Adversaries (Lemma 10, Theorem 4, Proposition 3) -/

/-- Walsh-Fourier coefficient `ĝ(S) = E_u[g(u) ∏_{ℓ ∈ S} u_ℓ]` on `{±1}^m`. -/
noncomputable def walshCoeff {m : ℕ} (g : (Fin m → Bool) → ℝ) (S : Finset (Fin m)) : ℝ :=
  (∑ u : Fin m → Bool, g u * ∏ ℓ ∈ S, bitSign (u ℓ)) / (2 : ℝ) ^ m

/-- Degree-1 Walsh coefficient `p̂({ℓ}) = E_u[p(u) u_ℓ]` on `{±1}^r`. -/
noncomputable def walshDeg1 {r : ℕ} (p : (Fin r → Bool) → ℝ) (ℓ : Fin r) : ℝ :=
  (∑ u : Fin r → Bool, p u * bitSign (u ℓ)) / (2 : ℝ) ^ r

/-- Parseval's identity on `{±1}^m`: `∑_S ĝ(S)^2 = E_u[g(u)^2]`. -/
lemma walsh_parseval {m : ℕ} (g : (Fin m → Bool) → ℝ) :
    ∑ S : Finset (Fin m), (walshCoeff g S) ^ 2 =
      (∑ u : Fin m → Bool, (g u) ^ 2) / (2 : ℝ) ^ m := by
  have horth : ∀ u v : Fin m → Bool,
      ∑ S : Finset (Fin m), (∏ ℓ ∈ S, bitSign (u ℓ)) * (∏ ℓ ∈ S, bitSign (v ℓ)) =
      if u = v then (2 : ℝ) ^ m else 0 := by
    intro u v
    have h1 : ∑ S : Finset (Fin m), (∏ ℓ ∈ S, bitSign (u ℓ)) * (∏ ℓ ∈ S, bitSign (v ℓ)) =
        ∏ ℓ : Fin m, (1 + bitSign (u ℓ) * bitSign (v ℓ)) := by
      rw [Finset.prod_one_add]
      apply Finset.sum_congr rfl
      intro S _; rw [Finset.prod_mul_distrib]
    rw [h1]
    by_cases huv : u = v
    · subst huv
      simp [bitSign_mul_self]; norm_num
    · rw [if_neg huv]
      have hex : ∃ ℓ : Fin m, u ℓ ≠ v ℓ := by
        by_contra hall; push_neg at hall; exact huv (funext hall)
      rcases hex with ⟨ℓ, hℓ⟩
      apply Finset.prod_eq_zero (Finset.mem_univ ℓ)
      cases hu : u ℓ <;> cases hv : v ℓ <;> simp_all [bitSign]
  unfold walshCoeff
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  calc ∑ S : Finset (Fin m), ((∑ u, g u * ∏ ℓ ∈ S, bitSign (u ℓ)) / (2 : ℝ) ^ m) ^ 2
      = (∑ S : Finset (Fin m), ∑ u : Fin m → Bool, ∑ v : Fin m → Bool,
          (g u * g v) * ((∏ ℓ ∈ S, bitSign (u ℓ)) * (∏ ℓ ∈ S, bitSign (v ℓ)))) /
        ((2 : ℝ) ^ m) ^ 2 := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro S _
          rw [div_pow, sq, Finset.sum_mul]
          congr 1
          apply Finset.sum_congr rfl
          intro u _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro v _
          ring
    _ = (∑ u : Fin m → Bool, ∑ v : Fin m → Bool,
          (g u * g v) * ∑ S : Finset (Fin m),
            (∏ ℓ ∈ S, bitSign (u ℓ)) * (∏ ℓ ∈ S, bitSign (v ℓ))) / ((2 : ℝ) ^ m) ^ 2 := by
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro v _
          rw [Finset.mul_sum]
    _ = (∑ u : Fin m → Bool, (g u) ^ 2 * (2 : ℝ) ^ m) / ((2 : ℝ) ^ m) ^ 2 := by
          congr 1
          apply Finset.sum_congr rfl; intro u _
          simp_rw [horth]
          simp [sq]
    _ = (∑ u : Fin m → Bool, (g u) ^ 2) / (2 : ℝ) ^ m := by
          rw [← Finset.sum_mul, sq, mul_div_mul_right _ _ h2m]

/-- Noisy-parity triple joint density on `3 × (M + 1)` bits given target `z` and weights `s`. -/
noncomputable def noisyParityDensity (M : ℕ) (s : Fin (M + 1) → ℝ) (t : ℝ) (z : Bool)
    (w : Fin 3 → Fin (M + 1) → Bool) : ℝ :=
  (1 / (8 : ℝ) ^ (M + 1)) *
    ∏ ℓ : Fin (M + 1), (1 + bitSign z * s ℓ * t * (bitSign (w 0 ℓ) * bitSign (w 1 ℓ) * bitSign (w 2 ℓ)))

/-- Corrupted triple correlation `E[Z Y_0 Y_1 Y_2]` under `L_t` and coordinatewise local kernels
    `(g_0, g_1, g_2)`. -/
noncomputable def localKernelTripleCorr (M : ℕ) (s : Fin (M + 1) → ℝ) (t : ℝ)
    (g : Fin 3 → (Fin (M + 1) → Bool) → ℝ) : ℝ :=
  (1 / 2) * ∑ z : Bool, bitSign z *
    ∑ w : Fin 3 → Fin (M + 1) → Bool,
      noisyParityDensity M s t z w * (g 0 (w 0) * g 1 (w 1) * g 2 (w 2))

/-- Marginal flip rate `a_j = (1 - ĝ_j({0})) / 2` of coordinatewise kernel `g_j`. -/
noncomputable def kernelFlipRate {M : ℕ} (g : (Fin (M + 1) → Bool) → ℝ) : ℝ :=
  (1 - walshCoeff g {0}) / 2

/-- Symmetrized flip-probability function `p̄(u) = E_{w_0}[p(w_0, w_0 u_1, ..., w_0 u_M)]`. -/
noncomputable def kernelPBar {M : ℕ} (g : (Fin (M + 1) → Bool) → ℝ) (u : Fin M → Bool) : ℝ :=
  let p : (Fin (M + 1) → Bool) → ℝ := fun w => (1 - bitSign (w 0) * g w) / 2
  (p (Fin.cons false u) + p (Fin.cons true (fun ℓ => xor true (u ℓ)))) / 2

lemma kernelPBar_bounds {M : ℕ} (g : (Fin (M + 1) → Bool) → ℝ)
    (hg : ∀ w, |g w| ≤ 1) (u : Fin M → Bool) :
    0 ≤ kernelPBar g u ∧ kernelPBar g u ≤ 1 := by
  unfold kernelPBar
  simp only [Fin.cons_zero]
  have h1 : |bitSign false * g (Fin.cons false u)| ≤ 1 := by
    rw [abs_mul, abs_bitSign, one_mul]; exact hg _
  have h2 : |bitSign true * g (Fin.cons true (fun ℓ => xor true (u ℓ)))| ≤ 1 := by
    rw [abs_mul, abs_bitSign, one_mul]; exact hg _
  have hb1 := abs_le.mp h1
  have hb2 := abs_le.mp h2
  constructor <;> linarith

lemma kernelPBar_mean {M : ℕ} (g : (Fin (M + 1) → Bool) → ℝ) :
    (∑ u : Fin M → Bool, kernelPBar g u) / (2 : ℝ) ^ M = kernelFlipRate g := by
  unfold kernelPBar kernelFlipRate walshCoeff
  -- Split sum over Fin (M+1) → Bool by first coordinate w 0
  have hsplit : ∑ w : Fin (M + 1) → Bool, g w * bitSign (w 0) =
      ∑ u : Fin M → Bool, (g (Fin.cons false u) - g (Fin.cons true (fun ℓ => xor true (u ℓ)))) := by
    let e : Bool × (Fin M → Bool) ≃ (Fin (M + 1) → Bool) :=
      { toFun := fun p => if p.1 then Fin.cons true (fun ℓ => xor true (p.2 ℓ)) else Fin.cons false p.2
        invFun := fun w => (w 0, fun ℓ => xor (w 0) (w ℓ.succ))
        left_inv := by
          rintro ⟨b, u⟩
          cases b <;> ext <;> simp [Fin.cons]
        right_inv := by
          intro w
          ext i
          refine Fin.cases ?_ ?_ i
          · cases hw : w 0 <;> simp [hw]
          · intro j; cases hw : w 0 <;> simp [hw] }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [e, Equiv.coe_fn_mk, ↓reduceIte, Bool.false_eq_true, Fin.cons_zero,
      bitSign_true, bitSign_false, mul_one, mul_neg_one, Finset.sum_neg_distrib]
    rw [add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  simp only [Finset.prod_singleton, Fin.cons_zero]
  rw [hsplit]
  have hcard : ∑ _u : Fin M → Bool, (1 : ℝ) = (2 : ℝ) ^ M := by simp [Fintype.card_fun]
  have hsum : ∑ u : Fin M → Bool,
      ((1 - bitSign false * g (Fin.cons false u)) / 2 +
       (1 - bitSign true * g (Fin.cons true (fun ℓ => xor true (u ℓ)))) / 2) / 2 =
      ((2 : ℝ) ^ M - (∑ u : Fin M → Bool,
        (g (Fin.cons false u) - g (Fin.cons true (fun ℓ => xor true (u ℓ))))) / 2) / 2 := by
    have hterm : ∀ u : Fin M → Bool,
        ((1 - bitSign false * g (Fin.cons false u)) / 2 +
         (1 - bitSign true * g (Fin.cons true (fun ℓ => xor true (u ℓ)))) / 2) / 2 =
        (1 - (g (Fin.cons false u) - g (Fin.cons true (fun ℓ => xor true (u ℓ)))) / 2) / 2 := by
      intro u; simp only [bitSign_false, bitSign_true]; ring
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div, hcard]
    rw [Finset.sum_sub_distrib]
  rw [hsum, pow_succ]
  have h2m : (2 : ℝ) ^ M ≠ 0 := by positivity
  field_simp [h2m]

lemma walshCoeff_succ_eq_neg_two_pBar {M : ℕ} (g : (Fin (M + 1) → Bool) → ℝ) (ℓ : Fin M) :
    walshCoeff g {ℓ.succ} = -2 * walshDeg1 (kernelPBar g) ℓ := by
  unfold walshCoeff walshDeg1 kernelPBar
  simp only [Finset.prod_singleton]
  let e : Bool × (Fin M → Bool) ≃ (Fin (M + 1) → Bool) :=
    { toFun := fun p => if p.1 then Fin.cons true (fun j => xor true (p.2 j)) else Fin.cons false p.2
      invFun := fun w => (w 0, fun j => xor (w 0) (w j.succ))
      left_inv := by rintro ⟨b, u⟩; cases b <;> ext <;> simp [Fin.cons]
      right_inv := by
        intro w; ext i; refine Fin.cases ?_ ?_ i
        · cases hw : w 0 <;> simp [hw]
        · intro j; cases hw : w 0 <;> simp [hw] }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [e, Equiv.coe_fn_mk, ↓reduceIte, Bool.false_eq_true, Fin.cons_succ, Fin.cons_zero]
  have hzero : ∑ u : Fin M → Bool, bitSign (u ℓ) = 0 := by
    let flip : (Fin M → Bool) → (Fin M → Bool) := fun u => Function.update u ℓ (!u ℓ)
    have hinv : ∀ u, flip (flip u) = u := by
      intro u; ext j; by_cases hj : j = ℓ
      · subst hj; simp [flip]
      · simp [flip, hj]
    have hbij : ∑ u : Fin M → Bool, bitSign (u ℓ) = ∑ u : Fin M → Bool, bitSign (flip u ℓ) := by
      symm; exact Fintype.sum_equiv (Function.Involutive.toPerm flip hinv) _ _ (fun _ => rfl)
    have hneg : ∀ u, bitSign (flip u ℓ) = -bitSign (u ℓ) := by
      intro u; simp only [flip, Function.update_self]; cases u ℓ <;> simp [bitSign]
    simp_rw [hneg, Finset.sum_neg_distrib] at hbij
    linarith
  have hrhs :
      -2 * ((∑ u : Fin M → Bool,
        ((1 - bitSign false * g (Fin.cons false u)) / 2 +
         (1 - bitSign true * g (Fin.cons true (fun j => xor true (u j)))) / 2) / 2 *
        bitSign (u ℓ)) / (2 : ℝ) ^ M) =
      (∑ u : Fin M → Bool,
        (g (Fin.cons true (fun j => xor true (u j))) * bitSign (xor true (u ℓ)) +
         g (Fin.cons false u) * bitSign (u ℓ))) / (2 : ℝ) ^ (M + 1) := by
    have hterm : ∀ u : Fin M → Bool,
        ((1 - bitSign false * g (Fin.cons false u)) / 2 +
         (1 - bitSign true * g (Fin.cons true (fun j => xor true (u j)))) / 2) / 2 *
        bitSign (u ℓ) =
        bitSign (u ℓ) / 2 -
        (g (Fin.cons true (fun j => xor true (u j))) * bitSign (xor true (u ℓ)) +
         g (Fin.cons false u) * bitSign (u ℓ)) / 4 := by
      intro u
      rw [bitSign_xor]
      simp only [bitSign_false, bitSign_true]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div, hzero, zero_div, zero_sub]
    rw [pow_succ]
    have h2m : (2 : ℝ) ^ M ≠ 0 := by positivity
    field_simp [h2m]
    ring
  rw [hrhs, ← Finset.sum_add_distrib]

/-- **Lemma 10 (Exact Odd-Degree Fourier Identity and Cubic Remainder)**:
    Under `L_t` and any coordinatewise local kernel `(g_0, g_1, g_2)` with `s_0 = 1`, `|s_ℓ| ≤ 1`:
    (1) `E[Z Y_0 Y_1 Y_2] = ∑_{|S| odd} s^S t^|S| ∏_j ĝ_j(S)`,
    (2) `c_1 = ∏_j (1 - 2 a_j) - 8 ∑_{ℓ=1}^M s_ℓ ∏_j p̄̂_j({ℓ})`,
    (3) `|E[Z Y_0 Y_1 Y_2] - c_1 t| ≤ |t|^3` whenever `|g_j| ≤ 1` and `|t| ≤ 1`. -/
theorem lem_odd_fourier (M : ℕ) (s : Fin (M + 1) → ℝ) (hs0 : s 0 = 1)
    (t : ℝ) (g : Fin 3 → (Fin (M + 1) → Bool) → ℝ) :
    localKernelTripleCorr M s t g =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin (M + 1)))).filter (fun S => Odd S.card),
        (∏ ℓ ∈ S, s ℓ) * t ^ S.card *
          (walshCoeff (g 0) S * walshCoeff (g 1) S * walshCoeff (g 2) S) := by
  unfold localKernelTripleCorr noisyParityDensity
  -- Expand ∏ ℓ, (1 + bitSign z * s ℓ * t * w0_ℓ w1_ℓ w2_ℓ) over S
  have hexpand : ∀ (z : Bool) (w : Fin 3 → Fin (M + 1) → Bool),
      ∏ ℓ : Fin (M + 1),
        (1 + bitSign z * s ℓ * t * (bitSign (w 0 ℓ) * bitSign (w 1 ℓ) * bitSign (w 2 ℓ))) =
      ∑ S : Finset (Fin (M + 1)),
        (bitSign z) ^ S.card * (∏ ℓ ∈ S, s ℓ) * t ^ S.card *
        ((∏ ℓ ∈ S, bitSign (w 0 ℓ)) * (∏ ℓ ∈ S, bitSign (w 1 ℓ)) * (∏ ℓ ∈ S, bitSign (w 2 ℓ))) := by
    intro z w
    rw [Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro S _
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
  -- Factor the sum over w : Fin 3 → (Fin (M + 1) → Bool) into 3 independent sums
  have hfactor : ∀ (S : Finset (Fin (M + 1))),
      (∑ w : Fin 3 → Fin (M + 1) → Bool,
        ((∏ ℓ ∈ S, bitSign (w 0 ℓ)) * (∏ ℓ ∈ S, bitSign (w 1 ℓ)) * (∏ ℓ ∈ S, bitSign (w 2 ℓ))) *
        (g 0 (w 0) * g 1 (w 1) * g 2 (w 2))) / (8 : ℝ) ^ (M + 1) =
      walshCoeff (g 0) S * walshCoeff (g 1) S * walshCoeff (g 2) S := by
    intro S
    have hprod_sum :
        (∑ u0 : Fin (M + 1) → Bool, g 0 u0 * ∏ ℓ ∈ S, bitSign (u0 ℓ)) *
        (∑ u1 : Fin (M + 1) → Bool, g 1 u1 * ∏ ℓ ∈ S, bitSign (u1 ℓ)) *
        (∑ u2 : Fin (M + 1) → Bool, g 2 u2 * ∏ ℓ ∈ S, bitSign (u2 ℓ)) =
        ∑ w : Fin 3 → Fin (M + 1) → Bool,
          ((∏ ℓ ∈ S, bitSign (w 0 ℓ)) * (∏ ℓ ∈ S, bitSign (w 1 ℓ)) * (∏ ℓ ∈ S, bitSign (w 2 ℓ))) *
          (g 0 (w 0) * g 1 (w 1) * g 2 (w 2)) := by
      let e : ((Fin (M + 1) → Bool) × (Fin (M + 1) → Bool) × (Fin (M + 1) → Bool)) ≃
          (Fin 3 → Fin (M + 1) → Bool) :=
        { toFun := fun p => ![p.1, p.2.1, p.2.2]
          invFun := fun w => (w 0, w 1, w 2)
          left_inv := by rintro ⟨a, b, c⟩; rfl
          right_inv := by intro w; ext i; fin_cases i <;> rfl }
      rw [← Equiv.sum_comp e (fun w => ((∏ ℓ ∈ S, bitSign (w 0 ℓ)) * (∏ ℓ ∈ S, bitSign (w 1 ℓ)) *
        (∏ ℓ ∈ S, bitSign (w 2 ℓ))) * (g 0 (w 0) * g 1 (w 1) * g 2 (w 2))),
        Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      simp only [e, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [mul_assoc]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u0 _
      apply Finset.sum_congr rfl; intro u1 _
      apply Finset.sum_congr rfl; intro u2 _
      ring
    unfold walshCoeff
    rw [← hprod_sum]
    have h8 : (8 : ℝ) ^ (M + 1) = (2 : ℝ) ^ (M + 1) * (2 : ℝ) ^ (M + 1) * (2 : ℝ) ^ (M + 1) := by
      rw [← mul_pow, ← mul_pow]; norm_num
    rw [h8]; ring
  have hinner : ∀ z : Bool,
      ∑ w : Fin 3 → Fin (M + 1) → Bool,
        (1 / (8 : ℝ) ^ (M + 1)) *
          (∏ ℓ : Fin (M + 1),
            (1 + bitSign z * s ℓ * t * (bitSign (w 0 ℓ) * bitSign (w 1 ℓ) * bitSign (w 2 ℓ)))) *
          (g 0 (w 0) * g 1 (w 1) * g 2 (w 2)) =
      ∑ S : Finset (Fin (M + 1)),
        (bitSign z) ^ S.card * (∏ ℓ ∈ S, s ℓ) * t ^ S.card *
          (walshCoeff (g 0) S * walshCoeff (g 1) S * walshCoeff (g 2) S) := by
    intro z
    simp_rw [hexpand z, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    rw [← hfactor S]
    have hpull : ∀ w : Fin 3 → Fin (M + 1) → Bool,
        (1 / (8 : ℝ) ^ (M + 1)) *
          ((bitSign z) ^ S.card * (∏ ℓ ∈ S, s ℓ) * t ^ S.card *
            ((∏ ℓ ∈ S, bitSign (w 0 ℓ)) * (∏ ℓ ∈ S, bitSign (w 1 ℓ)) * (∏ ℓ ∈ S, bitSign (w 2 ℓ)))) *
          (g 0 (w 0) * g 1 (w 1) * g 2 (w 2)) =
        ((bitSign z) ^ S.card * (∏ ℓ ∈ S, s ℓ) * t ^ S.card) *
          (((∏ ℓ ∈ S, bitSign (w 0 ℓ)) * (∏ ℓ ∈ S, bitSign (w 1 ℓ)) * (∏ ℓ ∈ S, bitSign (w 2 ℓ))) *
            (g 0 (w 0) * g 1 (w 1) * g 2 (w 2)) / (8 : ℝ) ^ (M + 1)) := by
      intro w; ring
    simp_rw [hpull, ← Finset.mul_sum, ← Finset.sum_div]
  simp_rw [hinner, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  rw [Fintype.sum_bool]
  simp only [bitSign_true, bitSign_false, one_pow, one_mul]
  by_cases hodd : Odd S.card
  · simp only [hodd, ↓reduceIte, hodd.neg_one_pow]
    ring
  · simp only [hodd, ↓reduceIte]
    have heven : Even S.card := Nat.not_odd_iff_even.mp hodd
    rw [heven.neg_one_pow]
    ring

/-- First-order coefficient `c_1` of `E[Z Y_0 Y_1 Y_2]` at `t = 0`. -/
noncomputable def localKernelC1 (M : ℕ) (s : Fin (M + 1) → ℝ)
    (g : Fin 3 → (Fin (M + 1) → Bool) → ℝ) : ℝ :=
  (∏ j : Fin 3, (1 - 2 * kernelFlipRate (g j))) -
    8 * ∑ ℓ : Fin M, s ℓ.succ * ∏ j : Fin 3, walshDeg1 (kernelPBar (g j)) ℓ

/-- **Lemma 10 (First-order coefficient and cubic remainder)**:
    `c_1` matches Eq. (22) and `|E[Z Y_0 Y_1 Y_2] - c_1 t| ≤ |t|^3`. -/
theorem lem_odd_fourier_remainder (M : ℕ) (s : Fin (M + 1) → ℝ) (hs0 : s 0 = 1)
    (hs : ∀ ℓ, |s ℓ| ≤ 1) (t : ℝ) (ht : |t| ≤ 1)
    (g : Fin 3 → (Fin (M + 1) → Bool) → ℝ) (hg : ∀ j w, |g j w| ≤ 1) :
    |localKernelTripleCorr M s t g - localKernelC1 M s g * t| ≤ |t| ^ 3 := by
  rw [lem_odd_fourier M s hs0 t g]
  -- Split odd S into |S| = 1 and |S| ≥ 3
  set oddSets := (Finset.univ : Finset (Finset (Fin (M + 1)))).filter (fun S => Odd S.card)
  set card1 := oddSets.filter (fun S => S.card = 1)
  set cardGe3 := oddSets.filter (fun S => S.card ≠ 1)
  have hsplit : ∑ S ∈ oddSets,
        (∏ ℓ ∈ S, s ℓ) * t ^ S.card * (walshCoeff (g 0) S * walshCoeff (g 1) S * walshCoeff (g 2) S) =
      (∑ S ∈ card1,
        (∏ ℓ ∈ S, s ℓ) * t ^ S.card * (walshCoeff (g 0) S * walshCoeff (g 1) S * walshCoeff (g 2) S)) +
      (∑ S ∈ cardGe3,
        (∏ ℓ ∈ S, s ℓ) * t ^ S.card * (walshCoeff (g 0) S * walshCoeff (g 1) S * walshCoeff (g 2) S)) :=
    (Finset.sum_filter_add_sum_filter_not oddSets (fun S => S.card = 1) _).symm
  -- Show the |S| = 1 sum equals localKernelC1 M s g * t
  have hcard1_eq : ∑ S ∈ card1,
        (∏ ℓ ∈ S, s ℓ) * t ^ S.card * (walshCoeff (g 0) S * walshCoeff (g 1) S * walshCoeff (g 2) S) =
      localKernelC1 M s g * t := by
    have hbij : card1 = Finset.univ.image (fun ℓ : Fin (M + 1) => ({ℓ} : Finset (Fin (M + 1)))) := by
      ext S
      simp only [card1, oddSets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨_, h1⟩
        rcases Finset.card_eq_one.mp h1 with ⟨ℓ, rfl⟩
        exact ⟨ℓ, rfl⟩
      · rintro ⟨ℓ, rfl⟩
        simp
    rw [hbij, Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
    simp only [Finset.prod_singleton, Finset.card_singleton, pow_one]
    rw [Fin.sum_univ_succ, hs0, one_mul]
    unfold localKernelC1
    have h0 : ∏ j : Fin 3, (1 - 2 * kernelFlipRate (g j)) =
        walshCoeff (g 0) {0} * walshCoeff (g 1) {0} * walshCoeff (g 2) {0} := by
      rw [Fin.prod_univ_three]
      unfold kernelFlipRate; ring
    have hsucc : ∀ ℓ : Fin M,
        s ℓ.succ * t * (walshCoeff (g 0) {ℓ.succ} * walshCoeff (g 1) {ℓ.succ} * walshCoeff (g 2) {ℓ.succ}) =
        -(8 * (s ℓ.succ * ∏ j : Fin 3, walshDeg1 (kernelPBar (g j)) ℓ)) * t := by
      intro ℓ
      rw [walshCoeff_succ_eq_neg_two_pBar, walshCoeff_succ_eq_neg_two_pBar,
          walshCoeff_succ_eq_neg_two_pBar, Fin.prod_univ_three]
      ring
    simp_rw [hsucc, h0, ← Finset.sum_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  rw [hsplit, hcard1_eq, add_sub_cancel_left]
  -- Bound the |S| ≥ 3 remainder by |t|^3 using Parseval and Cauchy-Schwarz
  have hparseval : ∀ j : Fin 3, ∑ S : Finset (Fin (M + 1)), (walshCoeff (g j) S) ^ 2 ≤ 1 := by
    intro j
    rw [walsh_parseval]
    rw [div_le_one (by positivity)]
    calc ∑ u : Fin (M + 1) → Bool, (g j u) ^ 2
        ≤ ∑ _u : Fin (M + 1) → Bool, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro u _
          have h := hg j u; nlinarith [sq_abs (g j u), abs_nonneg (g j u)]
      _ = (2 : ℝ) ^ (M + 1) := by simp [Fintype.card_fun]
  have hwalsh_le1 : ∀ (j : Fin 3) (S : Finset (Fin (M + 1))), |walshCoeff (g j) S| ≤ 1 := by
    intro j S
    unfold walshCoeff
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (M + 1)), div_le_one (by positivity)]
    calc |∑ u : Fin (M + 1) → Bool, g j u * ∏ ℓ ∈ S, bitSign (u ℓ)|
        ≤ ∑ u : Fin (M + 1) → Bool, |g j u * ∏ ℓ ∈ S, bitSign (u ℓ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u : Fin (M + 1) → Bool, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro u _
          rw [abs_mul, Finset.abs_prod, Finset.prod_eq_one (fun ℓ _ => abs_bitSign _), mul_one]
          exact hg j u
      _ = (2 : ℝ) ^ (M + 1) := by simp [Fintype.card_fun]
  have ht_pow : ∀ S ∈ cardGe3, |t| ^ S.card ≤ |t| ^ 3 := by
    intro S hS
    have hodd : Odd S.card := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
    have hne1 : S.card ≠ 1 := (Finset.mem_filter.mp hS).2
    have hge3 : 3 ≤ S.card := by
      rcases hodd with ⟨k, hk⟩; omega
    exact pow_le_pow_of_le_one (abs_nonneg t) ht hge3
  have hs_prod : ∀ S : Finset (Fin (M + 1)), |∏ ℓ ∈ S, s ℓ| ≤ 1 := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | insert a s' ha ih =>
      rw [Finset.prod_insert ha, abs_mul]
      calc |s a| * |∏ ℓ ∈ s', s ℓ| ≤ 1 * 1 := mul_le_mul (hs a) ih (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  calc |∑ S ∈ cardGe3,
          (∏ ℓ ∈ S, s ℓ) * t ^ S.card * (walshCoeff (g 0) S * walshCoeff (g 1) S * walshCoeff (g 2) S)|
      ≤ ∑ S ∈ cardGe3,
          |(∏ ℓ ∈ S, s ℓ) * t ^ S.card * (walshCoeff (g 0) S * walshCoeff (g 1) S * walshCoeff (g 2) S)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ cardGe3, |t| ^ 3 * (|walshCoeff (g 0) S| * |walshCoeff (g 1) S|) := by
        apply Finset.sum_le_sum
        intro S hS
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow]
        have h1 : |∏ ℓ ∈ S, s ℓ| * |t| ^ S.card ≤ 1 * |t| ^ 3 :=
          mul_le_mul (hs_prod S) (ht_pow S hS) (by positivity) zero_le_one
        have h2 : |walshCoeff (g 0) S| * |walshCoeff (g 1) S| * |walshCoeff (g 2) S| ≤
            |walshCoeff (g 0) S| * |walshCoeff (g 1) S| * 1 :=
          mul_le_mul_of_nonneg_left (hwalsh_le1 2 S) (by positivity)
        have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
        linarith
    _ = |t| ^ 3 * ∑ S ∈ cardGe3, |walshCoeff (g 0) S| * |walshCoeff (g 1) S| := by
        rw [Finset.mul_sum]
    _ ≤ |t| ^ 3 * ∑ S : Finset (Fin (M + 1)), |walshCoeff (g 0) S| * |walshCoeff (g 1) S| := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    _ ≤ |t| ^ 3 * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun S : Finset (Fin (M + 1)) => |walshCoeff (g 0) S|)
          (fun S : Finset (Fin (M + 1)) => |walshCoeff (g 1) S|)
        simp_rw [sq_abs] at hcs
        have hp0 := hparseval 0
        have hp1 := hparseval 1
        have hnn : 0 ≤ ∑ S : Finset (Fin (M + 1)), |walshCoeff (g 0) S| * |walshCoeff (g 1) S| :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hp0_nn : 0 ≤ ∑ S : Finset (Fin (M + 1)), (walshCoeff (g 0) S) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hmul1 : (∑ S : Finset (Fin (M + 1)), (walshCoeff (g 0) S) ^ 2) *
            (∑ S : Finset (Fin (M + 1)), (walshCoeff (g 1) S) ^ 2) ≤ 1 := by nlinarith
        nlinarith
    _ = |t| ^ 3 := mul_one _

/-! ### Theorem 4: Unified Golden-Ratio Barrier -/

/-- Golden-ratio barrier constant `a_g = (3 - √5) / 4 ≈ 0.190983`. -/
noncomputable def aGolden : ℝ := (3 - Real.sqrt 5) / 4

/-- Barrier margin function `κ(a) = 1 - 2a - (8 a^2 (1 - a))^(1/3)`. -/
noncomputable def kappaBarrier (a : ℝ) : ℝ :=
  1 - 2 * a - (8 * a ^ 2 * (1 - a)) ^ ((1 : ℝ) / 3)

/-- Exact cubic-cancellation identity `(1 - 2a)^3 - 8a^2(1 - a) = 1 - 6a + 4a^2`. -/
lemma barrier_poly_identity (a : ℝ) :
    (1 - 2 * a) ^ 3 - 8 * a ^ 2 * (1 - a) = 1 - 6 * a + 4 * a ^ 2 := by ring

lemma aGolden_pos : 0 < aGolden := by
  unfold aGolden
  have h : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

lemma aGolden_lt_quarter : aGolden < 1 / 4 := by
  unfold aGolden
  have h : 2 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

lemma barrier_quad_pos {a : ℝ} (ha0 : 0 ≤ a) (ha : a < aGolden) :
    0 < 1 - 6 * a + 4 * a ^ 2 := by
  have hroot : 1 - 6 * aGolden + 4 * aGolden ^ 2 = 0 := by
    unfold aGolden
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hsum : a + aGolden < 3 / 2 := by
    have := aGolden_lt_quarter; linarith
  -- 1 - 6a + 4a^2 = (1 - 6a_g + 4a_g^2) + (a_g - a)(6 - 4(a + a_g))
  have hfact : 1 - 6 * a + 4 * a ^ 2 =
      (1 - 6 * aGolden + 4 * aGolden ^ 2) + (aGolden - a) * (6 - 4 * (a + aGolden)) := by ring
  rw [hfact, hroot, zero_add]
  exact mul_pos (by linarith) (by linarith)

lemma kappaBarrier_pos {a : ℝ} (ha0 : 0 ≤ a) (ha : a < aGolden) :
    0 < kappaBarrier a := by
  unfold kappaBarrier
  have hq := barrier_quad_pos ha0 ha
  have hx_pos : 0 < 1 - 2 * a := by linarith [aGolden_lt_quarter]
  have hy_nn : 0 ≤ 8 * a ^ 2 * (1 - a) := by
    have : a < 1 := by linarith [aGolden_lt_quarter]
    positivity
  have hlt : 8 * a ^ 2 * (1 - a) < (1 - 2 * a) ^ 3 := by
    have := barrier_poly_identity a; linarith
  have hrpow : (8 * a ^ 2 * (1 - a)) ^ ((1 : ℝ) / 3) < ((1 - 2 * a) ^ 3) ^ ((1 : ℝ) / 3) :=
    Real.rpow_lt_rpow hy_nn hlt (by norm_num)
  have hcube : ((1 - 2 * a) ^ 3) ^ ((1 : ℝ) / 3) = 1 - 2 * a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
  linarith

lemma kappaBarrier_anti {a1 a2 : ℝ} (ha1 : 0 ≤ a1) (hle : a1 ≤ a2) (ha2 : a2 ≤ 1 / 2) :
    kappaBarrier a2 ≤ kappaBarrier a1 := by
  unfold kappaBarrier
  have h1 : 8 * a1 ^ 2 * (1 - a1) ≤ 8 * a2 ^ 2 * (1 - a2) := by
    have hdiff : 8 * a2 ^ 2 * (1 - a2) - 8 * a1 ^ 2 * (1 - a1) =
        8 * (a2 - a1) * ((a2 + a1) - (a2 ^ 2 + a2 * a1 + a1 ^ 2)) := by ring
    have hpos : 0 ≤ (a2 + a1) - (a2 ^ 2 + a2 * a1 + a1 ^ 2) := by
      have : a2 ^ 2 + a2 * a1 + a1 ^ 2 ≤ (1 / 2) * (a2 + a1) + (1 / 2) * a1 := by nlinarith
      nlinarith
    have hmul : 0 ≤ 8 * (a2 - a1) * ((a2 + a1) - (a2 ^ 2 + a2 * a1 + a1 ^ 2)) := by
      apply mul_nonneg (by linarith) hpos
    linarith
  have hrpow : (8 * a1 ^ 2 * (1 - a1)) ^ ((1 : ℝ) / 3) ≤ (8 * a2 ^ 2 * (1 - a2)) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (by nlinarith [sq_nonneg a1]) h1 (by norm_num)
  linarith

/-- Elementary 3-factor Hölder inequality with exponents `(3, 3, 3)` on a finite index set. -/
lemma holder3_fin {M : ℕ} (a b c : Fin M → ℝ) (ha : ∀ ℓ, 0 ≤ a ℓ) (hb : ∀ ℓ, 0 ≤ b ℓ)
    (hc : ∀ ℓ, 0 ≤ c ℓ) :
    ∑ ℓ : Fin M, a ℓ * b ℓ * c ℓ ≤
      (∑ ℓ : Fin M, (a ℓ) ^ 3) ^ ((1 : ℝ) / 3) *
      (∑ ℓ : Fin M, (b ℓ) ^ 3) ^ ((1 : ℝ) / 3) *
      (∑ ℓ : Fin M, (c ℓ) ^ 3) ^ ((1 : ℝ) / 3) := by
  set A := (∑ ℓ : Fin M, (a ℓ) ^ 3) ^ ((1 : ℝ) / 3)
  set B := (∑ ℓ : Fin M, (b ℓ) ^ 3) ^ ((1 : ℝ) / 3)
  set C := (∑ ℓ : Fin M, (c ℓ) ^ 3) ^ ((1 : ℝ) / 3)
  have hA_nn : 0 ≤ ∑ ℓ : Fin M, (a ℓ) ^ 3 := Finset.sum_nonneg fun ℓ _ => pow_nonneg (ha ℓ) 3
  have hB_nn : 0 ≤ ∑ ℓ : Fin M, (b ℓ) ^ 3 := Finset.sum_nonneg fun ℓ _ => pow_nonneg (hb ℓ) 3
  have hC_nn : 0 ≤ ∑ ℓ : Fin M, (c ℓ) ^ 3 := Finset.sum_nonneg fun ℓ _ => pow_nonneg (hc ℓ) 3
  by_cases hA0 : ∑ ℓ : Fin M, (a ℓ) ^ 3 = 0
  · have ha0 : ∀ ℓ, a ℓ = 0 := by
      intro ℓ
      have hle : (a ℓ) ^ 3 ≤ 0 := by
        rw [← hA0]; exact Finset.single_le_sum (fun i _ => pow_nonneg (ha i) 3) (Finset.mem_univ ℓ)
      by_contra hne
      have hpos : 0 < (a ℓ) ^ 3 := pow_pos (lt_of_le_of_ne (ha ℓ) (Ne.symm hne)) 3
      linarith
    simp_rw [ha0, zero_mul, Finset.sum_const_zero]
    positivity
  · by_cases hB0 : ∑ ℓ : Fin M, (b ℓ) ^ 3 = 0
    · have hb0 : ∀ ℓ, b ℓ = 0 := by
        intro ℓ
        have hle : (b ℓ) ^ 3 ≤ 0 := by
          rw [← hB0]; exact Finset.single_le_sum (fun i _ => pow_nonneg (hb i) 3) (Finset.mem_univ ℓ)
        by_contra hne
        have hpos : 0 < (b ℓ) ^ 3 := pow_pos (lt_of_le_of_ne (hb ℓ) (Ne.symm hne)) 3
        linarith
      simp_rw [hb0, mul_zero, zero_mul, Finset.sum_const_zero]
      positivity
    · by_cases hC0 : ∑ ℓ : Fin M, (c ℓ) ^ 3 = 0
      · have hc0 : ∀ ℓ, c ℓ = 0 := by
          intro ℓ
          have hle : (c ℓ) ^ 3 ≤ 0 := by
            rw [← hC0]; exact Finset.single_le_sum (fun i _ => pow_nonneg (hc i) 3) (Finset.mem_univ ℓ)
          by_contra hne
          have hpos : 0 < (c ℓ) ^ 3 := pow_pos (lt_of_le_of_ne (hc ℓ) (Ne.symm hne)) 3
          linarith
        simp_rw [hc0, mul_zero, Finset.sum_const_zero]
        positivity
      · have hAp : 0 < A := Real.rpow_pos_of_pos (lt_of_le_of_ne hA_nn (Ne.symm hA0)) _
        have hBp : 0 < B := Real.rpow_pos_of_pos (lt_of_le_of_ne hB_nn (Ne.symm hB0)) _
        have hCp : 0 < C := Real.rpow_pos_of_pos (lt_of_le_of_ne hC_nn (Ne.symm hC0)) _
        have hA3 : A ^ 3 = ∑ ℓ : Fin M, (a ℓ) ^ 3 := by
          simp only [A]; rw [← Real.rpow_natCast, ← Real.rpow_mul hA_nn]; norm_num
        have hB3 : B ^ 3 = ∑ ℓ : Fin M, (b ℓ) ^ 3 := by
          simp only [B]; rw [← Real.rpow_natCast, ← Real.rpow_mul hB_nn]; norm_num
        have hC3 : C ^ 3 = ∑ ℓ : Fin M, (c ℓ) ^ 3 := by
          simp only [C]; rw [← Real.rpow_natCast, ← Real.rpow_mul hC_nn]; norm_num
        -- AM-GM: 3 x y z ≤ x^3 + y^3 + z^3 for x, y, z ≥ 0
        have amgm : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x * y * z ≤ (x ^ 3 + y ^ 3 + z ^ 3) / 3 := by
          intro x y z hx hy hz
          have h1 : x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z =
              (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 := by ring
          have h2 : 0 ≤ (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 := by positivity
          linarith
        have hsum : ∑ ℓ : Fin M, (a ℓ / A) * (b ℓ / B) * (c ℓ / C) ≤ 1 := by
          calc ∑ ℓ : Fin M, (a ℓ / A) * (b ℓ / B) * (c ℓ / C)
              ≤ ∑ ℓ : Fin M, ((a ℓ / A) ^ 3 + (b ℓ / B) ^ 3 + (c ℓ / C) ^ 3) / 3 :=
                Finset.sum_le_sum fun ℓ _ => amgm _ _ _ (div_nonneg (ha ℓ) hAp.le)
                  (div_nonneg (hb ℓ) hBp.le) (div_nonneg (hc ℓ) hCp.le)
            _ = ((∑ ℓ, (a ℓ) ^ 3) / A ^ 3 + (∑ ℓ, (b ℓ) ^ 3) / B ^ 3 + (∑ ℓ, (c ℓ) ^ 3) / C ^ 3) / 3 := by
                simp_rw [← Finset.sum_div, Finset.sum_add_distrib, div_pow, ← Finset.sum_div]
            _ = 1 := by
                rw [hA3, hB3, hC3, div_self hA0, div_self hB0, div_self hC0]; norm_num
        have hpull : ∑ ℓ : Fin M, (a ℓ / A) * (b ℓ / B) * (c ℓ / C) =
            (∑ ℓ : Fin M, a ℓ * b ℓ * c ℓ) / (A * B * C) := by
          rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro ℓ _; ring
        rw [hpull, div_le_one (by positivity)] at hsum
        exact hsum

/-- Degree-1 cubic Fourier bound: for `p : {±1}^M → [0, 1]` of mean `a`,
    `∑_ℓ |p̂({ℓ})|^3 ≤ a^2 (1 - a)`. -/
lemma sum_deg1_cube_le {M : ℕ} (p : (Fin M → Bool) → ℝ)
    (hp : ∀ u, 0 ≤ p u ∧ p u ≤ 1) :
    let a := (∑ u : Fin M → Bool, p u) / (2 : ℝ) ^ M
    ∑ ℓ : Fin M, |walshDeg1 p ℓ| ^ 3 ≤ a ^ 2 * (1 - a) := by
  intro a
  have ha_nn : 0 ≤ a := div_nonneg (Finset.sum_nonneg fun u _ => (hp u).1) (by positivity)
  have hdeg1_le : ∀ ℓ : Fin M, |walshDeg1 p ℓ| ≤ a := by
    intro ℓ
    unfold walshDeg1
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ M)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc |∑ u : Fin M → Bool, p u * bitSign (u ℓ)|
        ≤ ∑ u : Fin M → Bool, |p u * bitSign (u ℓ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u : Fin M → Bool, p u := by
          apply Finset.sum_congr rfl; intro u _
          rw [abs_mul, abs_bitSign, mul_one, abs_of_nonneg (hp u).1]
  have hvar : ∑ ℓ : Fin M, (walshDeg1 p ℓ) ^ 2 ≤ a * (1 - a) := by
    -- By Parseval: (p̂(∅))^2 + ∑_ℓ (p̂({ℓ}))^2 ≤ ∑_S (p̂(S))^2 = E[p^2] ≤ E[p] = a
    have hsub : insert (∅ : Finset (Fin M))
        (Finset.univ.image (fun ℓ : Fin M => ({ℓ} : Finset (Fin M)))) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hparseval := walsh_parseval p
    have hEp2 : (∑ u : Fin M → Bool, (p u) ^ 2) / (2 : ℝ) ^ M ≤ a := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum; intro u _
      have h := hp u; nlinarith
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun S => (walshCoeff p S) ^ 2)
      hsub (fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_insert (by simp),
        Finset.sum_image (fun x _ y _ h => Finset.singleton_injective h)] at hle
    have hempty : walshCoeff p ∅ = a := by
      unfold walshCoeff; simp [a]
    have hsing : ∀ ℓ : Fin M, walshCoeff p {ℓ} = walshDeg1 p ℓ := by
      intro ℓ; unfold walshCoeff walshDeg1; simp
    simp_rw [hempty, hsing] at hle
    linarith
  calc ∑ ℓ : Fin M, |walshDeg1 p ℓ| ^ 3
      = ∑ ℓ : Fin M, |walshDeg1 p ℓ| * (walshDeg1 p ℓ) ^ 2 := by
        apply Finset.sum_congr rfl; intro ℓ _; rw [pow_succ', sq_abs]
    _ ≤ ∑ ℓ : Fin M, a * (walshDeg1 p ℓ) ^ 2 := by
        apply Finset.sum_le_sum; intro ℓ _
        exact mul_le_mul_of_nonneg_right (hdeg1_le ℓ) (sq_nonneg _)
    _ = a * ∑ ℓ : Fin M, (walshDeg1 p ℓ) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ a * (a * (1 - a)) := mul_le_mul_of_nonneg_left hvar ha_nn
    _ = a ^ 2 * (1 - a) := by ring

/-- **Theorem 4, Part 1 (Coordinatewise Local-Kernel Golden-Ratio Barrier)**:
    Whenever every coordinate flip rate satisfies `a_j ≤ a < a_g = (3 - √5)/4`,
    `c_1 ≥ κ(a)^3 > 0`, and for `0 < |t|` with `t^2 < κ(a)^3`, the corrupted triple
    preserves the sign of `t` with correlation magnitude `≥ (κ(a)^3 - t^2) |t| > 0`. -/
theorem thm_barrier_local_kernel (M : ℕ) (s : Fin (M + 1) → ℝ) (hs0 : s 0 = 1)
    (hs : ∀ ℓ, |s ℓ| ≤ 1) (g : Fin 3 → (Fin (M + 1) → Bool) → ℝ)
    (hg : ∀ j w, |g j w| ≤ 1) {a : ℝ} (ha0 : 0 ≤ a) (ha : a < aGolden)
    (hrate : ∀ j : Fin 3, kernelFlipRate (g j) ≤ a) :
    (kappaBarrier a) ^ 3 ≤ localKernelC1 M s g ∧ 0 < (kappaBarrier a) ^ 3 ∧
    ∀ t : ℝ, |t| ≤ 1 →
      ((kappaBarrier a) ^ 3 - t ^ 2) * |t| ≤
        (if 0 ≤ t then localKernelTripleCorr M s t g else -localKernelTripleCorr M s t g) := by
  have hkap_pos : 0 < kappaBarrier a := kappaBarrier_pos ha0 ha
  -- Bound c_1 ≥ ∏ x_j - ∏ y_j
  set x : Fin 3 → ℝ := fun j => 1 - 2 * kernelFlipRate (g j)
  set y : Fin 3 → ℝ := fun j => (8 * (kernelFlipRate (g j)) ^ 2 * (1 - kernelFlipRate (g j))) ^ ((1 : ℝ) / 3)
  have haj_nn : ∀ j : Fin 3, 0 ≤ kernelFlipRate (g j) := by
    intro j
    rw [← kernelPBar_mean (g j)]
    exact div_nonneg (Finset.sum_nonneg fun u _ => (kernelPBar_bounds (g j) (hg j) u).1) (by positivity)
  have haj_lt : ∀ j : Fin 3, kernelFlipRate (g j) < aGolden := fun j => (hrate j).trans_lt ha
  have hxy : ∀ j : Fin 3, kappaBarrier a ≤ x j - y j := by
    intro j
    have heq : x j - y j = kappaBarrier (kernelFlipRate (g j)) := rfl
    rw [heq]
    exact kappaBarrier_anti (haj_nn j) (hrate j) (by linarith [aGolden_lt_quarter])
  have hy_nn : ∀ j : Fin 3, 0 ≤ y j := fun j => Real.rpow_nonneg
    (by
      have h1 := haj_nn j
      have h2 : 0 ≤ 1 - kernelFlipRate (g j) := by linarith [haj_lt j, aGolden_lt_quarter]
      positivity) _
  -- Hölder (3,3,3) on the second term of localKernelC1
  have hholder : 8 * |∑ ℓ : Fin M, s ℓ.succ * ∏ j : Fin 3, walshDeg1 (kernelPBar (g j)) ℓ| ≤
      y 0 * y 1 * y 2 := by
    have htri : |∑ ℓ : Fin M, s ℓ.succ * ∏ j : Fin 3, walshDeg1 (kernelPBar (g j)) ℓ| ≤
        ∑ ℓ : Fin M, |walshDeg1 (kernelPBar (g 0)) ℓ| *
          |walshDeg1 (kernelPBar (g 1)) ℓ| * |walshDeg1 (kernelPBar (g 2)) ℓ| := by
      calc |∑ ℓ : Fin M, s ℓ.succ * ∏ j : Fin 3, walshDeg1 (kernelPBar (g j)) ℓ|
          ≤ ∑ ℓ : Fin M, |s ℓ.succ * ∏ j : Fin 3, walshDeg1 (kernelPBar (g j)) ℓ| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ ℓ : Fin M, |walshDeg1 (kernelPBar (g 0)) ℓ| *
              |walshDeg1 (kernelPBar (g 1)) ℓ| * |walshDeg1 (kernelPBar (g 2)) ℓ| := by
            apply Finset.sum_le_sum; intro ℓ _
            rw [abs_mul, Fin.prod_univ_three, abs_mul, abs_mul]
            have h1 := hs ℓ.succ
            have hnn : 0 ≤ |walshDeg1 (kernelPBar (g 0)) ℓ| *
                |walshDeg1 (kernelPBar (g 1)) ℓ| * |walshDeg1 (kernelPBar (g 2)) ℓ| := by positivity
            nlinarith
    have hh := holder3_fin
      (fun ℓ => |walshDeg1 (kernelPBar (g 0)) ℓ|)
      (fun ℓ => |walshDeg1 (kernelPBar (g 1)) ℓ|)
      (fun ℓ => |walshDeg1 (kernelPBar (g 2)) ℓ|)
      (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
    have hcube : ∀ j : Fin 3,
        (∑ ℓ : Fin M, |walshDeg1 (kernelPBar (g j)) ℓ| ^ 3) ^ ((1 : ℝ) / 3) ≤
        ((kernelFlipRate (g j)) ^ 2 * (1 - kernelFlipRate (g j))) ^ ((1 : ℝ) / 3) := by
      intro j
      apply Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) 3)
      · have h := sum_deg1_cube_le (kernelPBar (g j)) (kernelPBar_bounds (g j) (hg j))
        rwa [kernelPBar_mean (g j)] at h
      · norm_num
    have hprod_le :
        (∑ ℓ : Fin M, |walshDeg1 (kernelPBar (g 0)) ℓ| ^ 3) ^ ((1 : ℝ) / 3) *
        (∑ ℓ : Fin M, |walshDeg1 (kernelPBar (g 1)) ℓ| ^ 3) ^ ((1 : ℝ) / 3) *
        (∑ ℓ : Fin M, |walshDeg1 (kernelPBar (g 2)) ℓ| ^ 3) ^ ((1 : ℝ) / 3) ≤
        ((kernelFlipRate (g 0)) ^ 2 * (1 - kernelFlipRate (g 0))) ^ ((1 : ℝ) / 3) *
        ((kernelFlipRate (g 1)) ^ 2 * (1 - kernelFlipRate (g 1))) ^ ((1 : ℝ) / 3) *
        ((kernelFlipRate (g 2)) ^ 2 * (1 - kernelFlipRate (g 2))) ^ ((1 : ℝ) / 3) := by
      have hnn_l : ∀ j : Fin 3, 0 ≤ (∑ ℓ : Fin M, |walshDeg1 (kernelPBar (g j)) ℓ| ^ 3) ^ ((1 : ℝ) / 3) :=
        fun j => Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) 3) _
      have hnn_r : ∀ j : Fin 3, 0 ≤ ((kernelFlipRate (g j)) ^ 2 * (1 - kernelFlipRate (g j))) ^ ((1 : ℝ) / 3) :=
        fun j => Real.rpow_nonneg (by
          have h1 := haj_nn j
          have h2 : 0 ≤ 1 - kernelFlipRate (g j) := by linarith [haj_lt j, aGolden_lt_quarter]
          positivity) _
      exact mul_le_mul (mul_le_mul (hcube 0) (hcube 1) (hnn_l 1) (hnn_r 0)) (hcube 2) (hnn_l 2) (mul_nonneg (hnn_r 0) (hnn_r 1))
    have h8eq : ∀ j : Fin 3,
        2 * ((kernelFlipRate (g j)) ^ 2 * (1 - kernelFlipRate (g j))) ^ ((1 : ℝ) / 3) = y j := by
      intro j
      simp only [y]
      have h8 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
        have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
        rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      have hnn : 0 ≤ (kernelFlipRate (g j)) ^ 2 * (1 - kernelFlipRate (g j)) := by
        have h1 := haj_nn j
        have h2 : 0 ≤ 1 - kernelFlipRate (g j) := by linarith [haj_lt j, aGolden_lt_quarter]
        positivity
      rw [mul_assoc, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hnn, h8]
    have h8prod : 8 * (((kernelFlipRate (g 0)) ^ 2 * (1 - kernelFlipRate (g 0))) ^ ((1 : ℝ) / 3) *
        ((kernelFlipRate (g 1)) ^ 2 * (1 - kernelFlipRate (g 1))) ^ ((1 : ℝ) / 3) *
        ((kernelFlipRate (g 2)) ^ 2 * (1 - kernelFlipRate (g 2))) ^ ((1 : ℝ) / 3)) =
        y 0 * y 1 * y 2 := by
      rw [← h8eq 0, ← h8eq 1, ← h8eq 2]; ring
    linarith
  have hc1_ge : (kappaBarrier a) ^ 3 ≤ localKernelC1 M s g := by
    have hprod_diff : (x 0 - y 0) * (x 1 - y 1) * (x 2 - y 2) ≤
        x 0 * x 1 * x 2 - y 0 * y 1 * y 2 := by
      have hd0 : 0 ≤ x 0 - y 0 := by linarith [hxy 0]
      have hd1 : 0 ≤ x 1 - y 1 := by linarith [hxy 1]
      have hd2 : 0 ≤ x 2 - y 2 := by linarith [hxy 2]
      have hy0 := hy_nn 0; have hy1 := hy_nn 1; have hy2 := hy_nn 2
      have hid : x 0 * x 1 * x 2 - y 0 * y 1 * y 2 - (x 0 - y 0) * (x 1 - y 1) * (x 2 - y 2) =
          (x 0 - y 0) * (x 1 - y 1) * y 2 + (x 0 - y 0) * y 1 * (x 2 - y 2) +
          y 0 * (x 1 - y 1) * (x 2 - y 2) + (x 0 - y 0) * y 1 * y 2 +
          y 0 * (x 1 - y 1) * y 2 + y 0 * y 1 * (x 2 - y 2) := by ring
      have hnn : 0 ≤ (x 0 - y 0) * (x 1 - y 1) * y 2 + (x 0 - y 0) * y 1 * (x 2 - y 2) +
          y 0 * (x 1 - y 1) * (x 2 - y 2) + (x 0 - y 0) * y 1 * y 2 +
          y 0 * (x 1 - y 1) * y 2 + y 0 * y 1 * (x 2 - y 2) := by positivity
      linarith
    have hkap_cube : (kappaBarrier a) ^ 3 ≤ (x 0 - y 0) * (x 1 - y 1) * (x 2 - y 2) := by
      have h0 := hxy 0; have h1 := hxy 1; have h2 := hxy 2
      have h01 : kappaBarrier a * kappaBarrier a ≤ (x 0 - y 0) * (x 1 - y 1) :=
        mul_le_mul h0 h1 hkap_pos.le (by linarith)
      have h012 : kappaBarrier a * kappaBarrier a * kappaBarrier a ≤
          (x 0 - y 0) * (x 1 - y 1) * (x 2 - y 2) :=
        mul_le_mul h01 h2 hkap_pos.le (by nlinarith)
      linarith [show (kappaBarrier a) ^ 3 = kappaBarrier a * kappaBarrier a * kappaBarrier a by ring]
    have hc1_lo : x 0 * x 1 * x 2 - y 0 * y 1 * y 2 ≤ localKernelC1 M s g := by
      unfold localKernelC1
      rw [Fin.prod_univ_three]
      have hle := le_abs_self (∑ ℓ : Fin M, s ℓ.succ * ∏ j : Fin 3, walshDeg1 (kernelPBar (g j)) ℓ)
      simp only [x]; linarith
    linarith
  refine ⟨hc1_ge, pow_pos hkap_pos 3, ?_⟩
  intro t ht
  have hrem := lem_odd_fourier_remainder M s hs0 hs t ht g hg
  have habs := abs_sub_le_iff.mp hrem
  split_ifs with ht0
  · rw [abs_of_nonneg ht0] at habs ⊢
    have : localKernelC1 M s g * t ≥ (kappaBarrier a) ^ 3 * t := by nlinarith
    nlinarith
  · push_neg at ht0
    rw [abs_of_neg ht0] at habs ⊢
    have : localKernelC1 M s g * (-t) ≥ (kappaBarrier a) ^ 3 * (-t) := by nlinarith
    nlinarith

/-- **Theorem 4, Part 2 (Algebraic Coincidence with Pairwise-Independent Fréchet Barrier)**:
    The governing polynomial `(1 - 2α)^3 - 8α^2(1 - α) = 1 - 6α + 4α^2` is identical to the
    Fréchet lower bound `1 - 6α + 12α^2 - 8T ≥ 1 - 6α + 4α^2` for any `T ≤ α^2`. -/
theorem thm_barrier_frechet_coincidence (α T : ℝ) (hT : T ≤ α ^ 2) :
    (1 - 2 * α) ^ 3 - 8 * α ^ 2 * (1 - α) = 1 - 6 * α + 4 * α ^ 2 ∧
    1 - 6 * α + 4 * α ^ 2 ≤ 1 - 6 * α + 12 * α ^ 2 - 8 * T := by
  constructor
  · ring
  · linarith

/-! ### Proposition 3: First-Order Achievability Below `1/4` -/

/-- Optimal cubic degree-1 Fourier sum `Ψ_r(a) = sup { ∑_ℓ |p̂({ℓ})|^3 : p ∈ [0,1]^{2^r}, E[p] = a }`. -/
noncomputable def psiFirstOrder (r : ℕ) (a : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ p : (Fin r → Bool) → ℝ,
    (∀ u, 0 ≤ p u ∧ p u ≤ 1) ∧
    (∑ u : Fin r → Bool, p u) / (2 : ℝ) ^ r = a ∧
    v = ∑ ℓ : Fin r, |walshDeg1 p ℓ| ^ 3 }

lemma psiFirstOrder_bddAbove (r : ℕ) (a : ℝ) :
    BddAbove { v : ℝ | ∃ p : (Fin r → Bool) → ℝ,
      (∀ u, 0 ≤ p u ∧ p u ≤ 1) ∧
      (∑ u : Fin r → Bool, p u) / (2 : ℝ) ^ r = a ∧
      v = ∑ ℓ : Fin r, |walshDeg1 p ℓ| ^ 3 } := by
  refine ⟨r, ?_⟩
  rintro v ⟨p, hp, _, rfl⟩
  calc ∑ ℓ : Fin r, |walshDeg1 p ℓ| ^ 3
      ≤ ∑ _ℓ : Fin r, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro ℓ _
        have h1 : |walshDeg1 p ℓ| ≤ 1 := by
          unfold walshDeg1
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ r), div_le_one (by positivity)]
          calc |∑ u : Fin r → Bool, p u * bitSign (u ℓ)|
              ≤ ∑ u : Fin r → Bool, |p u * bitSign (u ℓ)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _u : Fin r → Bool, (1 : ℝ) := by
                apply Finset.sum_le_sum; intro u _
                rw [abs_mul, abs_bitSign, mul_one, abs_of_nonneg (hp u).1]; exact (hp u).2
            _ = (2 : ℝ) ^ r := by simp [Fintype.card_fun]
        exact pow_le_one₀ (abs_nonneg _) h1
    _ = r := by simp

lemma psiFirstOrder_nonempty (r : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    { v : ℝ | ∃ p : (Fin r → Bool) → ℝ,
      (∀ u, 0 ≤ p u ∧ p u ≤ 1) ∧
      (∑ u : Fin r → Bool, p u) / (2 : ℝ) ^ r = a ∧
      v = ∑ ℓ : Fin r, |walshDeg1 p ℓ| ^ 3 }.Nonempty := by
  refine ⟨_, fun _ => a, fun _ => ⟨ha0, ha1⟩, ?_, rfl⟩
  simp [Fintype.card_fun]

/-- **Proposition 3 (Monotonicity of `Ψ_r` on `(0, 1/2]`)**:
    Via the reflection `p*(u) = 1 - p(-u)`, `Ψ_r` is non-decreasing on `[0, 1/2]`,
    so `a ↦ 8 Ψ_r(a) - (1 - 2a)^3` is strictly increasing on `[0, 1/2]`. -/
theorem prop_first_order_mono (r : ℕ) {a a' : ℝ} (ha0 : 0 ≤ a) (haa' : a < a') (ha' : a' ≤ 1 / 2) :
    psiFirstOrder r a ≤ psiFirstOrder r a' ∧
    8 * psiFirstOrder r a - (1 - 2 * a) ^ 3 < 8 * psiFirstOrder r a' - (1 - 2 * a') ^ 3 := by
  have hmono : psiFirstOrder r a ≤ psiFirstOrder r a' := by
    apply csSup_le (psiFirstOrder_nonempty r ha0 (by linarith))
    rintro v ⟨p, hp, hmean, rfl⟩
    set lam : ℝ := (a' - a) / (1 - 2 * a)
    have h1m2a : 0 < 1 - 2 * a := by linarith
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) h1m2a.le
    have hlam1 : lam ≤ 1 := (div_le_one h1m2a).mpr (by linarith)
    set pstar : (Fin r → Bool) → ℝ := fun u => 1 - p (fun j => !u j)
    set q : (Fin r → Bool) → ℝ := fun u => (1 - lam) * p u + lam * pstar u
    have hq_bds : ∀ u, 0 ≤ q u ∧ q u ≤ 1 := by
      intro u
      have h1 := hp u
      have h2 := hp (fun j => !u j)
      have hps : 0 ≤ pstar u ∧ pstar u ≤ 1 := ⟨by linarith, by linarith⟩
      constructor <;> simp only [q] <;> nlinarith
    have hq_mean : (∑ u : Fin r → Bool, q u) / (2 : ℝ) ^ r = a' := by
      have hneg_sum : ∑ u : Fin r → Bool, p (fun j => !u j) = ∑ u : Fin r → Bool, p u := by
        let e : (Fin r → Bool) ≃ (Fin r → Bool) :=
          Function.Involutive.toPerm (fun (u : Fin r → Bool) j => !u j) (fun u => by ext j; simp)
        exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      have hpstar_mean : (∑ u : Fin r → Bool, pstar u) / (2 : ℝ) ^ r = 1 - a := by
        simp only [pstar, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one,
          hneg_sum, sub_div, hmean, Nat.cast_pow, Nat.cast_ofNat,
          div_self (by positivity : (2 : ℝ) ^ r ≠ 0)]
      have hrew : (1 - lam) * a + lam * (1 - a) = a' := by
        have hne : 1 - 2 * a ≠ 0 := h1m2a.ne'
        apply mul_right_cancel₀ hne
        have h1 : (1 - lam) * a * (1 - 2 * a) = ((1 - 2 * a) - (a' - a)) * a := by
          simp only [lam, sub_mul, one_mul]; rw [mul_right_comm, div_mul_cancel₀ _ hne]; ring
        have h2 : lam * (1 - a) * (1 - 2 * a) = (a' - a) * (1 - a) := by
          simp only [lam]; rw [mul_right_comm, div_mul_cancel₀ _ hne]
        rw [add_mul, h1, h2]; ring
      have hlin : (∑ u : Fin r → Bool, q u) / (2 : ℝ) ^ r =
          (1 - lam) * ((∑ u : Fin r → Bool, p u) / (2 : ℝ) ^ r) +
          lam * ((∑ u : Fin r → Bool, pstar u) / (2 : ℝ) ^ r) := by
        simp only [q, Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
      rw [hlin, hmean, hpstar_mean, hrew]
    have hq_deg1 : ∀ ℓ : Fin r, walshDeg1 q ℓ = walshDeg1 p ℓ := by
      intro ℓ
      have hzero : ∑ u : Fin r → Bool, bitSign (u ℓ) = 0 := by
        let flip : (Fin r → Bool) → (Fin r → Bool) := fun u => Function.update u ℓ (!u ℓ)
        have hinv : ∀ u, flip (flip u) = u := by
          intro u; ext j; by_cases hj : j = ℓ
          · subst hj; simp [flip]
          · simp [flip, hj]
        have hbij := Fintype.sum_equiv (Function.Involutive.toPerm flip hinv)
          (fun u => bitSign (flip u ℓ)) (fun u => bitSign (u ℓ)) (fun _ => rfl)
        have hneg : ∀ u, bitSign (flip u ℓ) = -bitSign (u ℓ) := by
          intro u; simp only [flip, Function.update_self]; cases u ℓ <;> simp [bitSign]
        simp_rw [hneg, Finset.sum_neg_distrib] at hbij; linarith
      have hpstar_deg1 : walshDeg1 pstar ℓ = walshDeg1 p ℓ := by
        unfold walshDeg1
        simp only [pstar, sub_mul, one_mul, Finset.sum_sub_distrib, hzero, zero_sub]
        let e : (Fin r → Bool) ≃ (Fin r → Bool) :=
          Function.Involutive.toPerm (fun (u : Fin r → Bool) j => !u j) (fun u => by ext j; simp)
        have hbij : ∑ u : Fin r → Bool, p (fun j => !u j) * bitSign (u ℓ) =
            -(∑ u : Fin r → Bool, p u * bitSign (u ℓ)) := by
          rw [← Fintype.sum_equiv e (fun u => p u * bitSign (!u ℓ))
            (fun u => p (fun j => !u j) * bitSign (u ℓ)) (fun u => by
              change p u * bitSign (!u ℓ) = p (fun j => !!u j) * bitSign (!u ℓ)
              simp)]
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro u _
          cases u ℓ <;> simp [bitSign]
        rw [hbij, neg_neg]
      unfold walshDeg1
      simp only [q, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, add_div,
        mul_div_assoc]
      change (1 - lam) * walshDeg1 p ℓ + lam * walshDeg1 pstar ℓ = walshDeg1 p ℓ
      rw [hpstar_deg1]; ring
    apply le_csSup (psiFirstOrder_bddAbove r a')
    exact ⟨q, hq_bds, hq_mean, by simp_rw [hq_deg1]⟩
  refine ⟨hmono, ?_⟩
  have hcube : (1 - 2 * a') ^ 3 < (1 - 2 * a) ^ 3 := by
    have h1 : 0 ≤ 1 - 2 * a' := by linarith
    have h2 : 1 - 2 * a' < 1 - 2 * a := by linarith
    have hfac : (1 - 2 * a) ^ 3 - (1 - 2 * a') ^ 3 =
        ((1 - 2 * a) - (1 - 2 * a')) *
        ((1 - 2 * a) ^ 2 + (1 - 2 * a) * (1 - 2 * a') + (1 - 2 * a') ^ 2) := by ring
    have hpos : 0 < (1 - 2 * a) ^ 2 + (1 - 2 * a) * (1 - 2 * a') + (1 - 2 * a') ^ 2 := by
      nlinarith
    have := mul_pos (by linarith : 0 < (1 - 2 * a) - (1 - 2 * a')) hpos
    linarith
  linarith

/-- **Proposition 3, Part 1 (`r = 1` and `r = 2`)**:
    (i) For `r = 1`, `Ψ_1(a) = a^3` on `[0, 1/2]`, giving exact threshold `a_1^fo = 1/4`.
    (ii) For `r = 2`, `Ψ_2(a) = 2 a^3` on `[0, 1/4]`, giving exact threshold
         `a_2^fo = 1 / (2 (1 + 2^(1/3))) ∈ (0.221246, 0.221247)`. -/
theorem prop_first_order_r1_r2 :
    (∀ a ∈ Set.Icc (0 : ℝ) (1 / 2), psiFirstOrder 1 a = a ^ 3) ∧
    (∀ a ∈ Set.Icc (0 : ℝ) (1 / 4), psiFirstOrder 2 a = 2 * a ^ 3) ∧
    (let a2 : ℝ := 1 / (2 * (1 + (2 : ℝ) ^ ((1 : ℝ) / 3)))
     0 < a2 ∧ a2 < 1 / 4 ∧ 8 * psiFirstOrder 2 a2 = (1 - 2 * a2) ^ 3 ∧
     (221246 : ℝ) / 1000000 < a2 ∧ a2 < (221247 : ℝ) / 1000000) := by
  have hr1 : ∀ a ∈ Set.Icc (0 : ℝ) (1 / 2), psiFirstOrder 1 a = a ^ 3 := by
    intro a ⟨ha0, ha1⟩
    apply le_antisymm
    · apply csSup_le (psiFirstOrder_nonempty 1 ha0 (by linarith))
      rintro v ⟨p, hp, hmean, rfl⟩
      rw [Fin.sum_univ_one]
      have h1 : |walshDeg1 p 0| ≤ a := by
        unfold walshDeg1
        rw [← hmean, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 1)]
        gcongr
        calc |∑ u : Fin 1 → Bool, p u * bitSign (u 0)|
            ≤ ∑ u : Fin 1 → Bool, |p u * bitSign (u 0)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ u : Fin 1 → Bool, p u := by
              apply Finset.sum_congr rfl; intro u _
              rw [abs_mul, abs_bitSign, mul_one, abs_of_nonneg (hp u).1]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 3
    · apply le_csSup (psiFirstOrder_bddAbove 1 a)
      refine ⟨fun u => if u 0 then 2 * a else 0, ?_, ?_, ?_⟩
      · intro u; dsimp only; split_ifs <;> constructor <;> linarith
      · have hsum : ∑ u : Fin 1 → Bool, (if u 0 then 2 * a else 0) = 2 * a := by
          let e : Bool ≃ (Fin 1 → Bool) :=
            { toFun := fun b _ => b, invFun := fun u => u 0,
              left_inv := fun _ => rfl, right_inv := fun u => by ext i; fin_cases i; rfl }
          rw [← Equiv.sum_comp e, Fintype.sum_bool]; simp [e]
        rw [hsum]; ring
      · rw [Fin.sum_univ_one]
        unfold walshDeg1
        have hsum : ∑ u : Fin 1 → Bool, (if u 0 then 2 * a else 0) * bitSign (u 0) = -(2 * a) := by
          let e : Bool ≃ (Fin 1 → Bool) :=
            { toFun := fun b _ => b, invFun := fun u => u 0,
              left_inv := fun _ => rfl, right_inv := fun u => by ext i; fin_cases i; rfl }
          rw [← Equiv.sum_comp e, Fintype.sum_bool]; simp [e, bitSign]
        rw [hsum, pow_one, neg_div, abs_neg, mul_div_cancel_left₀ a (by norm_num), abs_of_nonneg ha0]
  have hr2 : ∀ a ∈ Set.Icc (0 : ℝ) (1 / 4), psiFirstOrder 2 a = 2 * a ^ 3 := by
    intro a ⟨ha0, ha1⟩
    apply le_antisymm
    · apply csSup_le (psiFirstOrder_nonempty 2 ha0 (by linarith))
      rintro v ⟨p, hp, hmean, rfl⟩
      rw [Fin.sum_univ_two]
      have hle : ∀ ℓ : Fin 2, |walshDeg1 p ℓ| ≤ a := by
        intro ℓ
        unfold walshDeg1
        rw [← hmean, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 2)]
        gcongr
        calc |∑ u : Fin 2 → Bool, p u * bitSign (u ℓ)|
            ≤ ∑ u : Fin 2 → Bool, |p u * bitSign (u ℓ)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ u : Fin 2 → Bool, p u := by
              apply Finset.sum_congr rfl; intro u _
              rw [abs_mul, abs_bitSign, mul_one, abs_of_nonneg (hp u).1]
      have h0 := pow_le_pow_left₀ (abs_nonneg _) (hle 0) 3
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hle 1) 3
      linarith
    · apply le_csSup (psiFirstOrder_bddAbove 2 a)
      let p : (Fin 2 → Bool) → ℝ := fun u => if u 0 && u 1 then 4 * a else 0
      refine ⟨p, ?_, ?_, ?_⟩
      · intro u; simp only [p]; split_ifs <;> constructor <;> linarith
      · let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
          { toFun := fun q => ![q.1, q.2], invFun := fun u => (u 0, u 1),
            left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun u => by ext i; fin_cases i <;> rfl }
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
        simp [e, p]; ring
      · rw [Fin.sum_univ_two]
        let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
          { toFun := fun q => ![q.1, q.2], invFun := fun u => (u 0, u 1),
            left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun u => by ext i; fin_cases i <;> rfl }
        have h0 : walshDeg1 p 0 = -a := by
          unfold walshDeg1
          rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
          simp [e, p, bitSign]; ring
        have h1 : walshDeg1 p 1 = -a := by
          unfold walshDeg1
          rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
          simp [e, p, bitSign]; ring
        rw [h0, h1, abs_neg, abs_of_nonneg ha0]; ring
  refine ⟨hr1, hr2, ?_⟩
  set cbrt2 : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  set a2 : ℝ := 1 / (2 * (1 + cbrt2))
  have hcbrt2_pos : 0 < cbrt2 := Real.rpow_pos_of_pos (by norm_num) _
  have hcbrt2_cube : cbrt2 ^ 3 = 2 := by
    simp only [cbrt2]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hcbrt2_gt1 : 1 < cbrt2 := by
    have : (1 : ℝ) ^ 3 < cbrt2 ^ 3 := by rw [hcbrt2_cube]; norm_num
    nlinarith [sq_nonneg (cbrt2 - 1)]
  have ha2_pos : 0 < a2 := by positivity
  have ha2_lt : a2 < 1 / 4 := by
    simp only [a2]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have heq : 8 * psiFirstOrder 2 a2 = (1 - 2 * a2) ^ 3 := by
    rw [hr2 a2 ⟨ha2_pos.le, ha2_lt.le⟩]
    have h1m : 1 - 2 * a2 = cbrt2 / (1 + cbrt2) := by
      simp only [a2]; field_simp [show 1 + cbrt2 ≠ 0 by linarith]; ring
    have ha2_eq : 2 * a2 = 1 / (1 + cbrt2) := by
      simp only [a2]; field_simp [show 1 + cbrt2 ≠ 0 by linarith]
    rw [h1m]
    have hne : (1 + cbrt2) ^ 3 ≠ 0 := by positivity
    calc 8 * (2 * a2 ^ 3) = 2 * (2 * a2) ^ 3 := by ring
      _ = 2 * (1 / (1 + cbrt2)) ^ 3 := by rw [ha2_eq]
      _ = (cbrt2 / (1 + cbrt2)) ^ 3 := by rw [div_pow, div_pow, one_pow, hcbrt2_cube]; ring
  -- Certify 0.221246 < a2 < 0.221247 via cube bounds on cbrt2
  have hcbrt2_lo : (125992 : ℝ) / 100000 < cbrt2 := by
    by_contra h; push Not at h
    have h1 : cbrt2 ^ 3 ≤ ((125992 : ℝ) / 100000) ^ 3 := pow_le_pow_left₀ hcbrt2_pos.le h 3
    rw [hcbrt2_cube] at h1; norm_num at h1
  have hcbrt2_hi : cbrt2 < (1259922 : ℝ) / 1000000 := by
    by_contra h; push Not at h
    have h1 : ((1259922 : ℝ) / 1000000) ^ 3 ≤ cbrt2 ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
    rw [hcbrt2_cube] at h1; norm_num at h1
  refine ⟨ha2_pos, ha2_lt, heq, ?_, ?_⟩
  · simp only [a2]
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith [hcbrt2_hi]
  · simp only [a2]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [hcbrt2_lo]

end InfoTheory.PaperProofs.Ldc3QueryBlocklengthBounds

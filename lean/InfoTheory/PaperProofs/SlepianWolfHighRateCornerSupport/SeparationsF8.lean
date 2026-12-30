import InfoTheory.PaperProofs.SlepianWolfHighRateCornerSupport.BinaryGroup
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Theorem 5: Subfield-Linearity Versus Field-Linearity Separation on an `𝔽₈`-Additive Source

Formalizes Theorem 5(a)–(b) of `paper/slepian-wolf-high-rate-corner/main.tex`:
- `P_F8`: strictly positive rational `𝔽₈`-additive source on `G8 = Fin 3 → ZMod 2` with
  `P_Z(z) = 100/404` on `S = {0, e₁, e₂, e₃}` and `1/404` outside `S`.
- `d_F8 = log₂(101/20)`, `e_F8 = log₂(202/121)`, and exact integer proof `d_F8 > 2 e_F8`.
- **Theorem 5(a):** Exact unrestricted and `𝔽₂`-linear corner `E_↗(P_F8) = E_↗^{𝔽₂-lin}(P_F8) = d_F8 / 2`.
- **Theorem 5(b):** Exact `𝔽₈`-linear corner `E_↗^{𝔽₈-lin}(P_F8) = E₁*(P_F8) = (d_F8 + 6 e_F8) / 8`,
  strictly below `d_F8 / 2` by `(3/8)(d_F8 - 2 e_F8) > 0`.
- Classical corner values `E_r = e_F8` and `E_sp = d_F8`.
-/

open scoped BigOperators Classical
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.SlepianWolfErrorExponent
open InfoTheory.Known.Certificates.SlepianWolfErrorExponent

namespace InfoTheory.PaperProofs.SlepianWolfHighRateCorner

/-- The additive group `𝔽₂³` underlying `𝔽₈`. -/
abbrev G8 := ElemAbelian 2 3

/-- The special nonzero shift `a* = (1, 1, 1) ∈ 𝔽₂³`. -/
def aStar8 : G8 := fun _ => 1

/-- The weight-`≤ 1` subset `S = {0, e₁, e₂, e₃} ⊆ 𝔽₂³`. -/
def inS8 (z : G8) : Bool :=
  decide ((z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0) ∨
          (z 0 = 1 ∧ z 1 = 0 ∧ z 2 = 0) ∨
          (z 0 = 0 ∧ z 1 = 1 ∧ z 2 = 0) ∨
          (z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 1))

/-- Explicit `𝔽₈` multiplication on `G8 = 𝔽₂[α]/(α³ + α + 1)`. -/
def f8Mul (a b : G8) : G8 := fun i =>
  match i.val with
  | 0 => a 0 * b 0 + a 1 * b 2 + a 2 * b 1
  | 1 => a 0 * b 1 + a 1 * b 0 + a 1 * b 2 + a 2 * b 1 + a 2 * b 2
  | _ => a 0 * b 2 + a 1 * b 1 + a 2 * b 0 + a 2 * b 2

/-- Multiplicative identity `1 = (1, 0, 0)` of `𝔽₈`. -/
def f8One : G8 := fun i => if i = 0 then 1 else 0

/-- Multiplicative inverse in `𝔽₈` (`a ↦ a^6` for `a ≠ 0`, `0 ↦ 0`). -/
def f8Inv (a : G8) : G8 :=
  let a2 := f8Mul a a
  let a4 := f8Mul a2 a2
  f8Mul a2 a4

lemma f8Mul_add_right (c a b : G8) : f8Mul c (a + b) = f8Mul c a + f8Mul c b := by
  funext i; fin_cases i <;> simp [f8Mul] <;> ring

lemma f8Mul_assoc (a b c : G8) : f8Mul (f8Mul a b) c = f8Mul a (f8Mul b c) := by
  decide +revert

lemma f8Mul_comm (a b : G8) : f8Mul a b = f8Mul b a := by
  decide +revert

lemma f8Mul_one (a : G8) : f8Mul a f8One = a := by
  decide +revert

lemma f8Mul_inv_cancel (a : G8) (ha : a ≠ 0) : f8Mul a (f8Inv a) = f8One := by
  revert a ha; decide

lemma f8Mul_zero_right (a : G8) : f8Mul a 0 = 0 := by
  funext i; fin_cases i <;> simp [f8Mul]

/-- Noise distribution `P_Z` on `G8`: `100/404` on `S`, `1/404` outside `S`. -/
noncomputable def P_Z_F8 : ProbDist G8 where
  pmf := fun z => if inS8 z then 100 / 404 else 1 / 404
  nonneg := fun z => by split_ifs <;> norm_num
  sum_one := by
    have hcardS : (Finset.univ.filter fun z : G8 => inS8 z = true).card = 4 := by decide
    have hcardNS : (Finset.univ.filter fun z : G8 => ¬ inS8 z = true).card = 4 := by decide
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcardS, hcardNS]
    norm_num

/-- The strictly positive `𝔽₈`-additive source `P_F8(x, y) = (1/8) P_Z(y - x)`. -/
noncomputable def P_F8 : ProbDist (G8 × G8) where
  pmf := fun xy => (1 / 8 : ℝ) * P_Z_F8.pmf (xy.2 - xy.1)
  nonneg := fun xy => mul_nonneg (by norm_num) (P_Z_F8.nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : G8, ∑ y : G8, (1 / 8 : ℝ) * P_Z_F8.pmf (y - x) = 1 / 8 := fun x => by
      rw [← Finset.mul_sum,
        Fintype.sum_equiv (Equiv.subRight x) (fun y => P_Z_F8.pmf (y - x)) P_Z_F8.pmf (fun _ => rfl),
        P_Z_F8.sum_one, mul_one]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ]
    have h8 : Fintype.card G8 = 8 := by decide
    rw [h8]; norm_num

lemma P_F8_pos (x y : G8) : 0 < P_F8.pmf (x, y) := by
  dsimp only [P_F8, P_Z_F8]; split_ifs <;> norm_num

lemma card_G8 : Fintype.card G8 = 8 := by simp [G8, Fintype.card_fun, ZMod.card]

lemma aStar8_ne_zero : (aStar8 : G8) ≠ 0 := by decide

lemma P_F8_fst_pmf (x : G8) : P_F8.fst.pmf x = 1 / 8 := by
  unfold ProbDist.fst; dsimp only [P_F8]
  rw [← Finset.mul_sum,
    Fintype.sum_equiv (Equiv.subRight x) (fun y => P_Z_F8.pmf (y - x)) P_Z_F8.pmf (fun _ => rfl),
    P_Z_F8.sum_one, mul_one]

lemma condChannelYgivenX_P_F8_trans (a y : G8) :
    (condChannelYgivenX P_F8 P_F8_pos).trans a y = P_Z_F8.pmf (y - a) := by
  dsimp only [condChannelYgivenX]; rw [P_F8_fst_pmf]; dsimp only [P_F8]; field_simp

private lemma sum_prodProb_eq_one_F8 (n : ℕ) :
    ∑ x : Fin n → G8, ∑ y : Fin n → G8, prodProb P_F8 x y = 1 := by
  rw [← Fintype.sum_prod_type']
  let e : (Fin n → G8) × (Fin n → G8) ≃ (Fin n → G8 × G8) :=
    ⟨fun xy i => (xy.1 i, xy.2 i), fun p => (fun i => (p i).1, fun i => (p i).2), fun ⟨_, _⟩ => rfl, fun _ => rfl⟩
  rw [Fintype.sum_equiv e (fun xy => prodProb P_F8 xy.1 xy.2) (fun p => ∏ i : Fin n, P_F8.pmf (p i)) (fun _ => rfl),
    (Fintype.prod_sum (fun (_ : Fin n) (ab : G8 × G8) => P_F8.pmf ab)).symm]
  simp [P_F8.sum_one]

/-- The two nonzero Bhattacharyya distances `d = log₂(101/20)` and `e = log₂(202/121)`. -/
noncomputable def d_F8 : ℝ := log2 (101 / 20)
noncomputable def e_F8 : ℝ := log2 (202 / 121)

lemma d_F8_pos : 0 < d_F8 := by
  unfold d_F8 log2; exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos one_lt_two)

lemma e_F8_pos : 0 < e_F8 := by
  unfold e_F8 log2; exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos one_lt_two)

/-- Exact integer certification of `d > 2e`: `101 · 121² = 1,478,741 > 816,080 = 20 · 202²`. -/
theorem thm5_d_gt_2e : 2 * e_F8 < d_F8 := by
  unfold d_F8 e_F8
  have h1 : (202 / 121 : ℝ) * (202 / 121 : ℝ) < 101 / 20 := by norm_num
  have hlog := log2_lt_log2 (by positivity) h1
  rw [log2_mul (by norm_num) (by norm_num)] at hlog
  linarith

/-- Exact Bhattacharyya coefficient of `P_Z_F8` at shift `a`:
    `1` if `a = 0`, `20/101` if `a = a*`, `121/202` otherwise. -/
lemma bhatt_P_F8_shift (a : G8) :
    (∑ z : G8, Real.sqrt (P_Z_F8.pmf z * P_Z_F8.pmf (z + a))) =
      if a = 0 then 1 else if a = aStar8 then 20 / 101 else 121 / 202 := by
  have hcount : ∀ a : G8,
      ((Finset.univ.filter fun z : G8 => inS8 z = true ∧ inS8 (z + a) = true).card,
       (Finset.univ.filter fun z : G8 => inS8 z = false ∧ inS8 (z + a) = false).card,
       (Finset.univ.filter fun z : G8 => inS8 z ≠ inS8 (z + a)).card) =
      if a = 0 then (4, 4, 0) else if a = aStar8 then (0, 0, 8) else (2, 2, 4) := by
    decide
  have hterm : ∀ z : G8, Real.sqrt (P_Z_F8.pmf z * P_Z_F8.pmf (z + a)) =
      (if inS8 z = true ∧ inS8 (z + a) = true then 100 / 404 else 0) +
      (if inS8 z = false ∧ inS8 (z + a) = false then 1 / 404 else 0) +
      (if inS8 z ≠ inS8 (z + a) then 10 / 404 else 0) := fun z => by
    dsimp only [P_Z_F8]
    cases h1 : inS8 z <;> cases h2 : inS8 (z + a) <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      and_self, and_false, false_and, ne_eq, not_true_eq_false, not_false_eq_true, add_zero, zero_add]
    · rw [Real.sqrt_mul_self (by norm_num)]
    · have : (1 / 404 : ℝ) * (100 / 404) = (10 / 404) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    · have : (100 / 404 : ℝ) * (1 / 404) = (10 / 404) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    · rw [Real.sqrt_mul_self (by norm_num)]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc := hcount a
  by_cases ha0 : a = 0
  · simp only [ha0, ↓reduceIte] at hc ⊢
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg (fun p => p.2.1) hc
    have h3 := congrArg (fun p => p.2.2) hc
    dsimp only at h1 h2 h3; rw [h1, h2, h3]; norm_num
  · by_cases haS : a = aStar8
    · have hne : (aStar8 : G8) ≠ 0 := by decide
      simp only [haS, hne, ↓reduceIte] at hc ⊢
      have h1 := congrArg Prod.fst hc
      have h2 := congrArg (fun p => p.2.1) hc
      have h3 := congrArg (fun p => p.2.2) hc
      dsimp only at h1 h2 h3; rw [h1, h2, h3]; norm_num
    · simp only [ha0, haS, ↓reduceIte] at hc ⊢
      have h1 := congrArg Prod.fst hc
      have h2 := congrArg (fun p => p.2.1) hc
      have h3 := congrArg (fun p => p.2.2) hc
      dsimp only at h1 h2 h3; rw [h1, h2, h3]; norm_num

lemma bhattKernelX_P_F8 (x x' : G8) :
    bhattKernelX P_F8 x x' =
      (1 / 8 : ℝ) * (if x' - x = 0 then 1 else if x' - x = aStar8 then 20 / 101 else 121 / 202) := by
  unfold bhattKernelX
  have h1 : ∀ y : G8, Real.sqrt (P_F8.pmf (x, y) * P_F8.pmf (x', y)) =
      (1 / 8 : ℝ) * Real.sqrt (P_Z_F8.pmf (y - x) * P_Z_F8.pmf (y - x + (x' - x))) := fun y => by
    dsimp only [P_F8]
    have hsub : y - x' = y - x + (x' - x) := by
      -- In characteristic 2, `y - x' = y + x' = y + x + x' + x = (y - x) + (x' - x)`!
      funext i; simp only [Pi.sub_apply, Pi.add_apply]
      generalize y i = a; generalize x i = b; generalize x' i = c
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    rw [hsub]
    have hmul : (1 / 8 : ℝ) * P_Z_F8.pmf (y - x) * ((1 / 8 : ℝ) * P_Z_F8.pmf (y - x + (x' - x))) =
        (1 / 8 : ℝ) ^ 2 * (P_Z_F8.pmf (y - x) * P_Z_F8.pmf (y - x + (x' - x))) := by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  simp_rw [h1, ← Finset.mul_sum]
  rw [Fintype.sum_equiv (Equiv.subRight x)
    (fun y => Real.sqrt (P_Z_F8.pmf (y - x) * P_Z_F8.pmf (y - x + (x' - x))))
    (fun z => Real.sqrt (P_Z_F8.pmf z * P_Z_F8.pmf (z + (x' - x)))) (fun _ => rfl),
    bhatt_P_F8_shift]

lemma bhattKernelY_P_F8 (y y' : G8) :
    bhattKernelY P_F8 y y' =
      (1 / 8 : ℝ) * (if y' - y = 0 then 1 else if y' - y = aStar8 then 20 / 101 else 121 / 202) := by
  unfold bhattKernelY bhattKernelX swapDist
  dsimp only
  have h1 : ∀ x : G8, Real.sqrt (P_F8.pmf (x, y) * P_F8.pmf (x, y')) =
      (1 / 8 : ℝ) * Real.sqrt (P_Z_F8.pmf (y - x) * P_Z_F8.pmf (y - x + (y' - y))) := fun x => by
    dsimp only [P_F8]
    have hsub : y' - x = y - x + (y' - y) := by abel
    rw [hsub]
    have hmul : (1 / 8 : ℝ) * P_Z_F8.pmf (y - x) * ((1 / 8 : ℝ) * P_Z_F8.pmf (y - x + (y' - y))) =
        (1 / 8 : ℝ) ^ 2 * (P_Z_F8.pmf (y - x) * P_Z_F8.pmf (y - x + (y' - y))) := by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  simp_rw [h1]; rw [← Finset.mul_sum]
  rw [Fintype.sum_equiv (Equiv.subLeft y)
    (fun x => Real.sqrt (P_Z_F8.pmf (y - x) * P_Z_F8.pmf (y - x + (y' - y))))
    (fun z => Real.sqrt (P_Z_F8.pmf z * P_Z_F8.pmf (z + (y' - y)))) (fun _ => rfl),
    bhatt_P_F8_shift]

lemma E1Star_P_F8 : E1Star P_F8 = (d_F8 + 6 * e_F8) / 8 := by
  unfold E1Star sourceQuadFormX sourceBhattDistX
  have h8 : Fintype.card G8 = 8 := by decide
  rw [h8]
  have hinner : ∀ x : G8, ∑ x' : G8, (1 / 8 : ℝ) * -log2 (bhattKernelX P_F8 x x') =
      3 + (d_F8 + 6 * e_F8) / 8 := fun x => by
    simp_rw [bhattKernelX_P_F8]
    rw [Fintype.sum_equiv (Equiv.subRight x)
      (fun x' : G8 => (1 / 8 : ℝ) * -log2 ((1 / 8 : ℝ) * (if x' - x = 0 then 1 else if x' - x = aStar8 then 20 / 101 else 121 / 202)))
      (fun a : G8 => (1 / 8 : ℝ) * -log2 ((1 / 8 : ℝ) * (if a = 0 then 1 else if a = aStar8 then 20 / 101 else 121 / 202))) (fun _ => rfl)]
    have hlog8 : log2 (1 / 8 : ℝ) = -3 := by
      have : (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℝ) := by norm_num
      rw [this, log2_two_rpow]
    have hlog20 : -log2 (20 / 101 : ℝ) = d_F8 := by
      unfold d_F8 log2; rw [← neg_div, ← Real.log_inv]; norm_num
    have hlog121 : -log2 (121 / 202 : ℝ) = e_F8 := by
      unfold e_F8 log2; rw [← neg_div, ← Real.log_inv]; norm_num
    have hne_aS : (aStar8 : G8) ≠ 0 := by decide
    have hpt : ∀ a : G8, (1 / 8 : ℝ) * -log2 ((1 / 8 : ℝ) * (if a = 0 then 1 else if a = aStar8 then 20 / 101 else 121 / 202)) =
        (3 / 8 : ℝ) + (if a = 0 then 0 else if a = aStar8 then d_F8 / 8 else e_F8 / 8) := fun a => by
      by_cases h0 : a = 0
      · simp only [h0, ↓reduceIte, mul_one, hlog8]; ring
      · by_cases hS : a = aStar8
        · simp only [hS, hne_aS, ↓reduceIte]
          rw [log2_mul (by norm_num) (by norm_num), hlog8]; linarith
        · simp only [h0, hS, ↓reduceIte]
          rw [log2_mul (by norm_num) (by norm_num), hlog8]; linarith
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, h8, nsmul_eq_mul]
    have hsum_d : (∑ a : G8, if a = 0 then (0 : ℝ) else if a = aStar8 then d_F8 / 8 else e_F8 / 8) =
        (d_F8 + 6 * e_F8) / 8 := by
      have hcard6 : (Finset.univ.filter fun a : G8 => ¬ a = 0 ∧ ¬ a = aStar8).card = 6 := by decide
      have hsplit : ∀ a : G8, (if a = 0 then (0 : ℝ) else if a = aStar8 then d_F8 / 8 else e_F8 / 8) =
          (if a = aStar8 then d_F8 / 8 else 0) + (if ¬ a = 0 ∧ ¬ a = aStar8 then e_F8 / 8 else 0) := fun a => by
        by_cases h0 : a = 0
        · subst h0; simp [hne_aS.symm]
        · by_cases hS : a = aStar8
          · simp [hS, hne_aS]
          · simp [h0, hS]
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard6]
      have hcard1 : (Finset.univ.filter fun a : G8 => a = aStar8).card = 1 := by rw [Finset.filter_eq']; simp
      rw [hcard1]; push_cast; ring
    rw [hsum_d]; push_cast; ring
  have hlog8 : log2 (8 : ℝ) = 3 := by
    have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
    rw [this, log2_two_rpow]
  simp only [ProbDist.uniform, h8, Nat.cast_ofNat, hlog8]
  have hsum : ∑ x : G8, ∑ x' : G8, (1 / 8 : ℝ) * ((1 / 8 : ℝ) * -log2 (bhattKernelX P_F8 x x')) =
      3 + (d_F8 + 6 * e_F8) / 8 := by
    have hstep : ∀ x : G8, ∑ x' : G8, (1 / 8 : ℝ) * ((1 / 8 : ℝ) * -log2 (bhattKernelX P_F8 x x')) =
        (1 / 8 : ℝ) * (3 + (d_F8 + 6 * e_F8) / 8) := fun x => by
      rw [← Finset.mul_sum, hinner x]
    simp_rw [hstep, Finset.sum_const, Finset.card_univ, h8, nsmul_eq_mul]; push_cast; ring
  have hrew : ∑ x : G8, ∑ x' : G8, (1 / 8 : ℝ) * (1 / 8 : ℝ) * -log2 (bhattKernelX P_F8 x x') =
      ∑ x : G8, ∑ x' : G8, (1 / 8 : ℝ) * ((1 / 8 : ℝ) * -log2 (bhattKernelX P_F8 x x')) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by ring
  rw [hrew, hsum]; ring

/-! ### `𝔽₂`-linear and `𝔽₈`-linear Slepian–Wolf Error Exponents -/

/-- A map `f : (Fin n → G8) → (Fin m → ZMod 2)` is `𝔽₂`-linear. -/
def IsF2Linear {n m : ℕ} (f : (Fin n → G8) → (Fin m → ZMod 2)) : Prop :=
  ∀ x y : Fin n → G8, f (x + y) = f x + f y

/-- A map `f : (Fin n → G8) → (Fin m → G8)` is `𝔽₈`-linear. -/
def IsF8Linear {n m : ℕ} (f : (Fin n → G8) → (Fin m → G8)) : Prop :=
  (∀ x y : Fin n → G8, f (x + y) = f x + f y) ∧
  (∀ (c : G8) (x : Fin n → G8), f (fun i => f8Mul c (x i)) = fun r => f8Mul c (f x r))

/-- Minimum Slepian–Wolf error probability over `𝔽₂`-linear encoders with `2^{m₁} ≤ M₁, 2^{m₂} ≤ M₂`. -/
noncomputable def swMinError_F2lin (P : ProbDist (G8 × G8)) (n M₁ M₂ : ℕ) : ℝ :=
  sInf {e : ℝ | ∃ (m₁ m₂ : ℕ) (f : (Fin n → G8) → (Fin m₁ → ZMod 2))
      (g : (Fin n → G8) → (Fin m₂ → ZMod 2))
      (d : (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2) → (Fin n → G8) × (Fin n → G8)),
      2 ^ m₁ ≤ M₁ ∧ 2 ^ m₂ ≤ M₂ ∧ IsF2Linear f ∧ IsF2Linear g ∧
      e = ∑ x : Fin n → G8, ∑ y : Fin n → G8,
        if d (f x, g y) ≠ (x, y) then prodProb P x y else 0}

/-- Minimum Slepian–Wolf error probability over `𝔽₈`-linear encoders with `8^{m₁} ≤ M₁, 8^{m₂} ≤ M₂`. -/
noncomputable def swMinError_F8lin (P : ProbDist (G8 × G8)) (n M₁ M₂ : ℕ) : ℝ :=
  sInf {e : ℝ | ∃ (m₁ m₂ : ℕ) (f : (Fin n → G8) → (Fin m₁ → G8))
      (g : (Fin n → G8) → (Fin m₂ → G8))
      (d : (Fin m₁ → G8) × (Fin m₂ → G8) → (Fin n → G8) × (Fin n → G8)),
      8 ^ m₁ ≤ M₁ ∧ 8 ^ m₂ ≤ M₂ ∧ IsF8Linear f ∧ IsF8Linear g ∧
      e = ∑ x : Fin n → G8, ∑ y : Fin n → G8,
        if d (f x, g y) ≠ (x, y) then prodProb P x y else 0}

/-- `𝔽₂`-linear Slepian–Wolf error exponent. -/
noncomputable def swErrorExponent_F2lin (P : ProbDist (G8 × G8)) (R₁ R₂ : ℝ) : ℝ :=
  sSup {E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    let M₁ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    let M₂ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    swMinError_F2lin P n M₁ M₂ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε))}

/-- `𝔽₈`-linear Slepian–Wolf error exponent. -/
noncomputable def swErrorExponent_F8lin (P : ProbDist (G8 × G8)) (R₁ R₂ : ℝ) : ℝ :=
  sSup {E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    let M₁ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    let M₂ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    swMinError_F8lin P n M₁ M₂ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε))}

/-- `𝔽₂`-linear high-rate corner exponent. -/
noncomputable def swCornerLimit_F2lin (P : ProbDist (G8 × G8)) : ℝ :=
  sSup {v : ℝ | ∃ R₁ R₂ : ℝ, 0 ≤ R₁ ∧ R₁ < 3 ∧ 0 ≤ R₂ ∧ R₂ < 3 ∧
    v = swErrorExponent_F2lin P R₁ R₂}

/-- `𝔽₈`-linear high-rate corner exponent. -/
noncomputable def swCornerLimit_F8lin (P : ProbDist (G8 × G8)) : ℝ :=
  sSup {v : ℝ | ∃ R₁ R₂ : ℝ, 0 ≤ R₁ ∧ R₁ < 3 ∧ 0 ≤ R₂ ∧ R₂ < 3 ∧
    v = swErrorExponent_F8lin P R₁ R₂}

/-- A map `f : (Fin n → G8) → (Fin m → ZMod 2)` is `𝔽₂`-affine. -/
def IsF2Affine {n m : ℕ} (f : (Fin n → G8) → (Fin m → ZMod 2)) : Prop :=
  ∃ (f₀ : (Fin n → G8) → (Fin m → ZMod 2)) (c : Fin m → ZMod 2),
    IsF2Linear f₀ ∧ ∀ x, f x = f₀ x + c

/-- A map `f : (Fin n → G8) → (Fin m → G8)` is `𝔽₈`-affine. -/
def IsF8Affine {n m : ℕ} (f : (Fin n → G8) → (Fin m → G8)) : Prop :=
  ∃ (f₀ : (Fin n → G8) → (Fin m → G8)) (c : Fin m → G8),
    IsF8Linear f₀ ∧ ∀ x, f x = f₀ x + c

/-- Minimum Slepian–Wolf error probability over `𝔽₂`-affine encoders with `2^{m₁} ≤ M₁, 2^{m₂} ≤ M₂`. -/
noncomputable def swMinError_F2aff (P : ProbDist (G8 × G8)) (n M₁ M₂ : ℕ) : ℝ :=
  sInf {e : ℝ | ∃ (m₁ m₂ : ℕ) (f : (Fin n → G8) → (Fin m₁ → ZMod 2))
      (g : (Fin n → G8) → (Fin m₂ → ZMod 2))
      (d : (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2) → (Fin n → G8) × (Fin n → G8)),
      2 ^ m₁ ≤ M₁ ∧ 2 ^ m₂ ≤ M₂ ∧ IsF2Affine f ∧ IsF2Affine g ∧
      e = ∑ x : Fin n → G8, ∑ y : Fin n → G8,
        if d (f x, g y) ≠ (x, y) then prodProb P x y else 0}

/-- Minimum Slepian–Wolf error probability over `𝔽₈`-affine encoders with `8^{m₁} ≤ M₁, 8^{m₂} ≤ M₂`. -/
noncomputable def swMinError_F8aff (P : ProbDist (G8 × G8)) (n M₁ M₂ : ℕ) : ℝ :=
  sInf {e : ℝ | ∃ (m₁ m₂ : ℕ) (f : (Fin n → G8) → (Fin m₁ → G8))
      (g : (Fin n → G8) → (Fin m₂ → G8))
      (d : (Fin m₁ → G8) × (Fin m₂ → G8) → (Fin n → G8) × (Fin n → G8)),
      8 ^ m₁ ≤ M₁ ∧ 8 ^ m₂ ≤ M₂ ∧ IsF8Affine f ∧ IsF8Affine g ∧
      e = ∑ x : Fin n → G8, ∑ y : Fin n → G8,
        if d (f x, g y) ≠ (x, y) then prodProb P x y else 0}

/-- `𝔽₂`-affine Slepian–Wolf error exponent. -/
noncomputable def swErrorExponent_F2aff (P : ProbDist (G8 × G8)) (R₁ R₂ : ℝ) : ℝ :=
  sSup {E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    let M₁ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    let M₂ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    swMinError_F2aff P n M₁ M₂ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε))}

/-- `𝔽₈`-affine Slepian–Wolf error exponent. -/
noncomputable def swErrorExponent_F8aff (P : ProbDist (G8 × G8)) (R₁ R₂ : ℝ) : ℝ :=
  sSup {E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    let M₁ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    let M₂ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    swMinError_F8aff P n M₁ M₂ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε))}

/-- Every `𝔽₂`-affine encoder induces the same partition as its linear part, so
    `swMinError_F2aff = swMinError_F2lin`. -/
lemma swMinError_F2aff_eq_F2lin (P : ProbDist (G8 × G8)) (n M₁ M₂ : ℕ) :
    swMinError_F2aff P n M₁ M₂ = swMinError_F2lin P n M₁ M₂ := by
  unfold swMinError_F2aff swMinError_F2lin
  congr 1; ext e; constructor
  · rintro ⟨m₁, m₂, f, g, d, hm₁, hm₂, ⟨f₀, c₁, hf₀, hf_eq⟩, ⟨g₀, c₂, hg₀, hg_eq⟩, rfl⟩
    refine ⟨m₁, m₂, f₀, g₀, fun ⟨a, b⟩ => d (a + c₁, b + c₂), hm₁, hm₂, hf₀, hg₀, ?_⟩
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      simp only [hf_eq x, hg_eq y]
  · rintro ⟨m₁, m₂, f, g, d, hm₁, hm₂, hf, hg, rfl⟩
    exact ⟨m₁, m₂, f, g, d, hm₁, hm₂, ⟨f, 0, hf, fun x => (add_zero _).symm⟩,
      ⟨g, 0, hg, fun y => (add_zero _).symm⟩, rfl⟩

/-- Every `𝔽₈`-affine encoder induces the same partition as its linear part, so
    `swMinError_F8aff = swMinError_F8lin`. -/
lemma swMinError_F8aff_eq_F8lin (P : ProbDist (G8 × G8)) (n M₁ M₂ : ℕ) :
    swMinError_F8aff P n M₁ M₂ = swMinError_F8lin P n M₁ M₂ := by
  unfold swMinError_F8aff swMinError_F8lin
  congr 1; ext e; constructor
  · rintro ⟨m₁, m₂, f, g, d, hm₁, hm₂, ⟨f₀, c₁, hf₀, hf_eq⟩, ⟨g₀, c₂, hg₀, hg_eq⟩, rfl⟩
    refine ⟨m₁, m₂, f₀, g₀, fun ⟨a, b⟩ => d (a + c₁, b + c₂), hm₁, hm₂, hf₀, hg₀, ?_⟩
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      simp only [hf_eq x, hg_eq y]
  · rintro ⟨m₁, m₂, f, g, d, hm₁, hm₂, hf, hg, rfl⟩
    exact ⟨m₁, m₂, f, g, d, hm₁, hm₂, ⟨f, 0, hf, fun x => (add_zero _).symm⟩,
      ⟨g, 0, hg, fun y => (add_zero _).symm⟩, rfl⟩

/-- `𝔽₂`-affine and `𝔽₂`-linear Slepian–Wolf error exponents coincide identically. -/
theorem swErrorExponent_F2aff_eq_F2lin (P : ProbDist (G8 × G8)) (R₁ R₂ : ℝ) :
    swErrorExponent_F2aff P R₁ R₂ = swErrorExponent_F2lin P R₁ R₂ := by
  unfold swErrorExponent_F2aff swErrorExponent_F2lin
  simp_rw [swMinError_F2aff_eq_F2lin]

/-- `𝔽₈`-affine and `𝔽₈`-linear Slepian–Wolf error exponents coincide identically. -/
theorem swErrorExponent_F8aff_eq_F8lin (P : ProbDist (G8 × G8)) (R₁ R₂ : ℝ) :
    swErrorExponent_F8aff P R₁ R₂ = swErrorExponent_F8lin P R₁ R₂ := by
  unfold swErrorExponent_F8aff swErrorExponent_F8lin
  simp_rw [swMinError_F8aff_eq_F8lin]

/-- Unrestricted error is at most `𝔽₂`-linear error, hence `E_SW^{𝔽₂-lin} ≤ E_SW`. -/
lemma swMinError_le_swMinError_F2lin (P : ProbDist (G8 × G8)) (n M₁ M₂ : ℕ)
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    swMinError P n M₁ M₂ ≤ swMinError_F2lin P n M₁ M₂ := by
  refine le_csInf ?_ ?_
  · refine ⟨∑ x : Fin n → G8, ∑ y : Fin n → G8, if (0, 0) ≠ (x, y) then prodProb P x y else 0,
      0, 0, fun _ => Fin.elim0, fun _ => Fin.elim0, fun _ => (0, 0),
      by simp; omega, by simp; omega, fun _ _ => funext fun i => Fin.elim0 i, fun _ _ => funext fun i => Fin.elim0 i, rfl⟩
  · rintro _ ⟨m₁, m₂, f, g, d, hm₁, hm₂, _, _, rfl⟩
    let e1 : (Fin m₁ → ZMod 2) ≃ Fin (2 ^ m₁) := Fintype.equivFinOfCardEq (by simp [Fintype.card_fun, ZMod.card])
    let e2 : (Fin m₂ → ZMod 2) ≃ Fin (2 ^ m₂) := Fintype.equivFinOfCardEq (by simp [Fintype.card_fun, ZMod.card])
    let f' : (Fin n → G8) → Fin M₁ := fun x => ⟨(e1 (f x)).val, lt_of_lt_of_le (e1 (f x)).isLt hm₁⟩
    let g' : (Fin n → G8) → Fin M₂ := fun y => ⟨(e2 (g y)).val, lt_of_lt_of_le (e2 (g y)).isLt hm₂⟩
    let d' : Fin M₁ × Fin M₂ → (Fin n → G8) × (Fin n → G8) := fun ⟨a, b⟩ =>
      if h : a.val < 2 ^ m₁ ∧ b.val < 2 ^ m₂ then
        d (e1.symm ⟨a.val, h.1⟩, e2.symm ⟨b.val, h.2⟩)
      else (0, 0)
    have heq : swCodeError P n M₁ M₂ f' g' d' =
        ∑ x : Fin n → G8, ∑ y : Fin n → G8, if d (f x, g y) ≠ (x, y) then prodProb P x y else 0 := by
      unfold swCodeError
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hd : d' (f' x, g' y) = d (f x, g y) := by
        dsimp only [d', f', g']; rw [dif_pos ⟨(e1 (f x)).isLt, (e2 (g y)).isLt⟩]; simp
      rw [hd]; rfl
    rw [← heq]
    unfold swMinError
    exact csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact swCodeError_nonneg P n M₁ M₂ _ _ _⟩ ⟨f', g', d', rfl⟩

/-! ### Theorem 5(a): Unrestricted Converse & `𝔽₂`-Linear Achievability -/

/-- Supporting-value upper bound on `G8`: `f_{W_F8}(lam) ≤ d_F8 / 2` for every `lam ∈ 𝒫(G8)`. -/
lemma quadForm_P_F8_le (lam : ProbDist G8) :
    channelQuadForm (condChannelYgivenX P_F8 P_F8_pos) lam ≤ d_F8 / 2 := by
  let W := condChannelYgivenX P_F8 P_F8_pos
  have hdist : ∀ x x' : G8, channelBhattDist W x x' =
      if x' - x = 0 then 0 else if x' - x = aStar8 then d_F8 else e_F8 := fun x x' => by
    unfold channelBhattDist bhattCoeff
    have hW : ∀ a y, W.trans a y = P_Z_F8.pmf (y - a) := condChannelYgivenX_P_F8_trans
    simp_rw [hW]
    have hbc : (∑ y : G8, Real.sqrt (P_Z_F8.pmf (y - x) * P_Z_F8.pmf (y - x'))) =
        if x' - x = 0 then 1 else if x' - x = aStar8 then 20 / 101 else 121 / 202 := by
      have hsub : ∀ y : G8, y - x' = y - x + (x' - x) := fun y => by
        funext i; simp only [Pi.sub_apply, Pi.add_apply]
        generalize y i = a; generalize x i = b; generalize x' i = c
        fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
      simp_rw [hsub]
      rw [Fintype.sum_equiv (Equiv.subRight x)
        (fun y => Real.sqrt (P_Z_F8.pmf (y - x) * P_Z_F8.pmf (y - x + (x' - x))))
        (fun z => Real.sqrt (P_Z_F8.pmf z * P_Z_F8.pmf (z + (x' - x)))) (fun _ => rfl)]
      exact bhatt_P_F8_shift (x' - x)
    rw [hbc]
    have hne_aS : (aStar8 : G8) ≠ 0 := by decide
    by_cases h0 : x' - x = 0
    · simp [h0, log2]
    · by_cases hS : x' - x = aStar8
      · simp only [hS, hne_aS, ↓reduceIte]; unfold d_F8 log2; rw [← neg_div, ← Real.log_inv]; norm_num
      · simp only [h0, hS, ↓reduceIte]; unfold e_F8 log2; rw [← neg_div, ← Real.log_inv]; norm_num
  -- Partition `G8` into the 4 cosets `{u, u + a*}` indexed by `u : Fin 2 × Fin 2` (with `u 2 = 0`):
  let rep : Fin 2 × Fin 2 → G8 := fun ⟨a, b⟩ i =>
    match i.val with
    | 0 => if a = 0 then 0 else 1
    | 1 => if b = 0 then 0 else 1
    | _ => 0
  let mass : Fin 2 × Fin 2 → ℝ := fun u => lam.pmf (rep u) + lam.pmf (rep u + aStar8)
  have hsum_m : ∑ u : Fin 2 × Fin 2, mass u = 1 := by
    rw [← lam.sum_one]
    let eCoset : (Fin 2 × Fin 2) × Fin 2 ≃ G8 :=
      { toFun := fun ⟨u, b⟩ => if b = 0 then rep u else rep u + aStar8
        invFun := fun g =>
          let u : Fin 2 × Fin 2 :=
            if g 2 = 0 then (if g 0 = 0 then 0 else 1, if g 1 = 0 then 0 else 1)
            else (if g 0 = 1 then 0 else 1, if g 1 = 1 then 0 else 1)
          (u, if g 2 = 0 then 0 else 1)
        left_inv := by decide
        right_inv := by decide }
    rw [← Fintype.sum_equiv eCoset (fun p : (Fin 2 × Fin 2) × Fin 2 => lam.pmf (eCoset p)) lam.pmf (fun _ => rfl)]
    rw [Fintype.sum_prod_type (f := fun p : (Fin 2 × Fin 2) × Fin 2 => lam.pmf (eCoset p))]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [mass, eCoset, Fin.sum_univ_two]
  have hm_nn : ∀ u, 0 ≤ mass u := fun u => add_nonneg (lam.nonneg _) (lam.nonneg _)
  set S_lam := ∑ u : Fin 2 × Fin 2, (mass u) ^ 2
  have hS_le1 : S_lam ≤ 1 := by
    have h1 : (∑ u : Fin 2 × Fin 2, mass u) ^ 2 = 1 := by rw [hsum_m, one_pow]
    have hle : ∑ u : Fin 2 × Fin 2, (mass u) ^ 2 ≤ (∑ u : Fin 2 × Fin 2, mass u) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun v _ => hm_nn v) (Finset.mem_univ u)) (hm_nn u)
    linarith
  -- Compute `∑_{x, x'} λ(x) λ(x') * 1{x' - x = a*} = ∑_u 2 λ(rep u) λ(rep u + a*) ≤ S_lam / 2`
  -- and `∑_{x, x'} λ(x) λ(x') * 1{x' - x ∈ {0, a*}} = S_lam`!
  have hsum_H : (∑ x : G8, ∑ x' : G8, if x' - x = 0 ∨ x' - x = aStar8 then lam.pmf x * lam.pmf x' else 0) = S_lam := by
    let eCoset : (Fin 2 × Fin 2) × Fin 2 ≃ G8 :=
      { toFun := fun ⟨u, b⟩ => if b = 0 then rep u else rep u + aStar8
        invFun := fun g =>
          let u : Fin 2 × Fin 2 :=
            if g 2 = 0 then (if g 0 = 0 then 0 else 1, if g 1 = 0 then 0 else 1)
            else (if g 0 = 1 then 0 else 1, if g 1 = 1 then 0 else 1)
          (u, if g 2 = 0 then 0 else 1)
        left_inv := by decide
        right_inv := by decide }
    have hsame : ∀ p₁ p₂ : (Fin 2 × Fin 2) × Fin 2,
        (eCoset p₂ - eCoset p₁ = 0 ∨ eCoset p₂ - eCoset p₁ = aStar8) ↔ p₁.1 = p₂.1 := by decide
    rw [← Fintype.sum_equiv eCoset
      (fun p₁ => ∑ x' : G8, if x' - eCoset p₁ = 0 ∨ x' - eCoset p₁ = aStar8 then lam.pmf (eCoset p₁) * lam.pmf x' else 0)
      (fun x => ∑ x' : G8, if x' - x = 0 ∨ x' - x = aStar8 then lam.pmf x * lam.pmf x' else 0) (fun _ => rfl)]
    have hinner_eq : ∀ p₁ : (Fin 2 × Fin 2) × Fin 2,
        (∑ x' : G8, if x' - eCoset p₁ = 0 ∨ x' - eCoset p₁ = aStar8 then lam.pmf (eCoset p₁) * lam.pmf x' else 0) =
        ∑ p₂ : (Fin 2 × Fin 2) × Fin 2, if p₁.1 = p₂.1 then lam.pmf (eCoset p₁) * lam.pmf (eCoset p₂) else 0 := fun p₁ => by
      rw [← Fintype.sum_equiv eCoset
        (fun p₂ => if eCoset p₂ - eCoset p₁ = 0 ∨ eCoset p₂ - eCoset p₁ = aStar8 then lam.pmf (eCoset p₁) * lam.pmf (eCoset p₂) else 0)
        (fun x' => if x' - eCoset p₁ = 0 ∨ x' - eCoset p₁ = aStar8 then lam.pmf (eCoset p₁) * lam.pmf x' else 0) (fun _ => rfl)]
      refine Finset.sum_congr rfl fun p₂ _ => by simp only [hsame]
    simp_rw [hinner_eq]
    rw [Fintype.sum_prod_type (f := fun p₁ : (Fin 2 × Fin 2) × Fin 2 =>
      ∑ p₂ : (Fin 2 × Fin 2) × Fin 2, if p₁.1 = p₂.1 then lam.pmf (eCoset p₁) * lam.pmf (eCoset p₂) else 0)]
    dsimp only [S_lam, mass]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hinner_b : ∀ b₁ : Fin 2, (∑ p₂ : (Fin 2 × Fin 2) × Fin 2,
        if u = p₂.1 then lam.pmf (eCoset (u, b₁)) * lam.pmf (eCoset p₂) else 0) =
        lam.pmf (eCoset (u, b₁)) * (lam.pmf (rep u) + lam.pmf (rep u + aStar8)) := fun b₁ => by
      rw [Fintype.sum_prod_type (f := fun p₂ : (Fin 2 × Fin 2) × Fin 2 =>
        if u = p₂.1 then lam.pmf (eCoset (u, b₁)) * lam.pmf (eCoset p₂) else 0)]
      rw [Finset.sum_eq_single u]
      · simp [Fin.sum_univ_two, eCoset, mul_add]
      · intro u₂ _ hne; exact Finset.sum_eq_zero fun b₂ _ => if_neg hne.symm
      · intro h'; exact absurd (Finset.mem_univ u) h'
    simp_rw [hinner_b, Fin.sum_univ_two, eCoset]; simp; ring
  have hsum_aS : (∑ x : G8, ∑ x' : G8, if x' - x = aStar8 then lam.pmf x * lam.pmf x' else 0) ≤ S_lam / 2 := by
    let eCoset : (Fin 2 × Fin 2) × Fin 2 ≃ G8 :=
      { toFun := fun ⟨u, b⟩ => if b = 0 then rep u else rep u + aStar8
        invFun := fun g =>
          let u : Fin 2 × Fin 2 :=
            if g 2 = 0 then (if g 0 = 0 then 0 else 1, if g 1 = 0 then 0 else 1)
            else (if g 0 = 1 then 0 else 1, if g 1 = 1 then 0 else 1)
          (u, if g 2 = 0 then 0 else 1)
        left_inv := by decide
        right_inv := by decide }
    have hopp : ∀ p₁ p₂ : (Fin 2 × Fin 2) × Fin 2,
        (eCoset p₂ - eCoset p₁ = aStar8) ↔ (p₁.1 = p₂.1 ∧ p₁.2 ≠ p₂.2) := by decide
    rw [← Fintype.sum_equiv eCoset
      (fun p₁ => ∑ x' : G8, if x' - eCoset p₁ = aStar8 then lam.pmf (eCoset p₁) * lam.pmf x' else 0)
      (fun x => ∑ x' : G8, if x' - x = aStar8 then lam.pmf x * lam.pmf x' else 0) (fun _ => rfl)]
    have hinner_eq : ∀ p₁ : (Fin 2 × Fin 2) × Fin 2,
        (∑ x' : G8, if x' - eCoset p₁ = aStar8 then lam.pmf (eCoset p₁) * lam.pmf x' else 0) =
        ∑ p₂ : (Fin 2 × Fin 2) × Fin 2, if p₁.1 = p₂.1 ∧ p₁.2 ≠ p₂.2 then lam.pmf (eCoset p₁) * lam.pmf (eCoset p₂) else 0 := fun p₁ => by
      rw [← Fintype.sum_equiv eCoset
        (fun p₂ => if eCoset p₂ - eCoset p₁ = aStar8 then lam.pmf (eCoset p₁) * lam.pmf (eCoset p₂) else 0)
        (fun x' => if x' - eCoset p₁ = aStar8 then lam.pmf (eCoset p₁) * lam.pmf x' else 0) (fun _ => rfl)]
      refine Finset.sum_congr rfl fun p₂ _ => by simp only [hopp]
    simp_rw [hinner_eq]
    rw [Fintype.sum_prod_type (f := fun p₁ : (Fin 2 × Fin 2) × Fin 2 =>
      ∑ p₂ : (Fin 2 × Fin 2) × Fin 2, if p₁.1 = p₂.1 ∧ p₁.2 ≠ p₂.2 then lam.pmf (eCoset p₁) * lam.pmf (eCoset p₂) else 0)]
    dsimp only [S_lam, mass]
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun u _ => ?_
    have hinner : (∑ b₁ : Fin 2, ∑ p₂ : (Fin 2 × Fin 2) × Fin 2,
        if u = p₂.1 ∧ b₁ ≠ p₂.2 then lam.pmf (eCoset (u, b₁)) * lam.pmf (eCoset p₂) else 0) =
        2 * lam.pmf (rep u) * lam.pmf (rep u + aStar8) := by
      have hstep : ∀ b₁ : Fin 2, (∑ p₂ : (Fin 2 × Fin 2) × Fin 2,
          if u = p₂.1 ∧ b₁ ≠ p₂.2 then lam.pmf (eCoset (u, b₁)) * lam.pmf (eCoset p₂) else 0) =
          lam.pmf (rep u) * lam.pmf (rep u + aStar8) := fun b₁ => by
        rw [Fintype.sum_prod_type (f := fun p₂ : (Fin 2 × Fin 2) × Fin 2 =>
          if u = p₂.1 ∧ b₁ ≠ p₂.2 then lam.pmf (eCoset (u, b₁)) * lam.pmf (eCoset p₂) else 0)]
        rw [Finset.sum_eq_single u]
        · fin_cases b₁ <;> simp [Fin.sum_univ_two, eCoset, mul_comm]
        · intro u₂ _ hne; exact Finset.sum_eq_zero fun b₂ _ => by simp [hne.symm]
        · intro h'; exact absurd (Finset.mem_univ u) h'
      simp_rw [hstep, Fin.sum_univ_two]; ring
    rw [hinner]
    nlinarith [sq_nonneg (lam.pmf (rep u) - lam.pmf (rep u + aStar8))]
  have hsum_notH : (∑ x : G8, ∑ x' : G8, if ¬ (x' - x = 0 ∨ x' - x = aStar8) then lam.pmf x * lam.pmf x' else 0) =
      1 - S_lam := by
    have htot : (∑ x : G8, ∑ x' : G8, lam.pmf x * lam.pmf x') = 1 := by
      simp_rw [← Finset.mul_sum, lam.sum_one, mul_one, lam.sum_one]
    have hsplit : ∀ x x' : G8, lam.pmf x * lam.pmf x' =
        (if x' - x = 0 ∨ x' - x = aStar8 then lam.pmf x * lam.pmf x' else 0) +
        (if ¬ (x' - x = 0 ∨ x' - x = aStar8) then lam.pmf x * lam.pmf x' else 0) := fun x x' => by
      by_cases h : x' - x = 0 ∨ x' - x = aStar8 <;> simp [h]
    have hsum_split : (∑ x : G8, ∑ x' : G8, lam.pmf x * lam.pmf x') =
        (∑ x : G8, ∑ x' : G8, if x' - x = 0 ∨ x' - x = aStar8 then lam.pmf x * lam.pmf x' else 0) +
        (∑ x : G8, ∑ x' : G8, if ¬ (x' - x = 0 ∨ x' - x = aStar8) then lam.pmf x * lam.pmf x' else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => hsplit x x'
    linarith
  -- Assemble `channelQuadForm W λ = d_F8 * P(a*) + e_F8 * P(∉ H) ≤ (d_F8/2) S_lam + e_F8 (1 - S_lam) ≤ d_F8/2`!
  unfold channelQuadForm
  have hrew : (∑ x : G8, ∑ x' : G8, lam.pmf x * lam.pmf x' * channelBhattDist W x x') =
      d_F8 * (∑ x : G8, ∑ x' : G8, if x' - x = aStar8 then lam.pmf x * lam.pmf x' else 0) +
      e_F8 * (∑ x : G8, ∑ x' : G8, if ¬ (x' - x = 0 ∨ x' - x = aStar8) then lam.pmf x * lam.pmf x' else 0) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [hdist x x']
    by_cases h0 : x' - x = 0
    · have hne : (0 : G8) ≠ aStar8 := by decide
      simp [h0, hne]
    · have hne : (aStar8 : G8) ≠ 0 := by decide
      by_cases hS : x' - x = aStar8
      · simp [hS, hne]; ring
      · simp [h0, hS]; ring
  rw [hrew, hsum_notH]
  have hd2e := thm5_d_gt_2e
  nlinarith [d_F8_pos]

/-- Zero tilted mean LLR for EVERY pair `(x, x')` on the characteristic-2 additive channel `W_F8`! -/
lemma tilted_mean_zero_P_F8 {n : ℕ} (x x' : Fin n → G8) :
    let W := condChannelYgivenX P_F8 P_F8_pos
    ∑ y : Fin n → G8, tiltedLaw W x x' y * llr W x x' y = 0 := by
  intro W
  let σ : (Fin n → G8) ≃ (Fin n → G8) := Equiv.addRight (x + x')
  have hW : ∀ a b : G8, W.trans a b = P_Z_F8.pmf (b - a) := condChannelYgivenX_P_F8_trans
  have hchar2 : ∀ a b c : ZMod 2, a + (b + c) - b = a - c := by decide
  have hchar2' : ∀ a b c : ZMod 2, a + (b + c) - c = a - b := by decide
  have hsub1 : ∀ (y : Fin n → G8) (i : Fin n), σ y i - x i = y i - x' i := fun y i => by
    funext j; exact hchar2 (y i j) (x i j) (x' i j)
  have hsub2 : ∀ (y : Fin n → G8) (i : Fin n), σ y i - x' i = y i - x i := fun y i => by
    funext j; exact hchar2' (y i j) (x i j) (x' i j)
  have hneg : (∑ y : Fin n → G8, tiltedLaw W x x' y * llr W x x' y) =
      -(∑ y : Fin n → G8, tiltedLaw W x x' y * llr W x x' y) := by
    conv_lhs => rw [← Fintype.sum_equiv σ (fun y => tiltedLaw W x x' (σ y) * llr W x x' (σ y))
      (fun y => tiltedLaw W x x' y * llr W x x' y) (fun _ => rfl)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hR : tiltedLaw W x x' (σ y) = tiltedLaw W x x' y := by
      unfold tiltedLaw
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hW, hW, hW, hW, hsub1 y i, hsub2 y i, mul_comm (P_Z_F8.pmf (y i - x' i))]
    have hL : llr W x x' (σ y) = -llr W x x' y := by
      unfold llr llrCoord
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hW, hW, hW, hW, hsub1 y i, hsub2 y i]
      have : P_Z_F8.pmf (y i - x' i) / P_Z_F8.pmf (y i - x i) =
          (P_Z_F8.pmf (y i - x i) / P_Z_F8.pmf (y i - x' i))⁻¹ := (inv_div _ _).symm
      rw [this]; unfold log2; rw [Real.log_inv, neg_div]
    rw [hR, hL]; ring
  linarith

set_option maxHeartbeats 800000 in
/-- **Theorem 5(a) (Unrestricted converse):** for every `0 ≤ R₁ < 3` and `R₂ ≥ 0`,
    `slepianWolfErrorExponent P_F8 R₁ R₂ ≤ d_F8 / 2`. -/
theorem thm5a_unrestricted_converse {R₁ R₂ : ℝ} (hR₁0 : 0 ≤ R₁) (hR₁_lt : R₁ < 3) :
    slepianWolfErrorExponent P_F8 R₁ R₂ ≤ d_F8 / 2 := by
  have h8 : (Fintype.card G8 : ℝ) = 8 := by rw [card_G8]; norm_num
  have hlog8 : log2 (Fintype.card G8 : ℝ) = 3 := by
    rw [h8]; have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
    rw [this, log2_two_rpow]
  have hR₁_lt' : R₁ < log2 (Fintype.card G8 : ℝ) := by rwa [hlog8]
  refine le_trans (slepianWolfErrorExponent_le_siErrorExponent P_F8 P_F8_pos hR₁0 hR₁_lt') ?_
  let W := condChannelYgivenX P_F8 P_F8_pos
  have hW_pos : ∀ x y : G8, 0 < W.trans x y := fun x y => by
    rw [show W.trans x y = P_Z_F8.pmf (y - x) from condChannelYgivenX_P_F8_trans x y]
    dsimp only [P_Z_F8]; split_ifs <;> norm_num
  set vW := (log2 (1 / wMin W)) ^ 2
  unfold siErrorExponent
  refine csSup_le ⟨0, fun ε hε => ⟨1, fun n _ => by
    have : siMinError P_F8 n (max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))) ≤ 1 := by
      unfold siMinError
      refine le_trans (csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact siCodeError_nonneg P_F8 _ _ _ _⟩
        ⟨fun _ => ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩, fun _ => 0, rfl⟩) ?_
      unfold siCodeError
      calc _ ≤ ∑ x : Fin n → G8, ∑ y : Fin n → G8, prodProb P_F8 x y :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by split_ifs; exact le_rfl; exact prodProb_nonneg _ _ _
        _ = 1 := sum_prodProb_eq_one_F8 n
    exact le_trans this (Real.one_le_rpow one_le_two (by nlinarith))⟩⟩ ?_
  intro E hE
  by_contra hgt; push Not at hgt
  set γ := (E - d_F8 / 2) / 4
  have hγ : 0 < γ := by dsimp [γ]; linarith
  obtain ⟨N₁, hN₁⟩ := hE γ hγ
  set gap := 3 - R₁
  have hgap_pos : 0 < gap := by dsimp [gap]; linarith
  have ht_gap : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ) * gap)) Filter.atTop (nhds 0) := by
    have hb : (2 : ℝ) ^ (-gap) < 1 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : -gap < 0)
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hb).congr fun n => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
  have ht_cheb : Filter.Tendsto (fun n : ℕ => vW / (n : ℝ) ^ ((1 : ℝ) / 3)) Filter.atTop (nhds 0) := by
    have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop h1
  have ht_tail : Filter.Tendsto (fun n : ℕ => (((n : ℝ) ^ ((2 : ℝ) / 3)) / 2 + 5) / (n : ℝ)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) * ((n : ℝ) ^ (-(1 / 3 : ℝ)))) Filter.atTop (nhds 0) := by
      have h0 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        tendsto_natCast_atTop_atTop).const_mul (1 / 2 : ℝ)
      rw [mul_zero] at h0; exact h0
    have h2 : Filter.Tendsto (fun n : ℕ => (5 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsum := h1.add h2; rw [add_zero] at hsum
    refine hsum.congr' ((Filter.eventually_ge_atTop 1).mono fun n hn => ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only
    rw [add_div]; congr 1
    have hrpow : (n : ℝ) ^ ((2 : ℝ) / 3) / (n : ℝ) = (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
      conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_sub hn_pos]; congr 1; norm_num
    rw [div_div, mul_comm (2 : ℝ) (n : ℝ), ← div_div, hrpow]; ring
  have hd_pos := d_F8_pos
  have hev1 := (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp ht_gap (min (1 / 8) (γ / (16 * (d_F8 + 1))))
    (lt_min (by norm_num) (by positivity)))).mono fun n hn => by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn; exact hn
  have hev2 := (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp ht_cheb (1 / 2) (by norm_num))).mono fun n hn => by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn; exact hn
  have hev3 := (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp ht_tail γ hγ)).mono fun n hn => by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn; exact hn
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hev1.and (hev2.and (hev3.and (Filter.eventually_ge_atTop 1))))
  set n := max N₁ N₂
  have ⟨hgap_lt, hcheb_lt, htail_lt, hn1⟩ := hN₂ n (le_max_right _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpe_le := hN₁ n (le_max_left _ _)
  set M₁ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
  have hex_code : ∃ (f : (Fin n → G8) → Fin M₁) (d : Fin M₁ × (Fin n → G8) → (Fin n → G8)),
      siCodeError P_F8 n M₁ f d ≤ 2 * (2 : ℝ) ^ (-(n : ℝ) * (E - γ)) := by
    have hlt : siMinError P_F8 n M₁ < 2 * (2 : ℝ) ^ (-(n : ℝ) * (E - γ)) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ) * (E - γ)) := by positivity
      linarith
    have hne : {e : ℝ | ∃ (f : (Fin n → G8) → Fin M₁) (d : Fin M₁ × (Fin n → G8) → (Fin n → G8)),
        e = siCodeError P_F8 n M₁ f d}.Nonempty :=
      ⟨siCodeError P_F8 n M₁ (fun _ => ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩) (fun _ => 0), _, _, rfl⟩
    obtain ⟨_, ⟨f, d, rfl⟩, hlt'⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨f, d, hlt'.le⟩
  obtain ⟨f, d, hcode_le⟩ := hex_code
  let err : (Fin n → G8) → ℝ := fun x => ∑ y : Fin n → G8, if d (f x, y) ≠ x then (W.power n).trans x y else 0
  have herr_eq : siCodeError P_F8 n M₁ f d = (∑ x : Fin n → G8, err x) / (8 : ℝ) ^ n := by
    unfold siCodeError err
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hprob : prodProb P_F8 x y = (W.power n).trans x y / (8 : ℝ) ^ n := by
      unfold prodProb DMC.power
      have hcoord : ∀ i : Fin n, P_F8.pmf (x i, y i) = (1 / 8 : ℝ) * W.trans (x i) (y i) := fun i => by
        rw [show W.trans (x i) (y i) = P_Z_F8.pmf (y i - x i) from condChannelYgivenX_P_F8_trans (x i) (y i)]
        rfl
      simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [div_pow, one_pow]; ring
    split_ifs
    · exact hprob
    · simp
  have hM1_le : (M₁ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := by
    dsimp only [M₁]; rw [Nat.cast_max, Nat.cast_one]
    exact max_le (Real.one_le_rpow one_le_two (by positivity)) (Nat.floor_le (by positivity))
  have h8n_eq : (8 : ℝ) ^ n = (2 : ℝ) ^ ((n : ℝ) * 3) := by
    have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
    rw [this, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
  have hratio_ge : (2 : ℝ) ^ ((n : ℝ) * gap) ≤ (8 : ℝ) ^ n / (M₁ : ℝ) := by
    calc (2 : ℝ) ^ ((n : ℝ) * gap) = (2 : ℝ) ^ ((n : ℝ) * 3) / (2 : ℝ) ^ ((n : ℝ) * R₁) := by
          rw [← Real.rpow_sub two_pos]; congr 1; dsimp [gap]; ring
      _ = (8 : ℝ) ^ n / (2 : ℝ) ^ ((n : ℝ) * R₁) := by rw [h8n_eq]
      _ ≤ (8 : ℝ) ^ n / (M₁ : ℝ) := div_le_div_of_nonneg_left (by positivity)
          (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))) hM1_le
  have hgap_ge8 : (8 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * gap) := by
    have hlt1 : (2 : ℝ) ^ (-(n : ℝ) * gap) < 1 / 8 := lt_of_lt_of_le hgap_lt (min_le_left _ _)
    have hinv : ((2 : ℝ) ^ ((n : ℝ) * gap))⁻¹ < (1 / 8 : ℝ) := by simpa [Real.rpow_neg two_pos.le] using hlt1
    rw [inv_lt_comm₀ (by positivity) (by norm_num)] at hinv; norm_num at hinv; linarith
  set M_min := Nat.floor ((8 : ℝ) ^ n / (2 * (M₁ : ℝ)))
  have hMmin_ge4 : 4 ≤ M_min := by
    refine Nat.le_floor ?_
    have : (8 : ℝ) ≤ (8 : ℝ) ^ n / (M₁ : ℝ) := le_trans hgap_ge8 hratio_ge
    rw [mul_comm (2 : ℝ), div_mul_eq_div_div]; linarith
  have hM1_mul : M₁ * M_min ≤ Fintype.card (Fin n → G8) / 2 := by
    have hcard : Fintype.card (Fin n → G8) = 8 ^ n := by simp [Fintype.card_fun, card_G8]
    have h1 : (M₁ : ℝ) * (M_min : ℝ) ≤ (8 : ℝ) ^ n / 2 := by
      have hfl : (M_min : ℝ) ≤ (8 : ℝ) ^ n / (2 * (M₁ : ℝ)) := Nat.floor_le (by positivity)
      calc (M₁ : ℝ) * (M_min : ℝ) ≤ (M₁ : ℝ) * ((8 : ℝ) ^ n / (2 * (M₁ : ℝ))) :=
            mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg _)
        _ = (8 : ℝ) ^ n / 2 := by
            have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
            field_simp [hM1_pos.ne']
    have h2 : M₁ * M_min * 2 ≤ 8 ^ n := by
      have : ((M₁ * M_min * 2 : ℕ) : ℝ) ≤ ((8 ^ n : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    rw [hcard]; omega
  obtain ⟨m₀, hB_card, hB_err⟩ := exists_large_good_bin Finset.univ M₁ M_min Finset.univ_nonempty (by omega) f err
    (fun x _ => Finset.sum_nonneg fun y _ => by split_ifs; exact (W.power n).nonneg _ _; exact le_rfl)
    (by
      rw [Finset.card_univ]
      have hsub : M_min - 1 ≤ M_min := Nat.sub_le _ _
      have hmul1 : 2 * M₁ * (M_min - 1) ≤ 2 * (M₁ * M_min) := by
        calc 2 * M₁ * (M_min - 1) ≤ 2 * M₁ * M_min := Nat.mul_le_mul_left _ hsub
          _ = 2 * (M₁ * M_min) := by ring
      omega)
  set B := Finset.univ.filter (fun x : Fin n → G8 => f x = m₀)
  change M_min ≤ B.card at hB_card
  have hB_ge4 : 4 ≤ B.card := le_trans hMmin_ge4 hB_card
  obtain ⟨C', hC'sub, hC'card, hC'err⟩ := exists_expurgated_subcode B err
    (fun x _ => Finset.sum_nonneg fun y _ => by split_ifs; exact (W.power n).nonneg _ _; exact le_rfl)
    (Finset.card_pos.mp (by omega))
  have hC'ge2 : 2 ≤ C'.card := by omega
  have hC'ne : C'.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x₁, hx₁, x₂, hx₂, hne12, hplotkin⟩ := exists_pair_le_plotkin C' hC'ge2 (channelBhattDist W)
    (fun a => by
      unfold channelBhattDist bhattCoeff
      have h1 : ∑ y : G8, Real.sqrt (W.trans a y * W.trans a y) = 1 := by
        simp_rw [Real.sqrt_mul_self (W.nonneg a _)]; exact W.sum_one a
      rw [h1]; simp [log2])
  have hcol_le : ∀ i : Fin n,
      (∑ a : G8, ∑ b : G8, (colDist C' hC'ne i).pmf a * (colDist C' hC'ne i).pmf b * channelBhattDist W a b) ≤ d_F8 / 2 :=
    fun i => quadForm_P_F8_le (colDist C' hC'ne i)
  have hdist_le : (∑ i : Fin n, channelBhattDist W (x₁ i) (x₂ i)) / (n : ℝ) ≤
      ((C'.card : ℝ) / ((C'.card : ℝ) - 1)) * (d_F8 / 2) := by
    have h1 : (∑ i : Fin n, channelBhattDist W (x₁ i) (x₂ i)) ≤
        ((C'.card : ℝ) / ((C'.card : ℝ) - 1)) * (∑ i : Fin n, d_F8 / 2) := by
      refine le_trans hplotkin (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hcol_le i) (by
        have : (2 : ℝ) ≤ (C'.card : ℝ) := by exact_mod_cast hC'ge2
        exact div_nonneg (by linarith) (by linarith)))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [div_le_iff₀ hn_pos]; linarith
  have hM'_large : (C'.card : ℝ) / ((C'.card : ℝ) - 1) * (d_F8 / 2) ≤ d_F8 / 2 + γ := by
    have hinv_lt : (2 : ℝ) ^ (-(n : ℝ) * gap) < γ / (16 * (d_F8 + 1)) :=
      lt_of_lt_of_le hgap_lt (min_le_right _ _)
    have hM'_ge2 : (2 : ℝ) ≤ (C'.card : ℝ) := by exact_mod_cast hC'ge2
    have hC_ge : (2 : ℝ) ^ ((n : ℝ) * gap) / 16 ≤ (C'.card : ℝ) - 1 := by
      have hnat : M_min ≤ 2 * C'.card := le_trans hB_card hC'card
      have hcast : (M_min : ℝ) ≤ 2 * (C'.card : ℝ) := by exact_mod_cast hnat
      have hfl : (8 : ℝ) ^ n / (2 * (M₁ : ℝ)) - 1 < (M_min : ℝ) := Nat.sub_one_lt_floor _
      have h3 : (2 : ℝ) ^ ((n : ℝ) * gap) / 2 ≤ (8 : ℝ) ^ n / (2 * (M₁ : ℝ)) := by
        rw [mul_comm (2 : ℝ), div_mul_eq_div_div]; linarith
      linarith
    have hM'_ge_inv : (d_F8 / 2) / ((C'.card : ℝ) - 1) ≤ γ := by
      rw [div_le_iff₀ (by linarith)]
      have hpos_g : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * gap) := by positivity
      have hmul : 1 < (2 : ℝ) ^ ((n : ℝ) * gap) * (γ / (16 * (d_F8 + 1))) := by
        have := mul_lt_mul_of_pos_left hinv_lt hpos_g
        rw [← Real.rpow_add two_pos, show (n : ℝ) * gap + -(n : ℝ) * gap = 0 by ring, Real.rpow_zero] at this
        exact this
      have hmul' : 16 * (d_F8 + 1) < (2 : ℝ) ^ ((n : ℝ) * gap) * γ := by
        have := mul_lt_mul_of_pos_right hmul (by positivity : (0 : ℝ) < 16 * (d_F8 + 1))
        field_simp [(by positivity : (0 : ℝ) < 16 * (d_F8 + 1)).ne'] at this
        linarith
      nlinarith [d_F8_pos]
    have hsplit : (C'.card : ℝ) / ((C'.card : ℝ) - 1) * (d_F8 / 2) =
        d_F8 / 2 + (d_F8 / 2) / ((C'.card : ℝ) - 1) := by
      field_simp [(by linarith : (C'.card : ℝ) - 1 ≠ 0)]; ring
    linarith
  -- Apply Lemma 3 (`lem_sym_test`) to `(x₁, x₂)`!
  have hlem3 := lem_sym_test W hW_pos hn1 x₁ x₂ (tilted_mean_zero_P_F8 x₁ x₂)
  -- `max (err x₁) (err x₂) ≥ mlPairError W x₁ x₂` since `f x₁ = f x₂ = m₀`!
  have hfx1 : f x₁ = m₀ := (Finset.mem_filter.mp (hC'sub hx₁)).2
  have hfx2 : f x₂ = m₀ := (Finset.mem_filter.mp (hC'sub hx₂)).2
  have hpair_ge : mlPairError W x₁ x₂ ≤ max (err x₁) (err x₂) := by
    have hsum : mlPairError W x₁ x₂ ≤ (1 / 2 : ℝ) * (err x₁ + err x₂) := by
      unfold mlPairError err
      rw [← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by norm_num)
      rw [hfx1, hfx2]
      by_cases h1 : d (m₀, y) = x₁
      · have h2 : d (m₀, y) ≠ x₂ := fun h2 => hne12 (h1.symm.trans h2)
        rw [if_neg (not_not.mpr h1), if_pos h2, zero_add]
        exact min_le_right _ _
      · rw [if_pos h1]
        have hnn : 0 ≤ if d (m₀, y) ≠ x₂ then (W.power n).trans x₂ y else 0 := by
          split_ifs; exact (W.power n).nonneg _ _; exact le_rfl
        have : min ((W.power n).trans x₁ y) ((W.power n).trans x₂ y) ≤ (W.power n).trans x₁ y := min_le_left _ _
        linarith
    have hmax : (1 / 2 : ℝ) * (err x₁ + err x₂) ≤ max (err x₁) (err x₂) := by
      have := le_max_left (err x₁) (err x₂); have := le_max_right (err x₁) (err x₂); linarith
    exact le_trans hsum hmax
  -- Upper bound: `max (err x₁) (err x₂) ≤ 4 * siCodeError ≤ 8 * 2^(-n * (E - γ))`!
  have hmax_le : max (err x₁) (err x₂) ≤ 8 * (2 : ℝ) ^ (-(n : ℝ) * (E - γ)) := by
    have hcard_univ : ((Finset.univ : Finset (Fin n → G8)).card : ℝ) = (8 : ℝ) ^ n := by
      simp [Finset.card_univ, Fintype.card_fun, h8]
    have havgB : (∑ x ∈ B, err x) / (B.card : ℝ) ≤ 2 * siCodeError P_F8 n M₁ f d := by
      rw [herr_eq, ← mul_div_assoc, ← hcard_univ]; exact hB_err
    have h1 : err x₁ ≤ 4 * siCodeError P_F8 n M₁ f d := le_trans (hC'err x₁ hx₁) (by linarith)
    have h2 : err x₂ ≤ 4 * siCodeError P_F8 n M₁ f d := le_trans (hC'err x₂ hx₂) (by linarith)
    exact max_le (by linarith) (by linarith)
  -- Lower bound from `lem_sym_test`: `≥ (1/4) * 2^(-n^(2/3)/2 - ∑ d_W)`
  have hprod_eq : (∏ i : Fin n, bhattCoeff W (x₁ i) (x₂ i)) =
      (2 : ℝ) ^ (-(∑ i : Fin n, channelBhattDist W (x₁ i) (x₂ i))) := by
    have hcoord : ∀ i : Fin n, bhattCoeff W (x₁ i) (x₂ i) = (2 : ℝ) ^ (-channelBhattDist W (x₁ i) (x₂ i)) := fun i => by
      unfold channelBhattDist; rw [neg_neg, two_rpow_log2 (bhattCoeff_pos W hW_pos _ _)]
    simp_rw [hcoord, ← Real.rpow_sum_of_pos two_pos, ← Finset.sum_neg_distrib]
  have hlow : (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 + 2 * γ) + 3) ≤ 8 * (2 : ℝ) ^ (-(n : ℝ) * (E - γ)) := by
    have h1 : (1 / 4 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) ^ ((2 : ℝ) / 3)) / 2 - ∑ i : Fin n, channelBhattDist W (x₁ i) (x₂ i)) ≤
        mlPairError W x₁ x₂ := by
      rw [sub_eq_add_neg, Real.rpow_add two_pos, ← hprod_eq]
      have hhalf : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * (1 - vW / (n : ℝ) ^ ((1 : ℝ) / 3)) := by linarith
      calc (1 / 4 : ℝ) * ((2 : ℝ) ^ (-((n : ℝ) ^ ((2 : ℝ) / 3)) / 2) * ∏ i : Fin n, bhattCoeff W (x₁ i) (x₂ i))
          ≤ (1 / 2 : ℝ) * (1 - vW / (n : ℝ) ^ ((1 : ℝ) / 3)) *
              ((2 : ℝ) ^ (-((n : ℝ) ^ ((2 : ℝ) / 3)) / 2) * ∏ i : Fin n, bhattCoeff W (x₁ i) (x₂ i)) :=
            mul_le_mul_of_nonneg_right hhalf
              (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (bhattCoeff_pos W hW_pos _ _).le))
        _ ≤ mlPairError W x₁ x₂ := by linarith
    have h2 : (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 + 2 * γ) + 3) ≤
        (1 / 4 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) ^ ((2 : ℝ) / 3)) / 2 - ∑ i : Fin n, channelBhattDist W (x₁ i) (x₂ i)) := by
      rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hsum_le : ∑ i : Fin n, channelBhattDist W (x₁ i) (x₂ i) ≤ (n : ℝ) * (d_F8 / 2 + γ) := by
        have := (div_le_iff₀ hn_pos).mp (le_trans hdist_le hM'_large); linarith
      have htail' : ((n : ℝ) ^ ((2 : ℝ) / 3)) / 2 + 5 < γ * (n : ℝ) := (div_lt_iff₀ hn_pos).mp htail_lt
      linarith
    exact le_trans h2 (le_trans h1 (le_trans hpair_ge hmax_le))
  -- Simplify `8 = 2^3` and take `log2` → contradiction `E - γ ≤ d_F8 / 2 + 2 γ`!
  have hrhs_eq : 8 * (2 : ℝ) ^ (-(n : ℝ) * (E - γ)) = (2 : ℝ) ^ (-(n : ℝ) * (E - γ) + 3) := by
    rw [Real.rpow_add two_pos]; norm_num; ring
  rw [hrhs_eq] at hlow
  have hexp := (Real.rpow_le_rpow_left_iff one_lt_two).mp hlow
  have : E - γ ≤ d_F8 / 2 + 2 * γ := by nlinarith
  dsimp only [γ] at this; linarith

/-- For any finite field `K`, finite-dimensional `K`-vector space `V`, and `K`-subspace `D ≤ V`,
    there exists a `K`-linear map `f : V →ₗ[K] (Fin m → K)` with `ker f = D` and
    `|K|^m * |D| = |V|`. -/
lemma exists_linear_encoder_with_ker {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
    (D : Submodule K V) :
    ∃ (m : ℕ) (f : V →ₗ[K] (Fin m → K)),
      (Fintype.card K) ^ m * Fintype.card D = Fintype.card V ∧
      ∀ x : V, f x = 0 ↔ x ∈ D := by
  let Q := V ⧸ D
  haveI : FiniteDimensional K V := ⟨⟨Finset.univ, by rw [Finset.coe_univ, Submodule.span_univ]⟩⟩
  haveI : FiniteDimensional K Q := inferInstance
  set m := Module.finrank K Q
  let e : Q ≃ₗ[K] (Fin m → K) := (Module.finBasis K Q).equivFun
  let f : V →ₗ[K] (Fin m → K) := e.toLinearMap.comp D.mkQ
  have hcardQ : Fintype.card Q = (Fintype.card K) ^ m := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_fun, Fintype.card_fin]
  have hmul : Fintype.card Q * Fintype.card D = Fintype.card V := by
    have h1 := AddSubgroup.card_mul_index D.toAddSubgroup
    have h2 : D.toAddSubgroup.index = Fintype.card Q := by
      rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]
      exact Fintype.card_congr (Equiv.refl _)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h2] at h1
    have hD : Fintype.card ↥D.toAddSubgroup = Fintype.card ↥D := Fintype.card_congr (Equiv.refl _)
    rw [hD] at h1; linarith
  refine ⟨m, f, by rw [← hcardQ]; exact hmul, fun x => ?_⟩
  dsimp only [f, LinearMap.comp_apply]
  constructor
  · intro hx
    have hq : D.mkQ x = 0 := e.injective (hx.trans (map_zero e).symm)
    exact (Submodule.Quotient.mk_eq_zero D).mp hq
  · intro hx
    have hq : D.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero D).mpr hx
    rw [hq, map_zero]

set_option maxHeartbeats 800000 in
/-- Helper: `swErrorExponent_F2lin P_F8 R₁ R₂ ≤ slepianWolfErrorExponent P_F8 R₁ R₂` for `R₁ < 3`. -/
lemma swErrorExponent_F2lin_le_unrestricted {R₁ R₂ : ℝ} (hR₁0 : 0 ≤ R₁) (hR₁lt : R₁ < 3) :
    swErrorExponent_F2lin P_F8 R₁ R₂ ≤ slepianWolfErrorExponent P_F8 R₁ R₂ := by
  have h8 : (Fintype.card G8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by rw [card_G8]; norm_num
  have hbdd_unr : BddAbove {E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      let M₁ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
      let M₂ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
      swMinError P_F8 n M₁ M₂ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε))} := by
    set pmin : ℝ := 1 / 3232
    have hpmin_pos : 0 < pmin := by positivity
    have hpmin_le : ∀ p : G8 × G8, pmin ≤ P_F8.pmf p := fun p => by
      dsimp only [pmin, P_F8, P_Z_F8]; split_ifs <;> norm_num
    refine ⟨-log2 pmin, fun E hE => ?_⟩
    by_contra hgt; push Not at hgt
    set ε := (E - (-log2 pmin)) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨N₁, hN₁⟩ := hE ε hε
    have hgap : 0 < 3 - R₁ := by linarith
    have ht_gap : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ) * (3 - R₁))) Filter.atTop (nhds 0) := by
      have hb : (2 : ℝ) ^ (-(3 - R₁)) < 1 := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : -(3 - R₁) < 0)
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hb).congr fun n => by
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp ht_gap 1 zero_lt_one
    set n := max N₁ (max N₂ 1)
    have hn_pos : 0 < n := by omega
    have h1 := hN₁ n (le_max_left _ _)
    have hgap_lt : (2 : ℝ) ^ (-(n : ℝ) * (3 - R₁)) < 1 := by
      have := hN₂ n (le_trans (le_max_left _ _) (le_max_right _ _))
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    set M₁ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    set M₂ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    have hM1_lt : M₁ < (Fintype.card G8) ^ n := by
      have hM1_le : (M₁ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := by
        dsimp only [M₁]; rw [Nat.cast_max, Nat.cast_one]
        exact max_le (Real.one_le_rpow one_le_two (by positivity)) (Nat.floor_le (by positivity))
      have h8n : ((Fintype.card G8 : ℝ) ^ n) = (2 : ℝ) ^ ((n : ℝ) * 3) := by
        rw [h8, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
      have hlt_r : (M₁ : ℝ) < (Fintype.card G8 : ℝ) ^ n := by
        rw [h8n]
        calc (M₁ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := hM1_le
          _ = (2 : ℝ) ^ (-(n : ℝ) * (3 - R₁)) * (2 : ℝ) ^ ((n : ℝ) * 3) := by
              rw [← Real.rpow_add two_pos]; congr 1; ring
          _ < 1 * (2 : ℝ) ^ ((n : ℝ) * 3) := mul_lt_mul_of_pos_right hgap_lt (by positivity)
          _ = _ := one_mul _
      exact_mod_cast hlt_r
    have hpe_ge : pmin ^ n ≤ swMinError P_F8 n M₁ M₂ := by
      unfold swMinError
      refine le_csInf ⟨swCodeError P_F8 n M₁ M₂ (fun _ => ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩)
          (fun _ => ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩) (fun _ => (0, 0)), _, _, _, rfl⟩ ?_
      rintro _ ⟨f, g, d, rfl⟩
      have hcard_lt : Fintype.card (Fin M₁) < Fintype.card (Fin n → G8) := by
        simpa [Fintype.card_fun, Fintype.card_fin] using hM1_lt
      obtain ⟨x₁, x₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
      have herr : d (f x₁, g 0) ≠ (x₁, 0) ∨ d (f x₂, g 0) ≠ (x₂, 0) := by
        by_contra h; push Not at h
        have h12 : (x₁, (0 : Fin n → G8)) = (x₂, 0) := h.1.symm.trans ((congrArg (fun m => d (m, g 0)) hfeq).trans h.2)
        exact hne (congrArg Prod.fst h12)
      obtain ⟨x₀, herr0⟩ : ∃ x₀ : Fin n → G8, d (f x₀, g 0) ≠ (x₀, 0) :=
        herr.elim (fun h => ⟨x₁, h⟩) (fun h => ⟨x₂, h⟩)
      unfold swCodeError
      have hge1 : prodProb P_F8 x₀ 0 ≤ ∑ y : Fin n → G8, if d (f x₀, g y) ≠ (x₀, y) then prodProb P_F8 x₀ y else 0 := by
        calc prodProb P_F8 x₀ 0 = if d (f x₀, g 0) ≠ (x₀, 0) then prodProb P_F8 x₀ 0 else 0 := (if_pos herr0).symm
          _ ≤ _ := Finset.single_le_sum (f := fun y => if d (f x₀, g y) ≠ (x₀, y) then prodProb P_F8 x₀ y else 0)
              (fun y _ => by split_ifs; exact prodProb_nonneg _ _ _; exact le_rfl) (Finset.mem_univ 0)
      have hge2 := le_trans hge1 (Finset.single_le_sum
        (f := fun x => ∑ y : Fin n → G8, if d (f x, g y) ≠ (x, y) then prodProb P_F8 x y else 0)
        (fun x _ => Finset.sum_nonneg fun y _ => by split_ifs; exact prodProb_nonneg _ _ _; exact le_rfl)
        (Finset.mem_univ x₀))
      have hprod_ge : pmin ^ n ≤ prodProb P_F8 x₀ 0 := by
        unfold prodProb
        calc pmin ^ n = ∏ _i : Fin n, pmin := by simp
          _ ≤ ∏ i : Fin n, P_F8.pmf (x₀ i, (0 : Fin n → G8) i) := by gcongr with i; exact hpmin_le _
      exact le_trans hprod_ge hge2
    have hle := le_trans hpe_ge h1
    have hpmin_eq : pmin ^ n = (2 : ℝ) ^ ((n : ℝ) * log2 pmin) := by
      conv_lhs => rw [← Real.rpow_natCast, ← two_rpow_log2 hpmin_pos, ← Real.rpow_mul two_pos.le, mul_comm]
    rw [hpmin_eq] at hle
    have hexp := (Real.rpow_le_rpow_left_iff one_lt_two).mp hle
    have hn_pos_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have : log2 pmin ≤ -(E - ε) := by nlinarith
    dsimp [ε] at this; linarith
  unfold swErrorExponent_F2lin slepianWolfErrorExponent
  refine csSup_le ⟨0, fun ε hε => ⟨1, fun n _ => ?_⟩⟩ fun E hE => ?_
  · have hle1 : swMinError_F2lin P_F8 n (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₁)⌋₊)
        (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₂)⌋₊) ≤ 1 := by
      unfold swMinError_F2lin
      refine le_trans (csInf_le ⟨0, by rintro _ ⟨_, _, _, _, _, _, _, _, _, rfl⟩; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact prodProb_nonneg _ _ _; exact le_rfl⟩
        ⟨0, 0, fun _ => Fin.elim0, fun _ => Fin.elim0, fun _ => (0, 0),
          by simp, by simp,
          fun _ _ => funext fun i => Fin.elim0 i, fun _ _ => funext fun i => Fin.elim0 i, rfl⟩) ?_
      rw [← sum_prodProb_eq_one_F8 n]
      exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by split_ifs; exact le_rfl; exact prodProb_nonneg _ _ _
    exact le_trans hle1 (Real.one_le_rpow one_le_two (by nlinarith))
  · refine le_csSup hbdd_unr fun ε hε => ?_
    obtain ⟨N, hN⟩ := hE ε hε
    exact ⟨N, fun n hn => le_trans (swMinError_le_swMinError_F2lin P_F8 n _ _
      (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
      (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))) (hN n hn)⟩

set_option maxHeartbeats 800000 in
/-- **Theorem 5(a) (Finite-deficit `𝔽₂`-linear achievability):**
    For all `r₁, r₂ > 0` with total deficit `s = r₁ + r₂ < 1`, pure `𝔽₂`-linear coset codes
    over `H = {0, a*}` achieve `d_F8 / 2 - s - d_F8 * √s` at rates `(3 - r₁, 3 - r₂)`. -/
theorem thm5a_F2lin_deficit {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hs : r₁ + r₂ < 1) :
    d_F8 / 2 - (r₁ + r₂) - d_F8 * Real.sqrt (r₁ + r₂) ≤
      swErrorExponent_F2lin P_F8 (3 - r₁) (3 - r₂) := by
  let H : AddSubgroup G8 :=
    { carrier := {0, aStar8}
      zero_mem' := Or.inl rfl
      add_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl)
        · exact Or.inl (add_zero 0)
        · exact Or.inr (zero_add aStar8)
        · exact Or.inr (add_zero aStar8)
        · exact Or.inl (by decide)
      neg_mem' := by
        rintro a (rfl | rfl)
        · exact Or.inl neg_zero
        · exact Or.inr (by decide) }
  have hH_card : Fintype.card H = 2 := by
    have h1 : Fintype.card H = (Finset.univ.filter (· ∈ H)).card := Fintype.card_subtype _
    have h2 : Finset.univ.filter (· ∈ H) = ({0, aStar8} : Finset G8) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      rfl
    rw [h1, h2, Finset.card_pair (by decide : (0 : G8) ≠ aStar8)]
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set s := r₁ + r₂
  have hs0 : 0 < s := by dsimp [s]; linarith
  have hs_lt1 : s < log2 (Fintype.card H : ℝ) := by
    rw [hH_card, Nat.cast_ofNat, log2_two]; exact hs
  let k₁ : ℕ → ℕ := fun n => Nat.ceil ((n : ℝ) * r₁ + 2)
  let k₂ : ℕ → ℕ := fun n => Nat.ceil ((n : ℝ) * r₂ + 2)
  have hk_bound : ∃ C : ℝ, ∀ n : ℕ, ((2 : ℝ) ^ (k₁ n + k₂ n)) ≤ C * (2 : ℝ) ^ ((n : ℝ) * s) := by
    refine ⟨64, fun n => ?_⟩
    have hlt1 : (k₁ n : ℝ) < (n : ℝ) * r₁ + 3 := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) * r₁ + 2); linarith
    have hlt2 : (k₂ n : ℝ) < (n : ℝ) * r₂ + 3 := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) * r₂ + 2); linarith
    calc (2 : ℝ) ^ (k₁ n + k₂ n) = (2 : ℝ) ^ ((k₁ n : ℝ) + (k₂ n : ℝ)) := by rw [← Real.rpow_natCast, Nat.cast_add]
      _ ≤ (2 : ℝ) ^ (((n : ℝ) * r₁ + 3) + ((n : ℝ) * r₂ + 3)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 64 * (2 : ℝ) ^ ((n : ℝ) * s) := by
          rw [show ((n : ℝ) * r₁ + 3) + ((n : ℝ) * r₂ + 3) = (6 : ℝ) + (n : ℝ) * s by dsimp [s]; ring,
            Real.rpow_add two_pos]; norm_num
  obtain ⟨N₁, hN₁⟩ := exists_good_linear_map H (by rw [hH_card]) hs0 hs_lt1 k₁ k₂ hk_bound
  set E_tgt := d_F8 / 2 - s - d_F8 * Real.sqrt s
  unfold swErrorExponent_F2lin
  refine le_csSup ⟨d_F8 / 2, fun E' hE' => ?_⟩ fun γ hγ => ?_
  · have hmem_unr : E' ∈ {E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        let M₁ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (3 - r₁))))
        let M₂ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (3 - r₂))))
        swMinError P_F8 n M₁ M₂ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε))} := fun η hη => by
      obtain ⟨N, hN⟩ := hE' η hη
      exact ⟨N, fun n hn => le_trans (swMinError_le_swMinError_F2lin P_F8 n _ _
        (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
        (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))) (hN n hn)⟩
    have hbdd_unr : BddAbove {E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        let M₁ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (3 - r₁))))
        let M₂ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (3 - r₂))))
        swMinError P_F8 n M₁ M₂ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε))} := by
      set pmin : ℝ := 1 / 3232
      have hpmin_pos : 0 < pmin := by positivity
      have hpmin_le : ∀ p : G8 × G8, pmin ≤ P_F8.pmf p := fun p => by
        dsimp only [pmin, P_F8, P_Z_F8]; split_ifs <;> norm_num
      refine ⟨-log2 pmin, fun E'' hE'' => ?_⟩
      by_contra hgt; push Not at hgt
      set η := (E'' - (-log2 pmin)) / 2
      obtain ⟨N₀, hN₀⟩ := hE'' η (by dsimp [η]; linarith)
      set n := max N₀ 1
      have h1 := hN₀ n (le_max_left _ _)
      have hM_lt : max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * (3 - r₁))⌋₊ * max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * (3 - r₂))⌋₊ <
          (Fintype.card G8) ^ n * (Fintype.card G8) ^ n := by
        have hM1_le : (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * (3 - r₁))⌋₊ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (3 - r₁)) := by
          rw [Nat.cast_max, Nat.cast_one]
          exact max_le (Real.one_le_rpow one_le_two (mul_nonneg (by positivity) (by linarith)))
            (Nat.floor_le (by positivity))
        have hM2_le : (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * (3 - r₂))⌋₊ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (3 - r₂)) := by
          rw [Nat.cast_max, Nat.cast_one]
          exact max_le (Real.one_le_rpow one_le_two (mul_nonneg (by positivity) (by linarith)))
            (Nat.floor_le (by positivity))
        have h8n : ((Fintype.card G8 : ℝ) ^ n) = (2 : ℝ) ^ ((n : ℝ) * 3) := by
          have h8 : (Fintype.card G8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by rw [card_G8]; norm_num
          rw [h8, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_comm]
        have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlt1 : (2 : ℝ) ^ ((n : ℝ) * (3 - r₁)) < (2 : ℝ) ^ ((n : ℝ) * 3) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by nlinarith)
        have hlt2 : (2 : ℝ) ^ ((n : ℝ) * (3 - r₂)) < (2 : ℝ) ^ ((n : ℝ) * 3) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by nlinarith)
        have hlt_r : (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * (3 - r₁))⌋₊ : ℝ) *
            (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * (3 - r₂))⌋₊ : ℝ) <
            ((Fintype.card G8 : ℝ) ^ n) * ((Fintype.card G8 : ℝ) ^ n) := by
          rw [h8n]
          exact mul_lt_mul'' (lt_of_le_of_lt hM1_le hlt1) (lt_of_le_of_lt hM2_le hlt2) (by positivity) (by positivity)
        exact_mod_cast hlt_r
      have hpe_ge_min := swMinError_ge_min_pmf_pow P_F8 P_F8_pos n _ _
        (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
        (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) hM_lt
      have hpe_ge : pmin ^ n ≤ swMinError P_F8 n (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * (3 - r₁))⌋₊)
          (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * (3 - r₂))⌋₊) := by
        refine le_trans ?_ hpe_ge_min
        exact pow_le_pow_left₀ hpmin_pos.le (Finset.le_inf' _ _ fun p _ => hpmin_le p) n
      have hle := le_trans hpe_ge h1
      have hpmin_eq : pmin ^ n = (2 : ℝ) ^ ((n : ℝ) * log2 pmin) := by
        conv_lhs => rw [← Real.rpow_natCast, ← two_rpow_log2 hpmin_pos, ← Real.rpow_mul two_pos.le, mul_comm]
      rw [hpmin_eq] at hle
      have hexp := (Real.rpow_le_rpow_left_iff one_lt_two).mp hle
      have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_le : log2 pmin ≤ -(E'' - η) := by nlinarith
      dsimp [η] at hlog_le; linarith
    exact le_trans (le_csSup hbdd_unr hmem_unr)
      (thm5a_unrestricted_converse (by linarith) (by linarith))
  · have ht_γ : Filter.Tendsto (fun n : ℕ => (64 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * γ)) Filter.atTop (nhds 0) := by
      have hb : (2 : ℝ) ^ (-γ) < 1 := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : -γ < 0)
      simpa [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hb).congr fun n => by
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring).const_mul 64
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp ht_γ 1 zero_lt_one
    refine ⟨max N₁ (max N₂ 2), fun n hn => ?_⟩
    obtain ⟨hn_pos, M, hM_inj, hM_freq⟩ := hN₁ n (le_trans (le_max_left _ _) hn)
    have h64_le : (64 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * γ) ≤ 1 := by
      have := hN₂ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this; exact this.le
    set M₁ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (3 - r₁))))
    set M₂ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (3 - r₂))))
    let emb1 : (Fin (k₁ n) → ZMod 2) → (Fin (k₁ n + k₂ n) → ZMod 2) := fun u₁ i =>
      if h' : i.val < k₁ n then u₁ ⟨i.val, h'⟩ else 0
    let emb2 : (Fin (k₂ n) → ZMod 2) → (Fin (k₁ n + k₂ n) → ZMod 2) := fun u₂ i =>
      if h' : k₁ n ≤ i.val then u₂ ⟨i.val - k₁ n, by omega⟩ else 0
    let map1 : (Fin (k₁ n) → ZMod 2) →ₗ[ZMod 2] (Fin n → G8) :=
      { toFun := fun u₁ j => (evalMat M (emb1 u₁) j).val
        map_add' := fun u v => by
          funext j
          have h1 : evalMat M (emb1 (u + v)) j = evalMat M (emb1 u) j + evalMat M (emb1 v) j := by
            apply Subtype.ext
            simp only [evalMat, AddSubgroup.coe_add]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [emb1]; split_ifs <;> simp [add_smul]
          exact congrArg Subtype.val h1
        map_smul' := fun c u => by
          funext j; simp only [RingHom.id_apply, Pi.smul_apply]
          have hc : c = 0 ∨ c = 1 := by rcases c with ⟨v, hv⟩; interval_cases v; exact Or.inl rfl; exact Or.inr rfl
          rcases hc with rfl | rfl <;> simp [evalMat, emb1] }
    let map2 : (Fin (k₂ n) → ZMod 2) →ₗ[ZMod 2] (Fin n → G8) :=
      { toFun := fun u₂ j => (evalMat M (emb2 u₂) j).val
        map_add' := fun u v => by
          funext j
          have h1 : evalMat M (emb2 (u + v)) j = evalMat M (emb2 u) j + evalMat M (emb2 v) j := by
            apply Subtype.ext
            simp only [evalMat, AddSubgroup.coe_add]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [emb2]; split_ifs <;> simp [add_smul]
          exact congrArg Subtype.val h1
        map_smul' := fun c u => by
          funext j; simp only [RingHom.id_apply, Pi.smul_apply]
          have hc : c = 0 ∨ c = 1 := by rcases c with ⟨v, hv⟩; interval_cases v; exact Or.inl rfl; exact Or.inr rfl
          rcases hc with rfl | rfl <;> simp [evalMat, emb2] }
    have hmap1_inj : Function.Injective map1 := fun u v heq => by
      have hemb : emb1 u = emb1 v := hM_inj (funext fun j => Subtype.ext (congrFun heq j))
      funext j; have := congrFun hemb ⟨j.val, by omega⟩; simpa [emb1, j.isLt] using this
    have hmap2_inj : Function.Injective map2 := fun u v heq => by
      have hemb : emb2 u = emb2 v := hM_inj (funext fun j => Subtype.ext (congrFun heq j))
      funext j; have := congrFun hemb ⟨k₁ n + j.val, by omega⟩; simpa [emb2, Nat.le_add_right] using this
    obtain ⟨m₁, f₁, hm₁_card, hf₁_ker⟩ := exists_linear_encoder_with_ker (LinearMap.range map1)
    obtain ⟨m₂, f₂, hm₂_card, hf₂_ker⟩ := exists_linear_encoder_with_ker (LinearMap.range map2)
    have hcard_D1 : Fintype.card (LinearMap.range map1) = 2 ^ (k₁ n) := by
      have heq := Fintype.card_congr (Equiv.ofBijective (fun w : Fin (k₁ n) → ZMod 2 => (⟨map1 w, ⟨w, rfl⟩⟩ : LinearMap.range map1))
        ⟨fun w₁ w₂ h => hmap1_inj (congrArg Subtype.val h), fun y => by rcases y.2 with ⟨w, hw⟩; exact ⟨w, Subtype.ext hw⟩⟩)
      rw [← heq, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    have hcard_D2 : Fintype.card (LinearMap.range map2) = 2 ^ (k₂ n) := by
      have heq := Fintype.card_congr (Equiv.ofBijective (fun w : Fin (k₂ n) → ZMod 2 => (⟨map2 w, ⟨w, rfl⟩⟩ : LinearMap.range map2))
        ⟨fun w₁ w₂ h => hmap2_inj (congrArg Subtype.val h), fun y => by rcases y.2 with ⟨w, hw⟩; exact ⟨w, Subtype.ext hw⟩⟩)
      rw [← heq, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    have h2m_le : ∀ (r' : ℝ) (hr'0 : 0 < r') (hr'1 : r' < 1) (k' m : ℕ),
        (n : ℝ) * r' + 2 ≤ (k' : ℝ) → 2 ^ m * 2 ^ k' = 8 ^ n →
        2 ^ m ≤ max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (3 - r')))) := fun r' hr'0 hr'1 k' m hk' hm => by
      have hreal : (2 : ℝ) ^ m * (2 : ℝ) ^ k' = (2 : ℝ) ^ ((n : ℝ) * 3) := by
        have h8n : (8 : ℝ) ^ n = (2 : ℝ) ^ ((n : ℝ) * 3) := by
          have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
          rw [this, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
        rw [← h8n]; exact_mod_cast hm
      have h2k_ge : 4 * (2 : ℝ) ^ ((n : ℝ) * r') ≤ (2 : ℝ) ^ k' := by
        calc 4 * (2 : ℝ) ^ ((n : ℝ) * r') = (2 : ℝ) ^ ((n : ℝ) * r' + 2) := by
              rw [Real.rpow_add two_pos]; norm_num; ring
          _ ≤ (2 : ℝ) ^ ((k' : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two hk'
          _ = (2 : ℝ) ^ k' := Real.rpow_natCast 2 _
      have h2m_r : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ ((n : ℝ) * (3 - r')) / 4 := by
        have h1 : (2 : ℝ) ^ m * (4 * (2 : ℝ) ^ ((n : ℝ) * r')) ≤ (2 : ℝ) ^ ((n : ℝ) * 3) := by
          rw [← hreal]; exact mul_le_mul_of_nonneg_left h2k_ge (by positivity)
        have h2 : (2 : ℝ) ^ ((n : ℝ) * 3) = (2 : ℝ) ^ ((n : ℝ) * (3 - r')) * (2 : ℝ) ^ ((n : ℝ) * r') := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
        rw [h2] at h1
        have hpos_r : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * r') := by positivity
        nlinarith
      have h2n3r_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (3 - r')) := by
        calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ ((n : ℝ) * (3 - r')) := Real.rpow_le_rpow_of_exponent_le one_le_two (by
              have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
              nlinarith)
      exact le_trans (Nat.le_floor (by push_cast; linarith)) (le_max_right _ _)
    have hV8 : Fintype.card (Fin n → G8) = 8 ^ n := by
      have h8 : Fintype.card G8 = 8 := by decide
      simp [Fintype.card_fun, h8]
    have hm₁_ok : 2 ^ m₁ ≤ M₁ := h2m_le r₁ hr₁ (by linarith) (k₁ n) m₁ (Nat.le_ceil _) (by
      rw [ZMod.card, hV8, Fintype.card_eq_nat_card] at hm₁_card
      rw [Fintype.card_eq_nat_card] at hcard_D1
      rw [← hcard_D1]; exact hm₁_card)
    have hm₂_ok : 2 ^ m₂ ≤ M₂ := h2m_le r₂ hr₂ (by linarith) (k₂ n) m₂ (Nat.le_ceil _) (by
      rw [ZMod.card, hV8, Fintype.card_eq_nat_card] at hm₂_card
      rw [Fintype.card_eq_nat_card] at hcard_D2
      rw [← hcard_D2]; exact hm₂_card)
    let e1 : (Fin m₁ → ZMod 2) ≃ Fin (2 ^ m₁) := Fintype.equivFinOfCardEq (by simp [Fintype.card_fun, ZMod.card])
    let e2 : (Fin m₂ → ZMod 2) ≃ Fin (2 ^ m₂) := Fintype.equivFinOfCardEq (by simp [Fintype.card_fun, ZMod.card])
    let f₁' : (Fin n → G8) → Fin (2 ^ m₁) := fun x => e1 (f₁ x)
    let f₂' : (Fin n → G8) → Fin (2 ^ m₂) := fun y => e2 (f₂ y)
    let dec : (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2) → (Fin n → G8) × (Fin n → G8) :=
      fun ⟨a, b⟩ => swMapDecoder P_F8 f₁' f₂' (e1 a, e2 b)
    have hinf_le : swMinError_F2lin P_F8 n M₁ M₂ ≤ swCodeError P_F8 n (2 ^ m₁) (2 ^ m₂) f₁' f₂' (swMapDecoder P_F8 f₁' f₂') := by
      unfold swMinError_F2lin
      refine csInf_le ⟨0, by rintro _ ⟨_, _, _, _, _, _, _, _, _, rfl⟩; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact prodProb_nonneg _ _ _; exact le_rfl⟩
        ⟨m₁, m₂, f₁, f₂, dec, hm₁_ok, hm₂_ok, fun x y => map_add f₁ x y, fun x y => map_add f₂ x y, rfl⟩
    have hmap := swCodeError_mapDecoder_le P_F8 f₁' f₂'
    have hbc_u : ∀ u : Fin (k₁ n + k₂ n) → ZMod 2, u ≠ 0 →
        (∏ j : Fin n, (if (evalMat M u j).val = 0 then (1 : ℝ) else if (evalMat M u j).val = aStar8 then 20 / 101 else 121 / 202)) ≤
        (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 - d_F8 * Real.sqrt s)) := by
      intro u hu
      have hwt_aS : (n : ℝ) * (1 / 2 - Real.sqrt s) ≤ (typeCount (evalMat M u) ⟨aStar8, Or.inr rfl⟩ : ℝ) := by
        have hf := hM_freq u hu ⟨aStar8, Or.inr rfl⟩
        rw [hH_card, Nat.cast_ofNat] at hf
        have hge := (abs_le.mp hf).1
        have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have := (le_div_iff₀ hn_pos_r).mp (by linarith : 1 / 2 - Real.sqrt s ≤ (typeCount (evalMat M u) ⟨aStar8, Or.inr rfl⟩ : ℝ) / (n : ℝ))
        linarith
      have hterm_eq : ∀ j : Fin n,
          (if (evalMat M u j).val = 0 then (1 : ℝ) else if (evalMat M u j).val = aStar8 then 20 / 101 else 121 / 202) =
          if evalMat M u j = ⟨aStar8, Or.inr rfl⟩ then (2 : ℝ) ^ (-d_F8) else 1 := fun j => by
        have hmem := (evalMat M u j).2
        rcases hmem with h0 | hS
        · have hne : evalMat M u j ≠ ⟨aStar8, Or.inr rfl⟩ := fun h => by
            have := congrArg Subtype.val h; rw [h0] at this; exact absurd this (by decide)
          simp [h0, hne]
        · have hS' : (evalMat M u j).val = aStar8 := by simpa using hS
          have heq : evalMat M u j = ⟨aStar8, Or.inr rfl⟩ := Subtype.ext hS'
          have hne0 : (evalMat M u j).val ≠ 0 := by rw [hS']; exact aStar8_ne_zero
          rw [if_neg hne0, if_pos hS', if_pos heq]
          unfold d_F8
          have : (20 / 101 : ℝ) = (101 / 20 : ℝ)⁻¹ := by norm_num
          rw [this, Real.rpow_neg two_pos.le, two_rpow_log2 (by norm_num)]
      simp_rw [hterm_eq, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have hcnt : (Finset.univ.filter fun j : Fin n => evalMat M u j = ⟨aStar8, Or.inr rfl⟩).card =
          typeCount (evalMat M u) ⟨aStar8, Or.inr rfl⟩ := congrArg Finset.card (by ext j; simp)
      rw [hcnt, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      nlinarith [d_F8_pos]
    have hT1_le : (∑ x : Fin n → G8, ∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f₁' x' = f₁' x),
        ∏ i : Fin n, bhattKernelX P_F8 (x i) (x' i)) ≤
        ((2 : ℝ) ^ (k₁ n) - 1) * (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 - d_F8 * Real.sqrt s)) := by
      have hinner : ∀ x : Fin n → G8,
          (∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f₁' x' = f₁' x),
            ∏ i : Fin n, bhattKernelX P_F8 (x i) (x' i)) ≤
          (1 / 8 : ℝ) ^ n * (((2 : ℝ) ^ (k₁ n) - 1) * (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 - d_F8 * Real.sqrt s))) := fun x => by
        have hbij : (∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f₁' x' = f₁' x),
            ∏ i : Fin n, bhattKernelX P_F8 (x i) (x' i)) =
            ∑ u ∈ Finset.univ.filter (fun u : Fin (k₁ n) → ZMod 2 => u ≠ 0),
              ∏ i : Fin n, bhattKernelX P_F8 (x i) (x i + map1 u i) := by
          refine Finset.sum_bij (fun x' hx' => Classical.choose ((hf₁_ker (x' - x)).mp (by
              have hfx := e1.injective (Finset.mem_filter.mp hx').2.2
              rw [map_sub, hfx, sub_self])))
            (fun x' hx' => by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => ?_⟩
              have hspec := Classical.choose_spec ((hf₁_ker (x' - x)).mp (by
                have hfx := e1.injective (Finset.mem_filter.mp hx').2.2
                rw [map_sub, hfx, sub_self]))
              rw [h0, map_zero] at hspec
              exact (Finset.mem_filter.mp hx').2.1 (sub_eq_zero.mp hspec.symm))
            (fun x₁ hx₁ x₂ hx₂ heq => by
              have hs1 := Classical.choose_spec ((hf₁_ker (x₁ - x)).mp (by
                have hfx := e1.injective (Finset.mem_filter.mp hx₁).2.2; rw [map_sub, hfx, sub_self]))
              have hs2 := Classical.choose_spec ((hf₁_ker (x₂ - x)).mp (by
                have hfx := e1.injective (Finset.mem_filter.mp hx₂).2.2; rw [map_sub, hfx, sub_self]))
              rw [heq] at hs1; exact sub_left_inj.mp (hs1.symm.trans hs2))
            (fun u hu => ⟨x + map1 u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun heq => (Finset.mem_filter.mp hu).2 (hmap1_inj (by
                rw [map_zero]; exact (add_left_cancel (heq.trans (add_zero x).symm)))),
              congrArg e1 (by rw [map_add, (hf₁_ker (map1 u)).mpr ⟨u, rfl⟩, add_zero])⟩,
              hmap1_inj ((Classical.choose_spec ((hf₁_ker (x + map1 u - x)).mp (by
                rw [add_sub_cancel_left]; exact (hf₁_ker (map1 u)).mpr ⟨u, rfl⟩))).trans (add_sub_cancel_left x _))⟩)
            (fun x' hx' => by
              have hs := Classical.choose_spec ((hf₁_ker (x' - x)).mp (by
                have hfx := e1.injective (Finset.mem_filter.mp hx').2.2; rw [map_sub, hfx, sub_self]))
              refine Finset.prod_congr rfl fun i _ => ?_
              have : x i + (x' - x) i = x' i := by simp
              rw [congrFun hs i, this])
        rw [hbij]
        have hterm : ∀ u ∈ Finset.univ.filter (fun u : Fin (k₁ n) → ZMod 2 => u ≠ 0),
            ∏ i : Fin n, bhattKernelX P_F8 (x i) (x i + map1 u i) ≤
            (1 / 8 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 - d_F8 * Real.sqrt s)) := fun u hu => by
          simp_rw [bhattKernelX_P_F8, add_sub_cancel_left, Finset.prod_mul_distrib,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hu0 : emb1 u ≠ 0 := fun h0 => (Finset.mem_filter.mp hu).2 (by
            funext j; have := congrFun h0 ⟨j.val, by omega⟩; simpa [emb1, j.isLt] using this)
          exact hbc_u (emb1 u) hu0
        calc _ ≤ ∑ _u ∈ Finset.univ.filter (fun u : Fin (k₁ n) → ZMod 2 => u ≠ 0),
                (1 / 8 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 - d_F8 * Real.sqrt s)) := Finset.sum_le_sum hterm
          _ = ((Finset.univ.filter (fun u : Fin (k₁ n) → ZMod 2 => u ≠ 0)).card : ℝ) *
                ((1 / 8 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 - d_F8 * Real.sqrt s))) := by simp
          _ = _ := by
              have hcard : (Finset.univ.filter (fun u : Fin (k₁ n) → ZMod 2 => u ≠ 0)).card = 2 ^ (k₁ n) - 1 := by
                have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (k₁ n) → ZMod 2)))
                  (p := fun u => u ≠ 0)
                have h0 : (Finset.univ.filter fun u : Fin (k₁ n) → ZMod 2 => ¬ u ≠ 0).card = 1 := by
                  simp only [not_not]; rw [Finset.filter_eq']; simp
                have htot : (Finset.univ : Finset (Fin (k₁ n) → ZMod 2)).card = 2 ^ (k₁ n) := by
                  simp [Fintype.card_fun, ZMod.card]
                omega
              rw [hcard, Nat.cast_sub (Nat.one_le_two_pow)]; push_cast; ring
      calc _ ≤ ∑ _x : Fin n → G8, (1 / 8 : ℝ) ^ n * (((2 : ℝ) ^ (k₁ n) - 1) * (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 - d_F8 * Real.sqrt s))) :=
            Finset.sum_le_sum fun x _ => hinner x
        _ = (8 : ℝ) ^ n * ((1 / 8 : ℝ) ^ n * (((2 : ℝ) ^ (k₁ n) - 1) * (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 - d_F8 * Real.sqrt s)))) := by
            simp [Finset.sum_const, hV8]
        _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
    have hT2_le : (∑ y : Fin n → G8, ∑ y' ∈ Finset.univ.filter (fun y' => y' ≠ y ∧ f₂' y' = f₂' y),
        ∏ i : Fin n, bhattKernelY P_F8 (y i) (y' i)) ≤
        ((2 : ℝ) ^ (k₂ n) - 1) * (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 - d_F8 * Real.sqrt s)) := by
      have hinner : ∀ y : Fin n → G8,
          (∑ y' ∈ Finset.univ.filter (fun y' => y' ≠ y ∧ f₂' y' = f₂' y),
            ∏ i : Fin n, bhattKernelY P_F8 (y i) (y' i)) ≤
          (1 / 8 : ℝ) ^ n * (((2 : ℝ) ^ (k₂ n) - 1) * (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 - d_F8 * Real.sqrt s))) := fun y => by
        have hbij : (∑ y' ∈ Finset.univ.filter (fun y' => y' ≠ y ∧ f₂' y' = f₂' y),
            ∏ i : Fin n, bhattKernelY P_F8 (y i) (y' i)) =
            ∑ u ∈ Finset.univ.filter (fun u : Fin (k₂ n) → ZMod 2 => u ≠ 0),
              ∏ i : Fin n, bhattKernelY P_F8 (y i) (y i + map2 u i) := by
          refine Finset.sum_bij (fun y' hy' => Classical.choose ((hf₂_ker (y' - y)).mp (by
              have hfy := e2.injective (Finset.mem_filter.mp hy').2.2
              rw [map_sub, hfy, sub_self])))
            (fun y' hy' => by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => ?_⟩
              have hspec := Classical.choose_spec ((hf₂_ker (y' - y)).mp (by
                have hfy := e2.injective (Finset.mem_filter.mp hy').2.2; rw [map_sub, hfy, sub_self]))
              rw [h0, map_zero] at hspec
              exact (Finset.mem_filter.mp hy').2.1 (sub_eq_zero.mp hspec.symm))
            (fun y₁ hy₁ y₂ hy₂ heq => by
              have hs1 := Classical.choose_spec ((hf₂_ker (y₁ - y)).mp (by
                have hfy := e2.injective (Finset.mem_filter.mp hy₁).2.2; rw [map_sub, hfy, sub_self]))
              have hs2 := Classical.choose_spec ((hf₂_ker (y₂ - y)).mp (by
                have hfy := e2.injective (Finset.mem_filter.mp hy₂).2.2; rw [map_sub, hfy, sub_self]))
              rw [heq] at hs1; exact sub_left_inj.mp (hs1.symm.trans hs2))
            (fun u hu => ⟨y + map2 u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun heq => (Finset.mem_filter.mp hu).2 (hmap2_inj (by
                rw [map_zero]; exact (add_left_cancel (heq.trans (add_zero y).symm)))),
              congrArg e2 (by rw [map_add, (hf₂_ker (map2 u)).mpr ⟨u, rfl⟩, add_zero])⟩,
              hmap2_inj ((Classical.choose_spec ((hf₂_ker (y + map2 u - y)).mp (by
                rw [add_sub_cancel_left]; exact (hf₂_ker (map2 u)).mpr ⟨u, rfl⟩))).trans (add_sub_cancel_left y _))⟩)
            (fun y' hy' => by
              have hs := Classical.choose_spec ((hf₂_ker (y' - y)).mp (by
                have hfy := e2.injective (Finset.mem_filter.mp hy').2.2; rw [map_sub, hfy, sub_self]))
              refine Finset.prod_congr rfl fun i _ => ?_
              have : y i + (y' - y) i = y' i := by simp
              rw [congrFun hs i, this])
        rw [hbij]
        have hterm : ∀ u ∈ Finset.univ.filter (fun u : Fin (k₂ n) → ZMod 2 => u ≠ 0),
            ∏ i : Fin n, bhattKernelY P_F8 (y i) (y i + map2 u i) ≤
            (1 / 8 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 - d_F8 * Real.sqrt s)) := fun u hu => by
          simp_rw [bhattKernelY_P_F8, add_sub_cancel_left, Finset.prod_mul_distrib,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hu0 : emb2 u ≠ 0 := fun h0 => (Finset.mem_filter.mp hu).2 (by
            funext j; have := congrFun h0 ⟨k₁ n + j.val, by omega⟩; simpa [emb2, Nat.le_add_right] using this)
          exact hbc_u (emb2 u) hu0
        calc _ ≤ ∑ _u ∈ Finset.univ.filter (fun u : Fin (k₂ n) → ZMod 2 => u ≠ 0),
                (1 / 8 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 - d_F8 * Real.sqrt s)) := Finset.sum_le_sum hterm
          _ = ((Finset.univ.filter (fun u : Fin (k₂ n) → ZMod 2 => u ≠ 0)).card : ℝ) *
                ((1 / 8 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 - d_F8 * Real.sqrt s))) := by simp
          _ = _ := by
              have hcard : (Finset.univ.filter (fun u : Fin (k₂ n) → ZMod 2 => u ≠ 0)).card = 2 ^ (k₂ n) - 1 := by
                have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (k₂ n) → ZMod 2)))
                  (p := fun u => u ≠ 0)
                have h0 : (Finset.univ.filter fun u : Fin (k₂ n) → ZMod 2 => ¬ u ≠ 0).card = 1 := by
                  simp only [not_not]; rw [Finset.filter_eq']; simp
                have htot : (Finset.univ : Finset (Fin (k₂ n) → ZMod 2)).card = 2 ^ (k₂ n) := by
                  simp [Fintype.card_fun, ZMod.card]
                omega
              rw [hcard, Nat.cast_sub (Nat.one_le_two_pow)]; push_cast; ring
      calc _ ≤ ∑ _y : Fin n → G8, (1 / 8 : ℝ) ^ n * (((2 : ℝ) ^ (k₂ n) - 1) * (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 - d_F8 * Real.sqrt s))) :=
            Finset.sum_le_sum fun y _ => hinner y
        _ = (8 : ℝ) ^ n * ((1 / 8 : ℝ) ^ n * (((2 : ℝ) ^ (k₂ n) - 1) * (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 - d_F8 * Real.sqrt s)))) := by
            simp [Finset.sum_const, hV8]
        _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
    have hT3_le : (∑ x : Fin n → G8, ∑ y : Fin n → G8,
        ∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f₁' x' = f₁' x),
        ∑ y' ∈ Finset.univ.filter (fun y' => y' ≠ y ∧ f₂' y' = f₂' y),
          Real.sqrt (prodProb P_F8 x y * prodProb P_F8 x' y')) ≤
        ((2 : ℝ) ^ (k₁ n) - 1) * ((2 : ℝ) ^ (k₂ n) - 1) * (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 - d_F8 * Real.sqrt s)) := by
      have hre : (∑ x : Fin n → G8, ∑ y : Fin n → G8,
          ∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f₁' x' = f₁' x),
          ∑ y' ∈ Finset.univ.filter (fun y' => y' ≠ y ∧ f₂' y' = f₂' y),
            Real.sqrt (prodProb P_F8 x y * prodProb P_F8 x' y')) =
          ∑ u₁ ∈ Finset.univ.filter (fun u : Fin (k₁ n) → ZMod 2 => u ≠ 0),
          ∑ u₂ ∈ Finset.univ.filter (fun u : Fin (k₂ n) → ZMod 2 => u ≠ 0),
          ∑ x : Fin n → G8, ∑ y : Fin n → G8,
            Real.sqrt (prodProb P_F8 x y * prodProb P_F8 (x + map1 u₁) (y + map2 u₂)) := by
        have hinner : ∀ x y : Fin n → G8,
            (∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f₁' x' = f₁' x),
             ∑ y' ∈ Finset.univ.filter (fun y' => y' ≠ y ∧ f₂' y' = f₂' y),
               Real.sqrt (prodProb P_F8 x y * prodProb P_F8 x' y')) =
            ∑ u₁ ∈ Finset.univ.filter (fun u : Fin (k₁ n) → ZMod 2 => u ≠ 0),
            ∑ u₂ ∈ Finset.univ.filter (fun u : Fin (k₂ n) → ZMod 2 => u ≠ 0),
              Real.sqrt (prodProb P_F8 x y * prodProb P_F8 (x + map1 u₁) (y + map2 u₂)) := fun x y => by
          refine Finset.sum_bij (fun x' hx' => Classical.choose ((hf₁_ker (x' - x)).mp (by
              have hfx := e1.injective (Finset.mem_filter.mp hx').2.2; rw [map_sub, hfx, sub_self])))
            (fun x' hx' => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => by
              have hs := Classical.choose_spec ((hf₁_ker (x' - x)).mp (by
                have hfx := e1.injective (Finset.mem_filter.mp hx').2.2; rw [map_sub, hfx, sub_self]))
              rw [h0, map_zero] at hs; exact (Finset.mem_filter.mp hx').2.1 (sub_eq_zero.mp hs.symm)⟩)
            (fun x₁ hx₁ x₂ hx₂ heq => by
              have hs1 := Classical.choose_spec ((hf₁_ker (x₁ - x)).mp (by
                have hfx := e1.injective (Finset.mem_filter.mp hx₁).2.2; rw [map_sub, hfx, sub_self]))
              have hs2 := Classical.choose_spec ((hf₁_ker (x₂ - x)).mp (by
                have hfx := e1.injective (Finset.mem_filter.mp hx₂).2.2; rw [map_sub, hfx, sub_self]))
              rw [heq] at hs1; exact sub_left_inj.mp (hs1.symm.trans hs2))
            (fun u₁ hu₁ => ⟨x + map1 u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun heq => (Finset.mem_filter.mp hu₁).2 (hmap1_inj (by rw [map_zero]; exact add_left_cancel (heq.trans (add_zero x).symm))),
              congrArg e1 (by rw [map_add, (hf₁_ker (map1 u₁)).mpr ⟨u₁, rfl⟩, add_zero])⟩,
              hmap1_inj ((Classical.choose_spec ((hf₁_ker (x + map1 u₁ - x)).mp (by
                rw [add_sub_cancel_left]; exact (hf₁_ker (map1 u₁)).mpr ⟨u₁, rfl⟩))).trans (add_sub_cancel_left x _))⟩)
            (fun x' hx' => by
              have hfx_ker : f₁ (x' - x) = 0 := by
                have hfx := e1.injective (Finset.mem_filter.mp hx').2.2; rw [map_sub, hfx, sub_self]
              have hsx := Classical.choose_spec ((hf₁_ker (x' - x)).mp hfx_ker)
              have hx'eq : x + map1 (Classical.choose ((hf₁_ker (x' - x)).mp hfx_ker)) = x' := by
                rw [hsx]; exact add_sub_cancel x x'
              rw [hx'eq]
              refine Finset.sum_bij (fun y' hy' => Classical.choose ((hf₂_ker (y' - y)).mp (by
                  have hfy := e2.injective (Finset.mem_filter.mp hy').2.2; rw [map_sub, hfy, sub_self])))
                (fun y' hy' => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => by
                  have hs := Classical.choose_spec ((hf₂_ker (y' - y)).mp (by
                    have hfy := e2.injective (Finset.mem_filter.mp hy').2.2; rw [map_sub, hfy, sub_self]))
                  rw [h0, map_zero] at hs; exact (Finset.mem_filter.mp hy').2.1 (sub_eq_zero.mp hs.symm)⟩)
                (fun y₁ hy₁ y₂ hy₂ heq => by
                  have hs1 := Classical.choose_spec ((hf₂_ker (y₁ - y)).mp (by
                    have hfy := e2.injective (Finset.mem_filter.mp hy₁).2.2; rw [map_sub, hfy, sub_self]))
                  have hs2 := Classical.choose_spec ((hf₂_ker (y₂ - y)).mp (by
                    have hfy := e2.injective (Finset.mem_filter.mp hy₂).2.2; rw [map_sub, hfy, sub_self]))
                  rw [heq] at hs1; exact sub_left_inj.mp (hs1.symm.trans hs2))
                (fun u₂ hu₂ => ⟨y + map2 u₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  fun heq => (Finset.mem_filter.mp hu₂).2 (hmap2_inj (by rw [map_zero]; exact add_left_cancel (heq.trans (add_zero y).symm))),
                  congrArg e2 (by rw [map_add, (hf₂_ker (map2 u₂)).mpr ⟨u₂, rfl⟩, add_zero])⟩,
                  hmap2_inj ((Classical.choose_spec ((hf₂_ker (y + map2 u₂ - y)).mp (by
                    rw [add_sub_cancel_left]; exact (hf₂_ker (map2 u₂)).mpr ⟨u₂, rfl⟩))).trans (add_sub_cancel_left y _))⟩)
                (fun y' hy' => by
                  have hfy_ker : f₂ (y' - y) = 0 := by
                    have hfy := e2.injective (Finset.mem_filter.mp hy').2.2; rw [map_sub, hfy, sub_self]
                  have hsy := Classical.choose_spec ((hf₂_ker (y' - y)).mp hfy_ker)
                  have hy'eq : y + map2 (Classical.choose ((hf₂_ker (y' - y)).mp hfy_ker)) = y' := by
                    rw [hsy]; exact add_sub_cancel y y'
                  rw [hy'eq]))
        simp_rw [hinner]
        trans ∑ u₁ ∈ Finset.univ.filter (fun u : Fin (k₁ n) → ZMod 2 => u ≠ 0),
            ∑ x : Fin n → G8, ∑ y : Fin n → G8,
            ∑ u₂ ∈ Finset.univ.filter (fun u : Fin (k₂ n) → ZMod 2 => u ≠ 0),
              Real.sqrt (prodProb P_F8 x y * prodProb P_F8 (x + map1 u₁) (y + map2 u₂))
        · trans ∑ x : Fin n → G8, ∑ u₁ ∈ Finset.univ.filter (fun u : Fin (k₁ n) → ZMod 2 => u ≠ 0),
              ∑ y : Fin n → G8, ∑ u₂ ∈ Finset.univ.filter (fun u : Fin (k₂ n) → ZMod 2 => u ≠ 0),
                Real.sqrt (prodProb P_F8 x y * prodProb P_F8 (x + map1 u₁) (y + map2 u₂))
          · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
          · exact Finset.sum_comm
        · refine Finset.sum_congr rfl fun u₁ _ => ?_
          trans ∑ x : Fin n → G8, ∑ u₂ ∈ Finset.univ.filter (fun u : Fin (k₂ n) → ZMod 2 => u ≠ 0),
              ∑ y : Fin n → G8, Real.sqrt (prodProb P_F8 x y * prodProb P_F8 (x + map1 u₁) (y + map2 u₂))
          · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
          · exact Finset.sum_comm
      rw [hre]
      have hpair : ∀ u₁ ∈ Finset.univ.filter (fun u : Fin (k₁ n) → ZMod 2 => u ≠ 0),
          ∀ u₂ ∈ Finset.univ.filter (fun u : Fin (k₂ n) → ZMod 2 => u ≠ 0),
          (∑ x : Fin n → G8, ∑ y : Fin n → G8,
            Real.sqrt (prodProb P_F8 x y * prodProb P_F8 (x + map1 u₁) (y + map2 u₂))) ≤
          (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 - d_F8 * Real.sqrt s)) := by
        intro u₁ hu₁ u₂ hu₂
        have hfac : (∑ x : Fin n → G8, ∑ y : Fin n → G8,
            Real.sqrt (prodProb P_F8 x y * prodProb P_F8 (x + map1 u₁) (y + map2 u₂))) =
            ∏ j : Fin n, (∑ z : G8, Real.sqrt (P_Z_F8.pmf z * P_Z_F8.pmf (z + (map2 u₂ j - map1 u₁ j)))) := by
          rw [← Fintype.sum_prod_type']
          let ePair : (Fin n → G8) × (Fin n → G8) ≃ (Fin n → G8 × G8) :=
            ⟨fun xy j => (xy.1 j, xy.2 j), fun p => (fun j => (p j).1, fun j => (p j).2), fun ⟨_, _⟩ => rfl, fun _ => rfl⟩
          have hterm_eq : ∀ xy : (Fin n → G8) × (Fin n → G8),
              Real.sqrt (prodProb P_F8 xy.1 xy.2 * prodProb P_F8 (xy.1 + map1 u₁) (xy.2 + map2 u₂)) =
              ∏ j : Fin n, ((1 / 8 : ℝ) * Real.sqrt (P_Z_F8.pmf (xy.2 j - xy.1 j) *
                P_Z_F8.pmf (xy.2 j - xy.1 j + (map2 u₂ j - map1 u₁ j)))) := fun xy => by
            unfold prodProb
            rw [← Finset.prod_mul_distrib, Real.sqrt_prod Finset.univ (fun j _ => mul_nonneg (P_F8.nonneg _) (P_F8.nonneg _))]
            refine Finset.prod_congr rfl fun j _ => ?_
            dsimp only [P_F8, Pi.add_apply]
            have hsub : xy.2 j + map2 u₂ j - (xy.1 j + map1 u₁ j) = xy.2 j - xy.1 j + (map2 u₂ j - map1 u₁ j) := by abel
            rw [hsub]
            have hmul : (1 / 8 : ℝ) * P_Z_F8.pmf (xy.2 j - xy.1 j) * ((1 / 8 : ℝ) * P_Z_F8.pmf (xy.2 j - xy.1 j + (map2 u₂ j - map1 u₁ j))) =
                (1 / 8 : ℝ) ^ 2 * (P_Z_F8.pmf (xy.2 j - xy.1 j) * P_Z_F8.pmf (xy.2 j - xy.1 j + (map2 u₂ j - map1 u₁ j))) := by ring
            rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
          simp_rw [hterm_eq]
          rw [Fintype.sum_equiv ePair
            (fun xy : (Fin n → G8) × (Fin n → G8) => ∏ j : Fin n, ((1 / 8 : ℝ) *
              Real.sqrt (P_Z_F8.pmf (xy.2 j - xy.1 j) * P_Z_F8.pmf (xy.2 j - xy.1 j + (map2 u₂ j - map1 u₁ j)))))
            (fun p : Fin n → G8 × G8 => ∏ j : Fin n, ((1 / 8 : ℝ) *
              Real.sqrt (P_Z_F8.pmf ((p j).2 - (p j).1) * P_Z_F8.pmf ((p j).2 - (p j).1 + (map2 u₂ j - map1 u₁ j))))) (fun _ => rfl),
            (Fintype.prod_sum (fun j (ab : G8 × G8) => (1 / 8 : ℝ) *
              Real.sqrt (P_Z_F8.pmf (ab.2 - ab.1) * P_Z_F8.pmf (ab.2 - ab.1 + (map2 u₂ j - map1 u₁ j))))).symm]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Fintype.sum_prod_type]
          have hshift : ∀ a : G8, (∑ b : G8, (1 / 8 : ℝ) * Real.sqrt (P_Z_F8.pmf (b - a) *
              P_Z_F8.pmf (b - a + (map2 u₂ j - map1 u₁ j)))) =
              (1 / 8 : ℝ) * ∑ z : G8, Real.sqrt (P_Z_F8.pmf z * P_Z_F8.pmf (z + (map2 u₂ j - map1 u₁ j))) := fun a => by
            rw [← Finset.mul_sum]
            exact congrArg ((1 / 8 : ℝ) * ·) (Fintype.sum_equiv (Equiv.subRight a) _ _ (fun _ => rfl))
          simp_rw [hshift, Finset.sum_const, Finset.card_univ]
          have h8 : Fintype.card G8 = 8 := by decide
          rw [h8]; simp
        rw [hfac]
        simp_rw [bhatt_P_F8_shift]
        have hdiff_eq : ∀ j : Fin n, map2 u₂ j - map1 u₁ j = (evalMat M (emb2 u₂ - emb1 u₁) j).val := fun j => by
          have h1 := evalMat_add M (emb2 u₂ - emb1 u₁) (emb1 u₁)
          rw [sub_add_cancel] at h1
          have hj := congrArg Subtype.val (congrFun h1 j)
          exact (eq_sub_of_add_eq hj.symm).symm
        simp_rw [hdiff_eq]
        have hu_diff_ne : emb2 u₂ - emb1 u₁ ≠ 0 := fun h0 => (Finset.mem_filter.mp hu₁).2 (by
          have heq := sub_eq_zero.mp h0
          funext j; have := congrFun heq ⟨j.val, by omega⟩
          have hnot : ¬ (k₁ n ≤ j.val) := not_le.mpr j.isLt
          simp [emb1, emb2, j.isLt, hnot] at this; exact this.symm)
        exact hbc_u (emb2 u₂ - emb1 u₁) hu_diff_ne
      calc _ ≤ ∑ _u₁ ∈ Finset.univ.filter (fun u : Fin (k₁ n) → ZMod 2 => u ≠ 0),
            ∑ _u₂ ∈ Finset.univ.filter (fun u : Fin (k₂ n) → ZMod 2 => u ≠ 0),
              (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 - d_F8 * Real.sqrt s)) :=
            Finset.sum_le_sum fun u₁ hu₁ => Finset.sum_le_sum fun u₂ hu₂ => hpair u₁ hu₁ u₂ hu₂
        _ = ((Finset.univ.filter (fun u : Fin (k₁ n) → ZMod 2 => u ≠ 0)).card : ℝ) *
            ((Finset.univ.filter (fun u : Fin (k₂ n) → ZMod 2 => u ≠ 0)).card : ℝ) *
            (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 - d_F8 * Real.sqrt s)) := by simp; ring
        _ = _ := by
            have hcard1 : (Finset.univ.filter (fun u : Fin (k₁ n) → ZMod 2 => u ≠ 0)).card = 2 ^ (k₁ n) - 1 := by
              have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (k₁ n) → ZMod 2)))
                (p := fun u => u ≠ 0)
              have h0 : (Finset.univ.filter fun u : Fin (k₁ n) → ZMod 2 => ¬ u ≠ 0).card = 1 := by
                simp only [not_not]; rw [Finset.filter_eq']; simp
              have htot : (Finset.univ : Finset (Fin (k₁ n) → ZMod 2)).card = 2 ^ (k₁ n) := by
                simp [Fintype.card_fun, ZMod.card]
              omega
            have hcard2 : (Finset.univ.filter (fun u : Fin (k₂ n) → ZMod 2 => u ≠ 0)).card = 2 ^ (k₂ n) - 1 := by
              have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (k₂ n) → ZMod 2)))
                (p := fun u => u ≠ 0)
              have h0 : (Finset.univ.filter fun u : Fin (k₂ n) → ZMod 2 => ¬ u ≠ 0).card = 1 := by
                simp only [not_not]; rw [Finset.filter_eq']; simp
              have htot : (Finset.univ : Finset (Fin (k₂ n) → ZMod 2)).card = 2 ^ (k₂ n) := by
                simp [Fintype.card_fun, ZMod.card]
              omega
            rw [hcard1, hcard2, Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_sub (Nat.one_le_two_pow)]; push_cast; ring
    have hcomb : swMinError_F2lin P_F8 n M₁ M₂ ≤ (2 : ℝ) ^ (k₁ n + k₂ n) * (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 - d_F8 * Real.sqrt s)) := by
      have h1 := le_trans hinf_le (le_trans hmap (add_le_add (add_le_add hT1_le hT2_le) hT3_le))
      have h2 : ((2 : ℝ) ^ (k₁ n) - 1) + ((2 : ℝ) ^ (k₂ n) - 1) + ((2 : ℝ) ^ (k₁ n) - 1) * ((2 : ℝ) ^ (k₂ n) - 1) =
          (2 : ℝ) ^ (k₁ n + k₂ n) - 1 := by rw [pow_add]; ring
      have h3 : ((2 : ℝ) ^ (k₁ n) - 1) * (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 - d_F8 * Real.sqrt s)) +
          ((2 : ℝ) ^ (k₂ n) - 1) * (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 - d_F8 * Real.sqrt s)) +
          ((2 : ℝ) ^ (k₁ n) - 1) * ((2 : ℝ) ^ (k₂ n) - 1) * (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 - d_F8 * Real.sqrt s)) =
          ((2 : ℝ) ^ (k₁ n + k₂ n) - 1) * (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 - d_F8 * Real.sqrt s)) := by
        rw [← h2]; ring
      linarith [show ((2 : ℝ) ^ (k₁ n + k₂ n) - 1) * (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 - d_F8 * Real.sqrt s)) ≤
        (2 : ℝ) ^ (k₁ n + k₂ n) * (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 - d_F8 * Real.sqrt s)) by
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)]
    have h2kk : (2 : ℝ) ^ (k₁ n + k₂ n) ≤ 64 * (2 : ℝ) ^ ((n : ℝ) * s) := by
      have hlt1 : (k₁ n : ℝ) < (n : ℝ) * r₁ + 3 := by
        have := Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) * r₁ + 2); linarith
      have hlt2 : (k₂ n : ℝ) < (n : ℝ) * r₂ + 3 := by
        have := Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) * r₂ + 2); linarith
      calc (2 : ℝ) ^ (k₁ n + k₂ n) = (2 : ℝ) ^ ((k₁ n : ℝ) + (k₂ n : ℝ)) := by rw [← Real.rpow_natCast, Nat.cast_add]
        _ ≤ (2 : ℝ) ^ (((n : ℝ) * r₁ + 3) + ((n : ℝ) * r₂ + 3)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        _ = 64 * (2 : ℝ) ^ ((n : ℝ) * s) := by
            rw [show ((n : ℝ) * r₁ + 3) + ((n : ℝ) * r₂ + 3) = (6 : ℝ) + (n : ℝ) * s by dsimp [s]; ring,
              Real.rpow_add two_pos]; norm_num
    calc swMinError_F2lin P_F8 n M₁ M₂
        ≤ (64 * (2 : ℝ) ^ ((n : ℝ) * s)) * (2 : ℝ) ^ (-(n : ℝ) * (d_F8 / 2 - d_F8 * Real.sqrt s)) :=
          le_trans hcomb (mul_le_mul_of_nonneg_right h2kk (by positivity))
      _ = (64 * (2 : ℝ) ^ (-(n : ℝ) * γ)) * (2 : ℝ) ^ (-(n : ℝ) * (E_tgt - γ)) := by
          rw [mul_assoc, mul_assoc, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          congr 2; dsimp only [E_tgt]; ring
      _ ≤ 1 * (2 : ℝ) ^ (-(n : ℝ) * (E_tgt - γ)) := mul_le_mul_of_nonneg_right h64_le (by positivity)
      _ = _ := one_mul _

/-- **Theorem 5(a) (`𝔽₂`-linear achievability & exact corner):**
    Pure `𝔽₂`-linear coset codes over `H = {0, a*}` achieve `d_F8 / 2`, so
    `swCornerLimit P_F8 = d_F8 / 2` and `swCornerLimit_F2lin P_F8 = d_F8 / 2`. -/
theorem thm5a_exact_corner :
    swCornerLimit P_F8 = d_F8 / 2 ∧ swCornerLimit_F2lin P_F8 = d_F8 / 2 := by
  have hF2_le_unr : swCornerLimit_F2lin P_F8 ≤ swCornerLimit P_F8 := by
    unfold swCornerLimit_F2lin swCornerLimit
    refine csSup_le ⟨swErrorExponent_F2lin P_F8 0 0, 0, 0, le_rfl, by norm_num, le_rfl, by norm_num, rfl⟩ ?_
    rintro _ ⟨R₁, R₂, hR₁0, hR₁lt, hR₂0, hR₂lt, rfl⟩
    have h8 : (Fintype.card G8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by rw [card_G8]; norm_num
    have hR₁lt' : R₁ < log2 (Fintype.card G8 : ℝ) := by rwa [h8, log2_two_rpow]
    have hR₂lt' : R₂ < log2 (Fintype.card G8 : ℝ) := by rwa [h8, log2_two_rpow]
    have hbdd : BddAbove {v : ℝ | ∃ r₁ r₂ : ℝ, 0 ≤ r₁ ∧ r₁ < log2 (Fintype.card G8 : ℝ) ∧
        0 ≤ r₂ ∧ r₂ < log2 (Fintype.card G8 : ℝ) ∧ v = slepianWolfErrorExponent P_F8 r₁ r₂} := by
      refine ⟨d_F8 / 2, ?_⟩
      rintro _ ⟨r₁, r₂, hr₁0, hr₁lt, _, _, rfl⟩
      rw [h8, log2_two_rpow] at hr₁lt
      exact thm5a_unrestricted_converse hr₁0 hr₁lt
    exact le_trans (swErrorExponent_F2lin_le_unrestricted hR₁0 hR₁lt)
      (le_csSup hbdd ⟨R₁, R₂, hR₁0, hR₁lt', hR₂0, hR₂lt', rfl⟩)
  have hunr_le : swCornerLimit P_F8 ≤ d_F8 / 2 := by
    unfold swCornerLimit
    refine csSup_le ⟨slepianWolfErrorExponent P_F8 0 0, 0, 0, le_rfl, by
        have h8 : (Fintype.card G8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by rw [card_G8]; norm_num
        rw [h8, log2_two_rpow]; norm_num, le_rfl, by
        have h8 : (Fintype.card G8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by rw [card_G8]; norm_num
        rw [h8, log2_two_rpow]; norm_num, rfl⟩ ?_
    rintro _ ⟨R₁, R₂, hR₁0, hR₁lt, _, _, rfl⟩
    have h8 : (Fintype.card G8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by rw [card_G8]; norm_num
    rw [h8, log2_two_rpow] at hR₁lt
    exact thm5a_unrestricted_converse hR₁0 hR₁lt
  have hlin_ach : d_F8 / 2 ≤ swCornerLimit_F2lin P_F8 := by
    have hd_pos := d_F8_pos
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set s := min (1 / 2 : ℝ) (min (ε / 2) ((ε / (2 * (d_F8 + 1))) ^ 2))
    have hs0 : 0 < s := lt_min (by norm_num) (lt_min (by positivity) (sq_pos_of_pos (div_pos hε (by positivity))))
    have hs_le_half : s ≤ 1 / 2 := min_le_left _ _
    set r := s / 2
    have hr0 : 0 < r := by positivity
    have hE_ge : d_F8 / 2 - ε ≤ d_F8 / 2 - s - d_F8 * Real.sqrt s := by
      have h1 : s ≤ ε / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 : Real.sqrt s ≤ ε / (2 * (d_F8 + 1)) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, le_trans (min_le_right _ _) (min_le_right _ _)⟩
      have h3 : d_F8 * Real.sqrt s ≤ ε / 2 := by
        calc d_F8 * Real.sqrt s ≤ (d_F8 + 1) * (ε / (2 * (d_F8 + 1))) :=
              mul_le_mul (by linarith) h2 (Real.sqrt_nonneg _) (by positivity)
          _ = ε / 2 := by have hne : (d_F8 + 1 : ℝ) ≠ 0 := (by linarith); field_simp
      linarith
    have hbdd_F2 : BddAbove {v : ℝ | ∃ R₁ R₂ : ℝ, 0 ≤ R₁ ∧ R₁ < 3 ∧ 0 ≤ R₂ ∧ R₂ < 3 ∧
        v = swErrorExponent_F2lin P_F8 R₁ R₂} := by
      refine ⟨d_F8 / 2, ?_⟩
      rintro _ ⟨R₁, R₂, hR₁0, hR₁lt, _, _, rfl⟩
      exact le_trans (swErrorExponent_F2lin_le_unrestricted hR₁0 hR₁lt) (thm5a_unrestricted_converse hR₁0 hR₁lt)
    have hach_r := thm5a_F2lin_deficit hr0 hr0 (by dsimp [r]; linarith)
    rw [show r + r = s by dsimp [r]; ring] at hach_r
    have hle_cor : swErrorExponent_F2lin P_F8 (3 - r) (3 - r) ≤ swCornerLimit_F2lin P_F8 :=
      le_csSup hbdd_F2 ⟨3 - r, 3 - r, by dsimp [r]; linarith, by linarith, by dsimp [r]; linarith, by linarith, rfl⟩
    linarith
  exact ⟨le_antisymm hunr_le (le_trans hlin_ach hF2_le_unr), le_antisymm (le_trans hF2_le_unr hunr_le) hlin_ach⟩

/-! ### Theorem 5(b): Exact `𝔽₈`-Linear Corner `E_↗^{𝔽₈-lin}(P_F8) = E₁*(P_F8) = (d + 6e)/8` -/

/-- Wrapper type equipping `G8` with the finite field `𝔽₈` structure without colliding with
    the coordinatewise `Pi.commRing` instance on `Fin 3 → ZMod 2`. -/
@[ext]
structure F8 where
  val : G8
  deriving DecidableEq

instance : Fintype F8 :=
  Fintype.ofEquiv G8 ⟨F8.mk, F8.val, fun _ => rfl, fun ⟨_⟩ => rfl⟩

lemma card_F8 : Fintype.card F8 = 8 := by
  have : Fintype.card G8 = 8 := by decide
  rw [Fintype.card_congr ⟨F8.val, F8.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩, this]

instance : Zero F8 := ⟨⟨0⟩⟩
instance : One F8 := ⟨⟨f8One⟩⟩
instance : Add F8 := ⟨fun a b => ⟨a.val + b.val⟩⟩
instance : Neg F8 := ⟨fun a => ⟨-a.val⟩⟩
instance : Sub F8 := ⟨fun a b => ⟨a.val - b.val⟩⟩
instance : Mul F8 := ⟨fun a b => ⟨f8Mul a.val b.val⟩⟩
instance : Inv F8 := ⟨fun a => ⟨f8Inv a.val⟩⟩

instance : Field F8 where
  add_assoc a b c := F8.ext (add_assoc a.val b.val c.val)
  zero_add a := F8.ext (zero_add a.val)
  add_zero a := F8.ext (add_zero a.val)
  add_comm a b := F8.ext (add_comm a.val b.val)
  neg_add_cancel a := F8.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := F8.ext (sub_eq_add_neg a.val b.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := F8.ext (f8Mul_assoc a.val b.val c.val)
  one_mul a := F8.ext (by change f8Mul f8One a.val = a.val; rw [f8Mul_comm]; exact f8Mul_one a.val)
  mul_one a := F8.ext (f8Mul_one a.val)
  mul_comm a b := F8.ext (f8Mul_comm a.val b.val)
  left_distrib a b c := F8.ext (f8Mul_add_right a.val b.val c.val)
  right_distrib a b c := F8.ext (by
    change f8Mul (a.val + b.val) c.val = f8Mul a.val c.val + f8Mul b.val c.val
    rw [f8Mul_comm, f8Mul_add_right, f8Mul_comm c.val a.val, f8Mul_comm c.val b.val])
  zero_mul a := F8.ext (by change f8Mul 0 a.val = 0; rw [f8Mul_comm]; exact f8Mul_zero_right a.val)
  mul_zero a := F8.ext (f8Mul_zero_right a.val)
  exists_pair_ne := ⟨0, 1, by
    intro h
    have hval : (0 : G8) = f8One := congrArg F8.val h
    have h0 := congrFun hval 0
    simp [f8One] at h0⟩
  mul_inv_cancel a ha := F8.ext (f8Mul_inv_cancel a.val (fun h => ha (F8.ext h)))
  inv_zero := F8.ext (by decide)
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

/-- Single-coordinate Bhattacharyya distance `d_B(a)` of `P_F8`. -/
noncomputable def dB_F8 (a : G8) : ℝ :=
  if a = 0 then 0 else if a = aStar8 then d_F8 else e_F8

lemma dB_F8_nonneg (a : G8) : 0 ≤ dB_F8 a := by
  dsimp [dB_F8]; split_ifs
  · exact le_rfl
  · exact d_F8_pos.le
  · exact e_F8_pos.le

lemma sum_dB_F8 : ∑ a : G8, dB_F8 a = d_F8 + 6 * e_F8 := by
  have h1 : (Finset.univ.filter fun a : G8 => a = aStar8).card = 1 := by decide
  have h6 : (Finset.univ.filter fun a : G8 => a ≠ 0 ∧ a ≠ aStar8).card = 6 := by decide
  have hsplit : ∀ a : G8, dB_F8 a =
      (if a = aStar8 then d_F8 else 0) + (if a ≠ 0 ∧ a ≠ aStar8 then e_F8 else 0) := fun a => by
    dsimp [dB_F8]
    by_cases h0 : a = 0
    · subst h0
      have hne : (0 : G8) ≠ aStar8 := by decide
      simp [hne]
    · by_cases hs : a = aStar8
      · subst hs; simp [h0]
      · simp [h0, hs]
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, h1, h6]
  ring

set_option maxHeartbeats 800000 in
/-- `𝔽₈`-linear converse for `P_F8`: for any `0 ≤ R₁ < 3` and `0 ≤ R₂`,
    `swErrorExponent_F8lin P_F8 R₁ R₂ ≤ (d_F8 + 6 * e_F8) / 8`. -/
theorem thm5b_F8lin_converse {R₁ R₂ : ℝ} (hR₁0 : 0 ≤ R₁) (hR₁lt : R₁ < 3)
    (hR₂0 : 0 ≤ R₂) :
    swErrorExponent_F8lin P_F8 R₁ R₂ ≤ (d_F8 + 6 * e_F8) / 8 := by
  let W := condChannelYgivenX P_F8 P_F8_pos
  have hW_pos : ∀ x y : G8, 0 < W.trans x y := fun x y => by
    rw [show W.trans x y = P_Z_F8.pmf (y - x) from condChannelYgivenX_P_F8_trans x y]
    dsimp only [P_Z_F8]; split_ifs <;> norm_num
  have hW_bhatt : ∀ x x' : G8, bhattCoeff W x x' = (2 : ℝ) ^ (-dB_F8 (x' - x)) := fun x x' => by
    have hW : ∀ a y, W.trans a y = P_Z_F8.pmf (y - a) := condChannelYgivenX_P_F8_trans
    unfold bhattCoeff; simp_rw [hW]
    have hchar2 : ∀ a b c : ZMod 2, a - c = a - b + (c - b) := by decide
    have hsub : ∀ y : G8, y - x' = y - x + (x' - x) := fun y => funext fun i => hchar2 (y i) (x i) (x' i)
    simp_rw [hsub]
    rw [Fintype.sum_equiv (Equiv.subRight x)
      (fun y => Real.sqrt (P_Z_F8.pmf (y - x) * P_Z_F8.pmf (y - x + (x' - x))))
      (fun z => Real.sqrt (P_Z_F8.pmf z * P_Z_F8.pmf (z + (x' - x)))) (fun _ => rfl),
      bhatt_P_F8_shift]
    dsimp [dB_F8, d_F8, e_F8]
    split_ifs
    · simp
    · rw [Real.rpow_neg two_pos.le, two_rpow_log2 (by norm_num : (0 : ℝ) < 101 / 20)]; norm_num
    · rw [Real.rpow_neg two_pos.le, two_rpow_log2 (by norm_num : (0 : ℝ) < 202 / 121)]; norm_num
  have hE_target := (d_F8 + 6 * e_F8) / 8
  unfold swErrorExponent_F8lin
  refine csSup_le ⟨0, fun ε hε => ⟨1, fun n _ => ?_⟩⟩ fun E hE => ?_
  · have hle1 : swMinError_F8lin P_F8 n (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₁)⌋₊)
        (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₂)⌋₊) ≤ 1 := by
      unfold swMinError_F8lin
      have hmem0 : (∑ x : Fin n → G8, ∑ y : Fin n → G8,
          if ((0, 0) : (Fin n → G8) × (Fin n → G8)) ≠ (x, y) then prodProb P_F8 x y else 0) ∈
          {e : ℝ | ∃ (m₁ m₂ : ℕ) (f : (Fin n → G8) → (Fin m₁ → G8))
            (g : (Fin n → G8) → (Fin m₂ → G8))
            (d : (Fin m₁ → G8) × (Fin m₂ → G8) → (Fin n → G8) × (Fin n → G8)),
            8 ^ m₁ ≤ max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₁)⌋₊ ∧
            8 ^ m₂ ≤ max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₂)⌋₊ ∧ IsF8Linear f ∧ IsF8Linear g ∧
            e = ∑ x : Fin n → G8, ∑ y : Fin n → G8,
              if d (f x, g y) ≠ (x, y) then prodProb P_F8 x y else 0} :=
        ⟨0, 0, fun _ => Fin.elim0, fun _ => Fin.elim0, fun _ => (0, 0),
          by simp, by simp,
          ⟨fun _ _ => funext fun i => Fin.elim0 i, fun _ _ => funext fun i => Fin.elim0 i⟩,
          ⟨fun _ _ => funext fun i => Fin.elim0 i, fun _ _ => funext fun i => Fin.elim0 i⟩, rfl⟩
      refine le_trans (csInf_le ⟨0, by rintro _ ⟨_, _, _, _, _, _, _, _, _, rfl⟩; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact prodProb_nonneg _ _ _; exact le_rfl⟩ hmem0) ?_
      refine le_trans (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_) (le_of_eq (sum_prodProb_eq_one_F8 n))
      split_ifs; exact le_rfl; exact prodProb_nonneg _ _ _
    exact le_trans hle1 (Real.one_le_rpow one_le_two (by nlinarith))
  -- Show `E ≤ (d_F8 + 6 * e_F8) / 8` by contradiction
  by_contra hgt; push Not at hgt
  set δ := (E - (d_F8 + 6 * e_F8) / 8) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨N₁, hN₁⟩ := hE δ hδ
  set vW := (log2 (1 / wMin W)) ^ 2
  have hvW_nn : 0 ≤ vW := sq_nonneg _
  have ht1 : Filter.Tendsto (fun n : ℕ => vW / (n : ℝ) ^ ((1 : ℝ) / 3)) Filter.atTop (nhds 0) := by
    have : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop this
  have ht2 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 3) / 2 + 2 / (n : ℝ)) Filter.atTop (nhds 0) := by
    have ha : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 3) / 2) Filter.atTop (nhds 0) := by
      have h0 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop).div_const 2
      rw [zero_div] at h0
      exact h0.congr fun n => by dsimp [Function.comp]; rw [neg_div]
    have hb : Filter.Tendsto (fun n : ℕ => 2 / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using ha.add hb
  have ht3 : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ) * (3 - R₁))) Filter.atTop (nhds 0) := by
    have hb : (2 : ℝ) ^ (-(3 - R₁)) < 1 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : -(3 - R₁) < 0)
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hb).congr fun n => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp ht1 (1 / 2) (by norm_num)
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp ht2 δ hδ
  have hη_pos : 0 < min (1 / 2 : ℝ) (δ / (2 * ((d_F8 + 6 * e_F8) / 8 + 1))) :=
    lt_min (by norm_num) (div_pos hδ (by linarith [d_F8_pos, e_F8_pos]))
  obtain ⟨N₄, hN₄⟩ := Metric.tendsto_atTop.mp ht3 _ hη_pos
  set n := max N₁ (max N₂ (max N₃ (max N₄ 1)))
  have hn_pos : 0 < n := by omega
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hvW_le : vW / (n : ℝ) ^ ((1 : ℝ) / 3) ≤ 1 / 2 := by
    have := hN₂ n (le_trans (le_max_left _ _) (le_max_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this; exact this.le
  have hsub_lt : (n : ℝ) ^ (-(1 : ℝ) / 3) / 2 + 2 / (n : ℝ) < δ := by
    have := hN₃ n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this; exact this
  have hgap_lt : (2 : ℝ) ^ (-(n : ℝ) * (3 - R₁)) < min (1 / 2 : ℝ) (δ / (2 * ((d_F8 + 6 * e_F8) / 8 + 1))) := by
    have := hN₄ n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this; exact this
  set M₁ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
  set M₂ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
  have h1 := hN₁ n (le_max_left _ _)
  -- Every `𝔽₈`-linear code at `(n, M₁, M₂)` has error `≥ (1/4) * 2^(-n^(2/3)/2) * 2^(-n * ((d+6e)/8 + δ))`.
  have hlb : (1 / 4 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 3) / 2) *
      (2 : ℝ) ^ (-(n : ℝ) * ((d_F8 + 6 * e_F8) / 8 + δ)) ≤ swMinError_F8lin P_F8 n M₁ M₂ := by
    unfold swMinError_F8lin
    refine le_csInf ⟨∑ x : Fin n → G8, ∑ y : Fin n → G8, if ((0, 0) : (Fin n → G8) × (Fin n → G8)) ≠ (x, y) then prodProb P_F8 x y else 0,
      0, 0, fun _ => Fin.elim0, fun _ => Fin.elim0, fun _ => (0, 0),
      by simp; exact le_max_left _ _, by simp; exact le_max_left _ _,
      ⟨fun _ _ => funext fun i => Fin.elim0 i, fun _ _ => funext fun i => Fin.elim0 i⟩,
      ⟨fun _ _ => funext fun i => Fin.elim0 i, fun _ _ => funext fun i => Fin.elim0 i⟩, rfl⟩ ?_
    rintro _ ⟨m₁, m₂, f, g, d, hm₁, hm₂, hf, hg, rfl⟩
    -- Build the `F8`-linear map `fL : (Fin n → F8) →ₗ[F8] (Fin m₁ → F8)`
    let fL : (Fin n → F8) →ₗ[F8] (Fin m₁ → F8) :=
      { toFun := fun x j => ⟨f (fun i => (x i).val) j⟩
        map_add' := fun x y => by
          funext j; apply F8.ext; exact congrFun (hf.1 (fun i => (x i).val) (fun i => (y i).val)) j
        map_smul' := fun c x => by
          funext j; apply F8.ext
          change f (fun i => f8Mul c.val (x i).val) j = f8Mul c.val (f (fun i => (x i).val) j)
          exact congrFun (hf.2 c.val (fun i => (x i).val)) j }
    let K : Submodule F8 (Fin n → F8) := LinearMap.ker fL
    -- `|K| ≥ 8^n / 8^{m₁} ≥ 2^{n * (3 - R₁)} > 2`
    have hK_card_ge : (2 : ℝ) ^ ((n : ℝ) * (3 - R₁)) ≤ (Fintype.card K : ℝ) := by
      have hmul : Fintype.card (LinearMap.range fL) * Fintype.card K = Fintype.card (Fin n → F8) := by
        have h1 := AddSubgroup.card_mul_index K.toAddSubgroup
        have h2 : K.toAddSubgroup.index = Fintype.card ((Fin n → F8) ⧸ K) := by
          rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]
          exact Fintype.card_congr (Equiv.refl _)
        have h3 : Fintype.card ((Fin n → F8) ⧸ K) = Fintype.card (LinearMap.range fL) :=
          Fintype.card_congr (LinearMap.quotKerEquivRange fL).toEquiv
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h2, h3] at h1
        have hKeq : Fintype.card ↥K.toAddSubgroup = Fintype.card ↥K := Fintype.card_congr (Equiv.refl _)
        rw [hKeq] at h1; linarith
      have hrange_le : Fintype.card (LinearMap.range fL) ≤ 8 ^ m₁ := by
        calc Fintype.card (LinearMap.range fL)
            ≤ Fintype.card (Fin m₁ → F8) := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
          _ = 8 ^ m₁ := by rw [Fintype.card_fun, Fintype.card_fin, card_F8]
      have htot : Fintype.card (Fin n → F8) = 8 ^ n := by rw [Fintype.card_fun, Fintype.card_fin, card_F8]
      have hM1_le : (M₁ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := by
        dsimp only [M₁]; rw [Nat.cast_max, Nat.cast_one]
        exact max_le (Real.one_le_rpow one_le_two (by positivity)) (Nat.floor_le (by positivity))
      have h8m1_le : ((8 ^ m₁ : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) :=
        le_trans (by exact_mod_cast hm₁) hM1_le
      have h8n : ((8 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ ((n : ℝ) * 3) := by
        push_cast; rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
          ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
      have hmul_r : (Fintype.card (LinearMap.range fL) : ℝ) * (Fintype.card K : ℝ) = (2 : ℝ) ^ ((n : ℝ) * 3) := by
        rw [← h8n, ← htot]; exact_mod_cast hmul
      have hrange_le_r : (Fintype.card (LinearMap.range fL) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) :=
        le_trans (by exact_mod_cast hrange_le) h8m1_le
      have hK_nn : (0 : ℝ) ≤ (Fintype.card K : ℝ) := Nat.cast_nonneg _
      have hprod_le : (2 : ℝ) ^ ((n : ℝ) * 3) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) * (Fintype.card K : ℝ) := by
        rw [← hmul_r]; exact mul_le_mul_of_nonneg_right hrange_le_r hK_nn
      calc (2 : ℝ) ^ ((n : ℝ) * (3 - R₁))
          = (2 : ℝ) ^ ((n : ℝ) * 3) / (2 : ℝ) ^ ((n : ℝ) * R₁) := by
              rw [← Real.rpow_sub two_pos]; congr 1; ring
        _ ≤ ((2 : ℝ) ^ ((n : ℝ) * R₁) * (Fintype.card K : ℝ)) / (2 : ℝ) ^ ((n : ℝ) * R₁) :=
              div_le_div_of_nonneg_right hprod_le (by positivity)
        _ = (Fintype.card K : ℝ) := by field_simp
    have hK_gt2 : (2 : ℝ) < (Fintype.card K : ℝ) := by
      have hlt_half : (2 : ℝ) ^ (-(n : ℝ) * (3 - R₁)) < 1 / 2 := lt_of_lt_of_le hgap_lt (min_le_left _ _)
      have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (3 - R₁)) := by positivity
      have hinv : ((2 : ℝ) ^ ((n : ℝ) * (3 - R₁)))⁻¹ = (2 : ℝ) ^ (-(n : ℝ) * (3 - R₁)) := by
        rw [← Real.rpow_neg two_pos.le]; congr 1; ring
      rw [← hinv] at hlt_half
      have : (2 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (3 - R₁)) := by
        have := (inv_lt_comm₀ hpos (by norm_num : (0 : ℝ) < 1 / 2)).mp hlt_half
        linarith
      linarith
    have hK_ge3 : 3 ≤ Fintype.card K := by
      have : (2 : ℕ) < Fintype.card K := by exact_mod_cast hK_gt2
      omega
    -- Coordinate-wise sum of `dB_F8 (c i)` over `c ∈ K`: at most `(|K| / 8) * (d_F8 + 6 * e_F8)`
    have hcoord_sum : ∀ i : Fin n,
        (∑ c : K, dB_F8 ((c.val i).val)) ≤ ((Fintype.card K : ℝ) / 8) * (d_F8 + 6 * e_F8) := fun i => by
      let π : K →ₗ[F8] F8 :=
        { toFun := fun c => c.val i
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      by_cases hzero : ∀ c : K, π c = 0
      · have hsum0 : (∑ c : K, dB_F8 ((c.val i).val)) = 0 :=
          Finset.sum_eq_zero fun c _ => by
            have hc0 : (c.val i).val = 0 := congrArg F8.val (hzero c)
            simp [dB_F8, hc0]
        rw [hsum0]
        exact mul_nonneg (by positivity) (by linarith [d_F8_pos, e_F8_pos])
      · push Not at hzero
        obtain ⟨c₀, hc₀⟩ := hzero
        have hsurj : Function.Surjective π := fun a =>
          ⟨(a * (π c₀)⁻¹) • c₀, by rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hc₀, mul_one]⟩
        -- Every fiber of `π` has size `|K| / 8`
        have hfiber_card : ∀ a : F8, (Finset.univ.filter fun c : K => π c = a).card = Fintype.card (LinearMap.ker π) := fun a => by
          obtain ⟨cₐ, hcₐ⟩ := hsurj a
          refine Finset.card_bij (fun c hc => ⟨c - cₐ, by
              have hπc : π c = a := (Finset.mem_filter.mp hc).2
              simp [LinearMap.mem_ker, map_sub, hπc, hcₐ]⟩)
            (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro c₁ _ c₂ _ h
            have : c₁ - cₐ = c₂ - cₐ := congrArg Subtype.val h
            exact sub_left_inj.mp this
          · intro ⟨k, hk⟩ _
            refine ⟨k + cₐ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [map_add, LinearMap.mem_ker.mp hk, zero_add, hcₐ]⟩, ?_⟩
            ext; simp
        have hker_mul : 8 * Fintype.card (LinearMap.ker π) = Fintype.card K := by
          have hpart : Fintype.card K = ∑ a : F8, (Finset.univ.filter fun c : K => π c = a).card := by
            rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ)
              (fun _ _ => Finset.mem_univ _)]
          simp_rw [hfiber_card, Finset.sum_const, Finset.card_univ, card_F8, smul_eq_mul] at hpart
          exact hpart.symm
        have hsum_eq : ∑ c : K, dB_F8 ((c.val i).val) =
            (Fintype.card (LinearMap.ker π) : ℝ) * (d_F8 + 6 * e_F8) := by
          have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset K))
            (t := (Finset.univ : Finset F8)) (g := π) (fun _ _ => Finset.mem_univ _)
            (fun c => dB_F8 ((c.val i).val))
          rw [← hfib]
          have hinner : ∀ a : F8, ∑ c ∈ Finset.univ.filter (fun c : K => π c = a), dB_F8 ((c.val i).val) =
              (Fintype.card (LinearMap.ker π) : ℝ) * dB_F8 a.val := fun a => by
            calc ∑ c ∈ Finset.univ.filter (fun c : K => π c = a), dB_F8 ((c.val i).val)
                = ∑ _c ∈ Finset.univ.filter (fun c : K => π c = a), dB_F8 a.val :=
                  Finset.sum_congr rfl fun c hc => by
                    have hπc : c.val i = a := (Finset.mem_filter.mp hc).2
                    rw [hπc]
              _ = ((Finset.univ.filter (fun c : K => π c = a)).card : ℝ) * dB_F8 a.val := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ = (Fintype.card (LinearMap.ker π) : ℝ) * dB_F8 a.val := by rw [hfiber_card a]
          simp_rw [hinner, ← Finset.mul_sum]
          rw [Fintype.sum_equiv ⟨F8.val, F8.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩ (fun a : F8 => dB_F8 a.val) dB_F8 (fun _ => rfl), sum_dB_F8]
        rw [hsum_eq]
        have hker_eq : (Fintype.card (LinearMap.ker π) : ℝ) = (Fintype.card K : ℝ) / 8 := by
          have : (8 : ℝ) * (Fintype.card (LinearMap.ker π) : ℝ) = (Fintype.card K : ℝ) := by exact_mod_cast hker_mul
          linarith
        rw [hker_eq]
    -- Average over nonzero `c ∈ K \ {0}` to find `c* ∈ K \ {0}` with small total Bhattacharyya distance
    set Knz : Finset K := Finset.univ.filter fun c : K => c ≠ 0
    have hKnz_card : Knz.card = Fintype.card K - 1 := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K)) (p := fun c => c ≠ 0)
      have h0 : (Finset.univ.filter fun c : K => ¬ c ≠ 0).card = 1 := by
        simp only [not_not]; rw [Finset.filter_eq']; simp
      have htot : (Finset.univ : Finset K).card = Fintype.card K := Finset.card_univ
      rw [htot] at h1
      change Knz.card + _ = _ at h1
      omega
    have hKnz_ne : Knz.Nonempty := Finset.card_pos.mp (by omega)
    have hsum_nz : ∑ c ∈ Knz, ∑ i : Fin n, dB_F8 ((c.val i).val) ≤
        (n : ℝ) * ((Fintype.card K : ℝ) / 8) * (d_F8 + 6 * e_F8) := by
      calc ∑ c ∈ Knz, ∑ i : Fin n, dB_F8 ((c.val i).val)
          ≤ ∑ c : K, ∑ i : Fin n, dB_F8 ((c.val i).val) :=
            Finset.sum_le_univ_sum_of_nonneg fun c => Finset.sum_nonneg fun i _ => dB_F8_nonneg _
        _ = ∑ i : Fin n, ∑ c : K, dB_F8 ((c.val i).val) := Finset.sum_comm
        _ ≤ ∑ _i : Fin n, ((Fintype.card K : ℝ) / 8) * (d_F8 + 6 * e_F8) :=
            Finset.sum_le_sum fun i _ => hcoord_sum i
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    obtain ⟨cStar, hcStar_mem, hcStar_le⟩ : ∃ c ∈ Knz,
        ∑ i : Fin n, dB_F8 ((c.val i).val) ≤
          ((Fintype.card K : ℝ) / (Knz.card : ℝ)) * (n : ℝ) * ((d_F8 + 6 * e_F8) / 8) := by
      by_contra hall; push Not at hall
      have hgt_sum := Finset.sum_lt_sum_of_nonempty hKnz_ne hall
      rw [Finset.sum_const, nsmul_eq_mul] at hgt_sum
      have hKnz_pos : (0 : ℝ) < (Knz.card : ℝ) := Nat.cast_pos.mpr (by omega)
      have heq : (Knz.card : ℝ) * (((Fintype.card K : ℝ) / (Knz.card : ℝ)) * (n : ℝ) * ((d_F8 + 6 * e_F8) / 8)) =
          (n : ℝ) * ((Fintype.card K : ℝ) / 8) * (d_F8 + 6 * e_F8) := by field_simp
      linarith
    have hratio_le : (Fintype.card K : ℝ) / (Knz.card : ℝ) ≤ 1 + 2 * (2 : ℝ) ^ (-(n : ℝ) * (3 - R₁)) := by
      have hKnz_r : (Knz.card : ℝ) = (Fintype.card K : ℝ) - 1 := by
        rw [hKnz_card, Nat.cast_sub (by omega : 1 ≤ Fintype.card K), Nat.cast_one]
      rw [hKnz_r]
      have hK1_pos : (0 : ℝ) < (Fintype.card K : ℝ) - 1 := by linarith
      have hK1_ge : (Fintype.card K : ℝ) / 2 ≤ (Fintype.card K : ℝ) - 1 := by linarith
      have hinv_le : 1 / ((Fintype.card K : ℝ) - 1) ≤ 2 * (2 : ℝ) ^ (-(n : ℝ) * (3 - R₁)) := by
        have h1 : 1 / ((Fintype.card K : ℝ) - 1) ≤ 2 / (Fintype.card K : ℝ) := by
          rw [div_le_div_iff₀ hK1_pos (by linarith)]; linarith
        have h2 : 2 / (Fintype.card K : ℝ) ≤ 2 / (2 : ℝ) ^ ((n : ℝ) * (3 - R₁)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hK_card_ge
        have h3 : 2 / (2 : ℝ) ^ ((n : ℝ) * (3 - R₁)) = 2 * (2 : ℝ) ^ (-(n : ℝ) * (3 - R₁)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg two_pos.le]; congr 2; ring
        linarith
      have hsplit : (Fintype.card K : ℝ) / ((Fintype.card K : ℝ) - 1) = 1 + 1 / ((Fintype.card K : ℝ) - 1) := by
        field_simp; ring
      linarith
    have hcStar_db_le : ∑ i : Fin n, dB_F8 ((cStar.val i).val) ≤ (n : ℝ) * ((d_F8 + 6 * e_F8) / 8 + δ) := by
      have hgap2 : 2 * (2 : ℝ) ^ (-(n : ℝ) * (3 - R₁)) * ((d_F8 + 6 * e_F8) / 8) ≤ δ := by
        have hlt := lt_of_lt_of_le hgap_lt (min_le_right _ _)
        have hpos_d : 0 < (d_F8 + 6 * e_F8) / 8 + 1 := by linarith [d_F8_pos, e_F8_pos]
        have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((d_F8 + 6 * e_F8) / 8 + 1))).mp hlt
        nlinarith [d_F8_pos, e_F8_pos]
      calc ∑ i : Fin n, dB_F8 ((cStar.val i).val)
          ≤ ((Fintype.card K : ℝ) / (Knz.card : ℝ)) * (n : ℝ) * ((d_F8 + 6 * e_F8) / 8) := hcStar_le
        _ ≤ (1 + 2 * (2 : ℝ) ^ (-(n : ℝ) * (3 - R₁))) * (n : ℝ) * ((d_F8 + 6 * e_F8) / 8) := by
            gcongr; linarith [d_F8_pos, e_F8_pos]
        _ = (n : ℝ) * ((d_F8 + 6 * e_F8) / 8 + 2 * (2 : ℝ) ^ (-(n : ℝ) * (3 - R₁)) * ((d_F8 + 6 * e_F8) / 8)) := by ring
        _ ≤ (n : ℝ) * ((d_F8 + 6 * e_F8) / 8 + δ) := by gcongr
    -- Use `c0 = fun i => (cStar.val i).val ∈ ker f \ {0}` to lower-bound `swCodeError` via `lem_sym_test`
    let c0 : Fin n → G8 := fun i => (cStar.val i).val
    have hc0_ne : c0 ≠ 0 := by
      intro h0
      have : cStar = 0 := by
        apply Subtype.ext; funext i; apply F8.ext; exact congrFun h0 i
      exact (Finset.mem_filter.mp hcStar_mem).2 this
    have hfc0 : f c0 = 0 := by
      have hker : fL cStar.val = 0 := LinearMap.mem_ker.mp cStar.property
      funext j; exact congrArg F8.val (congrFun hker j)
    have hf_shift : ∀ x : Fin n → G8, f (x + c0) = f x := fun x => by
      rw [hf.1, hfc0, add_zero]
    have hinv_add : ∀ x : Fin n → G8, x + c0 + c0 = x := fun x => by
      funext i j
      simp only [Pi.add_apply]
      have h2 : ∀ z : ZMod 2, z + z = 0 := fun z => by rcases z with ⟨v, hv⟩; interval_cases v <;> rfl
      rw [add_assoc, h2, add_zero]
    -- Double-counting over `x` and `x + c0`:
    have herr_pair : ∀ x y : Fin n → G8,
        min (prodProb P_F8 x y) (prodProb P_F8 (x + c0) y) ≤
          (if d (f x, g y) ≠ (x, y) then prodProb P_F8 x y else 0) +
          (if d (f (x + c0), g y) ≠ (x + c0, y) then prodProb P_F8 (x + c0) y else 0) := fun x y => by
      rw [hf_shift x]
      by_cases h1 : d (f x, g y) ≠ (x, y)
      · rw [if_pos h1]
        have hnn : 0 ≤ if d (f x, g y) ≠ (x + c0, y) then prodProb P_F8 (x + c0) y else 0 := by
          split_ifs; exact prodProb_nonneg _ _ _; exact le_rfl
        linarith [min_le_left (prodProb P_F8 x y) (prodProb P_F8 (x + c0) y)]
      · push Not at h1
        have h2 : d (f x, g y) ≠ (x + c0, y) := by
          rw [h1]; intro heq
          have : x = x + c0 := congrArg Prod.fst heq
          exact hc0_ne (by simpa using this.symm)
        rw [if_neg (not_not.mpr h1), if_pos h2, zero_add]
        exact min_le_right _ _
    have h2err : ∑ x : Fin n → G8, ∑ y : Fin n → G8, min (prodProb P_F8 x y) (prodProb P_F8 (x + c0) y) ≤
        2 * (∑ x : Fin n → G8, ∑ y : Fin n → G8, if d (f x, g y) ≠ (x, y) then prodProb P_F8 x y else 0) := by
      calc ∑ x : Fin n → G8, ∑ y : Fin n → G8, min (prodProb P_F8 x y) (prodProb P_F8 (x + c0) y)
          ≤ ∑ x : Fin n → G8, ∑ y : Fin n → G8,
              ((if d (f x, g y) ≠ (x, y) then prodProb P_F8 x y else 0) +
               (if d (f (x + c0), g y) ≠ (x + c0, y) then prodProb P_F8 (x + c0) y else 0)) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => herr_pair x y
        _ = (∑ x : Fin n → G8, ∑ y : Fin n → G8, if d (f x, g y) ≠ (x, y) then prodProb P_F8 x y else 0) +
            (∑ x : Fin n → G8, ∑ y : Fin n → G8, if d (f (x + c0), g y) ≠ (x + c0, y) then prodProb P_F8 (x + c0) y else 0) := by
            simp_rw [Finset.sum_add_distrib]
        _ = 2 * (∑ x : Fin n → G8, ∑ y : Fin n → G8, if d (f x, g y) ≠ (x, y) then prodProb P_F8 x y else 0) := by
            have hbij := Fintype.sum_equiv (Equiv.addRight c0)
              (fun x => ∑ y : Fin n → G8, if d (f (x + c0), g y) ≠ (x + c0, y) then prodProb P_F8 (x + c0) y else 0)
              (fun x => ∑ y : Fin n → G8, if d (f x, g y) ≠ (x, y) then prodProb P_F8 x y else 0)
              (fun _ => rfl)
            rw [hbij]; ring
    -- Relate `∑_y min(prodProb x y, prodProb (x+c0) y)` to `(1/8^n) * 2 * mlPairError W x (x+c0)`
    have hprod_fac : ∀ x y : Fin n → G8, prodProb P_F8 x y = ((1 / 8 : ℝ) ^ n) * (W.power n).trans x y := fun x y => by
      unfold prodProb DMC.power
      have hterm : ∀ i : Fin n, P_F8.pmf (x i, y i) = (1 / 8 : ℝ) * W.trans (x i) (y i) := fun i => by
        rw [show W.trans (x i) (y i) = P_Z_F8.pmf (y i - x i) from condChannelYgivenX_P_F8_trans (x i) (y i)]; rfl
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hml_each : ∀ x : Fin n → G8,
        (1 / 4 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 3) / 2) *
          (2 : ℝ) ^ (-(n : ℝ) * ((d_F8 + 6 * e_F8) / 8 + δ)) ≤ mlPairError W x (x + c0) := fun x => by
      have hsym := lem_sym_test W hW_pos hn_pos x (x + c0)
      have hprod_bhatt : ∏ i : Fin n, bhattCoeff W (x i) ((x + c0) i) =
          (2 : ℝ) ^ (-(∑ i : Fin n, dB_F8 (c0 i))) := by
        have hsub_c0 : ∀ i : Fin n, (x + c0) i - x i = c0 i := fun i => by simp
        simp_rw [hW_bhatt, hsub_c0]
        rw [← Real.rpow_sum_of_pos two_pos, Finset.sum_neg_distrib]
      rw [hprod_bhatt] at hsym
      have hcoeff_ge : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * (1 - vW / (n : ℝ) ^ ((1 : ℝ) / 3)) := by linarith
      have hexp_ge : (2 : ℝ) ^ (-(n : ℝ) * ((d_F8 + 6 * e_F8) / 8 + δ)) ≤
          (2 : ℝ) ^ (-(∑ i : Fin n, dB_F8 (c0 i))) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hcStar_db_le])
      calc (1 / 4 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 3) / 2) *
              (2 : ℝ) ^ (-(n : ℝ) * ((d_F8 + 6 * e_F8) / 8 + δ))
          ≤ (1 / 2 : ℝ) * (1 - vW / (n : ℝ) ^ ((1 : ℝ) / 3)) * (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 3) / 2) *
              (2 : ℝ) ^ (-(∑ i : Fin n, dB_F8 (c0 i))) := by gcongr
        _ ≤ mlPairError W x (x + c0) := hsym (tilted_mean_zero_P_F8 x (x + c0))
    have hsum_ml : (1 / 4 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 3) / 2) *
        (2 : ℝ) ^ (-(n : ℝ) * ((d_F8 + 6 * e_F8) / 8 + δ)) ≤
        (1 / 2 : ℝ) * ∑ x : Fin n → G8, ∑ y : Fin n → G8, min (prodProb P_F8 x y) (prodProb P_F8 (x + c0) y) := by
      have hinner : ∀ x : Fin n → G8,
          (1 / 2 : ℝ) * ∑ y : Fin n → G8, min (prodProb P_F8 x y) (prodProb P_F8 (x + c0) y) =
            ((1 / 8 : ℝ) ^ n) * mlPairError W x (x + c0) := fun x => by
        simp_rw [hprod_fac, ← mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ n),
          ← Finset.mul_sum]
        unfold mlPairError; ring
      rw [Finset.mul_sum]; simp_rw [hinner]
      have h8n : (Fintype.card (Fin n → G8) : ℝ) * ((1 / 8 : ℝ) ^ n) = 1 := by
        rw [Fintype.card_fun, Fintype.card_fin]
        have h8 : Fintype.card G8 = 8 := by decide
        rw [h8]; push_cast; rw [← mul_pow]; norm_num
      calc (1 / 4 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 3) / 2) *
              (2 : ℝ) ^ (-(n : ℝ) * ((d_F8 + 6 * e_F8) / 8 + δ))
          = (Fintype.card (Fin n → G8) : ℝ) * ((1 / 8 : ℝ) ^ n) *
              ((1 / 4 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 3) / 2) *
                (2 : ℝ) ^ (-(n : ℝ) * ((d_F8 + 6 * e_F8) / 8 + δ))) := by rw [h8n, one_mul]
        _ = ∑ _x : Fin n → G8, ((1 / 8 : ℝ) ^ n) *
              ((1 / 4 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 3) / 2) *
                (2 : ℝ) ^ (-(n : ℝ) * ((d_F8 + 6 * e_F8) / 8 + δ))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ ≤ ∑ x : Fin n → G8, ((1 / 8 : ℝ) ^ n) * mlPairError W x (x + c0) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hml_each x) (by positivity)
    linarith
  -- Compare lower bound `hlb` with upper bound `h1` to derive contradiction
  have hle := le_trans hlb h1
  have h14 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
  rw [h14, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos] at hle
  have hexp := (Real.rpow_le_rpow_left_iff one_lt_two).mp hle
  have hn23 : (n : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
    conv_lhs => rw [show ((2 : ℝ) / 3) = 1 + (-(1 : ℝ) / 3) by ring]
    rw [Real.rpow_add hn_pos_r, Real.rpow_one]
  have hdiv : -(2 / (n : ℝ)) - (n : ℝ) ^ (-(1 : ℝ) / 3) / 2 - ((d_F8 + 6 * e_F8) / 8 + δ) ≤ -(E - δ) := by
    have hmul_le : (n : ℝ) * (-(2 / (n : ℝ)) - (n : ℝ) ^ (-(1 : ℝ) / 3) / 2 - ((d_F8 + 6 * e_F8) / 8 + δ)) ≤
        (n : ℝ) * (-(E - δ)) := by
      have hlhs : (n : ℝ) * (-(2 / (n : ℝ)) - (n : ℝ) ^ (-(1 : ℝ) / 3) / 2 - ((d_F8 + 6 * e_F8) / 8 + δ)) =
          -2 + -(n : ℝ) ^ ((2 : ℝ) / 3) / 2 + -(n : ℝ) * ((d_F8 + 6 * e_F8) / 8 + δ) := by
        rw [hn23]; field_simp; ring
      rw [hlhs]; linarith
    exact le_of_mul_le_mul_left hmul_le hn_pos_r
  dsimp [δ] at hdiv hsub_lt
  linarith

/-- A word `w : Fin n → F8` is `δ`-balanced if every `a : F8` occurs with frequency in `[1/8 - δ, 1/8 + δ]`. -/
def isGoodF8 {n : ℕ} (δ : ℝ) (w : Fin n → F8) : Prop :=
  ∀ a : F8, |((Finset.univ.filter fun i : Fin n => w i = a).card : ℝ) / (n : ℝ) - 1 / 8| ≤ δ

/-- Hoeffding upper bound on the number of non-`δ`-balanced words in `Fin n → F8`. -/
lemma card_bad_F8_words_le {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ((Finset.univ.filter fun w : Fin n → F8 => ¬ isGoodF8 δ w).card : ℝ) ≤
      (8 : ℝ) ^ n * (16 * Real.exp (-2 * (n : ℝ) * δ ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsingle : ∀ a : F8,
      ((Finset.univ.filter fun w : Fin n → F8 =>
          δ < |((Finset.univ.filter fun i : Fin n => w i = a).card : ℝ) / (n : ℝ) - 1 / 8|).card : ℝ) ≤
        (8 : ℝ) ^ n * (2 * Real.exp (-2 * (n : ℝ) * δ ^ 2)) := fun a => by
    have hhoeff := hoeffding_bernoulli_prod (α := F8) hn (fun _ => ProbDist.uniform) (fun _ x => decide (x = a)) hδ
    dsimp only at hhoeff
    have hq_eq : ∑ x : F8, (ProbDist.uniform : ProbDist F8).pmf x * (if decide (x = a) = true then (1 : ℝ) else 0) = 1 / 8 := by
      rw [Finset.sum_eq_single a]
      · simp [ProbDist.uniform, card_F8]
      · intro x _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hμ_eq : ∀ w : Fin n → F8, ∏ _j : Fin n, (ProbDist.uniform : ProbDist F8).pmf (w _j) = ((8 : ℝ) ^ n)⁻¹ := fun w => by
      simp [ProbDist.uniform, card_F8, inv_pow]
    have hS_eq : ∀ w : Fin n → F8,
        (∑ j : Fin n, ((if decide (w j = a) = true then (1 : ℝ) else 0) -
          ∑ x : F8, (ProbDist.uniform : ProbDist F8).pmf x * (if decide (x = a) = true then 1 else 0))) =
        (n : ℝ) * (((Finset.univ.filter fun i : Fin n => w i = a).card : ℝ) / (n : ℝ) - 1 / 8) := fun w => by
      simp_rw [hq_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcnt : (∑ j : Fin n, if decide (w j = a) = true then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun i : Fin n => w i = a).card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [show (Finset.univ.filter fun j : Fin n => decide (w j = a) = true) =
            Finset.univ.filter fun i : Fin n => w i = a by ext i; simp [decide_eq_true_eq]]
      rw [hcnt]; field_simp [hn_pos.ne']
    have hfilt_eq : (Finset.univ.filter fun w : Fin n → F8 =>
          δ < |((Finset.univ.filter fun i : Fin n => w i = a).card : ℝ) / (n : ℝ) - 1 / 8|) =
        Finset.univ.filter (fun w : Fin n → F8 => (n : ℝ) * δ <
          |∑ j : Fin n, ((if decide (w j = a) = true then (1 : ℝ) else 0) -
            ∑ x : F8, (ProbDist.uniform : ProbDist F8).pmf x * (if decide (x = a) = true then 1 else 0))|) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS_eq w, abs_mul, abs_of_pos hn_pos]
      exact (mul_lt_mul_iff_right₀ hn_pos).symm
    rw [← hfilt_eq] at hhoeff
    simp_rw [hμ_eq, Finset.sum_const, nsmul_eq_mul] at hhoeff
    have h8_pos : (0 : ℝ) < (8 : ℝ) ^ n := by positivity
    calc ((Finset.univ.filter fun w : Fin n → F8 =>
            δ < |((Finset.univ.filter fun i : Fin n => w i = a).card : ℝ) / (n : ℝ) - 1 / 8|).card : ℝ)
        = (8 : ℝ) ^ n * (((Finset.univ.filter fun w : Fin n → F8 =>
            δ < |((Finset.univ.filter fun i : Fin n => w i = a).card : ℝ) / (n : ℝ) - 1 / 8|).card : ℝ) * ((8 : ℝ) ^ n)⁻¹) := by
          rw [mul_comm ((8 : ℝ) ^ n), mul_assoc, inv_mul_cancel₀ h8_pos.ne', mul_one]
      _ ≤ (8 : ℝ) ^ n * (2 * Real.exp (-2 * (n : ℝ) * δ ^ 2)) :=
          mul_le_mul_of_nonneg_left hhoeff h8_pos.le
  -- Union bound over `a : F8`
  have hsub_all : (Finset.univ.filter fun w : Fin n → F8 => ¬ isGoodF8 δ w) ⊆
      Finset.univ.biUnion (fun a : F8 => Finset.univ.filter fun w : Fin n → F8 =>
        δ < |((Finset.univ.filter fun i : Fin n => w i = a).card : ℝ) / (n : ℝ) - 1 / 8|) := by
    intro w hw
    have hnot := (Finset.mem_filter.mp hw).2
    unfold isGoodF8 at hnot; push Not at hnot
    obtain ⟨a, ha⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ha⟩⟩
  calc ((Finset.univ.filter fun w : Fin n → F8 => ¬ isGoodF8 δ w).card : ℝ)
      ≤ ((Finset.univ.biUnion (fun a : F8 => Finset.univ.filter fun w : Fin n → F8 =>
            δ < |((Finset.univ.filter fun i : Fin n => w i = a).card : ℝ) / (n : ℝ) - 1 / 8|)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_all
    _ ≤ ∑ a : F8, ((Finset.univ.filter fun w : Fin n → F8 =>
          δ < |((Finset.univ.filter fun i : Fin n => w i = a).card : ℝ) / (n : ℝ) - 1 / 8|).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _a : F8, (8 : ℝ) ^ n * (2 * Real.exp (-2 * (n : ℝ) * δ ^ 2)) :=
        Finset.sum_le_sum fun a _ => hsingle a
    _ = (8 : ℝ) ^ n * (16 * Real.exp (-2 * (n : ℝ) * δ ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, card_F8, nsmul_eq_mul]; ring

/-- Existence of a pair of `𝔽₈`-linear generator matrices `(G₁, G₂) : (Fin n → Fin k → F8)²`
    such that every nonzero combined codeword `G₁ u₁ - G₂ u₂` (`(u₁, u₂) ≠ (0, 0)`) is `δ`-balanced. -/
lemma exists_good_F8_pair {n k : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : (8 : ℝ) ^ (2 * k) * (16 * Real.exp (-2 * (n : ℝ) * δ ^ 2)) < 1) :
    ∃ (G₁ G₂ : Fin n → Fin k → F8),
      ∀ u₁ u₂ : Fin k → F8, (u₁, u₂) ≠ (0, 0) →
        isGoodF8 δ (fun i => (∑ j : Fin k, G₁ i j * u₁ j) - (∑ j : Fin k, G₂ i j * u₂ j)) := by
  let M := (Fin n → Fin k → F8) × (Fin n → Fin k → F8)
  have hM_card : (Fintype.card M : ℝ) = (8 : ℝ) ^ (2 * n * k) := by
    have h1 : Fintype.card M = (8 ^ (k * n)) * (8 ^ (k * n)) := by
      simp [M, Fintype.card_prod, Fintype.card_fin, card_F8, pow_mul]
    rw [h1, ← pow_add, show k * n + k * n = 2 * n * k by ring]; push_cast; rfl
  let evalP : (Fin k → F8) × (Fin k → F8) → M → (Fin n → F8) :=
    fun u G i => (∑ j : Fin k, G.1 i j * u.1 j) - (∑ j : Fin k, G.2 i j * u.2 j)
  -- For any `u ≠ (0, 0)`, every fiber of `evalP u` has size `|M| / 8^n`
  have hfiber_le : ∀ u : (Fin k → F8) × (Fin k → F8), u ≠ (0, 0) →
      ((Finset.univ.filter fun G : M => ¬ isGoodF8 δ (evalP u G)).card : ℝ) ≤
        (Fintype.card M : ℝ) * (16 * Real.exp (-2 * (n : ℝ) * δ ^ 2)) := fun u hu => by
    -- `evalP u` is an `F8`-linear map `M →ₗ[F8] (Fin n → F8)` which is surjective
    let L : M →ₗ[F8] (Fin n → F8) :=
      { toFun := evalP u
        map_add' := fun G H => by
          funext i
          change (∑ j : Fin k, (G.1 i j + H.1 i j) * u.1 j) - (∑ j : Fin k, (G.2 i j + H.2 i j) * u.2 j) =
            ((∑ j : Fin k, G.1 i j * u.1 j) - (∑ j : Fin k, G.2 i j * u.2 j)) +
            ((∑ j : Fin k, H.1 i j * u.1 j) - (∑ j : Fin k, H.2 i j * u.2 j))
          simp_rw [add_mul, Finset.sum_add_distrib]; ring
        map_smul' := fun c G => by
          funext i
          change (∑ j : Fin k, (c * G.1 i j) * u.1 j) - (∑ j : Fin k, (c * G.2 i j) * u.2 j) =
            c * ((∑ j : Fin k, G.1 i j * u.1 j) - (∑ j : Fin k, G.2 i j * u.2 j))
          simp_rw [mul_assoc, ← Finset.mul_sum]; ring }
    have hsurj : Function.Surjective L := fun w => by
      by_cases hu1 : u.1 ≠ 0
      · have hex : ∃ j₀ : Fin k, u.1 j₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact hu1 (funext hall)
        obtain ⟨j₀, hj₀⟩ := hex
        refine ⟨(fun i j => if j = j₀ then w i * (u.1 j₀)⁻¹ else 0, fun _ _ => 0), ?_⟩
        funext i; dsimp [L, evalP]
        simp [Finset.sum_ite_eq', hj₀]
      · push Not at hu1
        have hu2 : u.2 ≠ 0 := fun h => hu (Prod.ext hu1 h)
        have hex : ∃ j₀ : Fin k, u.2 j₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact hu2 (funext hall)
        obtain ⟨j₀, hj₀⟩ := hex
        refine ⟨(fun _ _ => 0, fun i j => if j = j₀ then -w i * (u.2 j₀)⁻¹ else 0), ?_⟩
        funext i; dsimp [L, evalP]
        simp [Finset.sum_ite_eq', hj₀]
    have hfib_card : ∀ w : Fin n → F8,
        (Finset.univ.filter fun G : M => L G = w).card = Fintype.card (LinearMap.ker L) := fun w => by
      obtain ⟨Gw, hGw⟩ := hsurj w
      refine Finset.card_bij (fun G hG => ⟨G - Gw, by
          have hLG : L G = w := (Finset.mem_filter.mp hG).2
          simp [LinearMap.mem_ker, map_sub, hLG, hGw]⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro G₁ _ G₂ _ h; exact sub_left_inj.mp (congrArg Subtype.val h)
      · intro ⟨K, hK⟩ _
        refine ⟨K + Gw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [map_add, LinearMap.mem_ker.mp hK, zero_add, hGw]⟩, ?_⟩
        ext <;> simp
    have hker_mul : 8 ^ n * Fintype.card (LinearMap.ker L) = Fintype.card M := by
      have hpart : Fintype.card M = ∑ w : Fin n → F8, (Finset.univ.filter fun G : M => L G = w).card := by
        rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := L) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      simp_rw [hfib_card, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_F8, smul_eq_mul] at hpart
      exact hpart.symm
    have hpart_bad : (Finset.univ.filter fun G : M => ¬ isGoodF8 δ (L G)).card =
        (Finset.univ.filter fun w : Fin n → F8 => ¬ isGoodF8 δ w).card * Fintype.card (LinearMap.ker L) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := L) (t := Finset.univ.filter fun w => ¬ isGoodF8 δ w)
        (fun G hG => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hG).2⟩)]
      have hcongr : ∀ w ∈ Finset.univ.filter (fun w : Fin n → F8 => ¬ isGoodF8 δ w),
          ((Finset.univ.filter fun G : M => ¬ isGoodF8 δ (L G)).filter fun G => L G = w).card =
          Fintype.card (LinearMap.ker L) := fun w hw => by
        rw [← hfib_card w]; congr 1; ext G
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact (Finset.mem_filter.mp hw).2, h⟩⟩
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
    have hker_r : (Fintype.card (LinearMap.ker L) : ℝ) = (Fintype.card M : ℝ) / (8 : ℝ) ^ n := by
      have : ((8 ^ n : ℕ) : ℝ) * (Fintype.card (LinearMap.ker L) : ℝ) = (Fintype.card M : ℝ) := by exact_mod_cast hker_mul
      push_cast at this; field_simp; linarith
    change ((Finset.univ.filter fun G : M => ¬ isGoodF8 δ (L G)).card : ℝ) ≤ _
    rw [hpart_bad, Nat.cast_mul, hker_r]
    calc ((Finset.univ.filter fun w : Fin n → F8 => ¬ isGoodF8 δ w).card : ℝ) * ((Fintype.card M : ℝ) / (8 : ℝ) ^ n)
        ≤ ((8 : ℝ) ^ n * (16 * Real.exp (-2 * (n : ℝ) * δ ^ 2))) * ((Fintype.card M : ℝ) / (8 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_right (card_bad_F8_words_le hn hδ) (by positivity)
      _ = (Fintype.card M : ℝ) * (16 * Real.exp (-2 * (n : ℝ) * δ ^ 2)) := by field_simp
  -- Union bound over all nonzero `u = (u₁, u₂)`
  set Unz : Finset ((Fin k → F8) × (Fin k → F8)) := Finset.univ.filter fun u => u ≠ (0, 0)
  have hUnz_card : (Unz.card : ℝ) ≤ (8 : ℝ) ^ (2 * k) := by
    have hle : Unz.card ≤ Fintype.card ((Fin k → F8) × (Fin k → F8)) := Finset.card_le_univ _
    have htot : Fintype.card ((Fin k → F8) × (Fin k → F8)) = 8 ^ (2 * k) := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card_F8, ← pow_add, two_mul]
    exact_mod_cast hle.trans_eq htot
  have hbad_lt : ((Finset.univ.filter fun G : M => ∃ u ∈ Unz, ¬ isGoodF8 δ (evalP u G)).card : ℝ) <
      (Fintype.card M : ℝ) := by
    have hsub : (Finset.univ.filter fun G : M => ∃ u ∈ Unz, ¬ isGoodF8 δ (evalP u G)) ⊆
        Unz.biUnion (fun u => Finset.univ.filter fun G : M => ¬ isGoodF8 δ (evalP u G)) := by
      intro G hG
      obtain ⟨u, hu, hnot⟩ := (Finset.mem_filter.mp hG).2
      exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ G, hnot⟩⟩
    calc ((Finset.univ.filter fun G : M => ∃ u ∈ Unz, ¬ isGoodF8 δ (evalP u G)).card : ℝ)
        ≤ ((Unz.biUnion (fun u => Finset.univ.filter fun G : M => ¬ isGoodF8 δ (evalP u G))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ u ∈ Unz, ((Finset.univ.filter fun G : M => ¬ isGoodF8 δ (evalP u G)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ Unz, (Fintype.card M : ℝ) * (16 * Real.exp (-2 * (n : ℝ) * δ ^ 2)) :=
          Finset.sum_le_sum fun u hu => hfiber_le u (Finset.mem_filter.mp hu).2
      _ = (Fintype.card M : ℝ) * ((Unz.card : ℝ) * (16 * Real.exp (-2 * (n : ℝ) * δ ^ 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (Fintype.card M : ℝ) * ((8 : ℝ) ^ (2 * k) * (16 * Real.exp (-2 * (n : ℝ) * δ ^ 2))) := by
          gcongr
      _ < (Fintype.card M : ℝ) * 1 := by
          have hM_pos : (0 : ℝ) < (Fintype.card M : ℝ) := by rw [hM_card]; positivity
          exact mul_lt_mul_of_pos_left hsmall hM_pos
      _ = (Fintype.card M : ℝ) := mul_one _
  have hbad_lt_nat : (Finset.univ.filter fun G : M => ∃ u ∈ Unz, ¬ isGoodF8 δ (evalP u G)).card <
      (Finset.univ : Finset M).card := by
    rw [Finset.card_univ]; exact_mod_cast hbad_lt
  obtain ⟨G, _, hG_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt_nat
  refine ⟨G.1, G.2, fun u₁ u₂ hu => ?_⟩
  by_contra hnot
  exact hG_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ G, (u₁, u₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, hnot⟩)

set_option maxHeartbeats 1200000 in
/-- Theorem 5(b) exact `𝔽₈`-linear corner exponent and strict separation from `𝔽₂`-linear corner:
    `E_↗^{𝔽₈-lin}(P_F8) = E₁*(P_F8) = (d_F8 + 6 * e_F8) / 8 < d_F8 / 2 = E_↗^{𝔽₂-lin}(P_F8)`. -/
theorem thm5b_exact_corner :
    swCornerLimit_F8lin P_F8 = (d_F8 + 6 * e_F8) / 8 ∧
    swCornerLimit_F8lin P_F8 = E1Star P_F8 ∧
    swCornerLimit_F8lin P_F8 < swCornerLimit_F2lin P_F8 := by
  have hbdd_F8 : BddAbove {v : ℝ | ∃ R₁ R₂ : ℝ, 0 ≤ R₁ ∧ R₁ < 3 ∧ 0 ≤ R₂ ∧ R₂ < 3 ∧
      v = swErrorExponent_F8lin P_F8 R₁ R₂} :=
    ⟨(d_F8 + 6 * e_F8) / 8, by
      rintro v ⟨R₁, R₂, hR₁0, hR₁lt, hR₂0, _, rfl⟩
      exact thm5b_F8lin_converse hR₁0 hR₁lt hR₂0⟩
  have hconv : swCornerLimit_F8lin P_F8 ≤ (d_F8 + 6 * e_F8) / 8 := by
    unfold swCornerLimit_F8lin
    refine csSup_le ⟨swErrorExponent_F8lin P_F8 0 0, 0, 0, le_rfl, by norm_num, le_rfl, by norm_num, rfl⟩ ?_
    rintro v ⟨R₁, R₂, hR₁0, hR₁lt, hR₂0, _, rfl⟩
    exact thm5b_F8lin_converse hR₁0 hR₁lt hR₂0
  -- Achievability: `(d_F8 + 6 * e_F8) / 8 ≤ swCornerLimit_F8lin P_F8`
  have hach : (d_F8 + 6 * e_F8) / 8 ≤ swCornerLimit_F8lin P_F8 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set c_err := 8 * d_F8 + 1
    have hc_pos : 0 < c_err := by dsimp [c_err]; linarith [d_F8_pos]
    set s := min (1 / 64 : ℝ) ((ε / (2 * c_err)) ^ 2)
    have hs_pos : 0 < s := lt_min (by norm_num) (sq_pos_of_pos (div_pos hε (by positivity)))
    have hsqrt_s_le : Real.sqrt s ≤ 1 / 8 := by
      calc Real.sqrt s ≤ Real.sqrt (1 / 64) := Real.sqrt_le_sqrt (min_le_left _ _)
        _ = 1 / 8 := by rw [show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt_s : Real.sqrt s ≤ ε / (2 * c_err) := by
      calc Real.sqrt s ≤ Real.sqrt ((ε / (2 * c_err)) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = ε / (2 * c_err) := Real.sqrt_sq (by positivity)
    have hs_le_sqrt : s ≤ Real.sqrt s := by
      have h1 : s ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
      calc s = Real.sqrt s * Real.sqrt s := (Real.mul_self_sqrt hs_pos.le).symm
        _ ≤ 1 * Real.sqrt s := mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr h1) (Real.sqrt_nonneg _)
        _ = Real.sqrt s := one_mul _
    have herr_lt : s + 8 * d_F8 * Real.sqrt s < ε := by
      have h1 : (8 * d_F8 + 1) * Real.sqrt s ≤ ε / 2 := by
        have := mul_le_mul_of_nonneg_left hsqrt_s hc_pos.le
        have h2 : c_err * (ε / (2 * c_err)) = ε / 2 := by field_simp [hc_pos.ne']
        linarith
      linarith
    set r := s / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hr_lt3 : r < 3 := by
      have : s ≤ 1 / 64 := min_le_left _ _
      dsimp [r]; linarith
    set E_tgt := (d_F8 + 6 * e_F8) / 8 - s - 8 * d_F8 * Real.sqrt s
    have hE_exp : E_tgt ≤ swErrorExponent_F8lin P_F8 (3 - r) (3 - r) := by
      unfold swErrorExponent_F8lin
      -- `BddAbove` via `thm5b_F8lin_converse` (Wait: `swErrorExponent_F8lin` IS `sSup` of this exact set!)
      -- Prove `BddAbove` directly using `swMinError_le_swMinError_F8lin` and `pmin`?
      -- Even simpler: `swMinError_F8lin ≥ swMinError_F2lin ≥ swMinError`? Let's bound directly via `pmin`!
      have hbdd_e : BddAbove {E : ℝ | ∀ γ > 0, ∃ N : ℕ, ∀ n ≥ N,
          let M₁ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (3 - r))))
          let M₂ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (3 - r))))
          swMinError_F8lin P_F8 n M₁ M₂ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - γ))} := by
        set pmin : ℝ := 1 / 3232
        have hpmin_pos : 0 < pmin := by positivity
        have hpmin_le : ∀ p : G8 × G8, pmin ≤ P_F8.pmf p := fun p => by
          dsimp only [pmin, P_F8, P_Z_F8]; split_ifs <;> norm_num
        refine ⟨-log2 pmin, fun E hE => ?_⟩
        by_contra hgt; push Not at hgt
        set γ := (E - (-log2 pmin)) / 2
        have hγ : 0 < γ := by dsimp [γ]; linarith
        obtain ⟨N₁, hN₁⟩ := hE γ hγ
        have ht_r : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ) * r)) Filter.atTop (nhds 0) := by
          have hb : (2 : ℝ) ^ (-r) < 1 := by
            simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : -r < 0)
          exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hb).congr fun n => by
            rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp ht_r 1 zero_lt_one
        set n := max N₁ (max N₂ 1)
        have hn_pos : 0 < n := by omega
        have h1 := hN₁ n (le_max_left _ _)
        have hr_lt1 : (2 : ℝ) ^ (-(n : ℝ) * r) < 1 := by
          have := hN₂ n (le_trans (le_max_left _ _) (le_max_right _ _))
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
        set M₁ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (3 - r))))
        have hM1_lt : M₁ < 8 ^ n := by
          have hM1_le : (M₁ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (3 - r)) := by
            dsimp only [M₁]; rw [Nat.cast_max, Nat.cast_one]
            exact max_le (Real.one_le_rpow one_le_two (by nlinarith)) (Nat.floor_le (by positivity))
          have h8n : ((8 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ ((n : ℝ) * 3) := by
            push_cast; rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
              ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
          have hlt_r : (M₁ : ℝ) < ((8 ^ n : ℕ) : ℝ) := by
            rw [h8n]
            calc (M₁ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (3 - r)) := hM1_le
              _ = (2 : ℝ) ^ (-(n : ℝ) * r) * (2 : ℝ) ^ ((n : ℝ) * 3) := by
                  rw [← Real.rpow_add two_pos]; congr 1; ring
              _ < 1 * (2 : ℝ) ^ ((n : ℝ) * 3) := mul_lt_mul_of_pos_right hr_lt1 (by positivity)
              _ = _ := one_mul _
          exact_mod_cast hlt_r
        have hpe_ge : pmin ^ n ≤ swMinError_F8lin P_F8 n M₁ M₁ := by
          unfold swMinError_F8lin
          refine le_csInf ⟨∑ x : Fin n → G8, ∑ y : Fin n → G8, if ((0, 0) : (Fin n → G8) × (Fin n → G8)) ≠ (x, y) then prodProb P_F8 x y else 0,
            0, 0, fun _ => Fin.elim0, fun _ => Fin.elim0, fun _ => (0, 0),
            by simp only [M₁, pow_zero]; exact le_max_left _ _, by simp only [M₁, pow_zero]; exact le_max_left _ _,
            ⟨fun _ _ => funext fun i => Fin.elim0 i, fun _ _ => funext fun i => Fin.elim0 i⟩,
            ⟨fun _ _ => funext fun i => Fin.elim0 i, fun _ _ => funext fun i => Fin.elim0 i⟩, rfl⟩ ?_
          rintro _ ⟨m₁, m₂, f, g, d, hm₁, hm₂, _, _, rfl⟩
          have hcard_lt : Fintype.card (Fin m₁ → G8) < Fintype.card (Fin n → G8) := by
            simp only [Fintype.card_fun, Fintype.card_fin, card_G8]
            exact lt_of_le_of_lt hm₁ hM1_lt
          obtain ⟨x₁, x₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
          have herr : d (f x₁, g 0) ≠ (x₁, 0) ∨ d (f x₂, g 0) ≠ (x₂, 0) := by
            by_contra h; push Not at h
            have h12 : (x₁, (0 : Fin n → G8)) = (x₂, 0) := h.1.symm.trans ((congrArg (fun m => d (m, g 0)) hfeq).trans h.2)
            exact hne (congrArg Prod.fst h12)
          obtain ⟨x₀, herr0⟩ : ∃ x₀ : Fin n → G8, d (f x₀, g 0) ≠ (x₀, 0) :=
            herr.elim (fun h => ⟨x₁, h⟩) (fun h => ⟨x₂, h⟩)
          have hge1 : prodProb P_F8 x₀ 0 ≤ ∑ y : Fin n → G8, if d (f x₀, g y) ≠ (x₀, y) then prodProb P_F8 x₀ y else 0 := by
            calc prodProb P_F8 x₀ 0 = if d (f x₀, g 0) ≠ (x₀, 0) then prodProb P_F8 x₀ 0 else 0 := (if_pos herr0).symm
              _ ≤ _ := Finset.single_le_sum (f := fun y => if d (f x₀, g y) ≠ (x₀, y) then prodProb P_F8 x₀ y else 0)
                  (fun y _ => by split_ifs; exact prodProb_nonneg _ _ _; exact le_rfl) (Finset.mem_univ 0)
          have hge2 := le_trans hge1 (Finset.single_le_sum
            (f := fun x => ∑ y : Fin n → G8, if d (f x, g y) ≠ (x, y) then prodProb P_F8 x y else 0)
            (fun x _ => Finset.sum_nonneg fun y _ => by split_ifs; exact prodProb_nonneg _ _ _; exact le_rfl)
            (Finset.mem_univ x₀))
          have hprod_ge : pmin ^ n ≤ prodProb P_F8 x₀ 0 := by
            unfold prodProb
            calc pmin ^ n = ∏ _i : Fin n, pmin := by simp
              _ ≤ ∏ i : Fin n, P_F8.pmf (x₀ i, (0 : Fin n → G8) i) := by gcongr with i; exact hpmin_le _
          exact le_trans hprod_ge hge2
        have hle := le_trans hpe_ge h1
        have hpmin_eq : pmin ^ n = (2 : ℝ) ^ ((n : ℝ) * log2 pmin) := by
          conv_lhs => rw [← Real.rpow_natCast, ← two_rpow_log2 hpmin_pos, ← Real.rpow_mul two_pos.le, mul_comm]
        rw [hpmin_eq] at hle
        have hexp := (Real.rpow_le_rpow_left_iff one_lt_two).mp hle
        have hn_pos_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have : log2 pmin ≤ -(E - γ) := by nlinarith
        dsimp [γ] at this; linarith
      refine le_csSup hbdd_e fun γ hγ => ?_
      -- Use `δ = (Real.sqrt s) / 2`? Wait: we need `8^(2k) * 16 * exp(-2 n δ^2) < 1`!
      -- With `k = ⌈n * r / 3 + 2⌉`, `8^(2k) = 2^(6k) ≤ 2^(2 n r + 18) = 2^(n s + 18) < exp(n s + 18)`!
      -- With `δ = Real.sqrt s`, `exp(-2 n δ^2) = exp(-2 n s)`!
      -- So `8^(2k) * 16 * exp(-2 n s) ≤ 16 * 2^18 * exp(-n s) → 0`!
      have ht_small : Filter.Tendsto (fun n : ℕ => (16 * (2 : ℝ) ^ (18 : ℝ)) * Real.exp (-(n : ℝ) * s)) Filter.atTop (nhds 0) := by
        have hb : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hb).const_mul (16 * (2 : ℝ) ^ (18 : ℝ))
        rw [mul_zero] at h0
        exact h0.congr fun n => by rw [← Real.exp_nat_mul]; congr 2; ring
      have ht_g : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (18 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * γ)) Filter.atTop (nhds 0) := by
        have hb : (2 : ℝ) ^ (-γ) < 1 := by
          simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : -γ < 0)
        have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hb).const_mul ((2 : ℝ) ^ (18 : ℝ))
        rw [mul_zero] at h0
        exact h0.congr fun n => by rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 2; ring
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ht_small 1 zero_lt_one
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp ht_g 1 zero_lt_one
      set N₃ := Nat.ceil (10 / (1 - r / 3)) + 10
      refine ⟨max N₁ (max N₂ N₃), fun n hn => ?_⟩
      have hn_ge1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
      have hn_ge2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      have hn_ge3 : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
      have hn_pos : 0 < n := by omega
      have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      set k := Nat.ceil ((n : ℝ) * r / 3 + 2)
      have hk_lt : (k : ℝ) < (n : ℝ) * r / 3 + 3 := by
        linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (n : ℝ) * r / 3 + 2)]
      have hk_le_n : k ≤ n := by
        have h1 : (n : ℝ) * (1 - r / 3) ≥ 10 := by
          have hden : 0 < 1 - r / 3 := by linarith
          have hn_ge : 10 / (1 - r / 3) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_add_right _ 10) hn_ge3)
          exact (div_le_iff₀ hden).mp hn_ge
        have : (k : ℝ) < (n : ℝ) := by linarith
        exact_mod_cast this.le
      have hsmall : (8 : ℝ) ^ (2 * k) * (16 * Real.exp (-2 * (n : ℝ) * (Real.sqrt s) ^ 2)) < 1 := by
        have hsq : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs_pos.le
        rw [hsq]
        have h82k : (8 : ℝ) ^ (2 * k) ≤ (2 : ℝ) ^ (18 : ℝ) * Real.exp ((n : ℝ) * s) := by
          have hln2 : Real.log 2 ≤ 1 :=
            (Real.log_le_iff_le_exp two_pos).mpr (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
          have h2ns : (2 : ℝ) ^ ((n : ℝ) * s) ≤ Real.exp ((n : ℝ) * s) := by
            rw [Real.rpow_def_of_pos two_pos]
            have hns_pos : 0 < (n : ℝ) * s := mul_pos hn_pos_r hs_pos
            exact Real.exp_le_exp.mpr (by nlinarith)
          calc (8 : ℝ) ^ (2 * k)
              = (2 : ℝ) ^ (6 * (k : ℝ)) := by
                  rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
                  congr 1; push_cast; ring
            _ ≤ (2 : ℝ) ^ (18 + (n : ℝ) * s) := by
                  apply Real.rpow_le_rpow_of_exponent_le one_le_two
                  dsimp [r] at hk_lt; linarith
            _ = (2 : ℝ) ^ (18 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * s) := Real.rpow_add two_pos _ _
            _ ≤ (2 : ℝ) ^ (18 : ℝ) * Real.exp ((n : ℝ) * s) := mul_le_mul_of_nonneg_left h2ns (by positivity)
        have hlt1 : (16 * (2 : ℝ) ^ (18 : ℝ)) * Real.exp (-(n : ℝ) * s) < 1 := by
          have := hN₁ n hn_ge1
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
        calc (8 : ℝ) ^ (2 * k) * (16 * Real.exp (-2 * (n : ℝ) * s))
            ≤ ((2 : ℝ) ^ (18 : ℝ) * Real.exp ((n : ℝ) * s)) * (16 * Real.exp (-2 * (n : ℝ) * s)) :=
              mul_le_mul_of_nonneg_right h82k (by positivity)
          _ = (16 * (2 : ℝ) ^ (18 : ℝ)) * (Real.exp ((n : ℝ) * s) * Real.exp (-2 * (n : ℝ) * s)) := by ring
          _ = (16 * (2 : ℝ) ^ (18 : ℝ)) * Real.exp (-(n : ℝ) * s) := by
              rw [← Real.exp_add]; congr 2; ring
          _ < 1 := hlt1
      obtain ⟨G₁, G₂, hG_good⟩ := exists_good_F8_pair hn_pos (Real.sqrt_pos.mpr hs_pos) hsmall
      -- Construct `𝔽₈`-linear maps `G₁L, G₂L : (Fin k → F8) →ₗ[F8] (Fin n → F8)` and take their images as kernels
      let G₁L : (Fin k → F8) →ₗ[F8] (Fin n → F8) :=
        { toFun := fun u i => ∑ j : Fin k, G₁ i j * u j
          map_add' := fun u v => by funext i; simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c u => by
            funext i; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring }
      let G₂L : (Fin k → F8) →ₗ[F8] (Fin n → F8) :=
        { toFun := fun u i => ∑ j : Fin k, G₂ i j * u j
          map_add' := fun u v => by funext i; simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c u => by
            funext i; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring }
      -- Both `G₁L` and `G₂L` are injective since `isGoodF8 (√s)` with `√s ≤ 1/8` implies nonzero (actually wait: `√s < 1/8`!)
      -- Wait: `s ≤ 1/64` gives `√s ≤ 1/8`, so for `a ≠ 0`, `count(a) / n ≥ 1/8 - √s` might be `0` if `√s = 1/8`!
      -- Use `1/100` instead of `1/64`? No, check: `count(0) / n ≤ 1/8 + 1/8 = 1/4 < 1`, so `w ≠ 0` ALWAYS!
      have hgood_ne0 : ∀ w : Fin n → F8, isGoodF8 (Real.sqrt s) w → w ≠ 0 := fun w hw h0 => by
        have h0c := hw 0
        have hcnt : (Finset.univ.filter fun i : Fin n => w i = 0).card = n := by
          rw [h0]; simp
        rw [hcnt, div_self hn_pos_r.ne'] at h0c
        have : (7 / 8 : ℝ) ≤ Real.sqrt s := by
          have := le_abs_self ((1 : ℝ) - 1 / 8); linarith
        linarith [hsqrt_s_le]
      have hG₁_inj : Function.Injective G₁L := fun u v huv => by
        by_contra hne
        have hsub : G₁L (u - v) = 0 := by rw [map_sub, huv, sub_self]
        have hgood := hG_good (u - v) 0 (by intro h; exact hne (sub_eq_zero.mp (congrArg Prod.fst h)))
        have hw : (fun i => (∑ j : Fin k, G₁ i j * (u - v) j) - (∑ j : Fin k, G₂ i j * (0 : Fin k → F8) j)) = G₁L (u - v) := by
          funext i; simp [G₁L]
        rw [hw] at hgood
        exact hgood_ne0 _ hgood hsub
      have hG₂_inj : Function.Injective G₂L := fun u v huv => by
        by_contra hne
        have hsub : G₂L (u - v) = 0 := by rw [map_sub, huv, sub_self]
        have hgood := hG_good 0 (u - v) (by intro h; exact hne (sub_eq_zero.mp (congrArg Prod.snd h)))
        have hw : (fun i => (∑ j : Fin k, G₁ i j * (0 : Fin k → F8) j) - (∑ j : Fin k, G₂ i j * (u - v) j)) = -G₂L (u - v) := by
          funext i; simp [G₂L]
        rw [hw] at hgood
        exact hgood_ne0 _ hgood (by rw [hsub, neg_zero])
      obtain ⟨m₁, f₁L, hm₁_card, hf₁_ker⟩ := exists_linear_encoder_with_ker (LinearMap.range G₁L)
      obtain ⟨m₂, f₂L, hm₂_card, hf₂_ker⟩ := exists_linear_encoder_with_ker (LinearMap.range G₂L)
      have hcard_D1 : Fintype.card (LinearMap.range G₁L) = 8 ^ k := by
        rw [Fintype.card_congr (Equiv.ofBijective (fun u => (⟨G₁L u, ⟨u, rfl⟩⟩ : LinearMap.range G₁L))
          ⟨fun u v h => hG₁_inj (congrArg Subtype.val h), fun ⟨y, u, hu⟩ => ⟨u, Subtype.ext hu⟩⟩).symm,
          Fintype.card_fun, Fintype.card_fin, card_F8]
      have hcard_D2 : Fintype.card (LinearMap.range G₂L) = 8 ^ k := by
        rw [Fintype.card_congr (Equiv.ofBijective (fun u => (⟨G₂L u, ⟨u, rfl⟩⟩ : LinearMap.range G₂L))
          ⟨fun u v h => hG₂_inj (congrArg Subtype.val h), fun ⟨y, u, hu⟩ => ⟨u, Subtype.ext hu⟩⟩).symm,
          Fintype.card_fun, Fintype.card_fin, card_F8]
      have hm₁_eq : m₁ = n - k := by
        rw [card_F8, Fintype.card_fun, Fintype.card_fin, card_F8, Fintype.card_eq_nat_card] at hm₁_card
        rw [Fintype.card_eq_nat_card] at hcard_D1
        have hD1 : 8 ^ m₁ * 8 ^ k = 8 ^ n := by rw [← hcard_D1]; exact hm₁_card
        rw [← pow_add] at hD1
        have hadd : m₁ + k = n := Nat.pow_right_injective (by norm_num : 2 ≤ 8) hD1
        omega
      have hm₂_eq : m₂ = n - k := by
        rw [card_F8, Fintype.card_fun, Fintype.card_fin, card_F8, Fintype.card_eq_nat_card] at hm₂_card
        rw [Fintype.card_eq_nat_card] at hcard_D2
        have hD2 : 8 ^ m₂ * 8 ^ k = 8 ^ n := by rw [← hcard_D2]; exact hm₂_card
        rw [← pow_add] at hD2
        have hadd : m₂ + k = n := Nat.pow_right_injective (by norm_num : 2 ≤ 8) hD2
        omega
      -- Check rate constraints `8^{m₁} ≤ M₁` and `8^{m₂} ≤ M₁`
      set M₁ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (3 - r))))
      have h8m_le : 8 ^ (n - k) ≤ M₁ := by
        refine le_trans ?_ (le_max_right _ _)
        apply Nat.le_floor
        have hk_ge : (n : ℝ) * r / 3 + 2 ≤ (k : ℝ) := Nat.le_ceil _
        calc ((8 ^ (n - k) : ℕ) : ℝ)
            = (2 : ℝ) ^ (3 * ((n - k : ℕ) : ℝ)) := by
                push_cast; rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
                  ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
          _ ≤ (2 : ℝ) ^ ((n : ℝ) * (3 - r)) := by
                apply Real.rpow_le_rpow_of_exponent_le one_le_two
                rw [Nat.cast_sub hk_le_n]; linarith
      -- Convert `f₁L, f₂L` to `G8`-valued `𝔽₈`-linear encoders `f₁, f₂`
      let f₁ : (Fin n → G8) → (Fin m₁ → G8) := fun x j => (f₁L (fun i => ⟨x i⟩) j).val
      let f₂ : (Fin n → G8) → (Fin m₂ → G8) := fun y j => (f₂L (fun i => ⟨y i⟩) j).val
      have hf₁_lin : IsF8Linear f₁ :=
        ⟨fun x x' => by
          funext j; dsimp [f₁]
          have h := congrFun (map_add f₁L (fun i => ⟨x i⟩) (fun i => ⟨x' i⟩)) j
          exact congrArg F8.val h,
         fun c x => by
          funext j; dsimp [f₁]
          have h := congrFun (map_smul f₁L (⟨c⟩ : F8) (fun i => ⟨x i⟩)) j
          exact congrArg F8.val h⟩
      have hf₂_lin : IsF8Linear f₂ :=
        ⟨fun x x' => by
          funext j; dsimp [f₂]
          have h := congrFun (map_add f₂L (fun i => ⟨x i⟩) (fun i => ⟨x' i⟩)) j
          exact congrArg F8.val h,
         fun c x => by
          funext j; dsimp [f₂]
          have h := congrFun (map_smul f₂L (⟨c⟩ : F8) (fun i => ⟨x i⟩)) j
          exact congrArg F8.val h⟩
      -- Apply MAP decoder via `swCodeError_mapDecoder_le`
      let e1 : (Fin m₁ → G8) ≃ Fin (8 ^ m₁) := Fintype.equivFinOfCardEq (by
        rw [Fintype.card_fun, Fintype.card_fin, card_G8])
      let e2 : (Fin m₂ → G8) ≃ Fin (8 ^ m₂) := Fintype.equivFinOfCardEq (by
        rw [Fintype.card_fun, Fintype.card_fin, card_G8])
      let d_map : (Fin m₁ → G8) × (Fin m₂ → G8) → (Fin n → G8) × (Fin n → G8) :=
        fun ⟨a, b⟩ => swMapDecoder P_F8 (e1 ∘ f₁) (e2 ∘ f₂) (e1 a, e2 b)
      have hinf_le : swMinError_F8lin P_F8 n M₁ M₁ ≤
          ∑ x : Fin n → G8, ∑ y : Fin n → G8, if d_map (f₁ x, f₂ y) ≠ (x, y) then prodProb P_F8 x y else 0 := by
        unfold swMinError_F8lin
        refine csInf_le ⟨0, by rintro _ ⟨_, _, _, _, _, _, _, _, _, rfl⟩; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact prodProb_nonneg _ _ _; exact le_rfl⟩
          ⟨m₁, m₂, f₁, f₂, d_map, by rw [hm₁_eq]; exact h8m_le, by rw [hm₂_eq]; exact h8m_le, hf₁_lin, hf₂_lin, rfl⟩
      have hmap : (∑ x : Fin n → G8, ∑ y : Fin n → G8, if d_map (f₁ x, f₂ y) ≠ (x, y) then prodProb P_F8 x y else 0) ≤
          ∑ x : Fin n → G8, ∑ y : Fin n → G8,
            ∑ x' ∈ Finset.univ.filter (fun x' => f₁ x' = f₁ x),
            ∑ y' ∈ Finset.univ.filter (fun y' => f₂ y' = f₂ y),
              if (x', y') ≠ (x, y) then Real.sqrt (prodProb P_F8 x y * prodProb P_F8 x' y') else 0 := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        by_cases herr : d_map (f₁ x, f₂ y) ≠ (x, y)
        · rw [if_pos herr]
          let rect : Finset ((Fin n → G8) × (Fin n → G8)) :=
            Finset.univ.filter fun xy => (e1 ∘ f₁) xy.1 = (e1 ∘ f₁) x ∧ (e2 ∘ f₂) xy.2 = (e2 ∘ f₂) y
          have hrect_ne : rect.Nonempty := ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
          have hz_eq : d_map (f₁ x, f₂ y) =
              Classical.choose (Finset.exists_max_image rect (fun xy => prodProb P_F8 xy.1 xy.2) hrect_ne) := by
            dsimp only [d_map, swMapDecoder]; exact dif_pos hrect_ne
          have hz_spec := Classical.choose_spec (Finset.exists_max_image rect (fun xy => prodProb P_F8 xy.1 xy.2) hrect_ne)
          set z := d_map (f₁ x, f₂ y)
          have hz_mem_rect : z ∈ rect := hz_eq ▸ hz_spec.1
          have hz_bin : f₁ z.1 = f₁ x ∧ f₂ z.2 = f₂ y := by
            have h1 := (Finset.mem_filter.mp hz_mem_rect).2
            exact ⟨e1.injective h1.1, e2.injective h1.2⟩
          have hz_ge : prodProb P_F8 x y ≤ prodProb P_F8 z.1 z.2 := by
            have hmax := hz_spec.2 (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩)
            rw [← hz_eq] at hmax; exact hmax
          have hsq_le : prodProb P_F8 x y ≤ Real.sqrt (prodProb P_F8 x y * prodProb P_F8 z.1 z.2) :=
            le_sqrt_mul_of_le (prodProb_nonneg P_F8 x y) hz_ge
          have hmem_x : z.1 ∈ Finset.univ.filter (fun x' => f₁ x' = f₁ x) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_bin.1⟩
          have hmem_y : z.2 ∈ Finset.univ.filter (fun y' => f₂ y' = f₂ y) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_bin.2⟩
          have hz_ne_pair : (z.1, z.2) ≠ (x, y) := herr
          calc prodProb P_F8 x y
              ≤ if (z.1, z.2) ≠ (x, y) then Real.sqrt (prodProb P_F8 x y * prodProb P_F8 z.1 z.2) else 0 := by
                rw [if_pos hz_ne_pair]; exact hsq_le
            _ ≤ ∑ y' ∈ Finset.univ.filter (fun y' => f₂ y' = f₂ y),
                  if (z.1, y') ≠ (x, y) then Real.sqrt (prodProb P_F8 x y * prodProb P_F8 z.1 y') else 0 :=
                Finset.single_le_sum (f := fun y' => if (z.1, y') ≠ (x, y) then Real.sqrt (prodProb P_F8 x y * prodProb P_F8 z.1 y') else 0)
                  (fun y' _ => by split_ifs; exact Real.sqrt_nonneg _; exact le_rfl) hmem_y
            _ ≤ ∑ x' ∈ Finset.univ.filter (fun x' => f₁ x' = f₁ x),
                ∑ y' ∈ Finset.univ.filter (fun y' => f₂ y' = f₂ y),
                  if (x', y') ≠ (x, y) then Real.sqrt (prodProb P_F8 x y * prodProb P_F8 x' y') else 0 :=
                Finset.single_le_sum (f := fun x' => ∑ y' ∈ Finset.univ.filter (fun y' => f₂ y' = f₂ y),
                  if (x', y') ≠ (x, y) then Real.sqrt (prodProb P_F8 x y * prodProb P_F8 x' y') else 0)
                  (fun x' _ => Finset.sum_nonneg fun y' _ => by split_ifs; exact Real.sqrt_nonneg _; exact le_rfl) hmem_x
        · rw [if_neg herr]
          exact Finset.sum_nonneg fun x' _ => Finset.sum_nonneg fun y' _ => by split_ifs; exact Real.sqrt_nonneg _; exact le_rfl
      -- Parameterize `f₁ x' = f₁ x` by `u₁ : Fin k → F8` (`x' = x + G₁L u₁`) and `f₂ y' = f₂ y` by `u₂ : Fin k → F8` (`y' = y + G₂L u₂`)
      have hparam_x : ∀ x : Fin n → G8,
          (Finset.univ.filter fun x' : Fin n → G8 => f₁ x' = f₁ x) =
          Finset.univ.image (fun u₁ : Fin k → F8 => x + fun i => (G₁L u₁ i).val) := fun x => by
        ext x'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hfeq
          have hsub0 : f₁L (fun i => ⟨x' i - x i⟩) = 0 := by
            have h1 : f₁ (x' - x) = 0 := by
              have hadd := hf₁_lin.1 (x' - x) x
              rw [sub_add_cancel] at hadd
              have : f₁ (x' - x) + f₁ x = 0 + f₁ x := by rw [← hadd, hfeq, zero_add]
              exact add_right_cancel this
            funext j; apply F8.ext; exact congrFun h1 j
          obtain ⟨u₁, hu₁⟩ := (hf₁_ker _).mp hsub0
          refine ⟨u₁, ?_⟩
          funext i
          have hi := congrArg F8.val (congrFun hu₁ i)
          dsimp at hi
          rw [Pi.add_apply, hi]; exact add_sub_cancel (x i) (x' i)
        · rintro ⟨u₁, rfl⟩
          have hker0 : f₁L (G₁L u₁) = 0 := (hf₁_ker (G₁L u₁)).mpr ⟨u₁, rfl⟩
          have hker_g : f₁ (fun i => (G₁L u₁ i).val) = 0 := by
            funext j; exact congrArg F8.val (congrFun hker0 j)
          rw [hf₁_lin.1, hker_g, add_zero]
      have hparam_y : ∀ y : Fin n → G8,
          (Finset.univ.filter fun y' : Fin n → G8 => f₂ y' = f₂ y) =
          Finset.univ.image (fun u₂ : Fin k → F8 => y + fun i => (G₂L u₂ i).val) := fun y => by
        ext y'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hfeq
          have hsub0 : f₂L (fun i => ⟨y' i - y i⟩) = 0 := by
            have h1 : f₂ (y' - y) = 0 := by
              have hadd := hf₂_lin.1 (y' - y) y
              rw [sub_add_cancel] at hadd
              have : f₂ (y' - y) + f₂ y = 0 + f₂ y := by rw [← hadd, hfeq, zero_add]
              exact add_right_cancel this
            funext j; apply F8.ext; exact congrFun h1 j
          obtain ⟨u₂, hu₂⟩ := (hf₂_ker _).mp hsub0
          refine ⟨u₂, ?_⟩
          funext i
          have hi := congrArg F8.val (congrFun hu₂ i)
          dsimp at hi
          rw [Pi.add_apply, hi]; exact add_sub_cancel _ _
        · rintro ⟨u₂, rfl⟩
          have hker0 : f₂L (G₂L u₂) = 0 := (hf₂_ker (G₂L u₂)).mpr ⟨u₂, rfl⟩
          have hker_g : f₂ (fun i => (G₂L u₂ i).val) = 0 := by
            funext j; exact congrArg F8.val (congrFun hker0 j)
          rw [hf₂_lin.1, hker_g, add_zero]
      -- Bound the sum over `(u₁, u₂) ≠ (0, 0)` using `hG_good`
      have hpair_bhatt : ∀ u₁ u₂ : Fin k → F8, (u₁, u₂) ≠ (0, 0) →
          (∑ x : Fin n → G8, ∑ y : Fin n → G8,
            Real.sqrt (prodProb P_F8 x y * prodProb P_F8 (x + fun i => (G₁L u₁ i).val) (y + fun i => (G₂L u₂ i).val))) ≤
            (2 : ℝ) ^ (-(n : ℝ) * ((d_F8 + 6 * e_F8) / 8 - 8 * d_F8 * Real.sqrt s)) := fun u₁ u₂ hu => by
        let w : Fin n → F8 := fun i => (∑ j : Fin k, G₁ i j * u₁ j) - (∑ j : Fin k, G₂ i j * u₂ j)
        have hw_good : isGoodF8 (Real.sqrt s) w := hG_good u₁ u₂ hu
        -- Factor the sum over `(x, y)` coordinate-by-coordinate
        have hfac : (∑ x : Fin n → G8, ∑ y : Fin n → G8,
            Real.sqrt (prodProb P_F8 x y * prodProb P_F8 (x + fun i => (G₁L u₁ i).val) (y + fun i => (G₂L u₂ i).val))) =
            ∏ i : Fin n, (2 : ℝ) ^ (-dB_F8 (w i).val) := by
          have hprod_xy : ∀ x y : Fin n → G8,
              Real.sqrt (prodProb P_F8 x y * prodProb P_F8 (x + fun i => (G₁L u₁ i).val) (y + fun i => (G₂L u₂ i).val)) =
              ∏ i : Fin n, Real.sqrt (P_F8.pmf (x i, y i) * P_F8.pmf (x i + (G₁L u₁ i).val, y i + (G₂L u₂ i).val)) := fun x y => by
            unfold prodProb
            rw [← Finset.prod_mul_distrib, Real.sqrt_prod Finset.univ (fun i _ => mul_nonneg (P_F8.nonneg _) (P_F8.nonneg _))]
            rfl
          simp_rw [hprod_xy]
          let ePair : (Fin n → G8) × (Fin n → G8) ≃ (Fin n → G8 × G8) :=
            ⟨fun xy i => (xy.1 i, xy.2 i), fun z => (fun i => (z i).1, fun i => (z i).2), fun ⟨_, _⟩ => rfl, fun _ => rfl⟩
          rw [← Fintype.sum_prod_type', Fintype.sum_equiv ePair
            (fun xy : (Fin n → G8) × (Fin n → G8) => ∏ i : Fin n, Real.sqrt (P_F8.pmf (xy.1 i, xy.2 i) * P_F8.pmf (xy.1 i + (G₁L u₁ i).val, xy.2 i + (G₂L u₂ i).val)))
            (fun z : Fin n → G8 × G8 => ∏ i : Fin n, Real.sqrt (P_F8.pmf (z i) * P_F8.pmf ((z i).1 + (G₁L u₁ i).val, (z i).2 + (G₂L u₂ i).val)))
            (fun _ => rfl)]
          rw [(Fintype.prod_sum (fun i (ab : G8 × G8) =>
            Real.sqrt (P_F8.pmf ab * P_F8.pmf (ab.1 + (G₁L u₁ i).val, ab.2 + (G₂L u₂ i).val)))).symm]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Fintype.sum_prod_type]
          have hinner : ∀ x : G8, ∑ y : G8, Real.sqrt (P_F8.pmf (x, y) * P_F8.pmf (x + (G₁L u₁ i).val, y + (G₂L u₂ i).val)) =
              (1 / 8 : ℝ) * (2 : ℝ) ^ (-dB_F8 (w i).val) := fun x => by
            have hstep : ∀ y : G8,
                Real.sqrt (P_F8.pmf (x, y) * P_F8.pmf (x + (G₁L u₁ i).val, y + (G₂L u₂ i).val)) =
                (1 / 8 : ℝ) * Real.sqrt (P_Z_F8.pmf (y - x) * P_Z_F8.pmf ((y - x) + (w i).val)) := fun y => by
              dsimp only [P_F8]
              have hsub_eq : (y + (G₂L u₂ i).val) - (x + (G₁L u₁ i).val) = (y - x) + (w i).val := by
                have hchar2 : ∀ a : G8, -a = a := fun a => by funext k; exact CharTwo.neg_eq (a k)
                have hw_val : (w i).val = (G₁L u₁ i).val - (G₂L u₂ i).val := rfl
                rw [hw_val, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, hchar2, hchar2, hchar2]
                abel
              rw [hsub_eq]
              have hmul : ((1 / 8 : ℝ) * P_Z_F8.pmf (y - x)) * ((1 / 8 : ℝ) * P_Z_F8.pmf ((y - x) + (w i).val)) =
                  (1 / 8 : ℝ) ^ 2 * (P_Z_F8.pmf (y - x) * P_Z_F8.pmf ((y - x) + (w i).val)) := by ring
              rw [hmul, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
            simp_rw [hstep, ← Finset.mul_sum]
            rw [Fintype.sum_equiv (Equiv.subRight x)
              (fun y : G8 => Real.sqrt (P_Z_F8.pmf (y - x) * P_Z_F8.pmf (y - x + (w i).val)))
              (fun z => Real.sqrt (P_Z_F8.pmf z * P_Z_F8.pmf (z + (w i).val)))
              (fun _ => rfl), bhatt_P_F8_shift]
            dsimp [dB_F8, d_F8, e_F8]
            split_ifs
            · simp
            · rw [Real.rpow_neg two_pos.le, two_rpow_log2 (by norm_num : (0 : ℝ) < 101 / 20)]; norm_num
            · rw [Real.rpow_neg two_pos.le, two_rpow_log2 (by norm_num : (0 : ℝ) < 202 / 121)]; norm_num
          simp_rw [hinner, Finset.sum_const, Finset.card_univ]
          have h8 : Fintype.card G8 = 8 := by decide
          rw [h8, nsmul_eq_mul]; ring
        rw [hfac, ← Real.rpow_sum_of_pos two_pos, Finset.sum_neg_distrib]
        apply Real.rpow_le_rpow_of_exponent_le one_le_two
        -- Lower-bound `∑ i, dB_F8 (w i).val` using `hw_good`
        have hsum_dB : (n : ℝ) * ((d_F8 + 6 * e_F8) / 8 - 8 * d_F8 * Real.sqrt s) ≤ ∑ i : Fin n, dB_F8 (w i).val := by
          have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n)))
            (t := (Finset.univ : Finset F8)) (g := w) (fun _ _ => Finset.mem_univ _) (fun i => dB_F8 (w i).val)
          rw [← hfib]
          have hterm : ∀ a : F8,
              (n : ℝ) * (1 / 8 - Real.sqrt s) * dB_F8 a.val ≤
                ∑ i ∈ Finset.univ.filter (fun i : Fin n => w i = a), dB_F8 (w i).val := fun a => by
            have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => w i = a), dB_F8 (w i).val =
                ((Finset.univ.filter (fun i : Fin n => w i = a)).card : ℝ) * dB_F8 a.val := by
              rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]), Finset.sum_const, nsmul_eq_mul]
            rw [h1]
            have hcnt_ge : (n : ℝ) * (1 / 8 - Real.sqrt s) ≤ ((Finset.univ.filter (fun i : Fin n => w i = a)).card : ℝ) := by
              have ha := hw_good a
              rw [abs_le] at ha
              have := (le_div_iff₀ hn_pos_r).mp (by linarith : 1 / 8 - Real.sqrt s ≤ ((Finset.univ.filter fun i : Fin n => w i = a).card : ℝ) / (n : ℝ))
              linarith
            exact mul_le_mul_of_nonneg_right hcnt_ge (dB_F8_nonneg _)
          calc (n : ℝ) * ((d_F8 + 6 * e_F8) / 8 - 8 * d_F8 * Real.sqrt s)
              ≤ (n : ℝ) * (1 / 8 - Real.sqrt s) * (d_F8 + 6 * e_F8) := by
                  have hle8 : d_F8 + 6 * e_F8 ≤ 8 * d_F8 := by linarith [thm5_d_gt_2e, e_F8_pos, d_F8_pos]
                  have hns : 0 ≤ (n : ℝ) * Real.sqrt s := mul_nonneg hn_pos_r.le (Real.sqrt_nonneg s)
                  nlinarith
            _ = ∑ a : F8, (n : ℝ) * (1 / 8 - Real.sqrt s) * dB_F8 a.val := by
                  rw [← Finset.mul_sum,
                    Fintype.sum_equiv ⟨F8.val, F8.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩ (fun a : F8 => dB_F8 a.val) dB_F8 (fun _ => rfl),
                    sum_dB_F8]
            _ ≤ ∑ a : F8, ∑ i ∈ Finset.univ.filter (fun i : Fin n => w i = a), dB_F8 (w i).val :=
                  Finset.sum_le_sum fun a _ => hterm a
        linarith
      -- Sum over all `(u₁, u₂) ≠ (0, 0)`
      have hmap_le : (∑ x : Fin n → G8, ∑ y : Fin n → G8,
            ∑ x' ∈ Finset.univ.filter (fun x' => f₁ x' = f₁ x),
            ∑ y' ∈ Finset.univ.filter (fun y' => f₂ y' = f₂ y),
              if (x', y') ≠ (x, y) then Real.sqrt (prodProb P_F8 x y * prodProb P_F8 x' y') else 0) ≤
          (8 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (-(n : ℝ) * ((d_F8 + 6 * e_F8) / 8 - 8 * d_F8 * Real.sqrt s)) := by
        have hrew : ∀ x y : Fin n → G8,
            (∑ x' ∈ Finset.univ.filter (fun x' => f₁ x' = f₁ x),
             ∑ y' ∈ Finset.univ.filter (fun y' => f₂ y' = f₂ y),
               if (x', y') ≠ (x, y) then Real.sqrt (prodProb P_F8 x y * prodProb P_F8 x' y') else 0) =
            ∑ u₁ : Fin k → F8, ∑ u₂ : Fin k → F8,
              if (u₁, u₂) ≠ (0, 0) then
                Real.sqrt (prodProb P_F8 x y * prodProb P_F8 (x + fun i => (G₁L u₁ i).val) (y + fun i => (G₂L u₂ i).val))
              else 0 := fun x y => by
          rw [hparam_x x, hparam_y y]
          have hinj1 : Set.InjOn (fun u₁ : Fin k → F8 => x + fun i => (G₁L u₁ i).val) (Finset.univ : Finset (Fin k → F8)) := by
            intro u₁ _ v₁ _ heq
            have h1 : (fun i => (G₁L u₁ i).val) = (fun i => (G₁L v₁ i).val) := add_left_cancel heq
            exact hG₁_inj (funext fun i => F8.ext (congrFun h1 i))
          have hinj2 : Set.InjOn (fun u₂ : Fin k → F8 => y + fun i => (G₂L u₂ i).val) (Finset.univ : Finset (Fin k → F8)) := by
            intro u₂ _ v₂ _ heq
            have h1 : (fun i => (G₂L u₂ i).val) = (fun i => (G₂L v₂ i).val) := add_left_cancel heq
            exact hG₂_inj (funext fun i => F8.ext (congrFun h1 i))
          rw [Finset.sum_image hinj1]
          refine Finset.sum_congr rfl fun u₁ _ => ?_
          rw [Finset.sum_image hinj2]
          refine Finset.sum_congr rfl fun u₂ _ => ?_
          have hiff : ((x + fun i => (G₁L u₁ i).val, y + fun i => (G₂L u₂ i).val) ≠ (x, y)) ↔ ((u₁, u₂) ≠ (0, 0)) := by
            rw [ne_eq, ne_eq, not_iff_not, Prod.mk.injEq, Prod.mk.injEq]
            constructor
            · rintro ⟨hx, hy⟩
              have h1 : (fun i => (G₁L u₁ i).val) = 0 := by simpa using hx
              have h2 : (fun i => (G₂L u₂ i).val) = 0 := by simpa using hy
              exact ⟨hG₁_inj (by rw [map_zero]; funext i; exact F8.ext (congrFun h1 i)),
                     hG₂_inj (by rw [map_zero]; funext i; exact F8.ext (congrFun h2 i))⟩
            · rintro ⟨rfl, rfl⟩
              simp only [map_zero, Pi.zero_apply]
              change x + (fun _ => (0 : G8)) = x ∧ y + (fun _ => (0 : G8)) = y
              exact ⟨add_zero x, add_zero y⟩
          by_cases hu : (u₁, u₂) ≠ (0, 0)
          · rw [if_pos (hiff.mpr hu), if_pos hu]
          · rw [if_neg (mt hiff.mp hu), if_neg hu]
        simp_rw [hrew]
        have hswap : (∑ u₁ : Fin k → F8, ∑ x : Fin n → G8, ∑ y : Fin n → G8, ∑ u₂ : Fin k → F8,
              if (u₁, u₂) ≠ (0, 0) then
                Real.sqrt (prodProb P_F8 x y * prodProb P_F8 (x + fun i => (G₁L u₁ i).val) (y + fun i => (G₂L u₂ i).val))
              else 0) =
            ∑ u₁ : Fin k → F8, ∑ u₂ : Fin k → F8,
              if (u₁, u₂) ≠ (0, 0) then
                ∑ x : Fin n → G8, ∑ y : Fin n → G8,
                  Real.sqrt (prodProb P_F8 x y * prodProb P_F8 (x + fun i => (G₁L u₁ i).val) (y + fun i => (G₂L u₂ i).val))
              else 0 := by
          refine Finset.sum_congr rfl fun u₁ _ => ?_
          have h1 : ∀ x : Fin n → G8,
              (∑ y : Fin n → G8, ∑ u₂ : Fin k → F8,
                if (u₁, u₂) ≠ (0, 0) then
                  Real.sqrt (prodProb P_F8 x y * prodProb P_F8 (x + fun i => (G₁L u₁ i).val) (y + fun i => (G₂L u₂ i).val))
                else 0) =
              ∑ u₂ : Fin k → F8, ∑ y : Fin n → G8,
                if (u₁, u₂) ≠ (0, 0) then
                  Real.sqrt (prodProb P_F8 x y * prodProb P_F8 (x + fun i => (G₁L u₁ i).val) (y + fun i => (G₂L u₂ i).val))
                else 0 := fun _ => Finset.sum_comm
          simp_rw [h1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u₂ _ => ?_
          by_cases hu : (u₁, u₂) ≠ (0, 0)
          · simp [hu]
          · simp [hu]
        have hcomm1 : (∑ x : Fin n → G8, ∑ y : Fin n → G8, ∑ u₁ : Fin k → F8, ∑ u₂ : Fin k → F8,
              if (u₁, u₂) ≠ (0, 0) then
                Real.sqrt (prodProb P_F8 x y * prodProb P_F8 (x + fun i => (G₁L u₁ i).val) (y + fun i => (G₂L u₂ i).val))
              else 0) =
            ∑ u₁ : Fin k → F8, ∑ x : Fin n → G8, ∑ y : Fin n → G8, ∑ u₂ : Fin k → F8,
              if (u₁, u₂) ≠ (0, 0) then
                Real.sqrt (prodProb P_F8 x y * prodProb P_F8 (x + fun i => (G₁L u₁ i).val) (y + fun i => (G₂L u₂ i).val))
              else 0 := by
          have hinner : ∀ x : Fin n → G8,
              (∑ y : Fin n → G8, ∑ u₁ : Fin k → F8, ∑ u₂ : Fin k → F8,
                if (u₁, u₂) ≠ (0, 0) then
                  Real.sqrt (prodProb P_F8 x y * prodProb P_F8 (x + fun i => (G₁L u₁ i).val) (y + fun i => (G₂L u₂ i).val))
                else 0) =
              ∑ u₁ : Fin k → F8, ∑ y : Fin n → G8, ∑ u₂ : Fin k → F8,
                if (u₁, u₂) ≠ (0, 0) then
                  Real.sqrt (prodProb P_F8 x y * prodProb P_F8 (x + fun i => (G₁L u₁ i).val) (y + fun i => (G₂L u₂ i).val))
                else 0 := fun _ => Finset.sum_comm
          simp_rw [hinner]; exact Finset.sum_comm
        rw [hcomm1, hswap]
        have hle_sum :
            (∑ u₁ : Fin k → F8, ∑ u₂ : Fin k → F8,
              if (u₁, u₂) ≠ (0, 0) then
                ∑ x : Fin n → G8, ∑ y : Fin n → G8,
                  Real.sqrt (prodProb P_F8 x y * prodProb P_F8 (x + fun i => (G₁L u₁ i).val) (y + fun i => (G₂L u₂ i).val))
              else 0) ≤
            ∑ _u₁ : Fin k → F8, ∑ _u₂ : Fin k → F8,
              (2 : ℝ) ^ (-(n : ℝ) * ((d_F8 + 6 * e_F8) / 8 - 8 * d_F8 * Real.sqrt s)) :=
          Finset.sum_le_sum fun u₁ _ => Finset.sum_le_sum fun u₂ _ => by
            split_ifs with hu
            · exact hpair_bhatt u₁ u₂ hu
            · positivity
        refine le_trans hle_sum (le_of_eq ?_)
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_F8, nsmul_eq_mul]
        push_cast; rw [← mul_assoc, ← pow_add, two_mul]
      have h82k_le : (8 : ℝ) ^ (2 * k) ≤ (2 : ℝ) ^ (18 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * s) := by
        calc (8 : ℝ) ^ (2 * k)
            = (2 : ℝ) ^ (6 * (k : ℝ)) := by
                rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
                congr 1; push_cast; ring
          _ ≤ (2 : ℝ) ^ (18 + (n : ℝ) * s) := by
                apply Real.rpow_le_rpow_of_exponent_le one_le_two
                dsimp [r] at hk_lt; linarith
          _ = (2 : ℝ) ^ (18 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * s) := Real.rpow_add two_pos _ _
      have hg_le1 : (2 : ℝ) ^ (18 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * γ) ≤ 1 := by
        have := hN₂ n hn_ge2
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this; exact this.le
      calc swMinError_F8lin P_F8 n M₁ M₁
          ≤ (8 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (-(n : ℝ) * ((d_F8 + 6 * e_F8) / 8 - 8 * d_F8 * Real.sqrt s)) :=
            le_trans hinf_le (le_trans hmap hmap_le)
        _ ≤ ((2 : ℝ) ^ (18 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * s)) *
              (2 : ℝ) ^ (-(n : ℝ) * ((d_F8 + 6 * e_F8) / 8 - 8 * d_F8 * Real.sqrt s)) :=
            mul_le_mul_of_nonneg_right h82k_le (by positivity)
        _ = ((2 : ℝ) ^ (18 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * γ)) * (2 : ℝ) ^ (-(n : ℝ) * (E_tgt - γ)) := by
            rw [mul_assoc ((2 : ℝ) ^ (18 : ℝ)), mul_assoc ((2 : ℝ) ^ (18 : ℝ))]
            congr 1
            rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
            congr 1; dsimp only [E_tgt]; ring
        _ ≤ 1 * (2 : ℝ) ^ (-(n : ℝ) * (E_tgt - γ)) := mul_le_mul_of_nonneg_right hg_le1 (by positivity)
        _ = (2 : ℝ) ^ (-(n : ℝ) * (E_tgt - γ)) := one_mul _
    have hle_cor : swErrorExponent_F8lin P_F8 (3 - r) (3 - r) ≤ swCornerLimit_F8lin P_F8 :=
      le_csSup hbdd_F8 ⟨3 - r, 3 - r, by linarith, by linarith, by linarith, by linarith, rfl⟩
    dsimp only [E_tgt] at hE_exp; linarith
  have heq : swCornerLimit_F8lin P_F8 = (d_F8 + 6 * e_F8) / 8 := le_antisymm hconv hach
  have hlt : (d_F8 + 6 * e_F8) / 8 < d_F8 / 2 := by linarith [thm5_d_gt_2e]
  exact ⟨heq, heq.trans E1Star_P_F8.symm, by rw [heq, thm5a_exact_corner.2]; exact hlt⟩

/-- **Theorem 5 (Finite-deficit strict-rate separation):**
    For all `r₁, r₂ > 0` with `s = r₁ + r₂ < 1`,
    `E_SW^{𝔽₂-lin}(P_F8, 3 - r₁, 3 - r₂) - E_SW^{𝔽₈-lin}(P_F8, 3 - r₁, 3 - r₂) ≥ 3(d - 2e)/8 - s - d √s`. -/
theorem thm5_finite_deficit_separation {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hs : r₁ + r₂ < 1) :
    3 * (d_F8 - 2 * e_F8) / 8 - (r₁ + r₂) - d_F8 * Real.sqrt (r₁ + r₂) ≤
      swErrorExponent_F2lin P_F8 (3 - r₁) (3 - r₂) -
        swErrorExponent_F8lin P_F8 (3 - r₁) (3 - r₂) := by
  have h1 := thm5a_F2lin_deficit hr₁ hr₂ hs
  have h2 := thm5b_F8lin_converse (R₁ := 3 - r₁) (R₂ := 3 - r₂) (by linarith) (by linarith) (by linarith)
  linarith

/-! ### Classical Corner Exponents of `P_F8`: `E_r(3, 3) = e_F8` and `E_sp(3, 3) = d_F8` -/

/-- Classical random-binning and sphere-packing exponents of `P_F8` at the corner `(3, 3)`. -/
theorem thm5_classical_corner :
    swRandomBinningExp P_F8 (log2 (Fintype.card G8 : ℝ)) (log2 (Fintype.card G8 : ℝ)) = e_F8 ∧
    swSpherePackingExp P_F8 (log2 (Fintype.card G8 : ℝ)) (log2 (Fintype.card G8 : ℝ)) = d_F8 := by
  have hcard8 : Fintype.card G8 = 8 := by decide
  have hcardS : (Finset.univ.filter fun z : G8 => inS8 z = true).card = 4 := by decide
  have hcardNS : (Finset.univ.filter fun z : G8 => ¬ inS8 z = true).card = 4 := by decide
  have hsum_sqrt_Z : ∑ z : G8, Real.sqrt (P_Z_F8.pmf z) = 44 / Real.sqrt 404 := by
    have hterm : ∀ z : G8, Real.sqrt (P_Z_F8.pmf z) =
        if inS8 z = true then 10 / Real.sqrt 404 else 1 / Real.sqrt 404 := fun z => by
      dsimp only [P_Z_F8]
      split_ifs
      · rw [Real.sqrt_div (by norm_num), show Real.sqrt 100 = 10 by
          rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      · rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, hcardS, hcardNS]
    ring
  have hsqrt404_pos : 0 < Real.sqrt 404 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt8_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_P : ∀ x y : G8, Real.sqrt (P_F8.pmf (x, y)) = (1 / Real.sqrt 8) * Real.sqrt (P_Z_F8.pmf (y - x)) := fun x y => by
    dsimp only [P_F8]
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one]
  -- Random-binning corner via `prop_classical_corner_Er`
  have hEr : swRandomBinningExp P_F8 (log2 (Fintype.card G8 : ℝ)) (log2 (Fintype.card G8 : ℝ)) = e_F8 := by
    rw [prop_classical_corner_Er P_F8 P_F8_pos]
    have hrow : ∀ y : G8, (∑ x : G8, Real.sqrt (P_F8.pmf (x, y))) ^ 2 = 121 / 202 := fun y => by
      simp_rw [hsqrt_P, ← Finset.mul_sum]
      rw [Fintype.sum_equiv (Equiv.subLeft y) (fun x => Real.sqrt (P_Z_F8.pmf (y - x))) (fun z => Real.sqrt (P_Z_F8.pmf z)) (fun _ => rfl), hsum_sqrt_Z]
      rw [mul_pow, div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    have hcol : ∀ x : G8, (∑ y : G8, Real.sqrt (P_F8.pmf (x, y))) ^ 2 = 121 / 202 := fun x => by
      simp_rw [hsqrt_P, ← Finset.mul_sum]
      rw [Fintype.sum_equiv (Equiv.subRight x) (fun y => Real.sqrt (P_Z_F8.pmf (y - x))) (fun z => Real.sqrt (P_Z_F8.pmf z)) (fun _ => rfl), hsum_sqrt_Z]
      rw [mul_pow, div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    have htot_sq : (∑ xy : G8 × G8, Real.sqrt (P_F8.pmf xy)) ^ 2 = 8 * (121 / 202 : ℝ) * 8 := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ x : G8, ∑ y : G8, Real.sqrt (P_F8.pmf (x, y)) = (1 / Real.sqrt 8) * (44 / Real.sqrt 404) := fun x => by
        simp_rw [hsqrt_P, ← Finset.mul_sum]
        rw [Fintype.sum_equiv (Equiv.subRight x) (fun y => Real.sqrt (P_Z_F8.pmf (y - x))) (fun z => Real.sqrt (P_Z_F8.pmf z)) (fun _ => rfl), hsum_sqrt_Z]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, hcard8, nsmul_eq_mul]
      rw [mul_pow, mul_pow, div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    have ht1 : log2 (Fintype.card G8 : ℝ) - log2 (∑ y : G8, (∑ x : G8, Real.sqrt (P_F8.pmf (x, y))) ^ 2) = e_F8 := by
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, hcard8, nsmul_eq_mul]
      rw [← log2_div (by norm_num) (by norm_num)]; unfold e_F8; congr 1; norm_num
    have ht2 : log2 (Fintype.card G8 : ℝ) - log2 (∑ x : G8, (∑ y : G8, Real.sqrt (P_F8.pmf (x, y))) ^ 2) = e_F8 := by
      simp_rw [hcol, Finset.sum_const, Finset.card_univ, hcard8, nsmul_eq_mul]
      rw [← log2_div (by norm_num) (by norm_num)]; unfold e_F8; congr 1; norm_num
    have ht3 : log2 ((Fintype.card G8 : ℝ) * (Fintype.card G8 : ℝ)) -
        2 * log2 (∑ xy : G8 × G8, Real.sqrt (P_F8.pmf xy)) = e_F8 := by
      have hsum_pos : 0 < ∑ xy : G8 × G8, Real.sqrt (P_F8.pmf xy) :=
        Finset.sum_pos (fun xy _ => Real.sqrt_pos.mpr (P_F8_pos xy.1 xy.2)) Finset.univ_nonempty
      rw [show (2 : ℝ) * log2 (∑ xy : G8 × G8, Real.sqrt (P_F8.pmf xy)) =
          log2 ((∑ xy : G8 × G8, Real.sqrt (P_F8.pmf xy)) ^ (2 : ℕ)) by rw [sq, log2_mul hsum_pos hsum_pos]; ring,
        htot_sq, hcard8, ← log2_div (by norm_num) (by norm_num)]
      unfold e_F8; congr 1; norm_num
    rw [ht1, ht2, ht3, min_self, min_self]
  -- Sphere-packing corner via `prop_classical_corner_Esp`
  have hEsp : swSpherePackingExp P_F8 (log2 (Fintype.card G8 : ℝ)) (log2 (Fintype.card G8 : ℝ)) = d_F8 := by
    rw [prop_classical_corner_Esp P_F8 P_F8_pos]
    have hprod_Z : ∏ z : G8, P_Z_F8.pmf z = (10 / 404 : ℝ) ^ 8 := by
      have h1 : ∀ z : G8, P_Z_F8.pmf z = if inS8 z = true then (100 / 404 : ℝ) else (1 / 404 : ℝ) := fun _ => rfl
      simp_rw [h1, Finset.prod_ite, Finset.prod_const, hcardS, hcardNS]
      norm_num
    have hprod_row : ∀ y : G8, (∏ x : G8, P_F8.pmf (x, y)) ^ ((1 : ℝ) / (Fintype.card G8 : ℝ)) = 10 / (8 * 404) := fun y => by
      have hfac : ∏ x : G8, P_F8.pmf (x, y) = (1 / 8 : ℝ) ^ 8 * ∏ z : G8, P_Z_F8.pmf z := by
        dsimp only [P_F8]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard8]
        congr 1
        exact Fintype.prod_equiv (Equiv.subLeft y) _ P_Z_F8.pmf (fun _ => rfl)
      rw [hfac, hprod_Z, ← mul_pow, hcard8]
      push_cast; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hprod_col : ∀ x : G8, (∏ y : G8, P_F8.pmf (x, y)) ^ ((1 : ℝ) / (Fintype.card G8 : ℝ)) = 10 / (8 * 404) := fun x => by
      have hfac : ∏ y : G8, P_F8.pmf (x, y) = (1 / 8 : ℝ) ^ 8 * ∏ z : G8, P_Z_F8.pmf z := by
        dsimp only [P_F8]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard8]
        congr 1
        exact Fintype.prod_equiv (Equiv.subRight x) _ P_Z_F8.pmf (fun _ => rfl)
      rw [hfac, hprod_Z, ← mul_pow, hcard8]
      push_cast; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have ht1 : -log2 ((Fintype.card G8 : ℝ) * ∑ y : G8, (∏ x : G8, P_F8.pmf (x, y)) ^ ((1 : ℝ) / (Fintype.card G8 : ℝ))) = d_F8 := by
      simp_rw [hprod_row, Finset.sum_const, Finset.card_univ, hcard8, nsmul_eq_mul]
      push_cast
      have hval : (8 : ℝ) * (8 * (10 / (8 * 404))) = (101 / 20 : ℝ)⁻¹ := by norm_num
      rw [hval]; unfold d_F8 log2; rw [Real.log_inv, neg_div, neg_neg]
    have ht2 : -log2 ((Fintype.card G8 : ℝ) * ∑ x : G8, (∏ y : G8, P_F8.pmf (x, y)) ^ ((1 : ℝ) / (Fintype.card G8 : ℝ))) = d_F8 := by
      simp_rw [hprod_col, Finset.sum_const, Finset.card_univ, hcard8, nsmul_eq_mul]
      push_cast
      have hval : (8 : ℝ) * (8 * (10 / (8 * 404))) = (101 / 20 : ℝ)⁻¹ := by norm_num
      rw [hval]; unfold d_F8 log2; rw [Real.log_inv, neg_div, neg_neg]
    have ht3 : klDivergence (ProbDist.uniform : ProbDist (G8 × G8)) P_F8 = d_F8 := by
      unfold klDivergence ProbDist.uniform
      rw [Fintype.sum_prod_type]
      have hcard64 : (Fintype.card (G8 × G8) : ℝ) = 64 := by rw [Fintype.card_prod, hcard8]; norm_num
      simp_rw [hcard64]
      have hinner : ∀ x : G8,
          ∑ y : G8, (if (1 / 64 : ℝ) ≤ 0 then 0 else (1 / 64 : ℝ) * log2 ((1 / 64 : ℝ) / P_F8.pmf (x, y))) =
            (1 / 8 : ℝ) * d_F8 := fun x => by
        have hstep : ∀ y : G8,
            (if (1 / 64 : ℝ) ≤ 0 then 0 else (1 / 64 : ℝ) * log2 ((1 / 64 : ℝ) / P_F8.pmf (x, y))) =
            (1 / 64 : ℝ) * log2 ((1 / 8 : ℝ) / P_Z_F8.pmf (y - x)) := fun y => by
          rw [if_neg (by norm_num)]; dsimp only [P_F8]; congr 2; field_simp; ring
        simp_rw [hstep, ← Finset.mul_sum]
        rw [Fintype.sum_equiv (Equiv.subRight x)
          (fun y => log2 ((1 / 8 : ℝ) / P_Z_F8.pmf (y - x)))
          (fun z => log2 ((1 / 8 : ℝ) / P_Z_F8.pmf z)) (fun _ => rfl)]
        have hsum_z : ∑ z : G8, log2 ((1 / 8 : ℝ) / P_Z_F8.pmf z) = 8 * d_F8 := by
          have hterm : ∀ z : G8, log2 ((1 / 8 : ℝ) / P_Z_F8.pmf z) =
              if inS8 z = true then log2 (404 / 800) else log2 (404 / 8) := fun z => by
            dsimp only [P_Z_F8]; split_ifs <;> (congr 1; norm_num)
          simp_rw [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, hcardS, hcardNS]
          push_cast
          have hcomb : (4 : ℝ) * log2 (404 / 800) + 4 * log2 (404 / 8) = 4 * log2 ((404 / 800) * (404 / 8)) := by
            rw [log2_mul (by norm_num) (by norm_num)]; ring
          rw [hcomb, show (404 / 800 : ℝ) * (404 / 8) = (101 / 20 : ℝ) * (101 / 20 : ℝ) by norm_num,
            log2_mul (by norm_num) (by norm_num)]
          unfold d_F8; ring
        rw [hsum_z]; ring
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, hcard8, nsmul_eq_mul]; ring
    rw [ht1, ht2, ht3, min_self, min_self]
  exact ⟨hEr, hEsp⟩

end InfoTheory.PaperProofs.SlepianWolfHighRateCorner

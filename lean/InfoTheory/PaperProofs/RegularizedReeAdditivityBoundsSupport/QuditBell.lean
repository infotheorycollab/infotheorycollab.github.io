import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.Core
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.PrivacyMult
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ZMod.Basic

/-!
# Conjugation Obstruction for Qudit Bell-Diagonal States (Proposition 1)

Proves Proposition 1 (`prop:qudit-bell`) of `regularized-ree-additivity-bounds`:
for `d ≥ 3` and any qudit Bell-diagonal state `r = ∑_{a,b} p_{a,b} |Φ_{a,b}⟩⟨Φ_{a,b}|`:
- (a) `r` is eligible via the bilateral Weyl twirl `T_Weyl`;
- (b) `conjMat |Φ_{a,b}⟩⟨Φ_{a,b}| = |Φ_{a,-b}⟩⟨Φ_{a,-b}|` and
      `conjMat r = (C ⊗ C) (F r F) (C ⊗ C)ᴴ` for the local real orthogonal unitary `C|k⟩ = |-k⟩`;
- (c) whenever `p(0,0)`, `p(1,0)`, `p(0,1)` each have multiplicity `1`, there exist no local
      unitaries `U_A, U_B ∈ U(d)` satisfying `(U_A ⊗ U_B) r (U_A ⊗ U_B)ᴴ = conjMat r`.
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

section QuditBell

/-- Primitive `d`-th root of unity `ω = exp(2πi / d)`. -/
noncomputable def weylOmega (d : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))

/-- Cyclic shift operator `X |k⟩ = |k + 1 mod d⟩` on `ZMod d` (with `[NeZero d]`). -/
def weylX (d : ℕ) [NeZero d] : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.of fun i j => if i = j + 1 then 1 else 0

/-- Clock operator `Z |k⟩ = ω^k |k⟩` on `ZMod d`. -/
noncomputable def weylZ (d : ℕ) [NeZero d] : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.diagonal fun k => weylOmega d ^ k.val

/-- Generalized Weyl unitary `W_{a,b} = X^a Z^b` on `ZMod d`. -/
noncomputable def weylOp (d : ℕ) [NeZero d] (a b : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.of fun i j => if i = j + a then weylOmega d ^ (b.val * j.val) else 0

/-- Generalized Bell basis vector `|Φ_{a,b}⟩ = d^{-1/2} ∑_k ω^{b k} |k + a, k⟩`. -/
noncomputable def quditBellVec (d : ℕ) [NeZero d] (a b : ZMod d) : ZMod d × ZMod d → ℂ :=
  fun p =>
    if p.1 = p.2 + a then
      ((Real.sqrt (d : ℝ))⁻¹ : ℂ) * weylOmega d ^ (b.val * p.2.val)
    else 0

/-- Generalized Bell projection `|Φ_{a,b}⟩⟨Φ_{a,b}|`. -/
noncomputable def quditBellProj (d : ℕ) [NeZero d] (a b : ZMod d) :
    Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ :=
  outerProd (quditBellVec d a b)

/-- Qudit Bell-diagonal state `r = ∑_{a,b} p(a,b) |Φ_{a,b}⟩⟨Φ_{a,b}|`. -/
noncomputable def quditBellDiag (d : ℕ) [NeZero d] (p : ZMod d × ZMod d → ℝ) :
    Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ :=
  ∑ ab : ZMod d × ZMod d, (p ab : ℂ) • quditBellProj d ab.1 ab.2

/-- Local real orthogonal negation unitary `C |k⟩ = |-k⟩` on `ZMod d`. -/
def negationUnitary (d : ℕ) [NeZero d] : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.of fun i j => if i = -j then 1 else 0

/-- Swap operator `F |i, j⟩ = |j, i⟩` on `I × I`. -/
def swapOp (I : Type*) [DecidableEq I] : Matrix (I × I) (I × I) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-! ### Basic Root-of-Unity and Weyl Algebra Lemmas -/

lemma weylOmega_pow_d (d : ℕ) [NeZero d] : weylOmega d ^ d = 1 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [weylOmega, ← Complex.exp_nat_mul]
  have h : (d : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hd]
  rw [h, Complex.exp_two_pi_mul_I]

lemma weylOmega_pow_mod (d : ℕ) [NeZero d] (n : ℕ) :
    weylOmega d ^ (n % d) = weylOmega d ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n d, pow_add, pow_mul, weylOmega_pow_d, one_pow, one_mul]

lemma weylOmega_pow_zmod_add (d : ℕ) [NeZero d] (x y : ZMod d) :
    weylOmega d ^ (x + y).val = weylOmega d ^ x.val * weylOmega d ^ y.val := by
  rw [ZMod.val_add, weylOmega_pow_mod, pow_add]

lemma weylOmega_pow_zmod_mul (d : ℕ) [NeZero d] (x y : ZMod d) :
    weylOmega d ^ (x * y).val = weylOmega d ^ (x.val * y.val) := by
  rw [ZMod.val_mul, weylOmega_pow_mod]

lemma weylOmega_norm (d : ℕ) : ‖weylOmega d‖ = 1 := by
  rw [weylOmega, show (2 * Real.pi * Complex.I / (d : ℂ)) =
    ((2 * Real.pi / d : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma weylOmega_star (d : ℕ) [NeZero d] (k : ℕ) :
    star (weylOmega d ^ k) = weylOmega d ^ (d - k % d) := by
  have hd : 0 < d := NeZero.pos d
  have hmod : k % d < d := Nat.mod_lt k hd
  have hprod : weylOmega d ^ k * weylOmega d ^ (d - k % d) = 1 := by
    rw [← weylOmega_pow_mod d k, ← pow_add, Nat.add_sub_of_le (le_of_lt hmod), weylOmega_pow_d]
  have hunit : star (weylOmega d ^ k) * weylOmega d ^ k = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow,
      weylOmega_norm, one_pow, one_pow, Complex.ofReal_one]
  calc star (weylOmega d ^ k) = star (weylOmega d ^ k) * (weylOmega d ^ k * weylOmega d ^ (d - k % d)) := by
        rw [hprod, mul_one]
    _ = (star (weylOmega d ^ k) * weylOmega d ^ k) * weylOmega d ^ (d - k % d) := by ring
    _ = weylOmega d ^ (d - k % d) := by rw [hunit, one_mul]

lemma weylOmega_star_zmod (d : ℕ) [NeZero d] (x : ZMod d) :
    star (weylOmega d ^ x.val) = weylOmega d ^ (-x).val := by
  rw [weylOmega_star, Nat.mod_eq_of_lt (ZMod.val_lt x)]
  by_cases hx : x = 0
  · subst hx; simp [weylOmega_pow_d]
  · rw [ZMod.neg_val, if_neg hx]

lemma weylOmega_sq_ne_one (d : ℕ) (hd : 3 ≤ d) : weylOmega d ^ 2 ≠ 1 := by
  intro h
  rw [weylOmega, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  have h1 : (2 : ℂ) = (k : ℂ) * (d : ℂ) := by
    have h2 : 2 * (2 * Real.pi * Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I) * (d : ℂ) := by
      have := congrArg (· * (d : ℂ)) hk
      have hdiv : ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ)) * (d : ℂ) =
          2 * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hd0]
      rw [hdiv] at this
      exact this
    apply mul_left_cancel₀ h2piI
    calc (2 * Real.pi * Complex.I) * 2 = 2 * (2 * Real.pi * Complex.I) := by ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) * (d : ℂ) := h2
      _ = (2 * Real.pi * Complex.I) * ((k : ℂ) * (d : ℂ)) := by ring
  have hint : (2 : ℤ) = k * (d : ℤ) := by exact_mod_cast h1
  have habs : |k| * (d : ℤ) = 2 := by
    have := congrArg abs hint
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ d)] at this
    simpa using this.symm
  have hk0 : k ≠ 0 := by intro h0; rw [h0, abs_zero, zero_mul] at habs; omega
  have hk1 : 1 ≤ |k| := Int.one_le_abs hk0
  nlinarith

lemma sum_weylOmega_zmod (d : ℕ) [NeZero d] (a : ZMod d) :
    ∑ c : ZMod d, weylOmega d ^ (a * c).val = if a = 0 then (d : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha; simp [ZMod.card]
  · rw [if_neg ha]
    have hne : weylOmega d ^ a.val ≠ 1 := by
      intro h1
      rw [weylOmega, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
      have hval : (a.val : ℂ) = (k : ℂ) * (d : ℂ) := by
        apply mul_left_cancel₀ h2piI
        have := congrArg (· * (d : ℂ)) hk
        have hdiv : (a.val : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ)) * (d : ℂ) =
            (2 * Real.pi * Complex.I) * (a.val : ℂ) := by field_simp [hd0]
        rw [hdiv] at this
        calc (2 * Real.pi * Complex.I) * (a.val : ℂ)
            = (k : ℂ) * (2 * Real.pi * Complex.I) * (d : ℂ) := this
          _ = (2 * Real.pi * Complex.I) * ((k : ℂ) * (d : ℂ)) := by ring
      have hint : (a.val : ℤ) = k * (d : ℤ) := by exact_mod_cast hval
      have hlt : a.val < d := ZMod.val_lt a
      have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha ((ZMod.val_eq_zero a).mp h0))
      have hkpos : 0 < k := by nlinarith
      have hk1 : 1 ≤ k := by omega
      nlinarith
    have hshift : weylOmega d ^ a.val * ∑ c : ZMod d, weylOmega d ^ (a * c).val =
        ∑ c : ZMod d, weylOmega d ^ (a * c).val := by
      rw [Finset.mul_sum]
      calc ∑ c : ZMod d, weylOmega d ^ a.val * weylOmega d ^ (a * c).val
          = ∑ c : ZMod d, weylOmega d ^ (a * (c + 1)).val := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [mul_add, mul_one, weylOmega_pow_zmod_add, mul_comm]
        _ = ∑ c : ZMod d, weylOmega d ^ (a * c).val :=
            Equiv.sum_comp (Equiv.addRight (1 : ZMod d)) (fun c : ZMod d => weylOmega d ^ (a * c).val)
    have hsub : (weylOmega d ^ a.val - 1) * ∑ c : ZMod d, weylOmega d ^ (a * c).val = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

lemma weylOp_unitary (d : ℕ) [NeZero d] (a b : ZMod d) :
    (weylOp d a b)ᴴ * weylOp d a b = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, weylOp, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (i + a)]
  · by_cases h : i = j
    · subst h
      simp only [↓reduceIte]
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow,
        weylOmega_norm, one_pow, one_pow, Complex.ofReal_one]
    · have hne : i + a ≠ j + a := fun heq => h (add_right_cancel heq)
      simp [hne, h]
  · intro k _ hk; simp [hk]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma quditBellVec_orthonormal (d : ℕ) [NeZero d] (a b a' b' : ZMod d) :
    star (quditBellVec d a b) ⬝ᵥ quditBellVec d a' b' = if (a, b) = (a', b') then 1 else 0 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp only [dotProduct, Pi.star_apply, quditBellVec, Fintype.sum_prod_type]
  by_cases ha : a = a'
  · subst ha
    have hsum : (∑ x : ZMod d, ∑ y : ZMod d,
        star (if x = y + a then ((Real.sqrt (d : ℝ))⁻¹ : ℂ) * weylOmega d ^ (b.val * y.val) else 0) *
        (if x = y + a then ((Real.sqrt (d : ℝ))⁻¹ : ℂ) * weylOmega d ^ (b'.val * y.val) else 0)) =
        ((d : ℂ)⁻¹) * ∑ y : ZMod d, weylOmega d ^ ((b' - b) * y).val := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single (y + a)]
      · simp only [↓reduceIte, star_mul']
        have hsqrt : star (((Real.sqrt (d : ℝ))⁻¹ : ℂ)) * (((Real.sqrt (d : ℝ))⁻¹ : ℂ)) = (d : ℂ)⁻¹ := by
          rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← Complex.ofReal_inv,
            ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd_pos.le,
            Complex.ofReal_inv, Complex.ofReal_natCast]
        have hpow : star (weylOmega d ^ (b.val * y.val)) * weylOmega d ^ (b'.val * y.val) =
            weylOmega d ^ ((b' - b) * y).val := by
          rw [← weylOmega_pow_zmod_mul, ← weylOmega_pow_zmod_mul, weylOmega_star_zmod,
            ← weylOmega_pow_zmod_add]
          congr 2; ring
        rw [← hsqrt, ← hpow]; ring
      · intro x _ hx; simp [hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum, sum_weylOmega_zmod]
    by_cases hb : b = b'
    · subst hb; rw [sub_self, if_pos rfl, if_pos rfl, inv_mul_cancel₀ hd_ne]
    · have hne : b' - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
      simp [hne, Prod.mk.injEq, hb]
  · have hzero : (∑ x : ZMod d, ∑ y : ZMod d,
        star (if x = y + a then ((Real.sqrt (d : ℝ))⁻¹ : ℂ) * weylOmega d ^ (b.val * y.val) else 0) *
        (if x = y + a' then ((Real.sqrt (d : ℝ))⁻¹ : ℂ) * weylOmega d ^ (b'.val * y.val) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      by_cases h1 : x = y + a
      · have h2 : x ≠ y + a' := by intro h2; exact ha (add_left_cancel (h1.symm.trans h2))
        rw [if_pos h1, if_neg h2]; simp
      · rw [if_neg h1]; simp
    rw [hzero, if_neg (by simp [Prod.mk.injEq, ha])]

lemma quditBellProj_sum_one (d : ℕ) [NeZero d] :
    ∑ ab : ZMod d × ZMod d, quditBellProj d ab.1 ab.2 = 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  simp only [Matrix.sum_apply, quditBellProj, outerProd, quditBellVec, Matrix.of_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (x₁ - y₁)]
  · by_cases hxy : x₁ - y₁ = x₂ - y₂
    · have h1 : x₁ = y₁ + (x₁ - y₁) := by ring
      have h2 : x₂ = y₂ + (x₁ - y₁) := by rw [hxy]; ring
      have hsum_b : (∑ b : ZMod d,
          (if x₁ = y₁ + (x₁ - y₁) then ((Real.sqrt (d : ℝ))⁻¹ : ℂ) * weylOmega d ^ (b.val * y₁.val) else 0) *
          star (if x₂ = y₂ + (x₁ - y₁) then ((Real.sqrt (d : ℝ))⁻¹ : ℂ) * weylOmega d ^ (b.val * y₂.val) else 0)) =
          (d : ℂ)⁻¹ * ∑ b : ZMod d, weylOmega d ^ ((y₁ - y₂) * b).val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [if_pos h1, if_pos h2, star_mul']
        have hsqrt : (((Real.sqrt (d : ℝ))⁻¹ : ℂ)) * star (((Real.sqrt (d : ℝ))⁻¹ : ℂ)) = (d : ℂ)⁻¹ := by
          rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← Complex.ofReal_inv,
            ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd_pos.le,
            Complex.ofReal_inv, Complex.ofReal_natCast]
        have hpow : weylOmega d ^ (b.val * y₁.val) * star (weylOmega d ^ (b.val * y₂.val)) =
            weylOmega d ^ ((y₁ - y₂) * b).val := by
          rw [← weylOmega_pow_zmod_mul, ← weylOmega_pow_zmod_mul, weylOmega_star_zmod,
            ← weylOmega_pow_zmod_add]
          congr 2; ring
        rw [← hsqrt, ← hpow]; ring
      rw [hsum_b, sum_weylOmega_zmod]
      by_cases hy : y₁ = y₂
      · subst hy
        have hx : x₁ = x₂ := by linear_combination hxy
        subst hx
        simp [sub_self, inv_mul_cancel₀ hd_ne]
      · have hne : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hy
        simp [hne, Prod.mk.injEq, hy]
    · have h2 : x₂ ≠ y₂ + (x₁ - y₁) := fun h => hxy (by linear_combination -h)
      have hne : (x₁, y₁) ≠ (x₂, y₂) := by
        intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hxy rfl
      rw [if_neg hne]
      exact Finset.sum_eq_zero fun b _ => by rw [if_neg h2]; simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : x₁ ≠ y₁ + a := fun h => ha (by linear_combination -h)
    rw [if_neg hne]; simp
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **Proposition 1(a)**: Every qudit Bell-diagonal state `r` is eligible via the bilateral
Weyl twirl `T_Weyl(Y) = d⁻² ∑_{c,e} (W_{c,e} ⊗ conjMat W_{c,e}) Y (W_{c,e} ⊗ conjMat W_{c,e})ᴴ`. -/
theorem quditBell_eligible (d : ℕ) [NeZero d] (p : ZMod d × ZMod d → ℝ) :
    IsEligible (quditBellDiag d p) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  let e : Fin (d * d) ≃ ZMod d × ZMod d :=
    (finCongr (by simp [ZMod.card])).trans (Fintype.equivFin (ZMod d × ZMod d)).symm
  -- Action of `W_{c,e} ⊗ conjMat W_{c,e}` on `|Φ_{a,b}⟩`
  have hweyl_act : ∀ c e' a b : ZMod d,
      (kron (weylOp d c e') (conjMat (weylOp d c e'))).mulVec (quditBellVec d a b) =
        (weylOmega d ^ (e' * a - c * b).val) • quditBellVec d a b := by
    intro c e' a b
    ext ⟨x, y⟩
    simp only [Matrix.mulVec, dotProduct, kron, Matrix.kroneckerMap_apply, conjMat,
      Matrix.map_apply, weylOp, quditBellVec, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (x - c)]
    · rw [Finset.sum_eq_single (y - c)]
      · have hx : x = x - c + c := by ring
        have hy : y = y - c + c := by ring
        rw [if_pos hx, if_pos hy]
        by_cases hxy : x = y + a
        · have hsub : x - c = y - c + a := by rw [hxy]; ring
          rw [if_pos hsub, if_pos hxy]
          have hpow : weylOmega d ^ (e'.val * (x - c).val) *
              star (weylOmega d ^ (e'.val * (y - c).val)) *
              weylOmega d ^ (b.val * (y - c).val) =
              weylOmega d ^ (e' * a - c * b).val * weylOmega d ^ (b.val * y.val) := by
            rw [← weylOmega_pow_zmod_mul, ← weylOmega_pow_zmod_mul, ← weylOmega_pow_zmod_mul,
              ← weylOmega_pow_zmod_mul, weylOmega_star_zmod, ← weylOmega_pow_zmod_add,
              ← weylOmega_pow_zmod_add, ← weylOmega_pow_zmod_add]
            congr 2; rw [hxy]; ring
          calc weylOmega d ^ (e'.val * (x - c).val) * star (weylOmega d ^ (e'.val * (y - c).val)) *
                (((Real.sqrt (d : ℝ))⁻¹ : ℂ) * weylOmega d ^ (b.val * (y - c).val))
              = ((Real.sqrt (d : ℝ))⁻¹ : ℂ) *
                (weylOmega d ^ (e'.val * (x - c).val) * star (weylOmega d ^ (e'.val * (y - c).val)) *
                  weylOmega d ^ (b.val * (y - c).val)) := by ring
            _ = ((Real.sqrt (d : ℝ))⁻¹ : ℂ) *
                (weylOmega d ^ (e' * a - c * b).val * weylOmega d ^ (b.val * y.val)) := by rw [hpow]
            _ = weylOmega d ^ (e' * a - c * b).val *
                (((Real.sqrt (d : ℝ))⁻¹ : ℂ) * weylOmega d ^ (b.val * y.val)) := by ring
        · have hsub : x - c ≠ y - c + a := fun h => hxy (by linear_combination h)
          rw [if_neg hsub, if_neg hxy]; simp
      · intro y' _ hy'
        have hne : y ≠ y' + c := fun h => hy' (by linear_combination -h)
        rw [if_neg hne]; simp
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun y' _ => ?_
      have hne : x ≠ x' + c := fun h => hx' (by linear_combination -h)
      rw [if_neg hne]; simp
    · intro hm; exact absurd (Finset.mem_univ _) hm
  -- Orthogonality & idempotence & trace 1 of Bell projections
  have hproj_mul : ∀ ab ab' : ZMod d × ZMod d,
      quditBellProj d ab.1 ab.2 * quditBellProj d ab'.1 ab'.2 =
        if ab = ab' then quditBellProj d ab.1 ab.2 else 0 := by
    intro ab ab'
    ext p q
    simp only [Matrix.mul_apply, quditBellProj, outerProd, Matrix.of_apply]
    have hdot : ∑ r : ZMod d × ZMod d,
        quditBellVec d ab.1 ab.2 p * star (quditBellVec d ab.1 ab.2 r) *
        (quditBellVec d ab'.1 ab'.2 r * star (quditBellVec d ab'.1 ab'.2 q)) =
        quditBellVec d ab.1 ab.2 p * star (quditBellVec d ab'.1 ab'.2 q) *
        (star (quditBellVec d ab.1 ab.2) ⬝ᵥ quditBellVec d ab'.1 ab'.2) := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hdot, quditBellVec_orthonormal]
    by_cases h : ab = ab'
    · subst h; simp
    · simp [h]
  have hproj_tr : ∀ ab : ZMod d × ZMod d, (quditBellProj d ab.1 ab.2).trace = 1 := by
    intro ab
    have h1 := quditBellVec_orthonormal d ab.1 ab.2 ab.1 ab.2
    simp only [↓reduceIte, dotProduct, Pi.star_apply] at h1
    simp only [Matrix.trace, Matrix.diag, quditBellProj, outerProd, Matrix.of_apply]
    convert h1 using 1
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  -- Bilateral Weyl twirl equals dephasing onto Bell projections
  have htwirl_eq : ∀ Y : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ,
      (((1 / ((d * d : ℕ) : ℝ) : ℝ) : ℂ) •
        ∑ ce : ZMod d × ZMod d,
          kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)) * Y *
          (kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)))ᴴ) =
      ∑ ab : ZMod d × ZMod d, ((quditBellProj d ab.1 ab.2 * Y).trace) • quditBellProj d ab.1 ab.2 := by
    intro Y
    have hY_exp : Y = ∑ ab : ZMod d × ZMod d, ∑ ab' : ZMod d × ZMod d,
        quditBellProj d ab.1 ab.2 * Y * quditBellProj d ab'.1 ab'.2 := by
      calc Y = 1 * Y * 1 := by simp
        _ = (∑ ab : ZMod d × ZMod d, quditBellProj d ab.1 ab.2) * Y *
            (∑ ab' : ZMod d × ZMod d, quditBellProj d ab'.1 ab'.2) := by rw [quditBellProj_sum_one]
        _ = _ := by
            rw [Matrix.sum_mul, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun ab _ => by rw [Matrix.mul_sum]
    have hconj_proj : ∀ ce ab ab' : ZMod d × ZMod d,
        kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)) *
          (quditBellProj d ab.1 ab.2 * Y * quditBellProj d ab'.1 ab'.2) *
          (kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)))ᴴ =
        (weylOmega d ^ (ce.2 * (ab.1 - ab'.1) - ce.1 * (ab.2 - ab'.2)).val) •
          (quditBellProj d ab.1 ab.2 * Y * quditBellProj d ab'.1 ab'.2) := by
      intro ce ab ab'
      have hW : ∀ x y,
          (kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)) * quditBellProj d x y) =
          (weylOmega d ^ (ce.2 * x - ce.1 * y).val) • quditBellProj d x y := by
        intro x y
        ext p q
        have hact := congrFun (hweyl_act ce.1 ce.2 x y) p
        simp only [Matrix.mul_apply, quditBellProj, outerProd, Matrix.of_apply,
          Matrix.smul_apply, smul_eq_mul] at hact ⊢
        calc ∑ r, kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)) p r *
              (quditBellVec d x y r * star (quditBellVec d x y q))
            = (∑ r, kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)) p r *
                quditBellVec d x y r) * star (quditBellVec d x y q) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
          _ = (weylOmega d ^ (ce.2 * x - ce.1 * y).val * quditBellVec d x y p) *
                star (quditBellVec d x y q) := by
              simpa [Matrix.mulVec, dotProduct] using congrArg (· * star (quditBellVec d x y q)) hact
          _ = _ := by ring
      have hW' : ∀ x y,
          (quditBellProj d x y * (kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)))ᴴ) =
          (star (weylOmega d ^ (ce.2 * x - ce.1 * y).val)) • quditBellProj d x y := by
        intro x y
        have h1 := congrArg Matrix.conjTranspose (hW x y)
        have hH : (quditBellProj d x y)ᴴ = quditBellProj d x y :=
          (outerProd_posSemidef _).isHermitian.eq
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hH] at h1
        exact h1
      calc kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)) *
            (quditBellProj d ab.1 ab.2 * Y * quditBellProj d ab'.1 ab'.2) *
            (kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)))ᴴ
          = (kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)) * quditBellProj d ab.1 ab.2) *
            Y * (quditBellProj d ab'.1 ab'.2 *
              (kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)))ᴴ) := by
            simp [Matrix.mul_assoc]
        _ = ((weylOmega d ^ (ce.2 * ab.1 - ce.1 * ab.2).val) *
              star (weylOmega d ^ (ce.2 * ab'.1 - ce.1 * ab'.2).val)) •
              (quditBellProj d ab.1 ab.2 * Y * quditBellProj d ab'.1 ab'.2) := by
            rw [hW, hW', Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = _ := by
            congr 1
            rw [weylOmega_star_zmod, ← weylOmega_pow_zmod_add]
            congr 2; ring
    conv_lhs => rw [hY_exp]
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    simp_rw [hconj_proj]
    rw [Finset.sum_comm]
    trans (((1 / ((d * d : ℕ) : ℝ) : ℝ) : ℂ) •
      ∑ ab : ZMod d × ZMod d, ∑ ab' : ZMod d × ZMod d,
        (∑ ce : ZMod d × ZMod d,
          weylOmega d ^ (ce.2 * (ab.1 - ab'.1) - ce.1 * (ab.2 - ab'.2)).val) •
          (quditBellProj d ab.1 ab.2 * Y * quditBellProj d ab'.1 ab'.2))
    · congr 1
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ab' _ => ?_
      rw [Finset.sum_smul]
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [Finset.smul_sum, Finset.sum_eq_single ab]
      · have hchar : (∑ ce : ZMod d × ZMod d,
            weylOmega d ^ (ce.2 * (ab.1 - ab.1) - ce.1 * (ab.2 - ab.2)).val) = ((d * d : ℕ) : ℂ) := by
          simp [sub_self, ZMod.card]
        rw [hchar, smul_smul]
        have hcoef : ((1 / ((d * d : ℕ) : ℝ) : ℝ) : ℂ) * ((d * d : ℕ) : ℂ) = 1 := by
          push_cast; field_simp [hd_ne]
        rw [hcoef, one_smul]
        have htr : (quditBellProj d ab.1 ab.2 * Y).trace =
            star (quditBellVec d ab.1 ab.2) ⬝ᵥ Y.mulVec (quditBellVec d ab.1 ab.2) := by
          rw [Matrix.trace_mul_comm]
          exact trace_mul_outerProd Y (quditBellVec d ab.1 ab.2)
        rw [htr]
        ext p q
        simp only [Matrix.mul_apply, quditBellProj, outerProd, Matrix.of_apply,
          Matrix.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Pi.star_apply,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
      · intro ab' _ hne
        have hchar : (∑ ce : ZMod d × ZMod d,
            weylOmega d ^ (ce.2 * (ab.1 - ab'.1) - ce.1 * (ab.2 - ab'.2)).val) = 0 := by
          simp only [Fintype.sum_prod_type]
          have hfact : ∀ c e' : ZMod d,
              weylOmega d ^ (e' * (ab.1 - ab'.1) - c * (ab.2 - ab'.2)).val =
              weylOmega d ^ ((ab.1 - ab'.1) * e').val * weylOmega d ^ ((ab'.2 - ab.2) * c).val := by
            intro c e'
            rw [← weylOmega_pow_zmod_add]
            congr 2; ring
          simp_rw [hfact, ← Finset.sum_mul, ← Finset.mul_sum, sum_weylOmega_zmod]
          by_cases h1 : ab.1 = ab'.1
          · have h2 : ab'.2 - ab.2 ≠ 0 := sub_ne_zero.mpr fun h => hne (Prod.ext h1 h.symm).symm
            simp [h2]
          · have h1' : ab.1 - ab'.1 ≠ 0 := sub_ne_zero.mpr h1
            simp [h1']
        rw [hchar, zero_smul, smul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  -- Construct the `EligibleTwirl`
  refine ⟨⟨d * d, fun i => quditBellProj d (e i).1 (e i).2,
    fun i => (outerProd_posSemidef _).isHermitian,
    fun i => by simpa using hproj_mul (e i) (e i),
    fun i j hij => by
      have hne : e i ≠ e j := fun h => hij (e.injective h)
      simpa [hne] using hproj_mul (e i) (e j),
    by rw [e.sum_comp (fun ab => quditBellProj d ab.1 ab.2)]; exact quditBellProj_sum_one d,
    fun i => by rw [hproj_tr]; norm_num,
    ?_⟩, ?_⟩
  · -- `preserves_SEP`
    intro σ hσ
    have hsum_eq : (∑ i : Fin (d * d),
        (((quditBellProj d (e i).1 (e i).2 * σ).trace /
          (quditBellProj d (e i).1 (e i).2).trace) : ℂ) •
          quditBellProj d (e i).1 (e i).2) =
        (((1 / ((d * d : ℕ) : ℝ) : ℝ) : ℂ) •
          ∑ ce : ZMod d × ZMod d,
            kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)) * σ *
            (kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)))ᴴ) := by
      rw [htwirl_eq σ, ← e.sum_comp (fun ab => ((quditBellProj d ab.1 ab.2 * σ).trace) •
        quditBellProj d ab.1 ab.2)]
      refine Finset.sum_congr rfl fun i _ => by rw [hproj_tr, div_one]
    rw [hsum_eq]
    refine ⟨?_, ?_⟩
    · refine smul_mem_coneSEP (sum_mem_coneSEP Finset.univ _ fun ce _ => ?_) (by positivity)
      rcases hσ.1 with ⟨m, c, u, v, hc, rfl⟩
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      refine sum_mem_coneSEP Finset.univ _ fun k _ => smul_mem_coneSEP ?_ (hc k)
      have hconj_outer :
          kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)) *
            kron (outerProd (u k)) (outerProd (v k)) *
            (kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)))ᴴ =
          kron (outerProd ((weylOp d ce.1 ce.2).mulVec (u k)))
            (outerProd ((conjMat (weylOp d ce.1 ce.2)).mulVec (v k))) := by
        rw [kron_conjTranspose, kron_mul, kron_mul]
        congr 1
        · ext a₁ a₂
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, outerProd, Matrix.of_apply,
            Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
        · ext b₁ b₂
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, outerProd, Matrix.of_apply,
            Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
      rw [hconj_outer]
      exact outerProd_prodVec_mem_coneSEP _ _
    · have htr_each : ∀ ce : ZMod d × ZMod d,
          (kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)) * σ *
            (kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)))ᴴ).trace = 1 := by
        intro ce
        have h1 := weylOp_unitary d ce.1 ce.2
        have h2 : (conjMat (weylOp d ce.1 ce.2))ᴴ * conjMat (weylOp d ce.1 ce.2) = 1 := by
          rw [← conjMat_conjTranspose, ← conjMat_mul, h1]
          ext i j; by_cases h : i = j <;> simp [conjMat, Matrix.one_apply, h]
        have hU : (kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)))ᴴ *
            kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)) = 1 := kron_unitary h1 h2
        calc (kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)) * σ *
              (kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)))ᴴ).trace
            = ((kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)))ᴴ *
                (kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)) * σ)).trace :=
              Matrix.trace_mul_comm _ _
          _ = (((kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)))ᴴ *
                kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2))) * σ).trace := by
              rw [Matrix.mul_assoc]
          _ = 1 := by rw [hU, Matrix.one_mul, hσ.2]
      simp only [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, htr_each, Finset.sum_const,
        Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, mul_one]
      push_cast; field_simp [hd_ne]
  · simp only [EligibleTwirl.apply]
    rw [e.sum_comp (fun ab =>
      (((quditBellProj d ab.1 ab.2 * quditBellDiag d p).trace /
        (quditBellProj d ab.1 ab.2).trace) : ℂ) • quditBellProj d ab.1 ab.2)]
    unfold quditBellDiag
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [hproj_tr, div_one, Matrix.mul_sum, Matrix.trace_sum]
    rw [Finset.sum_eq_single ab]
    · rw [Matrix.mul_smul, Matrix.trace_smul, hproj_mul, if_pos rfl, hproj_tr, smul_eq_mul, mul_one]
    · intro ab' _ hne
      rw [Matrix.mul_smul, Matrix.trace_smul, hproj_mul, if_neg (Ne.symm hne), Matrix.trace_zero,
        smul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **Proposition 1(b)**: Complex conjugation acts as
`conjMat |Φ_{a,b}⟩⟨Φ_{a,b}| = |Φ_{a,-b}⟩⟨Φ_{a,-b}|`, and
`conjMat r = (C ⊗ C) (F r F) (C ⊗ C)ᴴ` for `C|k⟩ = |-k⟩`. -/
theorem quditBell_conj_eq_swap (d : ℕ) [NeZero d] (p : ZMod d × ZMod d → ℝ) :
    (∀ a b : ZMod d, conjMat (quditBellProj d a b) = quditBellProj d a (-b)) ∧
    conjMat (quditBellDiag d p) =
      kron (negationUnitary d) (negationUnitary d) *
        (swapOp (ZMod d) * quditBellDiag d p * swapOp (ZMod d)) *
        (kron (negationUnitary d) (negationUnitary d))ᴴ := by
  have hconj_vec : ∀ a b : ZMod d, (fun x => star (quditBellVec d a b x)) = quditBellVec d a (-b) := by
    intro a b
    ext ⟨x, y⟩
    simp only [quditBellVec]
    split_ifs
    · rw [star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal, ← Complex.star_def,
        ← weylOmega_pow_zmod_mul, weylOmega_star_zmod, ← weylOmega_pow_zmod_mul]
      have hneg : -(b * y) = -b * y := by ring
      rw [hneg]
    · simp
  have hconj_proj : ∀ a b : ZMod d, conjMat (quditBellProj d a b) = quditBellProj d a (-b) := by
    intro a b
    ext x y
    simp only [conjMat, Matrix.map_apply, quditBellProj, outerProd, Matrix.of_apply, star_mul',
      star_star]
    have hx := congrFun (hconj_vec a b) x
    have hy := congrFun (hconj_vec a b) y
    have hy' : quditBellVec d a b y = star (quditBellVec d a (-b) y) := by
      rw [← hy, star_star]
    rw [hx, hy']
  refine ⟨hconj_proj, ?_⟩
  have hCF_entry : ∀ x y q₁ q₂ : ZMod d,
      (kron (negationUnitary d) (negationUnitary d) * swapOp (ZMod d)) (x, y) (q₁, q₂) =
        if q₁ = -y ∧ q₂ = -x then 1 else 0 := by
    intro x y q₁ q₂
    simp only [Matrix.mul_apply, kron, Matrix.kroneckerMap_apply, negationUnitary, swapOp,
      Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (-x)]
    · rw [Finset.sum_eq_single (-y)]
      · simp only [neg_neg, ↓reduceIte, mul_one, one_mul]
        by_cases h : q₁ = -y ∧ q₂ = -x
        · rw [if_pos ⟨h.2.symm, h.1.symm⟩, if_pos h]
        · have h' : ¬ (-x = q₂ ∧ -y = q₁) := fun ⟨h1, h2⟩ => h ⟨h2.symm, h1.symm⟩
          rw [if_neg h', if_neg h]
      · intro t _ ht
        have hne : y ≠ -t := fun h => ht (by rw [h, neg_neg])
        rw [if_neg hne]; simp
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro s _ hs
      refine Finset.sum_eq_zero fun t _ => ?_
      have hne : x ≠ -s := fun h => hs (by rw [h, neg_neg])
      rw [if_neg hne]; simp
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hCF_vec : ∀ a b : ZMod d,
      (kron (negationUnitary d) (negationUnitary d) * swapOp (ZMod d)).mulVec (quditBellVec d a b) =
        (weylOmega d ^ (-(a * b)).val) • quditBellVec d a (-b) := by
    intro a b
    ext ⟨x, y⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hCF_entry, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single (-y)]
    · rw [Finset.sum_eq_single (-x)]
      · simp only [and_self, ↓reduceIte, one_mul, quditBellVec]
        by_cases h : x = y + a
        · have h' : -y = -x + a := by rw [h]; ring
          rw [if_pos h', if_pos h]
          have hpow : weylOmega d ^ (b.val * (-x).val) =
              weylOmega d ^ (-(a * b)).val * weylOmega d ^ ((-b).val * y.val) := by
            rw [← weylOmega_pow_zmod_mul, ← weylOmega_pow_zmod_mul, ← weylOmega_pow_zmod_add]
            congr 2; rw [h]; ring
          rw [hpow]; ring
        · have h' : -y ≠ -x + a := fun heq => h (by
            have h1 : x = -(-x) := (neg_neg x).symm
            have h2 : -x = -y - a := eq_sub_of_add_eq heq.symm
            rw [h1, h2]; ring)
          rw [if_neg h', if_neg h]; simp
      · intro q₂ _ hq₂; simp [hq₂]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro q₁ _ hq₁; refine Finset.sum_eq_zero fun q₂ _ => by simp [hq₁]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hCF_proj : ∀ a b : ZMod d,
      kron (negationUnitary d) (negationUnitary d) *
        (swapOp (ZMod d) * quditBellProj d a b * swapOp (ZMod d)) *
        (kron (negationUnitary d) (negationUnitary d))ᴴ =
      quditBellProj d a (-b) := by
    intro a b
    have hF_herm : (swapOp (ZMod d))ᴴ = swapOp (ZMod d) := by
      ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
      simp only [Matrix.conjTranspose_apply, swapOp, Matrix.of_apply]
      by_cases h : x₁ = y₂ ∧ y₁ = x₂
      · rw [if_pos ⟨h.2.symm, h.1.symm⟩, if_pos h]; simp
      · have h' : ¬ (x₂ = y₁ ∧ y₂ = x₁) := fun ⟨h1, h2⟩ => h ⟨h2.symm, h1.symm⟩
        rw [if_neg h', if_neg h]; simp
    let M := kron (negationUnitary d) (negationUnitary d) * swapOp (ZMod d)
    have hM_eq : kron (negationUnitary d) (negationUnitary d) *
        (swapOp (ZMod d) * quditBellProj d a b * swapOp (ZMod d)) *
        (kron (negationUnitary d) (negationUnitary d))ᴴ =
        M * quditBellProj d a b * Mᴴ := by
      simp only [M, Matrix.conjTranspose_mul, hF_herm, Matrix.mul_assoc]
    rw [hM_eq]
    ext p q
    have h1 := congrFun (hCF_vec a b) p
    have h2 := congrFun (hCF_vec a b) q
    have houter : (M * quditBellProj d a b * Mᴴ) p q =
        (M.mulVec (quditBellVec d a b) p) * star (M.mulVec (quditBellVec d a b) q) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, quditBellProj, outerProd,
        Matrix.of_apply, Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    rw [houter, h1, h2]
    simp only [Pi.smul_apply, smul_eq_mul, quditBellProj, outerProd, Matrix.of_apply, star_mul']
    have hunit : weylOmega d ^ (-(a * b)).val * star (weylOmega d ^ (-(a * b)).val) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, weylOmega_norm,
        one_pow, one_pow, Complex.ofReal_one]
    have hrearr :
        weylOmega d ^ (-(a * b)).val * quditBellVec d a (-b) p *
          (star (weylOmega d ^ (-(a * b)).val) * star (quditBellVec d a (-b) q)) =
        (weylOmega d ^ (-(a * b)).val * star (weylOmega d ^ (-(a * b)).val)) *
          (quditBellVec d a (-b) p * star (quditBellVec d a (-b) q)) := by ring
    rw [hrearr, hunit, one_mul]
  unfold quditBellDiag
  have hLHS : conjMat (∑ ab : ZMod d × ZMod d, (p ab : ℂ) • quditBellProj d ab.1 ab.2) =
      ∑ ab : ZMod d × ZMod d, (p ab : ℂ) • quditBellProj d ab.1 (-ab.2) := by
    ext x y
    simp only [conjMat, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      star_sum, star_mul']
    refine Finset.sum_congr rfl fun ab _ => ?_
    have h := congrFun (congrFun (hconj_proj ab.1 ab.2) x) y
    simp only [conjMat, Matrix.map_apply] at h
    rw [h, Complex.star_def, Complex.conj_ofReal, mul_comm]
  rw [hLHS]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun ab _ => by rw [hCF_proj]

/-- **Proposition 1(c)**: For `d ≥ 3`, whenever `p(0,0)`, `p(1,0)`, and `p(0,1)` each have
multiplicity `1` in the spectrum of `r`, there exist NO local unitaries `U_A, U_B ∈ U(d)`
satisfying `(U_A ⊗ U_B) r (U_A ⊗ U_B)ᴴ = conjMat r`. -/
theorem quditBell_no_local_unitary_conj (d : ℕ) [NeZero d] (hd : 3 ≤ d)
    (p : ZMod d × ZMod d → ℝ)
    (h00 : ∀ ab, p ab = p (0, 0) → ab = (0, 0))
    (h10 : ∀ ab, p ab = p (1, 0) → ab = (1, 0))
    (h01 : ∀ ab, p ab = p (0, 1) → ab = (0, 1)) :
    ¬ ∃ (UA UB : Matrix (ZMod d) (ZMod d) ℂ),
      UAᴴ * UA = 1 ∧ UBᴴ * UB = 1 ∧
      kron UA UB * quditBellDiag d p * (kron UA UB)ᴴ = conjMat (quditBellDiag d p) := by
  rintro ⟨UA, UB, hUA, hUB, hconj⟩
  have hU_unit : (kron UA UB)ᴴ * kron UA UB = 1 := kron_unitary hUA hUB
  have heig_map : ∀ (a b : ZMod d), (∀ ab, p ab = p (a, b) → ab = (a, b)) →
      ∃ c : ℂ, c ≠ 0 ∧
        (kron UA UB).mulVec (quditBellVec d a b) = c • quditBellVec d a (-b) := by
    intro a b huniq
    let w := (kron UA UB).mulVec (quditBellVec d a b)
    have hr_eig : (quditBellDiag d p).mulVec (quditBellVec d a b) =
        (p (a, b) : ℂ) • quditBellVec d a b := by
      ext x
      simp only [quditBellDiag, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Pi.smul_apply, quditBellProj, outerProd, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single (a, b)]
      · have hdot : ∑ y, (p (a, b) : ℂ) * (quditBellVec d a b x * star (quditBellVec d a b y)) *
            quditBellVec d a b y =
            (p (a, b) : ℂ) * quditBellVec d a b x *
            (star (quditBellVec d a b) ⬝ᵥ quditBellVec d a b) := by
          simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [hdot, quditBellVec_orthonormal, if_pos rfl, mul_one]
      · intro ab _ hne
        have hdot : ∑ y, (p ab : ℂ) * (quditBellVec d ab.1 ab.2 x * star (quditBellVec d ab.1 ab.2 y)) *
            quditBellVec d a b y =
            (p ab : ℂ) * quditBellVec d ab.1 ab.2 x *
            (star (quditBellVec d ab.1 ab.2) ⬝ᵥ quditBellVec d a b) := by
          simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [hdot, quditBellVec_orthonormal, if_neg hne, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hcr_eig : (conjMat (quditBellDiag d p)).mulVec w = (p (a, b) : ℂ) • w := by
      rw [← hconj]
      dsimp [w]
      calc (kron UA UB * quditBellDiag d p * (kron UA UB)ᴴ).mulVec
            ((kron UA UB).mulVec (quditBellVec d a b))
          = (kron UA UB * quditBellDiag d p * (kron UA UB)ᴴ * kron UA UB).mulVec
              (quditBellVec d a b) := by rw [Matrix.mulVec_mulVec]
        _ = (kron UA UB * quditBellDiag d p * ((kron UA UB)ᴴ * kron UA UB)).mulVec
              (quditBellVec d a b) := by simp [Matrix.mul_assoc]
        _ = (kron UA UB).mulVec ((quditBellDiag d p).mulVec (quditBellVec d a b)) := by
              rw [hU_unit, Matrix.mul_one, ← Matrix.mulVec_mulVec]
        _ = (p (a, b) : ℂ) • (kron UA UB).mulVec (quditBellVec d a b) := by
              rw [hr_eig, Matrix.mulVec_smul]
    have hcr_eq : conjMat (quditBellDiag d p) =
        ∑ ab : ZMod d × ZMod d, (p ab : ℂ) • quditBellProj d ab.1 (-ab.2) := by
      unfold quditBellDiag
      ext x y
      simp only [conjMat, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        star_sum, star_mul']
      refine Finset.sum_congr rfl fun ab _ => ?_
      have h := congrFun (congrFun ((quditBell_conj_eq_swap d p).1 ab.1 ab.2) x) y
      simp only [conjMat, Matrix.map_apply] at h
      rw [h, Complex.star_def, Complex.conj_ofReal, mul_comm]
    have hcoeff_zero : ∀ a' b' : ZMod d, (a', b') ≠ (a, b) →
        star (quditBellVec d a' (-b')) ⬝ᵥ w = 0 := by
      intro a' b' hne
      have hp_ne : (p (a', b') : ℂ) ≠ (p (a, b) : ℂ) := by
        intro h; exact hne (huniq (a', b') (by exact_mod_cast h))
      have h1 : star (quditBellVec d a' (-b')) ⬝ᵥ (conjMat (quditBellDiag d p)).mulVec w =
          (p (a, b) : ℂ) * (star (quditBellVec d a' (-b')) ⬝ᵥ w) := by
        rw [hcr_eig, dotProduct_smul, smul_eq_mul]
      have h2 : star (quditBellVec d a' (-b')) ⬝ᵥ (conjMat (quditBellDiag d p)).mulVec w =
          (p (a', b') : ℂ) * (star (quditBellVec d a' (-b')) ⬝ᵥ w) := by
        rw [hcr_eq]
        simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          quditBellProj, outerProd, Matrix.of_apply, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
        trans (∑ ab : ZMod d × ZMod d, (p ab : ℂ) *
          (star (quditBellVec d a' (-b')) ⬝ᵥ quditBellVec d ab.1 (-ab.2)) *
          (star (quditBellVec d ab.1 (-ab.2)) ⬝ᵥ w))
        · rw [Finset.sum_comm]
          trans (∑ y, ∑ ab, ∑ x,
            star (quditBellVec d a' (-b') x) *
            ((p ab : ℂ) * (quditBellVec d ab.1 (-ab.2) x * star (quditBellVec d ab.1 (-ab.2) y)) * w y))
          · refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ab _ => ?_
            simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
        · rw [Finset.sum_eq_single (a', b')]
          · rw [quditBellVec_orthonormal, if_pos rfl, mul_one]
            simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
          · intro ab _ hab
            have hneg_ne : (a', -b') ≠ (ab.1, -ab.2) := by
              intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩
              exact hab (Prod.ext h1.symm (neg_injective h2.symm))
            rw [quditBellVec_orthonormal, if_neg hneg_ne, mul_zero, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
      have hsub : ((p (a', b') : ℂ) - (p (a, b) : ℂ)) * (star (quditBellVec d a' (-b')) ⬝ᵥ w) = 0 := by
        rw [sub_mul, ← h2, ← h1, sub_self]
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hp_ne)
    let c := star (quditBellVec d a (-b)) ⬝ᵥ w
    have hw_eq : w = c • quditBellVec d a (-b) := by
      have hcomp : ∑ ab : ZMod d × ZMod d, quditBellProj d ab.1 (-ab.2) = 1 := by
        let e : ZMod d × ZMod d ≃ ZMod d × ZMod d :=
          { toFun := fun ab => (ab.1, -ab.2)
            invFun := fun ab => (ab.1, -ab.2)
            left_inv := fun ⟨x, y⟩ => by simp
            right_inv := fun ⟨x, y⟩ => by simp }
        rw [← quditBellProj_sum_one d]
        exact e.sum_comp (fun ab => quditBellProj d ab.1 ab.2)
      have hw_sum : w = ∑ ab : ZMod d × ZMod d,
          (star (quditBellVec d ab.1 (-ab.2)) ⬝ᵥ w) • quditBellVec d ab.1 (-ab.2) := by
        calc w = (1 : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ).mulVec w := (Matrix.one_mulVec w).symm
          _ = (∑ ab : ZMod d × ZMod d, quditBellProj d ab.1 (-ab.2)).mulVec w := by rw [hcomp]
          _ = _ := by
              ext x
              simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, quditBellProj, outerProd,
                Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.sum_mul,
                Pi.star_apply]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ab _ => ?_
              refine Finset.sum_congr rfl fun y _ => by ring
      rw [hw_sum, Finset.sum_eq_single (a, b)]
      · intro ab _ hne; rw [hcoeff_zero ab.1 ab.2 hne, zero_smul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, zero_smul] at hw_eq
      have hdot : star w ⬝ᵥ w = 1 := by
        dsimp [w]
        calc star ((kron UA UB).mulVec (quditBellVec d a b)) ⬝ᵥ (kron UA UB).mulVec (quditBellVec d a b)
            = star (quditBellVec d a b) ⬝ᵥ ((kron UA UB)ᴴ * kron UA UB).mulVec (quditBellVec d a b) := by
              simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
                Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
              trans (∑ p, ∑ r, ∑ q,
                star (quditBellVec d a b r) * star (kron UA UB p r) *
                  (kron UA UB p q * quditBellVec d a b q))
              · refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => by ring
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
          _ = 1 := by rw [hU_unit, Matrix.one_mulVec, quditBellVec_orthonormal, if_pos rfl]
      rw [hw_eq, star_zero, dotProduct_zero] at hdot
      exact zero_ne_one hdot
    exact ⟨c, hc_ne, hw_eq⟩
  obtain ⟨c₀, hc₀, hmap00⟩ := heig_map 0 0 h00
  obtain ⟨c₁, hc₁, hmap10⟩ := heig_map 1 0 h10
  obtain ⟨c₂, hc₂, hmap01⟩ := heig_map 0 1 h01
  have hmat_id : ∀ (a b a' b' : ZMod d) (c : ℂ),
      (kron UA UB).mulVec (quditBellVec d a b) = c • quditBellVec d a' b' →
      UA * weylOp d a b * UB.transpose = c • weylOp d a' b' := by
    intro a b a' b' c hmap
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    have hsqrt_ne : ((Real.sqrt (d : ℝ))⁻¹ : ℂ) ≠ 0 := by
      exact_mod_cast (inv_ne_zero (Real.sqrt_pos.mpr hd_pos).ne')
    ext x y
    have hxy := congrFun hmap (x, y)
    simp only [Matrix.mulVec, dotProduct, kron, Matrix.kroneckerMap_apply, quditBellVec,
      Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type] at hxy
    have hLHS : (∑ k : ZMod d, ∑ l : ZMod d,
        UA x k * UB y l *
          if k = l + a then ((Real.sqrt (d : ℝ))⁻¹ : ℂ) * weylOmega d ^ (b.val * l.val) else 0) =
        ((Real.sqrt (d : ℝ))⁻¹ : ℂ) * (UA * weylOp d a b * UB.transpose) x y := by
      simp only [Matrix.mul_apply, weylOp, Matrix.of_apply, Matrix.transpose_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_eq_single (l + a), Finset.sum_eq_single (l + a)]
      · simp; ring
      · intro k _ hk; simp [hk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro k _ hk; simp [hk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hRHS : c * (if x = y + a' then ((Real.sqrt (d : ℝ))⁻¹ : ℂ) * weylOmega d ^ (b'.val * y.val) else 0) =
        ((Real.sqrt (d : ℝ))⁻¹ : ℂ) * (c • weylOp d a' b') x y := by
      simp only [Matrix.smul_apply, smul_eq_mul, weylOp, Matrix.of_apply]
      split_ifs <;> ring
    rw [hLHS, hRHS] at hxy
    exact mul_left_cancel₀ hsqrt_ne hxy
  have hW00 : weylOp d 0 0 = 1 := by
    ext i j; by_cases h : i = j <;> simp [weylOp, Matrix.one_apply, h]
  have hW10 : weylOp d 1 0 = weylX d := by
    ext i j; simp [weylOp, weylX]
  have hW01 : weylOp d 0 1 = weylZ d := by
    ext i j
    have h1 : (1 : ZMod d).val = 1 := by
      haveI : Fact (1 < d) := ⟨by omega⟩
      exact ZMod.val_one d
    by_cases h : i = j
    · subst h; simp [weylOp, weylZ, h1]
    · simp [weylOp, weylZ, h]
  have hW0m1 : weylOp d 0 (-1) = Matrix.diagonal (fun k : ZMod d => weylOmega d ^ (-k).val) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [weylOp, Matrix.of_apply, add_zero, ↓reduceIte, Matrix.diagonal_apply_eq]
      rw [← weylOmega_pow_zmod_mul]; congr 2; ring
    · simp [weylOp, h]
  have hUBt : UB.transpose = c₀ • UAᴴ := by
    have h0 := hmat_id 0 0 0 0 c₀ (by simpa using hmap00)
    rw [hW00, Matrix.mul_one] at h0
    calc UB.transpose = (UAᴴ * UA) * UB.transpose := by rw [hUA, Matrix.one_mul]
      _ = UAᴴ * (UA * UB.transpose) := by rw [Matrix.mul_assoc]
      _ = UAᴴ * (c₀ • 1) := by rw [h0]
      _ = c₀ • UAᴴ := by simp
  have hconjX : UA * weylX d * UAᴴ = (c₁ / c₀) • weylX d := by
    have h1 := hmat_id 1 0 1 0 c₁ (by simpa using hmap10)
    rw [hW10, hUBt, Matrix.mul_smul] at h1
    have h2 := congrArg (c₀⁻¹ • ·) h1
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hc₀, one_smul, ← div_eq_inv_mul] at h2
    exact h2
  have hconjZ : UA * weylZ d * UAᴴ = (c₂ / c₀) • weylOp d 0 (-1) := by
    have h1 := hmat_id 0 1 0 (-1) c₂ hmap01
    rw [hW01, hUBt, Matrix.mul_smul] at h1
    have h2 := congrArg (c₀⁻¹ • ·) h1
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hc₀, one_smul, ← div_eq_inv_mul] at h2
    exact h2
  have hZX : weylZ d * weylX d = weylOmega d • (weylX d * weylZ d) := by
    ext i j
    simp only [Matrix.mul_apply, weylZ, weylX, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · by_cases h : i = j + 1
      · subst h
        simp only [↓reduceIte, one_mul, mul_one, weylOmega_pow_zmod_add]
        have h1 : (1 : ZMod d).val = 1 := by
          haveI : Fact (1 < d) := ⟨by omega⟩
          exact ZMod.val_one d
        rw [h1, pow_one]; ring
      · simp [h]
    · intro k _ hk; simp [hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro k _ hk; simp [Ne.symm hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hconj_rel : weylOp d 0 (-1) * weylX d = weylOmega d • (weylX d * weylOp d 0 (-1)) := by
    have h1 : (UA * weylZ d * UAᴴ) * (UA * weylX d * UAᴴ) =
        weylOmega d • ((UA * weylX d * UAᴴ) * (UA * weylZ d * UAᴴ)) := by
      have hL : (UA * weylZ d * UAᴴ) * (UA * weylX d * UAᴴ) = UA * (weylZ d * weylX d) * UAᴴ := by
        calc (UA * weylZ d * UAᴴ) * (UA * weylX d * UAᴴ)
            = UA * weylZ d * (UAᴴ * UA) * weylX d * UAᴴ := by simp [Matrix.mul_assoc]
          _ = UA * (weylZ d * weylX d) * UAᴴ := by rw [hUA, Matrix.mul_one]; simp [Matrix.mul_assoc]
      have hR : (UA * weylX d * UAᴴ) * (UA * weylZ d * UAᴴ) = UA * (weylX d * weylZ d) * UAᴴ := by
        calc (UA * weylX d * UAᴴ) * (UA * weylZ d * UAᴴ)
            = UA * weylX d * (UAᴴ * UA) * weylZ d * UAᴴ := by simp [Matrix.mul_assoc]
          _ = UA * (weylX d * weylZ d) * UAᴴ := by rw [hUA, Matrix.mul_one]; simp [Matrix.mul_assoc]
      rw [hL, hR, hZX, Matrix.mul_smul, Matrix.smul_mul]
    rw [hconjZ, hconjX, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_smul, smul_smul] at h1
    have hne : (c₂ / c₀) * (c₁ / c₀) ≠ 0 := mul_ne_zero (div_ne_zero hc₂ hc₀) (div_ne_zero hc₁ hc₀)
    have h2 : ((c₂ / c₀) * (c₁ / c₀)) • (weylOp d 0 (-1) * weylX d) =
        ((c₂ / c₀) * (c₁ / c₀)) • (weylOmega d • (weylX d * weylOp d 0 (-1))) := by
      rw [smul_smul]
      convert h1 using 2; ring
    have h3 := congrArg (((c₂ / c₀) * (c₁ / c₀))⁻¹ • ·) h2
    rwa [smul_smul, smul_smul, inv_mul_cancel₀ hne, one_smul, one_smul] at h3
  have h10_entry := congrFun (congrFun hconj_rel 1) 0
  rw [hW0m1] at h10_entry
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, weylX, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, zero_add] at h10_entry
  rw [Finset.sum_eq_single (1 : ZMod d), Finset.sum_eq_single (0 : ZMod d)] at h10_entry
  · simp only [zero_add, ↓reduceIte, mul_one, neg_zero, ZMod.val_zero, pow_zero] at h10_entry
    have h1 : (1 : ZMod d).val = 1 := by
      have : Fact (1 < d) := ⟨by omega⟩
      exact ZMod.val_one d
    have hmul := congrArg (· * weylOmega d) h10_entry
    have hL : weylOmega d ^ (-(1 : ZMod d)).val * weylOmega d = 1 := by
      calc weylOmega d ^ (-(1 : ZMod d)).val * weylOmega d
          = weylOmega d ^ (-(1 : ZMod d)).val * weylOmega d ^ (1 : ZMod d).val := by rw [h1, pow_one]
        _ = weylOmega d ^ (-(1 : ZMod d) + 1).val := (weylOmega_pow_zmod_add d (-1) 1).symm
        _ = 1 := by simp
    rw [hL, ← sq] at hmul
    exact weylOmega_sq_ne_one d hd hmul.symm
  · intro k _ hk; simp [hk]
  · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro k _ hk; simp [Ne.symm hk]
  · intro hm; exact absurd (Finset.mem_univ _) hm

end QuditBell

end InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

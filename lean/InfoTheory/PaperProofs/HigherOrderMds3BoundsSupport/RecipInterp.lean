import InfoTheory.PaperProofs.HigherOrderMds3BoundsSupport.GeomChar
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic

/-!
# Theorem 1: General-Dimension Reciprocal-Product Interpolation

Formalizes Theorem 1 of the manuscript:
1. Finite-field product identities (`∏_{z ∈ F*} z = -1`, `∏_{z ∈ F*} (1 - z u) = 1 - u^{q-1}`).
2. Formal power series `H_{A,j}(X)` as reciprocal products of normalized hyperplane linear forms.
3. Diagonal binomial coefficient `H_{A,j}(g_A) = C(D_k - t + j - 1, j)` and off-diagonal
   vanishing / alternating-sign `J_n - I_n` reduction.
4. Kummer/Lucas base-`p` degree lift for Case 3.
5. `thm1_general_k_interp`, `thm1_general_k_bounds`, and the `k = 4` exclusions
   `[7, 4]_{11}`, `[13, 4]_{167}`, `[24, 4]_{1543}`.
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.HigherOrderMds3Bounds

universe u

section FiniteFieldProducts

/-- In every finite field `F`, the product of all nonzero elements equals `-1` (Wilson's theorem). -/
theorem prod_units_eq_neg_one (F : Type u) [Field F] [Fintype F] [DecidableEq F] :
    ∏ z ∈ (Finset.univ.erase (0 : F)), z = -1 := by
  have h1 : ∏ z : Fˣ, (z : F) = ∏ z ∈ Finset.univ.erase (0 : F), z := by
    refine Finset.prod_bij (fun z _ => (z : F)) ?_ ?_ ?_ ?_
    · intro z _; exact Finset.mem_erase.mpr ⟨z.ne_zero, Finset.mem_univ _⟩
    · intro a _ b _ h; exact Units.ext h
    · intro x hx; exact ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [← h1]
  have h := FiniteField.prod_univ_units_id_eq_neg_one (K := F)
  simpa using congrArg Units.val h

/-- In every finite field `F` of cardinality `q`,
`∏_{z ∈ F*} (1 - C z * X) = 1 - X^{q - 1}` in `F[X]`. -/
theorem poly_prod_one_sub_nz (F : Type u) [Field F] [Fintype F] [DecidableEq F] :
    ∏ z ∈ Finset.univ.erase (0 : F), (1 - Polynomial.C z * Polynomial.X) =
      1 - Polynomial.X ^ (Fintype.card F - 1) := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set P : Polynomial F := ∏ z ∈ Finset.univ.erase (0 : F), (1 - Polynomial.C z * Polynomial.X)
  set Q : Polynomial F := 1 - Polynomial.X ^ (q - 1)
  have hP_deg : P.natDegree ≤ q - 1 := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hcard : (Finset.univ.erase (0 : F)).card = q - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hsum : ∑ z ∈ Finset.univ.erase (0 : F), (1 - Polynomial.C z * Polynomial.X).natDegree ≤
        ∑ _z ∈ Finset.univ.erase (0 : F), 1 := by
      refine Finset.sum_le_sum fun z _ => ?_
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp only [Polynomial.natDegree_one, max_le_iff, zero_le, true_and]
      exact (Polynomial.natDegree_C_mul_le z Polynomial.X).trans (by simp)
    exact hsum.trans (by simp [hcard])
  have hQ_deg : Q.natDegree ≤ q - 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp
  have hD_deg : (P - Q).natDegree ≤ q - 1 := (Polynomial.natDegree_sub_le P Q).trans (max_le hP_deg hQ_deg)
  -- Every element of `F` (including `0`!) is a root of `P - Q`!
  have hroots : ∀ w : F, (P - Q).eval w = 0 := fun w => by
    rw [Polynomial.eval_sub]
    by_cases hw : w = 0
    · subst hw
      have hP0 : P.eval 0 = 1 := by
        simp [P, Polynomial.eval_prod]
      have hQ0 : Q.eval 0 = 1 := by
        simp [Q, zero_pow (by omega : q - 1 ≠ 0)]
      rw [hP0, hQ0, sub_self]
    · have hPw : P.eval w = 0 := by
        simp only [P, Polynomial.eval_prod]
        apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨inv_ne_zero hw, Finset.mem_univ _⟩)
        simp [inv_mul_cancel₀ hw]
      have hQw : Q.eval w = 0 := by
        simp only [Q, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
          Polynomial.eval_X]
        rw [FiniteField.pow_card_sub_one_eq_one w hw, sub_self]
      rw [hPw, hQw, sub_self]
  by_contra hne
  have hne' : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hsub : (Finset.univ : Finset F) ⊆ (P - Q).roots.toFinset := fun w _ =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne').mpr (hroots w))
  have hcard_le : q ≤ (P - Q).natDegree :=
    calc q = (Finset.univ : Finset F).card := (Finset.card_univ).symm
      _ ≤ (P - Q).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (P - Q).roots.card := Multiset.toFinset_card_le _
      _ ≤ (P - Q).natDegree := Polynomial.card_roots' (P - Q)
  omega

private theorem coe_poly_prod_one_sub {R : Type*} [CommRing R] (T : Finset R) :
    ∏ z ∈ T, (1 - PowerSeries.C z * PowerSeries.X) =
      ((∏ z ∈ T, (1 - Polynomial.C z * Polynomial.X) : Polynomial R) : PowerSeries R) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih]
    simp [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_C, Polynomial.coe_X]

/-- Same identity inside the formal power-series ring `F⟦X⟧`. -/
theorem ps_prod_one_sub_nz (F : Type u) [Field F] [Fintype F] [DecidableEq F] :
    ∏ z ∈ Finset.univ.erase (0 : F), (1 - PowerSeries.C z * PowerSeries.X) =
      1 - PowerSeries.X ^ (Fintype.card F - 1) := by
  rw [coe_poly_prod_one_sub, poly_prod_one_sub_nz F]
  simp [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X]

end FiniteFieldProducts

section PowerSeriesHelpers

/-- Formal geometric series `∑_{j ≥ 0} a^j X^j = (1 - a X)⁻¹`. -/
noncomputable def invOneSub {R : Type*} [CommRing R] (a : R) : PowerSeries R :=
  PowerSeries.mk fun j => a ^ j

theorem one_sub_mul_invOneSub {R : Type*} [CommRing R] (a : R) :
    (1 - PowerSeries.C a * PowerSeries.X) * invOneSub a = 1 := by
  ext j
  cases j with
  | zero => simp [invOneSub]
  | succ j =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one]
    simp [invOneSub, pow_succ']

@[simp] theorem invOneSub_zero {R : Type*} [CommRing R] :
    invOneSub (0 : R) = 1 := by
  ext j
  cases j <;> simp [invOneSub]

theorem map_invOneSub {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R) :
    PowerSeries.map f (invOneSub a) = invOneSub (f a) := by
  ext j
  simp [invOneSub, PowerSeries.coeff_map]

/-- If every coefficient `coeff j f` is homogeneous of degree `j` in `MvPolynomial (Fin k) F`,
say `IsHomSeries f`, this property is closed under multiplication and finite products. -/
def IsHomSeries {F : Type u} [Field F] {k : ℕ}
    (f : PowerSeries (MvPolynomial (Fin k) F)) : Prop :=
  ∀ j : ℕ, (PowerSeries.coeff j f).IsHomogeneous j

theorem isHomSeries_one {F : Type u} [Field F] {k : ℕ} :
    IsHomSeries (1 : PowerSeries (MvPolynomial (Fin k) F)) := fun j => by
  rw [PowerSeries.coeff_one]
  split_ifs with hj
  · subst hj; exact MvPolynomial.isHomogeneous_one (Fin k) F
  · exact MvPolynomial.isHomogeneous_zero (Fin k) F j

theorem isHomSeries_mul {F : Type u} [Field F] {k : ℕ}
    {f g : PowerSeries (MvPolynomial (Fin k) F)}
    (hf : IsHomSeries f) (hg : IsHomSeries g) :
    IsHomSeries (f * g) := fun j => by
  rw [PowerSeries.coeff_mul]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun p hp => by
    have hsum : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
    rw [← hsum]
    exact (hf p.1).mul (hg p.2)

theorem isHomSeries_prod {F : Type u} [Field F] {k : ℕ} {α : Type*}
    (s : Finset α) (f : α → PowerSeries (MvPolynomial (Fin k) F))
    (hf : ∀ a ∈ s, IsHomSeries (f a)) :
    IsHomSeries (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isHomSeries_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isHomSeries_mul (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

theorem isHomSeries_invOneSub {F : Type u} [Field F] {k : ℕ}
    {L : MvPolynomial (Fin k) F} (hL : L.IsHomogeneous 1) :
    IsHomSeries (invOneSub L) := fun j => by
  simp only [invOneSub, PowerSeries.coeff_mk]
  simpa using hL.pow j

/-- In a field of prime-power order `q = p^h`, `(1 - X)^q = 1 - X^q` in `F⟦X⟧`. -/
theorem ps_one_sub_X_pow_card (F : Type u) [Field F] [Fintype F] :
    (1 - PowerSeries.X : PowerSeries F) ^ Fintype.card F =
      1 - PowerSeries.X ^ Fintype.card F := by
  haveI : CharP F (ringChar F) := ringChar.charP F
  obtain ⟨h, hp, hq⟩ := FiniteField.card F (ringChar F)
  haveI : Fact (ringChar F).Prime := ⟨hp⟩
  haveI : CharP (PowerSeries F) (ringChar F) :=
    charP_of_injective_ringHom PowerSeries.C_injective (ringChar F)
  set p := ringChar F
  have hchar : (1 - PowerSeries.X : PowerSeries F) ^ p ^ h.1 =
      1 - PowerSeries.X ^ p ^ h.1 := by
    rw [sub_eq_add_neg, add_pow_char_pow, one_pow]
    by_cases hp2 : p = 2
    · haveI : CharP F 2 := hp2 ▸ ringChar.charP F
      have h2F : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
      have h2ps : (2 : PowerSeries F) = 0 := by
        rw [show (2 : PowerSeries F) = PowerSeries.C (2 : F) from (map_ofNat PowerSeries.C 2).symm,
          h2F, map_zero]
      have hneg_all : ∀ f : PowerSeries F, -f = f := fun f =>
        (eq_neg_of_add_eq_zero_left (by rw [← two_mul, h2ps, zero_mul])).symm
      rw [hneg_all PowerSeries.X, sub_eq_add_neg, hneg_all (PowerSeries.X ^ p ^ h.1)]
    · have hodd : Odd (p ^ h.1) := (hp.odd_of_ne_two hp2).pow
      rw [hodd.neg_pow, sub_eq_add_neg]
  rw [hq]
  exact hchar

/-- For `0 ≤ j < q` and `m ≥ 1`, `coeff j ((invOneSub 1)^(q + m)) = ((m - 1 + j).choose j : F)`. -/
theorem coeff_invOneSub_one_pow_add_card (F : Type u) [Field F] [Fintype F]
    {m j : ℕ} (hm : 1 ≤ m) (hj : j < Fintype.card F) :
    PowerSeries.coeff j ((invOneSub (1 : F)) ^ (Fintype.card F + m)) =
      ((m - 1 + j).choose j : F) := by
  set q := Fintype.card F
  have h1 : invOneSub (1 : F) = (PowerSeries.invOneSubPow F 1).val := by
    ext r; simp [invOneSub, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
  have hpow : (invOneSub (1 : F)) ^ (q + m) = (PowerSeries.invOneSubPow F (q + m)).val := by
    -- Use inverse uniqueness: both multiply `(1 - X)^(q + m)` to `1`.
    have hmul1 : (1 - PowerSeries.X : PowerSeries F) ^ (q + m) * (invOneSub (1 : F)) ^ (q + m) = 1 := by
      rw [← mul_pow]
      have hunit : (1 - PowerSeries.X : PowerSeries F) * invOneSub 1 = 1 := by
        simpa using one_sub_mul_invOneSub (1 : F)
      rw [hunit, one_pow]
    have hmul2 : (1 - PowerSeries.X : PowerSeries F) ^ (q + m) *
        (PowerSeries.invOneSubPow F (q + m)).val = 1 := by
      have := (PowerSeries.invOneSubPow F (q + m)).inv_val
      rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow] at this
      exact this
    calc (invOneSub (1 : F)) ^ (q + m)
        = (invOneSub (1 : F)) ^ (q + m) * 1 := (mul_one _).symm
      _ = (invOneSub (1 : F)) ^ (q + m) *
            ((1 - PowerSeries.X) ^ (q + m) * (PowerSeries.invOneSubPow F (q + m)).val) := by
            rw [hmul2]
      _ = ((1 - PowerSeries.X) ^ (q + m) * (invOneSub (1 : F)) ^ (q + m)) *
            (PowerSeries.invOneSubPow F (q + m)).val := by ring
      _ = (PowerSeries.invOneSubPow F (q + m)).val := by rw [hmul1, one_mul]
  rw [hpow]
  -- Multiply by `(1 - X)^q = 1 - X^q`
  have hrel : (1 - PowerSeries.X ^ q : PowerSeries F) * (PowerSeries.invOneSubPow F (q + m)).val =
      (PowerSeries.invOneSubPow F m).val := by
    rw [← ps_one_sub_X_pow_card F]
    have hmul := (PowerSeries.invOneSubPow F (q + m)).inv_val
    rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_add] at hmul
    calc (1 - PowerSeries.X) ^ q * (PowerSeries.invOneSubPow F (q + m)).val
        = (PowerSeries.invOneSubPow F m).val *
            ((1 - PowerSeries.X) ^ m *
              ((1 - PowerSeries.X) ^ q * (PowerSeries.invOneSubPow F (q + m)).val)) := by
            have := (PowerSeries.invOneSubPow F m).inv_val
            rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow] at this
            rw [← mul_assoc, mul_comm (PowerSeries.invOneSubPow F m).val, this, one_mul]
      _ = (PowerSeries.invOneSubPow F m).val := by
            rw [show (1 - PowerSeries.X) ^ m * ((1 - PowerSeries.X) ^ q *
                (PowerSeries.invOneSubPow F (q + m)).val) =
                ((1 - PowerSeries.X) ^ q * (1 - PowerSeries.X) ^ m) *
                  (PowerSeries.invOneSubPow F (q + m)).val from by ring, hmul, mul_one]
  have hcj : PowerSeries.coeff j ((1 - PowerSeries.X ^ q : PowerSeries F) *
      (PowerSeries.invOneSubPow F (q + m)).val) =
      PowerSeries.coeff j (PowerSeries.invOneSubPow F (q + m)).val := by
    rw [sub_mul, one_mul, map_sub]
    have h0 : PowerSeries.coeff j (PowerSeries.X ^ q * (PowerSeries.invOneSubPow F (q + m)).val) = 0 := by
      rw [PowerSeries.coeff_X_pow_mul']
      simp [not_le.mpr hj]
    rw [h0, sub_zero]
  rw [← hcj, hrel, PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos F m hm]
  simp only [PowerSeries.coeff_mk]
  congr 1
  exact Nat.choose_symm_of_eq_add (by omega)

end PowerSeriesHelpers

section ReciprocalSeries

variable {F : Type u} [Field F] {k n : ℕ}

/-- Linear form `X ↦ [X, S] / [g_A, S]` as a degree-1 homogeneous polynomial in `F[x_0, ..., x_{k-1}]`. -/
noncomputable def normBracketPoly (g : Fin n → Fin k → F) (A : Fin n)
    (S : Finset (Fin n)) (hS : S.card = k - 1) : MvPolynomial (Fin k) F :=
  ∑ r : Fin k, MvPolynomial.C
    (bracket g (Pi.single r 1) S hS / bracket g (g A) S hS) * MvPolynomial.X r

theorem normBracketPoly_isHomogeneous (g : Fin n → Fin k → F) (A : Fin n)
    (S : Finset (Fin n)) (hS : S.card = k - 1) :
    (normBracketPoly g A S hS).IsHomogeneous 1 := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun r _ => ?_
  simpa using (MvPolynomial.isHomogeneous_C (Fin k)
    (bracket g (Pi.single r 1) S hS / bracket g (g A) S hS)).mul
    (MvPolynomial.isHomogeneous_X F r)

theorem eval_normBracketPoly (g : Fin n → Fin k → F) (A : Fin n)
    (S : Finset (Fin n)) (hS : S.card = k - 1) (hk : 1 ≤ k) (v : Fin k → F) :
    MvPolynomial.eval v (normBracketPoly g A S hS) =
      bracket g v S hS / bracket g (g A) S hS := by
  simp only [normBracketPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hv : v = ∑ r : Fin k, v r • (Pi.single r 1 : Fin k → F) := by
    ext i; simp [Pi.single_apply]
  have hlin : bracket g v S hS = ∑ r : Fin k, v r * bracket g (Pi.single r 1) S hS := by
    conv_lhs => rw [hv]
    change bracketLinearMap g S hS hk (∑ r : Fin k, v r • Pi.single r 1) = _
    simp [map_sum, map_smul, bracketLinearMap]
  rw [hlin, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => by ring

/-- Formal reciprocal-product power series
`∑_{j ≥ 0} H_{A,j}(X) u^j = ∏_{S ⊆ [n] \ {A}, |S| = k - 1} (1 - u [X, S] / [g_A, S])⁻¹`. -/
noncomputable def recipSeries (g : Fin n → Fin k → F) (A : Fin n) :
    PowerSeries (MvPolynomial (Fin k) F) :=
  ∏ S ∈ ((Finset.univ.erase A).powersetCard (k - 1)).attach,
    invOneSub (normBracketPoly g A S.1 (Finset.mem_powersetCard.mp S.2).2)

/-- Homogeneous degree-`j` polynomial `H_{A,j}(X)`. -/
noncomputable def recipPoly (g : Fin n → Fin k → F) (A : Fin n) (j : ℕ) :
    MvPolynomial (Fin k) F :=
  PowerSeries.coeff j (recipSeries g A)

theorem recipPoly_isHomogeneous (g : Fin n → Fin k → F) (A : Fin n) (j : ℕ) :
    (recipPoly g A j).IsHomogeneous j := by
  apply isHomSeries_prod
  intro S _
  exact isHomSeries_invOneSub (normBracketPoly_isHomogeneous g A S.1 _)

/-- Diagonal evaluation: `H_{A,j}(g_A) = C(D_k - t + j - 1, j)` in `F` for `t < D_k` and `j < q`. -/
theorem recipPoly_eval_diag [Fintype F] (g : Fin n → Fin k → F) (hmds3 : IsMds3 g)
    (hk : 3 ≤ k) (hn : 2 * k - 1 ≤ n) (A : Fin n)
    (htDk : Fintype.card F - 1 - (n - 2).choose (k - 1) < (n - 2).choose (k - 2) - 1)
    {j : ℕ} (hj : j < Fintype.card F) :
    MvPolynomial.eval (g A) (recipPoly g A j) =
      (((n - 2).choose (k - 2) - 1 - (Fintype.card F - 1 - (n - 2).choose (k - 1)) - 1 + j).choose j : F) := by
  classical
  have hmds := mds3_implies_mds g hmds3
  have hq_ge : 1 + (n - 2).choose (k - 1) ≤ Fintype.card F :=
    mds3_field_size_ge_binom_add_one g hmds3 hk (by omega)
  set q := Fintype.card F
  set t := q - 1 - (n - 2).choose (k - 1)
  set Dk := (n - 2).choose (k - 2) - 1
  have hpos_Dk : 1 ≤ (n - 2).choose (k - 2) := by
    have := Nat.choose_pos (show k - 2 ≤ n - 2 by omega)
    omega
  have hcard_S : ((Finset.univ.erase A).powersetCard (k - 1)).attach.card =
      q + (Dk - t) := by
    rw [Finset.card_attach, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ A),
      Finset.card_fin]
    have hpascal : (n - 1).choose (k - 1) = (n - 2).choose (k - 2) + (n - 2).choose (k - 1) := by
      simpa [Nat.succ_eq_add_one, show n - 2 + 1 = n - 1 by omega,
        show k - 2 + 1 = k - 1 by omega] using Nat.choose_succ_succ (n - 2) (k - 2)
    omega
  have heval_ps : PowerSeries.map (MvPolynomial.eval (g A)) (recipSeries g A) =
      (invOneSub (1 : F)) ^ (q + (Dk - t)) := by
    simp only [recipSeries, map_prod]
    have hterm : ∀ S ∈ ((Finset.univ.erase A).powersetCard (k - 1)).attach,
        PowerSeries.map (MvPolynomial.eval (g A))
          (invOneSub (normBracketPoly g A S.1 (Finset.mem_powersetCard.mp S.2).2)) =
        invOneSub (1 : F) := fun S _ => by
      rw [map_invOneSub, eval_normBracketPoly g A S.1 _ (by omega)]
      have hA_not : A ∉ S.1 := fun h =>
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp S.2).1 h)).1 rfl
      rw [div_self (bracket_ne_zero_of_isMds g hmds (by omega) _ hA_not)]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, hcard_S]
  have hcoeff := congrArg (PowerSeries.coeff j) heval_ps
  rw [PowerSeries.coeff_map, coeff_invOneSub_one_pow_add_card F (by omega : 1 ≤ Dk - t) hj] at hcoeff
  simpa [recipPoly] using hcoeff

/-- Complement of the `v_S` ratios inside `F*` for distinct `A, B`. -/
noncomputable def complementSet [Fintype F] [DecidableEq F]
    (g : Fin n → Fin k → F) (A B : Fin n) : Finset F :=
  let U := (Finset.univ.erase A).erase B
  (Finset.univ.erase (0 : F)) \ (U.powersetCard (k - 1)).attach.image (fun S =>
    bracket g (g B) S.1 (Finset.mem_powersetCard.mp S.2).2 /
    bracket g (g A) S.1 (Finset.mem_powersetCard.mp S.2).2)

/-- Off-diagonal power-series evaluation identity: for `A ≠ B`,
`(1 - u^{q-1}) * eval(recipSeries g A, g B) = ∏_{z ∈ T_{AB}} (1 - z u)`. -/
theorem recipSeries_eval_offdiag_eq [Fintype F] [DecidableEq F]
    (g : Fin n → Fin k → F) (hmds3 : IsMds3 g) (hk : 3 ≤ k) (hn : k + 2 ≤ n)
    {A B : Fin n} (hAB : A ≠ B) :
    (1 - PowerSeries.X ^ (Fintype.card F - 1)) *
      PowerSeries.map (MvPolynomial.eval (g B)) (recipSeries g A) =
    ∏ z ∈ complementSet g A B, (1 - PowerSeries.C z * PowerSeries.X) := by
  classical
  have hmds := mds3_implies_mds g hmds3
  let P_all := (Finset.univ.erase A).powersetCard (k - 1)
  let P_avoid := ((Finset.univ.erase A).erase B).powersetCard (k - 1)
  let val : ∀ (S : {S // S ∈ P_avoid}), F := fun S =>
    bracket g (g B) S.1 (Finset.mem_powersetCard.mp S.2).2 /
    bracket g (g A) S.1 (Finset.mem_powersetCard.mp S.2).2
  -- Split `P_all` into `{S | B ∈ S}` and `{S | B ∉ S}` directly
  have heval_split : PowerSeries.map (MvPolynomial.eval (g B)) (recipSeries g A) =
      ∏ S ∈ P_avoid.attach, invOneSub (val S) := by
    simp only [recipSeries, map_prod]
    have hmap : ∀ S ∈ P_all.attach,
        PowerSeries.map (MvPolynomial.eval (g B))
          (invOneSub (normBracketPoly g A S.1 (Finset.mem_powersetCard.mp S.2).2)) =
        invOneSub (bracket g (g B) S.1 (Finset.mem_powersetCard.mp S.2).2 /
                   bracket g (g A) S.1 (Finset.mem_powersetCard.mp S.2).2) := fun S _ => by
      rw [map_invOneSub, eval_normBracketPoly g A S.1 _ (by omega)]
    rw [Finset.prod_congr rfl hmap]
    let emb : {S // S ∈ P_avoid} → {S // S ∈ P_all} := fun S =>
      ⟨S.1, Finset.mem_powersetCard.mpr ⟨(Finset.mem_powersetCard.mp S.2).1.trans
        (Finset.erase_subset _ _), (Finset.mem_powersetCard.mp S.2).2⟩⟩
    have hsub : ∏ S ∈ P_avoid.attach.image emb,
        invOneSub (bracket g (g B) S.1 (Finset.mem_powersetCard.mp S.2).2 /
                   bracket g (g A) S.1 (Finset.mem_powersetCard.mp S.2).2) =
        ∏ S ∈ P_all.attach,
        invOneSub (bracket g (g B) S.1 (Finset.mem_powersetCard.mp S.2).2 /
                   bracket g (g A) S.1 (Finset.mem_powersetCard.mp S.2).2) := by
      refine Finset.prod_subset (by intro _ _; exact Finset.mem_attach _ _) ?_
      rintro ⟨S, hS⟩ _ hnot
      have hBS : B ∈ S := by
        by_contra hBnot
        apply hnot
        refine Finset.mem_image.mpr ⟨⟨S, Finset.mem_powersetCard.mpr ⟨?_,
          (Finset.mem_powersetCard.mp hS).2⟩⟩, Finset.mem_attach _ _, rfl⟩
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun h => hBnot (h ▸ hx), (Finset.mem_powersetCard.mp hS).1 hx⟩
      rw [bracket_self_mem g _ hBS (by omega), zero_div, invOneSub_zero]
    rw [← hsub, Finset.prod_image (by
      rintro ⟨S1, _⟩ _ ⟨S2, _⟩ _ h
      exact Subtype.ext (show S1 = S2 from congrArg Subtype.val h))]
  rw [heval_split, ← ps_prod_one_sub_nz F]
  set img := P_avoid.attach.image val
  have hsub_nz : img ⊆ Finset.univ.erase (0 : F) := by
    intro z hz
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hz
    have hmem := (Finset.mem_powersetCard.mp S.2).1
    have hA_not : A ∉ S.1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hmem h)).2).1 rfl
    have hB_not : B ∉ S.1 := fun h => (Finset.mem_erase.mp (hmem h)).1 rfl
    exact Finset.mem_erase.mpr ⟨mds3_ratios_ne_zero g hmds3 hk _ hA_not hB_not, Finset.mem_univ _⟩
  have hval_inj : Set.InjOn val (P_avoid.attach : Set _) := by
    intro S1 _ S2 _ heq
    have hm1 := (Finset.mem_powersetCard.mp S1.2).1
    have hm2 := (Finset.mem_powersetCard.mp S2.2).1
    exact Subtype.ext (mds3_ratios_injective g hmds3 hk hAB _ _
      (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hm1 h)).2).1 rfl)
      (fun h => (Finset.mem_erase.mp (hm1 h)).1 rfl)
      (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hm2 h)).2).1 rfl)
      (fun h => (Finset.mem_erase.mp (hm2 h)).1 rfl) heq)
  have hprod_split : ∏ z ∈ Finset.univ.erase (0 : F), (1 - PowerSeries.C z * PowerSeries.X) =
      (∏ z ∈ complementSet g A B, (1 - PowerSeries.C z * PowerSeries.X)) *
      (∏ z ∈ img, (1 - PowerSeries.C z * PowerSeries.X)) := by
    change _ = (∏ z ∈ (Finset.univ.erase (0 : F)) \ img, _) * (∏ z ∈ img, _)
    exact (Finset.prod_sdiff hsub_nz).symm
  rw [hprod_split, Finset.prod_image hval_inj]
  have hcancel : (∏ S ∈ P_avoid.attach, (1 - PowerSeries.C (val S) * PowerSeries.X)) *
      (∏ S ∈ P_avoid.attach, invOneSub (val S)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun S _ => one_sub_mul_invOneSub (val S)
  rw [mul_assoc, hcancel, mul_one]

theorem complementSet_card [Fintype F] [DecidableEq F]
    (g : Fin n → Fin k → F) (hmds3 : IsMds3 g) (hk : 3 ≤ k) (hn : k + 2 ≤ n)
    {A B : Fin n} (hAB : A ≠ B) :
    (complementSet g A B).card = Fintype.card F - 1 - (n - 2).choose (k - 1) := by
  classical
  let P_avoid := ((Finset.univ.erase A).erase B).powersetCard (k - 1)
  let val : ∀ (S : {S // S ∈ P_avoid}), F := fun S =>
    bracket g (g B) S.1 (Finset.mem_powersetCard.mp S.2).2 /
    bracket g (g A) S.1 (Finset.mem_powersetCard.mp S.2).2
  set img := P_avoid.attach.image val
  have hsub_nz : img ⊆ Finset.univ.erase (0 : F) := by
    intro z hz
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hz
    have hmem := (Finset.mem_powersetCard.mp S.2).1
    exact Finset.mem_erase.mpr ⟨mds3_ratios_ne_zero g hmds3 hk _
      (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hmem h)).2).1 rfl)
      (fun h => (Finset.mem_erase.mp (hmem h)).1 rfl), Finset.mem_univ _⟩
  have hval_inj : Set.InjOn val (P_avoid.attach : Set _) := by
    intro S1 _ S2 _ heq
    have hm1 := (Finset.mem_powersetCard.mp S1.2).1
    have hm2 := (Finset.mem_powersetCard.mp S2.2).1
    exact Subtype.ext (mds3_ratios_injective g hmds3 hk hAB _ _
      (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hm1 h)).2).1 rfl)
      (fun h => (Finset.mem_erase.mp (hm1 h)).1 rfl)
      (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hm2 h)).2).1 rfl)
      (fun h => (Finset.mem_erase.mp (hm2 h)).1 rfl) heq)
  change ((Finset.univ.erase (0 : F)) \ img).card = _
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_nz,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Finset.card_image_of_injOn hval_inj, Finset.card_attach, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hAB.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
      show n - 1 - 1 = n - 2 by omega]

/-- Off-diagonal vanishing: `H_{A,j}(g_B) = 0` for `t < j < q - 1` (`A ≠ B`). -/
theorem recipPoly_eval_offdiag_zero [Fintype F] [DecidableEq F]
    (g : Fin n → Fin k → F) (hmds3 : IsMds3 g) (hk : 3 ≤ k) (hn : k + 2 ≤ n)
    {A B : Fin n} (hAB : A ≠ B) {j : ℕ}
    (htj : Fintype.card F - 1 - (n - 2).choose (k - 1) < j)
    (hjq : j < Fintype.card F - 1) :
    MvPolynomial.eval (g B) (recipPoly g A j) = 0 := by
  have heq := congrArg (PowerSeries.coeff j) (recipSeries_eval_offdiag_eq g hmds3 hk hn hAB)
  have hlhs : PowerSeries.coeff j ((1 - PowerSeries.X ^ (Fintype.card F - 1)) *
      PowerSeries.map (MvPolynomial.eval (g B)) (recipSeries g A)) =
      MvPolynomial.eval (g B) (recipPoly g A j) := by
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
    simp [not_le.mpr hjq, PowerSeries.coeff_map, recipPoly]
  rw [hlhs] at heq
  rw [heq]
  -- RHS is a polynomial of degree `≤ |T_{AB}| = t < j`, so its `j`-th coefficient is `0`.
  set T := complementSet g A B
  have hTcard : T.card < j := by rw [complementSet_card g hmds3 hk hn hAB]; exact htj
  rw [coe_poly_prod_one_sub, Polynomial.coeff_coe]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  refine lt_of_le_of_lt (Polynomial.natDegree_prod_le _ _) ?_
  have hsum : ∑ z ∈ T, (1 - Polynomial.C z * Polynomial.X).natDegree ≤ ∑ _z ∈ T, 1 := by
    refine Finset.sum_le_sum fun z _ => ?_
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp only [Polynomial.natDegree_one, max_le_iff, zero_le, true_and]
    exact (Polynomial.natDegree_C_mul_le z Polynomial.X).trans (by simp)
  exact lt_of_le_of_lt (hsum.trans (by simp)) hTcard

/-- Off-diagonal degree-`t` evaluation: `H_{A,t}(g_B) = (-1)^t * ∏_{z ∈ T_{AB}} z`. -/
theorem recipPoly_eval_offdiag_t [Fintype F] [DecidableEq F]
    (g : Fin n → Fin k → F) (hmds3 : IsMds3 g) (hk : 3 ≤ k) (hn : k + 2 ≤ n)
    {A B : Fin n} (hAB : A ≠ B)
    (htq : Fintype.card F - 1 - (n - 2).choose (k - 1) < Fintype.card F - 1) :
    MvPolynomial.eval (g B) (recipPoly g A (Fintype.card F - 1 - (n - 2).choose (k - 1))) =
      (-1 : F) ^ (Fintype.card F - 1 - (n - 2).choose (k - 1)) *
        ∏ z ∈ complementSet g A B, z := by
  set t := Fintype.card F - 1 - (n - 2).choose (k - 1)
  have heq := congrArg (PowerSeries.coeff t) (recipSeries_eval_offdiag_eq g hmds3 hk hn hAB)
  have hlhs : PowerSeries.coeff t ((1 - PowerSeries.X ^ (Fintype.card F - 1)) *
      PowerSeries.map (MvPolynomial.eval (g B)) (recipSeries g A)) =
      MvPolynomial.eval (g B) (recipPoly g A t) := by
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
    simp [not_le.mpr htq, PowerSeries.coeff_map, recipPoly]
  rw [hlhs] at heq
  rw [heq]
  have hprod_coeff : ∀ (S : Finset F),
      PowerSeries.coeff S.card (∏ z ∈ S, (1 - PowerSeries.C z * PowerSeries.X)) =
        (-1 : F) ^ S.card * ∏ z ∈ S, z := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha]
      rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      have hzero : PowerSeries.coeff (S.card + 1) (∏ z ∈ S, (1 - PowerSeries.C z * PowerSeries.X)) = 0 := by
        rw [coe_poly_prod_one_sub, Polynomial.coeff_coe]
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        refine lt_of_le_of_lt (Polynomial.natDegree_prod_le _ _) ?_
        have hsum : ∑ z ∈ S, (1 - Polynomial.C z * Polynomial.X).natDegree ≤ ∑ _z ∈ S, 1 := by
          refine Finset.sum_le_sum fun z _ => ?_
          refine (Polynomial.natDegree_sub_le _ _).trans ?_
          simp only [Polynomial.natDegree_one, max_le_iff, zero_le, true_and]
          exact (Polynomial.natDegree_C_mul_le z Polynomial.X).trans (by simp)
        exact lt_of_le_of_lt (hsum.trans (by simp)) (Nat.lt_succ_self _)
      rw [hzero, zero_sub, ih]
      ring
  have hcard : (complementSet g A B).card = t := complementSet_card g hmds3 hk hn hAB
  rw [← hcard]
  exact hprod_coeff (complementSet g A B)

end ReciprocalSeries

section Case2SignAndRank

variable {F : Type u} [Field F] {k n : ℕ}

/-- Exact sign ratio for `[g_A, R ∪ {B}]` vs `[g_B, R ∪ {A}]` when `A < B` and `A, B ∉ R`. -/
theorem bracket_swap_sign (g : Fin n → Fin k → F) (hk : 2 ≤ k)
    {A B : Fin n} (hAB : A < B) {R : Finset (Fin n)} (hR : R.card = k - 2)
    (hAR : A ∉ R) (hBR : B ∉ R) :
    bracket g (g A) (insert B R) (by rw [Finset.card_insert_of_notMem hBR, hR]; omega) =
      (-1 : F) ^ ((R.filter (fun x => A < x ∧ x < B)).card + 1) *
        bracket g (g B) (insert A R) (by rw [Finset.card_insert_of_notMem hAR, hR]; omega) := by
  classical
  set h1 : (insert B R).card = k - 1 := by rw [Finset.card_insert_of_notMem hBR, hR]; omega
  set h2 : (insert A R).card = k - 1 := by rw [Finset.card_insert_of_notMem hAR, hR]; omega
  set u := (R.filter (fun x => x < A)).card
  set v := (R.filter (fun x => A < x ∧ x < B)).card
  -- Build a common matrix `M` with col 0 = `g_A`, col 1 = `g_B`, cols 2..k-1 = sorted `R`.
  let M : Matrix (Fin k) (Fin k) F := fun i j =>
    if h0 : j.1 = 0 then g A i
    else if h1j : j.1 = 1 then g B i
    else g (R.orderEmbOfFin hR ⟨j.1 - 2, by omega⟩) i
  -- `bracketMatrix g (g A) (insert B R)` is obtained by permuting columns of `M`:
  -- col 0 = 0, cols 1..u+v = R_{<B} (shifted by +1), col u+v+1 = 1 (`g_B`), cols u+v+2..k-1 = R_{>B}.
  -- Its sign is `(-1)^(u + v)`.
  -- Similarly `bracketMatrix g (g B) (insert A R)` has sign `(-1)^(u + 1)`.
  -- Instead of computing the exact cycle sign by hand, we construct the two explicit permutations
  -- using `Equiv.Perm.sign_of_fin_shift` (moving an element left past `m` slots multiplies sign by `(-1)^m`).
  -- Direct proof via adjacent transpositions: moving index `a` to index `b` (with `a ≤ b`)
  -- shifting `{a+1..b}` left by 1 multiplies determinant by `(-1)^(b - a)`.
  let shiftPerm (a b : Fin k) (hab : a ≤ b) : Equiv.Perm (Fin k) :=
    { toFun := fun j =>
        if j = a then b
        else if a < j ∧ j ≤ b then ⟨j.1 - 1, by omega⟩
        else j
      invFun := fun j =>
        if j = b then a
        else if h : a ≤ j ∧ j < b then ⟨j.1 + 1, by have := h.2; omega⟩
        else j
      left_inv := fun j => by
        by_cases hja : j = a
        · subst hja; simp
        · by_cases hmid : a < j ∧ j ≤ b
          · have hne : (⟨j.1 - 1, by omega⟩ : Fin k) ≠ b := by
              intro h; have := congrArg Fin.val h; dsimp at this
              have := hmid.1; have := hmid.2; omega
            have hmid' : a ≤ (⟨j.1 - 1, by omega⟩ : Fin k) ∧ (⟨j.1 - 1, by omega⟩ : Fin k) < b := by
              simp only [Fin.le_def, Fin.lt_def]; have := hmid.1; have := hmid.2; omega
            simp only [ite_eq_right_iff.mpr (fun h => absurd h hja),
              ite_eq_left_iff.mpr (fun h => absurd hmid h),
              ite_eq_right_iff.mpr (fun h => absurd h hne),
              dif_pos hmid']
            ext; dsimp; have := hmid.1; omega
          · have hjb : j ≠ b := fun he => by
              subst he; exact hmid ⟨lt_of_le_of_ne hab (Ne.symm hja), le_rfl⟩
            have hmid' : ¬ (a ≤ j ∧ j < b) := fun ⟨h1, h2⟩ =>
              hmid ⟨lt_of_le_of_ne h1 (Ne.symm hja), h2.le⟩
            simp [hja, hmid, hjb, hmid']
      right_inv := fun j => by
        by_cases hjb : j = b
        · subst hjb; simp
        · by_cases hmid : a ≤ j ∧ j < b
          · have hne : (⟨j.1 + 1, by have := hmid.2; omega⟩ : Fin k) ≠ a := by
              intro h; have := congrArg Fin.val h; dsimp at this
              have := hmid.1; omega
            have hmid' : a < (⟨j.1 + 1, by have := hmid.2; omega⟩ : Fin k) ∧
                (⟨j.1 + 1, by have := hmid.2; omega⟩ : Fin k) ≤ b := by
              simp only [Fin.lt_def, Fin.le_def]; have := hmid.1; have := hmid.2; omega
            simp only [ite_eq_right_iff.mpr (fun h => absurd h hjb),
              dif_pos hmid,
              ite_eq_right_iff.mpr (fun h => absurd h hne),
              ite_eq_left_iff.mpr (fun h => absurd hmid' h)]
            ext; dsimp
          · have hja : j ≠ a := fun he => by
              subst he; exact hmid ⟨le_rfl, lt_of_le_of_ne hab hjb⟩
            have hmid' : ¬ (a < j ∧ j ≤ b) := fun ⟨h1, h2⟩ =>
              hmid ⟨h1.le, lt_of_le_of_ne h2 hjb⟩
            simp [hjb, hmid, hja, hmid'] }
  have hsign_shift : ∀ (d : ℕ) (a : Fin k) (hd : a.1 + d < k),
      (Equiv.Perm.sign (shiftPerm a ⟨a.1 + d, hd⟩ (by simp [Fin.le_def])) : ℤˣ) = (-1 : ℤˣ) ^ d := by
    intro d
    induction d with
    | zero =>
      intro a hd
      have h1eq : shiftPerm a ⟨a.1 + 0, hd⟩ (by simp [Fin.le_def]) = 1 := by
        ext j; simp only [shiftPerm, Equiv.coe_fn_mk, Equiv.Perm.one_apply]
        split_ifs with h1 h2
        · subst h1; simp
        · exfalso; simp only [Fin.lt_def, Fin.le_def] at h2; omega
        · rfl
      rw [h1eq]; simp
    | succ d ih =>
      intro a hd
      set b : Fin k := ⟨a.1 + d, by omega⟩
      set c : Fin k := ⟨a.1 + (d + 1), hd⟩
      have hcomp_fixed : shiftPerm a c (by simp [Fin.le_def, c]) =
          Equiv.swap b c * shiftPerm a b (by simp [Fin.le_def, b]) := by
        ext j
        simp only [Equiv.Perm.mul_apply, shiftPerm, Equiv.coe_fn_mk]
        by_cases hja : j = a
        · subst hja; simp [b, c]
        · by_cases hmid : a < j ∧ j ≤ b
          · have hne_b : (⟨j.1 - 1, by omega⟩ : Fin k) ≠ b := by
              intro h; have := congrArg Fin.val h; dsimp [b] at this
              have h1 : a.1 < j.1 := hmid.1; have h2 : j.1 ≤ a.1 + d := hmid.2; omega
            have hne_c : (⟨j.1 - 1, by omega⟩ : Fin k) ≠ c := by
              intro h; have := congrArg Fin.val h; dsimp [c] at this
              have h1 : a.1 < j.1 := hmid.1; have h2 : j.1 ≤ a.1 + d := hmid.2; omega
            have hmidc : a < j ∧ j ≤ c := ⟨hmid.1, hmid.2.trans (by simp [Fin.le_def, b, c])⟩
            simp only [ite_eq_right_iff.mpr (fun h => absurd h hja),
              ite_eq_left_iff.mpr (fun h => absurd hmid h),
              ite_eq_left_iff.mpr (fun h => absurd hmidc h),
              Equiv.swap_apply_of_ne_of_ne hne_b hne_c]
          · by_cases hjc : j = c
            · subst hjc
              have hmidc : a < c ∧ c ≤ c := ⟨by simp [Fin.lt_def, c], le_rfl⟩
              simp only [ite_eq_right_iff.mpr (fun h => absurd h hja),
                ite_eq_right_iff.mpr (fun h => absurd h hmid),
                ite_eq_left_iff.mpr (fun h => absurd hmidc h),
                Equiv.swap_apply_right]
              simp [b, c]
            · have hmidc : ¬ (a < j ∧ j ≤ c) := fun ⟨hl, hr⟩ =>
                hmid ⟨hl, by
                  simp only [Fin.le_def, b, c] at hr ⊢
                  have : j.1 ≠ a.1 + (d + 1) := fun he => hjc (Fin.ext he)
                  omega⟩
              have hjb : j ≠ b := fun he => by
                subst he
                have hne : b.1 ≠ a.1 := fun hh => hja (Fin.ext hh)
                have hlt : a < b := by simp only [Fin.lt_def, b]; dsimp [b] at hne; omega
                exact hmid ⟨hlt, le_rfl⟩
              simp only [ite_eq_right_iff.mpr (fun h => absurd h hja),
                ite_eq_right_iff.mpr (fun h => absurd h hmid),
                ite_eq_right_iff.mpr (fun h => absurd h hmidc),
                Equiv.swap_apply_of_ne_of_ne hjb hjc]
      rw [hcomp_fixed, map_mul, ih a (by omega), Equiv.Perm.sign_swap (by
        intro h; have := congrArg Fin.val h; dsimp [b, c] at this; omega)]
      rw [pow_succ, mul_comm]
  -- Now compare `R.filter (· < B)` size with `u + v`
  have hB_count : (R.filter (· < B)).card = u + v := by
    have hsplit : R.filter (· < B) = R.filter (· < A) ∪ R.filter (fun x => A < x ∧ x < B) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hxR, hxB⟩
        rcases lt_trichotomy x A with hlt | rfl | hgt
        · exact Or.inl ⟨hxR, hlt⟩
        · exact absurd hxR hAR
        · exact Or.inr ⟨hxR, hgt, hxB⟩
      · rintro (⟨hxR, hxA⟩ | ⟨hxR, _, hxB⟩)
        · exact ⟨hxR, hxA.trans hAB⟩
        · exact ⟨hxR, hxB⟩
    have hdisj : Disjoint (R.filter (· < A)) (R.filter (fun x => A < x ∧ x < B)) :=
      Finset.disjoint_left.mpr fun x h1 h2 =>
        lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
  -- Compare `bracketMatrix g (g A) (insert B R)` and `bracketMatrix g (g B) (insert A R)`
  -- to `M` via `shiftPerm 1 (u + v + 1)` and `shiftPerm 1 (u + 1) * swap 0 1`!
  have hu_lt : u < k - 1 := by
    calc u ≤ R.card := Finset.card_filter_le _ _
      _ = k - 2 := hR
      _ < k - 1 := by omega
  have huv_lt : u + v < k - 1 := by
    calc u + v = (R.filter (· < B)).card := hB_count.symm
      _ ≤ R.card := Finset.card_filter_le _ _
      _ = k - 2 := hR
      _ < k - 1 := by omega
  let p1 : Equiv.Perm (Fin k) := shiftPerm ⟨1, by omega⟩ ⟨u + v + 1, by omega⟩ (by simp [Fin.le_def])
  let p2 : Equiv.Perm (Fin k) :=
    Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * shiftPerm ⟨1, by omega⟩ ⟨u + 1, by omega⟩ (by simp [Fin.le_def])
  have hord_insert : ∀ (x : Fin n) (hx : x ∉ R) (pos : ℕ) (hpos : pos = (R.filter (· < x)).card)
      (hpl : pos < k - 1),
      let hxr : (insert x R).card = k - 1 := by rw [Finset.card_insert_of_notMem hx, hR]; omega
      ∀ (j : Fin (k - 1)),
        (insert x R).orderEmbOfFin hxr j =
          if hj0 : j.1 = pos then x
          else if hj : j.1 < pos then R.orderEmbOfFin hR ⟨j.1, by omega⟩
          else R.orderEmbOfFin hR ⟨j.1 - 1, by omega⟩ := by
    intro x hx pos hpos hpl hxr
    -- Uniqueness of strictly monotone map `Fin (k - 1) → Fin n` with image `insert x R`!
    let f : Fin (k - 1) → Fin n := fun j =>
      if hj0 : j.1 = pos then x
      else if hj : j.1 < pos then R.orderEmbOfFin hR ⟨j.1, by omega⟩
      else R.orderEmbOfFin hR ⟨j.1 - 1, by omega⟩
    have hR_lt : ∀ (i : Fin (k - 2)), R.orderEmbOfFin hR i < x ↔ i.1 < pos := by
      intro i
      -- `i.1 < |R.filter (< x)| ↔ R.orderEmbOfFin hR i < x`
      have hcount_i : (R.filter (· < R.orderEmbOfFin hR i)).card = i.1 := by
        have h1 : (Finset.univ.filter (fun t : Fin (k - 2) => t < i)).card = i.1 := by
          have heq : Finset.univ.filter (fun t : Fin (k - 2) => t < i) =
              (Finset.range i.1).attach.image (fun m => ⟨m.1, lt_trans (Finset.mem_range.mp m.2) i.2⟩) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range, Fin.lt_def]
            exact ⟨fun h => ⟨t.1, h, Fin.ext rfl⟩, fun ⟨m, hm, he⟩ => by simpa [← he] using hm⟩
          rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
              Finset.card_attach, Finset.card_range]
        rw [← h1]
        refine Finset.card_bij (fun y hy =>
          have hmem : y ∈ Set.range (R.orderEmbOfFin hR) := by
            rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hy).1
          hmem.choose) ?_ ?_ ?_
        · intro y hy
          have hmem : y ∈ Set.range (R.orderEmbOfFin hR) := by
            rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hy).1
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← (R.orderEmbOfFin hR).lt_iff_lt, hmem.choose_spec]
          exact (Finset.mem_filter.mp hy).2
        · intro y1 hy1 y2 hy2 heq
          have hm1 : y1 ∈ Set.range (R.orderEmbOfFin hR) := by
            rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hy1).1
          have hm2 : y2 ∈ Set.range (R.orderEmbOfFin hR) := by
            rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hy2).1
          rw [← hm1.choose_spec, ← hm2.choose_spec, heq]
        · intro t ht
          refine ⟨R.orderEmbOfFin hR t, Finset.mem_filter.mpr
            ⟨Finset.orderEmbOfFin_mem R hR t,
             (R.orderEmbOfFin hR).lt_iff_lt.mpr (Finset.mem_filter.mp ht).2⟩, ?_⟩
          have hmem : R.orderEmbOfFin hR t ∈ Set.range (R.orderEmbOfFin hR) := ⟨t, rfl⟩
          exact (R.orderEmbOfFin hR).injective hmem.choose_spec
      constructor
      · intro hlt
        rw [hpos, ← hcount_i]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
            (Finset.mem_filter.mp hy).2.trans hlt⟩,
           fun heq => by
            have hmem : R.orderEmbOfFin hR i ∈ R.filter (· < x) :=
              Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem R hR i, hlt⟩
            rw [← heq] at hmem
            exact lt_irrefl _ (Finset.mem_filter.mp hmem).2⟩)
      · intro hi
        by_contra hge
        push Not at hge
        have hne : x ≠ R.orderEmbOfFin hR i := fun h => hx (h ▸ Finset.orderEmbOfFin_mem R hR i)
        have hlt : x < R.orderEmbOfFin hR i := lt_of_le_of_ne hge hne
        have hle : (R.filter (· < x)).card ≤ (R.filter (· < R.orderEmbOfFin hR i)).card :=
          Finset.card_le_card fun y hy =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.trans hlt⟩
        rw [← hpos, hcount_i] at hle
        omega
    have hsm : StrictMono f := fun a b hab => by
      have hab' : a.1 < b.1 := hab
      dsimp only [f]
      by_cases ha : a.1 = pos
      · have hb : b.1 ≠ pos := by omega
        have hbn : ¬ b.1 < pos := by omega
        rw [dif_pos ha, dif_neg hb, dif_neg hbn]
        exact not_le.mp (fun hle => by
          have hne : R.orderEmbOfFin hR ⟨b.1 - 1, by omega⟩ ≠ x :=
            fun h => hx (h ▸ Finset.orderEmbOfFin_mem R hR _)
          have hlt := lt_of_le_of_ne hle hne
          have hlt' := (hR_lt ⟨b.1 - 1, by omega⟩).mp hlt
          dsimp at hlt'
          omega)
      · by_cases ha' : a.1 < pos
        · rw [dif_neg ha, dif_pos ha']
          by_cases hb : b.1 = pos
          · rw [dif_pos hb]; exact (hR_lt ⟨a.1, by omega⟩).mpr ha'
          · by_cases hb' : b.1 < pos
            · rw [dif_neg hb, dif_pos hb']
              exact (R.orderEmbOfFin hR).lt_iff_lt.mpr (by simp [Fin.lt_def, hab'])
            · rw [dif_neg hb, dif_neg hb']
              exact (R.orderEmbOfFin hR).lt_iff_lt.mpr (by simp [Fin.lt_def]; omega)
        · have hb : b.1 ≠ pos := by omega
          have hbn : ¬ b.1 < pos := by omega
          rw [dif_neg ha, dif_neg ha', dif_neg hb, dif_neg hbn]
          exact (R.orderEmbOfFin hR).lt_iff_lt.mpr (by simp [Fin.lt_def]; omega)
    have hrange : ∀ j : Fin (k - 1), f j ∈ insert x R := fun j => by
      dsimp only [f]
      split_ifs
      · exact Finset.mem_insert_self x R
      · exact Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem R hR _)
      · exact Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem R hR _)
    have hfe := Finset.orderEmbOfFin_unique hxr hrange hsm
    exact fun j => (congrFun hfe j).symm
  -- Express both `bracketMatrix`es as column permutations of `M` via `p1.symm` and `p2'.symm`.
  have hM1' : bracketMatrix g (g A) (insert B R) h1 = M.submatrix id p1.symm := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq]
    by_cases hj0 : j.1 = 0
    · have hp : (p1.symm j).1 = 0 := by
        have hjb : j ≠ ⟨u + v + 1, by omega⟩ := by simp [Fin.ext_iff, hj0]
        have hnm : ¬ (⟨1, by omega⟩ ≤ j ∧ j < ⟨u + v + 1, by omega⟩) := by
          simp [Fin.le_def, hj0]
        simp [p1, shiftPerm, hjb, hnm, hj0]
      simp [bracketMatrix, M, hj0, hp]
    · simp only [bracketMatrix, dif_neg hj0]
      rw [hord_insert B hBR (u + v) hB_count.symm huv_lt ⟨j.1 - 1, by omega⟩]
      by_cases hje : j.1 - 1 = u + v
      · have hj_eq : j = ⟨u + v + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hp : p1.symm j = ⟨1, by omega⟩ := by simp [p1, shiftPerm, hj_eq]
        rw [dif_pos hje, hp]
        simp [M]
      · by_cases hjl : j.1 - 1 < u + v
        · have hjb : j ≠ ⟨u + v + 1, by omega⟩ := by simp [Fin.ext_iff]; omega
          have hmid : (⟨1, by omega⟩ : Fin k) ≤ j ∧ j < ⟨u + v + 1, by omega⟩ := by
            simp [Fin.le_def, Fin.lt_def]; omega
          have hp : (p1.symm j).1 = j.1 + 1 := by
            simp [p1, shiftPerm, hjb, hmid]
          rw [dif_neg hje, dif_pos hjl]
          simp only [M, hp, show j.1 + 1 ≠ 0 by omega, show j.1 + 1 ≠ 1 by omega, ↓reduceDIte]
          congr 2
        · have hjb : j ≠ ⟨u + v + 1, by omega⟩ := by simp [Fin.ext_iff]; omega
          have hnm : ¬ ((⟨1, by omega⟩ : Fin k) ≤ j ∧ j < ⟨u + v + 1, by omega⟩) := by
            simp [Fin.le_def, Fin.lt_def]; omega
          have hp : (p1.symm j).1 = j.1 := by
            simp [p1, shiftPerm, hjb, hnm]
          rw [dif_neg hje, dif_neg hjl]
          simp only [M, hp, hj0, show j.1 ≠ 1 by omega, ↓reduceDIte]
          congr 2
  -- `p2' = shiftPerm 1 (u+1) * swap 0 1`, so `p2'.symm = swap 0 1 * (shiftPerm 1 (u+1)).symm`.
  let p2' : Equiv.Perm (Fin k) :=
    shiftPerm ⟨1, by omega⟩ ⟨u + 1, by omega⟩ (by simp [Fin.le_def]) *
      Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hM2_ok : bracketMatrix g (g B) (insert A R) h2 = M.submatrix id p2'.symm := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq]
    have hp : p2'.symm j = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
        ((shiftPerm ⟨1, by omega⟩ ⟨u + 1, by omega⟩ (by simp [Fin.le_def])).symm j) := by
      rfl
    rw [hp]
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      have hs : (shiftPerm ⟨1, by omega⟩ ⟨u + 1, by omega⟩ (by simp [Fin.le_def])).symm j =
          ⟨0, by omega⟩ := by
        rw [hj_eq]
        have hne : (⟨0, by omega⟩ : Fin k) ≠ ⟨u + 1, by omega⟩ := by simp [Fin.ext_iff]
        have hnm : ¬ ((⟨1, by omega⟩ : Fin k) ≤ ⟨0, by omega⟩ ∧ (⟨0, by omega⟩ : Fin k) < ⟨u + 1, by omega⟩) := by
          simp [Fin.le_def]
        simp [shiftPerm, hne, hnm]
      rw [hs, Equiv.swap_apply_left]
      simp [bracketMatrix, M, hj0]
    · simp only [bracketMatrix, dif_neg hj0]
      rw [hord_insert A hAR u rfl hu_lt ⟨j.1 - 1, by omega⟩]
      by_cases hje : j.1 - 1 = u
      · have hj_eq : j = ⟨u + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hs : (shiftPerm ⟨1, by omega⟩ ⟨u + 1, by omega⟩ (by simp [Fin.le_def])).symm j =
            ⟨1, by omega⟩ := by
          simp only [hj_eq, shiftPerm, Equiv.symm_mk, Equiv.coe_fn_mk, ↓reduceIte]
        rw [dif_pos hje, hs, Equiv.swap_apply_right]
        simp [M]
      · by_cases hjl : j.1 - 1 < u
        · have hjb : j ≠ ⟨u + 1, by omega⟩ := by simp [Fin.ext_iff]; omega
          have hmid : (⟨1, by omega⟩ : Fin k) ≤ j ∧ j < ⟨u + 1, by omega⟩ := by
            simp [Fin.le_def, Fin.lt_def]; omega
          have hs : ((shiftPerm ⟨1, by omega⟩ ⟨u + 1, by omega⟩ (by simp [Fin.le_def])).symm j).1 =
              j.1 + 1 := by simp [shiftPerm, hjb, hmid]
          have hne0 : (shiftPerm ⟨1, by omega⟩ ⟨u + 1, by omega⟩ (by simp [Fin.le_def])).symm j ≠ ⟨0, by omega⟩ := by
            simp [Fin.ext_iff, hs]
          have hne1 : (shiftPerm ⟨1, by omega⟩ ⟨u + 1, by omega⟩ (by simp [Fin.le_def])).symm j ≠ ⟨1, by omega⟩ := by
            simp [Fin.ext_iff, hs]; omega
          rw [dif_neg hje, dif_pos hjl, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
          simp only [M, hs, show j.1 + 1 ≠ 0 by omega, show j.1 + 1 ≠ 1 by omega, ↓reduceDIte]
          congr 2
        · have hjb : j ≠ ⟨u + 1, by omega⟩ := by simp [Fin.ext_iff]; omega
          have hnm : ¬ ((⟨1, by omega⟩ : Fin k) ≤ j ∧ j < ⟨u + 1, by omega⟩) := by
            simp [Fin.le_def, Fin.lt_def]; omega
          have hs : ((shiftPerm ⟨1, by omega⟩ ⟨u + 1, by omega⟩ (by simp [Fin.le_def])).symm j).1 =
              j.1 := by simp [shiftPerm, hjb, hnm]
          have hne0 : (shiftPerm ⟨1, by omega⟩ ⟨u + 1, by omega⟩ (by simp [Fin.le_def])).symm j ≠ ⟨0, by omega⟩ := by
            simp [Fin.ext_iff, hs, hj0]
          have hne1 : (shiftPerm ⟨1, by omega⟩ ⟨u + 1, by omega⟩ (by simp [Fin.le_def])).symm j ≠ ⟨1, by omega⟩ := by
            simp [Fin.ext_iff, hs]; omega
          rw [dif_neg hje, dif_neg hjl, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
          simp only [M, hs, hj0, show j.1 ≠ 1 by omega, ↓reduceDIte]
          congr 2
  unfold bracket
  rw [hM1', hM2_ok, Matrix.det_permute', Matrix.det_permute']
  have hsign1 : ((Equiv.Perm.sign p1.symm : ℤˣ) : F) = (-1 : F) ^ (u + v) := by
    change ((Equiv.Perm.sign p1⁻¹ : ℤˣ) : F) = (-1 : F) ^ (u + v)
    rw [Equiv.Perm.sign_inv]
    have hs := hsign_shift (u + v) ⟨1, by omega⟩ (by dsimp; omega)
    have hp_eq : p1 = shiftPerm ⟨1, by omega⟩ ⟨1 + (u + v), by omega⟩ (by simp [Fin.le_def]) := by
      have hfin : (⟨u + v + 1, by omega⟩ : Fin k) = ⟨1 + (u + v), by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [p1, hfin]
    rw [hp_eq, hs]
    push_cast; rfl
  have hsign2 : ((Equiv.Perm.sign p2'.symm : ℤˣ) : F) = (-1 : F) ^ (u + 1) := by
    change ((Equiv.Perm.sign p2'⁻¹ : ℤˣ) : F) = (-1 : F) ^ (u + 1)
    rw [Equiv.Perm.sign_inv, map_mul, Equiv.Perm.sign_swap (by simp [Fin.ext_iff])]
    have hs := hsign_shift u ⟨1, by omega⟩ (by dsimp; omega)
    have hpe : shiftPerm ⟨1, by omega⟩ ⟨u + 1, by omega⟩ (by simp [Fin.le_def]) =
        shiftPerm ⟨1, by omega⟩ ⟨1 + u, by omega⟩ (by simp [Fin.le_def]) := by
      have hfin : (⟨u + 1, by omega⟩ : Fin k) = ⟨1 + u, by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [hfin]
    rw [hpe, hs]
    simp [pow_succ, mul_comm]
  rw [hsign1, hsign2, ← mul_assoc]
  congr 1
  have : (-1 : F) ^ (v + 1) * (-1 : F) ^ (u + 1) = (-1 : F) ^ (u + v) := by
    rw [← pow_add, show v + 1 + (u + 1) = (u + v) + 2 by omega, pow_add]
    norm_num
  exact this.symm

/-- Case 2 linear algebra: the matrix `J_n - I_n` with any single column `B₀` deleted has
surjective row space onto `Fin n \ {B₀} → F` (equivalently, `n - 1` linearly independent columns). -/
theorem J_sub_I_deleted_surjective {n : ℕ} (_hn : 2 ≤ n) (B₀ A₀ : Fin n) (hAB : A₀ ≠ B₀) :
    ∃ w : Fin n → F,
      (∀ B : Fin n, B ≠ B₀ → (∑ A : Fin n, w A * (if A = B then (0 : F) else 1)) =
        if B = A₀ then 1 else 0) := by
  classical
  refine ⟨fun A => if A = A₀ then -1 else if A = B₀ then 1 else 0, ?_⟩
  intro B hB
  have hsum : ∑ A : Fin n, (if A = A₀ then (-1 : F) else if A = B₀ then 1 else 0) = 0 := by
    have h1 : ∀ A : Fin n, (if A = A₀ then (-1 : F) else if A = B₀ then 1 else 0) =
        (if A = A₀ then -1 else 0) + (if A = B₀ then 1 else 0) := fun A => by
      by_cases h1 : A = A₀
      · subst h1; simp [hAB]
      · simp [h1]
    simp_rw [h1]
    rw [Finset.sum_add_distrib]
    simp
  have hrew : ∀ A : Fin n, (if A = B then (0 : F) else 1) = 1 - (if A = B then 1 else 0) := fun A => by
    split_ifs <;> ring
  simp_rw [hrew, mul_sub, mul_one, Finset.sum_sub_distrib, hsum, zero_sub]
  by_cases hBA : B = A₀ <;> simp [hB, hBA]

end Case2SignAndRank

section KummerCase3

/-- Kummer/Lucas base-`p` carry-free criterion (from Mathlib's `lucas_theorem_nat`):
if `¬ p ∣ (m + t).choose t` for prime `p`, then for every digit `i`, `m / p^i % p + t / p^i % p < p`. -/
theorem lucas_no_carry {p m t : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ (m + t).choose t) (i : ℕ) :
    (m + t) / p ^ i % p = m / p ^ i % p + t / p ^ i % p := by
  haveI : Fact p.Prime := ⟨hp⟩
  -- Apply `Nat.choose_modEq_prod_range_choose_nat` with `a > i` large enough
  have ha : ∃ a : ℕ, i < a ∧ m + t < p ^ a ∧ t < p ^ a := by
    refine ⟨max (i + 1) (m + t + 1), by omega, ?_, ?_⟩
    · exact lt_of_le_of_lt (by omega) (Nat.lt_pow_self hp.one_lt)
    · exact lt_of_le_of_lt (by omega) (Nat.lt_pow_self hp.one_lt)
  obtain ⟨a, hia, hmt_lt, ht_lt⟩ := ha
  have hluc := Choose.choose_modEq_prod_range_choose_nat (p := p) hmt_lt ht_lt
  have hprod_ndvd : ¬ p ∣ ∏ r ∈ Finset.range a, ((m + t) / p ^ r % p).choose (t / p ^ r % p) := by
    intro hdvd
    apply hndvd
    rw [Nat.dvd_iff_mod_eq_zero] at hdvd ⊢
    change (m + t).choose t % p = _ % p at hluc
    exact hluc.trans hdvd
  have hle_all : ∀ r < a, t / p ^ r % p ≤ (m + t) / p ^ r % p := fun r hr => by
    by_contra hgt
    push Not at hgt
    apply hprod_ndvd
    have h0 : ((m + t) / p ^ r % p).choose (t / p ^ r % p) = 0 := Nat.choose_eq_zero_of_lt hgt
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr hr) h0]
    exact dvd_zero p
  -- By induction on `k`, prove `m / p^k + t / p^k = (m + t) / p^k` and digit equality for all `k ≤ a`!
  have hcarry : ∀ r ≤ a, (m + t) / p ^ r = m / p ^ r + t / p ^ r := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ihr =>
      intro hr
      have hprev := ihr (by omega)
      have hle := hle_all r (by omega)
      have hdm : m / p ^ r = p * (m / p ^ (r + 1)) + m / p ^ r % p := by
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
        exact (Nat.div_add_mod _ _).symm
      have hdt : t / p ^ r = p * (t / p ^ (r + 1)) + t / p ^ r % p := by
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
        exact (Nat.div_add_mod _ _).symm
      have hdmt : (m + t) / p ^ r = p * ((m + t) / p ^ (r + 1)) + (m + t) / p ^ r % p := by
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
        exact (Nat.div_add_mod _ _).symm
      have hmod_m : m / p ^ r % p < p := Nat.mod_lt _ hp.pos
      have hmod_t : t / p ^ r % p < p := Nat.mod_lt _ hp.pos
      have hmod_mt : (m + t) / p ^ r % p < p := Nat.mod_lt _ hp.pos
      have hsum_eq : p * ((m + t) / p ^ (r + 1)) + (m + t) / p ^ r % p =
          p * (m / p ^ (r + 1) + t / p ^ (r + 1)) + (m / p ^ r % p + t / p ^ r % p) := by
        linarith
      -- Either no carry (mod sum < p) or carry 1 (mod sum ≥ p, forcing `(m+t)/p^r % p < t/p^r % p`!).
      by_cases hlt_p : m / p ^ r % p + t / p ^ r % p < p
      · have : (m + t) / p ^ (r + 1) = m / p ^ (r + 1) + t / p ^ (r + 1) := by
          have := congrArg (· / p) hsum_eq
          rw [Nat.mul_add_div hp.pos, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hmod_mt,
              Nat.div_eq_of_lt hlt_p, add_zero, add_zero] at this
          exact this
        exact this
      · exfalso
        have hsum_ge : p ≤ m / p ^ r % p + t / p ^ r % p := by omega
        have hmt_val : (m + t) / p ^ r % p = m / p ^ r % p + t / p ^ r % p - p := by
          have h1 := congrArg (· % p) hsum_eq
          rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_mt] at h1
          have h2 : (m / p ^ r % p + t / p ^ r % p) % p =
              m / p ^ r % p + t / p ^ r % p - p := by
            rw [Nat.mod_eq_sub_mod hsum_ge, Nat.mod_eq_of_lt (by omega)]
          exact h1.trans h2
        omega
  have hc1 := hcarry i (by omega)
  have hc2 := hcarry (i + 1) (by omega)
  have hdm : m / p ^ i = p * (m / p ^ (i + 1)) + m / p ^ i % p := by
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; exact (Nat.div_add_mod _ _).symm
  have hdt : t / p ^ i = p * (t / p ^ (i + 1)) + t / p ^ i % p := by
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; exact (Nat.div_add_mod _ _).symm
  have hdmt : (m + t) / p ^ i = p * ((m + t) / p ^ (i + 1)) + (m + t) / p ^ i % p := by
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; exact (Nat.div_add_mod _ _).symm
  have h3 : p * ((m + t) / p ^ (i + 1)) = p * (m / p ^ (i + 1)) + p * (t / p ^ (i + 1)) := by
    rw [hc2, mul_add]
  omega

/-- Converse of `lucas_no_carry`: if adding `m` and `j` in base `p` has no carries,
then `¬ p ∣ (m + j).choose j`. -/
theorem lucas_ndvd_of_no_carry {p m j : ℕ} (hp : p.Prime)
    (hnc : ∀ i : ℕ, m / p ^ i % p + j / p ^ i % p < p) :
    ¬ p ∣ (m + j).choose j := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hdigit : ∀ i : ℕ, (m + j) / p ^ i % p = m / p ^ i % p + j / p ^ i % p := by
    have hcarry : ∀ i : ℕ, (m + j) / p ^ i = m / p ^ i + j / p ^ i := by
      intro i; induction i with
      | zero => simp
      | succ i ih =>
        have hdm : m / p ^ i = p * (m / p ^ (i + 1)) + m / p ^ i % p := by
          rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; exact (Nat.div_add_mod _ _).symm
        have hdj : j / p ^ i = p * (j / p ^ (i + 1)) + j / p ^ i % p := by
          rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; exact (Nat.div_add_mod _ _).symm
        have hsum : (m + j) / p ^ i = p * (m / p ^ (i + 1) + j / p ^ (i + 1)) +
            (m / p ^ i % p + j / p ^ i % p) := by linarith
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hsum,
            Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (hnc i), add_zero]
        rfl
    intro i
    have hdm : m / p ^ i = p * (m / p ^ (i + 1)) + m / p ^ i % p := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; exact (Nat.div_add_mod _ _).symm
    have hdj : j / p ^ i = p * (j / p ^ (i + 1)) + j / p ^ i % p := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; exact (Nat.div_add_mod _ _).symm
    have hdmj : (m + j) / p ^ i = p * ((m + j) / p ^ (i + 1)) + (m + j) / p ^ i % p := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; exact (Nat.div_add_mod _ _).symm
    have h1 := hcarry i; have h2 := hcarry (i + 1)
    have h3 : p * ((m + j) / p ^ (i + 1)) = p * (m / p ^ (i + 1)) + p * (j / p ^ (i + 1)) := by
      rw [h2, mul_add]
    omega
  set a := m + j + 1
  have hmj_lt : m + j < p ^ a := lt_of_le_of_lt (by omega) (Nat.lt_pow_self hp.one_lt)
  have hj_lt : j < p ^ a := lt_of_le_of_lt (by omega) (Nat.lt_pow_self hp.one_lt)
  have hluc := Choose.choose_modEq_prod_range_choose_nat (p := p) hmj_lt hj_lt
  intro hdvd
  rw [Nat.dvd_iff_mod_eq_zero] at hdvd
  have hprod0 : p ∣ ∏ i ∈ Finset.range a, ((m + j) / p ^ i % p).choose (j / p ^ i % p) := by
    rw [Nat.dvd_iff_mod_eq_zero]
    change (m + j).choose j % p = _ % p at hluc
    exact hluc.symm.trans hdvd
  have hex_i : ∃ i ∈ Finset.range a, p ∣ ((m + j) / p ^ i % p).choose (j / p ^ i % p) := by
    have hprime_prod : ∀ (S : Finset ℕ) (f : ℕ → ℕ), p ∣ ∏ i ∈ S, f i → ∃ i ∈ S, p ∣ f i := by
      intro S f
      induction S using Finset.induction_on with
      | empty => intro h; simp at h; exact absurd h hp.ne_one
      | insert x S hx ih =>
        intro h; rw [Finset.prod_insert hx] at h
        rcases hp.dvd_mul.mp h with hx' | hS'
        · exact ⟨x, Finset.mem_insert_self x S, hx'⟩
        · obtain ⟨i, hi, hid⟩ := ih hS'
          exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩
    exact hprime_prod _ _ hprod0
  obtain ⟨i, _, hi⟩ := hex_i
  rw [hdigit i] at hi
  have hne : ¬ p ∣ (m / p ^ i % p + j / p ^ i % p).choose (j / p ^ i % p) := by
    have hfac : (m / p ^ i % p + j / p ^ i % p).choose (j / p ^ i % p) *
        ((m / p ^ i % p).factorial * (j / p ^ i % p).factorial) =
        (m / p ^ i % p + j / p ^ i % p).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (j / p ^ i % p) (m / p ^ i % p))
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    intro hpch
    have hpfac : p ∣ (m / p ^ i % p + j / p ^ i % p).factorial := by
      rw [← hfac]; exact dvd_mul_of_dvd_left hpch _
    have hlt := hnc i
    have hnd : ¬ p ∣ (m / p ^ i % p + j / p ^ i % p).factorial := by
      have hfac_nd : ∀ N : ℕ, N < p → ¬ p ∣ N.factorial := by
        intro N
        induction N with
        | zero => intro _ h; exact hp.not_dvd_one h
        | succ N ih =>
          intro hN h
          rw [Nat.factorial_succ] at h
          rcases hp.dvd_mul.mp h with h1 | h2
          · exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos N) hN h1
          · exact ih (by omega) h2
      exact hfac_nd _ hlt
    exact hnd hpfac
  exact hne hi

/-- Theorem 1, Case 3 (Kummer base-`p` degree lift):
if `p` is prime, `1 ≤ Dk`, `t < Dk`, `p ∣ Dk.choose (t + 1)`, and `¬ p ∣ (Dk - 1).choose t`,
then `r := padicValNat p Dk ≥ 1`, and `j := (t / p^r + 1) * p^r` satisfies
`t < j ≤ Dk` and `¬ p ∣ (Dk - t + j - 1).choose j`. -/
theorem kummer_case3_degree {p Dk t : ℕ} (hp : p.Prime) (hDk : 1 ≤ Dk) (ht : t < Dk)
    (h1 : p ∣ Dk.choose (t + 1)) (h2 : ¬ p ∣ (Dk - 1).choose t) :
    let r := multiplicity p Dk
    let j := (t / p ^ r + 1) * p ^ r
    1 ≤ r ∧ t < j ∧ j ≤ Dk ∧ ¬ p ∣ (Dk - t + j - 1).choose j := by
  haveI : Fact p.Prime := ⟨hp⟩
  set r := multiplicity p Dk
  set j := (t / p ^ r + 1) * p ^ r
  have hid : Dk * (Dk - 1).choose t = (t + 1) * Dk.choose (t + 1) := by
    have := Nat.add_one_mul_choose_eq (Dk - 1) t
    rw [show Dk - 1 + 1 = Dk by omega] at this
    linarith
  have hval_gt : multiplicity p (t + 1) < r := by
    have hDk_ne : Dk ≠ 0 := by omega
    have hch1_ne : (Dk - 1).choose t ≠ 0 := by
      exact Nat.ne_of_gt (Nat.choose_pos (by omega))
    have hch2_ne : Dk.choose (t + 1) ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
    have ht1_ne : t + 1 ≠ 0 := Nat.succ_ne_zero t
    have hv_eq := congrArg (multiplicity p) hid
    rw [Nat.multiplicity_mul hDk_ne hch1_ne, Nat.multiplicity_mul ht1_ne hch2_ne] at hv_eq
    have hv_ch1 : multiplicity p ((Dk - 1).choose t) = 0 := multiplicity_eq_zero_of_not_dvd h2
    have hv_ch2 : 1 ≤ multiplicity p (Dk.choose (t + 1)) :=
      (multiplicity_dvd_iff_le hch2_ne).mp (by simpa using h1)
    omega
  have hr_ge : 1 ≤ r := by omega
  set pr := p ^ r
  have hpr_pos : 0 < pr := pow_pos hp.pos r
  have hpr_dvd : pr ∣ Dk := pow_multiplicity_dvd p Dk
  obtain ⟨M, hM_eq⟩ := hpr_dvd
  have hM_pos : 1 ≤ M := by
    rcases M with _ | M
    · simp at hM_eq; omega
    · omega
  have hp_ndvd_M : ¬ p ∣ M := by
    intro hpdvd
    have hpow_dvd : p ^ (r + 1) ∣ Dk := by
      rw [hM_eq, pow_succ]
      obtain ⟨M', rfl⟩ := hpdvd
      exact ⟨M', by ring⟩
    have hle := (multiplicity_dvd_iff_le (show Dk ≠ 0 by omega)).mp hpow_dvd
    omega
  have ht_lt_j : t < j := by
    have h1 := Nat.div_add_mod t pr
    have h2 := Nat.mod_lt t hpr_pos
    have hj_def : j = (t / pr + 1) * pr := rfl
    nlinarith
  have hj_le_Dk : j ≤ Dk := by
    have hdiv_lt : t / pr < M := by
      rw [Nat.div_lt_iff_lt_mul hpr_pos]
      simpa [mul_comm, hM_eq] using ht
    calc j = (t / pr + 1) * pr := rfl
      _ ≤ M * pr := Nat.mul_le_mul_right pr (by omega)
      _ = Dk := by rw [mul_comm, hM_eq]
  set m := Dk - t - 1
  have hm_eq : m + t = Dk - 1 := by omega
  have hndvd_mt : ¬ p ∣ (m + t).choose t := by rwa [hm_eq]
  have hnc_mt : ∀ i : ℕ, m / p ^ i % p + t / p ^ i % p < p := fun i => by
    have hdig := lucas_no_carry hp hndvd_mt i
    have hlt := Nat.mod_lt ((m + t) / p ^ i) hp.pos
    omega
  -- `r`-th digit of `Dk - 1` is `(M % p) - 1 ≤ p - 2`, so `m_r + t_r ≤ p - 2`!
  have hDr_lt : (Dk - 1) / pr % p ≤ p - 2 := by
    have hdiv : (Dk - 1) / pr = M - 1 := by
      have : Dk - 1 = pr * (M - 1) + (pr - 1) := by
        have hmul_sub : pr * (M - 1) = pr * M - pr := by simpa using Nat.mul_sub_left_distrib pr M 1
        have hle_pr : pr ≤ pr * M := Nat.le_mul_of_pos_right pr (by omega)
        omega
      rw [this, Nat.mul_add_div hpr_pos, Nat.div_eq_of_lt (by omega : pr - 1 < pr), add_zero]
    rw [hdiv]
    have hM_mod_pos : 1 ≤ M % p := by
      have : M % p ≠ 0 := fun h0 => hp_ndvd_M (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hM_mod_lt : M % p < p := Nat.mod_lt M hp.pos
    have hsub : (M - 1) % p = M % p - 1 := by
      have := Nat.div_add_mod M p
      have : M - 1 = p * (M / p) + (M % p - 1) := by omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]; omega
  have hp2 : 2 ≤ p := hp.two_le
  have htr_le : t / pr % p ≤ p - 2 := by
    have hdig := lucas_no_carry hp hndvd_mt r
    rw [hm_eq] at hdig
    change (Dk - 1) / pr % p = m / pr % p + t / pr % p at hdig
    omega
  -- Digits of `j = (t / pr + 1) * pr`:
  -- for `i < r`, `j_i = 0`; for `i = r`, `j_r = t_r + 1`; for `i > r`, `j_i = t_i`.
  have hnc_mj : ∀ i : ℕ, m / p ^ i % p + j / p ^ i % p < p := by
    intro i
    by_cases hir : i < r
    · have hdiv_j : j / p ^ i = (t / pr + 1) * p ^ (r - i) := by
        have hpow_split : pr = p ^ i * p ^ (r - i) := by
          dsimp only [pr]; rw [← pow_add, show i + (r - i) = r by omega]
        calc j / p ^ i = ((t / pr + 1) * (p ^ i * p ^ (r - i))) / p ^ i := by
              have hj_def : j = (t / pr + 1) * pr := rfl
              rw [hj_def]; conv_lhs => arg 1; rhs; rw [hpow_split]
          _ = (p ^ i * ((t / pr + 1) * p ^ (r - i))) / p ^ i := by congr 1; ring
          _ = (t / pr + 1) * p ^ (r - i) := Nat.mul_div_cancel_left _ (pow_pos hp.pos i)
      have hmod0 : j / p ^ i % p = 0 := by
        rw [hdiv_j, show r - i = (r - i - 1) + 1 by omega, pow_succ]
        simp [Nat.mul_mod]
      rw [hmod0, add_zero]
      exact Nat.mod_lt _ hp.pos
    · have hge : r ≤ i := by omega
      have hdiv_j : j / p ^ i = (t / pr + 1) / p ^ (i - r) := by
        have hpow_split : p ^ i = pr * p ^ (i - r) := by
          dsimp only [pr]; rw [← pow_add, show r + (i - r) = i by omega]
        rw [hpow_split, ← Nat.div_div_eq_div_mul]
        dsimp only [j]
        rw [Nat.mul_div_cancel _ hpr_pos]
      have hdiv_t : t / p ^ i = (t / pr) / p ^ (i - r) := by
        have hpow_split : p ^ i = pr * p ^ (i - r) := by
          dsimp only [pr]; rw [← pow_add, show r + (i - r) = i by omega]
        rw [hpow_split, ← Nat.div_div_eq_div_mul]
      by_cases heq : i = r
      · subst heq
        have hjr : j / p ^ r % p = t / pr % p + 1 := by
          rw [hdiv_j, Nat.sub_self, pow_zero, Nat.div_one]
          have hdm := Nat.div_add_mod (t / pr) p
          have hlt : t / pr % p + 1 < p := by omega
          have heq1 : t / pr + 1 = p * (t / pr / p) + (t / pr % p + 1) := by omega
          rw [heq1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        rw [hjr]
        have hdig := lucas_no_carry hp hndvd_mt r
        rw [hm_eq] at hdig
        change (Dk - 1) / pr % p = m / pr % p + t / pr % p at hdig
        change m / pr % p + (t / pr % p + 1) < p
        omega
      · have hgt : r < i := by omega
        -- Since `t / pr % p < p - 1`, adding `1` does NOT carry out of digit `0`,
        -- so `(t / pr + 1) / p^(i-r) = (t / pr) / p^(i-r)`!
        have hnc_top : (t / pr + 1) / p ^ (i - r) = (t / pr) / p ^ (i - r) := by
          have h1 : (t / pr + 1) / p = (t / pr) / p := by
            have hdm := Nat.div_add_mod (t / pr) p
            have hlt : t / pr % p + 1 < p := by omega
            have heq1 : t / pr + 1 = p * (t / pr / p) + (t / pr % p + 1) := by omega
            have hdiv0 : (t / pr % p + 1) / p = 0 := Nat.div_eq_of_lt hlt
            rw [heq1, Nat.mul_add_div hp.pos, hdiv0, add_zero]
          rw [show i - r = 1 + (i - r - 1) by omega, pow_add, pow_one,
              ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h1]
        have hji : j / p ^ i = t / p ^ i := by rw [hdiv_j, hnc_top, hdiv_t]
        rw [hji]
        exact hnc_mt i
  refine ⟨hr_ge, ht_lt_j, hj_le_Dk, ?_⟩
  rw [show Dk - t + j - 1 = m + j by omega]
  exact lucas_ndvd_of_no_carry hp hnc_mj

end KummerCase3

section Theorem1

variable {F : Type u} [Field F] {k n : ℕ}

/-- Helper: in `MvPolynomial`, `(m + j).choose j` cast to `F` is nonzero iff `¬ p ∣ (m + j).choose j`. -/
private theorem nat_cast_ne_zero_iff_not_dvd {F : Type u} [Field F] {p : ℕ} [CharP F p] (a : ℕ) :
    (a : F) ≠ 0 ↔ ¬ p ∣ a := by
  rw [ne_eq, CharP.cast_eq_zero_iff F p a]

/-- Helper: if `n ≥ 2k - 1` and `k ≥ 3`, then `D_k = C(n-2, k-2) - 1 < C(n-2, k-1)`. -/
theorem Dk_lt_binom_pred {k n : ℕ} (hk : 3 ≤ k) (hn : 2 * k - 1 ≤ n) :
    (n - 2).choose (k - 2) - 1 < (n - 2).choose (k - 1) := by
  have hle : (n - 2).choose (k - 2) ≤ (n - 2).choose (k - 1) := by
    have h := Nat.choose_succ_right_eq (n - 2) (k - 2)
    rw [show k - 2 + 1 = k - 1 by omega] at h
    have hpos : 0 < (n - 2).choose (k - 2) := Nat.choose_pos (by omega)
    have hk1 : 0 < k - 1 := by omega
    have hmul : (n - 2).choose (k - 2) * (k - 1) ≤ (n - 2).choose (k - 2) * (n - 2 - (k - 2)) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have hpos : 1 ≤ (n - 2).choose (k - 2) := Nat.choose_pos (by omega)
  omega

/-- Helper: `t + k ≥ n` whenever `t ≥ D_k`, `k ≥ 3`, `n ≥ 2k - 1`. -/
theorem t_add_k_ge_n_of_ge_Dk {k n t : ℕ} (hk : 3 ≤ k) (hn : 2 * k - 1 ≤ n)
    (ht : (n - 2).choose (k - 2) - 1 ≤ t) :
    n ≤ t + k := by
  have hbase : n ≤ (n - 2).choose (k - 2) + k - 1 := by
    by_cases hk3 : k = 3
    · subst hk3
      simp [Nat.choose_one_right]; omega
    · have hge4 : 4 ≤ k := by omega
      have hch_ge : (n - 2).choose 2 ≤ (n - 2).choose (k - 2) := by
        have hstep : ∀ m : ℕ, 2 ≤ m → m + 1 ≤ n - 2 - m →
            (n - 2).choose m ≤ (n - 2).choose (m + 1) := fun m _ hm => by
          have h := Nat.choose_succ_right_eq (n - 2) m
          have hmul : (n - 2).choose m * (m + 1) ≤ (n - 2).choose m * (n - 2 - m) :=
            Nat.mul_le_mul_left _ hm
          nlinarith
        -- Use symmetry: `min (k - 2) ((n - 2) - (k - 2)) ≥ 2`!
        have hm1 : 2 ≤ k - 2 := by omega
        have hm2 : 2 ≤ (n - 2) - (k - 2) := by omega
        set r := min (k - 2) ((n - 2) - (k - 2))
        have hsym : (n - 2).choose (k - 2) = (n - 2).choose r := by
          dsimp only [r]
          by_cases hle : k - 2 ≤ (n - 2) - (k - 2)
          · simp [min_eq_left hle]
          · rw [min_eq_right (by omega)]
            exact (Nat.choose_symm (by omega)).symm
        rw [hsym]
        have hr2 : 2 ≤ r := by omega
        have hr_half : 2 * r ≤ n - 2 := by omega
        have hmono : ∀ d : ℕ, 2 + d ≤ r → (n - 2).choose 2 ≤ (n - 2).choose (2 + d) := by
          intro d; induction d with
          | zero => intro _; exact le_rfl
          | succ d ih =>
            intro hd
            exact (ih (by omega)).trans (hstep (2 + d) (by omega) (by omega))
        simpa [show 2 + (r - 2) = r by omega] using hmono (r - 2) (by omega)
      have hquad : n - 3 ≤ (n - 2).choose 2 := by
        have h := Nat.choose_two_right (n - 2)
        have hn5 : 5 ≤ n := by omega
        have hsub : n - 2 - 1 = n - 3 := by omega
        rw [h, hsub]
        have hmul : (n - 3) * 2 ≤ (n - 2) * (n - 3) := by
          have : 2 ≤ n - 2 := by omega
          simpa [mul_comm] using Nat.mul_le_mul_right (n - 3) this
        exact (Nat.le_div_iff_mul_le (by norm_num)).mpr hmul
      omega
  omega

/-- **Theorem 1(1) (General-dimension reciprocal-product interpolation):**
Whenever `t < D_k` in an `[n, k]_q` `MDS(3)` code (`k ≥ 3`, `n ≥ 2k - 1`, `char F = p`),
`homogEval g j` is surjective onto `Fin n → F` where:
- `j = t + 1` whenever `¬ p ∣ D_k.choose (t + 1)` or `p ∣ (D_k - 1).choose t`;
- `j = (t / p^r + 1) * p^r ≤ D_k` with `r = padicValNat p D_k ≥ 1` otherwise. -/
theorem thm1_general_k_interp [Fintype F] [DecidableEq F] {p : ℕ} [CharP F p] (hp : p.Prime)
    (g : Fin n → Fin k → F) (hmds3 : IsMds3 g)
    (hk : 3 ≤ k) (hn : 2 * k - 1 ≤ n)
    (htDk : Fintype.card F - 1 - (n - 2).choose (k - 1) < (n - 2).choose (k - 2) - 1) :
    let t := Fintype.card F - 1 - (n - 2).choose (k - 1)
    let Dk := (n - 2).choose (k - 2) - 1
    (if (¬ p ∣ Dk.choose (t + 1)) ∨ p ∣ (Dk - 1).choose t then
      Function.Surjective (homogEval g (t + 1))
    else
      let r := multiplicity p Dk
      let j := (t / p ^ r + 1) * p ^ r
      1 ≤ r ∧ t < j ∧ j ≤ Dk ∧ Function.Surjective (homogEval g j)) := by
  classical
  have hmds := mds3_implies_mds g hmds3
  have hq_ge : 1 + (n - 2).choose (k - 1) ≤ Fintype.card F :=
    mds3_field_size_ge_binom_add_one g hmds3 hk (by omega)
  set q := Fintype.card F
  set t := q - 1 - (n - 2).choose (k - 1)
  set Dk := (n - 2).choose (k - 2) - 1
  have hDk_lt : Dk < q - 1 :=
    lt_of_lt_of_le (Dk_lt_binom_pred hk hn) (by omega)
  have hsep_diag : ∀ (j : ℕ), t < j → j ≤ Dk → ¬ p ∣ (Dk - t + j - 1).choose j →
      Function.Surjective (homogEval g j) := fun j htj hjDk hndvd => by
    have hj_lt_qm1 : j < q - 1 := lt_of_le_of_lt hjDk hDk_lt
    have hdiag_ne : (((Dk - t - 1 + j).choose j) : F) ≠ 0 := by
      rw [show Dk - t - 1 + j = Dk - t + j - 1 by omega]
      exact (nat_cast_ne_zero_iff_not_dvd _).mpr hndvd
    intro v
    set c := (((Dk - t - 1 + j).choose j) : F)
    refine ⟨⟨∑ A : Fin n, MvPolynomial.C (v A / c) * recipPoly g A j, ?_⟩, ?_⟩
    · rw [MvPolynomial.mem_homogeneousSubmodule]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun A _ => ?_
      simpa using (MvPolynomial.isHomogeneous_C (Fin k) (v A / c)).mul
        (recipPoly_isHomogeneous g A j)
    · ext B
      simp only [homogEval, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul,
        MvPolynomial.eval_C]
      have hterm : ∀ A : Fin n,
          v A / c * MvPolynomial.eval (g B) (recipPoly g A j) =
            if A = B then v B else 0 := fun A => by
        by_cases hAB : A = B
        · subst hAB
          rw [if_pos rfl, recipPoly_eval_diag g hmds3 hk hn A htDk (by omega)]
          exact div_mul_cancel₀ (v A) hdiag_ne
        · rw [if_neg hAB, recipPoly_eval_offdiag_zero g hmds3 hk (by omega) hAB htj hj_lt_qm1,
            mul_zero]
      simp [hterm]
  dsimp only
  split_ifs with hcond
  · rcases hcond with hcase1 | hcase2
    · -- Case 1: `¬ p ∣ Dk.choose (t + 1)`
      apply hsep_diag (t + 1) (Nat.lt_succ_self t) (by omega)
      simpa [show Dk - t + (t + 1) - 1 = Dk by omega] using hcase1
    · -- Case 2: `p ∣ (Dk - 1).choose t`
      have ht_pos : 1 ≤ t := by
        by_contra h0
        have ht0 : t = 0 := by omega
        rw [ht0] at hcase2
        simp at hcase2
        exact hp.ne_one hcase2
      -- Alternating-sign product factorization of `H_{A, t}(g_B)` for `A ≠ B`:
      let P_prod : Fin n → F := fun A =>
        ∏ S ∈ ((Finset.univ.erase A).powersetCard (k - 1)).attach,
          bracket g (g A) S.1 (Finset.mem_powersetCard.mp S.2).2
      have hP_ne : ∀ A : Fin n, P_prod A ≠ 0 := fun A =>
        Finset.prod_ne_zero_iff.mpr fun S _ =>
          bracket_ne_zero_of_isMds g hmds (by omega) _
            (fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp S.2).1 h)).1 rfl)
      let D_val : Fin n → F := fun A =>
        (-1 : F) ^ ((A.1 + 1) * (n - 3).choose (k - 3)) * P_prod A
      have hD_ne : ∀ A : Fin n, D_val A ≠ 0 := fun A =>
        mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (hP_ne A)
      have hratio_sign : ∀ (A B : Fin n) (hAB : A ≠ B),
          (∏ S ∈ (((Finset.univ.erase A).erase B).powersetCard (k - 1)).attach,
            bracket g (g A) S.1 (Finset.mem_powersetCard.mp S.2).2 /
            bracket g (g B) S.1 (Finset.mem_powersetCard.mp S.2).2) =
          (-1 : F) ^ ((n - 3).choose (k - 2)) * (D_val A / D_val B) := by
        -- Prove for `A < B`, then deduce `B < A` by inverting!
        have hlt_case : ∀ (A B : Fin n) (hAB : A < B),
            (∏ S ∈ (((Finset.univ.erase A).erase B).powersetCard (k - 1)).attach,
              bracket g (g A) S.1 (Finset.mem_powersetCard.mp S.2).2 /
              bracket g (g B) S.1 (Finset.mem_powersetCard.mp S.2).2) =
            (-1 : F) ^ ((n - 3).choose (k - 2)) * (D_val A / D_val B) := by
          intro A B hAB
          set U := (Finset.univ.erase A).erase B
          have hU_card : U.card = n - 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne_of_gt hAB, Finset.mem_univ B⟩),
                Finset.card_erase_of_mem (Finset.mem_univ A), Finset.card_fin]
            omega
          have hsplit_P : ∀ (X Y : Fin n) (hXY : X ≠ Y),
              P_prod X =
                (∏ S ∈ (((Finset.univ.erase X).erase Y).powersetCard (k - 1)).attach,
                  bracket g (g X) S.1 (Finset.mem_powersetCard.mp S.2).2) *
                (∏ R ∈ (((Finset.univ.erase X).erase Y).powersetCard (k - 2)).attach,
                  bracket g (g X) (insert Y R.1)
                    (by
                      have hYR : Y ∉ R.1 := fun h =>
                        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp R.2).1 h)).1 rfl
                      rw [Finset.card_insert_of_notMem hYR, (Finset.mem_powersetCard.mp R.2).2]; omega)) := by
            intro X Y hXY
            dsimp only [P_prod]
            -- Partition `powersetCard (k - 1)` of `univ.erase X` by whether `Y ∈ S`.
            let allS := (Finset.univ.erase X).powersetCard (k - 1)
            let S_noY := allS.filter (fun S => Y ∉ S)
            let S_hasY := allS.filter (fun S => Y ∈ S)
            have hpart : ∏ S ∈ allS.attach, bracket g (g X) S.1 (Finset.mem_powersetCard.mp S.2).2 =
                (∏ S ∈ S_noY.attach, bracket g (g X) S.1
                  (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2) *
                (∏ S ∈ S_hasY.attach, bracket g (g X) S.1
                  (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2) := by
              rw [← Finset.prod_filter_mul_prod_filter_not allS.attach (fun S => Y ∉ S.1)]
              congr 1
              · refine Finset.prod_bij (fun S hS => ⟨S.1, Finset.mem_filter.mpr ⟨S.2,
                  (Finset.mem_filter.mp hS).2⟩⟩) ?_ ?_ ?_ ?_
                · intro _ _; exact Finset.mem_attach _ _
                · rintro ⟨S1, _⟩ _ ⟨S2, _⟩ _ h; exact Subtype.ext (by simpa using congrArg Subtype.val h)
                · intro S _; exact ⟨⟨S.1, (Finset.mem_filter.mp S.2).1⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp S.2).2⟩, rfl⟩
                · intro _ _; rfl
              · refine Finset.prod_bij (fun S hS => ⟨S.1, Finset.mem_filter.mpr ⟨S.2, by
                  have := (Finset.mem_filter.mp hS).2; simpa using this⟩⟩) ?_ ?_ ?_ ?_
                · intro _ _; exact Finset.mem_attach _ _
                · rintro ⟨S1, _⟩ _ ⟨S2, _⟩ _ h; exact Subtype.ext (by simpa using congrArg Subtype.val h)
                · intro S _; exact ⟨⟨S.1, (Finset.mem_filter.mp S.2).1⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, by
                      have := (Finset.mem_filter.mp S.2).2; simpa using this⟩, rfl⟩
                · intro _ _; rfl
            rw [hpart]; congr 1
            · refine Finset.prod_bij (fun S _ => ⟨S.1, Finset.mem_powersetCard.mpr ⟨fun x hx =>
                Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp S.2).2 (h ▸ hx),
                  (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).1 hx⟩,
                (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2⟩⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_attach _ _
              · rintro ⟨S1, _⟩ _ ⟨S2, _⟩ _ h; exact Subtype.ext (by simpa using congrArg Subtype.val h)
              · intro S _
                refine ⟨⟨S.1, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
                  ⟨(Finset.mem_powersetCard.mp S.2).1.trans (Finset.erase_subset _ _),
                   (Finset.mem_powersetCard.mp S.2).2⟩,
                  fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp S.2).1 h)).1 rfl⟩⟩,
                  Finset.mem_attach _ _, rfl⟩
              · intro _ _; rfl
            · refine Finset.prod_bij (fun S _ => ⟨S.1.erase Y, Finset.mem_powersetCard.mpr ⟨fun x hx =>
                Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
                  (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).1 (Finset.mem_erase.mp hx).2⟩,
                by rw [Finset.card_erase_of_mem (Finset.mem_filter.mp S.2).2,
                       (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2]; omega⟩⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_attach _ _
              · intro S1 _ S2 _ h
                have hv : S1.1.erase Y = S2.1.erase Y := congrArg Subtype.val h
                apply Subtype.ext
                have h1 := Finset.insert_erase (Finset.mem_filter.mp S1.2).2
                have h2 := Finset.insert_erase (Finset.mem_filter.mp S2.2).2
                rw [← h1, ← h2, hv]
              · intro R _
                have hYR : Y ∉ R.1 := fun h =>
                  (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp R.2).1 h)).1 rfl
                refine ⟨⟨insert Y R.1, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
                  ⟨fun x hx => by
                    rcases Finset.mem_insert.mp hx with rfl | hxR
                    · exact Finset.mem_erase.mpr ⟨hXY.symm, Finset.mem_univ _⟩
                    · exact (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp R.2).1 hxR)).2,
                   by rw [Finset.card_insert_of_notMem hYR, (Finset.mem_powersetCard.mp R.2).2]; omega⟩,
                  Finset.mem_insert_self Y R.1⟩⟩, Finset.mem_attach _ _,
                  Subtype.ext (Finset.erase_insert hYR)⟩
              · intro S _
                have heq : insert Y (S.1.erase Y) = S.1 :=
                  Finset.insert_erase (Finset.mem_filter.mp S.2).2
                congr 1; exact heq.symm
          have hPA := hsplit_P A B (ne_of_lt hAB)
          have hPB := hsplit_P B A (ne_of_gt hAB)
          have hU_comm : (Finset.univ.erase B).erase A = U := by
            ext x; simp [U, and_comm]
          have hPB' : P_prod B =
              (∏ S ∈ (U.powersetCard (k - 1)).attach,
                bracket g (g B) S.1 (Finset.mem_powersetCard.mp S.2).2) *
              (∏ R ∈ (U.powersetCard (k - 2)).attach,
                bracket g (g B) (insert A R.1)
                  (by
                    have hAR : A ∉ R.1 := fun h =>
                      (Finset.mem_erase.mp (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp R.2).1 h)).2).1 rfl
                    rw [Finset.card_insert_of_notMem hAR, (Finset.mem_powersetCard.mp R.2).2]; omega)) := by
            rw [hPB]
            congr 1
            · refine Finset.prod_bij (fun S _ => ⟨S.1, by simpa [hU_comm] using S.2⟩)
                (fun _ _ => Finset.mem_attach _ _)
                (by rintro ⟨S1, _⟩ _ ⟨S2, _⟩ _ h; exact Subtype.ext (by simpa using congrArg Subtype.val h))
                (fun S _ => ⟨⟨S.1, by simpa [hU_comm] using S.2⟩, Finset.mem_attach _ _, rfl⟩)
                (fun _ _ => rfl)
            · refine Finset.prod_bij (fun R _ => ⟨R.1, by simpa [hU_comm] using R.2⟩)
                (fun _ _ => Finset.mem_attach _ _)
                (by rintro ⟨R1, _⟩ _ ⟨R2, _⟩ _ h; exact Subtype.ext (by simpa using congrArg Subtype.val h))
                (fun R _ => ⟨⟨R.1, by simpa [hU_comm] using R.2⟩, Finset.mem_attach _ _, rfl⟩)
                (fun _ _ => rfl)
          -- Compute ratio of the `R`-products using `bracket_swap_sign`!
          have hR_ratio' :
              (∏ R ∈ (U.powersetCard (k - 2)).attach,
                bracket g (g A) (insert B R.1)
                  (by
                    have hBR : B ∉ R.1 := fun h =>
                      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp R.2).1 h)).1 rfl
                    rw [Finset.card_insert_of_notMem hBR, (Finset.mem_powersetCard.mp R.2).2]; omega)) =
              (-1 : F) ^ (∑ R ∈ U.powersetCard (k - 2),
                ((R.filter (fun x => A < x ∧ x < B)).card + 1)) *
              (∏ R ∈ (U.powersetCard (k - 2)).attach,
                bracket g (g B) (insert A R.1)
                  (by
                    have hAR : A ∉ R.1 := fun h =>
                      (Finset.mem_erase.mp (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp R.2).1 h)).2).1 rfl
                    rw [Finset.card_insert_of_notMem hAR, (Finset.mem_powersetCard.mp R.2).2]; omega)) := by
            have hpow : (-1 : F) ^ (∑ R ∈ U.powersetCard (k - 2),
                ((R.filter (fun x => A < x ∧ x < B)).card + 1)) =
                ∏ R ∈ (U.powersetCard (k - 2)).attach,
                  (-1 : F) ^ ((R.1.filter (fun x => A < x ∧ x < B)).card + 1) := by
              rw [Finset.prod_pow_eq_pow_sum, Finset.sum_attach (U.powersetCard (k - 2))
                (fun R => (R.filter (fun x => A < x ∧ x < B)).card + 1)]
            rw [hpow, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun R _ => ?_
            have hmem := (Finset.mem_powersetCard.mp R.2).1
            exact bracket_swap_sign g (by omega) hAB (Finset.mem_powersetCard.mp R.2).2
              (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hmem h)).2).1 rfl)
              (fun h => (Finset.mem_erase.mp (hmem h)).1 rfl)
          -- Double-count `∑_{R} |R ∩ (A, B)| = (B.1 - A.1 - 1) * C(n - 3, k - 3)`!
          have hdouble : ∑ R ∈ U.powersetCard (k - 2),
              (R.filter (fun x => A < x ∧ x < B)).card =
              (B.1 - A.1 - 1) * (n - 3).choose (k - 3) := by
            set M := U.filter (fun x => A < x ∧ x < B)
            have hM_card : M.card = B.1 - A.1 - 1 := by
              have heq : M = (Finset.Ioo A.1 B.1).attach.image
                  (fun m => ⟨m.1, lt_trans (Finset.mem_Ioo.mp m.2).2 B.2⟩) := by
                ext x; simp only [M, U, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
                  and_true, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
                  Finset.mem_Ioo, Fin.lt_def]
                constructor
                · rintro ⟨⟨_, _⟩, h1, h2⟩; exact ⟨x.1, ⟨h1, h2⟩, Fin.ext rfl⟩
                · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
                  exact ⟨⟨by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]; omega⟩, h1, h2⟩
              rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
                  Finset.card_attach, Nat.card_Ioo]
            have hswap : ∑ R ∈ U.powersetCard (k - 2), (R.filter (fun x => A < x ∧ x < B)).card =
                ∑ x ∈ M, (U.powersetCard (k - 2) |>.filter (fun R => x ∈ R)).card := by
              have h1 : ∀ R ∈ U.powersetCard (k - 2),
                  (R.filter (fun x => A < x ∧ x < B)).card = ∑ x ∈ M, if x ∈ R then 1 else 0 := by
                intro R hR
                have hsub := (Finset.mem_powersetCard.mp hR).1
                have heq : M.filter (· ∈ R) = R.filter (fun x => A < x ∧ x < B) := by
                  ext x; simp only [M, Finset.mem_filter]
                  exact ⟨fun ⟨⟨_, h⟩, hR⟩ => ⟨hR, h⟩, fun ⟨hR, h⟩ => ⟨⟨hsub hR, h⟩, hR⟩⟩
                rw [← heq, Finset.card_filter]
              rw [Finset.sum_congr rfl h1, Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => by rw [Finset.card_filter]
            rw [hswap]
            have hper_x : ∀ x ∈ M,
                ((U.powersetCard (k - 2)).filter (fun R => x ∈ R)).card = (n - 3).choose (k - 3) := by
              intro x hx
              have hxU : x ∈ U := (Finset.mem_filter.mp hx).1
              have hbij : ((U.powersetCard (k - 2)).filter (fun R => x ∈ R)).card =
                  ((U.erase x).powersetCard (k - 3)).card := by
                refine Finset.card_bij (fun R _ => R.erase x) ?_ ?_ ?_
                · intro R hR
                  have hRc := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1
                  have hxR := (Finset.mem_filter.mp hR).2
                  refine Finset.mem_powersetCard.mpr ⟨fun y hy =>
                    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, hRc.1 (Finset.mem_erase.mp hy).2⟩, ?_⟩
                  rw [Finset.card_erase_of_mem hxR, hRc.2]; omega
                · intro R1 h1 R2 h2 heq
                  rw [← Finset.insert_erase (Finset.mem_filter.mp h1).2,
                      ← Finset.insert_erase (Finset.mem_filter.mp h2).2, heq]
                · intro S hS
                  have hSc := Finset.mem_powersetCard.mp hS
                  have hxS : x ∉ S := fun h => (Finset.mem_erase.mp (hSc.1 h)).1 rfl
                  refine ⟨insert x S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun y hy => by
                    rcases Finset.mem_insert.mp hy with rfl | hyS
                    · exact hxU
                    · exact (Finset.mem_erase.mp (hSc.1 hyS)).2,
                    by rw [Finset.card_insert_of_notMem hxS, hSc.2]; omega⟩,
                    Finset.mem_insert_self x S⟩, Finset.erase_insert hxS⟩
              rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hxU, hU_card,
                  show n - 2 - 1 = n - 3 by omega]
            rw [Finset.sum_congr rfl hper_x, Finset.sum_const, smul_eq_mul, hM_card]
          have hsum_exp : ∑ R ∈ U.powersetCard (k - 2),
              ((R.filter (fun x => A < x ∧ x < B)).card + 1) =
              (B.1 - A.1 - 1) * (n - 3).choose (k - 3) + (n - 2).choose (k - 2) := by
            rw [Finset.sum_add_distrib, hdouble, Finset.sum_const, Finset.card_powersetCard,
                hU_card, smul_eq_mul, mul_one]
          have hpascal : (n - 2).choose (k - 2) = (n - 3).choose (k - 3) + (n - 3).choose (k - 2) := by
            simpa [Nat.succ_eq_add_one, show n - 3 + 1 = n - 2 by omega,
              show k - 3 + 1 = k - 2 by omega] using Nat.choose_succ_succ (n - 3) (k - 3)
          have hsign_cancel :
              (-1 : F) ^ ((A.1 + 1) * (n - 3).choose (k - 3)) *
              (-1 : F) ^ ((B.1 + 1) * (n - 3).choose (k - 3)) *
              (-1 : F) ^ ((B.1 - A.1 - 1) * (n - 3).choose (k - 3) + (n - 2).choose (k - 2)) =
              (-1 : F) ^ ((n - 3).choose (k - 2)) := by
            rw [← pow_add, ← pow_add, hpascal]
            set c := (n - 3).choose (k - 3)
            set e := (n - 3).choose (k - 2)
            have heven : (A.1 + 1) * c + (B.1 + 1) * c + ((B.1 - A.1 - 1) * c + (c + e)) =
                e + 2 * (B.1 * c + c) := by
              have hBA' : A.1 ≤ B.1 := hAB.le
              have hBA1 : 1 ≤ B.1 - A.1 := by have : A.1 < B.1 := hAB; omega
              zify [hBA', hBA1]; ring
            rw [heven, pow_add, pow_mul]; norm_num
          have hPB_R_ne : (∏ R ∈ (U.powersetCard (k - 2)).attach,
              bracket g (g B) (insert A R.1)
                (by
                  have hAR : A ∉ R.1 := fun h =>
                    (Finset.mem_erase.mp (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp R.2).1 h)).2).1 rfl
                  rw [Finset.card_insert_of_notMem hAR, (Finset.mem_powersetCard.mp R.2).2]; omega)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun R _ =>
              bracket_ne_zero_of_isMds g hmds (by omega) _ fun h => by
                rcases Finset.mem_insert.mp h with rfl | hBR
                · exact ne_of_gt hAB rfl
                · exact (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp R.2).1 hBR)).1 rfl
          have hPB_S_ne : (∏ S ∈ (U.powersetCard (k - 1)).attach,
              bracket g (g B) S.1 (Finset.mem_powersetCard.mp S.2).2) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun S _ =>
              bracket_ne_zero_of_isMds g hmds (by omega) _ fun h =>
                (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp S.2).1 h)).1 rfl
          rw [Finset.prod_div_distrib]
          have hPA_div : P_prod A / P_prod B =
              ((∏ S ∈ (U.powersetCard (k - 1)).attach, bracket g (g A) S.1 (Finset.mem_powersetCard.mp S.2).2) /
               (∏ S ∈ (U.powersetCard (k - 1)).attach, bracket g (g B) S.1 (Finset.mem_powersetCard.mp S.2).2)) *
              (-1 : F) ^ ((B.1 - A.1 - 1) * (n - 3).choose (k - 3) + (n - 2).choose (k - 2)) := by
            rw [hPA, hPB', hR_ratio', hsum_exp]
            field_simp [hPB_R_ne, hPB_S_ne]
            ring
          have hs_sq : ∀ m : ℕ, (-1 : F) ^ m * (-1 : F) ^ m = 1 := fun m => by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          have hD_ratio : D_val A / D_val B =
              (-1 : F) ^ ((A.1 + 1) * (n - 3).choose (k - 3)) *
              (-1 : F) ^ ((B.1 + 1) * (n - 3).choose (k - 3)) * (P_prod A / P_prod B) := by
            dsimp only [D_val]
            have hsq := hs_sq ((B.1 + 1) * (n - 3).choose (k - 3))
            rw [mul_div_mul_comm, div_eq_mul_inv, inv_eq_of_mul_eq_one_right hsq]
          rw [hD_ratio, hPA_div]
          have h := hsign_cancel
          have hss := hs_sq ((n - 3).choose (k - 2))
          rw [show (-1 : F) ^ ((n - 3).choose (k - 2)) *
              ((-1 : F) ^ ((A.1 + 1) * (n - 3).choose (k - 3)) *
               (-1 : F) ^ ((B.1 + 1) * (n - 3).choose (k - 3)) *
               (((∏ S ∈ (U.powersetCard (k - 1)).attach, bracket g (g A) S.1 (Finset.mem_powersetCard.mp S.2).2) /
                 (∏ S ∈ (U.powersetCard (k - 1)).attach, bracket g (g B) S.1 (Finset.mem_powersetCard.mp S.2).2)) *
                (-1 : F) ^ ((B.1 - A.1 - 1) * (n - 3).choose (k - 3) + (n - 2).choose (k - 2)))) =
              ((-1 : F) ^ ((n - 3).choose (k - 2)) *
                ((-1 : F) ^ ((A.1 + 1) * (n - 3).choose (k - 3)) *
                 (-1 : F) ^ ((B.1 + 1) * (n - 3).choose (k - 3)) *
                 (-1 : F) ^ ((B.1 - A.1 - 1) * (n - 3).choose (k - 3) + (n - 2).choose (k - 2)))) *
              ((∏ S ∈ (U.powersetCard (k - 1)).attach, bracket g (g A) S.1 (Finset.mem_powersetCard.mp S.2).2) /
               (∏ S ∈ (U.powersetCard (k - 1)).attach, bracket g (g B) S.1 (Finset.mem_powersetCard.mp S.2).2))
              from by ring, h, hss, one_mul]
        intro A B hAB
        rcases lt_or_gt_of_ne hAB with hlt | hgt
        · exact hlt_case A B hlt
        · have h := hlt_case B A hgt
          have hU_comm : (Finset.univ.erase B).erase A = (Finset.univ.erase A).erase B := by
            ext x; simp [and_comm]
          have hs_sq : (-1 : F) ^ ((n - 3).choose (k - 2)) *
              (-1 : F) ^ ((n - 3).choose (k - 2)) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          have hinv := congrArg Inv.inv h
          rw [mul_inv, inv_div,
              show ((-1 : F) ^ ((n - 3).choose (k - 2)))⁻¹ =
                (-1 : F) ^ ((n - 3).choose (k - 2)) from inv_eq_of_mul_eq_one_right hs_sq] at hinv
          rw [← hinv, ← Finset.prod_inv_distrib]
          refine Finset.prod_bij (fun S _ => ⟨S.1, by simpa [hU_comm] using S.2⟩)
            (fun _ _ => Finset.mem_attach _ _)
            (by rintro ⟨S1, _⟩ _ ⟨S2, _⟩ _ he; exact Subtype.ext (by simpa using congrArg Subtype.val he))
            (fun S _ => ⟨⟨S.1, by simpa [hU_comm] using S.2⟩, Finset.mem_attach _ _, rfl⟩)
            (fun S _ => by rw [inv_div])
      -- Now evaluate `H_{A, t}(g_B)` = `c0 * D_A * (if A = B then 0 else 1) / D_B`!
      set c0 : F := (-1 : F) ^ (t + 1 + (n - 3).choose (k - 2))
      have hc0_ne : c0 ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      have hH_t_entry : ∀ A B : Fin n,
          MvPolynomial.eval (g B) (recipPoly g A t) =
            c0 * (D_val A / D_val B) * (if A = B then 0 else 1) := fun A B => by
        by_cases hAB : A = B
        · subst hAB
          rw [if_pos rfl, mul_zero, recipPoly_eval_diag g hmds3 hk hn A htDk (by omega)]
          rw [show Dk - t - 1 + t = Dk - 1 by omega]
          exact (CharP.cast_eq_zero_iff F p _).mpr hcase2
        · rw [if_neg hAB, mul_one, recipPoly_eval_offdiag_t g hmds3 hk (by omega) hAB (by omega)]
          -- `∏_{z ∈ T_{AB}} z = (-1) / ∏_{S} v_S`
          set U := (Finset.univ.erase A).erase B
          let img := (U.powersetCard (k - 1)).attach.image (fun S =>
            bracket g (g B) S.1 (Finset.mem_powersetCard.mp S.2).2 /
            bracket g (g A) S.1 (Finset.mem_powersetCard.mp S.2).2)
          have hsub : img ⊆ Finset.univ.erase (0 : F) := by
            intro z hz; obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hz
            have hm := (Finset.mem_powersetCard.mp S.2).1
            exact Finset.mem_erase.mpr ⟨mds3_ratios_ne_zero g hmds3 hk _
              (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hm h)).2).1 rfl)
              (fun h => (Finset.mem_erase.mp (hm h)).1 rfl), Finset.mem_univ _⟩
          have hinj : Set.InjOn (fun S : {S // S ∈ U.powersetCard (k - 1)} =>
              bracket g (g B) S.1 (Finset.mem_powersetCard.mp S.2).2 /
              bracket g (g A) S.1 (Finset.mem_powersetCard.mp S.2).2)
              ((U.powersetCard (k - 1)).attach : Set _) := by
            intro S1 _ S2 _ heq
            have hm1 := (Finset.mem_powersetCard.mp S1.2).1
            have hm2 := (Finset.mem_powersetCard.mp S2.2).1
            exact Subtype.ext (mds3_ratios_injective g hmds3 hk hAB _ _
              (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hm1 h)).2).1 rfl)
              (fun h => (Finset.mem_erase.mp (hm1 h)).1 rfl)
              (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hm2 h)).2).1 rfl)
              (fun h => (Finset.mem_erase.mp (hm2 h)).1 rfl) heq)
          have hprod_nz := prod_units_eq_neg_one F
          rw [← Finset.prod_sdiff hsub] at hprod_nz
          change (∏ z ∈ complementSet g A B, z) * (∏ z ∈ img, z) = -1 at hprod_nz
          rw [Finset.prod_image hinj] at hprod_nz
          have hcomp : ∏ z ∈ complementSet g A B, z =
              (-1 : F) * (∏ S ∈ (U.powersetCard (k - 1)).attach,
                bracket g (g A) S.1 (Finset.mem_powersetCard.mp S.2).2 /
                bracket g (g B) S.1 (Finset.mem_powersetCard.mp S.2).2) := by
            have hinv : (∏ S ∈ (U.powersetCard (k - 1)).attach,
                bracket g (g B) S.1 (Finset.mem_powersetCard.mp S.2).2 /
                bracket g (g A) S.1 (Finset.mem_powersetCard.mp S.2).2)⁻¹ =
                ∏ S ∈ (U.powersetCard (k - 1)).attach,
                bracket g (g A) S.1 (Finset.mem_powersetCard.mp S.2).2 /
                bracket g (g B) S.1 (Finset.mem_powersetCard.mp S.2).2 := by
              rw [← Finset.prod_inv_distrib]
              exact Finset.prod_congr rfl fun S _ => inv_div _ _
            have hne : (∏ S ∈ (U.powersetCard (k - 1)).attach,
                bracket g (g B) S.1 (Finset.mem_powersetCard.mp S.2).2 /
                bracket g (g A) S.1 (Finset.mem_powersetCard.mp S.2).2) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun S _ =>
                have hm := (Finset.mem_powersetCard.mp S.2).1
                mds3_ratios_ne_zero g hmds3 hk _
                  (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hm h)).2).1 rfl)
                  (fun h => (Finset.mem_erase.mp (hm h)).1 rfl)
            rw [← hinv, eq_mul_inv_iff_mul_eq₀ hne]
            exact hprod_nz
          rw [hcomp, hratio_sign A B hAB]
          dsimp only [c0]
          have : (-1 : F) ^ t * (-1 * (-1 : F) ^ ((n - 3).choose (k - 2))) =
              (-1 : F) ^ (t + 1 + (n - 3).choose (k - 2)) := by
            rw [pow_add, pow_add, pow_one]; ring
          linear_combination (D_val A / D_val B) * this
      -- Construct a degree-`(t + 1)` separator for every `A₀ : Fin n`!
      have hsingle : ∀ A₀ : Fin n, ∃ p : MvPolynomial.homogeneousSubmodule (Fin k) F (t + 1),
          homogEval g (t + 1) p = Pi.single A₀ 1 := fun A₀ => by
        let B₀ : Fin n := if A₀.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hAB₀ : A₀ ≠ B₀ := by
          intro h; dsimp only [B₀] at h
          split_ifs at h with h0 <;> simp only [Fin.ext_iff] at h <;> omega
        -- Degree-`t` polynomial `F_{A₀, B₀}` = `∑ w_A H_{A, t}` with `F(g_{A₀}) = 1` and `F(g_C) = 0` for `C ≠ A₀, B₀`
        let w : Fin n → F := fun A =>
          ((if A = A₀ then (-1 : F) else if A = B₀ then 1 else 0) / (c0 * D_val A))
        let F_poly : MvPolynomial (Fin k) F :=
          ∑ A : Fin n, MvPolynomial.C (w A) * recipPoly g A t
        have hF_hom : F_poly.IsHomogeneous t := by
          refine MvPolynomial.IsHomogeneous.sum _ _ _ fun A _ => ?_
          simpa using (MvPolynomial.isHomogeneous_C (Fin k) (w A)).mul
            (recipPoly_isHomogeneous g A t)
        have hF_eval : ∀ C : Fin n, C ≠ B₀ →
            MvPolynomial.eval (g C) F_poly = if C = A₀ then (D_val C)⁻¹ else 0 := fun C hCB => by
          simp only [F_poly, map_sum, map_mul, MvPolynomial.eval_C, hH_t_entry]
          have hterm : ∀ A : Fin n,
              w A * (c0 * (D_val A / D_val C) * (if A = C then 0 else 1)) =
              (D_val C)⁻¹ * ((if A = A₀ then (-1 : F) else if A = B₀ then 1 else 0) *
                (if A = C then 0 else 1)) := fun A => by
            dsimp only [w]
            field_simp [hc0_ne, hD_ne A, hD_ne C]
          simp_rw [hterm, ← Finset.mul_sum]
          have hsum_w : ∑ A : Fin n,
              (if A = A₀ then (-1 : F) else if A = B₀ then 1 else 0) *
                (if A = C then 0 else 1) = if C = A₀ then 1 else 0 := by
            have htot : ∑ A : Fin n, (if A = A₀ then (-1 : F) else if A = B₀ then 1 else 0) = 0 := by
              have h1 : ∀ A : Fin n, (if A = A₀ then (-1 : F) else if A = B₀ then 1 else 0) =
                  (if A = A₀ then -1 else 0) + (if A = B₀ then 1 else 0) := fun A => by
                by_cases h1 : A = A₀
                · subst h1; simp [hAB₀]
                · simp [h1]
              simp_rw [h1]; rw [Finset.sum_add_distrib]; simp
            have hrew : ∀ A : Fin n, (if A = C then (0 : F) else 1) = 1 - (if A = C then 1 else 0) :=
              fun A => by split_ifs <;> ring
            simp_rw [hrew, mul_sub, mul_one, Finset.sum_sub_distrib, htot, zero_sub]
            by_cases hCA : C = A₀ <;> simp [hCB, hCA]
          rw [hsum_w]
          split_ifs <;> simp
        -- Choose any `(k - 2)`-subset `R ⊆ [n] \ {A₀, B₀}` and put `S = insert B₀ R`.
        let U₀ := (Finset.univ.erase A₀).erase B₀
        have hU₀_card : k - 2 ≤ U₀.card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hAB₀.symm, Finset.mem_univ B₀⟩),
              Finset.card_erase_of_mem (Finset.mem_univ A₀), Finset.card_fin]
          omega
        obtain ⟨R, hRU₀, hR_card⟩ := Finset.exists_subset_card_eq hU₀_card
        have hB₀R : B₀ ∉ R := fun h => (Finset.mem_erase.mp (hRU₀ h)).1 rfl
        have hA₀R : A₀ ∉ R := fun h =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp (hRU₀ h)).2).1 rfl
        set S₀ := insert B₀ R
        have hS₀_card : S₀.card = k - 1 := by rw [Finset.card_insert_of_notMem hB₀R, hR_card]; omega
        have hA₀S₀ : A₀ ∉ S₀ := fun h => by
          rcases Finset.mem_insert.mp h with he | hR
          · exact hAB₀ he
          · exact hA₀R hR
        let L : MvPolynomial (Fin k) F := normBracketPoly g A₀ S₀ hS₀_card
        have hL_hom : L.IsHomogeneous 1 := normBracketPoly_isHomogeneous g A₀ S₀ hS₀_card
        refine ⟨⟨MvPolynomial.C (D_val A₀) * L * F_poly, by
          rw [MvPolynomial.mem_homogeneousSubmodule]
          have h1 : (MvPolynomial.C (D_val A₀) * L).IsHomogeneous 1 := by
            simpa using (MvPolynomial.isHomogeneous_C (Fin k) (D_val A₀)).mul hL_hom
          have h2 := h1.mul hF_hom
          rwa [add_comm] at h2⟩, ?_⟩
        ext C
        simp only [homogEval, LinearMap.coe_mk, AddHom.coe_mk, map_mul, MvPolynomial.eval_C,
          L, eval_normBracketPoly g A₀ S₀ hS₀_card (by omega)]
        by_cases hCB : C = B₀
        · subst hCB
          rw [bracket_self_mem g hS₀_card (Finset.mem_insert_self B₀ R) (by omega),
              zero_div, mul_zero, zero_mul, Pi.single_eq_of_ne hAB₀.symm]
        · rw [hF_eval C hCB]
          by_cases hCA : C = A₀
          · subst hCA
            rw [if_pos rfl, div_self (bracket_ne_zero_of_isMds g hmds (by omega) hS₀_card hA₀S₀),
                mul_one, mul_inv_cancel₀ (hD_ne C), Pi.single_eq_same]
          · rw [if_neg hCA, mul_zero, Pi.single_eq_of_ne hCA]
      choose sep hsep using hsingle
      intro v
      refine ⟨∑ A : Fin n, v A • sep A, ?_⟩
      ext B
      simp [map_sum, map_smul, hsep, Pi.single_apply]
  · -- Case 3: `p ∣ Dk.choose (t + 1)` and `¬ p ∣ (Dk - 1).choose t`
    push Not at hcond
    obtain ⟨h1, h2⟩ := hcond
    obtain ⟨hr, htj, hjDk, hndvd⟩ := kummer_case3_degree hp (by
      have := Nat.choose_pos (show k - 2 ≤ n - 2 by omega); omega) htDk h1 h2
    exact ⟨hr, htj, hjDk, hsep_diag _ htj hjDk hndvd⟩

/-- **Theorem 1(2) (General-dimension cardinality and hypersurface bounds):**
For any `[n, k]_q` `MDS(3)` code (`k ≥ 3`, `n ≥ 2k - 1`, `char F = p`, `¬ p ∣ D_k`):
1. `n ≤ C(t + k, k - 1)`.
2. For any nonzero homogeneous polynomial `f` of degree `e` vanishing on `M ⊆ Fin n`,
   `M.card ≤ C(t + k, k - 1) - C(t + k - e, k - 1)` (with `0` when `t + k - e < k - 1`, i.e., `e > t + 1`). -/
theorem thm1_general_k_bounds [Fintype F] [DecidableEq F] {p : ℕ} [CharP F p] (hp : p.Prime)
    (g : Fin n → Fin k → F) (hmds3 : IsMds3 g)
    (hk : 3 ≤ k) (hn : 2 * k - 1 ≤ n)
    (hndvd_Dk : ¬ p ∣ (n - 2).choose (k - 2) - 1) :
    let t := Fintype.card F - 1 - (n - 2).choose (k - 1)
    n ≤ (t + k).choose (k - 1) ∧
    ∀ (e : ℕ) (f : MvPolynomial (Fin k) F), 1 ≤ e →
      f ∈ MvPolynomial.homogeneousSubmodule (Fin k) F e → f ≠ 0 →
      ∀ M : Finset (Fin n), (∀ i ∈ M, MvPolynomial.eval (g i) f = 0) →
        M.card ≤ (t + k).choose (k - 1) - (t + k - e).choose (k - 1) := by
  have hmds := mds3_implies_mds g hmds3
  have hq_ge : 1 + (n - 2).choose (k - 1) ≤ Fintype.card F :=
    mds3_field_size_ge_binom_add_one g hmds3 hk (by omega)
  set t := Fintype.card F - 1 - (n - 2).choose (k - 1)
  set Dk := (n - 2).choose (k - 2) - 1
  have hsurj_of_lt : t < Dk → Function.Surjective (homogEval g (t + 1)) := fun htDk => by
    have h := thm1_general_k_interp hp g hmds3 hk hn htDk
    have hcond : ¬ p ∣ Dk.choose (t + 1) ∨ p ∣ (Dk - 1).choose t := by
      by_contra hc
      push Not at hc
      have hr := (kummer_case3_degree hp (by
        have := Nat.choose_pos (show k - 2 ≤ n - 2 by omega); omega) htDk hc.1 hc.2).1
      exact hndvd_Dk (dvd_trans (dvd_pow_self p (by omega : multiplicity p Dk ≠ 0)) (pow_multiplicity_dvd p Dk))
    rwa [if_pos hcond] at h
  by_cases htDk : t < Dk
  · have hsurj := hsurj_of_lt htDk
    have hdim : n ≤ (t + k).choose (k - 1) := by
      have : Module.Finite F (MvPolynomial.homogeneousSubmodule (Fin k) F (t + 1)) :=
        (homogeneousSubmodule_finite_and_finrank F (by omega : 1 ≤ k) (t + 1)).1
      have h := LinearMap.finrank_range_le (homogEval g (t + 1))
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi_fintype,
          finrank_homogeneousSubmodule_eq F (by omega : 1 ≤ k) (t + 1)] at h
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        Module.finrank_self, mul_one] at h
      rwa [show t + 1 + k - 1 = t + k by omega] at h
    refine ⟨hdim, fun e f _ hf_hom hf_ne M hvan => ?_⟩
    have hb := hypersurface_card_bound g (by omega : 1 ≤ k) (t + 1) e hsurj f hf_hom hf_ne M hvan
    rw [show t + 1 + k - 1 = t + k by omega] at hb
    by_cases he : e ≤ t + 1
    · rwa [ite_eq_left he, show t + 1 - e + k - 1 = t + k - e by omega] at hb
    · rw [ite_eq_right he, Nat.sub_zero] at hb
      have hz : (t + k - e).choose (k - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rwa [hz, Nat.sub_zero]
  · -- Case `t ≥ D_k`: elementary binomial lower bounds!
    have htk_ge : n ≤ t + k := t_add_k_ge_n_of_ge_Dk hk hn (by omega)
    have hdim : n ≤ (t + k).choose (k - 1) := by
      have h2_le : (t + k).choose 2 ≤ (t + k).choose (k - 1) := by
        have hm1 : 2 ≤ k - 1 := by omega
        have hm2 : 2 ≤ (t + k) - (k - 1) := by omega
        set r := min (k - 1) ((t + k) - (k - 1))
        have hsym : (t + k).choose (k - 1) = (t + k).choose r := by
          dsimp only [r]
          by_cases hle : k - 1 ≤ (t + k) - (k - 1)
          · simp [min_eq_left hle]
          · rw [min_eq_right (by omega)]
            exact (Nat.choose_symm (by omega)).symm
        rw [hsym]
        have hmono : ∀ d : ℕ, 2 + d ≤ r → (t + k).choose 2 ≤ (t + k).choose (2 + d) := by
          intro d; induction d with
          | zero => intro _; exact le_rfl
          | succ d ih =>
            intro hd
            refine (ih (by omega)).trans ?_
            have h := Nat.choose_succ_right_eq (t + k) (2 + d)
            have hm : (t + k).choose (2 + d) * (2 + d + 1) ≤
                (t + k).choose (2 + d) * (t + k - (2 + d)) :=
              Nat.mul_le_mul_left _ (by omega)
            rw [show 2 + (d + 1) = 2 + d + 1 by omega]
            nlinarith
        simpa [show 2 + (r - 2) = r by omega] using hmono (r - 2) (by omega)
      have hn_le_2 : n ≤ n.choose 2 := by
        rw [Nat.choose_two_right]
        have hn5 : 5 ≤ n := by omega
        have hmul : n * 2 ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
        exact (Nat.le_div_iff_mul_le (by norm_num)).mpr hmul
      exact hn_le_2.trans ((Nat.choose_le_choose 2 htk_ge).trans h2_le)
    refine ⟨hdim, fun e f he hf_hom hf_ne M hvan => ?_⟩
    by_cases he1 : e = 1
    · -- A nonzero linear form vanishes on at most `k - 1` columns of an MDS code!
      subst he1
      have hM_le : M.card ≤ k - 1 := by
        by_contra hgt
        obtain ⟨S, hSM, hScard⟩ := Finset.exists_subset_card_eq (show k ≤ M.card by omega)
        have htop := isMds_colSpan_eq_top g hmds hScard
        -- Write `f = ∑ r, c r * X r`; `eval (g i) f = 0` for all `i ∈ S` implies `eval v f = 0` for all `v`!
        let L : (Fin k → F) →ₗ[F] F :=
          { toFun := fun v => MvPolynomial.eval v f
            map_add' := fun u v => by
              have hf1 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hf_hom
              rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', MvPolynomial.eval_eq',
                  ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun d hd => ?_
              have hdeg : ∑ r : Fin k, d r = 1 := by
                have := hf1 (MvPolynomial.mem_support_iff.mp hd)
                rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
                simpa using this
              obtain ⟨r0, hr0⟩ : ∃ r0 : Fin k, d = Finsupp.single r0 1 := by
                have hex : ∃ r0 : Fin k, d r0 ≠ 0 := by
                  by_contra ha; push Not at ha; simp [ha] at hdeg
                obtain ⟨r0, hr0⟩ := hex
                refine ⟨r0, Finsupp.ext fun r => ?_⟩
                by_cases h : r = r0
                · subst h
                  have hle : d r ≤ ∑ x : Fin k, d x :=
                    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
                  simp; omega
                · have hpair : d r + d r0 ≤ ∑ x : Fin k, d x := by
                    calc d r + d r0 = ∑ x ∈ ({r, r0} : Finset (Fin k)), d x :=
                          (Finset.sum_pair h).symm
                      _ ≤ ∑ x : Fin k, d x := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
                  simp [h]; omega
              subst hr0
              have hps : ∀ w : Fin k → F, ∏ x : Fin k, w x ^ (Finsupp.single r0 1) x = w r0 :=
                fun w => by
                  rw [Finset.prod_eq_single r0]
                  · simp
                  · intro b _ hb; simp [Finsupp.single_eq_of_ne hb]
                  · intro h; exact absurd (Finset.mem_univ r0) h
              simp only [Pi.add_apply, hps]; ring
            map_smul' := fun c v => by
              have hf1 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hf_hom
              simp only [RingHom.id_apply, smul_eq_mul, MvPolynomial.eval_eq', Finset.mul_sum]
              refine Finset.sum_congr rfl fun d hd => ?_
              have hdeg : ∑ r : Fin k, d r = 1 := by
                have := hf1 (MvPolynomial.mem_support_iff.mp hd)
                rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
                simpa using this
              have hprod : ∏ i : Fin k, (c • v) i ^ d i = c * ∏ i : Fin k, v i ^ d i := by
                simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
                  Finset.prod_pow_eq_pow_sum, hdeg, pow_one]
              rw [hprod]; ring }
        have hker : colSpan g S ≤ LinearMap.ker L := by
          rw [colSpan, Submodule.span_le]
          rintro _ ⟨i, hi, rfl⟩
          exact hvan i (hSM hi)
        rw [htop, top_le_iff] at hker
        have hf0 : f = 0 := by
          have hf1 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hf_hom
          ext d
          rw [AddMonoidAlgebra.coeff_zero]
          by_cases hd : d ∈ f.support
          · have hdeg : ∑ r : Fin k, d r = 1 := by
              have := hf1 (MvPolynomial.mem_support_iff.mp hd)
              rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
              simpa using this
            obtain ⟨r0, rfl⟩ : ∃ r0 : Fin k, d = Finsupp.single r0 1 := by
              have hex : ∃ r0 : Fin k, d r0 ≠ 0 := by
                by_contra ha; push Not at ha; simp [ha] at hdeg
              obtain ⟨r0, hr0⟩ := hex
              refine ⟨r0, Finsupp.ext fun r => ?_⟩
              by_cases h : r = r0
              · subst h
                have hle : d r ≤ ∑ x : Fin k, d x :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
                simp; omega
              · have hpair : d r + d r0 ≤ ∑ x : Fin k, d x := by
                  calc d r + d r0 = ∑ x ∈ ({r, r0} : Finset (Fin k)), d x :=
                        (Finset.sum_pair h).symm
                    _ ≤ ∑ x : Fin k, d x := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
                simp [h]; omega
            have heval0 : MvPolynomial.eval (Pi.single r0 1 : Fin k → F) f = 0 := by
              have hmem : (Pi.single r0 1 : Fin k → F) ∈ LinearMap.ker L := by rw [hker]; trivial
              exact hmem
            have hsingle : MvPolynomial.eval (Pi.single r0 1 : Fin k → F) f =
                f.coeff (Finsupp.single r0 1) := by
              rw [MvPolynomial.eval_eq']
              rw [Finset.sum_eq_single (Finsupp.single r0 1)]
              · have hpr : ∏ i : Fin k, ((Pi.single r0 (1 : F) : Fin k → F) i) ^ (Finsupp.single r0 1 i) = 1 := by
                  rw [Finset.prod_eq_single r0]
                  · simp
                  · intro b _ hb; simp [Finsupp.single_eq_of_ne hb]
                  · intro h; exact absurd (Finset.mem_univ r0) h
                rw [hpr, mul_one]
              · intro d' hd' hne
                have hdeg' : ∑ r : Fin k, d' r = 1 := by
                  have := hf1 (MvPolynomial.mem_support_iff.mp hd')
                  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
                  simpa using this
                obtain ⟨r1, rfl⟩ : ∃ r1 : Fin k, d' = Finsupp.single r1 1 := by
                  have hex : ∃ r1 : Fin k, d' r1 ≠ 0 := by
                    by_contra ha; push Not at ha; simp [ha] at hdeg'
                  obtain ⟨r1, hr1⟩ := hex
                  refine ⟨r1, Finsupp.ext fun r => ?_⟩
                  by_cases h : r = r1
                  · subst h
                    have hle : d' r ≤ ∑ x : Fin k, d' x :=
                      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
                    simp; omega
                  · have hpair : d' r + d' r1 ≤ ∑ x : Fin k, d' x := by
                      calc d' r + d' r1 = ∑ x ∈ ({r, r1} : Finset (Fin k)), d' x :=
                            (Finset.sum_pair h).symm
                        _ ≤ ∑ x : Fin k, d' x := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
                    simp [h]; omega
                have hr10 : r1 ≠ r0 := fun h => hne (by subst h; rfl)
                have hpr0 : ∏ i : Fin k, ((Pi.single r0 (1 : F) : Fin k → F) i) ^ (Finsupp.single r1 1 i) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_univ r1) (by simp [Pi.single_eq_of_ne hr10])
                rw [hpr0, mul_zero]
              · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
            rw [← hsingle, heval0]; rfl
          · exact MvPolynomial.notMem_support_iff.mp hd
        exact hf_ne hf0
      have hrhs : (t + k).choose (k - 1) - (t + k - 1).choose (k - 1) = (t + k - 1).choose (k - 2) := by
        have h := Nat.choose_succ_succ (t + k - 1) (k - 2)
        simp only [Nat.succ_eq_add_one] at h
        rw [show t + k - 1 + 1 = t + k by omega, show k - 2 + 1 = k - 1 by omega] at h
        omega
      rw [hrhs]
      have hge_k : k ≤ (t + k - 1).choose (k - 2) := by
        have hM_ge : k - 1 ≤ t + k - 1 := by omega
        have hstep : t + k - 1 ≤ (t + k - 1).choose (k - 2) := by
          set M := t + k - 1
          conv_lhs => rw [← Nat.choose_one_right M]
          set r := min (k - 2) (M - (k - 2))
          have hsym : M.choose (k - 2) = M.choose r := by
            dsimp only [r]; by_cases h : k - 2 ≤ M - (k - 2)
            · simp [min_eq_left h]
            · rw [min_eq_right (by omega)]; exact (Nat.choose_symm (by omega)).symm
          rw [hsym]
          have hr1 : 1 ≤ r := by omega
          have hr_half : 2 * r ≤ M := by omega
          have hmono : ∀ d : ℕ, 1 + d ≤ r → M.choose 1 ≤ M.choose (1 + d) := by
            intro d; induction d with
            | zero => intro _; exact le_rfl
            | succ d ih =>
              intro hd
              refine (ih (by omega)).trans ?_
              have h := Nat.choose_succ_right_eq M (1 + d)
              have hm : M.choose (1 + d) * (1 + d + 1) ≤ M.choose (1 + d) * (M - (1 + d)) :=
                Nat.mul_le_mul_left _ (by omega)
              rw [show 1 + (d + 1) = 1 + d + 1 by omega]
              nlinarith
          simpa [show 1 + (r - 1) = r by omega] using hmono (r - 1) (by omega)
        have ht1 : 1 ≤ t := by
          have : 2 ≤ (n - 2).choose (k - 2) := by
            calc 2 ≤ n - 2 := by omega
              _ = (n - 2).choose 1 := (Nat.choose_one_right _).symm
              _ ≤ (n - 2).choose (k - 2) := by
                  set M := n - 2
                  set r := min (k - 2) (M - (k - 2))
                  have hsym : M.choose (k - 2) = M.choose r := by
                    dsimp only [r]; by_cases h : k - 2 ≤ M - (k - 2)
                    · simp [min_eq_left h]
                    · rw [min_eq_right (by omega)]; exact (Nat.choose_symm (by omega)).symm
                  rw [hsym]
                  have hr1 : 1 ≤ r := by omega
                  have hr_half : 2 * r ≤ M := by omega
                  have hmono : ∀ d : ℕ, 1 + d ≤ r → M.choose 1 ≤ M.choose (1 + d) := by
                    intro d; induction d with
                    | zero => intro _; exact le_rfl
                    | succ d ih =>
                      intro hd
                      refine (ih (by omega)).trans ?_
                      have h := Nat.choose_succ_right_eq M (1 + d)
                      have hm : M.choose (1 + d) * (1 + d + 1) ≤ M.choose (1 + d) * (M - (1 + d)) :=
                        Nat.mul_le_mul_left _ (by omega)
                      rw [show 1 + (d + 1) = 1 + d + 1 by omega]
                      nlinarith
                  simpa [show 1 + (r - 1) = r by omega] using hmono (r - 1) (by omega)
          omega
        omega
      omega
    · have he2 : 2 ≤ e := by omega
      have hM_le_n : M.card ≤ n := (Finset.card_le_univ M).trans (by simp)
      by_cases hlow : t + k - e ≤ k - 2
      · have hz : (t + k - e).choose (k - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hz, Nat.sub_zero]
        exact hM_le_n.trans hdim
      · have hle2 : (t + k - e).choose (k - 1) ≤ (t + k - 2).choose (k - 1) :=
          Nat.choose_le_choose _ (by omega)
        have hdiff : (t + k).choose (k - 1) - (t + k - 2).choose (k - 1) =
            (t + k - 1).choose (k - 2) + (t + k - 2).choose (k - 2) := by
          have h1 := Nat.choose_succ_succ (t + k - 1) (k - 2)
          have h2 := Nat.choose_succ_succ (t + k - 2) (k - 2)
          simp only [Nat.succ_eq_add_one] at h1 h2
          rw [show t + k - 1 + 1 = t + k by omega, show k - 2 + 1 = k - 1 by omega] at h1
          rw [show t + k - 2 + 1 = t + k - 1 by omega, show k - 2 + 1 = k - 1 by omega] at h2
          omega
        have hge_lin : ∀ (M : ℕ), k - 1 ≤ M → M ≤ M.choose (k - 2) := fun M hM => by
          conv_lhs => rw [← Nat.choose_one_right M]
          set r := min (k - 2) (M - (k - 2))
          have hsym : M.choose (k - 2) = M.choose r := by
            dsimp only [r]; by_cases h : k - 2 ≤ M - (k - 2)
            · simp [min_eq_left h]
            · rw [min_eq_right (by omega)]; exact (Nat.choose_symm (by omega)).symm
          rw [hsym]
          have hr1 : 1 ≤ r := by omega
          have hr_half : 2 * r ≤ M := by omega
          have hmono : ∀ d : ℕ, 1 + d ≤ r → M.choose 1 ≤ M.choose (1 + d) := by
            intro d; induction d with
            | zero => intro _; exact le_rfl
            | succ d ih =>
              intro hd
              refine (ih (by omega)).trans ?_
              have h := Nat.choose_succ_right_eq M (1 + d)
              have hm : M.choose (1 + d) * (1 + d + 1) ≤ M.choose (1 + d) * (M - (1 + d)) :=
                Nat.mul_le_mul_left _ (by omega)
              rw [show 1 + (d + 1) = 1 + d + 1 by omega]
              nlinarith
          simpa [show 1 + (r - 1) = r by omega] using hmono (r - 1) (by omega)
        have h1 := hge_lin (t + k - 1) (by omega)
        have h2 := hge_lin (t + k - 2) (by omega)
        omega

/-- Prime-field corollary of Theorem 1(2): when `q = p` is prime, `p ∤ D_k` holds automatically. -/
theorem thm1_prime_field_bounds [Fintype F] [DecidableEq F] {p : ℕ} [CharP F p] (hp : p.Prime)
    (hq : Fintype.card F = p) (g : Fin n → Fin k → F) (hmds3 : IsMds3 g)
    (hk : 3 ≤ k) (hn : 2 * k - 1 ≤ n) :
    let t := Fintype.card F - 1 - (n - 2).choose (k - 1)
    n ≤ (t + k).choose (k - 1) ∧
    ∀ (e : ℕ) (f : MvPolynomial (Fin k) F), 1 ≤ e →
      f ∈ MvPolynomial.homogeneousSubmodule (Fin k) F e → f ≠ 0 →
      ∀ M : Finset (Fin n), (∀ i ∈ M, MvPolynomial.eval (g i) f = 0) →
        M.card ≤ (t + k).choose (k - 1) - (t + k - e).choose (k - 1) := by
  have hq_ge : 1 + (n - 2).choose (k - 1) ≤ Fintype.card F :=
    mds3_field_size_ge_binom_add_one g hmds3 hk (by omega)
  have hDk_lt : (n - 2).choose (k - 2) - 1 < p := by
    have := Dk_lt_binom_pred hk hn; omega
  have hDk_pos : 0 < (n - 2).choose (k - 2) - 1 := by
    have : 2 ≤ (n - 2).choose (k - 2) := by
      have hm1 : 1 ≤ k - 2 := by omega
      have hm2 : 1 ≤ (n - 2) - (k - 2) := by omega
      set M := n - 2
      have hM : 3 ≤ M := by omega
      calc 2 ≤ M := by omega
        _ = M.choose 1 := (Nat.choose_one_right M).symm
        _ ≤ M.choose (k - 2) := by
            set r := min (k - 2) (M - (k - 2))
            have hsym : M.choose (k - 2) = M.choose r := by
              dsimp only [r]; by_cases h : k - 2 ≤ M - (k - 2)
              · simp [min_eq_left h]
              · rw [min_eq_right (by omega)]; exact (Nat.choose_symm (by omega)).symm
            rw [hsym]
            have hr1 : 1 ≤ r := by omega
            have hr_half : 2 * r ≤ M := by omega
            have hmono : ∀ d : ℕ, 1 + d ≤ r → M.choose 1 ≤ M.choose (1 + d) := by
              intro d; induction d with
              | zero => intro _; exact le_rfl
              | succ d ih =>
                intro hd
                refine (ih (by omega)).trans ?_
                have h := Nat.choose_succ_right_eq M (1 + d)
                have hm : M.choose (1 + d) * (1 + d + 1) ≤ M.choose (1 + d) * (M - (1 + d)) :=
                  Nat.mul_le_mul_left _ (by omega)
                rw [show 1 + (d + 1) = 1 + d + 1 by omega]
                nlinarith
            simpa [show 1 + (r - 1) = r by omega] using hmono (r - 1) (by omega)
    omega
  exact thm1_general_k_bounds hp g hmds3 hk hn (Nat.not_dvd_of_pos_of_lt hDk_pos hDk_lt)

private theorem charP_of_card_eq_prime [Fintype F] {p : ℕ} (hp : p.Prime)
    (hq : Fintype.card F = p) : CharP F p := by
  have : CharP F (ringChar F) := ringChar.charP F
  obtain ⟨n, _, heq⟩ := FiniteField.card F (ringChar F)
  rw [hq] at heq
  have hdvd : ringChar F ∣ p := heq ▸ dvd_pow_self _ n.ne_zero
  have hne1 : ringChar F ≠ 1 := CharP.ringChar_ne_one
  have hrc : ringChar F = p := (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
  exact hrc ▸ ringChar.charP F

/-- Concrete `k = 4` exclusions from Theorem 1: no `[7, 4]_{11}`, `[13, 4]_{167}`, or
`[24, 4]_{1543}` `MDS(3)` code exists. -/
theorem thm1_no_7_4_11 [Fintype F] [DecidableEq F] (hq : Fintype.card F = 11)
    (g : Fin 7 → Fin 4 → F) : ¬ IsMds3 g := by
  intro hg
  have hp : Nat.Prime 11 := by norm_num
  have : CharP F 11 := charP_of_card_eq_prime hp hq
  have h := (thm1_prime_field_bounds hp hq g hg (by norm_num) (by norm_num)).1
  rw [hq] at h; exact absurd h (by decide)

theorem thm1_no_13_4_167 [Fintype F] [DecidableEq F] (hq : Fintype.card F = 167)
    (g : Fin 13 → Fin 4 → F) : ¬ IsMds3 g := by
  intro hg
  have hp : Nat.Prime 167 := by norm_num
  have : CharP F 167 := charP_of_card_eq_prime hp hq
  have h := (thm1_prime_field_bounds hp hq g hg (by norm_num) (by norm_num)).1
  rw [hq] at h; exact absurd h (by decide)

theorem thm1_no_24_4_1543 [Fintype F] [DecidableEq F] (hq : Fintype.card F = 1543)
    (g : Fin 24 → Fin 4 → F) : ¬ IsMds3 g := by
  intro hg
  have hp : Nat.Prime 1543 := by norm_num
  have : CharP F 1543 := charP_of_card_eq_prime hp hq
  have h := (thm1_prime_field_bounds hp hq g hg (by norm_num) (by norm_num)).1
  rw [hq] at h; exact absurd h (by decide)

end Theorem1

end InfoTheory.PaperProofs.HigherOrderMds3Bounds

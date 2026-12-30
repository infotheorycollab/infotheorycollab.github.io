import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Elliptic Affine Polar Graph `VO_4^-(p)` and Two-Distance Tight Frame

This module formalizes the finite-field quadratic form `Q(x, y, z, r) = x^2 + y^2 + z^2 - r^2`
over `F_p` for primes `p ≡ 3 (mod 4)`, its Witt index 1 property, the ovoid count
`|Q^-(3, p)| = p^2 + 1`, the strongly regular graph `VO_4^-(p)` with parameters
`(p^4, (p-1)(p^2+1), p-2, p(p-1))`, isotropic pencils, and the rank-`m` positive semidefinite
Gram matrix `G = I - μ A + ν Ā = Φᵀ Φ`.
-/

namespace InfoTheory.PaperProofs.ExplicitRipMatricesBarriers

open scoped Matrix BigOperators

section QuadraticForm

variable {p : ℕ}

/-- The 4-dimensional vector space `F_p^4`. -/
abbrev F4 (p : ℕ) := Fin 4 → ZMod p

/-- The elliptic quadratic form `Q(x, y, z, r) = x^2 + y^2 + z^2 - r^2` on `F_p^4`. -/
def Q (u : F4 p) : ZMod p :=
  u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - u 3 ^ 2

/-- The associated symmetric bilinear form `B(u, v) = x₁x₂ + y₁y₂ + z₁z₂ - r₁r₂`. -/
def B (u v : F4 p) : ZMod p :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u 3 * v 3

lemma Q_zero : Q (0 : F4 p) = 0 := by simp [Q]
lemma Q_neg (u : F4 p) : Q (-u) = Q u := by simp [Q]

lemma Q_smul (c : ZMod p) (u : F4 p) : Q (c • u) = c ^ 2 * Q u := by
  simp only [Q, Pi.smul_apply, smul_eq_mul]; ring

lemma B_symm (u v : F4 p) : B u v = B v u := by simp only [B]; ring
lemma B_self (u : F4 p) : B u u = Q u := by simp only [B, Q]; ring
lemma B_add_left (u v w : F4 p) : B (u + v) w = B u w + B v w := by
  simp only [B, Pi.add_apply]; ring
lemma B_add_right (u v w : F4 p) : B u (v + w) = B u v + B u w := by
  simp only [B, Pi.add_apply]; ring
lemma B_sub_left (u v w : F4 p) : B (u - v) w = B u w - B v w := by
  simp only [B, Pi.sub_apply]; ring
lemma B_sub_right (u v w : F4 p) : B u (v - w) = B u v - B u w := by
  simp only [B, Pi.sub_apply]; ring
lemma B_smul_left (c : ZMod p) (u v : F4 p) : B (c • u) v = c * B u v := by
  simp only [B, Pi.smul_apply, smul_eq_mul]; ring
lemma B_smul_right (c : ZMod p) (u v : F4 p) : B u (c • v) = c * B u v := by
  simp only [B, Pi.smul_apply, smul_eq_mul]; ring

lemma Q_add (u v : F4 p) : Q (u + v) = Q u + 2 * B u v + Q v := by
  simp only [Q, B, Pi.add_apply]; ring

lemma Q_sub (u v : F4 p) : Q (u - v) = Q u - 2 * B u v + Q v := by
  simp only [Q, B, Pi.sub_apply]; ring

lemma p_ge_three_of_mod_four (hp4 : p % 4 = 3) : 3 ≤ p := by omega
lemma p_ne_two_of_mod_four (hp4 : p % 4 = 3) : p ≠ 2 := by omega

lemma two_ne_zero_zmod [Fact p.Prime] (hp4 : p % 4 = 3) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
  omega

lemma neg_one_not_sq [Fact p.Prime] (hp4 : p % 4 = 3) : ¬ ∃ x : ZMod p, x ^ 2 = -1 := by
  intro ⟨x, hx⟩
  have hne : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp ⟨x, by rw [← sq, hx]⟩
  exact hne hp4

lemma sq_add_sq_eq_zero_iff [Fact p.Prime] (hp4 : p % 4 = 3) (a b : ZMod p) :
    a ^ 2 + b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    by_cases hb : b = 0
    · subst hb
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        sq_eq_zero_iff] at h
      exact ⟨h, rfl⟩
    · exfalso
      apply neg_one_not_sq hp4
      refine ⟨a * b⁻¹, ?_⟩
      have : (a * b⁻¹) ^ 2 = a ^ 2 * (b ^ 2)⁻¹ := by ring
      rw [this, eq_neg_of_add_eq_zero_left h, neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 hb)]
  · rintro ⟨rfl, rfl⟩; simp

private lemma three_iso_dep [Fact p.Prime] (hp4 : p % 4 = 3)
    (a b : Fin 3 → ZMod p)
    (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 0)
    (hb : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 0)
    (hab : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = 0)
    (ha0 : a ≠ 0) :
    ∃ c : ZMod p, b = c • a := by
  have ha2 : a 2 ≠ 0 := by
    intro h2
    rw [h2, zero_pow (by norm_num), add_zero] at ha
    have ⟨h0, h1⟩ := (sq_add_sq_eq_zero_iff hp4 (a 0) (a 1)).mp ha
    apply ha0; ext i; fin_cases i <;> assumption
  refine ⟨b 2 * (a 2)⁻¹, ?_⟩
  set c := b 2 * (a 2)⁻¹
  set w : Fin 3 → ZMod p := b - c • a
  have hw2 : w 2 = 0 := by
    simp only [w, c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, inv_mul_cancel₀ ha2, mul_one, sub_self]
  have hw_sq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 0 := by
    have h1 : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 =
        (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) - 2 * c * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) +
          c ^ 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) := by
      simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, hb, hab, ha]; ring
  rw [hw2, zero_pow (by norm_num), add_zero] at hw_sq
  have ⟨hw0, hw1⟩ := (sq_add_sq_eq_zero_iff hp4 (w 0) (w 1)).mp hw_sq
  ext i
  have hwi : w i = 0 := by fin_cases i <;> assumption
  exact sub_eq_zero.mp hwi

/-- Helper: there is no orthogonal pair `(a, b)` in `F_p^3` with `‖a‖² = 1`, `‖b‖² = 0`, `b ≠ 0`. -/
private lemma no_unit_orth_iso3 [Fact p.Prime] (hp4 : p % 4 = 3)
    (a b : Fin 3 → ZMod p)
    (ha_sq : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1)
    (hb_sq : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 0)
    (hab : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = 0)
    (hb0 : b ≠ 0) : False := by
  let c0 := a 1 * b 2 - a 2 * b 1
  let c1 := a 2 * b 0 - a 0 * b 2
  let c2 := a 0 * b 1 - a 1 * b 0
  let c : Fin 3 → ZMod p := ![c0, c1, c2]
  have hc_sq : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 = 0 := by
    have hid : c0 ^ 2 + c1 ^ 2 + c2 ^ 2 =
        (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) -
          (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) ^ 2 := by simp only [c0, c1, c2]; ring
    change c0 ^ 2 + c1 ^ 2 + c2 ^ 2 = 0
    rw [hid, ha_sq, hb_sq, hab]; ring
  have hbc : b 0 * c 0 + b 1 * c 1 + b 2 * c 2 = 0 := by
    change b 0 * c0 + b 1 * c1 + b 2 * c2 = 0
    simp only [c0, c1, c2]; ring
  obtain ⟨lam, hlam⟩ := three_iso_dep hp4 b c hb_sq hc_sq hbc hb0
  have hc0 : c0 = lam * b 0 := congrFun hlam 0
  have hc1 : c1 = lam * b 1 := congrFun hlam 1
  have hc2 : c2 = lam * b 2 := congrFun hlam 2
  have h0 : (lam ^ 2 + 1) * b 0 = 0 := by
    have ht : a 1 * c2 - a 2 * c1 = (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * a 0 -
        (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * b 0 := by simp only [c1, c2]; ring
    have hl : a 1 * c2 - a 2 * c1 = lam ^ 2 * b 0 := by
      rw [hc1, hc2]; linear_combination lam * hc0
    rw [hl, hab, ha_sq] at ht; linear_combination ht
  have h1 : (lam ^ 2 + 1) * b 1 = 0 := by
    have ht : a 2 * c0 - a 0 * c2 = (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * a 1 -
        (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * b 1 := by simp only [c0, c2]; ring
    have hl : a 2 * c0 - a 0 * c2 = lam ^ 2 * b 1 := by
      rw [hc0, hc2]; linear_combination lam * hc1
    rw [hl, hab, ha_sq] at ht; linear_combination ht
  have h2 : (lam ^ 2 + 1) * b 2 = 0 := by
    have ht : a 0 * c1 - a 1 * c0 = (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * a 2 -
        (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * b 2 := by simp only [c0, c1]; ring
    have hl : a 0 * c1 - a 1 * c0 = lam ^ 2 * b 2 := by
      rw [hc0, hc1]; linear_combination lam * hc2
    rw [hl, hab, ha_sq] at ht; linear_combination ht
  have hlam_sq : lam ^ 2 = -1 := by
    have hex : ∃ i : Fin 3, b i ≠ 0 := by
      by_contra hall; push Not at hall; exact hb0 (funext hall)
    rcases hex with ⟨i, hi⟩
    have hmul : (lam ^ 2 + 1) * b i = 0 := by fin_cases i <;> assumption
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hmul).resolve_right hi)
  exact neg_one_not_sq hp4 ⟨lam, hlam_sq⟩

/-- Witt index 1 for `(F_p^4, Q)`: any two orthogonal isotropic vectors with `u ≠ 0` are
collinear. -/
theorem witt_index_one [Fact p.Prime] (hp4 : p % 4 = 3)
    {u v : F4 p} (hu : Q u = 0) (hv : Q v = 0) (huv : B u v = 0) (hu0 : u ≠ 0) :
    ∃ c : ZMod p, v = c • u := by
  by_cases hu3 : u 3 = 0
  · by_cases hv3 : v 3 = 0
    · let a : Fin 3 → ZMod p := fun i => u i.castSucc
      let b : Fin 3 → ZMod p := fun i => v i.castSucc
      have ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 0 := by simpa [a, Q, hu3] using hu
      have hb : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 0 := by simpa [b, Q, hv3] using hv
      have hab : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = 0 := by simpa [a, b, B, hu3, hv3] using huv
      have ha0 : a ≠ 0 := by
        intro h; apply hu0; ext i; fin_cases i
        · exact congrFun h 0
        · exact congrFun h 1
        · exact congrFun h 2
        · exact hu3
      obtain ⟨c, hc⟩ := three_iso_dep hp4 a b ha hb hab ha0
      refine ⟨c, ?_⟩
      ext i; fin_cases i
      · exact congrFun hc 0
      · exact congrFun hc 1
      · exact congrFun hc 2
      · simp [hu3, hv3]
    · exfalso
      let u1 : F4 p := (v 3)⁻¹ • v
      have hu1_3 : u1 3 = 1 := by simp [u1, inv_mul_cancel₀ hv3]
      have hu1_Q : Q u1 = 0 := by rw [Q_smul, hv, mul_zero]
      have hu1_B : B u1 u = 0 := by rw [B_smul_left, B_symm, huv, mul_zero]
      let a : Fin 3 → ZMod p := fun i => u1 i.castSucc
      let b : Fin 3 → ZMod p := fun i => u i.castSucc
      have ha_sq : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by
        have : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 - 1 ^ 2 = 0 := by simpa [a, Q, hu1_3] using hu1_Q
        linear_combination this
      have hb_sq : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 0 := by simpa [b, Q, hu3] using hu
      have hab : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = 0 := by simpa [a, b, B, hu3] using hu1_B
      have hb0 : b ≠ 0 := by
        intro h; apply hu0; ext i; fin_cases i
        · exact congrFun h 0
        · exact congrFun h 1
        · exact congrFun h 2
        · exact hu3
      exact no_unit_orth_iso3 hp4 a b ha_sq hb_sq hab hb0
  · let u1 : F4 p := (u 3)⁻¹ • u
    have hu1_3 : u1 3 = 1 := by simp [u1, inv_mul_cancel₀ hu3]
    have hu1_Q : Q u1 = 0 := by rw [Q_smul, hu, mul_zero]
    let w : F4 p := v - v 3 • u1
    have hw3 : w 3 = 0 := by simp [w, hu1_3]
    have hw_Q : Q w = 0 := by
      rw [Q_sub, hv, Q_smul, hu1_Q, B_smul_right, B_smul_right, B_symm, huv]; ring
    have hw_B : B u1 w = 0 := by
      rw [B_sub_right, B_smul_right, B_self, hu1_Q, B_smul_left, huv]; ring
    by_cases hw0 : w = 0
    · refine ⟨v 3 * (u 3)⁻¹, ?_⟩
      calc v = v 3 • u1 := sub_eq_zero.mp hw0
        _ = (v 3 * (u 3)⁻¹) • u := by rw [smul_smul]
    · exfalso
      let a : Fin 3 → ZMod p := fun i => u1 i.castSucc
      let b : Fin 3 → ZMod p := fun i => w i.castSucc
      have ha_sq : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by
        have : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 - 1 ^ 2 = 0 := by simpa [a, Q, hu1_3] using hu1_Q
        linear_combination this
      have hb_sq : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 0 := by simpa [b, Q, hw3] using hw_Q
      have hab : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = 0 := by simpa [a, b, B, hw3] using hw_B
      have hb0 : b ≠ 0 := by
        intro h; apply hw0; ext i; fin_cases i
        · exact congrFun h 0
        · exact congrFun h 1
        · exact congrFun h 2
        · exact hw3
      exact no_unit_orth_iso3 hp4 a b ha_sq hb_sq hab hb0

/-- Exact count of nonzero isotropic vectors in `(F_p^4, Q)`: `(p - 1)(p^2 + 1)`. -/
theorem card_isotropic_nonzero [Fact p.Prime] (hp4 : p % 4 = 3) :
    (Finset.univ.filter (fun u : F4 p => u ≠ 0 ∧ Q u = 0)).card = (p - 1) * (p ^ 2 + 1) := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp4
  let S := Finset.univ.filter (fun u : F4 p => u ≠ 0 ∧ Q u = 0)
  let I := ((ZMod p)ˣ × (ZMod p × ZMod p)) ⊕ (ZMod p)ˣ
  let f : I → F4 p
    | Sum.inl (t, (a, b)) => (t : ZMod p) • ![a ^ 2 + b ^ 2 - 1, 2 * a, 2 * b, a ^ 2 + b ^ 2 + 1]
    | Sum.inr t => (t : ZMod p) • ![1, 0, 0, 1]
  have hf_mem : ∀ x : I, f x ∈ S := by
    rintro (⟨t, a, b⟩ | t)
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, f]
      refine ⟨?_, ?_⟩
      · intro h0
        have h3 := congrFun h0 3
        have h0' := congrFun h0 0
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val,
          Pi.zero_apply] at h3 h0'
        have : (t : ZMod p) * 2 = 0 := by linear_combination h3 - h0'
        exact (mul_eq_zero.mp this).elim t.ne_zero h2
      · rw [Q_smul]; simp only [Q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, f]
      refine ⟨?_, ?_⟩
      · intro h0
        have h00 := congrFun h0 0
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one, Pi.zero_apply] at h00
        exact t.ne_zero h00
      · rw [Q_smul]; simp only [Q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hf_inj : Function.Injective f := by
    rintro (⟨t1, a1, b1⟩ | t1) (⟨t2, a2, b2⟩ | t2) h
    · have h30 : (t1 : ZMod p) * 2 = (t2 : ZMod p) * 2 := by
        have h0 := congrFun h 0; have h3 := congrFun h 3
        simp only [f, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val] at h0 h3
        linear_combination h3 - h0
      have ht : t1 = t2 := Units.ext (mul_right_cancel₀ h2 h30)
      subst ht
      have h1 := congrFun h 1; have h2' := congrFun h 2
      simp only [f, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val] at h1 h2'
      have ha : a1 = a2 := mul_left_cancel₀ h2 (mul_left_cancel₀ t1.ne_zero h1)
      have hb : b1 = b2 := mul_left_cancel₀ h2 (mul_left_cancel₀ t1.ne_zero h2')
      subst ha; subst hb; rfl
    · exfalso
      have h0 := congrFun h 0; have h3 := congrFun h 3
      simp only [f, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val] at h0 h3
      have : (t1 : ZMod p) * 2 = 0 := by linear_combination h3 - h0
      exact (mul_eq_zero.mp this).elim t1.ne_zero h2
    · exfalso
      have h0 := congrFun h 0; have h3 := congrFun h 3
      simp only [f, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val] at h0 h3
      have : (t2 : ZMod p) * 2 = 0 := by linear_combination h0 - h3
      exact (mul_eq_zero.mp this).elim t2.ne_zero h2
    · have h0 := congrFun h 0
      simp only [f, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one] at h0
      exact congrArg Sum.inr (Units.ext h0)
  have hf_surj : ∀ u ∈ S, ∃ x : I, f x = u := by
    intro u hu
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨hu0, hQ⟩
    by_cases h30 : u 3 - u 0 = 0
    · have hu30 : u 3 = u 0 := sub_eq_zero.mp h30
      have h12 : u 1 ^ 2 + u 2 ^ 2 = 0 := by
        simp only [Q, hu30] at hQ; linear_combination hQ
      have ⟨hu1, hu2⟩ := (sq_add_sq_eq_zero_iff hp4 (u 1) (u 2)).mp h12
      have hu00 : u 0 ≠ 0 := by
        intro h; apply hu0; ext i; fin_cases i
        · exact h
        · exact hu1
        · exact hu2
        · change u 3 = 0; rw [hu30, h]
      refine ⟨Sum.inr (Units.mk0 (u 0) hu00), ?_⟩
      ext i; fin_cases i
      · simp [f]
      · simp [f, hu1]
      · simp [f, hu2]
      · simp [f, hu30]
    · set d := u 3 - u 0
      have hd : d ≠ 0 := h30
      have ht0 : d * (2 : ZMod p)⁻¹ ≠ 0 := mul_ne_zero hd (inv_ne_zero h2)
      let t : (ZMod p)ˣ := Units.mk0 (d * (2 : ZMod p)⁻¹) ht0
      let a : ZMod p := u 1 * d⁻¹
      let b : ZMod p := u 2 * d⁻¹
      refine ⟨Sum.inl (t, (a, b)), ?_⟩
      have hab_sq : a ^ 2 + b ^ 2 = (u 3 + u 0) * d⁻¹ := by
        have hQ' : u 1 ^ 2 + u 2 ^ 2 = (u 3 + u 0) * d := by
          simp only [Q] at hQ; linear_combination hQ
        calc a ^ 2 + b ^ 2 = (u 1 ^ 2 + u 2 ^ 2) * (d⁻¹) ^ 2 := by simp [a, b]; ring
          _ = ((u 3 + u 0) * d) * (d⁻¹) ^ 2 := by rw [hQ']
          _ = (u 3 + u 0) * d⁻¹ := by field_simp [hd]
      ext i; fin_cases i
      · change (t : ZMod p) * (a ^ 2 + b ^ 2 - 1) = u 0
        simp only [t, Units.val_mk0, hab_sq]; field_simp [hd, h2]; simp only [d]; ring
      · change (t : ZMod p) * (2 * a) = u 1
        simp only [t, a, Units.val_mk0]; field_simp [hd, h2]
      · change (t : ZMod p) * (2 * b) = u 2
        simp only [t, b, Units.val_mk0]; field_simp [hd, h2]
      · change (t : ZMod p) * (a ^ 2 + b ^ 2 + 1) = u 3
        simp only [t, Units.val_mk0, hab_sq]; field_simp [hd, h2]; simp only [d]; ring
  have hcard : S.card = Fintype.card I := by
    symm
    refine Finset.card_bij (fun x _ => f x) (fun x _ => hf_mem x) (fun x _ y _ h => hf_inj h)
      (fun u hu => let ⟨x, hx⟩ := hf_surj u hu; ⟨x, Finset.mem_univ x, hx⟩)
  rw [hcard]
  simp only [I, Fintype.card_sum, Fintype.card_prod, ZMod.card_units_eq_totient,
    Nat.totient_prime Fact.out, ZMod.card]
  ring

end QuadraticForm

section VO4Graph

variable {p : ℕ}

/-- Adjacency in `VO_4^-(p)`: distinct vertices `u, v ∈ F_p^4` with `Q(u - v) = 0`. -/
def voAdj (u v : F4 p) : Prop :=
  u ≠ v ∧ Q (u - v) = 0

instance : DecidableRel (voAdj (p := p)) := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ Q (u - v) = 0))

lemma voAdj_irrefl (u : F4 p) : ¬ voAdj u u := fun h => h.1 rfl

lemma voAdj_symm {u v : F4 p} (h : voAdj u v) : voAdj v u := by
  refine ⟨h.1.symm, ?_⟩
  rw [← Q_neg, neg_sub]
  exact h.2

/-- An isotropic affine line (pencil) in `VO_4^-(p)`. -/
def IsPencil [NeZero p] (P : Finset (F4 p)) : Prop :=
  ∃ u d : F4 p, d ≠ 0 ∧ Q d = 0 ∧ P = Finset.univ.image (fun t : ZMod p => u + t • d)

noncomputable instance [NeZero p] : DecidablePred (IsPencil (p := p)) := Classical.decPred _

lemma card_pencil [Fact p.Prime] {P : Finset (F4 p)} (hP : IsPencil P) : P.card = p := by
  rcases hP with ⟨u, d, hd0, _, rfl⟩
  rw [Finset.card_image_of_injective]
  · simp [ZMod.card]
  · intro t₁ t₂ h
    have hsub : (t₁ - t₂) • d = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel h
    by_contra hne
    have hne' : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hne
    have : d = 0 := by
      have := congrArg ((t₁ - t₂)⁻¹ • ·) hsub
      simp [smul_smul, inv_mul_cancel₀ hne'] at this
      exact this
    exact hd0 this

lemma pencil_is_clique [NeZero p] {P : Finset (F4 p)} (hP : IsPencil P)
    {u v : F4 p} (hu : u ∈ P) (hv : v ∈ P) (hne : u ≠ v) : voAdj u v := by
  rcases hP with ⟨u₀, d, _, hQd, rfl⟩
  rcases Finset.mem_image.mp hu with ⟨t₁, _, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨t₂, _, rfl⟩
  refine ⟨hne, ?_⟩
  have hsub : (u₀ + t₁ • d) - (u₀ + t₂ • d) = (t₁ - t₂) • d := by
    rw [sub_smul]; abel
  rw [hsub, Q_smul, hQd, mul_zero]

lemma pencil_eq_of_mem_mem [Fact p.Prime]
    {P : Finset (F4 p)} (hP : IsPencil P)
    {u v : F4 p} (hu : u ∈ P) (hv : v ∈ P) (hne : u ≠ v) :
    P = Finset.univ.image (fun t : ZMod p => u + t • (v - u)) := by
  rcases hP with ⟨u₀, d, _, _, rfl⟩
  rcases Finset.mem_image.mp hu with ⟨t₁, _, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨t₂, _, rfl⟩
  have htne : t₂ - t₁ ≠ 0 := by
    intro h; exact hne (by rw [sub_eq_zero.mp h])
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨(t - t₁) * (t₂ - t₁)⁻¹, ?_⟩
    have hvu : (u₀ + t₂ • d) - (u₀ + t₁ • d) = (t₂ - t₁) • d := by rw [sub_smul]; abel
    rw [hvu, smul_smul, mul_assoc, inv_mul_cancel₀ htne, mul_one, sub_smul]
    abel
  · rintro ⟨s, rfl⟩
    refine ⟨t₁ + s * (t₂ - t₁), ?_⟩
    have hvu : (u₀ + t₂ • d) - (u₀ + t₁ • d) = (t₂ - t₁) • d := by rw [sub_smul]; abel
    rw [hvu, smul_smul, add_smul]
    abel

lemma exists_unique_pencil_of_adj [Fact p.Prime]
    {u v : F4 p} (huv : voAdj u v) :
    ∃! P : Finset (F4 p), IsPencil P ∧ u ∈ P ∧ v ∈ P := by
  let P0 := Finset.univ.image (fun t : ZMod p => u + t • (v - u))
  have hP0 : IsPencil P0 := ⟨u, v - u, sub_ne_zero.mpr huv.1.symm, by
    rw [← Q_neg, neg_sub]; exact huv.2, rfl⟩
  have hu : u ∈ P0 := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
  have hv : v ∈ P0 := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩
  refine ⟨P0, ⟨hP0, hu, hv⟩, ?_⟩
  rintro P ⟨hP, huP, hvP⟩
  exact pencil_eq_of_mem_mem hP huP hvP huv.1

lemma pencil_inter_card_le_one [Fact p.Prime]
    {P₁ P₂ : Finset (F4 p)} (h₁ : IsPencil P₁) (h₂ : IsPencil P₂) (hne : P₁ ≠ P₂) :
    (P₁ ∩ P₂).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro u hu v hv
  by_contra huv
  rw [Finset.mem_inter] at hu hv
  have heq₁ := pencil_eq_of_mem_mem h₁ hu.1 hv.1 huv
  have heq₂ := pencil_eq_of_mem_mem h₂ hu.2 hv.2 huv
  exact hne (heq₁.trans heq₂.symm)

/-- SRG degree: every vertex in `VO_4^-(p)` has `(p - 1)(p^2 + 1)` neighbors. -/
theorem srg_degree [Fact p.Prime] (hp4 : p % 4 = 3) (u : F4 p) :
    (Finset.univ.filter (fun v : F4 p => voAdj u v)).card = (p - 1) * (p ^ 2 + 1) := by
  have hbij : (Finset.univ.filter (fun v : F4 p => voAdj u v)).card =
      (Finset.univ.filter (fun d : F4 p => d ≠ 0 ∧ Q d = 0)).card := by
    refine Finset.card_bij (fun v _ => u - v) ?_ ?_ ?_
    · intro v hv
      have hv' : voAdj u v := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_ne_zero.mpr hv'.1, hv'.2⟩
    · intro v₁ _ v₂ _ h; exact sub_right_injective h
    · intro d hd
      have hd' : d ≠ 0 ∧ Q d = 0 := (Finset.mem_filter.mp hd).2
      refine ⟨u - d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by abel⟩
      refine ⟨fun h => hd'.1 (sub_eq_self.mp h.symm), ?_⟩
      have : u - (u - d) = d := by abel
      rw [this]; exact hd'.2
  rw [hbij, card_isotropic_nonzero hp4]

/-- Each vertex of `VO_4^-(p)` lies on exactly `p^2 + 1` pencils. -/
theorem card_pencils_through_point [Fact p.Prime] (hp4 : p % 4 = 3) (u : F4 p) :
    (Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ u ∈ P)).card = p ^ 2 + 1 := by
  let S := Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ u ∈ P)
  let N := Finset.univ.filter (fun v : F4 p => voAdj u v)
  have hN : N.card = (p - 1) * (p ^ 2 + 1) := srg_degree hp4 u
  have hdc : N.card = S.card * (p - 1) := by
    have h1 : N.card = ∑ P ∈ S, (P.erase u).card := by
      have hbi : N = S.biUnion (fun P => P.erase u) := by
        ext v
        simp only [N, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_erase]
        constructor
        · intro huv
          obtain ⟨P, ⟨hP, huP, hvP⟩, _⟩ := exists_unique_pencil_of_adj huv
          exact ⟨P, ⟨hP, huP⟩, huv.1.symm, hvP⟩
        · rintro ⟨P, ⟨hP, huP⟩, hvu, hvP⟩
          exact pencil_is_clique hP huP hvP hvu.symm
      rw [hbi, Finset.card_biUnion]
      intro P₁ hP₁ P₂ hP₂ hne
      change Disjoint (P₁.erase u) (P₂.erase u)
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [Finset.mem_erase] at hv₁ hv₂
      have hP₁' : IsPencil P₁ ∧ u ∈ P₁ := (Finset.mem_filter.mp hP₁).2
      have hP₂' : IsPencil P₂ ∧ u ∈ P₂ := (Finset.mem_filter.mp hP₂).2
      have hle := pencil_inter_card_le_one hP₁'.1 hP₂'.1 hne
      have hsub : ({u, v} : Finset (F4 p)) ⊆ P₁ ∩ P₂ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hP₁'.2, hP₂'.2⟩
        · exact Finset.mem_inter.mpr ⟨hv₁.2, hv₂.2⟩
      have h2 : 2 ≤ (P₁ ∩ P₂).card := by
        calc 2 = ({u, v} : Finset (F4 p)).card := (Finset.card_pair hv₁.1.symm).symm
          _ ≤ (P₁ ∩ P₂).card := Finset.card_le_card hsub
      omega
    rw [h1]
    have hconst : ∀ P ∈ S, (P.erase u).card = p - 1 := by
      intro P hP
      have hP' : IsPencil P ∧ u ∈ P := (Finset.mem_filter.mp hP).2
      rw [Finset.card_erase_of_mem hP'.2, card_pencil hP'.1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hp1 : 0 < p - 1 := by have := p_ge_three_of_mod_four hp4; omega
  rw [hN, mul_comm] at hdc
  exact Nat.eq_of_mul_eq_mul_right hp1 hdc.symm

/-- Total number of pencils in `VO_4^-(p)` is `p^3 (p^2 + 1)`. -/
theorem card_all_pencils [Fact p.Prime] (hp4 : p % 4 = 3) :
    (Finset.univ.filter (IsPencil (p := p))).card = p ^ 3 * (p ^ 2 + 1) := by
  let All := Finset.univ.filter (IsPencil (p := p))
  have h1 : ∑ P ∈ All, P.card = All.card * p := by
    have hconst : ∀ P ∈ All, P.card = p := fun P hP =>
      card_pencil (Finset.mem_filter.mp hP).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have h2 : ∑ P ∈ All, P.card =
      ∑ u : F4 p, (Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ u ∈ P)).card := by
    simp only [All, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => ?_
    by_cases hP : IsPencil P
    · simp only [hP, true_and, ite_true]
      rw [← Finset.sum_filter]
      congr 1; ext x; simp
    · simp [hP]
  rw [h2] at h1
  have h3 : (∑ u : F4 p, (Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ u ∈ P)).card) =
      p ^ 4 * (p ^ 2 + 1) := by
    simp only [card_pencils_through_point hp4, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, ZMod.card, Finset.prod_const, Fintype.card_fin, smul_eq_mul]
  rw [h3] at h1
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have : p ^ 3 * (p ^ 2 + 1) * p = All.card * p := by
    calc p ^ 3 * (p ^ 2 + 1) * p = p ^ 4 * (p ^ 2 + 1) := by ring
      _ = All.card * p := h1
  exact Nat.eq_of_mul_eq_mul_right hp0 this.symm

/-- Number of solutions `(a, b) ∈ F_p^2` to `a^2 + b^2 = c` for `c ≠ 0` is `p + 1`. -/
private lemma card_sq_add_sq_eq [Fact p.Prime] (hp4 : p % 4 = 3) {c : ZMod p} (hc : c ≠ 0) :
    (Finset.univ.filter (fun x : ZMod p × ZMod p => x.1 ^ 2 + x.2 ^ 2 = c)).card = p + 1 := by
  have hsol : ∃ a₀ b₀ : ZMod p, a₀ ^ 2 + b₀ ^ 2 = c := by
    let S1 := Finset.univ.image (fun a : ZMod p => a ^ 2)
    let S2 := Finset.univ.image (fun b : ZMod p => c - b ^ 2)
    have hcard_sq : 2 * S1.card ≥ p + 1 := by
      have hsub : Finset.univ.filter (fun a : ZMod p => a ≠ 0) ⊆
          (S1.erase 0).biUnion (fun s => Finset.univ.filter (fun a : ZMod p => a ^ 2 = s)) := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        refine Finset.mem_biUnion.mpr ⟨a ^ 2, ?_, by simp⟩
        exact Finset.mem_erase.mpr ⟨pow_ne_zero 2 ha, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
      have hle := Finset.card_le_card hsub
      have hle2 : ((S1.erase 0).biUnion (fun s => Finset.univ.filter (fun a : ZMod p => a ^ 2 = s))).card ≤
          (S1.erase 0).card * 2 := by
        calc _ ≤ ∑ s ∈ S1.erase 0, (Finset.univ.filter (fun a : ZMod p => a ^ 2 = s)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _s ∈ S1.erase 0, 2 := by
              refine Finset.sum_le_sum fun s _ => ?_
              by_cases hex : ∃ a : ZMod p, a ^ 2 = s
              · rcases hex with ⟨a, rfl⟩
                have hsub2 : Finset.univ.filter (fun x : ZMod p => x ^ 2 = a ^ 2) ⊆ {a, -a} := by
                  intro x hx
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                  simpa using sq_eq_sq_iff_eq_or_eq_neg.mp hx
                exact (Finset.card_le_card hsub2).trans Finset.card_le_two
              · push Not at hex
                have : Finset.univ.filter (fun x : ZMod p => x ^ 2 = s) = ∅ := by
                  ext x; simp [hex x]
                rw [this]; simp
          _ = (S1.erase 0).card * 2 := by simp
      have h0mem : (0 : ZMod p) ∈ S1 := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
      have hfilter : (Finset.univ.filter (fun a : ZMod p => a ≠ 0)).card = p - 1 := by
        have : Finset.univ.filter (fun a : ZMod p => a ≠ 0) = Finset.univ.erase (0 : ZMod p) := by
          ext a; simp [eq_comm]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      have herase : (S1.erase 0).card = S1.card - 1 := Finset.card_erase_of_mem h0mem
      have h1le : 1 ≤ S1.card := Finset.card_pos.mpr ⟨0, h0mem⟩
      omega
    have hS2 : S2.card = S1.card := by
      have : S2 = S1.image (fun x => c - x) := by ext y; simp [S1, S2]
      rw [this, Finset.card_image_of_injective _ (fun x₁ x₂ h => sub_right_injective h)]
    have hnotdisj : ¬ Disjoint S1 S2 := by
      intro hdisj
      have hu := Finset.card_union_of_disjoint hdisj
      have hle : (S1 ∪ S2).card ≤ p := by
        calc (S1 ∪ S2).card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
          _ = p := ZMod.card p
      omega
    rw [Finset.not_disjoint_iff] at hnotdisj
    rcases hnotdisj with ⟨y, hy1, hy2⟩
    rcases Finset.mem_image.mp hy1 with ⟨a₀, _, rfl⟩
    rcases Finset.mem_image.mp hy2 with ⟨b₀, _, hb₀⟩
    exact ⟨a₀, b₀, by linear_combination -hb₀⟩
  rcases hsol with ⟨a₀, b₀, h₀⟩
  let Circ := Finset.univ.filter (fun x : ZMod p × ZMod p => x.1 ^ 2 + x.2 ^ 2 = c)
  have h2 := two_ne_zero_zmod hp4
  have hdenom : ∀ t : ZMod p, 1 + t ^ 2 ≠ 0 := by
    intro t ht; exact neg_one_not_sq hp4 ⟨t, by linear_combination ht⟩
  let ucirc : Option (ZMod p) → ZMod p × ZMod p
    | none => (-1, 0)
    | some t => ((1 - t ^ 2) * (1 + t ^ 2)⁻¹, (2 * t) * (1 + t ^ 2)⁻¹)
  let g : Option (ZMod p) → ZMod p × ZMod p := fun o =>
    let uv := ucirc o
    (uv.1 * a₀ - uv.2 * b₀, uv.2 * a₀ + uv.1 * b₀)
  have hucirc_norm : ∀ o, (ucirc o).1 ^ 2 + (ucirc o).2 ^ 2 = 1 := by
    rintro (_ | t)
    · simp [ucirc]
    · simp only [ucirc]; have hd := hdenom t; field_simp [hd]; ring
  have hg_mem : ∀ o, g o ∈ Circ := by
    intro o
    simp only [Circ, Finset.mem_filter, Finset.mem_univ, true_and, g]
    have hid : ((ucirc o).1 * a₀ - (ucirc o).2 * b₀) ^ 2 +
        ((ucirc o).2 * a₀ + (ucirc o).1 * b₀) ^ 2 =
        ((ucirc o).1 ^ 2 + (ucirc o).2 ^ 2) * (a₀ ^ 2 + b₀ ^ 2) := by ring
    rw [hid, hucirc_norm o, one_mul, h₀]
  have hucirc_inj : Function.Injective ucirc := by
    rintro (_ | t₁) (_ | t₂) h
    · rfl
    · exfalso; simp only [ucirc, Prod.mk.injEq] at h
      have hd := hdenom t₂
      have h1 : 1 - t₂ ^ 2 = -(1 + t₂ ^ 2) := by
        have := congrArg (· * (1 + t₂ ^ 2)) h.1.symm
        simpa [mul_assoc, inv_mul_cancel₀ hd] using this
      exact h2 (by linear_combination h1)
    · exfalso; simp only [ucirc, Prod.mk.injEq] at h
      have hd := hdenom t₁
      have h1 : 1 - t₁ ^ 2 = -(1 + t₁ ^ 2) := by
        have := congrArg (· * (1 + t₁ ^ 2)) h.1
        simpa [mul_assoc, inv_mul_cancel₀ hd] using this
      exact h2 (by linear_combination h1)
    · simp only [ucirc, Prod.mk.injEq] at h
      have hd1 := hdenom t₁; have hd2 := hdenom t₂
      have hu1 : (1 - t₁ ^ 2) * (1 + t₁ ^ 2)⁻¹ + 1 = 2 * (1 + t₁ ^ 2)⁻¹ := by
        field_simp [hd1]; ring
      have hu2 : (1 - t₂ ^ 2) * (1 + t₂ ^ 2)⁻¹ + 1 = 2 * (1 + t₂ ^ 2)⁻¹ := by
        field_simp [hd2]; ring
      have hinv : (1 + t₁ ^ 2)⁻¹ = (1 + t₂ ^ 2)⁻¹ :=
        mul_left_cancel₀ h2 (by rw [← hu1, ← hu2, h.1])
      have h2t : 2 * t₁ = 2 * t₂ := by
        have h' := h.2; rw [hinv] at h'; exact mul_right_cancel₀ (inv_ne_zero hd2) h'
      exact congrArg some (mul_left_cancel₀ h2 h2t)
  have hg_inj : Function.Injective g := by
    intro o₁ o₂ h
    simp only [g, Prod.mk.injEq] at h
    have hu : (ucirc o₁).1 = (ucirc o₂).1 := by
      have hcomb : ((ucirc o₁).1 - (ucirc o₂).1) * (a₀ ^ 2 + b₀ ^ 2) = 0 := by
        linear_combination a₀ * h.1 + b₀ * h.2
      rw [h₀] at hcomb
      exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_right hc)
    have hv : (ucirc o₁).2 = (ucirc o₂).2 := by
      have hcomb : ((ucirc o₁).2 - (ucirc o₂).2) * (a₀ ^ 2 + b₀ ^ 2) = 0 := by
        linear_combination -b₀ * h.1 + a₀ * h.2
      rw [h₀] at hcomb
      exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_right hc)
    exact hucirc_inj (Prod.ext hu hv)
  have hg_surj : ∀ x ∈ Circ, ∃ o, g o = x := by
    intro ⟨a, b⟩ hx
    simp only [Circ, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    let u := (a * a₀ + b * b₀) * c⁻¹
    let v := (b * a₀ - a * b₀) * c⁻¹
    have huv : u ^ 2 + v ^ 2 = 1 := by
      simp only [u, v]
      field_simp [hc]
      linear_combination (a ^ 2 + b ^ 2) * h₀ + c * hx
    have hrec : (u * a₀ - v * b₀, v * a₀ + u * b₀) = (a, b) := by
      ext <;> simp only [u, v] <;> field_simp [hc]
      · linear_combination a * h₀
      · linear_combination b * h₀
    by_cases hu1 : u + 1 = 0
    · have hu_eq : u = -1 := eq_neg_of_add_eq_zero_left hu1
      have hv_eq : v = 0 := by
        rw [hu_eq] at huv
        exact sq_eq_zero_iff.mp (by linear_combination huv)
      refine ⟨none, ?_⟩
      simp only [g, ucirc, ← hu_eq, ← hv_eq, hrec]
    · let t := v * (u + 1)⁻¹
      have h1t : 1 + t ^ 2 = 2 * (u + 1)⁻¹ := by
        simp only [t]; field_simp [hu1]; linear_combination huv
      have hu_eq : (1 - t ^ 2) * (1 + t ^ 2)⁻¹ = u := by
        rw [h1t]; simp only [t]; field_simp [hu1, h2]; linear_combination -huv
      have hv_eq : 2 * t * (1 + t ^ 2)⁻¹ = v := by
        rw [h1t]; simp only [t]; field_simp [hu1, h2]
      refine ⟨some t, ?_⟩
      simp only [g, ucirc, hu_eq, hv_eq, hrec]
  have hcard : Circ.card = Fintype.card (Option (ZMod p)) := by
    symm
    refine Finset.card_bij (fun o _ => g o) (fun o _ => hg_mem o) (fun o₁ _ o₂ _ h => hg_inj h)
      (fun x hx => let ⟨o, ho⟩ := hg_surj x hx; ⟨o, Finset.mem_univ o, ho⟩)
  rw [hcard, Fintype.card_option, ZMod.card]

/-- SRG `λ`: any two adjacent vertices in `VO_4^-(p)` have `p - 2` common neighbors. -/
theorem srg_lambda [Fact p.Prime] (hp4 : p % 4 = 3) {u v : F4 p} (huv : voAdj u v) :
    (Finset.univ.filter (fun w : F4 p => voAdj u w ∧ voAdj v w)).card = p - 2 := by
  have h2 := two_ne_zero_zmod hp4
  let d := v - u
  have hd0 : d ≠ 0 := sub_ne_zero.mpr huv.1.symm
  have hQd : Q d = 0 := by rw [← Q_neg, neg_sub]; exact huv.2
  let S := Finset.univ.filter (fun w : F4 p => voAdj u w ∧ voAdj v w)
  let T := ((Finset.univ : Finset (ZMod p)).erase 0).erase 1
  have hcard : S.card = T.card := by
    symm
    refine Finset.card_bij (fun t _ => u + t • d) ?_ ?_ ?_
    · intro t ht
      have ht1 : t ≠ 1 := (Finset.mem_erase.mp ht).1
      have ht0 : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · intro h; apply ht0
        have : t • d = 0 := by linear_combination -h
        exact (smul_eq_zero.mp this).resolve_right hd0
      · have : u - (u + t • d) = (-t) • d := by rw [neg_smul]; abel
        rw [this, Q_smul, hQd, mul_zero]
      · intro h; apply ht1
        have : (1 - t) • d = 0 := by
          rw [sub_smul, one_smul]; simp only [d]; linear_combination h
        exact (sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hd0)).symm
      · have : v - (u + t • d) = (1 - t) • d := by
          rw [sub_smul, one_smul]; simp only [d]; abel
        rw [this, Q_smul, hQd, mul_zero]
    · intro t₁ _ t₂ _ h
      have : (t₁ - t₂) • d = 0 := by rw [sub_smul, sub_eq_zero]; exact add_left_cancel h
      exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hd0)
    · intro w hw
      have hw' : voAdj u w ∧ voAdj v w := (Finset.mem_filter.mp hw).2
      set x := w - u
      have hQx : Q x = 0 := by rw [← Q_neg, neg_sub]; exact hw'.1.2
      have hQxd : Q (x - d) = 0 := by
        have : x - d = w - v := by simp only [x, d]; abel
        rw [this, ← Q_neg, neg_sub]; exact hw'.2.2
      have hB : B d x = 0 := by
        rw [Q_sub, hQx, hQd] at hQxd
        have : 2 * B x d = 0 := by linear_combination -hQxd
        rw [B_symm]
        exact (mul_eq_zero.mp this).resolve_left h2
      obtain ⟨t, ht⟩ := witt_index_one hp4 hQd hQx hB hd0
      refine ⟨t, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ t⟩⟩, ?_⟩
      · rintro rfl; simp only [one_smul] at ht
        exact hw'.2.1 (by simp only [x, d] at ht; linear_combination -ht)
      · rintro rfl; simp only [zero_smul] at ht
        exact hw'.1.1 (by simp only [x] at ht; linear_combination -ht)
      · simp only [x] at ht; linear_combination -ht
  rw [hcard]
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ 1⟩),
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  omega

/-- SRG `μ`: any two distinct non-adjacent vertices in `VO_4^-(p)` have `p(p - 1)` common
neighbors. -/
theorem srg_mu [Fact p.Prime] (hp4 : p % 4 = 3) {u v : F4 p} (hne : u ≠ v) (hnadj : ¬ voAdj u v) :
    (Finset.univ.filter (fun w : F4 p => voAdj u w ∧ voAdj v w)).card = p * (p - 1) := by
  have h2 := two_ne_zero_zmod hp4
  let d := v - u
  have hQd : Q d ≠ 0 := by
    intro hQ; apply hnadj; refine ⟨hne, ?_⟩; rw [← Q_neg, neg_sub]; exact hQ
  let S := Finset.univ.filter (fun w : F4 p => voAdj u w ∧ voAdj v w)
  let X := Finset.univ.filter (fun x : F4 p => Q x = 0 ∧ 2 * B x d = Q d)
  have hSX : S.card = X.card := by
    refine Finset.card_bij (fun w _ => w - u) ?_ ?_ ?_
    · intro w hw
      have hw' : voAdj u w ∧ voAdj v w := (Finset.mem_filter.mp hw).2
      have hQx : Q (w - u) = 0 := by rw [← Q_neg, neg_sub]; exact hw'.1.2
      have hQxd : Q ((w - u) - d) = 0 := by
        have : (w - u) - d = w - v := by simp only [d]; abel
        rw [this, ← Q_neg, neg_sub]; exact hw'.2.2
      rw [Q_sub, hQx] at hQxd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQx, by linear_combination -hQxd⟩
    · intro w₁ _ w₂ _ h; exact sub_left_injective h
    · intro x hx
      have hx' : Q x = 0 ∧ 2 * B x d = Q d := (Finset.mem_filter.mp hx).2
      refine ⟨u + x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by abel⟩
      have hx0 : x ≠ 0 := by
        rintro rfl; simp only [B, Pi.zero_apply, zero_mul, add_zero, sub_zero, mul_zero] at hx'
        exact hQd hx'.2.symm
      have hxd : x ≠ d := by
        rintro rfl; exact hQd hx'.1
      refine ⟨⟨fun h => hx0 (by linear_combination -h), ?_⟩,
        ⟨fun h => hxd (by simp only [d]; linear_combination -h), ?_⟩⟩
      · have : u - (u + x) = -x := by abel
        rw [this, Q_neg]; exact hx'.1
      · have : v - (u + x) = d - x := by simp only [d]; abel
        rw [this, Q_sub, hx'.1, B_symm]; linear_combination -hx'.2
  rw [hSX]
  let r : Option (ZMod p × ZMod p) → F4 p
    | none => ![1, 0, 0, 1]
    | some (a, b) => ![a ^ 2 + b ^ 2 - 1, 2 * a, 2 * b, a ^ 2 + b ^ 2 + 1]
  let Good := Finset.univ.filter (fun o : Option (ZMod p × ZMod p) => B (r o) d ≠ 0)
  have hXGood : X.card = Good.card := by
    symm
    refine Finset.card_bij (fun o _ => (Q d * (2 * B (r o) d)⁻¹) • r o) ?_ ?_ ?_
    · intro o ho
      have ho' : B (r o) d ≠ 0 := (Finset.mem_filter.mp ho).2
      have hQr : Q (r o) = 0 := by
        rcases o with _ | ⟨a, b⟩ <;>
          simp only [r, Q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Q_smul, hQr, mul_zero], ?_⟩
      rw [B_smul_left]
      have h2B : 2 * B (r o) d ≠ 0 := mul_ne_zero h2 ho'
      field_simp [h2B]
    · intro o₁ ho₁ o₂ ho₂ h
      have ho₁' : B (r o₁) d ≠ 0 := (Finset.mem_filter.mp ho₁).2
      have ho₂' : B (r o₂) d ≠ 0 := (Finset.mem_filter.mp ho₂).2
      set t₁ := Q d * (2 * B (r o₁) d)⁻¹
      set t₂ := Q d * (2 * B (r o₂) d)⁻¹
      have ht₁ : t₁ ≠ 0 := mul_ne_zero hQd (inv_ne_zero (mul_ne_zero h2 ho₁'))
      have ht₂ : t₂ ≠ 0 := mul_ne_zero hQd (inv_ne_zero (mul_ne_zero h2 ho₂'))
      rcases o₁ with _ | ⟨a₁, b₁⟩ <;> rcases o₂ with _ | ⟨a₂, b₂⟩
      · rfl
      · exfalso
        have h0 := congrFun h 0; have h3 := congrFun h 3
        simp only [r, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val] at h0 h3
        have : t₂ * 2 = 0 := by linear_combination h0 - h3
        exact (mul_eq_zero.mp this).elim ht₂ h2
      · exfalso
        have h0 := congrFun h 0; have h3 := congrFun h 3
        simp only [r, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val] at h0 h3
        have : t₁ * 2 = 0 := by linear_combination h3 - h0
        exact (mul_eq_zero.mp this).elim ht₁ h2
      · have h0 := congrFun h 0; have h3 := congrFun h 3
        simp only [r, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val] at h0 h3
        have ht : t₁ = t₂ := mul_right_cancel₀ h2 (by linear_combination h3 - h0)
        have h1 := congrFun h 1; have h2' := congrFun h 2
        simp only [r, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val, ht] at h1 h2'
        have ha : a₁ = a₂ := mul_left_cancel₀ h2 (mul_left_cancel₀ ht₂ h1)
        have hb : b₁ = b₂ := mul_left_cancel₀ h2 (mul_left_cancel₀ ht₂ h2')
        rw [ha, hb]
    · intro x hx
      have hx' : Q x = 0 ∧ 2 * B x d = Q d := (Finset.mem_filter.mp hx).2
      have hx0 : x ≠ 0 := by
        rintro rfl; simp only [B, Pi.zero_apply, zero_mul, add_zero, sub_zero, mul_zero] at hx'
        exact hQd hx'.2.symm
      by_cases h30 : x 3 - x 0 = 0
      · have hx30 : x 3 = x 0 := sub_eq_zero.mp h30
        have h12 : x 1 ^ 2 + x 2 ^ 2 = 0 := by
          have := hx'.1; simp only [Q, hx30] at this; linear_combination this
        have ⟨hx1, hx2⟩ := (sq_add_sq_eq_zero_iff hp4 (x 1) (x 2)).mp h12
        have hx_eq : x = x 0 • r none := by
          ext i; fin_cases i
          · change x 0 = x 0 * 1; ring
          · change x 1 = x 0 * 0; simp [hx1]
          · change x 2 = x 0 * 0; simp [hx2]
          · change x 3 = x 0 * 1; simp [hx30]
        have hBne : B (r none) d ≠ 0 := by
          intro hB; rw [hx_eq, B_smul_left, hB, mul_zero, mul_zero] at hx'
          exact hQd hx'.2.symm
        refine ⟨none, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBne⟩, ?_⟩
        have ht : Q d * (2 * B (r none) d)⁻¹ = x 0 := by
          rw [hx_eq, B_smul_left] at hx'
          have h2B := mul_ne_zero h2 hBne
          rw [← hx'.2]; field_simp [h2B]
        rw [ht, ← hx_eq]
      · set s := x 3 - x 0
        have hs : s ≠ 0 := h30
        let a := x 1 * s⁻¹
        let b := x 2 * s⁻¹
        have hab : a ^ 2 + b ^ 2 = (x 3 + x 0) * s⁻¹ := by
          have hQ' : x 1 ^ 2 + x 2 ^ 2 = (x 3 + x 0) * s := by
            have := hx'.1; simp only [Q] at this; linear_combination this
          calc a ^ 2 + b ^ 2 = (x 1 ^ 2 + x 2 ^ 2) * (s⁻¹) ^ 2 := by simp [a, b]; ring
            _ = ((x 3 + x 0) * s) * (s⁻¹) ^ 2 := by rw [hQ']
            _ = (x 3 + x 0) * s⁻¹ := by field_simp [hs]
        have hx_eq : x = (s * (2 : ZMod p)⁻¹) • r (some (a, b)) := by
          ext i; fin_cases i
          · change x 0 = (s * (2 : ZMod p)⁻¹) * (a ^ 2 + b ^ 2 - 1)
            rw [hab]; field_simp [hs, h2]; simp only [s]; ring
          · change x 1 = (s * (2 : ZMod p)⁻¹) * (2 * a)
            simp only [a]; field_simp [hs, h2]
          · change x 2 = (s * (2 : ZMod p)⁻¹) * (2 * b)
            simp only [b]; field_simp [hs, h2]
          · change x 3 = (s * (2 : ZMod p)⁻¹) * (a ^ 2 + b ^ 2 + 1)
            rw [hab]; field_simp [hs, h2]; simp only [s]; ring
        have hBne : B (r (some (a, b))) d ≠ 0 := by
          intro hB; rw [hx_eq, B_smul_left, hB, mul_zero, mul_zero] at hx'
          exact hQd hx'.2.symm
        refine ⟨some (a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBne⟩, ?_⟩
        have ht : Q d * (2 * B (r (some (a, b))) d)⁻¹ = s * (2 : ZMod p)⁻¹ := by
          rw [hx_eq, B_smul_left] at hx'
          have h2B := mul_ne_zero h2 hBne
          rw [← hx'.2]; field_simp [h2B]
        rw [ht, ← hx_eq]
  rw [hXGood]
  let Bad := Finset.univ.filter (fun o : Option (ZMod p × ZMod p) => B (r o) d = 0)
  have hcomp : Good.card + Bad.card = p ^ 2 + 1 := by
    have hdisj : Disjoint Good Bad := by
      rw [Finset.disjoint_left]
      intro o ho1 ho2
      exact (Finset.mem_filter.mp ho1).2 (Finset.mem_filter.mp ho2).2
    have hunion : Good ∪ Bad = Finset.univ := by
      ext o; simp only [Good, Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (iff_true _).mpr (em (B (r o) d = 0)).symm
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_option, Fintype.card_prod, ZMod.card] at hsum
    have hsq : p * p + 1 = p ^ 2 + 1 := by ring
    omega
  have hBad : Bad.card = p + 1 := by
    by_cases hd03 : d 0 - d 3 = 0
    · have hd3 : d 3 = d 0 := (sub_eq_zero.mp hd03).symm
      have hd12 : d 1 ^ 2 + d 2 ^ 2 ≠ 0 := by
        intro h; apply hQd; simp only [Q, hd3]; linear_combination h
      have hnone : none ∈ Bad := by simp [Bad, r, B, hd3]
      let Line := Finset.univ.filter (fun x : ZMod p × ZMod p => 2 * x.1 * d 1 + 2 * x.2 * d 2 = 2 * d 0)
      have hBad_eq : Bad.card = Line.card + 1 := by
        have h1 : Bad = insert none (Line.image some) := by
          ext o; rcases o with _ | ⟨a, b⟩
          · simp [hnone]
          · simp only [Bad, Line, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_image, Option.some.injEq, Prod.exists, exists_eq_right, false_or, r, B,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hd3,
              reduceCtorEq]
            constructor <;> intro h <;> linear_combination h
        rw [h1, Finset.card_insert_of_notMem (by simp),
          Finset.card_image_of_injective _ (Option.some_injective _)]
      have hLine : Line.card = p := by
        by_cases hd1 : d 1 ≠ 0
        · have hbij : Line.card = (Finset.univ : Finset (ZMod p)).card := by
            symm
            refine Finset.card_bij (fun b _ => ((2 * d 0 - 2 * b * d 2) * (2 * d 1)⁻¹, b)) ?_ ?_ ?_
            · intro b _
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have h2d1 := mul_ne_zero h2 hd1
              field_simp [h2d1]; ring
            · intro b₁ _ b₂ _ h; exact (Prod.mk.inj h).2
            · intro ⟨a, b⟩ hab
              have hab' : 2 * a * d 1 + 2 * b * d 2 = 2 * d 0 := (Finset.mem_filter.mp hab).2
              refine ⟨b, Finset.mem_univ b, Prod.ext ?_ rfl⟩
              have h2d1 := mul_ne_zero h2 hd1
              field_simp [h2d1]
              exact mul_left_cancel₀ h2 (by linear_combination -hab')
          rw [hbij, Finset.card_univ, ZMod.card]
        · push Not at hd1
          have hd2 : d 2 ≠ 0 := by intro h2'; apply hd12; rw [hd1, h2']; simp
          have hbij : Line.card = (Finset.univ : Finset (ZMod p)).card := by
            symm
            refine Finset.card_bij (fun a _ => (a, (2 * d 0 - 2 * a * d 1) * (2 * d 2)⁻¹)) ?_ ?_ ?_
            · intro a _
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have h2d2 := mul_ne_zero h2 hd2
              field_simp [h2d2]; ring
            · intro a₁ _ a₂ _ h; exact (Prod.mk.inj h).1
            · intro ⟨a, b⟩ hab
              have hab' : 2 * a * d 1 + 2 * b * d 2 = 2 * d 0 := (Finset.mem_filter.mp hab).2
              refine ⟨a, Finset.mem_univ a, Prod.ext rfl ?_⟩
              have h2d2 := mul_ne_zero h2 hd2
              field_simp [h2d2]
              exact mul_left_cancel₀ h2 (by linear_combination -hab')
          rw [hbij, Finset.card_univ, ZMod.card]
      omega
    · set k := d 0 - d 3
      have hk : k ≠ 0 := hd03
      let Circ := Finset.univ.filter (fun x : ZMod p × ZMod p => x.1 ^ 2 + x.2 ^ 2 = Q d)
      have hbij : Bad.card = Circ.card := by
        refine Finset.card_bij
          (fun o _ => match o with
            | none => (0, 0)
            | some (a, b) => (k * a + d 1, k * b + d 2)) ?_ ?_ ?_
        · intro o ho
          have ho' : B (r o) d = 0 := (Finset.mem_filter.mp ho).2
          rcases o with _ | ⟨a, b⟩
          · exfalso; simp only [r, B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ho'
            exact hk (by linear_combination ho')
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simp only [r, B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ho'
            simp only [k, Q]
            linear_combination k * ho'
        · intro o₁ ho₁ o₂ ho₂ h
          have ho₁' : B (r o₁) d = 0 := (Finset.mem_filter.mp ho₁).2
          have ho₂' : B (r o₂) d = 0 := (Finset.mem_filter.mp ho₂).2
          rcases o₁ with _ | ⟨a₁, b₁⟩
          · exfalso; simp only [r, B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ho₁'
            exact hk (by linear_combination ho₁')
          · rcases o₂ with _ | ⟨a₂, b₂⟩
            · exfalso; simp only [r, B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ho₂'
              exact hk (by linear_combination ho₂')
            · simp only [Prod.mk.injEq] at h
              have ha : a₁ = a₂ := mul_left_cancel₀ hk (add_right_cancel h.1)
              have hb : b₁ = b₂ := mul_left_cancel₀ hk (add_right_cancel h.2)
              rw [ha, hb]
        · intro ⟨X, Y⟩ hXY
          have hXY' : X ^ 2 + Y ^ 2 = Q d := (Finset.mem_filter.mp hXY).2
          refine ⟨some ((X - d 1) * k⁻¹, (Y - d 2) * k⁻¹),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simp only [r, B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            have hmul : k * ((((X - d 1) * k⁻¹) ^ 2 + ((Y - d 2) * k⁻¹) ^ 2 - 1) * d 0 +
                2 * ((X - d 1) * k⁻¹) * d 1 + 2 * ((Y - d 2) * k⁻¹) * d 2 -
                (((X - d 1) * k⁻¹) ^ 2 + ((Y - d 2) * k⁻¹) ^ 2 + 1) * d 3) = 0 := by
              field_simp [hk]; simp only [k, Q] at hXY' ⊢; linear_combination (d 0 - d 3) * hXY'
            exact (mul_eq_zero.mp hmul).resolve_left hk
          · ext <;> simp only [mul_comm k, mul_assoc, inv_mul_cancel₀ hk, mul_one, sub_add_cancel]
      rw [hbij, card_sq_add_sq_eq hp4 hQd]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hle : p + 1 ≤ p ^ 2 + 1 := by nlinarith
  have : p ^ 2 + 1 - (p + 1) = p * (p - 1) := by zify [hp1, hle]; ring
  omega

end VO4Graph

section TightFrame

variable {p : ℕ}

/-- Frame dimension `m = (p - 1)(p^2 + 1)`. -/
def vo_m (p : ℕ) : ℕ := (p - 1) * (p ^ 2 + 1)

/-- Large off-diagonal inner product magnitude `μ = (p^2 - p + 1) / m`. -/
noncomputable def vo_mu (p : ℕ) : ℝ := ((p : ℝ) ^ 2 - p + 1) / (((p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1))

/-- Small off-diagonal inner product magnitude `ν = 1 / (p^2 + 1)`. -/
noncomputable def vo_nu (p : ℕ) : ℝ := 1 / ((p : ℝ) ^ 2 + 1)

lemma vo_m_pos [Fact p.Prime] (hp4 : p % 4 = 3) : 0 < vo_m p := by
  have hp3 := p_ge_three_of_mod_four hp4
  simp only [vo_m]; exact Nat.mul_pos (by omega) (by positivity)

/-- Adjacency matrix `A` of `VO_4^-(p)` over `ℝ`. -/
def voAdjMat (p : ℕ) : Matrix (F4 p) (F4 p) ℝ :=
  Matrix.of fun u v => if voAdj u v then 1 else 0

/-- Complement adjacency matrix `Ā = J - I - A` of `VO_4^-(p)` over `ℝ`. -/
def voCompMat (p : ℕ) : Matrix (F4 p) (F4 p) ℝ :=
  Matrix.of fun u v => if u ≠ v ∧ ¬ voAdj u v then 1 else 0

/-- All-ones matrix `J` on `F_p^4`. -/
def voAllOnes (p : ℕ) : Matrix (F4 p) (F4 p) ℝ :=
  Matrix.of fun _ _ => 1

/-- Two-distance tight frame Gram matrix `G = I - μ A + ν Ā`. -/
noncomputable def voGramMat (p : ℕ) : Matrix (F4 p) (F4 p) ℝ :=
  (1 : Matrix (F4 p) (F4 p) ℝ) - vo_mu p • voAdjMat p + vo_nu p • voCompMat p

lemma voAdjMat_isHermitian : (voAdjMat p).IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, star_trivial, voAdjMat, Matrix.of_apply]
  by_cases h : voAdj v u
  · simp [h, voAdj_symm h]
  · have h' : ¬ voAdj u v := fun h2 => h (voAdj_symm h2)
    simp [h, h']

lemma voCompMat_isHermitian : (voCompMat p).IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, star_trivial, voCompMat, Matrix.of_apply]
  by_cases h : v ≠ u ∧ ¬ voAdj v u
  · have h' : u ≠ v ∧ ¬ voAdj u v := ⟨h.1.symm, fun h2 => h.2 (voAdj_symm h2)⟩
    simp [h, h']
  · have h' : ¬ (u ≠ v ∧ ¬ voAdj u v) := fun h2 => h ⟨h2.1.symm, fun h3 => h2.2 (voAdj_symm h3)⟩
    simp [h, h']

lemma voGramMat_isHermitian : (voGramMat p).IsHermitian := by
  unfold voGramMat
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, Matrix.conjTranspose_smul, star_trivial]
  rw [voAdjMat_isHermitian.eq, voCompMat_isHermitian.eq]

lemma voCompMat_eq :
    voCompMat p = voAllOnes p - (1 : Matrix (F4 p) (F4 p) ℝ) - voAdjMat p := by
  ext u v
  simp only [voCompMat, voAllOnes, voAdjMat, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv; simp [voAdj_irrefl]
  · by_cases hadj : voAdj u v <;> simp [huv, hadj]

/-- Strongly regular matrix equation `A^2 = k I + λ A + μ Ā`. -/
theorem voAdjMat_sq [Fact p.Prime] (hp4 : p % 4 = 3) :
    voAdjMat p * voAdjMat p =
      (((p - 1) * (p ^ 2 + 1) : ℕ) : ℝ) • (1 : Matrix (F4 p) (F4 p) ℝ) +
      ((p - 2 : ℕ) : ℝ) • voAdjMat p +
      ((p * (p - 1) : ℕ) : ℝ) • voCompMat p := by
  ext u v
  simp only [Matrix.mul_apply, voAdjMat, voCompMat, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  have hsum : (∑ w : F4 p, (if voAdj u w then (1 : ℝ) else 0) * (if voAdj w v then 1 else 0)) =
      ((Finset.univ.filter (fun w : F4 p => voAdj u w ∧ voAdj v w)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h1 : voAdj u w <;> by_cases h2 : voAdj v w
    · simp [h1, h2, voAdj_symm h2]
    · have h2' : ¬ voAdj w v := fun h => h2 (voAdj_symm h)
      simp [h1, h2, h2']
    · simp [h1, h2]
    · simp [h1, h2]
  rw [hsum]
  by_cases huv : u = v
  · subst huv
    have hfilt : Finset.univ.filter (fun w : F4 p => voAdj u w ∧ voAdj u w) =
        Finset.univ.filter (fun w : F4 p => voAdj u w) := by ext w; simp
    rw [hfilt, srg_degree hp4 u]
    simp [voAdj_irrefl]
  · by_cases hadj : voAdj u v
    · rw [srg_lambda hp4 hadj]; simp [huv, hadj]
    · rw [srg_mu hp4 huv hadj]; simp [huv, hadj]

lemma voAdjMat_mul_allOnes [Fact p.Prime] (hp4 : p % 4 = 3) :
    voAdjMat p * voAllOnes p = (((p - 1) * (p ^ 2 + 1) : ℕ) : ℝ) • voAllOnes p := by
  ext u v
  simp only [Matrix.mul_apply, voAdjMat, voAllOnes, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, mul_one]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, srg_degree hp4 u]

lemma voAllOnes_mul_voAdjMat [Fact p.Prime] (hp4 : p % 4 = 3) :
    voAllOnes p * voAdjMat p = (((p - 1) * (p ^ 2 + 1) : ℕ) : ℝ) • voAllOnes p := by
  ext u v
  simp only [Matrix.mul_apply, voAdjMat, voAllOnes, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, one_mul, mul_one]
  have h1 : (∑ w : F4 p, if voAdj w v then (1 : ℝ) else 0) =
      (∑ w : F4 p, if voAdj v w then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : voAdj v w
    · simp [h, voAdj_symm h]
    · have h' : ¬ voAdj w v := fun h2 => h (voAdj_symm h2)
      simp [h, h']
  rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, srg_degree hp4 v]

lemma voAllOnes_sq [Fact p.Prime] :
    voAllOnes p * voAllOnes p = ((p : ℝ) ^ 4) • voAllOnes p := by
  ext u v
  simp only [Matrix.mul_apply, voAllOnes, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_pi, ZMod.card, Finset.prod_const,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]

/-- Exact idempotent scaling identity `G^2 = (p^4 / m) G`. -/
theorem voGramMat_sq [Fact p.Prime] (hp4 : p % 4 = 3) :
    voGramMat p * voGramMat p = (((p : ℝ) ^ 4) / (vo_m p : ℝ)) • voGramMat p := by
  have hp3 : 3 ≤ p := p_ge_three_of_mod_four hp4
  have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp2 : (p : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  have hm_cast : (vo_m p : ℝ) = ((p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1) := by
    simp only [vo_m]; push_cast [Nat.cast_sub (by omega : 1 ≤ p)]; ring
  have hG : voGramMat p =
      (1 - vo_nu p) • (1 : Matrix (F4 p) (F4 p) ℝ) -
      (vo_mu p + vo_nu p) • voAdjMat p +
      vo_nu p • voAllOnes p := by
    rw [voGramMat, voCompMat_eq]
    ext u v; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hAsq : voAdjMat p * voAdjMat p =
      ((p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 2 + 2 * p - 1) • (1 : Matrix (F4 p) (F4 p) ℝ) +
      (-((p : ℝ) ^ 2) + 2 * p - 2) • voAdjMat p +
      ((p : ℝ) ^ 2 - p) • voAllOnes p := by
    rw [voAdjMat_sq hp4, voCompMat_eq]
    have hc1 : (((p - 1) * (p ^ 2 + 1) : ℕ) : ℝ) = ((p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ p)]; ring
    have hc2 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ p)]; norm_num
    have hc3 : ((p * (p - 1) : ℕ) : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ p)]; ring
    rw [hc1, hc2, hc3]
    ext u v; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hAJ : voAdjMat p * voAllOnes p = (((p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1)) • voAllOnes p := by
    rw [voAdjMat_mul_allOnes hp4]
    have hc : (((p - 1) * (p ^ 2 + 1) : ℕ) : ℝ) = ((p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ p)]; ring
    rw [hc]
  have hJA : voAllOnes p * voAdjMat p = (((p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1)) • voAllOnes p := by
    rw [voAllOnes_mul_voAdjMat hp4]
    have hc : (((p - 1) * (p ^ 2 + 1) : ℕ) : ℝ) = ((p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ p)]; ring
    rw [hc]
  rw [hG]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    hAsq, hAJ, hJA, voAllOnes_sq, smul_add, smul_sub, smul_smul]
  ext u v
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    vo_mu, vo_nu, hm_cast]
  field_simp [hp1, hp2]
  ring

/-- The two-distance tight frame Gram matrix `G = I - μ A + ν Ā` is positive semidefinite. -/
theorem voGramMat_posSemidef [Fact p.Prime] (hp4 : p % 4 = 3) :
    (voGramMat p).PosSemidef := by
  have hm_pos : (0 : ℝ) < (vo_m p : ℝ) := by exact_mod_cast vo_m_pos hp4
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hscale_pos : (0 : ℝ) < ((p : ℝ) ^ 4) / (vo_m p : ℝ) := by positivity
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨voGramMat_isHermitian, fun x => ?_⟩
  have hsq : voGramMat p = ((vo_m p : ℝ) / ((p : ℝ) ^ 4)) • (voGramMat p * voGramMat p) := by
    rw [voGramMat_sq hp4, smul_smul]
    have : ((vo_m p : ℝ) / ((p : ℝ) ^ 4)) * (((p : ℝ) ^ 4) / (vo_m p : ℝ)) = 1 := by
      field_simp [ne_of_gt hm_pos, ne_of_gt hp_pos]
    rw [this, one_smul]
  rw [hsq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hquad : star x ⬝ᵥ (voGramMat p * voGramMat p).mulVec x =
      (voGramMat p).mulVec x ⬝ᵥ (voGramMat p).mulVec x := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    simp only [star_trivial]
    have hT : (voGramMat p)ᵀ = voGramMat p := by
      have h := voGramMat_isHermitian (p := p)
      ext u v
      have := congrFun (congrFun h.eq u) v
      simpa [Matrix.conjTranspose_apply] using this
    rw [← Matrix.mulVec_transpose, hT]
  rw [hquad]
  have hnn : 0 ≤ (voGramMat p).mulVec x ⬝ᵥ (voGramMat p).mulVec x := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  exact mul_nonneg (by positivity) hnn

/-- Exact rank-`m` real two-distance tight frame factorization `G = Φᵀ Φ` for `Φ ∈ ℝ^{m × p^4}`. -/
theorem exists_vo_frame [Fact p.Prime] (hp4 : p % 4 = 3) :
    ∃ Φ : Matrix (Fin (vo_m p)) (F4 p) ℝ, Φᵀ * Φ = voGramMat p := by
  have hH := voGramMat_isHermitian (p := p)
  have hm_pos : (0 : ℝ) < (vo_m p : ℝ) := by exact_mod_cast vo_m_pos hp4
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let c : ℝ := ((p : ℝ) ^ 4) / (vo_m p : ℝ)
  have hc_pos : 0 < c := by positivity
  have heig : ∀ i : F4 p, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = c := by
    intro i
    let v := ⇑(hH.eigenvectorBasis i)
    have hv : (voGramMat p).mulVec v = (hH.eigenvalues i) • v := hH.mulVec_eigenvectorBasis i
    have hv2 : (voGramMat p * voGramMat p).mulVec v = (hH.eigenvalues i ^ 2) • v := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul, sq]
    have hv2' : (voGramMat p * voGramMat p).mulVec v = (c * hH.eigenvalues i) • v := by
      rw [voGramMat_sq hp4, Matrix.smul_mulVec, hv, smul_smul]
    have hdiff : (hH.eigenvalues i ^ 2 - c * hH.eigenvalues i) • v = 0 := by
      rw [sub_smul, sub_eq_zero, ← hv2, ← hv2']
    have hv0 : v ≠ 0 := by
      intro h0
      have hnorm := hH.eigenvectorBasis.orthonormal.1 i
      simp only [v] at h0
      have : (hH.eigenvectorBasis i : EuclideanSpace ℝ (F4 p)) = 0 := by
        ext j; exact congrFun h0 j
      rw [this, norm_zero] at hnorm
      norm_num at hnorm
    have hscal : hH.eigenvalues i * (hH.eigenvalues i - c) = 0 := by
      have := (smul_eq_zero.mp hdiff).resolve_right hv0
      linear_combination this
    rcases mul_eq_zero.mp hscal with h0 | hc0
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp hc0)
  let Pos := Finset.univ.filter (fun i : F4 p => hH.eigenvalues i = c)
  have htr_G : (voGramMat p).trace = (p : ℝ) ^ 4 := by
    simp only [Matrix.trace, Matrix.diag, voGramMat, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, voAdjMat, voCompMat, Matrix.of_apply,
      voAdj_irrefl, ne_eq, not_true_eq_false, false_and, ite_false, smul_eq_mul, mul_zero,
      sub_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_pi, ZMod.card,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
  have htr_eig : (voGramMat p).trace = ∑ i : F4 p, hH.eigenvalues i := hH.trace_eq_sum_eigenvalues
  have hsum_eig : (∑ i : F4 p, hH.eigenvalues i) = (Pos.card : ℝ) * c := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : F4 p => hH.eigenvalues i = c)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : F4 p => ¬ hH.eigenvalues i = c),
        hH.eigenvalues i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact (heig i).resolve_right hi
    rw [hzero, add_zero]
    have hconst : ∀ i ∈ Pos, hH.eigenvalues i = c := fun i hi => (Finset.mem_filter.mp hi).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hPos_card : Pos.card = vo_m p := by
    have h1 : (Pos.card : ℝ) * c = (p : ℝ) ^ 4 := by rw [← hsum_eig, ← htr_eig, htr_G]
    have h2 : (Pos.card : ℝ) = (vo_m p : ℝ) := by
      simp only [c] at h1
      field_simp [ne_of_gt hm_pos] at h1
      exact h1
    exact_mod_cast h2
  let e : Fin (vo_m p) ≃ Pos := (Fintype.equivFinOfCardEq (by simp [hPos_card])).symm
  let U : Matrix (F4 p) (F4 p) ℝ := (hH.eigenvectorUnitary : Matrix (F4 p) (F4 p) ℝ)
  let Φ : Matrix (Fin (vo_m p)) (F4 p) ℝ :=
    Matrix.of fun r j => Real.sqrt c * U j (e r).1
  refine ⟨Φ, ?_⟩
  have hspec := hH.spectral_theorem
  ext u v
  have hGuv := congrFun (congrFun hspec u) v
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, RCLike.ofReal_real_eq_id, Function.comp_apply,
    id_eq] at hGuv
  rw [hGuv]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Φ, Matrix.of_apply]
  have hsplit : (∑ i : F4 p, U u i * hH.eigenvalues i * U v i) =
      ∑ i ∈ Pos, c * U u i * U v i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : F4 p => hH.eigenvalues i = c)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : F4 p => ¬ hH.eigenvalues i = c),
        U u i * hH.eigenvalues i * U v i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [(heig i).resolve_right hi]; ring
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]; ring
  change (∑ j : Fin (vo_m p), Real.sqrt c * U u (e j).1 * (Real.sqrt c * U v (e j).1)) =
    ∑ x : F4 p, U u x * hH.eigenvalues x * U v x
  rw [hsplit]
  have hcoe : (∑ i ∈ Pos, c * U u i * U v i) = ∑ x : Pos, c * U u x.1 * U v x.1 :=
    (Finset.sum_coe_sort Pos (fun i => c * U u i * U v i)).symm
  rw [hcoe, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hsqc : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt (le_of_lt hc_pos)
  calc (Real.sqrt c * U u (e r).1) * (Real.sqrt c * U v (e r).1)
      = (Real.sqrt c * Real.sqrt c) * U u (e r).1 * U v (e r).1 := by ring
    _ = c * U u (e r).1 * U v (e r).1 := by rw [hsqc]

end TightFrame

end InfoTheory.PaperProofs.ExplicitRipMatricesBarriers

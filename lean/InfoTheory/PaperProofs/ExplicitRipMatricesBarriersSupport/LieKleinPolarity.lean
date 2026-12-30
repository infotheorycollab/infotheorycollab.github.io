import InfoTheory.PaperProofs.ExplicitRipMatricesBarriersSupport.VO4Graph

/-!
# Lie Quadric, Repaired Lie–Klein Correspondence, and Hermitian Null Polarity (Lemma 2)

This module formalizes Section II.B and Lemma 2 of `main.tex`:
- The 6-dimensional Lie bilinear form `L` on `F_p^6`, affine embedding `q_u`, and explicit
  transitivity of `O(F_p^6, L)` on isotropic vectors (Witt shift to `q_∞`).
- Exact Lie quadric counts (eq. (9)): `|Q_L(F_p)| = (p + 1)(p^3 + 1)` and
  `|q^⊥ ∩ Q_L(F_p)| = 1 + p(p^2 + 1)`.
- The quadratic extension `F_{p^2} = F_p[i]` (`p ≡ 3 (mod 4)`), Klein form `K`, isometric
  bijection `φ` (eq. (11)), Heisenberg surface `H^-` (eq. (13)), and lines `ℓ_u` (eq. (12))
  with exact coplanarity equivalence `ℓ_u, ℓ_v coplanar ↔ Q(u - v) = 0`.
- Lemma 2 (`hermitian_null_polarity`): injectivity, symmetry, and collinearity of the
  Hermitian null polarity `w ↦ Π_w^-`.
-/

namespace InfoTheory.PaperProofs.ExplicitRipMatricesBarriers

open scoped BigOperators

section LieQuadric

variable {p : ℕ}

/-- The 6-dimensional vector space `F_p^6`. -/
abbrev F6 (p : ℕ) := Fin 6 → ZMod p

/-- The Lie symmetric bilinear form `L(q, q') = 2(bb'+cc'+dd'-ff') - ae' - ea'` on `F_p^6`. -/
def L_form (q q' : F6 p) : ZMod p :=
  2 * (q 1 * q' 1 + q 2 * q' 2 + q 3 * q' 3 - q 5 * q' 5) - q 0 * q' 4 - q 4 * q' 0

lemma L_form_symm (q q' : F6 p) : L_form q q' = L_form q' q := by
  simp only [L_form]; ring

lemma L_form_add_left (q₁ q₂ q' : F6 p) : L_form (q₁ + q₂) q' = L_form q₁ q' + L_form q₂ q' := by
  simp only [L_form, Pi.add_apply]; ring

lemma L_form_add_right (q q₁' q₂' : F6 p) : L_form q (q₁' + q₂') = L_form q q₁' + L_form q q₂' := by
  simp only [L_form, Pi.add_apply]; ring

lemma L_form_smul_left (c : ZMod p) (q q' : F6 p) : L_form (c • q) q' = c * L_form q q' := by
  simp only [L_form, Pi.smul_apply, smul_eq_mul]; ring

lemma L_form_smul_right (c : ZMod p) (q q' : F6 p) : L_form q (c • q') = c * L_form q q' := by
  simp only [L_form, Pi.smul_apply, smul_eq_mul]; ring

/-- The point at infinity `q_∞ = (0, 0, 0, 0, 1, 0) ∈ Q_L(F_p)`. -/
def qInf : F6 p := ![0, 0, 0, 0, 1, 0]

lemma L_form_qInf_self : L_form (qInf (p := p)) qInf = 0 := by
  simp [L_form, qInf]

lemma L_form_qInf (q : F6 p) : L_form q qInf = -q 0 := by
  simp [L_form, qInf]

/-- Affine chart embedding `u = (x, y, z, r) ↦ (1, -x, -y, -z, Q(u), r) ∈ F_p^6`. -/
def qEmbed (u : F4 p) : F6 p :=
  ![1, -u 0, -u 1, -u 2, Q u, u 3]

lemma L_form_qEmbed (u v : F4 p) : L_form (qEmbed u) (qEmbed v) = -Q (u - v) := by
  simp only [L_form, qEmbed, Q, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

lemma L_form_qEmbed_self (u : F4 p) : L_form (qEmbed u) (qEmbed u) = 0 := by
  rw [L_form_qEmbed, sub_self, Q_zero, neg_zero]

lemma qEmbed_ne_zero [Fact p.Prime] (u : F4 p) : qEmbed u ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [qEmbed] at h0

/-- An `F_p`-linear automorphism of `F_p^6` preserving the Lie form `L`. -/
structure LieOrtho (p : ℕ) where
  toLinearEquiv : F6 p ≃ₗ[ZMod p] F6 p
  preserves : ∀ q q' : F6 p, L_form (toLinearEquiv q) (toLinearEquiv q') = L_form q q'

namespace LieOrtho

def refl : LieOrtho p where
  toLinearEquiv := LinearEquiv.refl (ZMod p) (F6 p)
  preserves _ _ := rfl

def comp (g₁ g₂ : LieOrtho p) : LieOrtho p where
  toLinearEquiv := g₂.toLinearEquiv.trans g₁.toLinearEquiv
  preserves q q' := by
    simp only [LinearEquiv.trans_apply]
    rw [g₁.preserves, g₂.preserves]

def symm (g : LieOrtho p) : LieOrtho p where
  toLinearEquiv := g.toLinearEquiv.symm
  preserves q q' := by
    have := g.preserves (g.toLinearEquiv.symm q) (g.toLinearEquiv.symm q')
    simpa using this.symm

/-- Swap `a ↔ e`: `(a, b, c, d, e, f) ↦ (e, b, c, d, a, f)` lies in `O(F_p^6, L)`. -/
def swapAE : LieOrtho p where
  toLinearEquiv :=
    { toFun := fun q => ![q 4, q 1, q 2, q 3, q 0, q 5]
      invFun := fun q => ![q 4, q 1, q 2, q 3, q 0, q 5]
      map_add' := fun q₁ q₂ => by ext i; fin_cases i <;> simp
      map_smul' := fun c q => by ext i; fin_cases i <;> simp
      left_inv := fun q => by ext i; fin_cases i <;> simp
      right_inv := fun q => by ext i; fin_cases i <;> simp }
  preserves q q' := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, L_form,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

/-- Affine translation `τ_u ∈ O(F_p^6, L)` mapping `q_v ↦ q_{v + u}`. -/
def trans (u : F4 p) : LieOrtho p where
  toLinearEquiv :=
    { toFun := fun q =>
        ![q 0,
          q 1 - u 0 * q 0,
          q 2 - u 1 * q 0,
          q 3 - u 2 * q 0,
          q 4 - 2 * (u 0 * q 1 + u 1 * q 2 + u 2 * q 3 + u 3 * q 5) + Q u * q 0,
          q 5 + u 3 * q 0]
      invFun := fun q =>
        ![q 0,
          q 1 + u 0 * q 0,
          q 2 + u 1 * q 0,
          q 3 + u 2 * q 0,
          q 4 + 2 * (u 0 * q 1 + u 1 * q 2 + u 2 * q 3 + u 3 * q 5) + Q u * q 0,
          q 5 - u 3 * q 0]
      map_add' := fun q₁ q₂ => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c q => by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun q => by
        ext i; fin_cases i <;> simp [Q] <;> ring
      right_inv := fun q => by
        ext i; fin_cases i <;> simp [Q] <;> ring }
  preserves q q' := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, L_form, Q,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

end LieOrtho

/-- Explicit Witt transitivity on `Q_L(F_p)`: for every nonzero isotropic `q_* ∈ F_p^6`,
there exist `g ∈ O(F_p^6, L)` and `c ≠ 0` such that `g(q_*) = c • q_∞`. -/
theorem exists_lieOrtho_to_qInf [Fact p.Prime] (hp4 : p % 4 = 3)
    {q : F6 p} (hq0 : q ≠ 0) (hiso : L_form q q = 0) :
    ∃ (g : LieOrtho p) (c : ZMod p), c ≠ 0 ∧ g.toLinearEquiv q = c • qInf := by
  have h2 := two_ne_zero_zmod hp4
  -- Helper when `q 0 ≠ 0`: translate to `(q 0, 0, 0, 0, 0, 0)` then swap `a ↔ e`.
  have hcase_a0 : ∀ (q' : F6 p), q' 0 ≠ 0 → L_form q' q' = 0 →
      ∃ (g : LieOrtho p) (c : ZMod p), c ≠ 0 ∧ g.toLinearEquiv q' = c • qInf := by
    intro q' ha hL
    let u : F4 p := ![-(q' 1 * (q' 0)⁻¹), -(q' 2 * (q' 0)⁻¹), -(q' 3 * (q' 0)⁻¹), q' 5 * (q' 0)⁻¹]
    let g := (LieOrtho.swapAE (p := p)).comp (LieOrtho.trans (-u))
    refine ⟨g, q' 0, ha, ?_⟩
    have hq4 : q' 4 = (q' 1 ^ 2 + q' 2 ^ 2 + q' 3 ^ 2 - q' 5 ^ 2) * (q' 0)⁻¹ := by
      simp only [L_form] at hL
      have h2a := mul_ne_zero h2 ha
      have hmul : 2 * q' 0 * q' 4 = 2 * (q' 1 ^ 2 + q' 2 ^ 2 + q' 3 ^ 2 - q' 5 ^ 2) := by
        linear_combination -hL
      field_simp [ha]
      have : 2 * (q' 4 * q' 0) = 2 * (q' 1 ^ 2 + q' 2 ^ 2 + q' 3 ^ 2 - q' 5 ^ 2) := by
        linear_combination hmul
      exact mul_left_cancel₀ h2 this
    ext i; fin_cases i
    · change (q' 4 - 2 * ((-u 0) * q' 1 + (-u 1) * q' 2 + (-u 2) * q' 3 + (-u 3) * q' 5) +
        Q (-u) * q' 0) = q' 0 * 0
      rw [Q_neg, hq4]; simp only [u, Q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [ha]; ring
    · change q' 1 - (-u 0) * q' 0 = q' 0 * 0
      simp only [u, Matrix.cons_val_zero]; field_simp [ha]; ring
    · change q' 2 - (-u 1) * q' 0 = q' 0 * 0
      simp only [u, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [ha]; ring
    · change q' 3 - (-u 2) * q' 0 = q' 0 * 0
      change q' 3 - (-( -(q' 3 * (q' 0)⁻¹) )) * q' 0 = q' 0 * 0; field_simp [ha]; ring
    · change q' 0 = q' 0 * 1; ring
    · change q' 5 + (-u 3) * q' 0 = q' 0 * 0
      change q' 5 + (-(q' 5 * (q' 0)⁻¹)) * q' 0 = q' 0 * 0; field_simp [ha]; ring
  by_cases ha : q 0 ≠ 0
  · exact hcase_a0 q ha hiso
  · push Not at ha
    by_cases he : q 4 ≠ 0
    · let q1 := (LieOrtho.swapAE (p := p)).toLinearEquiv q
      have hq1_0 : q1 0 ≠ 0 := by simpa [q1, LieOrtho.swapAE] using he
      have hq1_L : L_form q1 q1 = 0 := by rw [LieOrtho.swapAE.preserves, hiso]
      obtain ⟨g1, c, hc, hg1⟩ := hcase_a0 q1 hq1_0 hq1_L
      exact ⟨g1.comp LieOrtho.swapAE, c, hc, hg1⟩
    · push Not at he
      -- Now `q 0 = 0` and `q 4 = 0`, so `(q 1, q 2, q 3, q 5) ≠ 0`.
      -- Pick `u ∈ F4 p` with `u 0 * q 1 + u 1 * q 2 + u 2 * q 3 + u 3 * q 5 ≠ 0`.
      have hex_u : ∃ u : F4 p, u 0 * q 1 + u 1 * q 2 + u 2 * q 3 + u 3 * q 5 ≠ 0 := by
        by_cases h1 : q 1 ≠ 0
        · exact ⟨![1, 0, 0, 0], by simpa using h1⟩
        · by_cases h2' : q 2 ≠ 0
          · exact ⟨![0, 1, 0, 0], by simpa using h2'⟩
          · by_cases h3 : q 3 ≠ 0
            · exact ⟨![0, 0, 1, 0], by simpa using h3⟩
            · by_cases h5 : q 5 ≠ 0
              · exact ⟨![0, 0, 0, 1], by simpa using h5⟩
              · exfalso; push Not at h1 h2' h3 h5
                apply hq0; ext i; fin_cases i <;> assumption
      rcases hex_u with ⟨u, hu⟩
      let q1 := (LieOrtho.trans u).toLinearEquiv q
      have hq1_4 : q1 4 ≠ 0 := by
        change q 4 - 2 * (u 0 * q 1 + u 1 * q 2 + u 2 * q 3 + u 3 * q 5) + Q u * q 0 ≠ 0
        rw [ha, he, mul_zero, add_zero, zero_sub, neg_ne_zero]
        exact mul_ne_zero h2 hu
      let q2 := (LieOrtho.swapAE (p := p)).toLinearEquiv q1
      have hq2_0 : q2 0 ≠ 0 := by simpa [q2, LieOrtho.swapAE] using hq1_4
      have hq2_L : L_form q2 q2 = 0 := by
        rw [LieOrtho.swapAE.preserves, (LieOrtho.trans u).preserves, hiso]
      obtain ⟨g2, c, hc, hg2⟩ := hcase_a0 q2 hq2_0 hq2_L
      exact ⟨g2.comp (LieOrtho.swapAE.comp (LieOrtho.trans u)), c, hc, hg2⟩

/-- Exact count of nonzero isotropic vectors in `(F_p^6, L)`: `(p - 1)(p + 1)(p^3 + 1)`,
corresponding to `|Q_L(F_p)| = (p + 1)(p^3 + 1)` projective points (eq. (9)). -/
theorem card_lie_isotropic_nonzero [Fact p.Prime] (hp4 : p % 4 = 3) :
    (Finset.univ.filter (fun q : F6 p => q ≠ 0 ∧ L_form q q = 0)).card =
      (p - 1) * ((p + 1) * (p ^ 3 + 1)) := by
  have h2 := two_ne_zero_zmod hp4
  let All := Finset.univ.filter (fun q : F6 p => q ≠ 0 ∧ L_form q q = 0)
  let Aff := All.filter (fun q => q 0 ≠ 0)
  let Inf := All.filter (fun q => q 0 = 0)
  have hsplit : All.card = Aff.card + Inf.card := by
    have hdisj : Disjoint Aff Inf := by
      rw [Finset.disjoint_left]; intro q h1 h2'
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2').2
    have hunion : Aff ∪ Inf = All := by
      ext q; simp only [Aff, Inf, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases h0 : q 0 = 0 <;> simp [h, h0]
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  -- Count `Aff`: `(p - 1) * p^4` (free `a ≠ 0` and `(b, c, d, f) ∈ F_p^4`, unique `e`).
  have hAff : Aff.card = (p - 1) * p ^ 4 := by
    let I := (ZMod p)ˣ × F4 p
    have hbij : Aff.card = Fintype.card I := by
      symm
      refine Finset.card_bij
        (fun x _ => (x.1 : ZMod p) • qEmbed x.2) ?_ ?_ ?_
      · rintro ⟨a, u⟩ _
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · intro h; exact a.ne_zero (by simpa [qEmbed] using congrFun h 0)
        · rw [L_form_smul_left, L_form_smul_right, L_form_qEmbed_self, mul_zero, mul_zero]
        · simpa [qEmbed] using a.ne_zero
      · rintro ⟨a₁, u₁⟩ _ ⟨a₂, u₂⟩ _ h
        have ha : a₁ = a₂ := Units.ext (by simpa [qEmbed] using congrFun h 0)
        subst ha
        have h1 := congrFun h 1; have h2' := congrFun h 2
        have h3 := congrFun h 3; have h5 := congrFun h 5
        simp only [qEmbed, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at h1 h2' h3 h5
        have hu : u₁ = u₂ := by
          ext i; fin_cases i
          · exact neg_inj.mp (mul_left_cancel₀ a₁.ne_zero h1)
          · exact neg_inj.mp (mul_left_cancel₀ a₁.ne_zero h2')
          · exact neg_inj.mp (mul_left_cancel₀ a₁.ne_zero h3)
          · exact mul_left_cancel₀ a₁.ne_zero h5
        rw [hu]
      · intro q hq
        have hq0 : q 0 ≠ 0 := (Finset.mem_filter.mp hq).2
        have hqL : L_form q q = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.2
        let a : (ZMod p)ˣ := Units.mk0 (q 0) hq0
        let u : F4 p := ![-(q 1 * (q 0)⁻¹), -(q 2 * (q 0)⁻¹), -(q 3 * (q 0)⁻¹), q 5 * (q 0)⁻¹]
        refine ⟨(a, u), Finset.mem_univ _, ?_⟩
        ext i; fin_cases i
        · simp [a, qEmbed]
        · change q 0 * -(-(q 1 * (q 0)⁻¹)) = q 1; field_simp [hq0]
        · change q 0 * -(-(q 2 * (q 0)⁻¹)) = q 2; field_simp [hq0]
        · change q 0 * -(-(q 3 * (q 0)⁻¹)) = q 3; field_simp [hq0]
        · change q 0 * Q u = q 4
          simp only [L_form] at hqL
          have hmul : 2 * q 0 * q 4 = 2 * (q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 - q 5 ^ 2) := by
            linear_combination -hqL
          have hq4 : q 0 * q 4 = q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 - q 5 ^ 2 :=
            mul_left_cancel₀ h2 (by linear_combination hmul)
          simp only [u, Q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          field_simp [hq0]; linear_combination -hq4
        · change q 0 * (q 5 * (q 0)⁻¹) = q 5; field_simp [hq0]
    rw [hbij]
    simp only [I, Fintype.card_prod, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out,
      Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Count `Inf = q_∞^⊥ ∩ Q_L`: `(p - 1) * (1 + p(p^2 + 1))`.
  have hInf : Inf.card = (p - 1) * (1 + p * (p ^ 2 + 1)) := by
    let Inf0 := Inf.filter (fun q => q 1 = 0 ∧ q 2 = 0 ∧ q 3 = 0 ∧ q 5 = 0)
    let Inf1 := Inf.filter (fun q => ¬ (q 1 = 0 ∧ q 2 = 0 ∧ q 3 = 0 ∧ q 5 = 0))
    have hsplit2 : Inf.card = Inf0.card + Inf1.card := by
      have hdisj : Disjoint Inf0 Inf1 := by
        rw [Finset.disjoint_left]; intro q h1 h2'
        exact (Finset.mem_filter.mp h2').2 (Finset.mem_filter.mp h1).2
      have hunion : Inf0 ∪ Inf1 = Inf := by
        ext q; simp only [Inf0, Inf1, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hc : q 1 = 0 ∧ q 2 = 0 ∧ q 3 = 0 ∧ q 5 = 0 <;> simp [h, hc]
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hInf0 : Inf0.card = p - 1 := by
      have hbij : Inf0.card = Fintype.card (ZMod p)ˣ := by
        symm
        refine Finset.card_bij (fun e _ => (e : ZMod p) • qInf) ?_ ?_ ?_
        · intro e _
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ?_, ?_⟩, by simp [qInf]⟩, by simp [qInf]⟩
          · intro h; exact e.ne_zero (by simpa [qInf] using congrFun h 4)
          · rw [L_form_smul_left, L_form_smul_right, L_form_qInf_self, mul_zero, mul_zero]
        · intro e₁ _ e₂ _ h
          exact Units.ext (by simpa [qInf] using congrFun h 4)
        · intro q hq
          have hmid := (Finset.mem_filter.mp hq).2
          have hq0 : q 0 = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
          have hqne : q ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1
          have hq4 : q 4 ≠ 0 := by
            intro h4; apply hqne; ext i; fin_cases i
            · exact hq0
            · exact hmid.1
            · exact hmid.2.1
            · exact hmid.2.2.1
            · exact h4
            · exact hmid.2.2.2
          refine ⟨Units.mk0 (q 4) hq4, Finset.mem_univ _, ?_⟩
          ext i; fin_cases i
          · simp [qInf, hq0]
          · simp [qInf, hmid.1]
          · simp [qInf, hmid.2.1]
          · simp [qInf, hmid.2.2.1]
          · simp [qInf]
          · simp [qInf, hmid.2.2.2]
      rw [hbij, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
    have hInf1 : Inf1.card = p * ((p - 1) * (p ^ 2 + 1)) := by
      let Iso4 := Finset.univ.filter (fun u : F4 p => u ≠ 0 ∧ Q u = 0)
      have hbij : Inf1.card = ((Finset.univ : Finset (ZMod p)) ×ˢ Iso4).card := by
        symm
        refine Finset.card_bij
          (fun x _ => ![0, x.2 0, x.2 1, x.2 2, x.1, x.2 3]) ?_ ?_ ?_
        · rintro ⟨e, u⟩ hx
          have hu := (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩, ?_⟩
          · intro h; apply hu.1; ext i; fin_cases i
            · simpa using congrFun h 1
            · simpa using congrFun h 2
            · simpa using congrFun h 3
            · simpa using congrFun h 5
          · simp only [L_form, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            have hQ : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - u 3 ^ 2 = 0 := hu.2
            linear_combination 2 * hQ
          · intro hmid; apply hu.1; ext i; fin_cases i
            · exact hmid.1
            · exact hmid.2.1
            · exact hmid.2.2.1
            · exact hmid.2.2.2
        · rintro ⟨e₁, u₁⟩ _ ⟨e₂, u₂⟩ _ h
          have he : e₁ = e₂ := by simpa using congrFun h 4
          have hu : u₁ = u₂ := by
            ext i; fin_cases i
            · simpa using congrFun h 1
            · simpa using congrFun h 2
            · simpa using congrFun h 3
            · simpa using congrFun h 5
          rw [he, hu]
        · intro q hq
          have hmid := (Finset.mem_filter.mp hq).2
          have hq0 : q 0 = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
          have hqL : L_form q q = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2
          let u : F4 p := ![q 1, q 2, q 3, q 5]
          have hu0 : u ≠ 0 := by
            intro h; apply hmid
            exact ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩
          have hQu : Q u = 0 := by
            simp only [L_form, hq0, zero_mul, mul_zero, sub_zero] at hqL
            have hmul : 2 * (q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 - q 5 ^ 2) = 0 := by linear_combination hqL
            simpa [Q, u] using (mul_eq_zero.mp hmul).resolve_left h2
          refine ⟨(q 4, u), Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0, hQu⟩⟩, ?_⟩
          ext i; fin_cases i <;> simp [u, hq0]
      rw [hbij, Finset.card_product, Finset.card_univ, ZMod.card, card_isotropic_nonzero hp4]
    rw [hsplit2, hInf0, hInf1]; ring
  rw [hsplit, hAff, hInf]; ring

/-- Exact tangent-cone count on `Q_L(F_p)` (eq. (9)): for every nonzero isotropic `q_* ∈ F_p^6`,
`|\{q ≠ 0 : L(q, q) = 0 ∧ L(q, q_*) = 0\}| = (p - 1)(1 + p(p^2 + 1))`. -/
theorem card_lie_tangent_cone [Fact p.Prime] (hp4 : p % 4 = 3)
    {qStar : F6 p} (hq0 : qStar ≠ 0) (hiso : L_form qStar qStar = 0) :
    (Finset.univ.filter (fun q : F6 p => q ≠ 0 ∧ L_form q q = 0 ∧ L_form q qStar = 0)).card =
      (p - 1) * (1 + p * (p ^ 2 + 1)) := by
  obtain ⟨g, c, hc, hg⟩ := exists_lieOrtho_to_qInf hp4 hq0 hiso
  -- Transport via `g` to `q_∞^⊥ = {q : q 0 = 0}`.
  let S := Finset.univ.filter (fun q : F6 p => q ≠ 0 ∧ L_form q q = 0 ∧ L_form q qStar = 0)
  let T := Finset.univ.filter (fun q : F6 p => q ≠ 0 ∧ L_form q q = 0 ∧ q 0 = 0)
  have hST : S.card = T.card := by
    refine Finset.card_bij (fun q _ => g.toLinearEquiv q) ?_ ?_ ?_
    · intro q hq
      have hq' := (Finset.mem_filter.mp hq).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · intro h; exact hq'.1 (g.toLinearEquiv.injective (by simpa using h))
      · rw [g.preserves, hq'.2.1]
      · have hL : L_form (g.toLinearEquiv q) (c • qInf) = 0 := by
          rw [← hg, g.preserves, hq'.2.2]
        rw [L_form_smul_right, L_form_qInf] at hL
        exact neg_eq_zero.mp ((mul_eq_zero.mp hL).resolve_left hc)
    · intro q₁ _ q₂ _ h; exact g.toLinearEquiv.injective h
    · intro q' hq'
      have hq'' := (Finset.mem_filter.mp hq').2
      refine ⟨g.toLinearEquiv.symm q', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩,
        g.toLinearEquiv.apply_symm_apply q'⟩
      · intro h; exact hq''.1 (by rw [← g.toLinearEquiv.apply_symm_apply q', h, map_zero])
      · have h := g.preserves (g.toLinearEquiv.symm q') (g.toLinearEquiv.symm q')
        rw [g.toLinearEquiv.apply_symm_apply] at h
        exact h.symm.trans hq''.2.1
      · have h1 : L_form (g.toLinearEquiv (g.toLinearEquiv.symm q')) (g.toLinearEquiv qStar) = 0 := by
          rw [g.toLinearEquiv.apply_symm_apply, hg, L_form_smul_right, L_form_qInf, hq''.2.2,
            neg_zero, mul_zero]
        rwa [g.preserves] at h1
  rw [hST]
  -- Reuse the split `T = Inf` from `card_lie_isotropic_nonzero`: `T.card = All.card - Aff.card`.
  have hAll := card_lie_isotropic_nonzero hp4
  let All := Finset.univ.filter (fun q : F6 p => q ≠ 0 ∧ L_form q q = 0)
  let Aff := All.filter (fun q => q 0 ≠ 0)
  have hsplit : All.card = Aff.card + T.card := by
    have hdisj : Disjoint Aff T := by
      rw [Finset.disjoint_left]; intro q h1 h2'
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2').2.2.2
    have hunion : Aff ∪ T = All := by
      ext q; simp only [Aff, T, All, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hAff : Aff.card = (p - 1) * p ^ 4 := by
    have h2 := two_ne_zero_zmod hp4
    let I := (ZMod p)ˣ × F4 p
    have hbij : Aff.card = Fintype.card I := by
      symm
      refine Finset.card_bij (fun x _ => (x.1 : ZMod p) • qEmbed x.2) ?_ ?_ ?_
      · rintro ⟨a, u⟩ _
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · intro h; exact a.ne_zero (by simpa [qEmbed] using congrFun h 0)
        · rw [L_form_smul_left, L_form_smul_right, L_form_qEmbed_self, mul_zero, mul_zero]
        · simpa [qEmbed] using a.ne_zero
      · rintro ⟨a₁, u₁⟩ _ ⟨a₂, u₂⟩ _ h
        have ha : a₁ = a₂ := Units.ext (by simpa [qEmbed] using congrFun h 0)
        subst ha
        have h1 := congrFun h 1; have h2' := congrFun h 2
        have h3 := congrFun h 3; have h5 := congrFun h 5
        simp only [qEmbed, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at h1 h2' h3 h5
        have hu : u₁ = u₂ := by
          ext i; fin_cases i
          · exact neg_inj.mp (mul_left_cancel₀ a₁.ne_zero h1)
          · exact neg_inj.mp (mul_left_cancel₀ a₁.ne_zero h2')
          · exact neg_inj.mp (mul_left_cancel₀ a₁.ne_zero h3)
          · exact mul_left_cancel₀ a₁.ne_zero h5
        rw [hu]
      · intro q hq
        have hq0' : q 0 ≠ 0 := (Finset.mem_filter.mp hq).2
        have hqL : L_form q q = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.2
        let a : (ZMod p)ˣ := Units.mk0 (q 0) hq0'
        let u : F4 p := ![-(q 1 * (q 0)⁻¹), -(q 2 * (q 0)⁻¹), -(q 3 * (q 0)⁻¹), q 5 * (q 0)⁻¹]
        refine ⟨(a, u), Finset.mem_univ _, ?_⟩
        ext i; fin_cases i
        · simp [a, qEmbed]
        · change q 0 * -(-(q 1 * (q 0)⁻¹)) = q 1; field_simp [hq0']
        · change q 0 * -(-(q 2 * (q 0)⁻¹)) = q 2; field_simp [hq0']
        · change q 0 * -(-(q 3 * (q 0)⁻¹)) = q 3; field_simp [hq0']
        · change q 0 * Q u = q 4
          simp only [L_form] at hqL
          have hmul : 2 * q 0 * q 4 = 2 * (q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 - q 5 ^ 2) := by
            linear_combination -hqL
          have hq4 : q 0 * q 4 = q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 - q 5 ^ 2 :=
            mul_left_cancel₀ h2 (by linear_combination hmul)
          simp only [u, Q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          field_simp [hq0']; linear_combination -hq4
        · change q 0 * (q 5 * (q 0)⁻¹) = q 5; field_simp [hq0']
    rw [hbij]
    simp only [I, Fintype.card_prod, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out,
      Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hAll' : All.card = (p - 1) * ((p + 1) * (p ^ 3 + 1)) := hAll
  have hident : (p - 1) * ((p + 1) * (p ^ 3 + 1)) = (p - 1) * p ^ 4 + (p - 1) * (1 + p * (p ^ 2 + 1)) := by
    ring
  omega

end LieQuadric

section QuadraticExtension

variable {p : ℕ}

/-- Explicit quadratic extension `F_{p^2} = F_p[i]` with `i^2 = -1` (for `p ≡ 3 (mod 4)`). -/
@[ext]
structure Fp2 (p : ℕ) where
  re : ZMod p
  im : ZMod p
  deriving DecidableEq

namespace Fp2

instance [NeZero p] : Fintype (Fp2 p) :=
  Fintype.ofEquiv (ZMod p × ZMod p)
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun z => (z.re, z.im)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Embedding `F_p ↪ F_{p^2}`. -/
def ofBase (a : ZMod p) : Fp2 p := ⟨a, 0⟩

/-- Imaginary unit `i ∈ F_{p^2}` with `i^2 = -1`. -/
def I : Fp2 p := ⟨0, 1⟩

/-- Frobenius involution `conj (a + b i) = a - b i`. -/
def conj (z : Fp2 p) : Fp2 p := ⟨z.re, -z.im⟩

instance : Zero (Fp2 p) := ⟨⟨0, 0⟩⟩
instance : One (Fp2 p) := ⟨⟨1, 0⟩⟩
instance : Add (Fp2 p) := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg (Fp2 p) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub (Fp2 p) := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
instance : Mul (Fp2 p) := ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩
instance : NatCast (Fp2 p) := ⟨fun n => ⟨(n : ZMod p), 0⟩⟩
instance : IntCast (Fp2 p) := ⟨fun n => ⟨(n : ZMod p), 0⟩⟩

@[simp] lemma zero_re : (0 : Fp2 p).re = 0 := rfl
@[simp] lemma zero_im : (0 : Fp2 p).im = 0 := rfl
@[simp] lemma one_re : (1 : Fp2 p).re = 1 := rfl
@[simp] lemma one_im : (1 : Fp2 p).im = 0 := rfl
@[simp] lemma add_re (z w : Fp2 p) : (z + w).re = z.re + w.re := rfl
@[simp] lemma add_im (z w : Fp2 p) : (z + w).im = z.im + w.im := rfl
@[simp] lemma sub_re (z w : Fp2 p) : (z - w).re = z.re - w.re := rfl
@[simp] lemma sub_im (z w : Fp2 p) : (z - w).im = z.im - w.im := rfl
@[simp] lemma neg_re (z : Fp2 p) : (-z).re = -z.re := rfl
@[simp] lemma neg_im (z : Fp2 p) : (-z).im = -z.im := rfl
@[simp] lemma mul_re (z w : Fp2 p) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] lemma mul_im (z w : Fp2 p) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : Fp2 p).re = (n : ZMod p) := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : Fp2 p).im = 0 := rfl
@[simp] lemma ofNat_re (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : Fp2 p).re = OfNat.ofNat n := rfl
@[simp] lemma ofNat_im (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : Fp2 p).im = 0 := rfl
@[simp] lemma intCast_re (n : ℤ) : (n : Fp2 p).re = (n : ZMod p) := rfl
@[simp] lemma intCast_im (n : ℤ) : (n : Fp2 p).im = 0 := rfl
@[simp] lemma ofBase_re (a : ZMod p) : (ofBase a).re = a := rfl
@[simp] lemma ofBase_im (a : ZMod p) : (ofBase a).im = 0 := rfl
@[simp] lemma I_re : (I (p := p)).re = 0 := rfl
@[simp] lemma I_im : (I (p := p)).im = 1 := rfl
@[simp] lemma conj_re (z : Fp2 p) : (conj z).re = z.re := rfl
@[simp] lemma conj_im (z : Fp2 p) : (conj z).im = -z.im := rfl

instance : CommRing (Fp2 p) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp

lemma conj_conj (z : Fp2 p) : conj (conj z) = z := by ext <;> simp
lemma conj_add (z w : Fp2 p) : conj (z + w) = conj z + conj w := by ext <;> simp <;> ring
lemma conj_sub (z w : Fp2 p) : conj (z - w) = conj z - conj w := by ext <;> simp <;> ring
lemma conj_neg (z : Fp2 p) : conj (-z) = -conj z := by ext <;> simp
lemma conj_mul (z w : Fp2 p) : conj (z * w) = conj z * conj w := by ext <;> simp <;> ring
lemma conj_ofBase (a : ZMod p) : conj (ofBase a) = ofBase a := by ext <;> simp
lemma I_sq : (I (p := p)) ^ 2 = -1 := by ext <;> simp [sq]

lemma ofBase_add (a b : ZMod p) : ofBase (a + b) = ofBase a + ofBase b := by ext <;> simp
lemma ofBase_sub (a b : ZMod p) : ofBase (a - b) = ofBase a - ofBase b := by ext <;> simp
lemma ofBase_neg (a : ZMod p) : ofBase (-a) = -ofBase a := by ext <;> simp
lemma ofBase_mul (a b : ZMod p) : ofBase (a * b) = ofBase a * ofBase b := by ext <;> simp
lemma ofBase_zero : ofBase (0 : ZMod p) = 0 := rfl
lemma ofBase_one : ofBase (1 : ZMod p) = 1 := rfl
lemma ofBase_inj : Function.Injective (ofBase (p := p)) := fun _ _ h => congrArg Fp2.re h

/-- Inverse in `Fp2 p` (valid as a field inverse when `p ≡ 3 (mod 4)` is prime). -/
noncomputable def inv [Fact p.Prime] (z : Fp2 p) : Fp2 p :=
  let n := z.re ^ 2 + z.im ^ 2
  ⟨z.re * n⁻¹, -z.im * n⁻¹⟩

lemma mul_inv_cancel_of_mod_four [Fact p.Prime] (hp4 : p % 4 = 3) {z : Fp2 p} (hz : z ≠ 0) :
    z * inv z = 1 := by
  have hn : z.re ^ 2 + z.im ^ 2 ≠ 0 := by
    intro h
    have ⟨h1, h2⟩ := (sq_add_sq_eq_zero_iff hp4 z.re z.im).mp h
    exact hz (Fp2.ext h1 h2)
  ext
  · simp only [mul_re, inv, one_re]; field_simp [hn]; ring
  · simp only [mul_im, inv, one_im]; field_simp [hn]; ring

lemma mul_eq_zero_of_mod_four [Fact p.Prime] (hp4 : p % 4 = 3) {z w : Fp2 p}
    (h : z * w = 0) : z = 0 ∨ w = 0 := by
  by_cases hz : z = 0
  · exact Or.inl hz
  · right
    have := congrArg (inv z * ·) h
    rw [← mul_assoc, mul_comm (inv z) z, mul_inv_cancel_of_mod_four hp4 hz, one_mul, mul_zero] at this
    exact this

end Fp2

end QuadraticExtension

section LieKleinAndPolarity

variable {p : ℕ}

/-- The Lie bilinear form `L` extended to `F_{p^2}^6`. -/
def L_form_Fp2 (q q' : Fin 6 → Fp2 p) : Fp2 p :=
  2 * (q 1 * q' 1 + q 2 * q' 2 + q 3 * q' 3 - q 5 * q' 5) - q 0 * q' 4 - q 4 * q' 0

/-- The Klein bilinear form `K(p, p')` on `F_{p^2}^6` (eq. (10)). -/
def K_form (q q' : Fin 6 → Fp2 p) : Fp2 p :=
  q 0 * q' 3 + q 3 * q' 0 + q 1 * q' 4 + q 4 * q' 1 + q 2 * q' 5 + q 5 * q' 2

/-- The `F_{p^2}`-linear bijection `φ([a:b:c:d:e:f]) = [a : d+f : -b+ic : -e : d-f : -b-ic]`
(eq. (11)). -/
def phiMap (q : Fin 6 → Fp2 p) : Fin 6 → Fp2 p :=
  ![q 0, q 3 + q 5, -q 1 + Fp2.I * q 2, -q 4, q 3 - q 5, -q 1 - Fp2.I * q 2]

/-- Exact Lie–Klein isometry (eq. (11)): `K(φ(q), φ(q')) = L(q, q')`. -/
theorem lie_klein_isometry (q q' : Fin 6 → Fp2 p) :
    K_form (phiMap q) (phiMap q') = L_form_Fp2 q q' := by
  have h2re : (2 : Fp2 p).re = 2 := by
    have : (2 : Fp2 p) = 1 + 1 := by ring
    rw [this]; simp; ring
  have h2im : (2 : Fp2 p).im = 0 := by
    have : (2 : Fp2 p) = 1 + 1 := by ring
    rw [this]; simp
  simp only [K_form, L_form_Fp2, phiMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ext <;> simp [h2re, h2im] <;> ring

/-- Inverse of `φ` on `F_{p^2}^6` (for `p` odd). -/
noncomputable def phiInv [Fact p.Prime] (q : Fin 6 → Fp2 p) : Fin 6 → Fp2 p :=
  let half : Fp2 p := Fp2.ofBase (2 : ZMod p)⁻¹
  ![q 0,
    -half * (q 2 + q 5),
    -half * Fp2.I * (q 2 - q 5),
    half * (q 1 + q 4),
    -q 3,
    half * (q 1 - q 4)]

lemma phiInv_phiMap [Fact p.Prime] (hp4 : p % 4 = 3) (q : Fin 6 → Fp2 p) :
    phiInv (phiMap q) = q := by
  have h2 := two_ne_zero_zmod hp4
  ext i <;> fin_cases i <;> simp [phiInv, phiMap] <;> field_simp [h2] <;> ring

lemma phiMap_phiInv [Fact p.Prime] (hp4 : p % 4 = 3) (q : Fin 6 → Fp2 p) :
    phiMap (phiInv q) = q := by
  have h2 := two_ne_zero_zmod hp4
  ext i <;> fin_cases i <;> simp [phiInv, phiMap] <;> field_simp [h2] <;> ring

/-- The Heisenberg surface `H^- = {(x, y, z) ∈ F_{p^2}^3 : z - z̄ = x̄y - xȳ}` (eq. (13)). -/
def InHMinus (w : Fp2 p × Fp2 p × Fp2 p) : Prop :=
  w.2.2 - Fp2.conj w.2.2 = Fp2.conj w.1 * w.2.1 - w.1 * Fp2.conj w.2.1

/-- Parameters `(ω, a₀, b₀)` of the Heisenberg line `ℓ_u` associated to `u = (x, y, z, r) ∈ F_p^4`. -/
def heisOmega (u : F4 p) : Fp2 p := ⟨-u 0, -u 1⟩
def heisA0 (u : F4 p) : ZMod p := -u 2 - u 3
def heisB0 (u : F4 p) : ZMod p := -u 2 + u 3

/-- The affine Heisenberg line `ℓ_u(λ) = (λ, ω + b₀ λ, a₀ - ω̄ λ)` (eq. (12)). -/
def heisenbergLine (u : F4 p) (lam : Fp2 p) : Fp2 p × Fp2 p × Fp2 p :=
  (lam,
   heisOmega u + Fp2.ofBase (heisB0 u) * lam,
   Fp2.ofBase (heisA0 u) - Fp2.conj (heisOmega u) * lam)

/-- Every point of `ℓ_u` lies on `H^-`. -/
lemma heisenbergLine_mem_HMinus (u : F4 p) (lam : Fp2 p) :
    InHMinus (heisenbergLine u lam) := by
  simp only [InHMinus, heisenbergLine, Fp2.conj_add, Fp2.conj_sub, Fp2.conj_mul, Fp2.conj_ofBase,
    Fp2.conj_conj]
  ring

/-- Two distinct Heisenberg lines `ℓ_u, ℓ_v` are coplanar (either intersecting at a finite
point of `H^-` or parallel) iff `Q(u - v) = 0`. -/
theorem heisenbergLine_coplanar_iff [Fact p.Prime] (hp4 : p % 4 = 3)
    {u v : F4 p} (_huv : u ≠ v) :
    ((∃ lam₁ lam₂ : Fp2 p, heisenbergLine u lam₁ = heisenbergLine v lam₂) ∨
      (heisB0 u = heisB0 v ∧ heisOmega u = heisOmega v)) ↔
    Q (u - v) = 0 := by
  have hQ_ident : Q (u - v) =
      ((heisOmega u - heisOmega v).re ^ 2 + (heisOmega u - heisOmega v).im ^ 2) +
        (heisB0 u - heisB0 v) * (heisA0 u - heisA0 v) := by
    simp only [Q, Pi.sub_apply, heisOmega, heisA0, heisB0, Fp2.sub_re, Fp2.sub_im]
    ring
  have hnorm_mul : (heisOmega u - heisOmega v) * Fp2.conj (heisOmega u - heisOmega v) =
      Fp2.ofBase ((heisOmega u - heisOmega v).re ^ 2 + (heisOmega u - heisOmega v).im ^ 2) := by
    ext <;> simp [sq] <;> ring
  constructor
  · rintro (⟨lam₁, lam₂, hEq⟩ | ⟨hb, hom⟩)
    · simp only [heisenbergLine, Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, h2, h3⟩
      have h2' : heisOmega u - heisOmega v = -(Fp2.ofBase (heisB0 u - heisB0 v) * lam₁) := by
        rw [Fp2.ofBase_sub]; linear_combination h2
      have h3' : Fp2.conj (heisOmega u - heisOmega v) * lam₁ = Fp2.ofBase (heisA0 u - heisA0 v) := by
        rw [Fp2.conj_sub, Fp2.ofBase_sub]; linear_combination -h3
      have hprod : (heisOmega u - heisOmega v) * Fp2.conj (heisOmega u - heisOmega v) =
          -Fp2.ofBase ((heisB0 u - heisB0 v) * (heisA0 u - heisA0 v)) := by
        calc (heisOmega u - heisOmega v) * Fp2.conj (heisOmega u - heisOmega v)
            = -(Fp2.ofBase (heisB0 u - heisB0 v) * lam₁) * Fp2.conj (heisOmega u - heisOmega v) := by
                rw [h2']
          _ = -(Fp2.ofBase (heisB0 u - heisB0 v) * (Fp2.conj (heisOmega u - heisOmega v) * lam₁)) := by ring
          _ = -(Fp2.ofBase (heisB0 u - heisB0 v) * Fp2.ofBase (heisA0 u - heisA0 v)) := by rw [h3']
          _ = -Fp2.ofBase ((heisB0 u - heisB0 v) * (heisA0 u - heisA0 v)) := by rw [Fp2.ofBase_mul]
      rw [hnorm_mul, ← Fp2.ofBase_neg] at hprod
      have hre := Fp2.ofBase_inj hprod
      rw [hQ_ident, hre, neg_add_cancel]
    · rw [hQ_ident, hb, hom, sub_self, sub_self, zero_mul, add_zero]
      simp
  · intro hQ
    rw [hQ_ident] at hQ
    by_cases hdb : heisB0 u - heisB0 v = 0
    · right
      have hb : heisB0 u = heisB0 v := sub_eq_zero.mp hdb
      rw [hdb, zero_mul, add_zero] at hQ
      have ⟨hre, him⟩ := (sq_add_sq_eq_zero_iff hp4 _ _).mp hQ
      have hom : heisOmega u = heisOmega v := sub_eq_zero.mp (Fp2.ext hre him)
      exact ⟨hb, hom⟩
    · left
      let lam : Fp2 p := -(Fp2.ofBase (heisB0 u - heisB0 v)⁻¹ * (heisOmega u - heisOmega v))
      refine ⟨lam, lam, ?_⟩
      simp only [heisenbergLine, Prod.mk.injEq, true_and]
      have hinv : Fp2.ofBase (heisB0 u - heisB0 v) * Fp2.ofBase (heisB0 u - heisB0 v)⁻¹ = 1 := by
        rw [← Fp2.ofBase_mul, mul_inv_cancel₀ hdb, Fp2.ofBase_one]
      constructor
      · have h1 : Fp2.ofBase (heisB0 u - heisB0 v) * lam = -(heisOmega u - heisOmega v) := by
          simp only [lam, mul_neg, ← mul_assoc, hinv, one_mul]
        rw [Fp2.ofBase_sub] at h1
        linear_combination h1
      · have h2 : Fp2.conj (heisOmega u - heisOmega v) * lam = Fp2.ofBase (heisA0 u - heisA0 v) := by
          simp only [lam, mul_neg]
          have hmul : Fp2.conj (heisOmega u - heisOmega v) *
              (Fp2.ofBase (heisB0 u - heisB0 v)⁻¹ * (heisOmega u - heisOmega v)) =
              Fp2.ofBase (heisB0 u - heisB0 v)⁻¹ *
                ((heisOmega u - heisOmega v) * Fp2.conj (heisOmega u - heisOmega v)) := by ring
          rw [hmul, hnorm_mul, ← Fp2.ofBase_mul, ← Fp2.ofBase_neg]
          congr 1
          have hsq : (heisOmega u - heisOmega v).re ^ 2 + (heisOmega u - heisOmega v).im ^ 2 =
              -((heisB0 u - heisB0 v) * (heisA0 u - heisA0 v)) := eq_neg_of_add_eq_zero_left hQ
          rw [hsq]; field_simp [hdb]
        rw [Fp2.conj_sub, Fp2.ofBase_sub] at h2
        linear_combination -h2

/-- The Hermitian null polarity plane `Π_w^- = {(x, y, z) ∈ F_{p^2}^3 : ȳ₂ x - x̄₂ y + z = z̄₂}`
(eq. (18), Lemma 2). -/
def InPolarPlane (w₂ w₁ : Fp2 p × Fp2 p × Fp2 p) : Prop :=
  Fp2.conj w₂.2.1 * w₁.1 - Fp2.conj w₂.1 * w₁.2.1 + w₁.2.2 = Fp2.conj w₂.2.2

/-- Lemma 2 (Hermitian null polarity of `H^-`):
(i) `w ↦ Π_w^-` is injective (even on all of `F_{p^2}^3`, hence on `H^-`);
(ii) `w₁ ∈ Π_{w₂}^- ↔ w₂ ∈ Π_{w₁}^-`;
(iii) every pair of points `w₁, w₂` on a common line `ℓ_u` satisfies `w₁ ∈ Π_{w₂}^-`. -/
theorem hermitian_null_polarity :
    (∀ w w' : Fp2 p × Fp2 p × Fp2 p,
      (∀ x, InPolarPlane w x ↔ InPolarPlane w' x) → w = w') ∧
    (∀ w₁ w₂ : Fp2 p × Fp2 p × Fp2 p,
      InPolarPlane w₂ w₁ ↔ InPolarPlane w₁ w₂) ∧
    (∀ (u : F4 p) (lam₁ lam₂ : Fp2 p),
      InPolarPlane (heisenbergLine u lam₂) (heisenbergLine u lam₁)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (i) Injectivity: evaluate at `(0, 0, z̄₂)`, `(1, 0, z̄₂ - ȳ₂)`, `(0, 1, z̄₂ + x̄₂)`.
    intro w w' hiff
    have hz : Fp2.conj w.2.2 = Fp2.conj w'.2.2 := by
      have h0 := (hiff (0, 0, Fp2.conj w.2.2)).mp (by simp [InPolarPlane])
      simpa [InPolarPlane] using h0
    have hy : Fp2.conj w.2.1 = Fp2.conj w'.2.1 := by
      have h1 := (hiff (1, 0, Fp2.conj w.2.2 - Fp2.conj w.2.1)).mp
        (by simp [InPolarPlane])
      simp only [InPolarPlane, mul_one, mul_zero, sub_zero, hz] at h1
      linear_combination -h1
    have hx : Fp2.conj w.1 = Fp2.conj w'.1 := by
      have h2 := (hiff (0, 1, Fp2.conj w.2.2 + Fp2.conj w.1)).mp
        (by simp [InPolarPlane])
      simp only [InPolarPlane, mul_zero, mul_one, zero_sub, hz] at h2
      linear_combination h2
    have hx' : w.1 = w'.1 := by rw [← Fp2.conj_conj w.1, ← Fp2.conj_conj w'.1, hx]
    have hy' : w.2.1 = w'.2.1 := by rw [← Fp2.conj_conj w.2.1, ← Fp2.conj_conj w'.2.1, hy]
    have hz' : w.2.2 = w'.2.2 := by rw [← Fp2.conj_conj w.2.2, ← Fp2.conj_conj w'.2.2, hz]
    exact Prod.ext hx' (Prod.ext hy' hz')
  · -- (ii) Symmetry: apply Frobenius conjugation and negate.
    intro w₁ w₂
    constructor <;> intro h
    · simp only [InPolarPlane] at h ⊢
      have hc := congrArg Fp2.conj h
      simp only [Fp2.conj_add, Fp2.conj_sub, Fp2.conj_mul, Fp2.conj_conj] at hc
      linear_combination -hc
    · simp only [InPolarPlane] at h ⊢
      have hc := congrArg Fp2.conj h
      simp only [Fp2.conj_add, Fp2.conj_sub, Fp2.conj_mul, Fp2.conj_conj] at hc
      linear_combination -hc
  · -- (iii) Collinearity on `ℓ_u`.
    intro u lam₁ lam₂
    simp only [InPolarPlane, heisenbergLine, Fp2.conj_add, Fp2.conj_sub, Fp2.conj_mul,
      Fp2.conj_ofBase, Fp2.conj_conj]
    ring

end LieKleinAndPolarity

end InfoTheory.PaperProofs.ExplicitRipMatricesBarriers

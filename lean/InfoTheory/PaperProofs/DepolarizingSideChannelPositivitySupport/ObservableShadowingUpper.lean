import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ObservableShadowing
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ShadowLiftOnlyIf

/-!
# Theorem 4 Upper Bound: Explicit Lift Constraints for `(T_shadow, J_shadow)`

Verifies `SatisfiesLiftConstraints (V_depol p) (T_shadow p r t s) (J_shadow p r t s)` for every
real triple `(r, t, s)` satisfying the affine constraint Eq. (34):
`s - 4 a t + √(3 a / b) η r = d := 3 η^2 / (4 b)`.

Combining this with `opNormLe_T_shadow`, `thm_shadowing_ge_quarter`, and `thm_shadowing_lt_quarter`
from `ObservableShadowing.lean` proves the achievability (upper bound) half of Theorem 4:
- For `p ∈ [1/4, 1)`, there exists a Hermiticity-preserving lift `(T, J)` with `OpNormLe T 1`.
- For `p ∈ (0, 1/4)`, there exists a Hermiticity-preserving lift `(T, J)` with `OpNormLe T (tStarClosed p)`.
-/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open scoped Matrix ComplexOrder BigOperators Kronecker

noncomputable section

/-- `V_depol p` left-multiplies `T_shadow p r t s` to `V_depol p`:
`V† * T_shadow = V†` for all `p ∈ [0, 1]` and all `(r, t, s)`. -/
lemma V_depol_conj_mul_T_shadow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r t s : ℝ) :
    (V_depol p)ᴴ * T_shadow p r t s = (V_depol p)ᴴ := by
  have hVV : (V_depol p)ᴴ * V_depol p = 1 := V_depol_isometry hp0 hp1
  have hUV : (U1_depol p)ᴴ * V_depol p = 0 := U1_depol_orth_V hp0 hp1
  have hVU : (V_depol p)ᴴ * U1_depol p = 0 := by
    have := congrArg Matrix.conjTranspose hUV
    simpa [Matrix.conjTranspose_mul] using this
  unfold T_shadow
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc,
    hVV, hVU, Matrix.one_mul, Matrix.zero_mul, smul_zero, add_zero, sub_zero, sub_self]

/-- Identity-observable lift constraint:
`T_shadow p r t s * (I_2 ⊗ I_4) * V = (I_2 ⊗ J_shadow_I p r) * V` for all `p ∈ (0, 1)`. -/
lemma T_shadow_constraint_I {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (r t s : ℝ) :
    T_shadow p r t s * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V_depol p =
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ J_shadow_I p r) * V_depol p := by
  have hVV : (V_depol p)ᴴ * V_depol p = 1 := V_depol_isometry hp0.le hp1.le
  have hUV : (U1_depol p)ᴴ * V_depol p = 0 := U1_depol_orth_V hp0.le hp1.le
  have hLHS : T_shadow p r t s * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V_depol p =
      V_depol p + (r : ℂ) • U1_depol p := by
    rw [Matrix.one_kronecker_one, Matrix.mul_one]
    unfold T_shadow
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc,
      hVV, hUV, Matrix.mul_one, Matrix.mul_zero, smul_zero, add_zero, sub_zero, sub_self]
  rw [hLHS]
  have ha : 0 < depolA p := by unfold depolA; linarith
  have hb : 0 < depolB p := by unfold depolB; linarith
  have h0C : (Real.sqrt (3 * depolB p / depolA p) : ℂ) * (Real.sqrt (depolA p) : ℂ) =
      (Real.sqrt (3 * depolB p) : ℂ) := by
    exact_mod_cast (show Real.sqrt (3 * depolB p / depolA p) * Real.sqrt (depolA p) =
        Real.sqrt (3 * depolB p) by
      rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ ha.ne'])
  have h1C : (Real.sqrt (depolA p / (3 * depolB p)) : ℂ) * (Real.sqrt (depolB p) : ℂ) =
      (Real.sqrt (depolA p / 3) : ℂ) := by
    exact_mod_cast (show Real.sqrt (depolA p / (3 * depolB p)) * Real.sqrt (depolB p) =
        Real.sqrt (depolA p / 3) by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [hb.ne'])
  ext ⟨b, e⟩ a
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, J_shadow_I,
    Matrix.diagonal_apply, V_depol, U1_depol, Matrix.of_apply]
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte, one_mul]
    rw [Finset.sum_eq_single e]
    · fin_cases e <;> simp only [↓reduceIte, Fin.isValue]
      · push_cast; linear_combination (r : ℂ) * pauliI b a * h0C
      · push_cast; linear_combination -(r : ℂ) * pauliX b a * h1C
      · push_cast; linear_combination -(r : ℂ) * pauliY b a * h1C
      · push_cast; linear_combination -(r : ℂ) * pauliZ b a * h1C
    · intro e' _ he'; simp [Ne.symm he']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b' _ hb'; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb']
  · intro h; exact absurd (Finset.mem_univ _) h

set_option maxHeartbeats 800000 in
/-- Traceless Pauli lift constraint:
For `p ∈ (0, 1]`, `k : Fin 3`, and real `(r, t, s)` satisfying Eq. (34)
`s - 4 a t + √(3 a / b) η r = shadowD p`,
`T_shadow p r t s * (σ_k ⊗ I_4) * V = (I_2 ⊗ J_shadow_pauli p r t s k) * V`. -/
lemma T_shadow_constraint_pauli {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {r t s : ℝ}
    (haff : s - 4 * depolA p * t + Real.sqrt (3 * depolA p / depolB p) * depolEta p * r = shadowD p)
    (k : Fin 3) :
    T_shadow p r t s * (pauliVec k ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V_depol p =
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ J_shadow_pauli p r t s k) * V_depol p := by
  set V := V_depol p
  set U1 := U1_depol p
  set a := depolA p
  set b := depolB p
  set η := depolEta p
  have ha : 0 ≤ a := by unfold a depolA; linarith
  have hb : 0 < b := by unfold b depolB; linarith
  have hOV := V_depol_pauli_overlap hp0.le hp1 k
  have hOU := U1_depol_pauli_overlap hp0.le hp1 k
  set h := r * η - 4 * Real.sqrt (a * b / 3) * t
  -- Simplify LHS using `V† (σ_k ⊗ I) V = η σ_k` and `U1† (σ_k ⊗ I) V = -4 √(ab/3) σ_k`!
  have hLHS : T_shadow p r t s * (pauliVec k ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V =
      ((η * (1 - s) : ℝ) : ℂ) • (V * pauliVec k) +
      ((h + 4 * Real.sqrt (a * b / 3) * s : ℝ) : ℂ) • (U1 * pauliVec k) +
      (s : ℂ) • ((pauliVec k ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V) := by
    unfold T_shadow
    have h1 : (V_depol p * (V_depol p)ᴴ) * (pauliVec k ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V =
        (η : ℂ) • (V * pauliVec k) := by
      calc (V * Vᴴ) * (pauliVec k ⊗ₖ 1) * V
          = V * (Vᴴ * (pauliVec k ⊗ₖ 1) * V) := by simp only [Matrix.mul_assoc]
        _ = V * ((η : ℂ) • pauliVec k) := by rw [hOV]
        _ = (η : ℂ) • (V * pauliVec k) := by rw [Matrix.mul_smul]
    have h2 : (U1_depol p * (V_depol p)ᴴ) * (pauliVec k ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V =
        (η : ℂ) • (U1 * pauliVec k) := by
      calc (U1 * Vᴴ) * (pauliVec k ⊗ₖ 1) * V
          = U1 * (Vᴴ * (pauliVec k ⊗ₖ 1) * V) := by simp only [Matrix.mul_assoc]
        _ = U1 * ((η : ℂ) • pauliVec k) := by rw [hOV]
        _ = (η : ℂ) • (U1 * pauliVec k) := by rw [Matrix.mul_smul]
    have h3 : (U1_depol p * (U1_depol p)ᴴ) * (pauliVec k ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V =
        ((-4 * Real.sqrt (a * b / 3) : ℝ) : ℂ) • (U1 * pauliVec k) := by
      calc (U1 * U1ᴴ) * (pauliVec k ⊗ₖ 1) * V
          = U1 * (U1ᴴ * (pauliVec k ⊗ₖ 1) * V) := by simp only [Matrix.mul_assoc]
        _ = U1 * (((-4 * Real.sqrt (a * b / 3) : ℝ) : ℂ) • pauliVec k) := by rw [hOU]
        _ = ((-4 * Real.sqrt (a * b / 3) : ℝ) : ℂ) • (U1 * pauliVec k) := by rw [Matrix.mul_smul]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, h1, h2, h3]
    ext p1 p2
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h]
    push_cast; ring
  rw [hLHS]
  -- Algebraic key: from `haff`, `η (1 - s) √a - (h + 4 √(ab/3) s) √(3 b) + s √a` equals `c0 √b`!
  -- And `η (1 - s) √b + (h + 4 √(ab/3) s) √(a/3) + s √b` equals `c0 √a`!
  -- And `η (1 - s) √b + (h + 4 √(ab/3) s) √(a/3) - s √b` equals `c1 √b`!
  -- Wait: let's check the 3 scalar identities on `ℝ` once!
  set c0 : ℝ := Real.sqrt (a / b) * η - Real.sqrt 3 * h
  set c1 : ℝ := η - 2 / 3 * s + h * Real.sqrt (a / (3 * b))
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqA : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hsqB : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  have hab3 : Real.sqrt (a * b / 3) = Real.sqrt a * Real.sqrt b / Real.sqrt 3 := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul ha]
  have h3b : Real.sqrt (3 * b) = Real.sqrt 3 * Real.sqrt b := Real.sqrt_mul (by norm_num) b
  have ha3 : Real.sqrt (a / 3) = Real.sqrt a / Real.sqrt 3 := Real.sqrt_div ha 3
  have hab_div : Real.sqrt (a / b) = Real.sqrt a / Real.sqrt b := Real.sqrt_div ha b
  have ha3b : Real.sqrt (a / (3 * b)) = Real.sqrt a / (Real.sqrt 3 * Real.sqrt b) := by
    rw [Real.sqrt_div ha, Real.sqrt_mul (by norm_num)]
  have h3ab : Real.sqrt (3 * a / b) = Real.sqrt 3 * Real.sqrt a / Real.sqrt b := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
  have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hb_ne : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have haff' : 4 * b * s - 16 * a * b * t + 4 * Real.sqrt 3 * Real.sqrt a * Real.sqrt b * η * r = 3 * η ^ 2 := by
    have h0 := haff
    unfold shadowD at h0
    rw [h3ab] at h0
    have hmul : (s - 4 * a * t + Real.sqrt 3 * Real.sqrt a / Real.sqrt b * η * r) * (4 * b) = 3 * η ^ 2 := by
      rw [h0]; change 3 * η ^ 2 / (4 * b) * (4 * b) = 3 * η ^ 2; field_simp [hb.ne']
    have hmul2 : (s - 4 * a * t) * (4 * b) + 4 * Real.sqrt 3 * Real.sqrt a * Real.sqrt b * η * r = 3 * η ^ 2 := by
      rw [← hmul]
      field_simp [hb_ne]
      ring_nf
      rw [hsqB]
    linarith
  have hid1 : η * (1 - s) * Real.sqrt a - (h + 4 * Real.sqrt (a * b / 3) * s) * Real.sqrt (3 * b) + s * Real.sqrt a =
      c0 * Real.sqrt b := by
    unfold c0 h
    rw [hab3, h3b, hab_div]
    field_simp [h3_ne, hb_ne]
    ring_nf
    rw [hsqB]
    unfold η b depolEta depolB; ring
  have hid2 : η * (1 - s) * Real.sqrt b + (h + 4 * Real.sqrt (a * b / 3) * s) * Real.sqrt (a / 3) + s * Real.sqrt b =
      c0 * Real.sqrt a := by
    unfold c0 h
    rw [hab3, ha3, hab_div]
    field_simp [h3_ne, hb_ne]
    have hpow3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq3]
    have ha_eq : a = 1 - 3 * b := by unfold a b depolA depolB; ring
    have hη_eq : η = a - b := by unfold η a b depolEta depolA depolB; ring
    have h1η : 1 - η = 4 * b := by unfold η b depolEta depolB; ring
    -- Reduce powers of `√3, √a, √b` using `hsq3, hsqA, hsqB` and finish with `haff'`!
    calc _ = 3 * b * η * (1 - s) + 3 * b * s + 4 * a * b * s +
            Real.sqrt 3 * Real.sqrt a * Real.sqrt b * η * r - 4 * a * b * t := by
          ring_nf; rw [hsq3, hsqA, hsqB]; ring
      _ = 3 * a * η - 3 * Real.sqrt 3 * Real.sqrt a * Real.sqrt b * η * r + 12 * a * b * t := by
          linear_combination haff' + 3 * η * hη_eq + 3 * b * s * h1η + 4 * b * s * ha_eq
      _ = _ := by
          ring_nf; rw [hpow3, hsq3, hsqA, hsqB]; ring
  have hid3 : η * (1 - s) * Real.sqrt b + (h + 4 * Real.sqrt (a * b / 3) * s) * Real.sqrt (a / 3) - s * Real.sqrt b =
      c1 * Real.sqrt b := by
    unfold c1 h
    rw [hab3, ha3, ha3b]
    field_simp [h3_ne, hb_ne]
    ring_nf
    rw [hsqA, hsq3]
    unfold η a depolEta depolA; ring
  -- Now finish the matrix equality entrywise for `k ∈ {0, 1, 2}`!
  -- Express `hid1, hid2, hid3` in `ℂ` and close all 16 entries by `fin_cases`!
  have hid1C : ((η * (1 - s) : ℝ) : ℂ) * (Real.sqrt a : ℂ) -
      ((h + 4 * Real.sqrt (a * b / 3) * s : ℝ) : ℂ) * (Real.sqrt (3 * b) : ℂ) +
      (s : ℂ) * (Real.sqrt a : ℂ) = (c0 : ℂ) * (Real.sqrt b : ℂ) := by exact_mod_cast hid1
  have hid2C : ((η * (1 - s) : ℝ) : ℂ) * (Real.sqrt b : ℂ) +
      ((h + 4 * Real.sqrt (a * b / 3) * s : ℝ) : ℂ) * (Real.sqrt (a / 3) : ℂ) +
      (s : ℂ) * (Real.sqrt b : ℂ) = (c0 : ℂ) * (Real.sqrt a : ℂ) := by exact_mod_cast hid2
  have hid3C : ((η * (1 - s) : ℝ) : ℂ) * (Real.sqrt b : ℂ) +
      ((h + 4 * Real.sqrt (a * b / 3) * s : ℝ) : ℂ) * (Real.sqrt (a / 3) : ℂ) -
      (s : ℂ) * (Real.sqrt b : ℂ) = (c1 : ℂ) * (Real.sqrt b : ℂ) := by exact_mod_cast hid3
  have hab_nn : 0 ≤ depolA p * depolB p := mul_nonneg ha hb.le
  simp only [c0, c1, h, a, b, η, Real.sqrt_div hab_nn, Real.sqrt_div ha,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)] at hid1C hid2C hid3C
  push_cast at hid1C hid2C hid3C
  ext ⟨bi, e⟩ ai
  fin_cases k <;> fin_cases bi <;> fin_cases e <;> fin_cases ai <;>
    simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four,
      Matrix.kroneckerMap_apply, Matrix.one_apply, J_shadow_pauli, pauliVec,
      V, U1, V_depol, U1_depol, Matrix.of_apply, pauliI, pauliX, pauliY, pauliZ,
      a, b, η, h, Real.sqrt_div ha] <;>
    (try (ring_nf; simp only [Complex.I_sq])) <;>
    (try linear_combination hid1C) <;>
    (try linear_combination -hid1C) <;>
    (try linear_combination Complex.I * hid1C) <;>
    (try linear_combination -Complex.I * hid1C) <;>
    (try linear_combination hid2C) <;>
    (try linear_combination -hid2C) <;>
    (try linear_combination Complex.I * hid2C) <;>
    (try linear_combination -Complex.I * hid2C) <;>
    (try linear_combination hid3C) <;>
    (try linear_combination -hid3C) <;>
    (try linear_combination Complex.I * hid3C) <;>
    (try linear_combination -Complex.I * hid3C)

private theorem satisfiesLiftConstraints_T_shadow_up_to_one {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) {r t s : ℝ} (h_endpoint : p = 1 → r = 0)
    (haff : s - 4 * depolA p * t + Real.sqrt (3 * depolA p / depolB p) * depolEta p * r = shadowD p) :
    SatisfiesLiftConstraints (V_depol p) (T_shadow p r t s) (J_shadow p r t s) := by
  refine ⟨fun Y => ?_, fun Y => ?_⟩
  · -- Expand `Y` in the Pauli basis `{I, X, Y, Z}` and apply `T_shadow_constraint_I` / `T_shadow_constraint_pauli`!
    set c0 : ℂ := ((1 / 2 : ℝ) : ℂ) * (Y 0 0 + Y 1 1)
    set c1 : ℂ := ((1 / 2 : ℝ) : ℂ) * (Y 0 1 + Y 1 0)
    set c2 : ℂ := ((1 / 2 : ℝ) : ℂ) * (Complex.I * (Y 0 1 - Y 1 0))
    set c3 : ℂ := ((1 / 2 : ℝ) : ℂ) * (Y 0 0 - Y 1 1)
    have hY : Y = c0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        c1 • pauliVec 0 + c2 • pauliVec 1 + c3 • pauliVec 2 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (apply Complex.ext <;>
          simp [c0, c1, c2, c3, pauliVec, pauliX, pauliY, pauliZ] <;> ring)
    have hI :
        T_shadow p r t s * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V_depol p =
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ J_shadow_I p r) * V_depol p := by
      rcases hp1.lt_or_eq with hlt | heq
      · exact T_shadow_constraint_I hp0 hlt r t s
      · have hr := h_endpoint heq
        have hJ : J_shadow_I p 0 = 1 := by simp [J_shadow_I]
        have hVV := V_depol_isometry hp0.le hp1
        have hUV := U1_depol_orth_V hp0.le hp1
        rw [hr, hJ, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
        unfold T_shadow
        simp [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, hVV, hUV]
    have h0 := T_shadow_constraint_pauli hp0 hp1 haff 0
    have h1 := T_shadow_constraint_pauli hp0 hp1 haff 1
    have h2 := T_shadow_constraint_pauli hp0 hp1 haff 2
    rw [show J_shadow p r t s Y = c0 • J_shadow_I p r + c1 • J_shadow_pauli p r t s 0 +
        c2 • J_shadow_pauli p r t s 1 + c3 • J_shadow_pauli p r t s 2 from rfl]
    conv_lhs => rw [hY]
    simp only [Matrix.add_kronecker, Matrix.smul_kronecker,
      Matrix.kronecker_add, Matrix.kronecker_smul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hI, h0, h1, h2]
  · rw [V_depol_conj_mul_T_shadow hp0.le hp1]

/-- The affine constraint implies the full lift constraints on the interior noise interval. -/
theorem satisfiesLiftConstraints_T_shadow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {r t s : ℝ}
    (haff : s - 4 * depolA p * t + Real.sqrt (3 * depolA p / depolB p) * depolEta p * r = shadowD p) :
    SatisfiesLiftConstraints (V_depol p) (T_shadow p r t s) (J_shadow p r t s) :=
  satisfiesLiftConstraints_T_shadow_up_to_one hp0 hp1.le (fun h => (hp1.ne h).elim) haff

/-- **Theorem 4 Upper Bound (`p ∈ [1/4, 1)`)**:
There exists a Hermiticity-preserving lift `(T, J)` satisfying `SatisfiesLiftConstraints (V_depol p) T J`
and `OpNormLe T 1`. -/
theorem thm_shadowing_upper_ge_quarter {p : ℝ} (hp14 : 1 / 4 ≤ p) (hp1 : p < 1) :
    ∃ (T : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ)
      (J : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ),
      IsHermitianPreserving J ∧ SatisfiesLiftConstraints (V_depol p) T J ∧ OpNormLe T 1 := by
  have hfeas := thm_shadowing_part1_feasible hp14 hp1
  dsimp only at hfeas
  obtain ⟨hs, ht, haff⟩ := hfeas
  set s := min 1 (shadowD p)
  set t := (s - shadowD p) / (4 * depolA p)
  refine ⟨T_shadow p 0 t s, J_shadow p 0 t s, J_shadow_hermiticity_preserving p 0 t s,
    satisfiesLiftConstraints_T_shadow (by linarith) hp1 haff,
    opNormLe_T_shadow (by linarith) hp1.le (by norm_num) hs fun x y => ?_⟩
  have ht2 : t ^ 2 ≤ 1 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
  nlinarith [sq_nonneg y]

/-- The explicit lift is feasible with unit norm throughout the closed interval `[1/4, 1]`. -/
theorem thm_shadowing_upper_closed_ge_quarter {p : ℝ} (hp14 : 1 / 4 ≤ p) (hp1 : p ≤ 1) :
    ∃ (T : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ)
      (J : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ),
      IsHermitianPreserving J ∧ SatisfiesLiftConstraints (V_depol p) T J ∧ OpNormLe T 1 := by
  rcases hp1.lt_or_eq with hlt | rfl
  · exact thm_shadowing_upper_ge_quarter hp14 hlt
  · have haff : (1 / 4 : ℝ) - 4 * depolA 1 * 0 +
        Real.sqrt (3 * depolA 1 / depolB 1) * depolEta 1 * 0 = shadowD 1 := by
      norm_num [shadowD, depolEta, depolB]
    refine ⟨T_shadow 1 0 0 (1 / 4), J_shadow 1 0 0 (1 / 4),
      J_shadow_hermiticity_preserving _ _ _ _,
      satisfiesLiftConstraints_T_shadow_up_to_one zero_lt_one le_rfl (fun _ => rfl) haff,
      opNormLe_T_shadow (p := 1) zero_le_one le_rfl zero_le_one (by norm_num) ?_⟩
    intro x y
    simpa using le_add_of_nonneg_right (a := x ^ 2) (sq_nonneg y)

/-- **Theorem 4 Upper Bound (`p ∈ (0, 1/4)`)**:
There exists a Hermiticity-preserving lift `(T, J)` satisfying `SatisfiesLiftConstraints (V_depol p) T J`
and `OpNormLe T (tStarClosed p)`. -/
theorem thm_shadowing_upper_lt_quarter {p : ℝ} (hp0 : 0 < p) (hp14 : p < 1 / 4) :
    ∃ (T : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ)
      (J : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ),
      IsHermitianPreserving J ∧ SatisfiesLiftConstraints (V_depol p) T J ∧ OpNormLe T (tStarClosed p) := by
  obtain ⟨hu1, hphi, _⟩ := thm_shadowing_tStar_unique hp0 hp14
  set u := tStarClosed p
  set a := depolA p
  set b := depolB p
  set η := depolEta p
  set d := shadowD p
  have ha : 0 < a := by unfold a depolA; linarith
  have hb : 0 < b := by unfold b depolB; linarith
  have hη : 0 < η := by unfold η depolEta; linarith
  have hd : 0 < d := by unfold d shadowD; positivity
  set R := Real.sqrt ((16 * a ^ 2 + 4 * a * d) * u ^ 2 - 4 * a * d)
  have hu2_1 : 0 < u ^ 2 - 1 := by nlinarith
  have hrad_pos : 0 < (16 * a ^ 2 + 4 * a * d) * u ^ 2 - 4 * a * d := by
    have h1 : 0 < 16 * a ^ 2 * u ^ 2 := by positivity
    have h2 : 0 < 4 * a * d * (u ^ 2 - 1) := by positivity
    linarith
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hrad_pos
  have hR_sq : R ^ 2 = (16 * a ^ 2 + 4 * a * d) * u ^ 2 - 4 * a * d := Real.sq_sqrt hrad_pos.le
  set r := Real.sqrt (3 * a / b) * η * (u ^ 2 - 1) / R
  set t := -(4 * a * u ^ 2) / R
  set s := u
  have hsq3ab : (Real.sqrt (3 * a / b) * η) ^ 2 = 4 * a * d := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    change 3 * a / b * depolEta p ^ 2 = 4 * a * (3 * depolEta p ^ 2 / (4 * b))
    field_simp [hb.ne']
  have haff : s - 4 * a * t + Real.sqrt (3 * a / b) * η * r = d := by
    have hphi' : u + R = d := hphi
    have hcalc : s - 4 * a * t + Real.sqrt (3 * a / b) * η * r =
        u + (16 * a ^ 2 * u ^ 2 + (Real.sqrt (3 * a / b) * η) ^ 2 * (u ^ 2 - 1)) / R := by
      unfold s t r; field_simp [hR_pos.ne']; ring
    rw [hcalc, hsq3ab]
    have hnum : 16 * a ^ 2 * u ^ 2 + 4 * a * d * (u ^ 2 - 1) = R ^ 2 := by linarith
    rw [hnum, sq, mul_div_cancel_right₀ R hR_pos.ne', hphi']
  have hM : ∀ x y : ℝ, x ^ 2 + (r * x + t * y) ^ 2 ≤ u ^ 2 * (x ^ 2 + y ^ 2) := by
    intro x y
    have hell : r ^ 2 / (u ^ 2 - 1) + t ^ 2 / u ^ 2 = 1 := by
      have hr2 : r ^ 2 / (u ^ 2 - 1) = 4 * a * d * (u ^ 2 - 1) / R ^ 2 := by
        unfold r
        rw [div_pow, mul_pow, hsq3ab]
        field_simp [hR_pos.ne', hu2_1.ne']
      have ht2 : t ^ 2 / u ^ 2 = 16 * a ^ 2 * u ^ 2 / R ^ 2 := by
        unfold t
        field_simp [hR_pos.ne', (by linarith : u ≠ 0)]
        ring
      rw [hr2, ht2, ← add_div,
        show 4 * a * d * (u ^ 2 - 1) + 16 * a ^ 2 * u ^ 2 = R ^ 2 by linarith,
        div_self (pow_ne_zero 2 hR_pos.ne')]
    -- Cauchy–Schwarz: `(r x + t y)^2 ≤ (r^2/(u^2 - 1) + t^2/u^2) * ((u^2 - 1) x^2 + u^2 y^2)`!
    have hcs : (r * x + t * y) ^ 2 ≤ (r ^ 2 / (u ^ 2 - 1) + t ^ 2 / u ^ 2) * ((u ^ 2 - 1) * x ^ 2 + u ^ 2 * y ^ 2) := by
      have hpos : 0 < (u ^ 2 - 1) * u ^ 2 := by positivity
      have hmul : 0 ≤ ((r ^ 2 / (u ^ 2 - 1) + t ^ 2 / u ^ 2) * ((u ^ 2 - 1) * x ^ 2 + u ^ 2 * y ^ 2) -
          (r * x + t * y) ^ 2) * ((u ^ 2 - 1) * u ^ 2) := by
        have hid : ((r ^ 2 / (u ^ 2 - 1) + t ^ 2 / u ^ 2) * ((u ^ 2 - 1) * x ^ 2 + u ^ 2 * y ^ 2) -
            (r * x + t * y) ^ 2) * ((u ^ 2 - 1) * u ^ 2) =
            (r * u ^ 2 * y - t * (u ^ 2 - 1) * x) ^ 2 := by
          have hu2_ne : u ^ 2 - 1 ≠ 0 := by nlinarith [hu1]
          have hu_ne : u ≠ 0 := by linarith [hu1]
          field_simp [hu2_ne, hu_ne]; ring
        rw [hid]; exact sq_nonneg _
      nlinarith
    rw [hell, one_mul] at hcs
    linarith
  exact ⟨T_shadow p r t s, J_shadow p r t s, J_shadow_hermiticity_preserving p r t s,
    satisfiesLiftConstraints_T_shadow hp0 (by linarith) haff,
    opNormLe_T_shadow hp0.le (by linarith) (by linarith) (by simp [s, abs_of_pos (by linarith : 0 < u)]) hM⟩

run_cmd do
  for result in #[``satisfiesLiftConstraints_T_shadow, ``thm_shadowing_upper_closed_ge_quarter,
      ``thm_shadowing_upper_lt_quarter] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

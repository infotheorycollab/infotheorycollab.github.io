import InfoTheory.PaperProofs.PauliHashingGapSupport.UniformBound

/-!
# Theorem 2: Exact Local Exponent for Arbitrary Quantum Side Information

Formalizes Section IV (`thm:sharp`) of *"The Hashing Gap of Low-Noise Qubit Pauli Channels"*:
- Unconditional separable two-qubit witness and Gram-matrix identity `Mᴴ M = diag((1-t)p + t p')`,
  giving `S(M Mᴴ) = H((1-t)p + t p')` via `vnEntropyNat_mul_conjTranspose_eq_conjTranspose_mul`.
- Unconditional entropy tangent inequality `H((1-t)p + t p') ≤ H(p) + t D(p' ‖ p)` and
  obstruction lower bound `D_E - D_B ≥ t (1 - t) z ln(1 / t) - t D(p' ‖ p)` (eq. (7)).
- Strict positivity `D_E - D_B > 0` for every fixed `0 < q < 1/2` in BB84.
- Exact asymptotic upper bound `q ln U(q, d(q)) / ln(1/q) → -κ` and matching separable lower bound,
  yielding `lim_{q ↓ 0} q ln Δ(q) / ln(1/q) = -κ` for BB84 (`κ = 1/4`) and fixed full-support
  Pauli rays (`κ = 1 / (4(1 - min_k u_k))`).
-/

open scoped BigOperators Matrix ComplexOrder Topology
open Filter

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-! ### Separable two-qubit witness: exact algebra and obstruction lower bound (eq. (7)) -/

/-- The smaller root `x ∈ [0, 1/2]` of `x (1 - x) = t (1 - t) z`. -/
def witnessX (t z : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 4 * t * (1 - t) * z)) / 2

theorem witnessX_mul_one_sub {t z : ℝ} (hdisc : 0 ≤ 1 - 4 * t * (1 - t) * z) :
    witnessX t z * (1 - witnessX t z) = t * (1 - t) * z := by
  unfold witnessX
  have hsq : Real.sqrt (1 - 4 * t * (1 - t) * z) ^ 2 = 1 - 4 * t * (1 - t) * z :=
    Real.sq_sqrt hdisc
  nlinarith

theorem witnessX_bounds {t z : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    t * (1 - t) * z ≤ witnessX t z ∧ witnessX t z ≤ t ∧ witnessX t z ≤ 1 / 2 := by
  have h4t : 4 * t * (1 - t) ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * t)]
  have hdisc : 0 ≤ 1 - 4 * t * (1 - t) * z := by nlinarith [mul_nonneg ht0 (show 0 ≤ 1 - t by linarith)]
  have hsqrt_le1 : Real.sqrt (1 - 4 * t * (1 - t) * z) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith [mul_nonneg ht0 (show 0 ≤ 1 - t by linarith)]
  have hsqrt_ge : 1 - 2 * t ≤ Real.sqrt (1 - 4 * t * (1 - t) * z) := by
    rw [Real.le_sqrt (by linarith) hdisc]
    have h1 : (1 - 2 * t) ^ 2 = 1 - 4 * t * (1 - t) := by ring
    nlinarith [mul_nonneg ht0 (show 0 ≤ 1 - t by linarith)]
  have hwx_nn : 0 ≤ witnessX t z := by unfold witnessX; linarith
  have hwx_le_half : witnessX t z ≤ 1 / 2 := by
    unfold witnessX; linarith [Real.sqrt_nonneg (1 - 4 * t * (1 - t) * z)]
  have hwx_le_t : witnessX t z ≤ t := by unfold witnessX; linarith
  have hwx_ge : t * (1 - t) * z ≤ witnessX t z := by
    have hprod := witnessX_mul_one_sub hdisc
    nlinarith
  exact ⟨hwx_ge, hwx_le_t, hwx_le_half⟩

/-- `h(x) ≥ t (1 - t) z ln(1 / t)` for `x = witnessX t z`, `0 < t < 1/2`, `0 < z ≤ 1`. -/
theorem binEntNat_witnessX_ge {t z : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2)
    (hz0 : 0 < z) (hz1 : z ≤ 1) :
    t * (1 - t) * z * Real.log (1 / t) ≤ binEntNat (witnessX t z) := by
  obtain ⟨hx_ge, hx_le_t, hx_le_half⟩ := witnessX_bounds ht0.le ht1.le hz0.le hz1
  have hx_pos : 0 < witnessX t z := lt_of_lt_of_le (mul_pos (mul_pos ht0 (by linarith)) hz0) hx_ge
  have h1x_pos : 0 < 1 - witnessX t z := by linarith
  have h1x_le1 : 1 - witnessX t z ≤ 1 := by linarith
  have hterm2_nn : 0 ≤ -((1 - witnessX t z) * Real.log (1 - witnessX t z)) := by
    have hlog := Real.log_nonpos h1x_pos.le h1x_le1
    nlinarith
  have hlog_ge : Real.log (1 / t) ≤ -Real.log (witnessX t z) := by
    rw [one_div, Real.log_inv]
    linarith [Real.log_le_log hx_pos hx_le_t]
  have hlog_nn : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by rw [one_le_div ht0]; linarith)
  unfold binEntNat
  have h1 : witnessX t z * Real.log (1 / t) ≤ -(witnessX t z * Real.log (witnessX t z)) := by
    nlinarith
  have h2 : t * (1 - t) * z * Real.log (1 / t) ≤ witnessX t z * Real.log (1 / t) :=
    mul_le_mul_of_nonneg_right hx_ge hlog_nn
  linarith

/-- Shifted Pauli law `p'_i = p_{i + k}` has the same Shannon entropy as `p`. -/
theorem shannonEntNat_pauliXor (p : Fin 4 → ℝ) (k : Fin 4) :
    shannonEntNat (fun i => p (pauliXor i k)) = shannonEntNat p := by
  unfold shannonEntNat
  refine Fintype.sum_equiv
    { toFun := fun i => pauliXor i k
      invFun := fun i => pauliXor i k
      left_inv := fun i => by fin_cases i <;> fin_cases k <;> decide
      right_inv := fun i => by fin_cases i <;> fin_cases k <;> decide }
    _ _ (fun _ => rfl)

/-- Entropy tangent upper bound: for any full-support probability law `p` and shifted law `p'`,
`H((1 - t) p + t p') ≤ H(p) + t D(p' ‖ p)` for all `t ∈ [0, 1]`. -/
theorem shannonEntNat_mix_le_tangent {p : Fin 4 → ℝ} (hp : ∀ i, 0 < p i)
    (hsum : ∑ i : Fin 4, p i = 1) (k : Fin 4) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let p' : Fin 4 → ℝ := fun i => p (pauliXor i k)
    shannonEntNat (fun i => (1 - t) * p i + t * p' i) ≤
      shannonEntNat p + t * klDivNat p' p := by
  intro p'
  have hp'_pos : ∀ i, 0 < p' i := fun i => hp (pauliXor i k)
  have hp'_sum : ∑ i : Fin 4, p' i = 1 := by
    have := Fintype.sum_equiv
      { toFun := fun i => pauliXor i k
        invFun := fun i => pauliXor i k
        left_inv := fun i => by fin_cases i <;> fin_cases k <;> decide
        right_inv := fun i => by fin_cases i <;> fin_cases k <;> decide }
      p' p (fun _ => rfl)
    rw [this, hsum]
  have hH_eq : shannonEntNat p' = shannonEntNat p := shannonEntNat_pauliXor p k
  have hterm : ∀ i : Fin 4,
      let m := (1 - t) * p i + t * p' i;
      -(m * Real.log m) - (-(1 - t) * (p i * Real.log (p i)) - t * (p' i * Real.log (p' i)) +
        t * (p' i * Real.log (p' i / p i))) ≤ p i - m := by
    intro i
    dsimp only
    set m := (1 - t) * p i + t * p' i
    have hm_pos : 0 < m := by
      by_cases h0 : t = 0
      · subst h0; simp [m, hp i]
      · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
        have h1 : 0 ≤ (1 - t) * p i := mul_nonneg (by linarith) (hp i).le
        have h2 : 0 < t * p' i := mul_pos htpos (hp'_pos i)
        linarith
    have hlog_div1 : Real.log (p' i / p i) = Real.log (p' i) - Real.log (p i) :=
      Real.log_div (hp'_pos i).ne' (hp i).ne'
    have hlog_div2 : Real.log (p i / m) = Real.log (p i) - Real.log m :=
      Real.log_div (hp i).ne' hm_pos.ne'
    have hgibbs : Real.log (p i / m) ≤ p i / m - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (hp i) hm_pos)
    have hmul := mul_le_mul_of_nonneg_left hgibbs hm_pos.le
    have hcancel : m * (p i / m - 1) = p i - m := by field_simp [hm_pos.ne']
    rw [hlog_div1]
    have hlhs :
        -(m * Real.log m) - (-(1 - t) * (p i * Real.log (p i)) - t * (p' i * Real.log (p' i)) +
          t * (p' i * (Real.log (p' i) - Real.log (p i)))) =
        m * (Real.log (p i) - Real.log m) := by
      change -(m * Real.log m) - _ = _
      have hm_def : m = (1 - t) * p i + t * p' i := rfl
      rw [hm_def]; ring
    rw [hlhs, ← hlog_div2, ← hcancel]
    exact hmul
  have hsum_le :
      shannonEntNat (fun i => (1 - t) * p i + t * p' i) -
        ((1 - t) * shannonEntNat p + t * shannonEntNat p' + t * klDivNat p' p) ≤ 0 := by
    have hrew :
        shannonEntNat (fun i => (1 - t) * p i + t * p' i) -
          ((1 - t) * shannonEntNat p + t * shannonEntNat p' + t * klDivNat p' p) =
        ∑ i : Fin 4,
          let m := (1 - t) * p i + t * p' i;
          -(m * Real.log m) - (-(1 - t) * (p i * Real.log (p i)) - t * (p' i * Real.log (p' i)) +
            t * (p' i * Real.log (p' i / p i))) := by
      unfold shannonEntNat klDivNat
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew]
    calc ∑ i : Fin 4, _
        ≤ ∑ i : Fin 4, (p i - ((1 - t) * p i + t * p' i)) := Finset.sum_le_sum fun i _ => hterm i
      _ = (∑ i : Fin 4, p i) - ((1 - t) * (∑ i : Fin 4, p i) + t * (∑ i : Fin 4, p' i)) := by
          simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 0 := by rw [hsum, hp'_sum]; ring
  rw [hH_eq] at hsum_le
  linarith

/-- The 4×4 Hermitian phased permutation `(U_k)_{ij} = Tr(P_j P_i P_k) / 2` (Section IV). -/
def pauliPhasePerm (k : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => ((1 / 2 : ℝ) : ℂ) * (pauliMat j * pauliMat i * pauliMat k).trace

private theorem pauliPhasePerm_explicit (k : Fin 4) :
    (k = 0 → pauliPhasePerm k = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]) ∧
    (k = 1 → pauliPhasePerm k = !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, Complex.I; 0, 0, -Complex.I, 0]) ∧
    (k = 2 → pauliPhasePerm k = !![0, 0, 1, 0; 0, 0, 0, -Complex.I; 1, 0, 0, 0; 0, Complex.I, 0, 0]) ∧
    (k = 3 → pauliPhasePerm k = !![0, 0, 0, 1; 0, 0, Complex.I, 0; 0, -Complex.I, 0, 0; 1, 0, 0, 0]) := by
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_⟩ <;> subst hk <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
    · simp [pauliPhasePerm, pauliMat, pauliI, pauliX, pauliY, pauliZ,
        Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply] <;> ring

theorem pauliPhasePerm_conjTranspose_mul_diag (k : Fin 4) (p : Fin 4 → ℝ) :
    (pauliPhasePerm k)ᴴ * Matrix.diagonal (fun i => (p i : ℂ)) * pauliPhasePerm k =
      Matrix.diagonal (fun i => (p (pauliXor i k) : ℂ)) := by
  have hexp := pauliPhasePerm_explicit k
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · rw [hexp.1 rfl]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_four, pauliXor]
  · rw [hexp.2.1 rfl]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_four, pauliXor] <;>
      (ring_nf; simp [Complex.I_sq])
  · rw [hexp.2.2.1 rfl]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_four, pauliXor] <;>
      (ring_nf; simp [Complex.I_sq])
  · rw [hexp.2.2.2 rfl]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_four, pauliXor] <;>
      (ring_nf; simp [Complex.I_sq])

/-- The 8×4 matrix `M` in Section IV whose Gram product `Mᴴ M` is `diag((1-t)p + t p')`,
giving `S(M Mᴴ) = H((1-t)p + t p')`. -/
def witnessEnvFactor (p : Fin 4 → ℝ) (k : Fin 4) (t : ℝ) : Matrix (Fin 8) (Fin 4) ℂ :=
  Matrix.of fun r c =>
    if h : r.1 < 4 then
      let i : Fin 4 := ⟨r.1, h⟩
      ((Real.sqrt ((1 - t) * p i) : ℝ) : ℂ) * (if i = c then 1 else 0)
    else
      let i : Fin 4 := ⟨r.1 - 4, by omega⟩
      ((Real.sqrt (t * p i) : ℝ) : ℂ) * pauliPhasePerm k i c

theorem witnessEnvFactor_gram_eq_diag (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i)
    (k : Fin 4) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (witnessEnvFactor p k t)ᴴ * witnessEnvFactor p k t =
      Matrix.diagonal (fun i => (((1 - t) * p i + t * p (pauliXor i k) : ℝ) : ℂ)) := by
  have hU := pauliPhasePerm_conjTranspose_mul_diag k p
  ext a b
  have hUab := congrFun (congrFun hU a) b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply] at hUab ⊢
  rw [Fin.sum_univ_eight]
  simp only [witnessEnvFactor, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (0 : ℕ) < 4 by omega, show (1 : ℕ) < 4 by omega, show (2 : ℕ) < 4 by omega,
    show (3 : ℕ) < 4 by omega, show ¬((4 : ℕ) < 4) by omega, show ¬((5 : ℕ) < 4) by omega,
    show ¬((6 : ℕ) < 4) by omega, show ¬((7 : ℕ) < 4) by omega, ↓reduceDIte]
  have hsq1 : ∀ i : Fin 4,
      (((Real.sqrt ((1 - t) * p i) : ℝ) : ℂ)) * (((Real.sqrt ((1 - t) * p i) : ℝ) : ℂ)) =
        (((1 - t) * p i : ℝ) : ℂ) := by
    intro i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg (by linarith) (hp i))]
  have hsq2 : ∀ i : Fin 4,
      star (((Real.sqrt (t * p i) : ℝ) : ℂ)) * (((Real.sqrt (t * p i) : ℝ) : ℂ)) =
        ((t * p i : ℝ) : ℂ) := by
    intro i
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (mul_nonneg ht0 (hp i))]
  rw [Fin.sum_univ_four] at hUab
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four,
    mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hUab
  have hpart2 :
      star (((Real.sqrt (t * p 0) : ℝ) : ℂ) * pauliPhasePerm k 0 a) *
          (((Real.sqrt (t * p 0) : ℝ) : ℂ) * pauliPhasePerm k 0 b) +
      star (((Real.sqrt (t * p 1) : ℝ) : ℂ) * pauliPhasePerm k 1 a) *
          (((Real.sqrt (t * p 1) : ℝ) : ℂ) * pauliPhasePerm k 1 b) +
      star (((Real.sqrt (t * p 2) : ℝ) : ℂ) * pauliPhasePerm k 2 a) *
          (((Real.sqrt (t * p 2) : ℝ) : ℂ) * pauliPhasePerm k 2 b) +
      star (((Real.sqrt (t * p 3) : ℝ) : ℂ) * pauliPhasePerm k 3 a) *
          (((Real.sqrt (t * p 3) : ℝ) : ℂ) * pauliPhasePerm k 3 b) =
      (t : ℂ) * (if a = b then (p (pauliXor a k) : ℂ) else 0) := by
    have hre : ∀ i : Fin 4,
        star (((Real.sqrt (t * p i) : ℝ) : ℂ) * pauliPhasePerm k i a) *
          (((Real.sqrt (t * p i) : ℝ) : ℂ) * pauliPhasePerm k i b) =
        (t : ℂ) * (star (pauliPhasePerm k i a) * (p i : ℂ) * pauliPhasePerm k i b) := by
      intro i
      rw [star_mul]
      have hs := hsq2 i
      calc star (pauliPhasePerm k i a) * star (((Real.sqrt (t * p i) : ℝ) : ℂ)) *
              (((Real.sqrt (t * p i) : ℝ) : ℂ) * pauliPhasePerm k i b)
          = star (pauliPhasePerm k i a) *
              (star (((Real.sqrt (t * p i) : ℝ) : ℂ)) * (((Real.sqrt (t * p i) : ℝ) : ℂ))) *
              pauliPhasePerm k i b := by ring
        _ = star (pauliPhasePerm k i a) * ((t * p i : ℝ) : ℂ) * pauliPhasePerm k i b := by rw [hs]
        _ = (t : ℂ) * (star (pauliPhasePerm k i a) * (p i : ℂ) * pauliPhasePerm k i b) := by
            push_cast; ring
    rw [hre 0, hre 1, hre 2, hre 3, ← mul_add, ← mul_add, ← mul_add]
    congr 1
  have hpart1 :
      star (((Real.sqrt ((1 - t) * p 0) : ℝ) : ℂ) * (if (0 : Fin 4) = a then 1 else 0)) *
          (((Real.sqrt ((1 - t) * p 0) : ℝ) : ℂ) * (if (0 : Fin 4) = b then 1 else 0)) +
      star (((Real.sqrt ((1 - t) * p 1) : ℝ) : ℂ) * (if (1 : Fin 4) = a then 1 else 0)) *
          (((Real.sqrt ((1 - t) * p 1) : ℝ) : ℂ) * (if (1 : Fin 4) = b then 1 else 0)) +
      star (((Real.sqrt ((1 - t) * p 2) : ℝ) : ℂ) * (if (2 : Fin 4) = a then 1 else 0)) *
          (((Real.sqrt ((1 - t) * p 2) : ℝ) : ℂ) * (if (2 : Fin 4) = b then 1 else 0)) +
      star (((Real.sqrt ((1 - t) * p 3) : ℝ) : ℂ) * (if (3 : Fin 4) = a then 1 else 0)) *
          (((Real.sqrt ((1 - t) * p 3) : ℝ) : ℂ) * (if (3 : Fin 4) = b then 1 else 0)) =
      if a = b then (((1 - t) * p a : ℝ) : ℂ) else 0 := by
    rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl <;>
      simp [hsq1]
  have hsplit : ∀ x0 x1 x2 x3 y0 y1 y2 y3 : ℂ,
      x0 + x1 + x2 + x3 + y0 + y1 + y2 + y3 = (x0 + x1 + x2 + x3) + (y0 + y1 + y2 + y3) := by
    intros; ring
  rw [hsplit]
  change (star (((Real.sqrt ((1 - t) * p 0) : ℝ) : ℂ) * (if (0 : Fin 4) = a then 1 else 0)) *
          (((Real.sqrt ((1 - t) * p 0) : ℝ) : ℂ) * (if (0 : Fin 4) = b then 1 else 0)) +
      star (((Real.sqrt ((1 - t) * p 1) : ℝ) : ℂ) * (if (1 : Fin 4) = a then 1 else 0)) *
          (((Real.sqrt ((1 - t) * p 1) : ℝ) : ℂ) * (if (1 : Fin 4) = b then 1 else 0)) +
      star (((Real.sqrt ((1 - t) * p 2) : ℝ) : ℂ) * (if (2 : Fin 4) = a then 1 else 0)) *
          (((Real.sqrt ((1 - t) * p 2) : ℝ) : ℂ) * (if (2 : Fin 4) = b then 1 else 0)) +
      star (((Real.sqrt ((1 - t) * p 3) : ℝ) : ℂ) * (if (3 : Fin 4) = a then 1 else 0)) *
          (((Real.sqrt ((1 - t) * p 3) : ℝ) : ℂ) * (if (3 : Fin 4) = b then 1 else 0))) +
      (star (((Real.sqrt (t * p 0) : ℝ) : ℂ) * pauliPhasePerm k 0 a) *
          (((Real.sqrt (t * p 0) : ℝ) : ℂ) * pauliPhasePerm k 0 b) +
      star (((Real.sqrt (t * p 1) : ℝ) : ℂ) * pauliPhasePerm k 1 a) *
          (((Real.sqrt (t * p 1) : ℝ) : ℂ) * pauliPhasePerm k 1 b) +
      star (((Real.sqrt (t * p 2) : ℝ) : ℂ) * pauliPhasePerm k 2 a) *
          (((Real.sqrt (t * p 2) : ℝ) : ℂ) * pauliPhasePerm k 2 b) +
      star (((Real.sqrt (t * p 3) : ℝ) : ℂ) * pauliPhasePerm k 3 a) *
          (((Real.sqrt (t * p 3) : ℝ) : ℂ) * pauliPhasePerm k 3 b)) = _
  rw [hpart1, hpart2]
  split_ifs
  · push_cast; ring
  · simp

/-- Exact environment entropy of the separable two-qubit witness:
`S(M Mᴴ) = H((1 - t) p + t p')`. -/
theorem witnessEnv_entropy_eq (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i : Fin 4, p i = 1) (k : Fin 4) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    vnEntropyNat (witnessEnvFactor p k t * (witnessEnvFactor p k t)ᴴ) =
      shannonEntNat (fun i => (1 - t) * p i + t * p (pauliXor i k)) := by
  rw [vnEntropyNat_mul_conjTranspose_eq_conjTranspose_mul,
    witnessEnvFactor_gram_eq_diag p hp k ht0 ht1]
  refine vnEntropyNat_diag _ ?_ ?_
  · intro i; exact add_nonneg (mul_nonneg (by linarith) (hp i)) (mul_nonneg ht0 (hp _))
  · have hsum' : ∑ i : Fin 4, p (pauliXor i k) = 1 := by
      have := Fintype.sum_equiv
        { toFun := fun i => pauliXor i k
          invFun := fun i => pauliXor i k
          left_inv := fun i => by fin_cases i <;> fin_cases k <;> decide
          right_inv := fun i => by fin_cases i <;> fin_cases k <;> decide }
        (fun i => p (pauliXor i k)) p (fun _ => rfl)
      rw [this, hsum]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hsum']; ring

/-- Local gain of the separable two-qubit witness:
`witnessGain p k t = h(x) + H(p) - H((1 - t) p + t p')` (eq. (7)). -/
def witnessGain (p : Fin 4 → ℝ) (k : Fin 4) (t : ℝ) : ℝ :=
  binEntNat (witnessX t (1 - (pauliMultiplier p k) ^ 2)) +
    shannonEntNat p - shannonEntNat (fun i => (1 - t) * p i + t * p (pauliXor i k))

/-- **Obstruction lower bound (eq. (7))**:
`witnessGain p k t ≥ t (1 - t) z ln(1 / t) - t D(p' ‖ p)`. -/
theorem witnessGain_ge_obstruction {p : Fin 4 → ℝ} (hp : ∀ i, 0 < p i)
    (hsum : ∑ i : Fin 4, p i = 1) (k : Fin 4)
    (hz0 : 0 < 1 - (pauliMultiplier p k) ^ 2)
    (hz1 : 1 - (pauliMultiplier p k) ^ 2 ≤ 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    t * (1 - t) * (1 - (pauliMultiplier p k) ^ 2) * Real.log (1 / t) -
      t * klDivNat (fun i => p (pauliXor i k)) p ≤
      witnessGain p k t := by
  have h1 := binEntNat_witnessX_ge ht0 ht1 hz0 hz1
  have h2 := shannonEntNat_mix_le_tangent hp hsum k ht0.le (by linarith)
  unfold witnessGain
  linarith

/-- For every fixed `0 < q < 1/2` in BB84, there exists `t ∈ (0, 1/2)` with `witnessGain > 0`. -/
theorem bb84_witness_pos_all_q {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    ∃ t : ℝ, 0 < t ∧ t < 1 / 2 ∧ 0 < witnessGain (bb84Law q) 1 t := by
  let p := bb84Law q
  let z := 1 - (pauliMultiplier p 1) ^ 2
  have hz_eq : z = 4 * q * (1 - q) := by
    change 1 - (pauliMultiplier (bb84Law q) 1) ^ 2 = 4 * q * (1 - q)
    rw [pauliMultiplier_bb84]; simp [pauliWeight]; ring
  have hz0 : 0 < z := by rw [hz_eq]; nlinarith
  have hz1 : z ≤ 1 := by rw [hz_eq]; nlinarith [sq_nonneg (1 - 2 * q)]
  let D' := klDivNat (fun i => p (pauliXor i 1)) p
  let M := max (Real.log 2 + 1) (2 * (|D'| + 1) / z)
  let t := Real.exp (-M)
  have hM_pos : Real.log 2 < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have ht0 : 0 < t := Real.exp_pos (-M)
  have ht1 : t < 1 / 2 := by
    change Real.exp (-M) < 1 / 2
    rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos M) (by norm_num)]
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ < Real.exp M := Real.exp_lt_exp.mpr hM_pos
  have hlogt : Real.log (1 / t) = M := by
    change Real.log (1 / Real.exp (-M)) = M
    rw [one_div, Real.exp_neg, inv_inv, Real.log_exp]
  have hobs := witnessGain_ge_obstruction (bb84Law_pos hq0 (by linarith)) (bb84Law_sum q) 1
    hz0 hz1 ht0 ht1
  have hMz : 2 * (|D'| + 1) ≤ M * z := by
    have h1 : 2 * (|D'| + 1) / z ≤ M := le_max_right _ _
    exact (div_le_iff₀ hz0).mp h1
  have h1t : 1 / 2 ≤ 1 - t := by linarith
  have hpos : 0 < t * (1 - t) * z * Real.log (1 / t) - t * D' := by
    rw [hlogt]
    have hD : D' ≤ |D'| := le_abs_self D'
    have htz : |D'| + 1 ≤ (1 - t) * (M * z) := by
      have h1 := mul_le_mul h1t hMz (by positivity) (by linarith)
      linarith
    have hrew : t * (1 - t) * z * M - t * D' = t * ((1 - t) * (M * z) - D') := by ring
    rw [hrew]
    exact mul_pos ht0 (by linarith)
  exact ⟨t, ht0, ht1, lt_of_lt_of_le hpos hobs⟩

/-! ### Asymptotic local exponent limits (Theorem 2) -/

/-- Upper asymptotic exponent from Theorem 1:
for `d(q) = 4 * c * q + q^2` with `c > 0`, `q * ln(U(q, d(q))) / ln(1/q) → -1 / (4 * c)` as `q → 0+`. -/
theorem theorem1U_scaled_log_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun q => q * Real.log (theorem1U q (4 * c * q + q ^ 2)) / Real.log (1 / q))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / (4 * c)))) := by
  have hinv_top : Tendsto (fun q : ℝ => 1 / q) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have hlog_top : Tendsto (fun q : ℝ => Real.log (1 / q)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Real.tendsto_log_atTop.comp hinv_top
  -- 1) q / (4*c*q + q^2) → 1 / (4*c)
  have hq_div_d : Tendsto (fun q : ℝ => q / (4 * c * q + q ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (4 * c))) := by
    have h1 : Tendsto (fun q : ℝ => 1 / (4 * c + q)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (4 * c))) := by
      have : Tendsto (fun q : ℝ => 4 * c + q) (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * c + 0)) :=
        tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      rw [add_zero] at this
      exact tendsto_const_nhds.div this (by linarith)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hq0 : q ≠ 0 := (Set.mem_Ioi.mp hq).ne'
    have hd : 4 * c + q ≠ 0 := by linarith [Set.mem_Ioi.mp hq]
    field_simp [hq0, hd]
  -- 2) ln((1-q)/q) / ln(1/q) → 1
  have ha_div_log : Tendsto (fun q : ℝ => Real.log ((1 - q) / q) / Real.log (1 / q))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hlog1q : Tendsto (fun q : ℝ => Real.log (1 - q)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hsub : Tendsto (fun q : ℝ => 1 - q) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      rw [sub_zero] at hsub
      have hlog1 : Tendsto (fun q : ℝ => Real.log (1 - q)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log 1)) :=
        (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hsub
      rwa [Real.log_one] at hlog1
    have hquot : Tendsto (fun q : ℝ => 1 + Real.log (1 - q) / Real.log (1 / q))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 + 0)) :=
      tendsto_const_nhds.add (hlog1q.div_atTop hlog_top)
    rw [add_zero] at hquot
    refine hquot.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with q hq
    have hq0 : 0 < q := hq.1
    have h1q : 0 < 1 - q := by linarith [hq.2]
    have hlog_pos : Real.log (1 / q) ≠ 0 :=
      (Real.log_pos (by rw [one_lt_div hq0]; linarith [hq.2])).ne'
    have hsplit : Real.log ((1 - q) / q) = Real.log (1 - q) + Real.log (1 / q) := by
      rw [Real.log_div h1q.ne' hq0.ne', one_div, Real.log_inv]; ring
    rw [hsplit]
    field_simp [hlog_pos]
    ring
  -- 3) q * ln(4 * (4*c*q + q^2)) / ln(1/q) → 0
  have hterm1 : Tendsto (fun q : ℝ => q * Real.log (4 * (4 * c * q + q ^ 2)) / Real.log (1 / q))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hq_log_q : Tendsto (fun q : ℝ => q * Real.log q) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
    have h4c : Tendsto (fun q : ℝ => q * Real.log (4 * (4 * c + q)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * Real.log (4 * (4 * c + 0)))) := by
      have h1 : Tendsto (fun q : ℝ => 4 * (4 * c + q))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * (4 * c + 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))
      exact (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul
        ((Real.continuousAt_log (by linarith)).tendsto.comp h1)
    rw [zero_mul] at h4c
    have hnum : Tendsto (fun q : ℝ => q * Real.log (4 * (4 * c * q + q ^ 2)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hsum := h4c.add hq_log_q
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hq0 : 0 < q := Set.mem_Ioi.mp hq
      have h4cq : 0 < 4 * (4 * c + q) := by linarith
      have hfac : 4 * (4 * c * q + q ^ 2) = (4 * (4 * c + q)) * q := by ring
      rw [hfac, Real.log_mul h4cq.ne' hq0.ne']; ring
    exact hnum.div_atTop hlog_top
  -- 4) q / ln(1/q) → 0 and 5 * q / (d * ln(1/q)) → 0
  have hterm2 : Tendsto (fun q : ℝ => q / Real.log (1 / q))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).div_atTop hlog_top
  have hterm3 : Tendsto (fun q : ℝ => 5 * (q / (4 * c * q + q ^ 2)) / Real.log (1 / q))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (tendsto_const_nhds.mul hq_div_d).div_atTop hlog_top
  -- Combine all four terms
  have hmain := ((hterm1.sub hterm2).sub (hq_div_d.mul ha_div_log)).add hterm3
  have hlim : 0 - 0 - 1 / (4 * c) * 1 + 0 = -(1 / (4 * c)) := by ring
  rw [hlim] at hmain
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq0 : 0 < q := Set.mem_Ioi.mp hq
  have hd_pos : 0 < 4 * c * q + q ^ 2 := by positivity
  unfold theorem1U
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  field_simp [hd_pos.ne']
  ring

/-- Lower asymptotic exponent from the separable two-qubit witness:
if `z(q) / q → 4 * c` (`c > 0`) and `D'(q) / ln(1/q) → 1` as `q → 0+`, then for any `ε > 0`,
eventually `-(1 / (4 * c)) - ε ≤ q * ln(witnessGain) / ln(1/q)`. -/
theorem witness_scaled_log_eventually_ge {c : ℝ} (hc : 0 < c)
    (W z D' : ℝ → ℝ)
    (hobs : ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0),
      ∀ t : ℝ, 0 < t → t < 1 / 2 →
        t * (1 - t) * z q * Real.log (1 / t) - t * D' q ≤ W q)
    (hz_lim : Tendsto (fun q => z q / q) (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * c)))
    (hD_lim : Tendsto (fun q => D' q / Real.log (1 / q)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) :
    ∀ ε > 0, ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0),
      -(1 / (4 * c)) - ε ≤ q * Real.log (W q) / Real.log (1 / q) := by
  intro ε hε
  -- Choose δ > 0 so that (1 + δ) / (4 * c) < 1 / (4 * c) + ε / 2
  let δ : ℝ := min 1 (2 * c * ε)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hinv_top : Tendsto (fun q : ℝ => 1 / q) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have hlog_top : Tendsto (fun q : ℝ => Real.log (1 / q)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Real.tendsto_log_atTop.comp hinv_top
  -- Let t(q) = exp(-(1 + δ) * D'(q) / z(q)).
  -- Note (1 + δ) * D'(q) / z(q) = (1 + δ) * (D'(q) / ln(1/q)) / (z(q) / q) * (ln(1/q) / q) → +∞
  have hrat : Tendsto (fun q => (1 + δ) * (D' q / Real.log (1 / q)) / (z q / q))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 + δ) * 1 / (4 * c))) :=
    ((tendsto_const_nhds.mul hD_lim).div hz_lim (by linarith))
  have hrat_lim : (1 + δ) * 1 / (4 * c) < 1 / (4 * c) + ε * 3 / 4 := by
    have hδ_le : δ ≤ 2 * c * ε := min_le_right _ _
    have : (1 + δ) * 1 / (4 * c) - 1 / (4 * c) = δ / (4 * c) := by ring
    have : δ / (4 * c) ≤ ε / 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hlog_div_q : Tendsto (fun q => Real.log (1 / q) / q)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have : Tendsto (fun q => Real.log (1 / q) * (1 / q)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      hlog_top.atTop_mul_atTop₀ hinv_top
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q _
    ring
  have harg_top : Tendsto (fun q => (1 + δ) * D' q / z q)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have hprod := Filter.Tendsto.pos_mul_atTop (by positivity : (0 : ℝ) < (1 + δ) * 1 / (4 * c)) hrat hlog_div_q
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      hlog_top.eventually_gt_atTop 1,
      hz_lim.eventually (Ioi_mem_nhds (by linarith : (0 : ℝ) < 4 * c))] with q hq hlog1 hzq
    have hq0 : q ≠ 0 := (Set.mem_Ioi.mp hq).ne'
    have hlog0 : Real.log (1 / q) ≠ 0 := by linarith
    have hz0 : z q ≠ 0 := by
      have : 0 < z q / q := hzq
      have := mul_pos this (Set.mem_Ioi.mp hq)
      have : z q > 0 := by rwa [div_mul_cancel₀ _ hq0] at this
      exact this.ne'
    field_simp [hq0, hlog0, hz0]
  -- Also q * ln(δ * D'(q) / 2) / ln(1/q) → 0
  have hsmall_term : Tendsto (fun q => q * Real.log (δ * D' q / 2) / Real.log (1 / q))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hD_top : Tendsto D' (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      have := Filter.Tendsto.pos_mul_atTop zero_lt_one hD_lim hlog_top
      refine this.congr' ?_
      filter_upwards [hlog_top.eventually_gt_atTop 1] with q hlog1
      field_simp [show Real.log (1 / q) ≠ 0 by linarith]
    have hdom : Tendsto (fun q : ℝ => q * (δ + 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 : Tendsto (fun q : ℝ => q) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      have h2 := h1.mul (tendsto_const_nhds (x := δ + 1))
      rwa [zero_mul] at h2
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [self_mem_nhdsWithin,
      hlog_top.eventually_gt_atTop 2,
      hD_top.eventually_gt_atTop (2 / δ),
      hD_lim.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with q hq hlog2 hDbig hD2
    have hq0 : 0 < q := Set.mem_Ioi.mp hq
    have h1 : 1 ≤ δ * D' q / 2 := by
      have := mul_lt_mul_of_pos_left hDbig hδ_pos
      have : δ * (2 / δ) = 2 := by field_simp [hδ_pos.ne']
      linarith
    have hlog_nn : 0 ≤ Real.log (δ * D' q / 2) := Real.log_nonneg h1
    have hD_le : D' q ≤ 2 * Real.log (1 / q) := by
      have := (div_lt_iff₀ (by linarith : (0 : ℝ) < Real.log (1 / q))).mp hD2
      linarith
    have hlog_le : Real.log (δ * D' q / 2) ≤ δ * Real.log (1 / q) := by
      have hle : δ * D' q / 2 ≤ δ * Real.log (1 / q) := by nlinarith
      have := Real.log_le_sub_one_of_pos (show 0 < δ * D' q / 2 by linarith)
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg hq0.le hlog_nn) (by linarith))]
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.log (1 / q))]
    nlinarith
  -- Combine all eventually-true bounds
  filter_upwards [self_mem_nhdsWithin, hobs,
    hlog_top.eventually_gt_atTop 2,
    hD_lim.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
    hz_lim.eventually (Ioi_mem_nhds (by linarith : (2 * c : ℝ) < 4 * c)),
    harg_top.eventually_gt_atTop (max (Real.log 2 + 1) (Real.log (2 * (1 + δ) / δ) + 1)),
    hrat.eventually (Iio_mem_nhds hrat_lim),
    hsmall_term.eventually (Ioi_mem_nhds (by linarith : -(ε / 4) < 0))]
    with q hq hobs_q hlog2 hD_ioo hz_gt harg_big hrat_lt hsmall_gt
  have hq0 : 0 < q := Set.mem_Ioi.mp hq
  have hlog_pos : 0 < Real.log (1 / q) := by linarith
  have hD_pos : 0 < D' q := by
    have := (lt_div_iff₀ hlog_pos).mp hD_ioo.1; linarith
  have hz_pos : 0 < z q := by
    have := (lt_div_iff₀ hq0).mp (lt_trans (by linarith : (0 : ℝ) < 2 * c) hz_gt); linarith
  let M := (1 + δ) * D' q / z q
  let t := Real.exp (-M)
  have ht0 : 0 < t := Real.exp_pos (-M)
  have hM_gt_log2 : Real.log 2 < M :=
    lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) harg_big.le)
  have ht1 : t < 1 / 2 := by
    change Real.exp (-M) < 1 / 2
    rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos M) (by norm_num)]
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ < Real.exp M := Real.exp_lt_exp.mpr hM_gt_log2
  have hM_gt_delta : Real.log (2 * (1 + δ) / δ) < M :=
    lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) harg_big.le)
  have ht_small : t < δ / (2 * (1 + δ)) := by
    change Real.exp (-M) < δ / (2 * (1 + δ))
    rw [Real.exp_neg]
    have hpos1 : 0 < 2 * (1 + δ) / δ := by positivity
    have hlt : 2 * (1 + δ) / δ < Real.exp M := by
      calc 2 * (1 + δ) / δ = Real.exp (Real.log (2 * (1 + δ) / δ)) := (Real.exp_log hpos1).symm
        _ < Real.exp M := Real.exp_lt_exp.mpr hM_gt_delta
    have hinv := inv_strictAnti₀ hpos1 hlt
    rwa [inv_div] at hinv
  have hlogt : Real.log (1 / t) = M := by
    change Real.log (1 / Real.exp (-M)) = M
    rw [one_div, Real.exp_neg, inv_inv, Real.log_exp]
  -- W q ≥ t * (1 - t) * z q * M - t * D' q ≥ t * (δ * D' q / 2)
  have hW_ge : t * (δ * D' q / 2) ≤ W q := by
    have h1 := hobs_q t ht0 ht1
    rw [hlogt] at h1
    have hMz : z q * M = (1 + δ) * D' q := by
      unfold M; field_simp [hz_pos.ne']
    have hrew : t * (1 - t) * z q * M - t * D' q = t * ((1 - t) * (1 + δ) - 1) * D' q := by
      calc t * (1 - t) * z q * M - t * D' q
          = t * (1 - t) * (z q * M) - t * D' q := by ring
        _ = t * (1 - t) * ((1 + δ) * D' q) - t * D' q := by rw [hMz]
        _ = t * ((1 - t) * (1 + δ) - 1) * D' q := by ring
    rw [hrew] at h1
    have hbr : δ / 2 ≤ (1 - t) * (1 + δ) - 1 := by
      have : t * (1 + δ) < δ / 2 := by
        have := mul_lt_mul_of_pos_right ht_small (show 0 < 1 + δ by linarith)
        have hcancel : δ / (2 * (1 + δ)) * (1 + δ) = δ / 2 := by field_simp [show 1 + δ ≠ 0 by linarith]
        linarith
      linarith
    have h2 : t * (δ * D' q / 2) ≤ t * ((1 - t) * (1 + δ) - 1) * D' q := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbr ht0.le) hD_pos.le
      linarith
    linarith
  -- Take logarithms
  have hpos_lhs : 0 < t * (δ * D' q / 2) := by positivity
  have hlogW : -M + Real.log (δ * D' q / 2) ≤ Real.log (W q) := by
    have h := Real.log_le_log hpos_lhs hW_ge
    rw [Real.log_mul ht0.ne' (by positivity), show Real.log t = -M from Real.log_exp (-M)] at h
    exact h
  have hqM : q * M / Real.log (1 / q) = (1 + δ) * (D' q / Real.log (1 / q)) / (z q / q) := by
    unfold M; field_simp [hq0.ne', hlog_pos.ne', hz_pos.ne']
  have hscaled : -(q * M / Real.log (1 / q)) + q * Real.log (δ * D' q / 2) / Real.log (1 / q) ≤
      q * Real.log (W q) / Real.log (1 / q) := by
    have h1 := mul_le_mul_of_nonneg_left hlogW hq0.le
    have h2 := div_le_div_of_nonneg_right h1 hlog_pos.le
    have hrew : q * (-M + Real.log (δ * D' q / 2)) / Real.log (1 / q) =
        -(q * M / Real.log (1 / q)) + q * Real.log (δ * D' q / 2) / Real.log (1 / q) := by ring
    rwa [hrew] at h2
  rw [hqM] at hscaled
  linarith

/-- **Theorem 2** (`thm:sharp`, exact local exponent):
If `W(q) ≤ Δ(q) ≤ theorem1U q (4 * c * q + q^2)` near `0+` where `W(q)` satisfies the separable
two-qubit obstruction lower bound with `z(q)/q → 4 c` and `D'(q)/ln(1/q) → 1`, then
`lim_{q ↓ 0} q * ln(Δ(q)) / ln(1/q) = -1 / (4 * c)`. -/
theorem theorem2_sharp_local_limit {c : ℝ} (hc : 0 < c)
    (Δ W z D' : ℝ → ℝ)
    (hlower : ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0), W q ≤ Δ q)
    (hupper : ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0), Δ q ≤ theorem1U q (4 * c * q + q ^ 2))
    (hobs : ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0),
      ∀ t : ℝ, 0 < t → t < 1 / 2 →
        t * (1 - t) * z q * Real.log (1 / t) - t * D' q ≤ W q)
    (hz_lim : Tendsto (fun q => z q / q) (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * c)))
    (hD_lim : Tendsto (fun q => D' q / Real.log (1 / q)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) :
    Tendsto (fun q => q * Real.log (Δ q) / Real.log (1 / q))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / (4 * c)))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hup_lim := theorem1U_scaled_log_tendsto hc
  have hup_ev := (Metric.tendsto_nhds.mp hup_lim) ε hε
  have hlo_ev := witness_scaled_log_eventually_ge hc W z D' hobs hz_lim hD_lim (ε / 2) (by linarith)
  have hinv_top : Tendsto (fun q : ℝ => 1 / q) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have hlog_top : Tendsto (fun q : ℝ => Real.log (1 / q)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Real.tendsto_log_atTop.comp hinv_top
  have hW_pos : ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0), 0 < W q := by
    have hD_lim_ev := hD_lim.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
    have hz_ev := hz_lim.eventually (Ioi_mem_nhds (by linarith : (2 * c : ℝ) < 4 * c))
    filter_upwards [self_mem_nhdsWithin, hobs, hlog_top.eventually_gt_atTop 2, hD_lim_ev, hz_ev]
      with q hq hobs_q hlog2 hD_ioo hz_gt
    have hq0 : 0 < q := Set.mem_Ioi.mp hq
    have hlog_pos : 0 < Real.log (1 / q) := by linarith
    have hD_pos : 0 < D' q := by have := (lt_div_iff₀ hlog_pos).mp hD_ioo.1; linarith
    have hz_pos : 0 < z q := by
      have := (lt_div_iff₀ hq0).mp (lt_trans (by linarith : (0 : ℝ) < 2 * c) hz_gt); linarith
    let M := max (Real.log 2 + 1) (2 * (D' q + 1) / z q)
    let t := Real.exp (-M)
    have ht0 : 0 < t := Real.exp_pos (-M)
    have ht1 : t < 1 / 2 := by
      change Real.exp (-M) < 1 / 2
      rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos M) (by norm_num)]
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ < Real.exp M := Real.exp_lt_exp.mpr (lt_of_lt_of_le (by linarith) (le_max_left _ _))
    have hlogt : Real.log (1 / t) = M := by
      change Real.log (1 / Real.exp (-M)) = M
      rw [one_div, Real.exp_neg, inv_inv, Real.log_exp]
    have h1 := hobs_q t ht0 ht1
    rw [hlogt] at h1
    have hMz : 2 * (D' q + 1) ≤ M * z q := (div_le_iff₀ hz_pos).mp (le_max_right _ _)
    have hpos : 0 < t * (1 - t) * z q * M - t * D' q := by
      have : t * (1 - t) * z q * M - t * D' q = t * ((1 - t) * (M * z q) - D' q) := by ring
      rw [this]
      exact mul_pos ht0 (by nlinarith)
    linarith
  filter_upwards [self_mem_nhdsWithin, hlower, hupper, hup_ev, hlo_ev, hW_pos,
    hlog_top.eventually_gt_atTop 1] with q hq hlo hup hup_e hlo_e hWp hlog1
  have hq0 : 0 < q := Set.mem_Ioi.mp hq
  have hlog_pos : 0 < Real.log (1 / q) := by linarith
  have hΔ_pos : 0 < Δ q := lt_of_lt_of_le hWp hlo
  have hlog_lo : Real.log (W q) ≤ Real.log (Δ q) := Real.log_le_log hWp hlo
  have hlog_up : Real.log (Δ q) ≤ Real.log (theorem1U q (4 * c * q + q ^ 2)) :=
    Real.log_le_log hΔ_pos hup
  have hscale_lo : q * Real.log (W q) / Real.log (1 / q) ≤ q * Real.log (Δ q) / Real.log (1 / q) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_lo hq0.le) hlog_pos.le
  have hscale_up : q * Real.log (Δ q) / Real.log (1 / q) ≤
      q * Real.log (theorem1U q (4 * c * q + q ^ 2)) / Real.log (1 / q) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_up hq0.le) hlog_pos.le
  rw [Real.dist_eq] at hup_e ⊢
  rw [abs_lt] at hup_e ⊢
  constructor <;> linarith

end

end InfoTheory.PaperProofs.PauliHashingGap

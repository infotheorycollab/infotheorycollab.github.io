import InfoTheory.PaperProofs.PauliHashingGapSupport.RecoveryBound

/-!
# Table I and Appendix B: Exact Asymptotic Floor of One-Use Four-Label Complex Flags

Unconditional formalization of Appendix B (and the Table I one-use flag comparison) of
*"The Hashing Gap of Low-Noise Qubit Pauli Channels"*:
- Feasible one-use four-label complex flags (`FeasibleFlags q`) satisfying Kianvash et al.
  [eqs. (37)–(39)]: unit norms `‖φ_i‖ = 1` and `M_{ij} = ±M_{ji}` according to Pauli commutation.
- Eigenvalue entropy sandwich `h(t) ≤ H(λ) ≤ h(t) + t ln 3` and purity bound
  `1 - ∑ λ_i^2 ≤ H(λ)` (`flag_entropy_sandwich`, `one_sub_purity_le_entropy`).
- Explicit feasible flag family (`explicitFlags q`) achieving `t ≤ 2 q^2 + O(q^3)` and
  `S(F) ≤ (4 + o(1)) q^2 ln(1/q)`.
- Exact 4×4 Cauchy–Binet sign-obstruction inequality (`cauchy_binet_two_minors_le_half_impurity`):
  `(1 - Tr(F^2)) / 2 ≥ 2 |M_{0X}|^2 |M_{0Z}|^2`, forcing `t ≥ (2 - o(1)) q^2` and
  `S(F) ≥ (4 - o(1)) q^2 ln(1/q)` for every feasible family with `S(F) = o(q)`.
- Exact asymptotic minimum (`flag_floor_exact_limit`):
  `lim_{q ↓ 0} (inf_{feasible} S(F)) / (q^2 ln(1/q)) = 4`.
-/

open scoped BigOperators Matrix ComplexOrder Topology
open Filter

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-! ### Feasible one-use four-label complex flags -/

/-- A feasible one-use four-label complex flag family for BB84 at flip probability `q`,
satisfying Kianvash et al. [eqs. (37)–(39)]. -/
structure FeasibleFlags (q : ℝ) where
  phi : Fin 4 → Fin 4 → ℂ
  unit_norm : ∀ i : Fin 4, ∑ j : Fin 4, Complex.normSq (phi i j) = 1
  symm_comm : ∀ i j : Fin 4,
    let p := bb84Law q
    let M : Fin 4 → Fin 4 → ℂ := fun a b => ((Real.sqrt (p a) : ℝ) : ℂ) * phi a b
    M i j = if pauliCommute i j then M j i else -(M j i)

/-- The weighted flag matrix `M_{ij} = √(p_i) φ_{ij}`. -/
def FeasibleFlags.M {q : ℝ} (fl : FeasibleFlags q) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => ((Real.sqrt (bb84Law q i) : ℝ) : ℂ) * fl.phi i j

/-- The average flag density matrix `F = ∑_i p_i |φ_i⟩⟨φ_i|`. -/
def FeasibleFlags.flagState {q : ℝ} (fl : FeasibleFlags q) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun a b => ∑ i : Fin 4, (bb84Law q i : ℂ) * fl.phi i a * star (fl.phi i b)

/-! ### Eigenvalue entropy sandwich and purity bound -/

/-- Purity-entropy inequality: for any probability vector `λ` on `Fin 4`,
`1 - ∑ λ_i^2 ≤ H(λ)`. -/
theorem one_sub_purity_le_entropy {lam : Fin 4 → ℝ}
    (hnn : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 4, lam i = 1) :
    1 - ∑ i : Fin 4, lam i ^ 2 ≤ shannonEntNat lam := by
  have hterm : ∀ i : Fin 4, lam i * (1 - lam i) ≤ -(lam i * Real.log (lam i)) := by
    intro i
    by_cases h0 : lam i = 0
    · rw [h0]; simp
    · have hpos : 0 < lam i := lt_of_le_of_ne (hnn i) (Ne.symm h0)
      have h := Real.log_le_sub_one_of_pos hpos
      have hmul := mul_le_mul_of_nonneg_left h hpos.le
      linarith
  have h1 : 1 - ∑ i : Fin 4, lam i ^ 2 = ∑ i : Fin 4, lam i * (1 - lam i) := by
    have : ∑ i : Fin 4, lam i * (1 - lam i) = (∑ i : Fin 4, lam i) - ∑ i : Fin 4, lam i ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, hsum]
  rw [h1]
  exact Finset.sum_le_sum fun i _ => hterm i

/-- Entropy-eigenvalue sandwich for a 4-state spectrum `λ` with leading eigenvalue `λ_{i₀}`
and tail mass `t = 1 - λ_{i₀}`: `h(t) ≤ H(λ) ≤ h(t) + t ln 3` and `(1 - ∑ λ_i^2) / 2 ≤ t`. -/
theorem flag_entropy_sandwich {lam : Fin 4 → ℝ}
    (hnn : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 4, lam i = 1) (i0 : Fin 4) :
    let t := 1 - lam i0
    binEntNat t ≤ shannonEntNat lam ∧
    shannonEntNat lam ≤ binEntNat t + t * Real.log 3 ∧
    (1 - ∑ i : Fin 4, lam i ^ 2) / 2 ≤ t := by
  intro t
  have hlam_le1 : lam i0 ≤ 1 := by
    have : lam i0 ≤ ∑ i : Fin 4, lam i :=
      Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i0)
    linarith
  have ht_nn : 0 ≤ t := sub_nonneg.mpr hlam_le1
  have hrest_sum : ∑ i ∈ Finset.univ.erase i0, lam i = t := by
    have h := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ i0)
    linarith
  have hsplit_ent : shannonEntNat lam =
      -(lam i0 * Real.log (lam i0)) + ∑ i ∈ Finset.univ.erase i0, -(lam i * Real.log (lam i)) := by
    unfold shannonEntNat
    exact (Finset.add_sum_erase Finset.univ (fun i => -(lam i * Real.log (lam i))) (Finset.mem_univ i0)).symm
  have h1t : 1 - t = lam i0 := by unfold t; ring
  refine ⟨?_, ?_, ?_⟩
  · -- Lower bound: h(t) ≤ H(λ)
    rw [hsplit_ent]
    unfold binEntNat
    rw [h1t]
    have hrest_ge : -(t * Real.log t) ≤ ∑ i ∈ Finset.univ.erase i0, -(lam i * Real.log (lam i)) := by
      by_cases ht0 : t = 0
      · rw [ht0]; simp only [zero_mul, neg_zero]
        refine Finset.sum_nonneg fun i hi => ?_
        have hli_le : lam i ≤ 1 := by
          have := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i); linarith
        by_cases h0 : lam i = 0
        · simp [h0]
        · have hpos : 0 < lam i := lt_of_le_of_ne (hnn i) (Ne.symm h0)
          have := Real.log_nonpos (hnn i) hli_le
          nlinarith
      · have htpos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht0)
        calc -(t * Real.log t)
            = ∑ i ∈ Finset.univ.erase i0, -(lam i * Real.log t) := by
              rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hrest_sum]
          _ ≤ ∑ i ∈ Finset.univ.erase i0, -(lam i * Real.log (lam i)) := by
              refine Finset.sum_le_sum fun i hi => ?_
              by_cases h0 : lam i = 0
              · simp [h0]
              · have hpos : 0 < lam i := lt_of_le_of_ne (hnn i) (Ne.symm h0)
                have hle : lam i ≤ t := by
                  rw [← hrest_sum]
                  exact Finset.single_le_sum (fun j _ => hnn j) hi
                have hlog := Real.log_le_log hpos hle
                nlinarith
    linarith
  · -- Upper bound: H(λ) ≤ h(t) + t ln 3
    rw [hsplit_ent]
    unfold binEntNat
    rw [h1t]
    have hrest_le : ∑ i ∈ Finset.univ.erase i0, -(lam i * Real.log (lam i)) ≤
        -(t * Real.log t) + t * Real.log 3 := by
      by_cases ht0 : t = 0
      · have hall0 : ∀ i ∈ Finset.univ.erase i0, lam i = 0 := by
          intro i hi
          have hle : lam i ≤ t := by
            rw [← hrest_sum]
            exact Finset.single_le_sum (fun j _ => hnn j) hi
          linarith [hnn i]
        rw [Finset.sum_eq_zero (fun i hi => by simp [hall0 i hi]), ht0]
        simp
      · have htpos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht0)
        -- Use Gibbs inequality against uniform (t/3) on erase i0 (cardinality 3)
        have hcard : (Finset.univ.erase i0).card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
        have hterm : ∀ i ∈ Finset.univ.erase i0,
            -(lam i * Real.log (lam i)) + lam i * Real.log (t / 3) ≤ t / 3 - lam i := by
          intro i _
          by_cases h0 : lam i = 0
          · simp [h0]; positivity
          · have hpos : 0 < lam i := lt_of_le_of_ne (hnn i) (Ne.symm h0)
            have h := Real.log_le_sub_one_of_pos (div_pos (show 0 < t / 3 by positivity) hpos)
            rw [Real.log_div (by positivity) hpos.ne'] at h
            have hmul := mul_le_mul_of_nonneg_left h hpos.le
            have hcancel : lam i * ((t / 3) / lam i - 1) = t / 3 - lam i := by field_simp [hpos.ne']
            linarith
        have hsum_le := Finset.sum_le_sum hterm
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hrest_sum, Finset.sum_sub_distrib,
          Finset.sum_const, hcard, hrest_sum] at hsum_le
        simp only [nsmul_eq_mul, Nat.cast_ofNat] at hsum_le
        rw [Real.log_div htpos.ne' (by norm_num)] at hsum_le
        linarith
    linarith
  · -- Impurity bound: (1 - ∑ λ_i^2) / 2 ≤ t
    have hsq : lam i0 ^ 2 ≤ ∑ i : Fin 4, lam i ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (lam i)) (Finset.mem_univ i0)
    have : 1 - lam i0 ^ 2 = 2 * t - t ^ 2 := by unfold t; ring
    nlinarith [sq_nonneg t]

/-! ### Explicit feasible flag family (Appendix B, lines 424–430) -/

/-- Explicit feasible flag family for `0 < q < 1/4` achieving `t ≤ 2 q^2 + O(q^3)`. -/
def explicitFlags {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 4) : FeasibleFlags q where
  phi := fun i j =>
    let b := q / (1 - q)
    match i.1, j.1 with
    | 0, 0 => ((Real.sqrt (1 - 2 * q - b ^ 2) : ℝ) : ℂ)
    | 0, 1 => ((Real.sqrt q : ℝ) : ℂ)
    | 0, 2 => ((Real.sqrt q : ℝ) : ℂ)
    | 0, 3 => (b : ℂ)
    | 1, 0 => ((Real.sqrt (1 - q) : ℝ) : ℂ)
    | 1, 1 => ((Real.sqrt q : ℝ) : ℂ)
    | 2, 0 => ((Real.sqrt (1 - q) : ℝ) : ℂ)
    | 2, 2 => ((Real.sqrt q : ℝ) : ℂ)
    | 3, 0 => 1
    | _, _ => 0
  unit_norm := by
    intro i
    have h1q : 0 < 1 - q := by linarith
    have hb_le : (q / (1 - q)) ^ 2 ≤ 1 / 9 := by
      have h : q / (1 - q) ≤ 1 / 3 := by rw [div_le_iff₀ h1q]; linarith
      have h0 : 0 ≤ q / (1 - q) := div_nonneg hq0.le h1q.le
      have hsq := pow_le_pow_left₀ h0 h 2
      norm_num at hsq; exact hsq
    have hrad : 0 ≤ 1 - 2 * q - (q / (1 - q)) ^ 2 := by linarith
    rw [Fin.sum_univ_four]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · dsimp only
      change Complex.normSq ((Real.sqrt (1 - 2 * q - (q / (1 - q)) ^ 2) : ℝ) : ℂ) +
        Complex.normSq ((Real.sqrt q : ℝ) : ℂ) +
        Complex.normSq ((Real.sqrt q : ℝ) : ℂ) +
        Complex.normSq ((q / (1 - q) : ℝ) : ℂ) = 1
      simp only [Complex.normSq_ofReal, Real.mul_self_sqrt hrad, Real.mul_self_sqrt hq0.le]
      ring
    · dsimp only
      simp [Complex.normSq_ofReal, Real.mul_self_sqrt h1q.le, Real.mul_self_sqrt hq0.le]
    · dsimp only
      simp [Complex.normSq_ofReal, Real.mul_self_sqrt h1q.le, Real.mul_self_sqrt hq0.le]
    · dsimp only; simp
  symm_comm := by
    intro i j
    have h1q : 0 < 1 - q := by linarith
    have hs0 : Real.sqrt ((1 - q) ^ 2) = 1 - q := Real.sqrt_sq h1q.le
    have hs3 : Real.sqrt (q ^ 2) = q := Real.sqrt_sq hq0.le
    have hs1 : Real.sqrt (q * (1 - q)) * Real.sqrt (1 - q) = (1 - q) * Real.sqrt q := by
      rw [Real.sqrt_mul hq0.le, mul_assoc, Real.mul_self_sqrt h1q.le, mul_comm]
    have h01 : ((1 : ℂ) - (q : ℂ)) * ((Real.sqrt q : ℝ) : ℂ) =
        ((Real.sqrt (q * (1 - q)) : ℝ) : ℂ) * ((Real.sqrt (1 - q) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hs1]
    have h03 : ((1 : ℂ) - (q : ℂ)) * ((q : ℂ) / ((1 : ℂ) - (q : ℂ))) = (q : ℂ) := by
      have hne : ((1 : ℂ) - (q : ℂ)) ≠ 0 := by exact_mod_cast h1q.ne'
      exact mul_div_cancel₀ _ hne
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
      simp [bb84Law, pauliCommute, hs0, hs3] <;>
      first | rfl | exact h01 | exact h01.symm | exact h03 | exact h03.symm

/-- Overlap lower bound for the explicit flag family:
`1 - ⟨φ_0 | F | φ_0⟩ ≤ 2 q^2 + 8 q^3` for `0 < q ≤ 1 / 10`. -/
theorem explicitFlags_tail_upper {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 10) :
    let fl := explicitFlags hq0 (by linarith)
    let ov := ∑ i : Fin 4, bb84Law q i *
      Complex.normSq (∑ j : Fin 4, star (fl.phi 0 j) * fl.phi i j)
    1 - ov ≤ 2 * q ^ 2 + 8 * q ^ 3 := by
  intro fl ov
  have h1q : 0 < 1 - q := by linarith
  let b := q / (1 - q)
  have hb_nn : 0 ≤ b := div_nonneg hq0.le h1q.le
  have hb_le : b ≤ 1 / 9 := by unfold b; rw [div_le_iff₀ h1q]; linarith
  have hrad_nn : 0 ≤ 1 - 2 * q - b ^ 2 := by nlinarith
  have hrad_le1 : 1 - 2 * q - b ^ 2 ≤ 1 := by nlinarith
  -- Compute each of the 4 squared overlaps |⟨φ_0 | φ_i⟩|^2
  have hov0 : Complex.normSq (∑ j : Fin 4, star (fl.phi 0 j) * fl.phi 0 j) = 1 := by
    have hsum : ∑ j : Fin 4, star (fl.phi 0 j) * fl.phi 0 j = 1 := by
      have h1 : ∀ j : Fin 4, star (fl.phi 0 j) * fl.phi 0 j = (Complex.normSq (fl.phi 0 j) : ℂ) := by
        intro j; rw [Complex.star_def, mul_comm, Complex.mul_conj]
      simp_rw [h1, ← Complex.ofReal_sum, fl.unit_norm 0, Complex.ofReal_one]
    rw [hsum, map_one]
  have hsq_rad : Real.sqrt (1 - 2 * q - b ^ 2) * Real.sqrt (1 - q) =
      Real.sqrt ((1 - q) * (1 - 2 * q - b ^ 2)) := by
    rw [mul_comm, ← Real.sqrt_mul h1q.le]
  have hov1_val : ∑ j : Fin 4, star (fl.phi 0 j) * fl.phi 1 j =
      ((Real.sqrt ((1 - q) * (1 - 2 * q - b ^ 2)) + q : ℝ) : ℂ) := by
    rw [Fin.sum_univ_four]
    change star ((Real.sqrt (1 - 2 * q - b ^ 2) : ℝ) : ℂ) * ((Real.sqrt (1 - q) : ℝ) : ℂ) +
      star ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) +
      star ((Real.sqrt q : ℝ) : ℂ) * 0 + star (b : ℂ) * 0 = _
    simp only [Complex.star_def, Complex.conj_ofReal, mul_zero, add_zero]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hsq_rad, Real.mul_self_sqrt hq0.le,
      Complex.ofReal_add]
  have hov2_val : ∑ j : Fin 4, star (fl.phi 0 j) * fl.phi 2 j =
      ((Real.sqrt ((1 - q) * (1 - 2 * q - b ^ 2)) + q : ℝ) : ℂ) := by
    rw [Fin.sum_univ_four]
    change star ((Real.sqrt (1 - 2 * q - b ^ 2) : ℝ) : ℂ) * ((Real.sqrt (1 - q) : ℝ) : ℂ) +
      star ((Real.sqrt q : ℝ) : ℂ) * 0 +
      star ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) + star (b : ℂ) * 0 = _
    simp only [Complex.star_def, Complex.conj_ofReal, mul_zero, add_zero]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hsq_rad, Real.mul_self_sqrt hq0.le,
      Complex.ofReal_add]
  have hov3_val : ∑ j : Fin 4, star (fl.phi 0 j) * fl.phi 3 j =
      ((Real.sqrt (1 - 2 * q - b ^ 2) : ℝ) : ℂ) := by
    rw [Fin.sum_univ_four]
    change star ((Real.sqrt (1 - 2 * q - b ^ 2) : ℝ) : ℂ) * 1 +
      star ((Real.sqrt q : ℝ) : ℂ) * 0 +
      star ((Real.sqrt q : ℝ) : ℂ) * 0 + star (b : ℂ) * 0 = _
    simp only [Complex.star_def, Complex.conj_ofReal, mul_one, mul_zero, add_zero]
  have hov1 : Complex.normSq (∑ j : Fin 4, star (fl.phi 0 j) * fl.phi 1 j) =
      (Real.sqrt ((1 - q) * (1 - 2 * q - b ^ 2)) + q) ^ 2 := by
    rw [hov1_val, Complex.normSq_ofReal, ← sq]
  have hov2 : Complex.normSq (∑ j : Fin 4, star (fl.phi 0 j) * fl.phi 2 j) =
      (Real.sqrt ((1 - q) * (1 - 2 * q - b ^ 2)) + q) ^ 2 := by
    rw [hov2_val, Complex.normSq_ofReal, ← sq]
  have hov3 : Complex.normSq (∑ j : Fin 4, star (fl.phi 0 j) * fl.phi 3 j) =
      1 - 2 * q - b ^ 2 := by
    rw [hov3_val, Complex.normSq_ofReal, Real.mul_self_sqrt hrad_nn]
  -- Lower bound √((1-q)(1-2q-b^2)) + q ≥ 1 - q/2 - 2*q^2
  have hsqrt_ge : 1 - 3 / 2 * q - 2 * q ^ 2 ≤ Real.sqrt ((1 - q) * (1 - 2 * q - b ^ 2)) := by
    rw [Real.le_sqrt (by nlinarith) (mul_nonneg h1q.le hrad_nn)]
    have hb_sq : b ^ 2 * (1 - q) = q ^ 2 / (1 - q) := by unfold b; field_simp [h1q.ne']
    have hq2_div : q ^ 2 / (1 - q) ≤ 10 / 9 * q ^ 2 := by
      rw [div_le_iff₀ h1q]; nlinarith
    have hexp : (1 - q) * (1 - 2 * q - b ^ 2) = 1 - 3 * q + 2 * q ^ 2 - b ^ 2 * (1 - q) := by ring
    rw [hexp, hb_sq]
    nlinarith [sq_nonneg q, sq_nonneg (q ^ 2)]
  have hov1_ge : (1 - q / 2 - 2 * q ^ 2) ^ 2 ≤
      (Real.sqrt ((1 - q) * (1 - 2 * q - b ^ 2)) + q) ^ 2 :=
    pow_le_pow_left₀ (by nlinarith) (by linarith) 2
  have hov_expand : ov = (1 - q) ^ 2 * 1 +
      2 * (q * (1 - q)) * (Real.sqrt ((1 - q) * (1 - 2 * q - b ^ 2)) + q) ^ 2 +
      q ^ 2 * (1 - 2 * q - b ^ 2) := by
    unfold ov
    rw [Fin.sum_univ_four, hov0, hov1, hov2, hov3]
    simp only [bb84Law]
    ring
  rw [hov_expand]
  have hq1q_nn : 0 ≤ 2 * (q * (1 - q)) := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hov1_ge hq1q_nn
  have hb_le_2q : b ^ 2 ≤ 2 * q ^ 2 := by
    have h1 : b ≤ 10 / 9 * q := by unfold b; rw [div_le_iff₀ h1q]; nlinarith
    have h2 := pow_le_pow_left₀ hb_nn h1 2
    nlinarith [sq_nonneg q]
  have hq4 : q ^ 4 ≤ q ^ 3 := by nlinarith [sq_nonneg q]
  have hq5 : q ^ 5 ≤ q ^ 3 := by nlinarith [sq_nonneg q, sq_nonneg (q ^ 2)]
  nlinarith [sq_nonneg q]

/-! ### Exact 4×4 Cauchy–Binet sign-obstruction inequality -/

/-- For any 4×4 complex matrix `M`, the sum of squared moduli of all `2 × 2` minors equals
`((Tr(Mᴴ M))^2 - Tr((Mᴴ M)^2)) / 2` (exact Cauchy–Binet identity for `k = 2`).
In particular, keeping just the two minors `{0,1} × {0,2}` and `{0,2} × {0,1}` gives a lower
bound on `(1 - Tr((Mᴴ M)^2)) / 2` whenever `Tr(Mᴴ M) = 1`. -/
theorem cauchy_binet_two_minors_le_half_impurity (M : Matrix (Fin 4) (Fin 4) ℂ)
    (htr : ∑ i : Fin 4, ∑ j : Fin 4, Complex.normSq (M i j) = 1) :
    Complex.normSq (M 0 0 * M 1 2 - M 0 2 * M 1 0) +
      Complex.normSq (M 0 0 * M 2 1 - M 0 1 * M 2 0) ≤
      (1 - ∑ a : Fin 4, ∑ b : Fin 4,
        Complex.normSq (∑ i : Fin 4, star (M i a) * M i b)) / 2 := by
  -- Prove the exact identity:
  -- 2 * ∑_{r<s} ∑_{c<d} |M_{rc} M_{sd} - M_{rd} M_{sc}|^2
  -- = (∑_{i,j} |M_{ij}|^2)^2 - ∑_{a,b} |∑_i conj(M_{ia}) M_{ib}|^2
  -- First prove the unordered-pair identity:
  -- ∑_{r,s,c,d} |M_{rc} M_{sd} - M_{rd} M_{sc}|^2
  -- = 2 * ((∑_{i,j} |M_{ij}|^2)^2 - ∑_{a,b} |∑_i conj(M_{ia}) M_{ib}|^2).
  have hfull :
      ∑ r : Fin 4, ∑ s : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        Complex.normSq (M r c * M s d - M r d * M s c) =
      2 * ((∑ i : Fin 4, ∑ j : Fin 4, Complex.normSq (M i j)) ^ 2 -
        ∑ a : Fin 4, ∑ b : Fin 4, Complex.normSq (∑ i : Fin 4, star (M i a) * M i b)) := by
    -- Expand |u - v|^2 = |u|^2 + |v|^2 - 2 Re(u * conj v)
    have hexp : ∀ u v : ℂ, Complex.normSq (u - v) =
        Complex.normSq u + Complex.normSq v - 2 * (u * star v).re := by
      intro u v
      simp [Complex.normSq_apply, Complex.mul_re]
      ring
    have hnorm_sum : ∀ a b : Fin 4,
        Complex.normSq (∑ i : Fin 4, star (M i a) * M i b) =
        ∑ r : Fin 4, ∑ s : Fin 4, (M r a * M s b * star (M r b * M s a)).re := by
      intro a b
      have h1 : (Complex.normSq (∑ i : Fin 4, star (M i a) * M i b) : ℂ) =
          (∑ r : Fin 4, star (M r a) * M r b) * star (∑ s : Fin 4, star (M s a) * M s b) := by
        rw [Complex.star_def, Complex.mul_conj]
      have hre := congrArg Complex.re h1
      rw [Complex.ofReal_re] at hre
      rw [hre, star_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      have hconj : star (M r a) * M r b * star (star (M s a) * M s b) =
          star (M r a * M s b * star (M r b * M s a)) := by
        simp [star_mul]; ring
      rw [hconj, Complex.star_def, Complex.conj_re]
    simp_rw [hexp, map_mul]
    have h1 : ∑ r : Fin 4, ∑ s : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        Complex.normSq (M r c) * Complex.normSq (M s d) =
        (∑ i : Fin 4, ∑ j : Fin 4, Complex.normSq (M i j)) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    have h2 : ∑ r : Fin 4, ∑ s : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        Complex.normSq (M r d) * Complex.normSq (M s c) =
        (∑ i : Fin 4, ∑ j : Fin 4, Complex.normSq (M i j)) ^ 2 := by
      rw [← h1]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      exact Finset.sum_comm
    have h3 : ∑ r : Fin 4, ∑ s : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        (M r c * M s d * star (M r d * M s c)).re =
        ∑ a : Fin 4, ∑ b : Fin 4, Complex.normSq (∑ i : Fin 4, star (M i a) * M i b) := by
      simp_rw [hnorm_sum]
      have hl : ∑ r : Fin 4, ∑ s : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          (M r c * M s d * star (M r d * M s c)).re =
          ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4,
            (M p.1 q.1 * M p.2 q.2 * star (M p.1 q.2 * M p.2 q.1)).re := by
        simp_rw [Fintype.sum_prod_type]
      have hr : ∑ a : Fin 4, ∑ b : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
          (M r a * M s b * star (M r b * M s a)).re =
          ∑ q : Fin 4 × Fin 4, ∑ p : Fin 4 × Fin 4,
            (M p.1 q.1 * M p.2 q.2 * star (M p.1 q.2 * M p.2 q.1)).re := by
        simp_rw [Fintype.sum_prod_type]
      rw [hl, hr, Finset.sum_comm]
    have hsplit : ∑ r : Fin 4, ∑ s : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        (Complex.normSq (M r c) * Complex.normSq (M s d) +
          Complex.normSq (M r d) * Complex.normSq (M s c) -
          2 * (M r c * M s d * star (M r d * M s c)).re) =
        (∑ r : Fin 4, ∑ s : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          Complex.normSq (M r c) * Complex.normSq (M s d)) +
        (∑ r : Fin 4, ∑ s : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          Complex.normSq (M r d) * Complex.normSq (M s c)) -
        2 * (∑ r : Fin 4, ∑ s : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          (M r c * M s d * star (M r d * M s c)).re) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit, h1, h2, h3]
    ring
  rw [htr, one_pow] at hfull
  let f : Fin 4 × Fin 4 × Fin 4 × Fin 4 → ℝ := fun ⟨r, s, c, d⟩ =>
    Complex.normSq (M r c * M s d - M r d * M s c)
  have hsum_prod : ∑ x : Fin 4 × Fin 4 × Fin 4 × Fin 4, f x =
      ∑ r : Fin 4, ∑ s : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        Complex.normSq (M r c * M s d - M r d * M s c) := by
    simp [Fintype.sum_prod_type, f]
  let S : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
    {(0, 1, 0, 2), (1, 0, 0, 2), (0, 1, 2, 0), (1, 0, 2, 0),
     (0, 2, 0, 1), (2, 0, 0, 1), (0, 2, 1, 0), (2, 0, 1, 0)}
  have hle : ∑ x ∈ S, f x ≤ ∑ x : Fin 4 × Fin 4 × Fin 4 × Fin 4, f x :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Complex.normSq_nonneg _)
  have hS_eval : ∑ x ∈ S, f x =
      4 * Complex.normSq (M 0 0 * M 1 2 - M 0 2 * M 1 0) +
      4 * Complex.normSq (M 0 0 * M 2 1 - M 0 1 * M 2 0) := by
    change ∑ x ∈ insert ((0 : Fin 4), (1 : Fin 4), (0 : Fin 4), (2 : Fin 4))
      (insert (1, 0, 0, 2) (insert (0, 1, 2, 0) (insert (1, 0, 2, 0)
      (insert (0, 2, 0, 1) (insert (2, 0, 0, 1) (insert (0, 2, 1, 0) {(2, 0, 1, 0)})))))), f x = _
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only [f]
    have e1 : M 1 0 * M 0 2 - M 1 2 * M 0 0 = -(M 0 0 * M 1 2 - M 0 2 * M 1 0) := by ring
    have e2 : M 0 2 * M 1 0 - M 0 0 * M 1 2 = -(M 0 0 * M 1 2 - M 0 2 * M 1 0) := by ring
    have e3 : M 1 2 * M 0 0 - M 1 0 * M 0 2 = M 0 0 * M 1 2 - M 0 2 * M 1 0 := by ring
    have e4 : M 2 0 * M 0 1 - M 2 1 * M 0 0 = -(M 0 0 * M 2 1 - M 0 1 * M 2 0) := by ring
    have e5 : M 0 1 * M 2 0 - M 0 0 * M 2 1 = -(M 0 0 * M 2 1 - M 0 1 * M 2 0) := by ring
    have e6 : M 2 1 * M 0 0 - M 2 0 * M 0 1 = M 0 0 * M 2 1 - M 0 1 * M 2 0 := by ring
    simp only [e1, e2, e3, e4, e5, e6, Complex.normSq_neg]
    ring
  linarith

/-- **Sign-obstruction lower bound** (Appendix B, eq. at line 435):
For any feasible flag family `fl : FeasibleFlags q`, anticommutation of `X` and `Z` forces
`M 2 1 = -M 1 2`, `M 1 0 = M 0 1`, `M 2 0 = M 0 2`, so by the parallelogram law
`2 * |M 0 1|^2 * |M 0 2|^2 ≤ (1 - Tr(F^2)) / 2`. -/
theorem flag_sign_obstruction {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (fl : FeasibleFlags q) :
    2 * Complex.normSq (fl.M 0 1) * Complex.normSq (fl.M 0 2) ≤
      (1 - ∑ a : Fin 4, ∑ b : Fin 4,
        Complex.normSq (∑ i : Fin 4, star (fl.M i a) * fl.M i b)) / 2 := by
  have htr : ∑ i : Fin 4, ∑ j : Fin 4, Complex.normSq (fl.M i j) = 1 := by
    have hrow : ∀ i : Fin 4, ∑ j : Fin 4, Complex.normSq (fl.M i j) = bb84Law q i := by
      intro i
      simp only [FeasibleFlags.M, Matrix.of_apply, map_mul, Complex.normSq_ofReal,
        Real.mul_self_sqrt (bb84Law_nonneg hq0 hq1 i), ← Finset.mul_sum, fl.unit_norm i, mul_one]
    simp_rw [hrow]
    exact bb84Law_sum q
  have hcb := cauchy_binet_two_minors_le_half_impurity fl.M htr
  have h10 : fl.M 1 0 = fl.M 0 1 := by
    have h := fl.symm_comm 1 0
    simpa [FeasibleFlags.M, pauliCommute] using h
  have h20 : fl.M 2 0 = fl.M 0 2 := by
    have h := fl.symm_comm 2 0
    simpa [FeasibleFlags.M, pauliCommute] using h
  have h21 : fl.M 2 1 = -(fl.M 1 2) := by
    have h := fl.symm_comm 2 1
    simpa [FeasibleFlags.M, pauliCommute] using h
  -- Parallelogram law: |u - v|^2 + |-u - v|^2 = 2|u|^2 + 2|v|^2 ≥ 2|v|^2
  have hpara : ∀ u v : ℂ, 2 * Complex.normSq v ≤
      Complex.normSq (u - v) + Complex.normSq (-u - v) := by
    intro u v
    have h : Complex.normSq (u - v) + Complex.normSq (-u - v) =
        2 * Complex.normSq u + 2 * Complex.normSq v := by
      simp [Complex.normSq_apply]; ring
    linarith [Complex.normSq_nonneg u]
  have h1 : fl.M 0 0 * fl.M 1 2 - fl.M 0 2 * fl.M 1 0 =
      fl.M 0 0 * fl.M 1 2 - fl.M 0 1 * fl.M 0 2 := by rw [h10]; ring
  have h2 : fl.M 0 0 * fl.M 2 1 - fl.M 0 1 * fl.M 2 0 =
      -(fl.M 0 0 * fl.M 1 2) - fl.M 0 1 * fl.M 0 2 := by rw [h21, h20]; ring
  rw [h1, h2] at hcb
  have hp := hpara (fl.M 0 0 * fl.M 1 2) (fl.M 0 1 * fl.M 0 2)
  rw [map_mul] at hp
  linarith

/-- Lower bound on `|M 0 1|^2` and `|M 0 2|^2` from small impurity `δ = 1 - Tr(F^2)`:
for any feasible flag family `fl`, `q (1 - q) * (1 - √(δ / (2 q (1-q)^3)) - √(2 q))^2` —
more simply, from `1 - |⟨φ_0 | φ_i⟩|^2 ≤ δ / (2 p_0 p_i)` and `∑_{j≠0} |φ_{0j}|^2 ≤ (1 - p_0) / p_0`,
we get `|M 0 i| ≥ √(p_i) (|⟨φ_0 | φ_i⟩| - √(1 - |φ_{00}|^2))`? Even cleaner:
from `p_0 p_i (1 - |⟨φ_0 | φ_i⟩|^2) ≤ δ / 2` and `|M 0 i| = |M i 0| = √(p_i) |φ_{i0}|`:
by Cauchy–Schwarz on `⟨φ_0 | φ_i⟩ = φ_{00}^* φ_{i0} + ∑_{j≠0} φ_{0j}^* φ_{ij}`,
`|φ_{i0}| ≥ |⟨φ_0 | φ_i⟩| - √(∑_{j≠0} |φ_{0j}|^2)`.
Since `∑_{j≠0} |M 0 j|^2 = ∑_{j≠0} |M j 0|^2 ≤ ∑_{j≠0} p_j = 1 - p_0`,
we have `∑_{j≠0} |φ_{0j}|^2 ≤ (1 - p_0) / p_0 = (2q - q^2) / (1 - q)^2`!
Therefore `|M 0 i| ≥ √(p_i) * (|⟨φ_0 | φ_i⟩| - √((1 - p_0) / p_0))`! -/
theorem flag_M0i_lower {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (fl : FeasibleFlags q) (i : Fin 4) (hi : i ≠ 0) :
    let δ := 1 - ∑ a : Fin 4, ∑ b : Fin 4,
      Complex.normSq (∑ r : Fin 4, star (fl.M r a) * fl.M r b)
    let p := bb84Law q
    Real.sqrt (p i) * (Real.sqrt (max (1 - δ / (2 * p 0 * p i)) 0) -
        Real.sqrt ((1 - p 0) / p 0)) ≤
      ‖fl.M 0 i‖ := by
  intro δ p
  have hp0 : 0 < p 0 := bb84Law_pos hq0 (by linarith) 0
  have hpi : 0 < p i := bb84Law_pos hq0 (by linarith) i
  -- Step 1: 2 p_0 p_i (1 - |⟨φ_0 | φ_i⟩|^2) ≤ δ
  have hpur : 2 * p 0 * p i *
      (1 - Complex.normSq (∑ j : Fin 4, star (fl.phi 0 j) * fl.phi i j)) ≤ δ := by
    -- Expand Tr((Mᴴ M)^2) = Tr((M Mᴴ)^2) = ∑_{r,s} p_r p_s |⟨φ_r | φ_s⟩|^2
    have htr_eq : ∑ a : Fin 4, ∑ b : Fin 4,
        Complex.normSq (∑ r : Fin 4, star (fl.M r a) * fl.M r b) =
      ∑ r : Fin 4, ∑ s : Fin 4, p r * p s *
        Complex.normSq (∑ j : Fin 4, star (fl.phi r j) * fl.phi s j) := by
      -- Both sides equal ∑_{r,s,a,b} (star M_{ra} M_{rb} M_{sa} star M_{sb}).re
      have hlhs : ∀ a b : Fin 4,
          Complex.normSq (∑ r : Fin 4, star (fl.M r a) * fl.M r b) =
          ∑ r : Fin 4, ∑ s : Fin 4, (star (fl.M r a) * fl.M r b * fl.M s a * star (fl.M s b)).re := by
        intro a b
        have h1 : (Complex.normSq (∑ r : Fin 4, star (fl.M r a) * fl.M r b) : ℂ) =
            (∑ r : Fin 4, star (fl.M r a) * fl.M r b) * star (∑ s : Fin 4, star (fl.M s a) * fl.M s b) := by
          rw [Complex.star_def, Complex.mul_conj]
        have hre := congrArg Complex.re h1
        rw [Complex.ofReal_re] at hre
        rw [hre, star_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        congr 1; simp [star_mul]; ring
      have hrhs : ∀ r s : Fin 4,
          p r * p s * Complex.normSq (∑ j : Fin 4, star (fl.phi r j) * fl.phi s j) =
          ∑ a : Fin 4, ∑ b : Fin 4, (star (fl.M r a) * fl.M r b * fl.M s a * star (fl.M s b)).re := by
        intro r s
        have h1 : (Complex.normSq (∑ j : Fin 4, star (fl.phi r j) * fl.phi s j) : ℂ) =
            (∑ a : Fin 4, star (fl.phi r a) * fl.phi s a) *
              star (∑ b : Fin 4, star (fl.phi r b) * fl.phi s b) := by
          rw [Complex.star_def, Complex.mul_conj]
        have hre := congrArg Complex.re h1
        rw [Complex.ofReal_re] at hre
        rw [hre, star_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hpr : (Real.sqrt (p r) : ℂ) * (Real.sqrt (p r) : ℂ) = (p r : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (bb84Law_nonneg hq0.le (by linarith) r)]
        have hps : (Real.sqrt (p s) : ℂ) * (Real.sqrt (p s) : ℂ) = (p s : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (bb84Law_nonneg hq0.le (by linarith) s)]
        have hterm : (p r : ℂ) * (p s : ℂ) *
            (star (fl.phi r a) * fl.phi s a * star (star (fl.phi r b) * fl.phi s b)) =
            star (fl.M r a) * fl.M r b * fl.M s a * star (fl.M s b) := by
          rw [← hpr, ← hps]
          simp only [FeasibleFlags.M, Matrix.of_apply, star_mul, Complex.star_def, Complex.conj_ofReal,
            Complex.conj_conj, p]
          ring
        have hre2 := congrArg Complex.re hterm
        simpa only [← Complex.ofReal_mul, Complex.re_ofReal_mul] using hre2
      simp_rw [hlhs, hrhs]
      have hl : ∑ a : Fin 4, ∑ b : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
          (star (fl.M r a) * fl.M r b * fl.M s a * star (fl.M s b)).re =
          ∑ u : Fin 4 × Fin 4, ∑ v : Fin 4 × Fin 4,
            (star (fl.M v.1 u.1) * fl.M v.1 u.2 * fl.M v.2 u.1 * star (fl.M v.2 u.2)).re := by
        simp_rw [Fintype.sum_prod_type]
      have hr : ∑ r : Fin 4, ∑ s : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          (star (fl.M r a) * fl.M r b * fl.M s a * star (fl.M s b)).re =
          ∑ v : Fin 4 × Fin 4, ∑ u : Fin 4 × Fin 4,
            (star (fl.M v.1 u.1) * fl.M v.1 u.2 * fl.M v.2 u.1 * star (fl.M v.2 u.2)).re := by
        simp_rw [Fintype.sum_prod_type]
      rw [hl, hr, Finset.sum_comm]
    -- Rewrite δ = ∑_{r,s} p_r p_s (1 - |⟨φ_r | φ_s⟩|^2)
    have hδ_eq : δ = ∑ r : Fin 4, ∑ s : Fin 4, p r * p s *
        (1 - Complex.normSq (∑ j : Fin 4, star (fl.phi r j) * fl.phi s j)) := by
      unfold δ
      rw [htr_eq]
      have h1 : (1 : ℝ) = ∑ r : Fin 4, ∑ s : Fin 4, p r * p s := by
        have hs := bb84Law_sum q
        calc (1 : ℝ) = (∑ r : Fin 4, p r) * (∑ s : Fin 4, p s) := by rw [hs, mul_one]
          _ = ∑ r : Fin 4, ∑ s : Fin 4, p r * p s := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
      conv_lhs => rw [h1]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    -- Every term in hδ_eq is ≥ 0 by Cauchy–Schwarz |⟨φ_r | φ_s⟩|^2 ≤ ‖φ_r‖^2 ‖φ_s‖^2 = 1
    have hterm_nn : ∀ r s : Fin 4,
        0 ≤ p r * p s * (1 - Complex.normSq (∑ j : Fin 4, star (fl.phi r j) * fl.phi s j)) := by
      intro r s
      refine mul_nonneg (mul_nonneg (bb84Law_nonneg hq0.le (by linarith) r)
        (bb84Law_nonneg hq0.le (by linarith) s)) ?_
      have hcs : Complex.normSq (∑ j : Fin 4, star (fl.phi r j) * fl.phi s j) ≤ 1 := by
        rw [Complex.normSq_eq_norm_sq]
        calc ‖∑ j : Fin 4, star (fl.phi r j) * fl.phi s j‖ ^ 2
            ≤ (∑ j : Fin 4, ‖fl.phi r j‖ * ‖fl.phi s j‖) ^ 2 := by
              refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
              calc ‖∑ j : Fin 4, star (fl.phi r j) * fl.phi s j‖
                  ≤ ∑ j : Fin 4, ‖star (fl.phi r j) * fl.phi s j‖ := norm_sum_le _ _
                _ = ∑ j : Fin 4, ‖fl.phi r j‖ * ‖fl.phi s j‖ := by
                    refine Finset.sum_congr rfl fun j _ => by rw [norm_mul, norm_star]
          _ ≤ (∑ j : Fin 4, ‖fl.phi r j‖ ^ 2) * (∑ j : Fin 4, ‖fl.phi s j‖ ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq _ _ _
          _ = 1 := by
              simp_rw [← Complex.normSq_eq_norm_sq, fl.unit_norm, mul_one]
      linarith
    -- Keep just the two distinct pairs (0, i) and (i, 0)
    rw [hδ_eq]
    have hpair : p 0 * p i * (1 - Complex.normSq (∑ j : Fin 4, star (fl.phi 0 j) * fl.phi i j)) +
        p i * p 0 * (1 - Complex.normSq (∑ j : Fin 4, star (fl.phi i j) * fl.phi 0 j)) ≤
        ∑ r : Fin 4, ∑ s : Fin 4, p r * p s *
          (1 - Complex.normSq (∑ j : Fin 4, star (fl.phi r j) * fl.phi s j)) := by
      let S2 : Finset (Fin 4 × Fin 4) := {(0, i), (i, 0)}
      have hne : (0, i) ≠ (i, 0) := fun h => hi ((Prod.mk.inj h).1).symm
      have hsum_le : ∑ x ∈ S2, p x.1 * p x.2 *
            (1 - Complex.normSq (∑ j : Fin 4, star (fl.phi x.1 j) * fl.phi x.2 j)) ≤
          ∑ x : Fin 4 × Fin 4, p x.1 * p x.2 *
            (1 - Complex.normSq (∑ j : Fin 4, star (fl.phi x.1 j) * fl.phi x.2 j)) :=
        Finset.sum_le_univ_sum_of_nonneg (fun x => hterm_nn x.1 x.2)
      rw [Fintype.sum_prod_type] at hsum_le
      simpa [S2, Finset.sum_pair hne] using hsum_le
    have hsym : Complex.normSq (∑ j : Fin 4, star (fl.phi i j) * fl.phi 0 j) =
        Complex.normSq (∑ j : Fin 4, star (fl.phi 0 j) * fl.phi i j) := by
      have : ∑ j : Fin 4, star (fl.phi i j) * fl.phi 0 j =
          star (∑ j : Fin 4, star (fl.phi 0 j) * fl.phi i j) := by
        rw [star_sum]; refine Finset.sum_congr rfl fun j _ => by simp [star_mul, mul_comm]
      rw [this, Complex.star_def, Complex.normSq_conj]
    rw [hsym] at hpair
    linarith
  -- Step 2: |⟨φ_0 | φ_i⟩| ≥ √(max(1 - δ / (2 p_0 p_i), 0))
  have hov_ge : Real.sqrt (max (1 - δ / (2 * p 0 * p i)) 0) ≤
      ‖∑ j : Fin 4, star (fl.phi 0 j) * fl.phi i j‖ := by
    rw [Real.sqrt_le_left (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
    apply max_le _ (Complex.normSq_nonneg _)
    have hden : 0 < 2 * p 0 * p i := by positivity
    have hdiv : 1 - Complex.normSq (∑ j : Fin 4, star (fl.phi 0 j) * fl.phi i j) ≤
        δ / (2 * p 0 * p i) := (le_div_iff₀ hden).mpr (by linarith)
    linarith
  -- Step 3: ∑_{j ≠ 0} |φ_{0j}|^2 ≤ (1 - p_0) / p_0
  have htail0 : ∑ j ∈ Finset.univ.erase (0 : Fin 4), Complex.normSq (fl.phi 0 j) ≤
      (1 - p 0) / p 0 := by
    have hmul_le : p 0 * ∑ j ∈ Finset.univ.erase (0 : Fin 4), Complex.normSq (fl.phi 0 j) ≤
        1 - p 0 := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ Finset.univ.erase (0 : Fin 4), p 0 * Complex.normSq (fl.phi 0 j)
          = ∑ j ∈ Finset.univ.erase (0 : Fin 4), Complex.normSq (fl.M 0 j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [p, FeasibleFlags.M, Complex.normSq_ofReal, Real.mul_self_sqrt hp0.le]
        _ = ∑ j ∈ Finset.univ.erase (0 : Fin 4), Complex.normSq (fl.M j 0) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have h := fl.symm_comm 0 j
            simpa [FeasibleFlags.M, pauliCommute] using congrArg Complex.normSq h
        _ ≤ ∑ j ∈ Finset.univ.erase (0 : Fin 4), p j := by
            refine Finset.sum_le_sum fun j _ => ?_
            simp only [FeasibleFlags.M, Matrix.of_apply, map_mul, Complex.normSq_ofReal,
              Real.mul_self_sqrt (bb84Law_nonneg hq0.le (by linarith) j)]
            have hle1 : Complex.normSq (fl.phi j 0) ≤ 1 := by
              rw [← fl.unit_norm j]
              exact Finset.single_le_sum (fun r _ => Complex.normSq_nonneg _) (Finset.mem_univ 0)
            nlinarith [bb84Law_nonneg hq0.le (by linarith) j]
        _ = 1 - p 0 := by
            have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ 0)
            have hs := bb84Law_sum q
            linarith
    exact (le_div_iff₀ hp0).mpr (by linarith)
  -- Step 4: |⟨φ_0 | φ_i⟩| ≤ |φ_{i0}| + √(∑_{j≠0} |φ_{0j}|^2)
  have hphi_i0 : ‖∑ j : Fin 4, star (fl.phi 0 j) * fl.phi i j‖ ≤
      ‖fl.phi i 0‖ + Real.sqrt ((1 - p 0) / p 0) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j => star (fl.phi 0 j) * fl.phi i j) (Finset.mem_univ 0)]
    have htri := norm_add_le (star (fl.phi 0 0) * fl.phi i 0)
      (∑ j ∈ Finset.univ.erase (0 : Fin 4), star (fl.phi 0 j) * fl.phi i j)
    have h0_le : ‖star (fl.phi 0 0) * fl.phi i 0‖ ≤ ‖fl.phi i 0‖ := by
      rw [norm_mul, norm_star]
      have h1 : ‖fl.phi 0 0‖ ≤ 1 := by
        have hsq : ‖fl.phi 0 0‖ ^ 2 ≤ 1 := by
          rw [← Complex.normSq_eq_norm_sq, ← fl.unit_norm 0]
          exact Finset.single_le_sum (fun r _ => Complex.normSq_nonneg _) (Finset.mem_univ 0)
        nlinarith [norm_nonneg (fl.phi 0 0)]
      nlinarith [norm_nonneg (fl.phi i 0)]
    have hrest_le : ‖∑ j ∈ Finset.univ.erase (0 : Fin 4), star (fl.phi 0 j) * fl.phi i j‖ ≤
        Real.sqrt ((1 - p 0) / p 0) := by
      refine Real.le_sqrt_of_sq_le ?_
      calc ‖∑ j ∈ Finset.univ.erase (0 : Fin 4), star (fl.phi 0 j) * fl.phi i j‖ ^ 2
          ≤ (∑ j ∈ Finset.univ.erase (0 : Fin 4), ‖fl.phi 0 j‖ * ‖fl.phi i j‖) ^ 2 := by
            refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            calc ‖∑ j ∈ Finset.univ.erase (0 : Fin 4), star (fl.phi 0 j) * fl.phi i j‖
                ≤ ∑ j ∈ Finset.univ.erase (0 : Fin 4), ‖star (fl.phi 0 j) * fl.phi i j‖ :=
                  norm_sum_le _ _
              _ = ∑ j ∈ Finset.univ.erase (0 : Fin 4), ‖fl.phi 0 j‖ * ‖fl.phi i j‖ := by
                  refine Finset.sum_congr rfl fun j _ => by rw [norm_mul, norm_star]
        _ ≤ (∑ j ∈ Finset.univ.erase (0 : Fin 4), ‖fl.phi 0 j‖ ^ 2) *
            (∑ j ∈ Finset.univ.erase (0 : Fin 4), ‖fl.phi i j‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ ((1 - p 0) / p 0) * 1 := by
            refine mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (div_nonneg (by change 0 ≤ 1 - (1 - q) ^ 2; nlinarith) hp0.le)
            · simp_rw [← Complex.normSq_eq_norm_sq]; exact htail0
            · simp_rw [← Complex.normSq_eq_norm_sq]
              calc ∑ j ∈ Finset.univ.erase (0 : Fin 4), Complex.normSq (fl.phi i j)
                  ≤ ∑ j : Fin 4, Complex.normSq (fl.phi i j) :=
                    Finset.sum_le_univ_sum_of_nonneg (fun _ => Complex.normSq_nonneg _)
                _ = 1 := fl.unit_norm i
        _ = (1 - p 0) / p 0 := mul_one _
    linarith
  -- Step 5: ‖fl.M 0 i‖ = ‖fl.M i 0‖ = √(p_i) ‖φ_{i0}‖
  have hM_norm : ‖fl.M 0 i‖ = Real.sqrt (p i) * ‖fl.phi i 0‖ := by
    have hsym := fl.symm_comm 0 i
    have hcomm : pauliCommute 0 i = true := by simp [pauliCommute]
    simp only [hcomm, ↓reduceIte] at hsym
    change ‖fl.M 0 i‖ = _
    have hEq : fl.M 0 i = ((Real.sqrt (p i) : ℝ) : ℂ) * fl.phi i 0 := hsym
    rw [hEq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [hM_norm]
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)

/-! ### Exact asymptotic floor `(4 + o(1)) q^2 ln(1/q)` (Table I & Appendix B) -/

/-- Exact asymptotic binary-entropy scaling for `t(q) ~ 2 q^2`:
`h(2 q^2 + 8 q^3) / (q^2 ln(1/q)) → 4` and `(2 q^2 + 8 q^3) ln 3 / (q^2 ln(1/q)) → 0` as `q → 0+`. -/
theorem flag_upper_asymptotic :
    Tendsto (fun q => (binEntNat (2 * q ^ 2 + 8 * q ^ 3) + (2 * q ^ 2 + 8 * q ^ 3) * Real.log 3) /
        (q ^ 2 * Real.log (1 / q)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 4) := by
  have hinv_top : Tendsto (fun q : ℝ => 1 / q) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have hlog_top : Tendsto (fun q : ℝ => Real.log (1 / q)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Real.tendsto_log_atTop.comp hinv_top
  -- t(q) / q^2 = 2 + 8*q → 2
  have ht_rat : Tendsto (fun q : ℝ => 2 + 8 * q) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
    have h1 : Tendsto (fun q : ℝ => q) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h2 := (tendsto_const_nhds (x := (2 : ℝ))).add ((tendsto_const_nhds (x := (8 : ℝ))).mul h1)
    simpa using h2
  -- -ln(2 q^2 + 8 q^3) / ln(1/q) = 2 - ln(2 + 8*q) / ln(1/q) → 2
  have hlog_rat : Tendsto (fun q : ℝ => -Real.log (2 * q ^ 2 + 8 * q ^ 3) / Real.log (1 / q))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
    have hlog28 : Tendsto (fun q : ℝ => Real.log (2 + 8 * q)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log 2)) :=
      (Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp ht_rat
    have hquot : Tendsto (fun q : ℝ => 2 - Real.log (2 + 8 * q) / Real.log (1 / q))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 - 0)) :=
      tendsto_const_nhds.sub (hlog28.div_atTop hlog_top)
    rw [sub_zero] at hquot
    refine hquot.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with q hq
    have hq0 : 0 < q := hq.1
    have hlog_pos : Real.log (1 / q) ≠ 0 :=
      (Real.log_pos (by rw [one_lt_div hq0]; linarith [hq.2])).ne'
    have hfac : 2 * q ^ 2 + 8 * q ^ 3 = (2 + 8 * q) * q ^ 2 := by ring
    rw [hfac, Real.log_mul (by linarith) (pow_pos hq0 2).ne', Real.log_pow]
    push_cast
    have hqinv : Real.log q = -Real.log (1 / q) := by rw [one_div, Real.log_inv, neg_neg]
    rw [hqinv]
    field_simp [hlog_pos]; ring
  -- -(1 - t) ln(1 - t) / (q^2 ln(1/q)) → 0 (since 0 ≤ -(1-t) ln(1-t) ≤ t for 0 ≤ t ≤ 1/2)
  have hrest_zero : Tendsto (fun q : ℝ =>
      (-((1 - (2 * q ^ 2 + 8 * q ^ 3)) * Real.log (1 - (2 * q ^ 2 + 8 * q ^ 3))) +
        (2 * q ^ 2 + 8 * q ^ 3) * Real.log 3) / (q ^ 2 * Real.log (1 / q)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hdom : Tendsto (fun q : ℝ => (2 + 8 * q) * (1 + Real.log 3) / Real.log (1 / q))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      (ht_rat.mul tendsto_const_nhds).div_atTop hlog_top
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 10)] with q hq
    have hq0 : 0 < q := hq.1
    have ht0 : 0 < 2 * q ^ 2 + 8 * q ^ 3 := by positivity
    have ht_half : 2 * q ^ 2 + 8 * q ^ 3 < 1 / 2 := by nlinarith [hq.2]
    have h1t_pos : 0 < 1 - (2 * q ^ 2 + 8 * q ^ 3) := by linarith
    have hlog_pos : 0 < Real.log (1 / q) := Real.log_pos (by rw [one_lt_div hq0]; linarith [hq.2])
    have hlog_1t_nonpos : Real.log (1 - (2 * q ^ 2 + 8 * q ^ 3)) ≤ 0 :=
      Real.log_nonpos h1t_pos.le (by linarith)
    have hlog_1t_ge : -((1 - (2 * q ^ 2 + 8 * q ^ 3)) * Real.log (1 - (2 * q ^ 2 + 8 * q ^ 3))) ≤
        2 * q ^ 2 + 8 * q ^ 3 := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t_pos)
      rw [Real.log_inv] at h
      have hmul := mul_le_mul_of_nonneg_left h h1t_pos.le
      have hcancel : (1 - (2 * q ^ 2 + 8 * q ^ 3)) * ((1 - (2 * q ^ 2 + 8 * q ^ 3))⁻¹ - 1) =
          2 * q ^ 2 + 8 * q ^ 3 := by
        rw [mul_sub, mul_inv_cancel₀ h1t_pos.ne', mul_one]; ring
      linarith
    have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hnum_nn : 0 ≤ -((1 - (2 * q ^ 2 + 8 * q ^ 3)) * Real.log (1 - (2 * q ^ 2 + 8 * q ^ 3))) +
        (2 * q ^ 2 + 8 * q ^ 3) * Real.log 3 := by nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum_nn (by positivity))]
    have hfac : (2 + 8 * q) * (1 + Real.log 3) / Real.log (1 / q) =
        ((2 * q ^ 2 + 8 * q ^ 3) * (1 + Real.log 3)) / (q ^ 2 * Real.log (1 / q)) := by
      field_simp [hq0.ne', hlog_pos.ne']
    rw [hfac]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hmain := (ht_rat.mul hlog_rat).add hrest_zero
  have h4 : (2 : ℝ) * 2 + 0 = 4 := by norm_num
  rw [h4] at hmain
  refine hmain.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with q hq
  have hq0 : 0 < q := hq.1
  have hlog_pos : Real.log (1 / q) ≠ 0 :=
    (Real.log_pos (by rw [one_lt_div hq0]; linarith [hq.2])).ne'
  unfold binEntNat
  field_simp [hq0.ne', hlog_pos]
  ring

/-- **Matching lower asymptotic floor** (Table I & Appendix B):
For any `ε > 0`, as `q → 0+`, every feasible flag family `fl : FeasibleFlags q` whose average
flag state has eigenvalues `lam` (`∑ lam_i = 1`, `lam_i ≥ 0`, `∑ lam_i^2 = Tr((Mᴴ M)^2)`)
and entropy `H(lam) ≤ 5 q^2 ln(1/q)` satisfies `(4 - ε) q^2 ln(1/q) ≤ H(lam)`. -/
theorem flag_lower_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0),
      ∀ (fl : FeasibleFlags q) (lam : Fin 4 → ℝ),
        (∀ i, 0 ≤ lam i) → (∑ i : Fin 4, lam i = 1) →
        (∑ i : Fin 4, lam i ^ 2 = ∑ a : Fin 4, ∑ b : Fin 4,
          Complex.normSq (∑ r : Fin 4, star (fl.M r a) * fl.M r b)) →
        shannonEntNat lam ≤ 5 * q ^ 2 * Real.log (1 / q) →
        (4 - ε) * q ^ 2 * Real.log (1 / q) ≤ shannonEntNat lam := by
  have hinv_top : Tendsto (fun q : ℝ => 1 / q) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have hlog_top : Tendsto (fun q : ℝ => Real.log (1 / q)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Real.tendsto_log_atTop.comp hinv_top
  -- Pick η ∈ (0, 1/2) so that 2 * (1 - η)^5 * (2 - η) > 4 - ε
  let η : ℝ := min (1 / 4) (ε / 40)
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
  have hη_le : η ≤ 1 / 4 := min_le_left _ _
  have h1η_pos : 0 < 1 - η := by linarith
  have hη_eps : η ≤ ε / 40 := min_le_right _ _
  -- q * ln(1/q) → 0 as q → 0+
  have hqlog_zero : Tendsto (fun q : ℝ => q * Real.log (1 / q)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : Tendsto (fun q : ℝ => q * Real.log q) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (Real.continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have h1 : Tendsto (fun q : ℝ => -(q * Real.log q)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have := h0.neg; rwa [neg_zero] at this
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q _
    rw [one_div, Real.log_inv]; ring
  filter_upwards [self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < min (1 / 100) (η ^ 2 / 32)),
    hqlog_zero.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η / 10)),
    hlog_top.eventually_gt_atTop (max 4 ((|Real.log (2 * (1 - η) ^ 5)| + 1) / η))]
    with q hq hq_small hqlog_small hlog_big
  intro fl lam hnn hsum hpurity hH_le
  have hq0 : 0 < q := hq_small.1
  have hq100 : q < 1 / 100 := lt_of_lt_of_le hq_small.2 (min_le_left _ _)
  have hqη : q < η ^ 2 / 32 := lt_of_lt_of_le hq_small.2 (min_le_right _ _)
  have hlog_pos : 0 < Real.log (1 / q) :=
    lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hlog_big.le)
  let δ := 1 - ∑ a : Fin 4, ∑ b : Fin 4,
    Complex.normSq (∑ r : Fin 4, star (fl.M r a) * fl.M r b)
  have hδ_le_H : δ ≤ shannonEntNat lam := by
    unfold δ; rw [← hpurity]; exact one_sub_purity_le_entropy hnn hsum
  have hδ_le : δ ≤ 5 * q ^ 2 * Real.log (1 / q) := hδ_le_H.trans hH_le
  -- Bound |M 0 1| and |M 0 2| below using flag_M0i_lower
  have hM_bound : ∀ i : Fin 4, (i = 1 ∨ i = 2) →
      (1 - η) * Real.sqrt (q * (1 - q)) ≤ ‖fl.M 0 i‖ := by
    intro i hi12
    have hne : i ≠ 0 := by rcases hi12 with rfl | rfl <;> decide
    have hpi : bb84Law q i = q * (1 - q) := by rcases hi12 with rfl | rfl <;> rfl
    have hlo := flag_M0i_lower hq0 (by linarith) fl i hne
    dsimp only at hlo
    rw [hpi] at hlo
    have h1q3 : (1 / 2 : ℝ) ≤ (1 - q) ^ 3 := by
      have : (99 / 100 : ℝ) ^ 3 ≤ (1 - q) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      linarith
    have hfrac1 : δ / (2 * bb84Law q 0 * (q * (1 - q))) ≤ η / 2 := by
      change δ / (2 * (1 - q) ^ 2 * (q * (1 - q))) ≤ η / 2
      have hden_pos : 0 < 2 * (1 - q) ^ 2 * (q * (1 - q)) := by
        have h1q : 0 < 1 - q := by linarith
        positivity
      rw [div_le_iff₀ hden_pos]
      have h1 : 5 * q ^ 2 * Real.log (1 / q) = 5 * q * (q * Real.log (1 / q)) := by ring
      have h2 : 2 * (1 - q) ^ 2 * (q * (1 - q)) = 2 * q * (1 - q) ^ 3 := by ring
      rw [h2]
      have h3 : 5 * q * (q * Real.log (1 / q)) ≤ 5 * q * (η / 10) :=
        mul_le_mul_of_nonneg_left hqlog_small.le (by linarith)
      have h4 : η / 2 * (2 * q * (1 / 2)) ≤ η / 2 * (2 * q * (1 - q) ^ 3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1q3 (by linarith)) (by linarith)
      linarith
    have hsqrt1 : 1 - η / 2 ≤ Real.sqrt (max (1 - δ / (2 * bb84Law q 0 * (q * (1 - q)))) 0) := by
      rw [Real.le_sqrt (by linarith) (le_max_right _ _)]
      have : (1 - η / 2) ^ 2 ≤ 1 - η / 2 := by
        have : (1 - η / 2) - (1 - η / 2) ^ 2 = (η / 2) * (1 - η / 2) := by ring
        linarith [mul_nonneg (show 0 ≤ η / 2 by linarith) (show 0 ≤ 1 - η / 2 by linarith)]
      exact le_trans (by linarith) (le_max_left _ _)
    have hsqrt2 : Real.sqrt ((1 - bb84Law q 0) / bb84Law q 0) ≤ η / 2 := by
      change Real.sqrt ((1 - (1 - q) ^ 2) / (1 - q) ^ 2) ≤ η / 2
      rw [Real.sqrt_le_left (by linarith)]
      have h1q2 : (1 / 2 : ℝ) ≤ (1 - q) ^ 2 := by
        have : (99 / 100 : ℝ) ^ 2 ≤ (1 - q) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
        linarith
      rw [div_le_iff₀ (by linarith)]
      have hnum : 1 - (1 - q) ^ 2 ≤ 2 * q := by
        have : 2 * q - (1 - (1 - q) ^ 2) = q ^ 2 := by ring
        linarith [sq_nonneg q]
      have hmul := mul_le_mul_of_nonneg_left h1q2 (sq_nonneg (η / 2))
      have hq_eta : 2 * q ≤ (η / 2) ^ 2 * (1 / 2) := by
        have : (η / 2) ^ 2 * (1 / 2) = η ^ 2 / 8 := by ring
        linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_left (show 1 - η ≤
        Real.sqrt (max (1 - δ / (2 * bb84Law q 0 * (q * (1 - q)))) 0) -
          Real.sqrt ((1 - bb84Law q 0) / bb84Law q 0) by linarith)
      (Real.sqrt_nonneg (q * (1 - q)))
    linarith
  have hM1 := hM_bound 1 (Or.inl rfl)
  have hM2 := hM_bound 2 (Or.inr rfl)
  have hM1_sq : (1 - η) ^ 2 * (q * (1 - q)) ≤ Complex.normSq (fl.M 0 1) := by
    rw [Complex.normSq_eq_norm_sq]
    have h := pow_le_pow_left₀ (mul_nonneg h1η_pos.le (Real.sqrt_nonneg _)) hM1 2
    rw [mul_pow, Real.sq_sqrt (by nlinarith)] at h; exact h
  have hM2_sq : (1 - η) ^ 2 * (q * (1 - q)) ≤ Complex.normSq (fl.M 0 2) := by
    rw [Complex.normSq_eq_norm_sq]
    have h := pow_le_pow_left₀ (mul_nonneg h1η_pos.le (Real.sqrt_nonneg _)) hM2 2
    rw [mul_pow, Real.sq_sqrt (by nlinarith)] at h; exact h
  have hobs := flag_sign_obstruction hq0.le (by linarith) fl
  have hδ_half : 2 * (1 - η) ^ 5 * q ^ 2 ≤ δ / 2 := by
    have hprod : ((1 - η) ^ 2 * (q * (1 - q))) * ((1 - η) ^ 2 * (q * (1 - q))) ≤
        Complex.normSq (fl.M 0 1) * Complex.normSq (fl.M 0 2) :=
      mul_le_mul hM1_sq hM2_sq (mul_nonneg (sq_nonneg _) (by nlinarith)) (Complex.normSq_nonneg _)
    have h1q_ge : 1 - η ≤ (1 - q) ^ 2 := by
      have : 2 * q ≤ η := by
        have : η ^ 2 ≤ η := by
          have : η - η ^ 2 = η * (1 - η) := by ring
          linarith [mul_nonneg hη_pos.le h1η_pos.le]
        linarith
      have : (1 - q) ^ 2 - (1 - 2 * q) = q ^ 2 := by ring
      linarith [sq_nonneg q]
    have h5 : 2 * (1 - η) ^ 5 * q ^ 2 ≤ 2 * (((1 - η) ^ 2 * (q * (1 - q))) * ((1 - η) ^ 2 * (q * (1 - q)))) := by
      have hrew : 2 * (((1 - η) ^ 2 * (q * (1 - q))) * ((1 - η) ^ 2 * (q * (1 - q)))) =
          2 * (1 - η) ^ 4 * (1 - q) ^ 2 * q ^ 2 := by ring
      rw [hrew]
      have hfac : 0 ≤ 2 * (1 - η) ^ 4 * q ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left h1q_ge hfac
      linarith
    linarith
  obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ lam Finset.univ_nonempty
  have hsand := flag_entropy_sandwich hnn hsum i0
  let t := 1 - lam i0
  have ht_ge : 2 * (1 - η) ^ 5 * q ^ 2 ≤ t := by
    have h1 : δ / 2 ≤ t := by
      unfold δ; rw [← hpurity]; exact hsand.2.2
    linarith
  have ht_le_half : t ≤ 1 / 2 := by
    by_contra hgt
    have hlam_lt : lam i0 < 1 / 2 := by unfold t at hgt; linarith
    have hpur_le : ∑ i : Fin 4, lam i ^ 2 ≤ 1 / 2 := by
      calc ∑ i : Fin 4, lam i ^ 2
          ≤ ∑ i : Fin 4, lam i * (1 / 2) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hli : lam i ≤ lam i0 := hi0_max i (Finset.mem_univ i)
            have := mul_le_mul_of_nonneg_left (hli.trans hlam_lt.le) (hnn i)
            linarith [sq (lam i)]
        _ = (∑ i : Fin 4, lam i) * (1 / 2) := (Finset.sum_mul _ _ _).symm
        _ = 1 / 2 := by rw [hsum, one_mul]
    have hδ_big : 1 / 2 ≤ δ := by unfold δ; rw [← hpurity]; linarith
    have h5_small : 5 * q ^ 2 * Real.log (1 / q) < 1 / 2 := by
      have h1 : 5 * q ^ 2 * Real.log (1 / q) = 5 * q * (q * Real.log (1 / q)) := by ring
      have h2 := mul_le_mul_of_nonneg_left hqlog_small.le (show 0 ≤ 5 * q by linarith)
      have h3 : 5 * q * (η / 10) < 1 / 2 := by nlinarith
      linarith
    linarith
  let t0 := 2 * (1 - η) ^ 5 * q ^ 2
  have ht0_pos : 0 < t0 := mul_pos (mul_pos (by norm_num) (pow_pos h1η_pos 5)) (pow_pos hq0 2)
  have ht0_le_half : t0 ≤ 1 / 2 := ht_ge.trans ht_le_half
  have hH_ge_ht0 : binEntNat t0 ≤ shannonEntNat lam :=
    (binEntNat_mono_half ⟨ht0_pos.le, ht0_le_half⟩ ⟨by linarith, ht_le_half⟩ ht_ge).trans hsand.1
  have hht0_ge : -(t0 * Real.log t0) ≤ binEntNat t0 := by
    unfold binEntNat
    have h1t0 : 0 < 1 - t0 := by linarith
    have hlog : Real.log (1 - t0) ≤ 0 := Real.log_nonpos h1t0.le (by linarith)
    have hmul : (1 - t0) * Real.log (1 - t0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1t0.le hlog
    linarith
  have hlog_t0 : (2 - η) * Real.log (1 / q) ≤ -Real.log t0 := by
    have hfac : Real.log t0 = Real.log (2 * (1 - η) ^ 5) - 2 * Real.log (1 / q) := by
      unfold t0
      rw [Real.log_mul (mul_pos (by norm_num) (pow_pos h1η_pos 5)).ne' (pow_pos hq0 2).ne',
        Real.log_pow, one_div, Real.log_inv]
      push_cast; ring
    have hbig : |Real.log (2 * (1 - η) ^ 5)| ≤ η * Real.log (1 / q) := by
      have h1 : (|Real.log (2 * (1 - η) ^ 5)| + 1) / η < Real.log (1 / q) :=
        lt_of_le_of_lt (le_max_right 4 _) hlog_big
      have h2 := (div_lt_iff₀ hη_pos).mp h1
      linarith
    have habs := le_abs_self (Real.log (2 * (1 - η) ^ 5))
    linarith
  have hbound1 : t0 * ((2 - η) * Real.log (1 / q)) ≤ shannonEntNat lam := by
    have := mul_le_mul_of_nonneg_left hlog_t0 ht0_pos.le
    linarith
  have hconst : 4 - ε ≤ 2 * (1 - η) ^ 5 * (2 - η) := by
    have h1 : 1 - 5 * η ≤ (1 - η) ^ 5 := by
      have hpow := one_add_mul_le_pow (a := -η) (by linarith) 5
      have hrew : 1 + (5 : ℕ) * (-η) = 1 - 5 * η := by push_cast; ring
      have hrew2 : 1 + -η = 1 - η := by ring
      rw [hrew, hrew2] at hpow
      exact hpow
    have h2 : 2 * (1 - 5 * η) * (2 - η) ≤ 2 * (1 - η) ^ 5 * (2 - η) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by linarith)
    have h3 : 4 - 22 * η ≤ 2 * (1 - 5 * η) * (2 - η) := by
      have : 2 * (1 - 5 * η) * (2 - η) - (4 - 22 * η) = 10 * η ^ 2 := by ring
      linarith [sq_nonneg η]
    linarith
  have hfinal := mul_le_mul_of_nonneg_right hconst (show 0 ≤ q ^ 2 * Real.log (1 / q) by positivity)
  have hrew : t0 * ((2 - η) * Real.log (1 / q)) = (2 * (1 - η) ^ 5 * (2 - η)) * (q ^ 2 * Real.log (1 / q)) := by
    unfold t0; ring
  linarith

end

end InfoTheory.PaperProofs.PauliHashingGap

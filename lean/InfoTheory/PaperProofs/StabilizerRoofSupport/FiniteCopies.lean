import InfoTheory.PaperProofs.StabilizerRoofSupport.CompactAttainment

/-!
# Theorem 3: Two-Copy Nonadditivity and One-Copy Increase under Stabilizer Operations

Formalizes Section V (Theorem 3, `thm:two`) of the manuscript:
- One-copy upper bound `h(ψ)^{2α} ≤ x^{2α} + c (1 - x)^{2α} + δ_r` on the support of `ρ_r`,
  with `δ_r = 2^{-(m+r)} + 2^{(1-α)(m+r)}`;
- Global tangent lower bound at `x = 1/2` for `-ln(x^p + c(1 - x)^p + δ)` when `c, δ` are
  sufficiently small, yielding Eq. (eq:lower):
    `C(ρ_r) ≥ -log₂(D + δ_r) / (α - 1)`, `D = 2^{-p}(1 + c)`;
- Explicit 8-state ensemble on `ρ_r^{⊗ 2}` with `h^p ≥ 4^{-p}(1 + 2^p c + c^2) > D^2`,
  yielding `C(ρ_r^{⊗ 2}) < 2 C(ρ_r)` for all sufficiently large `m` uniformly in `r ≥ 0`;
- Explicit 2-state ensemble `(u_0 ± v_0)/√2` on `ρ_0` with `h^p ≥ D + 2^{-m}(1/2 - 2^{1-p})`,
  yielding `C(ρ_0) < C(ρ_r)` for each such `m` and all sufficiently large `r`;
- Explicit deterministic stabilizer operations (`StabilizerInstrument`) mapping `ρ_0 ↦ ρ_r`
  and `ρ_r ↦ ρ_0`;
- **Theorem 3** (`thm:two`) packaging all three statements.
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

namespace InfoTheory.PaperProofs.StabilizerRoof

/-! ### One-copy error parameter `δ_r` and support upper bound -/

/-- One-copy error term `δ_r = 2^{-(m+r)} + 2^{(1-α)(m+r)}` from Section V. -/
noncomputable def deltaParam (α : ℝ) (m r : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(m + r : ℝ)) + (2 : ℝ) ^ ((1 - α) * (m + r : ℝ))

lemma deltaParam_pos (α : ℝ) (m r : ℕ) : 0 < deltaParam α m r := by
  unfold deltaParam; positivity

/-- One-copy `h^p` upper bound: for any unit vector `ψ = a • blockU m r + b • blockV m r`
with `x = |a|^2`, `pauliPowerSum α ψ ≤ x^{2α} + c (1 - x)^{2α} + δ_r`. -/
lemma oneCopy_pauliPowerSum_le {α : ℝ} (hα : 1 < α) (m r : ℕ) (a b : ℂ)
    (hnorm : Complex.normSq a + Complex.normSq b = 1) :
    let ψ : QubitVec (blockSize m r) := a • blockU m r + b • blockV m r
    let x : ℝ := Complex.normSq a
    pauliPowerSum α ψ ≤ x ^ (2 * α) + cParam α m * (1 - x) ^ (2 * α) + deltaParam α m r := by
  intro ψ x
  set p : ℝ := 2 * α
  have hp_pos : 0 < p := by dsimp [p]; linarith
  have hx0 : 0 ≤ x := Complex.normSq_nonneg a
  have h1x : Complex.normSq b = 1 - x := by linarith
  have h1x0 : 0 ≤ 1 - x := by rw [← h1x]; exact Complex.normSq_nonneg b
  have hψ_norm : qNormSq ψ = 1 := by
    have h1 := qInner_self ψ
    have hcomp : qInner ψ ψ = (Complex.normSq a + Complex.normSq b : ℂ) := by
      dsimp [ψ]
      have hadd_l : ∀ u₁ u₂ v : QubitVec (blockSize m r),
          qInner (u₁ + u₂) v = qInner u₁ v + qInner u₂ v := fun u₁ u₂ v => by
        simp only [qInner, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]
      have hadd_r : ∀ u v₁ v₂ : QubitVec (blockSize m r),
          qInner u (v₁ + v₂) = qInner u v₁ + qInner u v₂ := fun u v₁ v₂ => by
        simp only [qInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [hadd_l, hadd_r, hadd_r, qInner_smul_left, qInner_smul_left, qInner_smul_left,
        qInner_smul_left, qInner_smul_right, qInner_smul_right, qInner_smul_right, qInner_smul_right,
        qInner_self, qInner_self, blockU_normSq, blockV_normSq, qInner_blockU_blockV,
        ← qInner_conj_symm, qInner_blockU_blockV, star_zero]
      simp only [Complex.ofReal_one, mul_one, mul_zero, add_zero, zero_add]
      rw [complex_star_mul, complex_star_mul]
    rw [← Complex.ofReal_add, hnorm, Complex.ofReal_one] at hcomp
    exact Complex.ofReal_injective (h1.symm.trans hcomp)
  -- Split Pauli sum into flag F and data+tag Q
  have hsplit : pauliPowerSum α ψ =
      (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ (m + r) * ∑ Q : PauliString (m + r),
        ‖pauliBilinear (joinIdx (fun _ : Fin 1 => Pauli1.I) Q) ψ ψ‖ ^ p +
      (2 : ℝ)⁻¹ ^ (m + r) * ∑ Q : PauliString (m + r),
        ‖pauliBilinear (joinIdx (fun _ : Fin 1 => Pauli1.Z) Q) ψ ψ‖ ^ p) +
      (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ (m + r) * ∑ Q : PauliString (m + r),
        ‖pauliBilinear (joinIdx (fun _ : Fin 1 => Pauli1.X) Q) ψ ψ‖ ^ p +
      (2 : ℝ)⁻¹ ^ (m + r) * ∑ Q : PauliString (m + r),
        ‖pauliBilinear (joinIdx (fun _ : Fin 1 => Pauli1.Y) Q) ψ ψ‖ ^ p) := by
    unfold pauliPowerSum
    rw [sum_split_one]
    have h4 : ∀ g : Pauli1 → ℝ, ∑ F : Pauli1, g F = (g .I + g .Z) + (g .X + g .Y) := fun g => by
      rw [show (Finset.univ : Finset Pauli1) = {.I, .Z, .X, .Y} by decide]; simp [add_assoc]
    rw [h4, pow_add, pow_one]
    ring
  -- Evaluate pauliBilinear (joinIdx F Q) ψ ψ
  have hbil : ∀ (F : Pauli1) (Q : PauliString (m + r)),
      pauliBilinear (joinIdx (fun _ : Fin 1 => F) Q) ψ ψ =
      (x : ℂ) * (pauliBilinear (fun _ => F) ket0 ket0 * pauliBilinear Q (dataTagU m r) (dataTagU m r)) +
      star a * b * (pauliBilinear (fun _ => F) ket0 ket1 * pauliBilinear Q (dataTagU m r) (dataTagV m r)) +
      star b * a * (pauliBilinear (fun _ => F) ket1 ket0 * pauliBilinear Q (dataTagV m r) (dataTagU m r)) +
      ((1 - x : ℝ) : ℂ) * (pauliBilinear (fun _ => F) ket1 ket1 * pauliBilinear Q (dataTagV m r) (dataTagV m r)) := by
    intro F Q
    dsimp [ψ]
    rw [pauliBilinear_add_left, pauliBilinear_add_right, pauliBilinear_add_right,
      pauliBilinear_smul_left, pauliBilinear_smul_left, pauliBilinear_smul_right,
      pauliBilinear_smul_right, pauliBilinear_smul_left, pauliBilinear_smul_left,
      pauliBilinear_smul_right, pauliBilinear_smul_right]
    simp only [blockU, blockV, pauliBilinear_vecTensor_joinIdx]
    have ha : (starRingEnd ℂ) a * a = (x : ℂ) := by simpa [Complex.star_def] using complex_star_mul a
    have hb : (starRingEnd ℂ) b * b = ((1 - x : ℝ) : ℂ) := by
      simpa [Complex.star_def] using (by rw [complex_star_mul, h1x] : star b * b = ((1 - x : ℝ) : ℂ))
    simp only [Complex.star_def]
    linear_combination
      (pauliBilinear (fun _ => F) ket0 ket0 * pauliBilinear Q (dataTagU m r) (dataTagU m r)) * ha +
      (pauliBilinear (fun _ => F) ket1 ket1 * pauliBilinear Q (dataTagV m r) (dataTagV m r)) * hb
  -- Diagonal bound for F ∈ {I, Z}
  have hdiag : ∀ F : Pauli1, F = .I ∨ F = .Z →
      (2 : ℝ)⁻¹ ^ (m + r) * ∑ Q : PauliString (m + r),
        ‖pauliBilinear (joinIdx (fun _ : Fin 1 => F) Q) ψ ψ‖ ^ p ≤
      x ^ p + cParam α m * (1 - x) ^ p + (2 : ℝ) ^ (-(m + r : ℝ)) := by
    intro F hF
    have hF00 : ‖pauliBilinear (fun _ => F) ket0 ket0‖ = 1 := by
      rcases hF with rfl | rfl <;> simp [pauliBilinear_ket0_ket0]
    have hF11 : ‖pauliBilinear (fun _ => F) ket1 ket1‖ = 1 := by
      rcases hF with rfl | rfl <;> simp [pauliBilinear_one, ket1, pauli1Mat]
    have hF01 : pauliBilinear (fun _ => F) ket0 ket1 = 0 := by
      rcases hF with rfl | rfl <;> simp [pauliBilinear_one, ket0, ket1, pauli1Mat]
    have hF10 : pauliBilinear (fun _ => F) ket1 ket0 = 0 := by
      rcases hF with rfl | rfl <;> simp [pauliBilinear_one, ket0, ket1, pauli1Mat]
    have hQ_ne : ∀ Q : PauliString (m + r), Q ≠ pauliId (m + r) →
        ‖pauliBilinear (joinIdx (fun _ : Fin 1 => F) Q) ψ ψ‖ ^ p =
        x ^ p * ‖pauliBilinear Q (dataTagU m r) (dataTagU m r)‖ ^ p +
        (1 - x) ^ p * ‖pauliBilinear Q (dataTagV m r) (dataTagV m r)‖ ^ p := by
      intro Q hQ
      rcases dataTag_disjoint_support Q hQ with hU0 | hV0
      · rw [hbil, hF01, hF10, hU0]
        simp only [zero_mul, mul_zero, add_zero, zero_add, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg h1x0, hF11, one_mul, norm_zero, Real.zero_rpow hp_pos.ne']
        exact Real.mul_rpow h1x0 (norm_nonneg _)
      · rw [hbil, hF01, hF10, hV0]
        simp only [zero_mul, mul_zero, add_zero, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hx0, hF00, one_mul, norm_zero, Real.zero_rpow hp_pos.ne']
        exact Real.mul_rpow hx0 (norm_nonneg _)
    have hQ_id : ‖pauliBilinear (joinIdx (fun _ : Fin 1 => F) (pauliId (m + r))) ψ ψ‖ ^ p ≤ 1 := by
      have h1 := pauliBilinear_norm_le (joinIdx (fun _ : Fin 1 => F) (pauliId (m + r))) ψ ψ
      rw [hψ_norm, Real.sqrt_one, mul_one] at h1
      exact Real.rpow_le_one (norm_nonneg _) h1 hp_pos.le
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (pauliId (m + r)))]
    have herase : ∑ Q ∈ Finset.univ.erase (pauliId (m + r)),
        ‖pauliBilinear (joinIdx (fun _ : Fin 1 => F) Q) ψ ψ‖ ^ p ≤
        x ^ p * ∑ Q : PauliString (m + r), ‖pauliBilinear Q (dataTagU m r) (dataTagU m r)‖ ^ p +
        (1 - x) ^ p * ∑ Q : PauliString (m + r), ‖pauliBilinear Q (dataTagV m r) (dataTagV m r)‖ ^ p := by
      rw [Finset.sum_congr rfl (fun Q hQ => hQ_ne Q (Finset.ne_of_mem_erase hQ)),
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx0 p))
        (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg h1x0 p))
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) p)
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) p)
    have hU := pauliPowerSum_dataTagU hα m r
    have hV := pauliPowerSum_dataTagV hα m r
    have h2mr : (2 : ℝ)⁻¹ ^ (m + r) = (2 : ℝ) ^ (-(m + r : ℝ)) := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]; norm_cast
    calc (2 : ℝ)⁻¹ ^ (m + r) *
          (‖pauliBilinear (joinIdx (fun _ : Fin 1 => F) (pauliId (m + r))) ψ ψ‖ ^ p +
           ∑ Q ∈ Finset.univ.erase (pauliId (m + r)),
            ‖pauliBilinear (joinIdx (fun _ : Fin 1 => F) Q) ψ ψ‖ ^ p)
        ≤ (2 : ℝ)⁻¹ ^ (m + r) * (1 +
            (x ^ p * ∑ Q : PauliString (m + r), ‖pauliBilinear Q (dataTagU m r) (dataTagU m r)‖ ^ p +
             (1 - x) ^ p * ∑ Q : PauliString (m + r), ‖pauliBilinear Q (dataTagV m r) (dataTagV m r)‖ ^ p)) :=
          mul_le_mul_of_nonneg_left (add_le_add hQ_id herase) (by positivity)
      _ = x ^ p * ((2 : ℝ)⁻¹ ^ (m + r) * ∑ Q : PauliString (m + r),
            ‖pauliBilinear Q (dataTagU m r) (dataTagU m r)‖ ^ p) +
          (1 - x) ^ p * ((2 : ℝ)⁻¹ ^ (m + r) * ∑ Q : PauliString (m + r),
            ‖pauliBilinear Q (dataTagV m r) (dataTagV m r)‖ ^ p) +
          (2 : ℝ)⁻¹ ^ (m + r) := by ring
      _ = x ^ p + cParam α m * (1 - x) ^ p + (2 : ℝ) ^ (-(m + r : ℝ)) := by
          unfold pauliPowerSum at hU hV
          rw [hU, hV, h2mr]; ring
  -- Off-diagonal bound for F ∈ {X, Y}
  have hoff : ∀ F : Pauli1, F = .X ∨ F = .Y →
      (2 : ℝ)⁻¹ ^ (m + r) * ∑ Q : PauliString (m + r),
        ‖pauliBilinear (joinIdx (fun _ : Fin 1 => F) Q) ψ ψ‖ ^ p ≤
      (2 : ℝ) ^ ((1 - α) * (m + r : ℝ)) := by
    intro F hF
    have hF00 : pauliBilinear (fun _ => F) ket0 ket0 = 0 := by
      rcases hF with rfl | rfl <;> simp [pauliBilinear_ket0_ket0]
    have hF11 : pauliBilinear (fun _ => F) ket1 ket1 = 0 := by
      rcases hF with rfl | rfl <;> simp [pauliBilinear_one, ket1, pauli1Mat]
    have hF01 : ‖pauliBilinear (fun _ => F) ket0 ket1‖ = 1 := by
      rcases hF with rfl | rfl <;> simp [pauliBilinear_one, ket0, ket1, pauli1Mat]
    have hF10 : ‖pauliBilinear (fun _ => F) ket1 ket0‖ = 1 := by
      rcases hF with rfl | rfl <;> simp [pauliBilinear_one, ket0, ket1, pauli1Mat]
    have h2ab : 2 * ‖a‖ * ‖b‖ ≤ 1 := by
      have ha2 : ‖a‖ ^ 2 = x := Complex.sq_norm a
      have hb2 : ‖b‖ ^ 2 = 1 - x := by rw [Complex.sq_norm, h1x]
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    have hQ_pt : ∀ Q : PauliString (m + r),
        ‖pauliBilinear (joinIdx (fun _ : Fin 1 => F) Q) ψ ψ‖ ≤ (1 / Real.sqrt 2) ^ (m + r) := by
      intro Q
      rw [hbil, hF00, hF11]
      simp only [zero_mul, mul_zero, add_zero, zero_add]
      calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ = (2 * ‖a‖ * ‖b‖) * (1 / Real.sqrt 2) ^ (m + r) := by
            simp only [norm_mul, Complex.star_def, Complex.norm_conj, hF01, hF10, one_mul,
              norm_pauliBilinear_dataTag_cross, norm_pauliBilinear_dataTag_cross']
            ring
        _ ≤ 1 * (1 / Real.sqrt 2) ^ (m + r) :=
            mul_le_mul_of_nonneg_right h2ab (by positivity)
        _ = (1 / Real.sqrt 2) ^ (m + r) := one_mul _
    have hsum_le : ∑ Q : PauliString (m + r),
        ‖pauliBilinear (joinIdx (fun _ : Fin 1 => F) Q) ψ ψ‖ ^ p ≤
        (4 : ℝ) ^ (m + r) * ((1 / Real.sqrt 2) ^ (m + r)) ^ p := by
      calc ∑ Q : PauliString (m + r), _
          ≤ ∑ _Q : PauliString (m + r), ((1 / Real.sqrt 2) ^ (m + r)) ^ p :=
            Finset.sum_le_sum fun Q _ => Real.rpow_le_rpow (norm_nonneg _) (hQ_pt Q) hp_pos.le
        _ = (Fintype.card (PauliString (m + r)) : ℝ) * ((1 / Real.sqrt 2) ^ (m + r)) ^ p := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (4 : ℝ) ^ (m + r) * ((1 / Real.sqrt 2) ^ (m + r)) ^ p := by
            rw [Fintype.card_fun, Fintype.card_fin, show Fintype.card Pauli1 = 4 by decide]; norm_cast
    calc (2 : ℝ)⁻¹ ^ (m + r) * ∑ Q : PauliString (m + r),
          ‖pauliBilinear (joinIdx (fun _ : Fin 1 => F) Q) ψ ψ‖ ^ p
        ≤ (2 : ℝ)⁻¹ ^ (m + r) * ((4 : ℝ) ^ (m + r) * ((1 / Real.sqrt 2) ^ (m + r)) ^ p) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (2 : ℝ) ^ ((1 - α) * (m + r : ℝ)) := by
          have h1 : ((1 / Real.sqrt 2) ^ (m + r)) ^ p = (2 : ℝ) ^ (-α * (m + r : ℝ)) := by
            rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; push_cast; dsimp [p]; ring
          have h2 : (2 : ℝ)⁻¹ ^ (m + r) * (4 : ℝ) ^ (m + r) = (2 : ℝ) ^ (m + r : ℝ) := by
            rw [← mul_pow, show (2 : ℝ)⁻¹ * 4 = 2 by norm_num, ← Real.rpow_natCast]; norm_cast
          rw [← mul_assoc, h2, h1, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
  rw [hsplit]
  have hI := hdiag .I (Or.inl rfl)
  have hZ := hdiag .Z (Or.inr rfl)
  have hX := hoff .X (Or.inl rfl)
  have hY := hoff .Y (Or.inr rfl)
  unfold deltaParam
  linarith

/-! ### Global tangent lower bound at `x = 1/2` (Eq. `eq:lower`) -/

set_option maxHeartbeats 600000 in
/-- For `p > 2`, there exists `η₀ > 0` such that for all `0 < c ≤ η₀`, `0 < δ ≤ η₀`,
the tangent line to `g(x) = -ln(x^p + c(1 - x)^p + δ)` at `x = 1/2` is a global lower bound
on `[0, 1]`. -/
lemma tangent_lower_bound_neg_log {p : ℝ} (hp : 2 < p) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ (c δ : ℝ), 0 < c → c ≤ η₀ → 0 < δ → δ ≤ η₀ →
      ∃ slope : ℝ, ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        -Real.log ((1 / 2 : ℝ) ^ p * (1 + c) + δ) + slope * (x - 1 / 2) ≤
          -Real.log (x ^ p + c * (1 - x) ^ p + δ) := by
  -- Choose ε ∈ (0, 1/4] with ε^p < exp(-(p ln 2 + p + 1))
  let ε : ℝ := min (1 / 4) (Real.exp (-(Real.log 2 + 1 + 2 / p)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (Real.exp_pos _)
  have hε_le_quarter : ε ≤ 1 / 4 := min_le_left _ _
  have hε_le_exp : ε ≤ Real.exp (-(Real.log 2 + 1 + 2 / p)) := min_le_right _ _
  have hε_pow_lt : ε ^ p < Real.exp (-(p * Real.log 2 + p)) := by
    calc ε ^ p ≤ (Real.exp (-(Real.log 2 + 1 + 2 / p))) ^ p :=
          Real.rpow_le_rpow hε_pos.le hε_le_exp (by linarith)
      _ = Real.exp (-(Real.log 2 + 1 + 2 / p) * p) := (Real.exp_mul _ _).symm
      _ = Real.exp (-(p * Real.log 2 + p + 2)) := by
          congr 1; field_simp
      _ < Real.exp (-(p * Real.log 2 + p)) :=
          Real.exp_lt_exp.mpr (by linarith)
  let gap : ℝ := Real.exp (-(p * Real.log 2 + p)) - ε ^ p
  have hgap_pos : 0 < gap := sub_pos.mpr hε_pow_lt
  let η₀ : ℝ := min (1 / 2) (min (ε ^ (2 * p - 2) / (10 * p)) (gap / 2))
  have hη₀_pos : 0 < η₀ := by
    dsimp [η₀]
    refine lt_min (by norm_num) (lt_min ?_ (by linarith))
    have : 0 < ε ^ (2 * p - 2) := Real.rpow_pos_of_pos hε_pos _
    positivity
  refine ⟨η₀, hη₀_pos, fun c δ hc0 hcη hδ0 hδη => ?_⟩
  have hc_lt1 : c < 1 := lt_of_le_of_lt (hcη.trans (min_le_left _ _)) (by norm_num)
  have hcd_conv : c + δ ≤ ε ^ (2 * p - 2) / (5 * p) := by
    have h1 : c ≤ ε ^ (2 * p - 2) / (10 * p) := hcη.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : δ ≤ ε ^ (2 * p - 2) / (10 * p) := hδη.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h3 : ε ^ (2 * p - 2) / (10 * p) + ε ^ (2 * p - 2) / (10 * p) = ε ^ (2 * p - 2) / (5 * p) := by
      ring
    linarith
  have hcd_gap : c + δ ≤ gap := by
    have h1 : c ≤ gap / 2 := hcη.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : δ ≤ gap / 2 := hδη.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  let f : ℝ → ℝ := fun x => x ^ p + c * (1 - x) ^ p + δ
  let f' : ℝ → ℝ := fun x => p * x ^ (p - 1) - p * c * (1 - x) ^ (p - 1)
  let f'' : ℝ → ℝ := fun x => p * (p - 1) * (x ^ (p - 2) + c * (1 - x) ^ (p - 2))
  let g : ℝ → ℝ := fun x => -Real.log (f x)
  let g' : ℝ → ℝ := fun x => -f' x / f x
  have hf_pos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x := fun x hx => by
    dsimp [f]
    have h1 : 0 ≤ x ^ p := Real.rpow_nonneg hx.1 p
    have h2 : 0 ≤ c * (1 - x) ^ p := mul_nonneg hc0.le (Real.rpow_nonneg (by linarith [hx.2]) p)
    linarith
  have hf_half : f (1 / 2) = (1 / 2 : ℝ) ^ p * (1 + c) + δ := by
    dsimp [f]; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; ring
  refine ⟨g' (1 / 2), fun x hx0 hx1 => ?_⟩
  rw [← hf_half]
  by_cases hxε : x ≤ ε
  · -- Case 1: x ∈ [0, ε]
    have hfx_le : f x ≤ Real.exp (-(p * Real.log 2 + p)) := by
      have h1 : x ^ p ≤ ε ^ p := Real.rpow_le_rpow hx0 hxε (by linarith)
      have h2 : (1 - x) ^ p ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (by linarith)
      dsimp [f]; dsimp [gap] at hcd_gap
      have : c * (1 - x) ^ p ≤ c := by nlinarith
      linarith
    have hgx_ge : p * Real.log 2 + p ≤ g x := by
      have hlog := Real.log_le_log (hf_pos x ⟨hx0, hx1⟩) hfx_le
      rw [Real.log_exp] at hlog
      dsimp [g]; linarith
    -- Upper bound the tangent line at x ∈ [0, ε] by p ln 2 + p
    have hf'_half_pos : 0 < f' (1 / 2) := by
      dsimp [f']
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      have hfac : p * (1 / 2 : ℝ) ^ (p - 1) - p * c * (1 / 2 : ℝ) ^ (p - 1) =
          p * (1 - c) * (1 / 2 : ℝ) ^ (p - 1) := by ring
      rw [hfac]
      have h1c : 0 < 1 - c := by linarith
      positivity
    have hg'_half_neg : g' (1 / 2) ≤ 0 := by
      dsimp [g']
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (hf_pos (1 / 2) (by norm_num)).le
    have htan_le1 : g (1 / 2) + g' (1 / 2) * (x - 1 / 2) ≤
        g (1 / 2) + (1 / 2) * (f' (1 / 2) / f (1 / 2)) := by
      have h1 : g' (1 / 2) * (x - 1 / 2) ≤ g' (1 / 2) * (-(1 / 2)) :=
        mul_le_mul_of_nonpos_left (by linarith) hg'_half_neg
      have h2 : g' (1 / 2) * (-(1 / 2)) = (1 / 2) * (f' (1 / 2) / f (1 / 2)) := by
        dsimp [g']; ring
      linarith
    have hg_half_le : g (1 / 2) ≤ p * Real.log 2 := by
      dsimp [g]
      have h2p : (1 / 2 : ℝ) ^ p ≤ f (1 / 2) := by
        rw [hf_half]
        have hpos : 0 < (1 / 2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) _
        nlinarith
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) p) h2p
      rw [Real.log_rpow (by norm_num), one_div, Real.log_inv] at hlog
      linarith
    have hslope_le : (1 / 2) * (f' (1 / 2) / f (1 / 2)) ≤ p := by
      rw [show (1 / 2) * (f' (1 / 2) / f (1 / 2)) = ((1 / 2) * f' (1 / 2)) / f (1 / 2) by ring]
      rw [div_le_iff₀ (hf_pos (1 / 2) (by norm_num))]
      have hnum : (1 / 2) * f' (1 / 2) = p * (1 - c) * (1 / 2 : ℝ) ^ p := by
        dsimp [f']
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
        have hpow : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (p - 1) = (1 / 2 : ℝ) ^ p := by
          conv_lhs => arg 1; rw [← Real.rpow_one (1 / 2 : ℝ)]
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
          congr 1; ring
        calc (1 / 2) * (p * (1 / 2 : ℝ) ^ (p - 1) - p * c * (1 / 2 : ℝ) ^ (p - 1))
            = p * (1 - c) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (p - 1)) := by ring
          _ = p * (1 - c) * (1 / 2 : ℝ) ^ p := by rw [hpow]
      rw [hnum, hf_half]
      have hdiff : p * ((1 / 2 : ℝ) ^ p * (1 + c) + δ) - p * (1 - c) * (1 / 2 : ℝ) ^ p =
          2 * p * c * (1 / 2 : ℝ) ^ p + p * δ := by ring
      have hnn : 0 ≤ 2 * p * c * (1 / 2 : ℝ) ^ p + p * δ := by positivity
      linarith
    dsimp [g] at hgx_ge htan_le1
    linarith
  · -- Case 2: x ∈ (ε, 1] -> g'' ≥ 0 on [ε, 1] so g' is monotone on [ε, 1]
    have hxε' : ε ≤ x := le_of_not_ge hxε
    have hf_hasDeriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t := by
      intro t ht
      have h1 : HasDerivAt (fun u : ℝ => u ^ p) (p * t ^ (p - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')
      have h2_inner : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
        · rfl
        · ring
      have h2 : HasDerivAt (fun u : ℝ => c * (1 - u) ^ p) (-p * c * (1 - t) ^ (p - 1)) t := by
        have hr := h2_inner.rpow_const (p := p) (Or.inl (ne_of_gt (by linarith [ht.2])))
        have hmul := hr.const_mul c
        convert hmul using 1; ring
      have h3 := (h1.add h2).add_const δ
      convert h3 using 1; dsimp [f']; ring
    have hf'_hasDeriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f' (f'' t) t := by
      intro t ht
      have h1 : HasDerivAt (fun u : ℝ => p * u ^ (p - 1)) (p * (p - 1) * t ^ (p - 2)) t := by
        have hr := Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl ht.1.ne')
        have hm := hr.const_mul p
        convert hm using 1; ring
      have h2_inner : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
        · rfl
        · ring
      have h2 : HasDerivAt (fun u : ℝ => p * c * (1 - u) ^ (p - 1))
          (-(p * (p - 1) * c * (1 - t) ^ (p - 2))) t := by
        have hr := h2_inner.rpow_const (p := p - 1) (Or.inl (ne_of_gt (by linarith [ht.2])))
        have hm := hr.const_mul (p * c)
        convert hm using 1; ring
      convert h1.sub h2 using 1; dsimp [f'']; ring
    have hg_hasDeriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := by
      intro t ht
      have hlog := (hf_hasDeriv t ht).log (hf_pos t ⟨ht.1.le, ht.2.le⟩).ne'
      convert hlog.neg using 1; dsimp [g']; ring
    have hg'_hasDeriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt g' (((f' t) ^ 2 - f t * f'' t) / (f t) ^ 2) t := by
      intro t ht
      have hq := (hf'_hasDeriv t ht).neg.div (hf_hasDeriv t ht) (hf_pos t ⟨ht.1.le, ht.2.le⟩).ne'
      convert hq using 1; simp only [Pi.neg_apply]; ring
    have hg''_nn : ∀ t ∈ Set.Ioo ε 1, 0 ≤ ((f' t) ^ 2 - f t * f'' t) / (f t) ^ 2 := by
      intro t ht
      refine div_nonneg ?_ (sq_nonneg _)
      have ht0 : 0 ≤ t := le_trans hε_pos.le ht.1.le
      have ht1 : t ≤ 1 := ht.2.le
      have h1t0 : 0 ≤ 1 - t := by linarith
      have h1t1 : 1 - t ≤ 1 := by linarith
      have hprod_le1 : t ^ (p - 1) * (1 - t) ^ (p - 1) ≤ 1 :=
        (mul_le_of_le_one_left (Real.rpow_nonneg h1t0 _)
          (Real.rpow_le_one ht0 ht1 (by linarith))).trans (Real.rpow_le_one h1t0 h1t1 (by linarith))
      have hf'_sq : p ^ 2 * t ^ (2 * p - 2) - 2 * p ^ 2 * c ≤ (f' t) ^ 2 := by
        have hsq_t : (t ^ (p - 1)) ^ 2 = t ^ (2 * p - 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]; congr 1; push_cast; ring
        have hnn : 0 ≤ (p * c * (1 - t) ^ (p - 1)) ^ 2 := sq_nonneg _
        have hcross : 2 * p ^ 2 * c * (t ^ (p - 1) * (1 - t) ^ (p - 1)) ≤ 2 * p ^ 2 * c :=
          mul_le_of_le_one_right (by positivity) hprod_le1
        dsimp [f']
        have hexp : (p * t ^ (p - 1) - p * c * (1 - t) ^ (p - 1)) ^ 2 =
            p ^ 2 * (t ^ (p - 1)) ^ 2 - 2 * p ^ 2 * c * (t ^ (p - 1) * (1 - t) ^ (p - 1)) +
            (p * c * (1 - t) ^ (p - 1)) ^ 2 := by ring
        rw [hexp, hsq_t]; linarith
      have hff'' : f t * f'' t ≤ p * (p - 1) * t ^ (2 * p - 2) + p * (p - 1) * (3 * c + 2 * δ) := by
        have htp_mul : t ^ p * t ^ (p - 2) = t ^ (2 * p - 2) := by
          rw [← Real.rpow_add (lt_of_lt_of_le hε_pos ht.1.le)]; congr 1; ring
        have hA : t ^ p ≤ 1 := Real.rpow_le_one ht0 ht1 (by linarith)
        have hB : (1 - t) ^ p ≤ 1 := Real.rpow_le_one h1t0 h1t1 (by linarith)
        have hC : t ^ (p - 2) ≤ 1 := Real.rpow_le_one ht0 ht1 (by linarith)
        have hD : (1 - t) ^ (p - 2) ≤ 1 := Real.rpow_le_one h1t0 h1t1 (by linarith)
        have hC0 : 0 ≤ t ^ (p - 2) := Real.rpow_nonneg ht0 _
        have hD0 : 0 ≤ (1 - t) ^ (p - 2) := Real.rpow_nonneg h1t0 _
        have h1 : t ^ p * (1 - t) ^ (p - 2) ≤ 1 := (mul_le_of_le_one_left hD0 hA).trans hD
        have h2 : (1 - t) ^ p * t ^ (p - 2) ≤ 1 := (mul_le_of_le_one_left hC0 hB).trans hC
        have h3 : (1 - t) ^ p * (1 - t) ^ (p - 2) ≤ 1 := (mul_le_of_le_one_left hD0 hB).trans hD
        have hc2 : c ^ 2 ≤ c := by nlinarith
        have hprod_le : (t ^ p + c * (1 - t) ^ p + δ) * (t ^ (p - 2) + c * (1 - t) ^ (p - 2)) ≤
            t ^ (2 * p - 2) + 3 * c + 2 * δ := by
          have hexp : (t ^ p + c * (1 - t) ^ p + δ) * (t ^ (p - 2) + c * (1 - t) ^ (p - 2)) =
              t ^ p * t ^ (p - 2) + c * (t ^ p * (1 - t) ^ (p - 2)) +
              c * ((1 - t) ^ p * t ^ (p - 2)) + c ^ 2 * ((1 - t) ^ p * (1 - t) ^ (p - 2)) +
              δ * t ^ (p - 2) + (δ * c) * (1 - t) ^ (p - 2) := by ring
          rw [hexp, htp_mul]
          have h4 : c * (t ^ p * (1 - t) ^ (p - 2)) ≤ c := mul_le_of_le_one_right hc0.le h1
          have h5 : c * ((1 - t) ^ p * t ^ (p - 2)) ≤ c := mul_le_of_le_one_right hc0.le h2
          have h6 : c ^ 2 * ((1 - t) ^ p * (1 - t) ^ (p - 2)) ≤ c :=
            (mul_le_of_le_one_right (sq_nonneg c) h3).trans hc2
          have h7 : δ * t ^ (p - 2) ≤ δ := mul_le_of_le_one_right hδ0.le hC
          have h8 : (δ * c) * (1 - t) ^ (p - 2) ≤ δ := by
            calc (δ * c) * (1 - t) ^ (p - 2) ≤ δ * c := mul_le_of_le_one_right (by positivity) hD
              _ ≤ δ := mul_le_of_le_one_right hδ0.le hc_lt1.le
          linarith
        dsimp [f, f'']
        have hpp : 0 ≤ p * (p - 1) := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hprod_le hpp
        linarith
      have hε_le_t : ε ^ (2 * p - 2) ≤ t ^ (2 * p - 2) :=
        Real.rpow_le_rpow hε_pos.le ht.1.le (by linarith)
      have h5p : 5 * p ^ 2 * (c + δ) ≤ p * ε ^ (2 * p - 2) := by
        have hmul := mul_le_mul_of_nonneg_left hcd_conv (show 0 ≤ 5 * p ^ 2 by positivity)
        have hsimp : 5 * p ^ 2 * (ε ^ (2 * p - 2) / (5 * p)) = p * ε ^ (2 * p - 2) := by
          field_simp
        linarith
      have hcoeff_err : 2 * p ^ 2 * c + p * (p - 1) * (3 * c + 2 * δ) ≤ 5 * p ^ 2 * (c + δ) := by
        have hdiff : 5 * p ^ 2 * (c + δ) - (2 * p ^ 2 * c + p * (p - 1) * (3 * c + 2 * δ)) =
            3 * p * c + (3 * p ^ 2 + 2 * p) * δ := by ring
        have hnn : 0 ≤ 3 * p * c + (3 * p ^ 2 + 2 * p) * δ := by positivity
        linarith
      have hlead : p * ε ^ (2 * p - 2) ≤ (p ^ 2 - p * (p - 1)) * t ^ (2 * p - 2) := by
        have : p ^ 2 - p * (p - 1) = p := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left hε_le_t (by linarith)
      linarith
    -- Continuity of g and g' on [ε, 1]
    have hf_cont : ContinuousOn f (Set.Icc ε 1) := by
      refine ((continuousOn_id.rpow_const (fun _ _ => Or.inr (by linarith))).add
        (continuousOn_const.mul ((continuous_const.sub continuous_id).continuousOn.rpow_const
          (fun _ _ => Or.inr (by linarith))))).add continuousOn_const
    have hf'_cont : ContinuousOn f' (Set.Icc ε 1) := by
      refine (continuousOn_const.mul (continuousOn_id.rpow_const
        (fun _ _ => Or.inr (by linarith)))).sub
        (continuousOn_const.mul ((continuous_const.sub continuous_id).continuousOn.rpow_const
          (fun _ _ => Or.inr (by linarith))))
    have hg_cont : ContinuousOn g (Set.Icc ε 1) :=
      (hf_cont.log fun t ht => (hf_pos t ⟨le_trans hε_pos.le ht.1, ht.2⟩).ne').neg
    have hg'_cont : ContinuousOn g' (Set.Icc ε 1) :=
      hf'_cont.neg.div hf_cont fun t ht => (hf_pos t ⟨le_trans hε_pos.le ht.1, ht.2⟩).ne'
    -- Monotonicity of g' on [ε, 1] via MVT
    have hg'_mono : ∀ u v : ℝ, ε ≤ u → u ≤ v → v ≤ 1 → g' u ≤ g' v := by
      intro u v hu huv hv
      by_cases heq : u = v
      · subst heq; rfl
      have hlt : u < v := lt_of_le_of_ne huv heq
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g' _ hlt
        (hg'_cont.mono (Set.Icc_subset_Icc hu hv))
        (fun t ht => hg'_hasDeriv t ⟨lt_of_lt_of_le hε_pos (le_trans hu ht.1.le),
          lt_of_lt_of_le ht.2 hv⟩)
      have hnn := hg''_nn ξ ⟨lt_of_le_of_lt hu hξ.1, lt_of_lt_of_le hξ.2 hv⟩
      have hdiv_nn : 0 ≤ (g' v - g' u) / (v - u) := by rw [← hslope]; exact hnn
      have hdiff : 0 ≤ g' v - g' u := (div_nonneg_iff.mp hdiv_nn).elim
        (fun h => h.1) (fun h => absurd h.2 (not_le.mpr (sub_pos.mpr hlt)))
      linarith
    -- Apply MVT to g between x and 1/2
    by_cases hxh : x = 1 / 2
    · subst hxh; dsimp [f, g]; linarith
    · rcases lt_or_gt_of_ne hxh with hlt | hgt
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g _ hlt
          (hg_cont.mono (Set.Icc_subset_Icc hxε' (by norm_num)))
          (fun t ht => hg_hasDeriv t ⟨lt_of_lt_of_le hε_pos (le_trans hxε' ht.1.le),
            by linarith [ht.2]⟩)
        have hle : g' ξ ≤ g' (1 / 2) :=
          hg'_mono ξ (1 / 2) (le_trans hxε' hξ.1.le) hξ.2.le (by norm_num)
        have hdiff : g (1 / 2) - g x = g' ξ * (1 / 2 - x) := by
          have := (div_eq_iff (sub_pos.mpr hlt).ne').mp hslope.symm
          linarith
        dsimp [g] at hdiff ⊢
        nlinarith
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g _ hgt
          (hg_cont.mono (Set.Icc_subset_Icc (by linarith) hx1))
          (fun t ht => hg_hasDeriv t ⟨by linarith [ht.1], lt_of_lt_of_le ht.2 hx1⟩)
        have hge : g' (1 / 2) ≤ g' ξ :=
          hg'_mono (1 / 2) ξ (by linarith) hξ.1.le (le_trans hξ.2.le hx1)
        have hdiff : g x - g (1 / 2) = g' ξ * (x - 1 / 2) := by
          have := (div_eq_iff (sub_pos.mpr hgt).ne').mp hslope.symm
          linarith
        dsimp [g] at hdiff ⊢
        nlinarith

/-- Eq. (`eq:lower`): for `q = 1/2`, `α > 1`, whenever `cParam α m ≤ η₀` and
`deltaParam α m r ≤ η₀` (where `η₀` is from `tangent_lower_bound_neg_log`),
`C(ρ_r) ≥ -log₂(2^{-2α}(1 + c) + δ_r) / (α - 1)`. -/
lemma oneCopy_roofC_lower {α : ℝ} (hα : 1 < α) {m r : ℕ}
    {slope : ℝ}
    (htan : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      -Real.log ((1 / 2 : ℝ) ^ (2 * α) * (1 + cParam α m) + deltaParam α m r) +
        slope * (x - 1 / 2) ≤
      -Real.log (x ^ (2 * α) + cParam α m * (1 - x) ^ (2 * α) + deltaParam α m r)) :
    -Real.logb 2 ((1 / 2 : ℝ) ^ (2 * α) * (1 + cParam α m) + deltaParam α m r) / (α - 1) ≤
      roofC α (rhoFlag (1 / 2) (by norm_num) (by norm_num) m r) := by
  let ρ := rhoFlag (1 / 2) (by norm_num) (by norm_num) m r
  refine le_csInf (roofCSet_nonempty α ρ) ?_
  rintro _ ⟨E, rfl⟩
  -- For each component i with E.prob i > 0, express (E.state i).vec in the 1-copy word span
  -- Note: dmPow ρ 1 has (blockSize m r * 1) qubits; we work directly on blockSize m r qubits!
  have hspan_one : ∀ i : Fin E.card, 0 < E.prob i →
      (E.state i).vec =
        qInner (blockU m r) (E.state i).vec • blockU m r +
        qInner (blockV m r) (E.state i).vec • blockV m r := by
    intro i hi
    let ψ := (E.state i).vec
    let a := qInner (blockU m r) ψ
    let b := qInner (blockV m r) ψ
    let φ := ψ - (a • blockU m r + b • blockV m r)
    have hq_sub : ∀ u v₁ v₂ : QubitVec (blockSize m r),
        qInner u (v₁ - v₂) = qInner u v₁ - qInner u v₂ := fun u v₁ v₂ => by
      simp only [qInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    have hq_add : ∀ u v₁ v₂ : QubitVec (blockSize m r),
        qInner u (v₁ + v₂) = qInner u v₁ + qInner u v₂ := fun u v₁ v₂ => by
      simp only [qInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have hu_orth : qInner (blockU m r) φ = 0 := by
      dsimp [φ]
      rw [hq_sub, hq_add, qInner_smul_right, qInner_smul_right, qInner_self, blockU_normSq,
        qInner_blockU_blockV]
      simp [a]
    have hvu : qInner (blockV m r) (blockU m r) = 0 := by
      rw [← qInner_conj_symm, qInner_blockU_blockV, star_zero]
    have hv_orth : qInner (blockV m r) φ = 0 := by
      dsimp [φ]
      rw [hq_sub, hq_add, qInner_smul_right, qInner_smul_right, qInner_self, blockV_normSq, hvu]
      simp [b]
    have hquad : ∀ (v u : QubitVec (blockSize m r)),
        (star v ⬝ᵥ (proj u).mulVec v) = (Complex.normSq (qInner u v) : ℂ) := by
      intro v u
      simp only [dotProduct, Matrix.mulVec, proj, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
      have h1 : ∑ x, ∑ y, star (v x) * (u x * star (u y) * v y) =
          (∑ x, star (v x) * u x) * (∑ y, star (u y) * v y) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      rw [h1, show (∑ x, star (v x) * u x) = star (qInner u v) by rw [qInner_conj_symm]; rfl]
      exact complex_star_mul (qInner u v)
    have hzero : star φ ⬝ᵥ ρ.mat.mulVec φ = 0 := by
      dsimp [ρ, rhoFlag]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, dotProduct_smul]
      simp [hquad, hu_orth, hv_orth]
    have hE : star φ ⬝ᵥ ρ.mat.mulVec φ =
        ((∑ l : Fin E.card, E.prob l * Complex.normSq (qInner (E.state l).vec φ) : ℝ) : ℂ) := by
      rw [← E.decomp]
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
        smul_eq_mul, hquad]
      push_cast; rfl
    have hsum0 : ∑ l : Fin E.card, E.prob l * Complex.normSq (qInner (E.state l).vec φ) = 0 :=
      Complex.ofReal_injective (hE.symm.trans hzero)
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ =>
      mul_nonneg (E.prob_nonneg l) (Complex.normSq_nonneg _))).mp hsum0 i (Finset.mem_univ i)
    have hinner0 : qInner ψ φ = 0 :=
      Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hterm0).resolve_left hi.ne')
    have hphi_self : qInner φ φ = 0 := by
      have hsub_l : ∀ u₁ u₂ v : QubitVec (blockSize m r),
          qInner (u₁ - u₂) v = qInner u₁ v - qInner u₂ v := fun u₁ u₂ v => by
        simp only [qInner, Pi.sub_apply, star_sub, sub_mul, Finset.sum_sub_distrib]
      have hadd_l : ∀ u₁ u₂ v : QubitVec (blockSize m r),
          qInner (u₁ + u₂) v = qInner u₁ v + qInner u₂ v := fun u₁ u₂ v => by
        simp only [qInner, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]
      dsimp [φ]
      rw [hsub_l, hadd_l, qInner_smul_left, qInner_smul_left, hinner0, hu_orth, hv_orth]
      simp
    have hphi0 : φ = 0 := (qNormSq_eq_zero_iff φ).mp (Complex.ofReal_injective (by
      rw [← qInner_self, hphi_self, Complex.ofReal_zero]))
    exact sub_eq_zero.mp hphi0
  -- Marginal of x_i = |⟨u | ψ_i⟩|^2 is 1/2
  have hmarg : ∑ i : Fin E.card, E.prob i * Complex.normSq (qInner (blockU m r) (E.state i).vec) = 1 / 2 := by
    have hquad : ∀ (v u : QubitVec (blockSize m r)),
        (star v ⬝ᵥ (proj u).mulVec v) = (Complex.normSq (qInner v u) : ℂ) := by
      intro v u
      simp only [dotProduct, Matrix.mulVec, proj, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
      have h1 : ∑ x, ∑ y, star (v x) * (u x * star (u y) * v y) =
          (∑ x, star (v x) * u x) * (∑ y, star (u y) * v y) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      rw [h1, show (∑ y, star (u y) * v y) = star (qInner v u) by rw [qInner_conj_symm]; rfl]
      exact complex_mul_star (qInner v u)
    have hlhs : star (blockU m r) ⬝ᵥ ρ.mat.mulVec (blockU m r) =
        ((∑ i : Fin E.card, E.prob i * Complex.normSq (qInner (blockU m r) (E.state i).vec) : ℝ) : ℂ) := by
      rw [← E.decomp]
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
        smul_eq_mul, hquad]
      push_cast; rfl
    have hrhs : star (blockU m r) ⬝ᵥ ρ.mat.mulVec (blockU m r) = ((1 / 2 : ℝ) : ℂ) := by
      dsimp [ρ, rhoFlag]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, dotProduct_smul]
      simp [hquad, qInner_self, blockU_normSq, qInner_blockU_blockV]
      norm_num
    exact Complex.ofReal_injective (hlhs.symm.trans hrhs)
  -- Apply oneCopy_pauliPowerSum_le and tangent bound to each component
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα1 : 0 < α - 1 := by linarith
  let c_ln : ℝ := 1 / ((α - 1) * Real.log 2)
  have hc_ln_pos : 0 < c_ln := by positivity
  have hterm : ∀ i : Fin E.card,
      E.prob i * (c_ln * (-Real.log ((1 / 2 : ℝ) ^ (2 * α) * (1 + cParam α m) + deltaParam α m r) +
        slope * (Complex.normSq (qInner (blockU m r) (E.state i).vec) - 1 / 2))) ≤
      E.prob i * stabEntropy α (E.state i).vec := by
    intro i
    by_cases hi : E.prob i = 0
    · simp [hi]
    · have hipos : 0 < E.prob i := lt_of_le_of_ne (E.prob_nonneg i) (Ne.symm hi)
      refine mul_le_mul_of_nonneg_left ?_ hipos.le
      have hsp := hspan_one i hipos
      let a := qInner (blockU m r) (E.state i).vec
      let b := qInner (blockV m r) (E.state i).vec
      have hnorm_ab : Complex.normSq a + Complex.normSq b = 1 := by
        have h1 := (E.state i).normSq_eq_one
        have h2 : qInner (E.state i).vec (E.state i).vec = (Complex.normSq a + Complex.normSq b : ℂ) := by
          rw [hsp]
          have hadd_l : ∀ u₁ u₂ v : QubitVec (blockSize m r),
              qInner (u₁ + u₂) v = qInner u₁ v + qInner u₂ v := fun u₁ u₂ v => by
            simp only [qInner, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]
          have hadd_r : ∀ u v₁ v₂ : QubitVec (blockSize m r),
              qInner u (v₁ + v₂) = qInner u v₁ + qInner u v₂ := fun u v₁ v₂ => by
            simp only [qInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          have hvu : qInner (blockV m r) (blockU m r) = 0 := by
            rw [← qInner_conj_symm, qInner_blockU_blockV, star_zero]
          rw [hadd_l, hadd_r, hadd_r, qInner_smul_left, qInner_smul_left, qInner_smul_left,
            qInner_smul_left, qInner_smul_right, qInner_smul_right, qInner_smul_right,
            qInner_smul_right, qInner_self, qInner_self, blockU_normSq, blockV_normSq,
            qInner_blockU_blockV, hvu]
          simp only [Complex.ofReal_one, mul_one, mul_zero, add_zero, zero_add]
          rw [complex_star_mul, complex_star_mul]
        rw [qInner_self, h1, ← Complex.ofReal_add] at h2
        exact Complex.ofReal_injective h2.symm
      have hps_le := oneCopy_pauliPowerSum_le hα m r a b hnorm_ab
      rw [← hsp] at hps_le
      have hlog_le : -Real.log (Complex.normSq a ^ (2 * α) +
          cParam α m * (1 - Complex.normSq a) ^ (2 * α) + deltaParam α m r) ≤
          -Real.log (pauliPowerSum α (E.state i).vec) :=
        neg_le_neg (Real.log_le_log (pauliPowerSum_pos (α := α) (E.state i)) hps_le)
      have hx0 : 0 ≤ Complex.normSq a := Complex.normSq_nonneg a
      have hx1 : Complex.normSq a ≤ 1 := by linarith [Complex.normSq_nonneg b]
      have htan_i := htan (Complex.normSq a) hx0 hx1
      have hse : stabEntropy α (E.state i).vec = c_ln * (-Real.log (pauliPowerSum α (E.state i).vec)) := by
        rw [stabEntropy_eq_log_powerSum hα (E.state i)]
        unfold Real.logb; dsimp [c_ln]; field_simp
      rw [hse]
      exact mul_le_mul_of_nonneg_left (htan_i.trans hlog_le) hc_ln_pos.le
  calc -Real.logb 2 ((1 / 2 : ℝ) ^ (2 * α) * (1 + cParam α m) + deltaParam α m r) / (α - 1)
      = ∑ i : Fin E.card, E.prob i *
          (c_ln * (-Real.log ((1 / 2 : ℝ) ^ (2 * α) * (1 + cParam α m) + deltaParam α m r) +
            slope * (Complex.normSq (qInner (blockU m r) (E.state i).vec) - 1 / 2))) := by
        have hsum_x : ∑ i : Fin E.card, E.prob i *
            (Complex.normSq (qInner (blockU m r) (E.state i).vec) - 1 / 2) = 0 := by
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, E.sum_prob, one_mul, hmarg, sub_self]
        have hexpand : ∀ i : Fin E.card,
            E.prob i * (c_ln * (-Real.log ((1 / 2 : ℝ) ^ (2 * α) * (1 + cParam α m) + deltaParam α m r) +
              slope * (Complex.normSq (qInner (blockU m r) (E.state i).vec) - 1 / 2))) =
            E.prob i * (c_ln * (-Real.log ((1 / 2 : ℝ) ^ (2 * α) * (1 + cParam α m) + deltaParam α m r))) +
            (c_ln * slope) * (E.prob i * (Complex.normSq (qInner (blockU m r) (E.state i).vec) - 1 / 2)) := by
          intro i; ring
        simp_rw [hexpand]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, E.sum_prob, one_mul,
          ← Finset.mul_sum, hsum_x, mul_zero, add_zero]
        unfold Real.logb; dsimp [c_ln]; field_simp
    _ ≤ ∑ i : Fin E.card, E.prob i * stabEntropy α (E.state i).vec :=
        Finset.sum_le_sum fun i _ => hterm i

/-! ### Two-copy 8-state ensemble upper bound on `C(ρ_r^{⊗ 2})` -/

/-- Elementary inequality: for `p ≥ 2` and real `a, b`,
`(|a + b|^p + |a - b|^p) / 2 ≥ |a|^p + |b|^p`. -/
lemma rpow_avg_pm_ge {p : ℝ} (hp : 2 ≤ p) (a b : ℝ) :
    |a| ^ p + |b| ^ p ≤ (|a + b| ^ p + |a - b| ^ p) / 2 := by
  have hq : 1 ≤ p / 2 := by linarith
  -- Step 1: (|a+b|^p + |a-b|^p)/2 ≥ (a^2 + b^2)^{p/2} by convexity of t ↦ t^{p/2}
  have h1 : (a ^ 2 + b ^ 2) ^ (p / 2) ≤ (|a + b| ^ p + |a - b| ^ p) / 2 := by
    have hconv := (convexOn_rpow hq).2 (show (0 : ℝ) ≤ (a + b) ^ 2 from sq_nonneg _)
      (show (0 : ℝ) ≤ (a - b) ^ 2 from sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at hconv
    have hmid : (1 / 2 : ℝ) * (a + b) ^ 2 + 1 / 2 * (a - b) ^ 2 = a ^ 2 + b ^ 2 := by ring
    have hsq1 : ((a + b) ^ 2) ^ (p / 2) = |a + b| ^ p := by
      rw [← sq_abs (a + b), ← Real.rpow_two |a + b|, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; ring
    have hsq2 : ((a - b) ^ 2) ^ (p / 2) = |a - b| ^ p := by
      rw [← sq_abs (a - b), ← Real.rpow_two |a - b|, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; ring
    rw [hmid, hsq1, hsq2] at hconv
    linarith
  -- Step 2: |a|^p + |b|^p ≤ (a^2 + b^2)^{p/2} since (u + v)^q ≥ u^q + v^q for u, v ≥ 0, q ≥ 1
  have h2 : |a| ^ p + |b| ^ p ≤ (a ^ 2 + b ^ 2) ^ (p / 2) := by
    set u : ℝ := a ^ 2
    set v : ℝ := b ^ 2
    have hu : 0 ≤ u := sq_nonneg a
    have hv : 0 ≤ v := sq_nonneg b
    have hau : |a| ^ p = u ^ (p / 2) := by
      dsimp [u]; rw [← sq_abs a, ← Real.rpow_two |a|, ← Real.rpow_mul (abs_nonneg _)]; congr 1; ring
    have hbv : |b| ^ p = v ^ (p / 2) := by
      dsimp [v]; rw [← sq_abs b, ← Real.rpow_two |b|, ← Real.rpow_mul (abs_nonneg _)]; congr 1; ring
    rw [hau, hbv]
    by_cases huv : u + v = 0
    · have hu0 : u = 0 := by linarith
      have hv0 : v = 0 := by linarith
      rw [hu0, hv0, add_zero, Real.zero_rpow (by linarith : p / 2 ≠ 0), add_zero]
    · have huv_pos : 0 < u + v := lt_of_le_of_ne (by linarith) (Ne.symm huv)
      have hru : (u / (u + v)) ^ (p / 2) ≤ u / (u + v) := by
        conv_rhs => rw [← Real.rpow_one (u / (u + v))]
        exact Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hu huv_pos.le)
          ((div_le_one huv_pos).mpr (by linarith)) (by norm_num) hq
      have hrv : (v / (u + v)) ^ (p / 2) ≤ v / (u + v) := by
        conv_rhs => rw [← Real.rpow_one (v / (u + v))]
        exact Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hv huv_pos.le)
          ((div_le_one huv_pos).mpr (by linarith)) (by norm_num) hq
      have hsum : (u / (u + v)) ^ (p / 2) + (v / (u + v)) ^ (p / 2) ≤ 1 := by
        have : u / (u + v) + v / (u + v) = 1 := by rw [← add_div, div_self huv_pos.ne']
        linarith
      rw [Real.div_rpow hu huv_pos.le, Real.div_rpow hv huv_pos.le, ← add_div,
        div_le_one (Real.rpow_pos_of_pos huv_pos _)] at hsum
      exact hsum
  exact h2.trans h1

/-- Sign function `±1` for a `Bool`. -/
def boolSign (b : Bool) : ℂ := if b then -1 else 1

lemma boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> simp [boolSign]

lemma star_boolSign (b : Bool) : star (boolSign b) = boolSign b := by
  cases b <;> simp [boolSign]

/-- The 8-state ensemble for `ρ_r^{⊗ 2}` from Theorem 3 (`q = 1/2`):
`choice = false` has weights `(1/4, 1/2, 0, 1/4)` on `(00, 01, 10, 11)` with flag signs `(s₁, s₂)`;
`choice = true` has weights `(1/4, 0, 1/2, 1/4)` on `(00, 01, 10, 11)` with flag signs `(s₁, s₂)`. -/
noncomputable def twoCopyVec (m r : ℕ) (choice s₁ s₂ : Bool) :
    QubitVec (blockSize m r * 2) :=
  let u := blockU m r
  let v := blockV m r
  let f : Bool → Bool → QubitVec (blockSize m r * 2) := fun b₁ b₂ =>
    vecTensor (vecTensor (fun _ => 1) (if b₁ then v else u)) (if b₂ then v else u)
  if choice then
    ((1 / 2 : ℝ) : ℂ) • f false false +
    (boolSign s₁ * ((1 / Real.sqrt 2 : ℝ) : ℂ)) • f true false +
    (boolSign s₁ * boolSign s₂ * ((1 / 2 : ℝ) : ℂ)) • f true true
  else
    ((1 / 2 : ℝ) : ℂ) • f false false +
    (boolSign s₂ * ((1 / Real.sqrt 2 : ℝ) : ℂ)) • f false true +
    (boolSign s₁ * boolSign s₂ * ((1 / 2 : ℝ) : ℂ)) • f true true

lemma twoCopyVec_eq_wordCombo (m r : ℕ) (choice s₁ s₂ : Bool) :
    twoCopyVec m r choice s₁ s₂ = wordCombo m r 2 (fun b : Fin 2 → Bool =>
      match b 0, b 1 with
      | false, false => ((1 / 2 : ℝ) : ℂ)
      | false, true => if choice then 0 else boolSign s₂ * ((1 / Real.sqrt 2 : ℝ) : ℂ)
      | true, false => if choice then boolSign s₁ * ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0
      | true, true => boolSign s₁ * boolSign s₂ * ((1 / 2 : ℝ) : ℂ)) := by
  let w : (Fin 2 → Bool) → ℂ := fun b =>
    match b 0, b 1 with
    | false, false => ((1 / 2 : ℝ) : ℂ)
    | false, true => if choice then 0 else boolSign s₂ * ((1 / Real.sqrt 2 : ℝ) : ℂ)
    | true, false => if choice then boolSign s₁ * ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0
    | true, true => boolSign s₁ * boolSign s₂ * ((1 / 2 : ℝ) : ℂ)
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun b => (b 0, b 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun b => by funext i; fin_cases i <;> rfl
      right_inv := fun p => by ext <;> rfl }
  have hsum : wordCombo m r 2 w =
      w (e.symm (false, false)) • wordVec m r 2 (e.symm (false, false)) +
      w (e.symm (false, true)) • wordVec m r 2 (e.symm (false, true)) +
      w (e.symm (true, false)) • wordVec m r 2 (e.symm (true, false)) +
      w (e.symm (true, true)) • wordVec m r 2 (e.symm (true, true)) := by
    unfold wordCombo
    rw [Fintype.sum_equiv e _ (fun p => w (e.symm p) • wordVec m r 2 (e.symm p))
      (fun b => by rw [e.symm_apply_apply])]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    abel
  rw [hsum]
  have hwv : ∀ b₁ b₂ : Bool,
      wordVec m r 2 (e.symm (b₁, b₂)) =
        vecTensor (vecTensor (fun _ => 1) (if b₁ then blockV m r else blockU m r))
          (if b₂ then blockV m r else blockU m r) := by
    intro b₁ b₂; rfl
  rw [hwv, hwv, hwv, hwv]
  cases choice <;> simp [twoCopyVec, w, e]

lemma twoCopyVec_normSq (m r : ℕ) (choice s₁ s₂ : Bool) :
    qNormSq (twoCopyVec m r choice s₁ s₂) = 1 := by
  rw [twoCopyVec_eq_wordCombo, qNormSq_wordCombo]
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun b => (b 0, b 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun b => by funext i; fin_cases i <;> rfl
      right_inv := fun p => by ext <;> rfl }
  refine (Fintype.sum_equiv e _ (fun p : Bool × Bool => Complex.normSq (match p.1, p.2 with
      | false, false => ((1 / 2 : ℝ) : ℂ)
      | false, true => if choice then 0 else boolSign s₂ * ((1 / Real.sqrt 2 : ℝ) : ℂ)
      | true, false => if choice then boolSign s₁ * ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0
      | true, true => boolSign s₁ * boolSign s₂ * ((1 / 2 : ℝ) : ℂ))) (fun _ => rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  have hsq : Complex.normSq ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [Complex.normSq_ofReal, ← sq, one_div, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hbs : ∀ b : Bool, Complex.normSq (boolSign b) = 1 := fun b => by cases b <;> simp [boolSign]
  cases choice <;> simp [Fintype.sum_bool, map_mul, hbs, hsq] <;> norm_num

set_option maxHeartbeats 800000 in
/-- Two-copy upper bound on `roofC`:
`roofC α (dmPow ρ 2) ≤ -log₂(4^{-2α}(1 + 2^{2α} c + c^2)) / (α - 1)`. -/
lemma twoCopy_roofC_upper {α : ℝ} (hα : 1 < α) (m r : ℕ) :
    let ρ := rhoFlag (1 / 2) (by norm_num) (by norm_num) m r
    let p := 2 * α
    roofC α (dmPow ρ 2) ≤
      -Real.logb 2 ((1 / 4 : ℝ) ^ p * (1 + (2 : ℝ) ^ p * cParam α m + (cParam α m) ^ 2)) / (α - 1) := by
  intro ρ p
  have hp2 : 2 < p := by dsimp [p]; linarith
  have hp_pos : 0 < p := by linarith
  let idxEquiv : Fin 8 ≃ Bool × Bool × Bool :=
    (Fintype.equivFin (Bool × Bool × Bool)).symm
  -- Build the 8-state PureEnsemble for dmPow ρ 2
  have hdecomp : ∑ x : Bool × Bool × Bool, ((1 / 8 : ℝ) : ℂ) •
      proj (twoCopyVec m r x.1 x.2.1 x.2.2) = (dmPow ρ 2).mat := by
    -- Express both sides in the 4-word basis
    let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun b => (b 0, b 1)
        invFun := fun p i => if i = 0 then p.1 else p.2
        left_inv := fun b => by funext i; fin_cases i <;> rfl
        right_inv := fun p => by ext <;> rfl }
    have hrhs : (dmPow ρ 2).mat =
        ((1 / 4 : ℝ) : ℂ) • proj (wordVec m r 2 (e2.symm (false, false))) +
        ((1 / 4 : ℝ) : ℂ) • proj (wordVec m r 2 (e2.symm (false, true))) +
        ((1 / 4 : ℝ) : ℂ) • proj (wordVec m r 2 (e2.symm (true, false))) +
        ((1 / 4 : ℝ) : ℂ) • proj (wordVec m r 2 (e2.symm (true, true))) := by
      rw [dmPow_rhoFlag_mat]
      rw [Fintype.sum_equiv e2 _ (fun q => (wordProb (1 / 2) (e2.symm q) : ℂ) •
        proj (wordVec m r 2 (e2.symm q))) (fun b => by rw [e2.symm_apply_apply])]
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, wordProb, Fin.prod_univ_two, e2]
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      norm_num; ring
    rw [hrhs]
    -- Expand LHS over (choice, s₁, s₂) ∈ Bool × Bool × Bool
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    dsimp only
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, proj, Matrix.of_apply,
      twoCopyVec, boolSign, Bool.false_eq_true, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
      star_add, star_mul', star_one, star_neg, Complex.star_def, Complex.conj_ofReal]
    have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      norm_cast; rw [← sq, one_div, inv_pow, Real.sq_sqrt (by norm_num), one_div]
    -- Match wordVec with f
    have h00 : wordVec m r 2 (e2.symm (false, false)) =
        vecTensor (vecTensor (fun _ => 1) (blockU m r)) (blockU m r) := rfl
    have h01 : wordVec m r 2 (e2.symm (false, true)) =
        vecTensor (vecTensor (fun _ => 1) (blockU m r)) (blockV m r) := rfl
    have h10 : wordVec m r 2 (e2.symm (true, false)) =
        vecTensor (vecTensor (fun _ => 1) (blockV m r)) (blockU m r) := rfl
    have h11 : wordVec m r 2 (e2.symm (true, true)) =
        vecTensor (vecTensor (fun _ => 1) (blockV m r)) (blockV m r) := rfl
    rw [h00, h01, h10, h11]
    set v00a := vecTensor (vecTensor (fun _ => 1) (blockU m r)) (blockU m r) a
    set v00b := (starRingEnd ℂ) (vecTensor (vecTensor (fun _ => 1) (blockU m r)) (blockU m r) b)
    set v01a := vecTensor (vecTensor (fun _ => 1) (blockU m r)) (blockV m r) a
    set v01b := (starRingEnd ℂ) (vecTensor (vecTensor (fun _ => 1) (blockU m r)) (blockV m r) b)
    set v10a := vecTensor (vecTensor (fun _ => 1) (blockV m r)) (blockU m r) a
    set v10b := (starRingEnd ℂ) (vecTensor (vecTensor (fun _ => 1) (blockV m r)) (blockU m r) b)
    set v11a := vecTensor (vecTensor (fun _ => 1) (blockV m r)) (blockV m r) a
    set v11b := (starRingEnd ℂ) (vecTensor (vecTensor (fun _ => 1) (blockV m r)) (blockV m r) b)
    have hsq' : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
      rw [sq]; simpa [one_div] using hsq
    push_cast
    linear_combination (1 / 2 : ℂ) * (v01a * v01b + v10a * v10b) * hsq'
  let E : PureEnsemble (dmPow ρ 2) :=
    { card := 8
      prob := fun _ => 1 / 8
      state := fun i => ⟨twoCopyVec m r (idxEquiv i).1 (idxEquiv i).2.1 (idxEquiv i).2.2,
        twoCopyVec_normSq m r _ _ _⟩
      prob_nonneg := fun _ => by norm_num
      sum_prob := by simp
      decomp := by
        rw [Fintype.sum_equiv idxEquiv _ (fun x => ((1 / 8 : ℝ) : ℂ) •
          proj (twoCopyVec m r x.1 x.2.1 x.2.2)) (fun _ => rfl)]
        exact hdecomp }
  -- Lower bound pauliPowerSum on each of the 8 states by retaining only I, Z on both flags
  have hps_lb : ∀ (choice s₁ s₂ : Bool),
      (1 / 4 : ℝ) ^ p * (1 + (2 : ℝ) ^ p * cParam α m + (cParam α m) ^ 2) ≤
      pauliPowerSum α (twoCopyVec m r choice s₁ s₂) := by
    intro choice s₁ s₂
    -- Helper: split PauliString (blockSize m r * 2) into (F₁, Q₁, F₂, Q₂)
    -- Note blockSize m r * 2 = (0 + blockSize m r) + blockSize m r
    let ψ := twoCopyVec m r choice s₁ s₂
    let u := blockU m r
    let v := blockV m r
    let dtU := dataTagU m r
    let dtV := dataTagV m r
    -- Map (F₁, Q₁, F₂, Q₂) → PauliString (blockSize m r * 2)
    let mkP : Pauli1 → PauliString (m + r) → Pauli1 → PauliString (m + r) →
        PauliString (blockSize m r * 2) := fun F₁ Q₁ F₂ Q₂ =>
      joinIdx (joinIdx (pauliId 0) (joinIdx (fun _ : Fin 1 => F₁) Q₁))
        (joinIdx (fun _ : Fin 1 => F₂) Q₂)
    have hmkP_inj : Function.Injective (fun t : (Pauli1 × PauliString (m + r)) ×
        (Pauli1 × PauliString (m + r)) => mkP t.1.1 t.1.2 t.2.1 t.2.2) := by
      intro ⟨⟨F₁, Q₁⟩, ⟨F₂, Q₂⟩⟩ ⟨⟨F₁', Q₁'⟩, ⟨F₂', Q₂'⟩⟩ h
      dsimp [mkP] at h
      have h12 := (splitEquiv (0 + blockSize m r) (blockSize m r) Pauli1).symm.injective
        (show (splitEquiv (0 + blockSize m r) (blockSize m r) Pauli1).symm
            (joinIdx (pauliId 0) (joinIdx (fun _ : Fin 1 => F₁) Q₁), joinIdx (fun _ : Fin 1 => F₂) Q₂) =
          (splitEquiv (0 + blockSize m r) (blockSize m r) Pauli1).symm
            (joinIdx (pauliId 0) (joinIdx (fun _ : Fin 1 => F₁') Q₁'), joinIdx (fun _ : Fin 1 => F₂') Q₂') from h)
      have h1 := congrArg Prod.fst h12
      have h2 := congrArg Prod.snd h12
      dsimp only at h1 h2
      have h1' := congrArg Prod.snd ((splitEquiv 0 (blockSize m r) Pauli1).symm.injective
        (show (splitEquiv 0 (blockSize m r) Pauli1).symm (pauliId 0, joinIdx (fun _ : Fin 1 => F₁) Q₁) =
          (splitEquiv 0 (blockSize m r) Pauli1).symm (pauliId 0, joinIdx (fun _ : Fin 1 => F₁') Q₁') from h1))
      dsimp only at h1'
      have hF1Q1 := (splitEquiv 1 (m + r) Pauli1).symm.injective
        (show (splitEquiv 1 (m + r) Pauli1).symm (fun _ => F₁, Q₁) =
          (splitEquiv 1 (m + r) Pauli1).symm (fun _ => F₁', Q₁') from h1')
      have hF2Q2 := (splitEquiv 1 (m + r) Pauli1).symm.injective
        (show (splitEquiv 1 (m + r) Pauli1).symm (fun _ => F₂, Q₂) =
          (splitEquiv 1 (m + r) Pauli1).symm (fun _ => F₂', Q₂') from h2)
      have hF1 : F₁ = F₁' := congrFun (congrArg Prod.fst hF1Q1) 0
      have hQ1 : Q₁ = Q₁' := congrArg Prod.snd hF1Q1
      have hF2 : F₂ = F₂' := congrFun (congrArg Prod.fst hF2Q2) 0
      have hQ2 : Q₂ = Q₂' := congrArg Prod.snd hF2Q2
      subst hF1; subst hQ1; subst hF2; subst hQ2; rfl
    -- Retain only F₁, F₂ ∈ {I, Z} (mapped via Bool: false ↦ I, true ↦ Z)
    let diagP : Bool → Pauli1 := fun b => if b then .Z else .I
    have hdiag_inj : Function.Injective diagP := by
      intro a b h; cases a <;> cases b <;> simp [diagP] at h ⊢
    let emb : (Bool × Bool) × (PauliString (m + r) × PauliString (m + r)) ↪
        PauliString (blockSize m r * 2) :=
      ⟨fun t => mkP (diagP t.1.1) t.2.1 (diagP t.1.2) t.2.2, by
        intro ⟨⟨a₁, a₂⟩, ⟨Q₁, Q₂⟩⟩ ⟨⟨b₁, b₂⟩, ⟨R₁, R₂⟩⟩ h
        have h' := hmkP_inj (a₁ := ((diagP a₁, Q₁), (diagP a₂, Q₂)))
          (a₂ := ((diagP b₁, R₁), (diagP b₂, R₂))) h
        have h1 : diagP a₁ = diagP b₁ := congrArg (fun t => t.1.1) h'
        have h2 : Q₁ = R₁ := congrArg (fun t => t.1.2) h'
        have h3 : diagP a₂ = diagP b₂ := congrArg (fun t => t.2.1) h'
        have h4 : Q₂ = R₂ := congrArg (fun t => t.2.2) h'
        rw [hdiag_inj h1, hdiag_inj h3, h2, h4]⟩
    have hsum_ge : ∑ t : (Bool × Bool) × (PauliString (m + r) × PauliString (m + r)),
        ‖pauliBilinear (emb t) ψ ψ‖ ^ p ≤
        ∑ P : PauliString (blockSize m r * 2), ‖pauliBilinear P ψ ψ‖ ^ p := by
      rw [← Finset.sum_map Finset.univ emb (fun P => ‖pauliBilinear P ψ ψ‖ ^ p)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) p)
    -- Evaluate pauliBilinear (emb ((b₁, b₂), (Q₁, Q₂))) ψ ψ for real diagonal terms!
    have hbil_diag : ∀ (b₁ b₂ : Bool) (Q₁ Q₂ : PauliString (m + r)),
        let u₁ := (pauliBilinear Q₁ dtU dtU).re
        let v₁ := (pauliBilinear Q₁ dtV dtV).re
        let u₂ := (pauliBilinear Q₂ dtU dtU).re
        let v₂ := (pauliBilinear Q₂ dtV dtV).re
        let σ₁ : ℝ := if b₁ then -1 else 1
        let σ₂ : ℝ := if b₂ then -1 else 1
        ‖pauliBilinear (emb ((b₁, b₂), (Q₁, Q₂))) ψ ψ‖ =
          if choice then
            |(1 / 4 : ℝ) * (u₁ * u₂) + (1 / 2 : ℝ) * σ₁ * (v₁ * u₂) +
              (1 / 4 : ℝ) * (σ₁ * σ₂) * (v₁ * v₂)|
          else
            |(1 / 4 : ℝ) * (u₁ * u₂) + (1 / 2 : ℝ) * σ₂ * (u₁ * v₂) +
              (1 / 4 : ℝ) * (σ₁ * σ₂) * (v₁ * v₂)| := by
      intro b₁ b₂ Q₁ Q₂
      dsimp only
      have hreal : ∀ (Q : PauliString (m + r)) (w : QubitVec (m + r)),
          pauliBilinear Q w w = ((pauliBilinear Q w w).re : ℂ) := fun Q w => by
        apply Complex.ext
        · simp
        · exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using pauliBilinear_self_real Q w)
      have hF00 : ∀ b : Bool, pauliBilinear (fun _ => diagP b) ket0 ket0 = 1 := fun b => by
        cases b <;> simp [diagP, pauliBilinear_ket0_ket0]
      have hF11 : ∀ b : Bool, pauliBilinear (fun _ => diagP b) ket1 ket1 =
          ((if b then (-1 : ℝ) else 1 : ℝ) : ℂ) := fun b => by
        cases b <;> simp [diagP, pauliBilinear_one, ket1, pauli1Mat]
      have hF01 : ∀ b : Bool, pauliBilinear (fun _ => diagP b) ket0 ket1 = 0 := fun b => by
        cases b <;> simp [diagP, pauliBilinear_one, ket0, ket1, pauli1Mat]
      have hF10 : ∀ b : Bool, pauliBilinear (fun _ => diagP b) ket1 ket0 = 0 := fun b => by
        cases b <;> simp [diagP, pauliBilinear_one, ket0, ket1, pauli1Mat]
      have h0_bil : ∀ (P : PauliString 0) (u v : QubitVec 0),
          pauliBilinear P u v = star (u default) * v default := fun P u v => by
        simp [pauliBilinear, pauliMat]
        exact congrArg₂ (fun x y => (starRingEnd ℂ) (u x) * v y)
          (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      have hsq2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
        norm_cast; rw [← sq, one_div, inv_pow, Real.sq_sqrt (by norm_num), one_div]
      have hbs_sq : ∀ s : Bool, star (boolSign s) * boolSign s = 1 := fun s => by
        rw [star_boolSign, boolSign_mul_self]
      have hval : pauliBilinear (emb ((b₁, b₂), (Q₁, Q₂))) ψ ψ =
          ((if choice then
            (1 / 4 : ℝ) * ((pauliBilinear Q₁ dtU dtU).re * (pauliBilinear Q₂ dtU dtU).re) +
            (1 / 2 : ℝ) * (if b₁ then -1 else 1) *
              ((pauliBilinear Q₁ dtV dtV).re * (pauliBilinear Q₂ dtU dtU).re) +
            (1 / 4 : ℝ) * ((if b₁ then -1 else 1) * (if b₂ then -1 else 1)) *
              ((pauliBilinear Q₁ dtV dtV).re * (pauliBilinear Q₂ dtV dtV).re)
          else
            (1 / 4 : ℝ) * ((pauliBilinear Q₁ dtU dtU).re * (pauliBilinear Q₂ dtU dtU).re) +
            (1 / 2 : ℝ) * (if b₂ then -1 else 1) *
              ((pauliBilinear Q₁ dtU dtU).re * (pauliBilinear Q₂ dtV dtV).re) +
            (1 / 4 : ℝ) * ((if b₁ then -1 else 1) * (if b₂ then -1 else 1)) *
              ((pauliBilinear Q₁ dtV dtV).re * (pauliBilinear Q₂ dtV dtV).re) : ℝ) : ℂ) := by
        change pauliBilinear (mkP (diagP b₁) Q₁ (diagP b₂) Q₂) ψ ψ = _
        cases choice
        · simp only [ψ, twoCopyVec, Bool.false_eq_true, ↓reduceIte, mkP]
          simp only [pauliBilinear_add_left, pauliBilinear_add_right, pauliBilinear_smul_left,
            pauliBilinear_smul_right, pauliBilinear_vecTensor_joinIdx, blockU, blockV,
            h0_bil, hF00, hF11, hF01, hF10, mul_zero, zero_mul, add_zero, zero_add,
            one_mul, mul_one, star_mul', star_boolSign, Complex.star_def, Complex.conj_ofReal]
          rw [hreal Q₁ dtU, hreal Q₁ dtV, hreal Q₂ dtU, hreal Q₂ dtV]
          simp only [Complex.ofReal_re, map_one, one_mul]
          have h1 : boolSign s₂ ^ 2 = 1 := by rw [sq]; exact boolSign_mul_self s₂
          have h2 : boolSign s₁ ^ 2 = 1 := by rw [sq]; exact boolSign_mul_self s₁
          have hsq2' : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
            rw [sq]; simpa [one_div] using hsq2
          cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
            (push_cast; ring_nf; rw [h1, h2, hsq2']; ring)
        · simp only [ψ, twoCopyVec, Bool.false_eq_true, ↓reduceIte, mkP]
          simp only [pauliBilinear_add_left, pauliBilinear_add_right, pauliBilinear_smul_left,
            pauliBilinear_smul_right, pauliBilinear_vecTensor_joinIdx, blockU, blockV,
            h0_bil, hF00, hF11, hF01, hF10, mul_zero, zero_mul, add_zero, zero_add,
            one_mul, mul_one, star_mul', star_boolSign, Complex.star_def, Complex.conj_ofReal]
          rw [hreal Q₁ dtU, hreal Q₁ dtV, hreal Q₂ dtU, hreal Q₂ dtV]
          simp only [Complex.ofReal_re, map_one, one_mul]
          have h1 : boolSign s₂ ^ 2 = 1 := by rw [sq]; exact boolSign_mul_self s₂
          have h2 : boolSign s₁ ^ 2 = 1 := by rw [sq]; exact boolSign_mul_self s₁
          have hsq2' : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
            rw [sq]; simpa [one_div] using hsq2
          cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
            (push_cast; ring_nf; rw [h1, h2, hsq2']; ring)
      rw [hval, Complex.norm_real, Real.norm_eq_abs]
      cases choice <;> rfl
    -- For each (Q₁, Q₂), averaging over (b₁, b₂) gives ≥ |A|^p + |B|^p + |C|^p
    have havg_Q : ∀ Q₁ Q₂ : PauliString (m + r),
        (1 / 4 : ℝ) * ∑ bb : Bool × Bool, ‖pauliBilinear (emb (bb, (Q₁, Q₂))) ψ ψ‖ ^ p ≥
          (1 / 4 : ℝ) ^ p * (‖pauliBilinear Q₁ dtU dtU‖ ^ p * ‖pauliBilinear Q₂ dtU dtU‖ ^ p) +
          (1 / 2 : ℝ) ^ p * (if choice then
            ‖pauliBilinear Q₁ dtV dtV‖ ^ p * ‖pauliBilinear Q₂ dtU dtU‖ ^ p
          else
            ‖pauliBilinear Q₁ dtU dtU‖ ^ p * ‖pauliBilinear Q₂ dtV dtV‖ ^ p) +
          (1 / 4 : ℝ) ^ p * (‖pauliBilinear Q₁ dtV dtV‖ ^ p * ‖pauliBilinear Q₂ dtV dtV‖ ^ p) := by
      intro Q₁ Q₂
      have habs_eq : ∀ (Q : PauliString (m + r)) (w : QubitVec (m + r)),
          |(pauliBilinear Q w w).re| = ‖pauliBilinear Q w w‖ := fun Q w => by
        have h0 : (pauliBilinear Q w w).im = 0 :=
          Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using pauliBilinear_self_real Q w)
        rw [Complex.norm_def, Complex.normSq_apply, h0]; simp [Real.sqrt_mul_self_eq_abs]
      set u₁ := (pauliBilinear Q₁ dtU dtU).re
      set v₁ := (pauliBilinear Q₁ dtV dtV).re
      set u₂ := (pauliBilinear Q₂ dtU dtU).re
      set v₂ := (pauliBilinear Q₂ dtV dtV).re
      have h4sum : (1 / 4 : ℝ) * ∑ bb : Bool × Bool, ‖pauliBilinear (emb (bb, (Q₁, Q₂))) ψ ψ‖ ^ p =
          ((‖pauliBilinear (emb ((false, false), (Q₁, Q₂))) ψ ψ‖ ^ p +
            ‖pauliBilinear (emb ((true, false), (Q₁, Q₂))) ψ ψ‖ ^ p) / 2 +
           (‖pauliBilinear (emb ((false, true), (Q₁, Q₂))) ψ ψ‖ ^ p +
            ‖pauliBilinear (emb ((true, true), (Q₁, Q₂))) ψ ψ‖ ^ p) / 2) / 2 := by
        rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]; ring
      have h4sum' : (1 / 4 : ℝ) * ∑ bb : Bool × Bool, ‖pauliBilinear (emb (bb, (Q₁, Q₂))) ψ ψ‖ ^ p =
          ((‖pauliBilinear (emb ((false, false), (Q₁, Q₂))) ψ ψ‖ ^ p +
            ‖pauliBilinear (emb ((false, true), (Q₁, Q₂))) ψ ψ‖ ^ p) / 2 +
           (‖pauliBilinear (emb ((true, false), (Q₁, Q₂))) ψ ψ‖ ^ p +
            ‖pauliBilinear (emb ((true, true), (Q₁, Q₂))) ψ ψ‖ ^ p) / 2) / 2 := by
        rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]; ring
      cases choice
      · -- choice = false: average over b₁ first (eliminating C = (1/4) v₁ v₂), then over b₂
        rw [h4sum]
        simp only [hbil_diag, Bool.false_eq_true, ↓reduceIte]
        set A := (1 / 4 : ℝ) * (u₁ * u₂)
        set B := (1 / 2 : ℝ) * (u₁ * v₂)
        set C := (1 / 4 : ℝ) * (v₁ * v₂)
        have hstep1 := rpow_avg_pm_ge hp2.le (A + B) C
        have hstep2 := rpow_avg_pm_ge hp2.le (A - B) C
        have hstep3 := rpow_avg_pm_ge hp2.le A B
        have heq1 : |(1 / 4 : ℝ) * (u₁ * u₂) + (1 / 2 : ℝ) * 1 * (u₁ * v₂) +
            (1 / 4 : ℝ) * (1 * 1) * (v₁ * v₂)| = |(A + B) + C| := by congr 1; ring
        have heq2 : |(1 / 4 : ℝ) * (u₁ * u₂) + (1 / 2 : ℝ) * 1 * (u₁ * v₂) +
            (1 / 4 : ℝ) * (-1 * 1) * (v₁ * v₂)| = |(A + B) - C| := by congr 1; ring
        have heq3 : |(1 / 4 : ℝ) * (u₁ * u₂) + (1 / 2 : ℝ) * -1 * (u₁ * v₂) +
            (1 / 4 : ℝ) * (1 * -1) * (v₁ * v₂)| = |(A - B) - C| := by congr 1; ring
        have heq4 : |(1 / 4 : ℝ) * (u₁ * u₂) + (1 / 2 : ℝ) * -1 * (u₁ * v₂) +
            (1 / 4 : ℝ) * (-1 * -1) * (v₁ * v₂)| = |(A - B) + C| := by congr 1; ring
        rw [heq1, heq2, heq3, heq4]
        have hcomb : |A| ^ p + |B| ^ p + |C| ^ p ≤
            ((|(A + B) + C| ^ p + |(A + B) - C| ^ p) / 2 +
             (|(A - B) - C| ^ p + |(A - B) + C| ^ p) / 2) / 2 := by linarith
        refine le_trans (le_of_eq ?_) hcomb
        simp only [A, B, C, u₁, v₁, u₂, v₂, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), habs_eq]
        rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
          Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
          Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      · -- choice = true: average over b₂ first (eliminating C = (1/4) v₁ v₂), then over b₁
        rw [h4sum']
        simp only [hbil_diag, Bool.false_eq_true, ↓reduceIte]
        set A := (1 / 4 : ℝ) * (u₁ * u₂)
        set B := (1 / 2 : ℝ) * (v₁ * u₂)
        set C := (1 / 4 : ℝ) * (v₁ * v₂)
        have hstep1 := rpow_avg_pm_ge hp2.le (A + B) C
        have hstep2 := rpow_avg_pm_ge hp2.le (A - B) C
        have hstep3 := rpow_avg_pm_ge hp2.le A B
        have heq1 : |(1 / 4 : ℝ) * (u₁ * u₂) + (1 / 2 : ℝ) * 1 * (v₁ * u₂) +
            (1 / 4 : ℝ) * (1 * 1) * (v₁ * v₂)| = |(A + B) + C| := by congr 1; ring
        have heq2 : |(1 / 4 : ℝ) * (u₁ * u₂) + (1 / 2 : ℝ) * 1 * (v₁ * u₂) +
            (1 / 4 : ℝ) * (1 * -1) * (v₁ * v₂)| = |(A + B) - C| := by congr 1; ring
        have heq3 : |(1 / 4 : ℝ) * (u₁ * u₂) + (1 / 2 : ℝ) * -1 * (v₁ * u₂) +
            (1 / 4 : ℝ) * (-1 * 1) * (v₁ * v₂)| = |(A - B) - C| := by congr 1; ring
        have heq4 : |(1 / 4 : ℝ) * (u₁ * u₂) + (1 / 2 : ℝ) * -1 * (v₁ * u₂) +
            (1 / 4 : ℝ) * (-1 * -1) * (v₁ * v₂)| = |(A - B) + C| := by congr 1; ring
        rw [heq1, heq2, heq3, heq4]
        have hcomb : |A| ^ p + |B| ^ p + |C| ^ p ≤
            ((|(A + B) + C| ^ p + |(A + B) - C| ^ p) / 2 +
             (|(A - B) - C| ^ p + |(A - B) + C| ^ p) / 2) / 2 := by linarith
        refine le_trans (le_of_eq ?_) hcomb
        simp only [A, B, C, u₁, v₁, u₂, v₂, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), habs_eq]
        rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
          Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
          Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    -- Sum havg_Q over (Q₁, Q₂) and multiply by 2^{-2(m+r)}
    have hnorm_fac : (2 : ℝ)⁻¹ ^ (blockSize m r * 2) =
        (1 / 4 : ℝ) * ((2 : ℝ)⁻¹ ^ (m + r) * (2 : ℝ)⁻¹ ^ (m + r)) := by
      have : blockSize m r * 2 = 2 + ((m + r) + (m + r)) := by dsimp [blockSize]; omega
      rw [this, pow_add, pow_add]; norm_num
    have hU := pauliPowerSum_dataTagU hα m r
    have hV := pauliPowerSum_dataTagV hα m r
    have h2p_eq : (1 / 2 : ℝ) ^ p = (1 / 4 : ℝ) ^ p * (2 : ℝ) ^ p := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    calc (1 / 4 : ℝ) ^ p * (1 + (2 : ℝ) ^ p * cParam α m + (cParam α m) ^ 2)
        = (1 / 4 : ℝ) ^ p * (1 * 1) + (1 / 2 : ℝ) ^ p * (if choice then cParam α m * 1 else 1 * cParam α m) +
          (1 / 4 : ℝ) ^ p * (cParam α m * cParam α m) := by
            rw [h2p_eq]; cases choice <;> simp <;> ring
      _ = (2 : ℝ)⁻¹ ^ (m + r) * (2 : ℝ)⁻¹ ^ (m + r) *
          ∑ QQ : PauliString (m + r) × PauliString (m + r),
            ((1 / 4 : ℝ) ^ p * (‖pauliBilinear QQ.1 dtU dtU‖ ^ p * ‖pauliBilinear QQ.2 dtU dtU‖ ^ p) +
             (1 / 2 : ℝ) ^ p * (if choice then
               ‖pauliBilinear QQ.1 dtV dtV‖ ^ p * ‖pauliBilinear QQ.2 dtU dtU‖ ^ p
             else
               ‖pauliBilinear QQ.1 dtU dtU‖ ^ p * ‖pauliBilinear QQ.2 dtV dtV‖ ^ p) +
             (1 / 4 : ℝ) ^ p * (‖pauliBilinear QQ.1 dtV dtV‖ ^ p * ‖pauliBilinear QQ.2 dtV dtV‖ ^ p)) := by
            rw [Fintype.sum_prod_type]
            dsimp only
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
            cases choice <;> simp only [Bool.false_eq_true, ↓reduceIte, ← Finset.mul_sum, ← Finset.sum_mul]
            · rw [← hU, ← hV]; unfold pauliPowerSum; ring
            · rw [← hU, ← hV]; unfold pauliPowerSum; ring
      _ ≤ (2 : ℝ)⁻¹ ^ (m + r) * (2 : ℝ)⁻¹ ^ (m + r) *
          ∑ QQ : PauliString (m + r) × PauliString (m + r),
            ((1 / 4 : ℝ) * ∑ bb : Bool × Bool, ‖pauliBilinear (emb (bb, QQ)) ψ ψ‖ ^ p) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun QQ _ => havg_Q QQ.1 QQ.2) (by positivity)
      _ = (2 : ℝ)⁻¹ ^ (blockSize m r * 2) *
          ∑ t : (Bool × Bool) × (PauliString (m + r) × PauliString (m + r)),
            ‖pauliBilinear (emb t) ψ ψ‖ ^ p := by
          rw [hnorm_fac]
          conv_rhs => rw [Fintype.sum_prod_type_right]
          simp_rw [← Finset.mul_sum]; ring
      _ ≤ pauliPowerSum α ψ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  -- Conclude roofC α (dmPow ρ 2) ≤ average stabEntropy of E ≤ upper bound
  refine (csInf_le (roofCSet_bddBelow hα _) ⟨E, rfl⟩).trans ?_
  have hpos_val : 0 < (1 / 4 : ℝ) ^ p * (1 + (2 : ℝ) ^ p * cParam α m + (cParam α m) ^ 2) := by
    have := cParam_pos (α := α) m; positivity
  have hterm_le : ∀ i : Fin 8,
      E.prob i * stabEntropy α (E.state i).vec ≤
      (1 / 8 : ℝ) * (-Real.logb 2 ((1 / 4 : ℝ) ^ p * (1 + (2 : ℝ) ^ p * cParam α m + (cParam α m) ^ 2)) / (α - 1)) := by
    intro i
    dsimp [E]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [stabEntropy_eq_log_powerSum hα (E.state i)]
    rw [show -(1 / (α - 1)) * Real.logb 2 (pauliPowerSum α (E.state i).vec) =
        -Real.logb 2 (pauliPowerSum α (E.state i).vec) / (α - 1) by ring]
    refine div_le_div_of_nonneg_right (c := α - 1)
      (neg_le_neg (Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos_val (hps_lb _ _ _)))
      (by linarith)
  calc ∑ i : Fin 8, E.prob i * stabEntropy α (E.state i).vec
      ≤ ∑ _i : Fin 8, (1 / 8 : ℝ) * (-Real.logb 2 ((1 / 4 : ℝ) ^ p *
          (1 + (2 : ℝ) ^ p * cParam α m + (cParam α m) ^ 2)) / (α - 1)) :=
        Finset.sum_le_sum fun i _ => hterm_le i
    _ = _ := by simp

/-! ### One-copy upper bound on `C(ρ_0)` -/

/-- Upper bound on `C(ρ_0)` using the 2-state ensemble `(u_0 ± v_0) / √2`:
`C(ρ_0) ≤ -log₂(D + 2^{-m}(1/2 - 2^{1 - 2α})) / (α - 1)`. -/
lemma rhoZero_roofC_upper {α : ℝ} (hα : 1 < α) (m : ℕ) :
    let ρ₀ := rhoFlag (1 / 2) (by norm_num) (by norm_num) m 0
    let p := 2 * α
    roofC α ρ₀ ≤
      -Real.logb 2 ((1 / 2 : ℝ) ^ p * (1 + cParam α m) +
        (2 : ℝ) ^ (-(m : ℝ)) * (1 / 2 - (2 : ℝ) ^ (1 - p))) / (α - 1) := by
  intro ρ₀ p
  have hp2 : 2 < p := by dsimp [p]; linarith
  have hp_pos : 0 < p := by linarith
  let c0 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let ψpm : Bool → QubitVec (blockSize m 0) := fun s =>
    c0 • blockU m 0 + (boolSign s * c0) • blockV m 0
  have hsq2 : c0 * c0 = ((1 / 2 : ℝ) : ℂ) := by
    dsimp [c0]; norm_cast; rw [← sq, one_div, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hnorm : ∀ s : Bool, qNormSq (ψpm s) = 1 := by
    intro s
    have h1 := qInner_self (ψpm s)
    have hadd_l : ∀ u₁ u₂ v : QubitVec (blockSize m 0),
        qInner (u₁ + u₂) v = qInner u₁ v + qInner u₂ v := fun u₁ u₂ v => by
      simp only [qInner, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]
    have hadd_r : ∀ u v₁ v₂ : QubitVec (blockSize m 0),
        qInner u (v₁ + v₂) = qInner u v₁ + qInner u v₂ := fun u v₁ v₂ => by
      simp only [qInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have hcomp : qInner (ψpm s) (ψpm s) = 1 := by
      dsimp [ψpm]
      have hvu : qInner (blockV m 0) (blockU m 0) = 0 := by
        rw [← qInner_conj_symm, qInner_blockU_blockV, star_zero]
      rw [hadd_l, hadd_r, hadd_r, qInner_smul_left, qInner_smul_left, qInner_smul_left,
        qInner_smul_left, qInner_smul_right, qInner_smul_right, qInner_smul_right, qInner_smul_right,
        qInner_self, qInner_self, blockU_normSq, blockV_normSq, qInner_blockU_blockV, hvu]
      simp only [Complex.ofReal_one, mul_one, mul_zero, add_zero, zero_add, star_mul',
        star_boolSign, Complex.star_def, Complex.conj_ofReal]
      have hbs : boolSign s * boolSign s = 1 := boolSign_mul_self s
      have hc0_star : (starRingEnd ℂ) c0 = c0 := by simp [c0]
      have hsq2' : c0 * c0 = (1 / 2 : ℂ) := by simpa using hsq2
      rw [hc0_star]
      linear_combination (1 + boolSign s ^ 2) * hsq2' + (1 / 2 : ℂ) * hbs
    exact Complex.ofReal_injective (h1.symm.trans (by simpa using hcomp))
  let E : PureEnsemble ρ₀ :=
    { card := 2
      prob := fun _ => 1 / 2
      state := fun i => ⟨ψpm (i = 1), hnorm _⟩
      prob_nonneg := fun _ => by norm_num
      sum_prob := by simp
      decomp := by
        rw [Fin.sum_univ_two]
        ext x y
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, proj, Matrix.of_apply,
          ψpm, c0, boolSign, Fin.zero_eq_one_iff, reduceCtorEq, decide_true, ↓reduceIte, Pi.add_apply,
          Pi.smul_apply, star_add, star_mul', star_one, star_neg, Complex.star_def,
          Complex.conj_ofReal, ρ₀, rhoFlag]
        have hsq2' : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
          rw [sq]; simpa [c0, one_div] using hsq2
        push_cast
        linear_combination (blockU m 0 x * (starRingEnd ℂ) (blockU m 0 y) +
          blockV m 0 x * (starRingEnd ℂ) (blockV m 0 y)) * hsq2' }
  -- Lower bound pauliPowerSum α (ψpm s) by retaining only flag I, Z
  have hps_lb : ∀ s : Bool,
      (1 / 2 : ℝ) ^ p * (1 + cParam α m) + (2 : ℝ) ^ (-(m : ℝ)) * (1 / 2 - (2 : ℝ) ^ (1 - p)) ≤
      pauliPowerSum α (ψpm s) := by
    intro s
    have hsplit : (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ (m + 0) * ∑ Q : PauliString (m + 0),
        ‖pauliBilinear (joinIdx (fun _ : Fin 1 => Pauli1.I) Q) (ψpm s) (ψpm s)‖ ^ p +
      (2 : ℝ)⁻¹ ^ (m + 0) * ∑ Q : PauliString (m + 0),
        ‖pauliBilinear (joinIdx (fun _ : Fin 1 => Pauli1.Z) Q) (ψpm s) (ψpm s)‖ ^ p) ≤
      pauliPowerSum α (ψpm s) := by
      unfold pauliPowerSum
      rw [sum_split_one]
      have h4 : ∀ g : Pauli1 → ℝ, ∑ F : Pauli1, g F = (g .I + g .Z) + (g .X + g .Y) := fun g => by
        rw [show (Finset.univ : Finset Pauli1) = {.I, .Z, .X, .Y} by decide]; simp [add_assoc]
      rw [h4]
      dsimp [blockSize]
      rw [pow_add, pow_one]
      have hnn : 0 ≤ (∑ Q : PauliString (m + 0),
          ‖pauliBilinear (joinIdx (fun _ : Fin 1 => Pauli1.X) Q) (ψpm s) (ψpm s)‖ ^ p) +
        ∑ Q : PauliString (m + 0),
          ‖pauliBilinear (joinIdx (fun _ : Fin 1 => Pauli1.Y) Q) (ψpm s) (ψpm s)‖ ^ p :=
        add_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) p)
          (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) p)
      dsimp [p] at hnn ⊢
      rw [← mul_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hbil_diag : ∀ (F : Pauli1) (Q : PauliString (m + 0)), F = .I ∨ F = .Z →
        pauliBilinear (joinIdx (fun _ : Fin 1 => F) Q) (ψpm s) (ψpm s) =
        ((1 / 2 : ℝ) : ℂ) * (pauliBilinear (fun _ => F) ket0 ket0 *
          pauliBilinear Q (dataTagU m 0) (dataTagU m 0) +
          pauliBilinear (fun _ => F) ket1 ket1 *
          pauliBilinear Q (dataTagV m 0) (dataTagV m 0)) := by
      intro F Q hF
      have hF01 : pauliBilinear (fun _ => F) ket0 ket1 = 0 := by
        rcases hF with rfl | rfl <;> simp [pauliBilinear_one, ket0, ket1, pauli1Mat]
      have hF10 : pauliBilinear (fun _ => F) ket1 ket0 = 0 := by
        rcases hF with rfl | rfl <;> simp [pauliBilinear_one, ket0, ket1, pauli1Mat]
      dsimp [ψpm]
      rw [pauliBilinear_add_left, pauliBilinear_add_right, pauliBilinear_add_right,
        pauliBilinear_smul_left, pauliBilinear_smul_left, pauliBilinear_smul_right,
        pauliBilinear_smul_right, pauliBilinear_smul_left, pauliBilinear_smul_left,
        pauliBilinear_smul_right, pauliBilinear_smul_right]
      simp only [blockU, blockV, pauliBilinear_vecTensor_joinIdx, hF01, hF10,
        zero_mul, mul_zero, add_zero, zero_add, star_mul', star_boolSign,
        Complex.star_def, Complex.conj_ofReal]
      have hbs : boolSign s * boolSign s = 1 := boolSign_mul_self s
      have hc0_star : (starRingEnd ℂ) c0 = c0 := by simp [c0]
      have hsq2' : c0 * c0 = (1 / 2 : ℂ) := by simpa using hsq2
      rw [hc0_star]
      push_cast
      linear_combination
        (pauliBilinear (fun _ => F) ket0 ket0 * pauliBilinear Q (dataTagU m 0) (dataTagU m 0)) * hsq2' +
        (pauliBilinear (fun _ => F) ket1 ket1 * pauliBilinear Q (dataTagV m 0) (dataTagV m 0)) *
          (boolSign s ^ 2 * hsq2' + (1 / 2 : ℂ) * hbs)
    -- At Q ≠ pauliId: supports are disjoint
    have hQ_ne : ∀ (F : Pauli1) (Q : PauliString (m + 0)), F = .I ∨ F = .Z → Q ≠ pauliId (m + 0) →
        ‖pauliBilinear (joinIdx (fun _ : Fin 1 => F) Q) (ψpm s) (ψpm s)‖ ^ p =
        (1 / 2 : ℝ) ^ p * (‖pauliBilinear Q (dataTagU m 0) (dataTagU m 0)‖ ^ p +
          ‖pauliBilinear Q (dataTagV m 0) (dataTagV m 0)‖ ^ p) := by
      intro F Q hF hQ
      have hF00 : ‖pauliBilinear (fun _ => F) ket0 ket0‖ = 1 := by
        rcases hF with rfl | rfl <;> simp [pauliBilinear_ket0_ket0]
      have hF11 : ‖pauliBilinear (fun _ => F) ket1 ket1‖ = 1 := by
        rcases hF with rfl | rfl <;> simp [pauliBilinear_one, ket1, pauli1Mat]
      rw [hbil_diag F Q hF]
      rcases dataTag_disjoint_support Q hQ with hU0 | hV0
      · simp only [hU0, mul_zero, zero_add, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hF11, one_mul,
          norm_zero, Real.zero_rpow hp_pos.ne']
        exact Real.mul_rpow (by norm_num) (norm_nonneg _)
      · simp only [hV0, mul_zero, add_zero, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hF00, one_mul,
          norm_zero, Real.zero_rpow hp_pos.ne']
        exact Real.mul_rpow (by norm_num) (norm_nonneg _)
    -- At Q = pauliId: F = I gives 1, F = Z gives 0
    have hId_I : ‖pauliBilinear (joinIdx (fun _ : Fin 1 => Pauli1.I) (pauliId (m + 0))) (ψpm s) (ψpm s)‖ ^ p = 1 := by
      rw [hbil_diag .I _ (Or.inl rfl), pauliBilinear_ket0_ket0, pauliBilinear_one,
        pauliBilinear_dataTagU_id, pauliBilinear_dataTagV_id]
      simp [ket1, pauli1Mat]; norm_num
    have hId_Z : ‖pauliBilinear (joinIdx (fun _ : Fin 1 => Pauli1.Z) (pauliId (m + 0))) (ψpm s) (ψpm s)‖ ^ p = 0 := by
      rw [hbil_diag .Z _ (Or.inr rfl), pauliBilinear_ket0_ket0, pauliBilinear_one,
        pauliBilinear_dataTagU_id, pauliBilinear_dataTagV_id]
      simp [ket1, pauli1Mat, Real.zero_rpow hp_pos.ne']
    -- Combine Q = pauliId and Q ≠ pauliId
    have heq_diag : (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ (m + 0) * ∑ Q : PauliString (m + 0),
        ‖pauliBilinear (joinIdx (fun _ : Fin 1 => Pauli1.I) Q) (ψpm s) (ψpm s)‖ ^ p +
      (2 : ℝ)⁻¹ ^ (m + 0) * ∑ Q : PauliString (m + 0),
        ‖pauliBilinear (joinIdx (fun _ : Fin 1 => Pauli1.Z) Q) (ψpm s) (ψpm s)‖ ^ p) =
      (1 / 2 : ℝ) ^ p * (1 + cParam α m) + (2 : ℝ) ^ (-(m : ℝ)) * (1 / 2 - (2 : ℝ) ^ (1 - p)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (pauliId (m + 0))),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (pauliId (m + 0))), hId_I, hId_Z, zero_add]
      rw [Finset.sum_congr rfl (fun Q hQ => hQ_ne .I Q (Or.inl rfl) (Finset.ne_of_mem_erase hQ)),
        Finset.sum_congr rfl (fun Q hQ => hQ_ne .Z Q (Or.inr rfl) (Finset.ne_of_mem_erase hQ))]
      have hU_er : ∑ Q ∈ Finset.univ.erase (pauliId (m + 0)),
          ‖pauliBilinear Q (dataTagU m 0) (dataTagU m 0)‖ ^ p =
          (∑ Q : PauliString (m + 0), ‖pauliBilinear Q (dataTagU m 0) (dataTagU m 0)‖ ^ p) - 1 := by
        have := Finset.add_sum_erase Finset.univ
          (fun Q : PauliString (m + 0) => ‖pauliBilinear Q (dataTagU m 0) (dataTagU m 0)‖ ^ p)
          (Finset.mem_univ (pauliId (m + 0)))
        rw [pauliBilinear_dataTagU_id, norm_one, Real.one_rpow] at this; linarith
      have hV_er : ∑ Q ∈ Finset.univ.erase (pauliId (m + 0)),
          ‖pauliBilinear Q (dataTagV m 0) (dataTagV m 0)‖ ^ p =
          (∑ Q : PauliString (m + 0), ‖pauliBilinear Q (dataTagV m 0) (dataTagV m 0)‖ ^ p) - 1 := by
        have := Finset.add_sum_erase Finset.univ
          (fun Q : PauliString (m + 0) => ‖pauliBilinear Q (dataTagV m 0) (dataTagV m 0)‖ ^ p)
          (Finset.mem_univ (pauliId (m + 0)))
        rw [pauliBilinear_dataTagV_id, norm_one, Real.one_rpow] at this; linarith
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hU_er, hV_er]
      have hU := pauliPowerSum_dataTagU hα m 0
      have hV := pauliPowerSum_dataTagV hα m 0
      have h2m : (2 : ℝ)⁻¹ ^ (m + 0) = (2 : ℝ) ^ (-(m : ℝ)) := by
        rw [add_zero, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
      have h21p : (2 : ℝ) ^ (1 - p) = 2 * (1 / 2 : ℝ) ^ p := by
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div, Real.inv_rpow (by norm_num)]
      have hU' : (2 : ℝ)⁻¹ ^ (m + 0) * ∑ Q : PauliString (m + 0),
          ‖pauliBilinear Q (dataTagU m 0) (dataTagU m 0)‖ ^ p = 1 := hU
      have hV' : (2 : ℝ)⁻¹ ^ (m + 0) * ∑ Q : PauliString (m + 0),
          ‖pauliBilinear Q (dataTagV m 0) (dataTagV m 0)‖ ^ p = cParam α m := hV
      rw [h21p]
      calc _ = (1 / 2 : ℝ) ^ p * ((2 : ℝ)⁻¹ ^ (m + 0) * ∑ Q, ‖pauliBilinear Q (dataTagU m 0) (dataTagU m 0)‖ ^ p +
            (2 : ℝ)⁻¹ ^ (m + 0) * ∑ Q, ‖pauliBilinear Q (dataTagV m 0) (dataTagV m 0)‖ ^ p) +
            (2 : ℝ)⁻¹ ^ (m + 0) * (1 / 2 - 2 * (1 / 2 : ℝ) ^ p) := by ring
        _ = _ := by rw [hU', hV', h2m]
    linarith
  have hpos_val : 0 < (1 / 2 : ℝ) ^ p * (1 + cParam α m) +
      (2 : ℝ) ^ (-(m : ℝ)) * (1 / 2 - (2 : ℝ) ^ (1 - p)) := by
    have h1 : (2 : ℝ) ^ (1 - p) < 1 / 2 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one, one_div]]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    have h2 := cParam_pos (α := α) m
    have h3 : 0 < (2 : ℝ) ^ (-(m : ℝ)) := by positivity
    have h4 : 0 < (1 / 2 : ℝ) ^ p := by positivity
    nlinarith
  refine (csInf_le (roofCSet_bddBelow hα _) ⟨E, rfl⟩).trans ?_
  have hterm_le : ∀ i : Fin 2,
      E.prob i * stabEntropy α (E.state i).vec ≤
      (1 / 2 : ℝ) * (-Real.logb 2 ((1 / 2 : ℝ) ^ p * (1 + cParam α m) +
        (2 : ℝ) ^ (-(m : ℝ)) * (1 / 2 - (2 : ℝ) ^ (1 - p))) / (α - 1)) := by
    intro i
    dsimp [E]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [stabEntropy_eq_log_powerSum hα (E.state i)]
    rw [show -(1 / (α - 1)) * Real.logb 2 (pauliPowerSum α (E.state i).vec) =
        -Real.logb 2 (pauliPowerSum α (E.state i).vec) / (α - 1) by ring]
    refine div_le_div_of_nonneg_right (c := α - 1)
      (neg_le_neg (Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos_val (hps_lb _)))
      (by linarith)
  calc ∑ i : Fin 2, E.prob i * stabEntropy α (E.state i).vec
      ≤ ∑ _i : Fin 2, (1 / 2 : ℝ) * (-Real.logb 2 ((1 / 2 : ℝ) ^ p * (1 + cParam α m) +
          (2 : ℝ) ^ (-(m : ℝ)) * (1 / 2 - (2 : ℝ) ^ (1 - p))) / (α - 1)) :=
        Finset.sum_le_sum fun i _ => hterm_le i
    _ = _ := by simp


/-- Inequality parts of **Theorem 3** (`thm:two`):
For `q = 1/2`, any `α > 1`, all sufficiently large `m`, and every `r ≥ 0`:
1. `C(ρ_r^{⊗ 2}) < 2 C(ρ_r)`,
2. For each such `m` and all sufficiently large `r`: `C(ρ_0) < C(ρ_r)`. -/
theorem theorem3_inequalities {α : ℝ} (hα : 1 < α) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      (∀ r : ℕ,
        roofC α (dmPow (rhoFlag (1 / 2) (by norm_num) (by norm_num) m r) 2) <
          2 * roofC α (rhoFlag (1 / 2) (by norm_num) (by norm_num) m r)) ∧
      (∃ r₀ : ℕ, ∀ r ≥ r₀,
        roofC α (rhoFlag (1 / 2) (by norm_num) (by norm_num) m 0) <
          roofC α (rhoFlag (1 / 2) (by norm_num) (by norm_num) m r)) := by
  set p : ℝ := 2 * α
  have hp2 : 2 < p := by dsimp [p]; linarith
  have hα1 : 0 < α - 1 := by linarith
  obtain ⟨η₀, hη₀_pos, htan_all⟩ := tangent_lower_bound_neg_log hp2
  -- Show cParam α m → 0, deltaParam α m 0 → 0, and deltaParam α m 0 / cParam α m → 0
  set t : ℝ := (2 : ℝ) ^ (1 - α)
  set bstar : ℝ := (1 + t) / 2
  have ht_pos : 0 < t := by positivity
  have ht_lt1 : t < 1 := by
    dsimp [t]; rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hb_pos : 0 < bstar := by dsimp [bstar]; linarith
  have hb_lt1 : bstar < 1 := by dsimp [bstar]; linarith
  have hb_gt_half : 1 / 2 < bstar := by dsimp [bstar]; linarith
  have hb_gt_t : t < bstar := by dsimp [bstar]; linarith
  have hc_lim : Tendsto (fun m : ℕ => cParam α m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hb_pos.le hb_lt1
  have hδ0_lim : Tendsto (fun m : ℕ => deltaParam α m 0) atTop (nhds 0) := by
    have h1 : Tendsto (fun m : ℕ => (2 : ℝ) ^ (-(m : ℝ))) atTop (nhds 0) := by
      have heq : (fun m : ℕ => (2 : ℝ) ^ (-(m : ℝ))) = fun m : ℕ => ((2 : ℝ)⁻¹) ^ m := by
        funext m; rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
      rw [heq]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : Tendsto (fun m : ℕ => (2 : ℝ) ^ ((1 - α) * (m : ℝ))) atTop (nhds 0) := by
      have heq : (fun m : ℕ => (2 : ℝ) ^ ((1 - α) * (m : ℝ))) = fun m : ℕ => t ^ m := by
        funext m; dsimp [t]; rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
      rw [heq]; exact tendsto_pow_atTop_nhds_zero_of_lt_one ht_pos.le ht_lt1
    have hadd := h1.add h2
    simpa [deltaParam] using hadd
  have hratio_lim : Tendsto (fun m : ℕ => deltaParam α m 0 / cParam α m) atTop (nhds 0) := by
    have hr1 : Tendsto (fun m : ℕ => (1 / (2 * bstar)) ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))
    have hr2 : Tendsto (fun m : ℕ => (t / bstar) ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hb_pos).mpr hb_gt_t)
    have heq : (fun m : ℕ => deltaParam α m 0 / cParam α m) =
        fun m : ℕ => (1 / (2 * bstar)) ^ m + (t / bstar) ^ m := by
      funext m
      unfold deltaParam cParam
      simp only [Nat.cast_zero, add_zero]
      rw [add_div, Real.rpow_neg (by norm_num), Real.rpow_natCast,
        Real.rpow_mul (by norm_num), Real.rpow_natCast, div_pow, div_pow, one_pow, mul_pow]
      dsimp [bstar, t]; simp_rw [div_pow]; field_simp
    rw [heq]; simpa using hr1.add hr2
  -- Choose threshold for δ_r / c: we need 2 D δ_r + δ_r^2 < 4^{-p}(2^p - 2) c
  -- Since D ≤ 2 * 2^{-p} = 2^{1-p} and δ_r ≤ 1, enough if δ_r / c < 4^{-p}(2^p - 2) / 5!
  -- Actually even simpler: D = 2^{-p}(1 + c) ≤ 2 * 2^{-p}, and if δ_r ≤ c then
  -- 2 D δ_r + δ_r^2 ≤ (2 * 2 * 2^{-p} + 1) * δ_r ≤ 5 * δ_r, so δ_r / c < 4^{-p}(2^p - 2) / 5 suffices!
  have h2p_gt2 : 2 < (2 : ℝ) ^ p := by
    conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  let eps_ratio : ℝ := min 1 ((1 / 4 : ℝ) ^ p * ((2 : ℝ) ^ p - 2) / 5)
  have heps_pos : 0 < eps_ratio := by
    dsimp [eps_ratio]; refine lt_min (by norm_num) ?_
    have : (0 : ℝ) < (2 : ℝ) ^ p - 2 := by linarith
    positivity
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp (hc_lim.eventually (gt_mem_nhds hη₀_pos))
  obtain ⟨m₂, hm₂⟩ := Filter.eventually_atTop.mp (hδ0_lim.eventually (gt_mem_nhds hη₀_pos))
  obtain ⟨m₃, hm₃⟩ := Filter.eventually_atTop.mp (hratio_lim.eventually (gt_mem_nhds heps_pos))
  refine ⟨max m₁ (max m₂ m₃), fun m hm => ?_⟩
  have hm1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : m₂ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm3 : m₃ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have hc_le : cParam α m ≤ η₀ := (hm₁ m hm1).le
  have hδ_mono : ∀ r : ℕ, deltaParam α m r ≤ deltaParam α m 0 := fun r => by
    unfold deltaParam
    refine add_le_add ?_ ?_
    · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simp)
    · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simp; nlinarith [Nat.cast_nonneg (α := ℝ) r])
  have hlower : ∀ r : ℕ,
      -Real.logb 2 ((1 / 2 : ℝ) ^ p * (1 + cParam α m) + deltaParam α m r) / (α - 1) ≤
      roofC α (rhoFlag (1 / 2) (by norm_num) (by norm_num) m r) := by
    intro r
    have hδ_le : deltaParam α m r ≤ η₀ := (hδ_mono r).trans (hm₂ m hm2).le
    obtain ⟨slope, htan⟩ := htan_all (cParam α m) (deltaParam α m r)
      (cParam_pos m) hc_le (deltaParam_pos α m r) hδ_le
    exact oneCopy_roofC_lower hα htan
  constructor
  · -- Part 1: C(ρ_r^{⊗ 2}) < 2 C(ρ_r) for every r ≥ 0
    intro r
    set D : ℝ := (1 / 2 : ℝ) ^ p * (1 + cParam α m)
    set δ : ℝ := deltaParam α m r
    have hD_pos : 0 < D := by dsimp [D]; have := cParam_pos (α := α) m; positivity
    have hδ_pos : 0 < δ := deltaParam_pos α m r
    have hδ_div : δ / cParam α m < eps_ratio :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right (hδ_mono r) (cParam_pos m).le) (hm₃ m hm3)
    have hδ_le_c : δ ≤ cParam α m := by
      have h1 : δ / cParam α m ≤ 1 := hδ_div.le.trans (min_le_left _ _)
      exact (div_le_one (cParam_pos m)).mp h1
    have hδ_lt_excess : 5 * δ < (1 / 4 : ℝ) ^ p * ((2 : ℝ) ^ p - 2) * cParam α m := by
      have h1 : δ / cParam α m < (1 / 4 : ℝ) ^ p * ((2 : ℝ) ^ p - 2) / 5 :=
        lt_of_lt_of_le hδ_div (min_le_right _ _)
      have h2 := (div_lt_iff₀ (cParam_pos m)).mp h1
      linarith
    have hD_le2 : D ≤ 2 := by
      dsimp [D]
      have h1 : (1 / 2 : ℝ) ^ p ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
      have h2 : cParam α m ≤ 1 := cParam_le_one hα m
      nlinarith
    have hδ_le1 : δ ≤ 1 := hδ_le_c.trans (cParam_le_one hα m)
    have hsq_lt : (D + δ) ^ 2 < (1 / 4 : ℝ) ^ p * (1 + (2 : ℝ) ^ p * cParam α m + (cParam α m) ^ 2) := by
      have hDsq : D ^ 2 = (1 / 4 : ℝ) ^ p * (1 + 2 * cParam α m + (cParam α m) ^ 2) := by
        dsimp [D]
        have h14 : ((1 / 2 : ℝ) ^ p) ^ 2 = (1 / 4 : ℝ) ^ p := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm p,
            Real.rpow_mul (by norm_num), Real.rpow_natCast]; norm_num
        calc ((1 / 2 : ℝ) ^ p * (1 + cParam α m)) ^ 2
            = ((1 / 2 : ℝ) ^ p) ^ 2 * (1 + 2 * cParam α m + (cParam α m) ^ 2) := by ring
          _ = (1 / 4 : ℝ) ^ p * (1 + 2 * cParam α m + (cParam α m) ^ 2) := by rw [h14]
      have hdiff : (1 / 4 : ℝ) ^ p * (1 + (2 : ℝ) ^ p * cParam α m + (cParam α m) ^ 2) - D ^ 2 =
          (1 / 4 : ℝ) ^ p * ((2 : ℝ) ^ p - 2) * cParam α m := by rw [hDsq]; ring
      nlinarith
    have hlog_lt : Real.logb 2 ((D + δ) ^ 2) <
        Real.logb 2 ((1 / 4 : ℝ) ^ p * (1 + (2 : ℝ) ^ p * cParam α m + (cParam α m) ^ 2)) :=
      Real.logb_lt_logb (by norm_num) (by positivity) hsq_lt
    rw [Real.logb_pow] at hlog_lt
    have hub := twoCopy_roofC_upper hα m r
    have hlb := hlower r
    have hdiv_lt : -Real.logb 2 ((1 / 4 : ℝ) ^ p * (1 + (2 : ℝ) ^ p * cParam α m + (cParam α m) ^ 2)) / (α - 1) <
        2 * (-Real.logb 2 (D + δ) / (α - 1)) := by
      have := div_lt_div_of_pos_right (neg_lt_neg hlog_lt) hα1
      push_cast at this
      have heq : -(2 * Real.logb 2 (D + δ)) / (α - 1) = 2 * (-Real.logb 2 (D + δ) / (α - 1)) := by ring
      linarith
    linarith
  · -- Part 2: C(ρ_0) < C(ρ_r) for sufficiently large r
    have h21p_lt : (2 : ℝ) ^ (1 - p) < 1 / 2 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one, one_div]]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    let excess : ℝ := (2 : ℝ) ^ (-(m : ℝ)) * (1 / 2 - (2 : ℝ) ^ (1 - p))
    have hexcess_pos : 0 < excess := by dsimp [excess]; positivity
    have hδr_lim : Tendsto (fun r : ℕ => deltaParam α m r) atTop (nhds 0) := by
      have h1 : Tendsto (fun r : ℕ => (2 : ℝ) ^ (-(m + r : ℝ))) atTop (nhds 0) := by
        have heq : (fun r : ℕ => (2 : ℝ) ^ (-(m + r : ℝ))) =
            fun r : ℕ => (2 : ℝ) ^ (-(m : ℝ)) * ((2 : ℝ)⁻¹) ^ r := by
          funext r
          rw [show -(m + r : ℝ) = -(m : ℝ) + -(r : ℝ) by ring,
            Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
        rw [heq]
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).const_mul
          ((2 : ℝ) ^ (-(m : ℝ)))
      have h2 : Tendsto (fun r : ℕ => (2 : ℝ) ^ ((1 - α) * (m + r : ℝ))) atTop (nhds 0) := by
        have heq : (fun r : ℕ => (2 : ℝ) ^ ((1 - α) * (m + r : ℝ))) =
            fun r : ℕ => (2 : ℝ) ^ ((1 - α) * (m : ℝ)) * t ^ r := by
          funext r
          rw [show (1 - α) * (m + r : ℝ) = (1 - α) * (m : ℝ) + (1 - α) * (r : ℝ) by ring,
            Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1
          dsimp [t]; rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
        rw [heq]; simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ht_pos.le ht_lt1).const_mul _
      simpa [deltaParam] using h1.add h2
    obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.mp (hδr_lim.eventually (gt_mem_nhds hexcess_pos))
    refine ⟨r₀, fun r hr => ?_⟩
    have hδ_lt : deltaParam α m r < excess := hr₀ r hr
    set D : ℝ := (1 / 2 : ℝ) ^ p * (1 + cParam α m)
    have hD_pos : 0 < D := by dsimp [D]; have := cParam_pos (α := α) m; positivity
    have hlog_lt : Real.logb 2 (D + deltaParam α m r) < Real.logb 2 (D + excess) :=
      Real.logb_lt_logb (by norm_num) (by linarith [deltaParam_pos α m r]) (by linarith)
    have hdiv_lt : -Real.logb 2 (D + excess) / (α - 1) <
        -Real.logb 2 (D + deltaParam α m r) / (α - 1) :=
      div_lt_div_of_pos_right (neg_lt_neg hlog_lt) hα1
    have hub0 := rhoZero_roofC_upper hα m
    have hlb_r := hlower r
    linarith

end InfoTheory.PaperProofs.StabilizerRoof

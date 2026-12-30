import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.LevelCost

/-!
# Four different costs for the asymmetric erasure channel
-/

open scoped BigOperators Matrix ComplexOrder Kronecker Topology
open Filter

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace InfoTheory.PaperProofs.QubitLocc

open InfoTheory

/-- The branch vector `√q ⟨1|`. -/
noncomputable def er (q : ℝ) (_ : Fin 1) (i : Fin 2) : ℂ := ![0, ((Real.sqrt q : ℝ) : ℂ)] i

variable {q : ℝ}

theorem er_complete (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (dg 1 (1 - q))ᴴ * dg 1 (1 - q) + ∑ μ, Matrix.vecMulVec (star (er q μ)) (er q μ) = 1 := by
  have hq : ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = q := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0]
  rw [dg_gram zero_le_one (by linarith)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [er, Matrix.vecMulVec_apply, hq]

/-- The asymmetric erasure channel `N_q(σ) = K₀σK₀ᴴ ⊕ q⟨1|σ|1⟩|2⟩⟨2|`, `K₀ = diag(1, √(1-q))`. -/
noncomputable def erasure (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : Chan (Fin 2) (Fin 2 ⊕ Fin 1) :=
  lvl (dg 1 (1 - q)) (er q) (er_complete h0 h1)

/-- The map implemented by the asymmetric erasure channel. -/
theorem erasure_app (h0 : 0 ≤ q) (h1 : q ≤ 1) (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    (erasure q h0 h1).app σ = Matrix.fromBlocks (dg 1 (1 - q) * σ * (dg 1 (1 - q))ᴴ) 0 0
      (Matrix.of fun _ _ => (q : ℂ) * σ 1 1) := by
  have hq : ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = q := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0]
  change ∑ i : Option (Fin 1), lvlK (dg 1 (1 - q)) (er q) i * σ *
    (lvlK (dg 1 (1 - q)) (er q) i)ᴴ = _
  rw [Fintype.sum_option]
  ext x y
  rcases x with x | x <;> rcases y with y | y
  · simp [lvlK, Matrix.mul_apply]
  · simp [lvlK, Matrix.mul_apply]
  · simp [lvlK, Matrix.mul_apply]
  · have e : x = y := Subsingleton.elim _ _
    have e0 : x = 0 := Subsingleton.elim _ _
    subst e; subst e0
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
    simp [lvlK, Matrix.mul_apply, er, Fin.sum_univ_two]
    linear_combination (σ 1 1) * hq

theorem sum_negPLogP_two {u v : ℝ} (h : u + v = 1) : negPLogP u + negPLogP v = binaryEntropy v := by
  rw [binaryEntropy, ← h, add_sub_cancel_right, add_comm]

/-- The root is strictly below the one-shot cost. -/
theorem root_lt (h0 : 0 < q) (h1 : q < 1) {E : ℝ} (hE0 : 0 < E) (hE : kw E 1 + kw E (1 - q) = 1) :
    E < binaryEntropy ((1 - q) / (2 - q)) := by
  have hq : 0 < 1 - q := by linarith
  set u₀ := kw E 1 with hu₀
  set u₁ := kw E (1 - q) with hu₁
  have p0 : 0 < u₀ := kw_pos _ _
  have p1 : 0 < u₁ := kw_pos _ _
  have hle : u₁ ≤ u₀ := kw_mono_right hE0.le hq (by linarith)
  have hhalf : u₁ ≤ 1 / 2 := by linarith
  let W := u₀ + u₁ / (1 - q)
  have hW : 1 < W := by
    have : u₁ < u₁ / (1 - q) := by rw [lt_div_iff₀ hq]; nlinarith
    simp only [W]; linarith
  have hEW : binaryEntropy u₁ = E * W := by
    rw [← sum_negPLogP_two hE, negPLogP_eq p0.le, negPLogP_eq p1.le, Real.negMulLog,
      Real.negMulLog]
    have l0 : Real.log u₀ = -(E * Real.log 2 / 1) := by rw [hu₀, kw, Real.log_exp]
    have l1 : Real.log u₁ = -(E * Real.log 2 / (1 - q)) := by rw [hu₁, kw, Real.log_exp]
    rw [l0, l1]
    have := log_two_pos''.ne'
    simp only [W]; field_simp
  have hW0 : 0 < W := by linarith
  let w := 1 / W
  have hw0 : 0 < w := one_div_pos.2 hW0
  have hw1 : w < 1 := by rw [div_lt_one hW0]; exact hW
  have hEw : E = w * binaryEntropy u₁ := by rw [hEW]; simp only [w]; field_simp
  have hstrict : w * binaryEntropy u₁ < binaryEntropy (w * u₁) := by
    have := h2_strictConcave.2 (show u₁ ∈ Set.Icc (0 : ℝ) 1 from ⟨p1.le, by linarith⟩)
      (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩) p1.ne'
      hw0 (sub_pos.2 hw1) (show w + (1 - w) = 1 by ring)
    simpa [h2_zero, smul_eq_mul] using this
  have hx : w * u₁ ≤ (1 - q) / (2 - q) := by
    have h2q : 0 < 2 - q := by linarith
    have : w * u₁ = u₁ / W := by simp only [w]; ring
    rw [this, div_le_div_iff₀ hW0 h2q]
    have : (1 - q) * W = (1 - q) * u₀ + u₁ := by simp only [W]; field_simp
    rw [this]; nlinarith
  have ht : (1 - q) / (2 - q) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
  rw [hEw]
  exact hstrict.trans_le (h2_strictMono.monotoneOn ⟨by positivity, hx.trans ht⟩
    ⟨by have : 0 < 2 - q := by linarith
        positivity, ht⟩ hx)

theorem erasure_choiVal (h0 : 0 ≤ q) (h1 : q < 1) :
    choiVal ![1, 1 - q] = (1 - q / 2) * binaryEntropy (1 / (2 - q)) := by
  have h2q : (2 - q) ≠ 0 := by linarith
  have hS : ∑ j, (![1, 1 - q] : Fin 2 → ℝ) j = 2 - q := by simp [Fin.sum_univ_two]; ring
  rw [choiVal, hS]
  simp only [zw, hS, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [add_comm, sum_negPLogP_two (by field_simp; ring)]
  congr 1; push_cast; ring

/-- **Theorem 5, part 2.** All four costs of the asymmetric erasure channel differ. -/
theorem four_way (h0 : 0 < q) (h1 : q < 1) :
    ∃ E : ℝ, (0 < E ∧ (2 : ℝ) ^ (-E) + (2 : ℝ) ^ (-(E / (1 - q))) = 1) ∧
      EF ((erasure q h0.le h1.le).ext (proj (maxEnt (Fin 2)))) =
        (1 - q / 2) * binaryEntropy (1 / (2 - q)) ∧
      chanEF (erasure q h0.le h1.le) = E ∧ entCost (erasure q h0.le h1.le) = E ∧
      mixedCost (erasure q h0.le h1.le) = binaryEntropy (1 / (2 - q)) ∧
      pureCost (erasure q h0.le h1.le) = binaryEntropy (1 / (2 - q)) ∧
      rankCost (erasure q h0.le h1.le) = 1 ∧
      (1 - q / 2) * binaryEntropy (1 / (2 - q)) < E ∧ E < binaryEntropy (1 / (2 - q)) ∧
      binaryEntropy (1 / (2 - q)) < 1 := by
  have hq : 0 < 1 - q := by linarith
  have h2q : 0 < 2 - q := by linarith
  have hD := card_block 1
  obtain ⟨E, hE0, hE⟩ := root_two (a := 1) (b := 1 - q) one_pos hq le_rfl (by linarith)
  obtain ⟨c1, c2, c3, c4⟩ := lvl_costs (r := er q) one_pos hq (er_complete h0.le h1.le) hE
  have hsym : binaryEntropy (1 * (1 - q) / (1 + (1 - q))) = binaryEntropy (1 / (2 - q)) := by
    rw [Known.binaryEntropy_symm (1 / (2 - q))]
    congr 1
    rw [one_mul, show (1 : ℝ) + (1 - q) = 2 - q by ring]; field_simp; ring
  have hsym' : binaryEntropy ((1 - q) / (2 - q)) = binaryEntropy (1 / (2 - q)) := by
    rw [← hsym, one_mul, show (1 : ℝ) + (1 - q) = 2 - q by ring]
  have ht := lvl_tail (r := er q) zero_le_one hq.le (er_complete h0.le h1.le)
  have hM := lvl_mixed (r := er q) zero_le_one hq.le (er_complete h0.le h1.le) (fun c₀ c hc => by
    rw [dg_gram zero_le_one hq.le] at hc
    have := congrFun (congrFun hc 0) 0
    simp [er, Matrix.vecMulVec_apply] at this
    exact_mod_cast this)
  have hkw : (2 : ℝ) ^ (-E) + (2 : ℝ) ^ (-(E / (1 - q))) = 1 := by
    have := hE
    rwa [kw_eq_rpow, kw_eq_rpow, div_one] at this
  refine ⟨E, ⟨hE0, hkw⟩, ?_, c1, c2, hM.trans hsym, ?_, c4, ?_, ?_, ?_⟩
  · rw [← erasure_choiVal h0.le h1]; exact c3
  · rw [pureCost_eq hD]
    change binaryEntropy (chanTail (lvl (dg 1 (1 - q)) (er q) _)) = _
    rw [ht, hsym]
  · rw [← erasure_choiVal h0.le h1]
    refine choiVal_two (fun i => by fin_cases i <;> simp [h1]) ?_ (by
      simpa [Fin.sum_univ_two] using hE)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact fun h => h0.ne' (by linarith)
  · rw [← hsym']; exact root_lt h0 h1 hE0 hE
  · have hlt : (1 - q) / (2 - q) < 1 / 2 := by
      rw [div_lt_div_iff₀ h2q two_pos]; linarith
    have hh := h2_strictMono (show (1 - q) / (2 - q) ∈ Set.Icc (0 : ℝ) (1 / 2) from
      ⟨(div_pos hq h2q).le, hlt.le⟩) (show (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) from
      ⟨by norm_num, le_rfl⟩) hlt
    rw [← hsym']
    exact hh.trans_eq Known.binaryEntropy_half

/-- At `q = 1/2` the entanglement cost is `log₂` of the golden ratio. -/
theorem erasure_half : entCost (erasure (1 / 2) (by norm_num) (by norm_num)) =
    log2 ((1 + Real.sqrt 5) / 2) := by
  have hs5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  set φ := (1 + Real.sqrt 5) / 2 with hφ
  have hp : 0 < φ := by positivity
  have hφ2 : φ * φ = φ + 1 := by rw [hφ]; linear_combination hs5 / 4
  have hl := log_two_pos''.ne'
  have k1 : kw (log2 φ) 1 = φ⁻¹ := by
    rw [kw, log2, div_one, div_mul_cancel₀ _ hl, Real.exp_neg, Real.exp_log hp]
  have k2 : kw (log2 φ) (1 - 1 / 2) = φ⁻¹ * φ⁻¹ := by
    rw [kw, log2, div_mul_cancel₀ _ hl,
      show -(Real.log φ / (1 - 1 / 2)) = -Real.log φ + -Real.log φ by ring, Real.exp_add,
      Real.exp_neg, Real.exp_log hp]
  have hE : kw (log2 φ) 1 + kw (log2 φ) (1 - 1 / 2) = 1 := by
    rw [k1, k2]; field_simp; linear_combination -hφ2
  exact (lvl_costs (r := er (1 / 2)) one_pos (by norm_num) (er_complete (by norm_num) (by norm_num))
    hE).2.1

end InfoTheory.PaperProofs.QubitLocc

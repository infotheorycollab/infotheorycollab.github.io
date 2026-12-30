import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.LevelCost

/-!
# Sharpness of the universal overhead at output dimension four
-/

open scoped BigOperators Matrix ComplexOrder Kronecker Topology
open Filter

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace InfoTheory.PaperProofs.QubitLocc

open InfoTheory

/-- Branch vectors `(√((1-a)/2), ±√((1-b)/2))`. -/
noncomputable def pm (a b : ℝ) (μ : Fin 2) (i : Fin 2) : ℂ :=
  ![((Real.sqrt ((1 - a) / 2) : ℝ) : ℂ),
    (![1, -1] μ : ℂ) * ((Real.sqrt ((1 - b) / 2) : ℝ) : ℂ)] i

variable {a b : ℝ}

theorem pm_outer (a b : ℝ) (μ : Fin 2) (i j : Fin 2) :
    Matrix.vecMulVec (star (pm a b μ)) (pm a b μ) i j = pm a b μ i * pm a b μ j := by
  rw [Matrix.vecMulVec_apply, Pi.star_apply]
  congr 1
  fin_cases i <;> fin_cases μ <;> simp [pm]

theorem sqrt_sq_half {x : ℝ} (hx : x ≤ 1) : ((Real.sqrt ((1 - x) / 2) : ℝ) : ℂ) *
    ((Real.sqrt ((1 - x) / 2) : ℝ) : ℂ) = (((1 - x) / 2 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]

theorem pm_complete (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ≤ 1) (hb1 : b ≤ 1) :
    (dg a b)ᴴ * dg a b + ∑ μ, Matrix.vecMulVec (star (pm a b μ)) (pm a b μ) = 1 := by
  have h1 := sqrt_sq_half ha1
  have h2 := sqrt_sq_half hb1
  rw [dg_gram ha hb]
  ext i j
  rw [Matrix.add_apply, Matrix.sum_apply]
  simp only [pm_outer, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · simp only [pm, Fin.zero_eta, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
      Matrix.one_apply_eq]
    rw [h1]; push_cast; ring
  · simp [pm]
  · simp [pm]
  · simp only [pm, Fin.mk_one, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.one_apply_eq]
    push_cast at h2 ⊢
    linear_combination 2 * h2

theorem pm_independent (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a < 1) (hb1 : b < 1) (hab : a ≠ b)
    (c₀ : ℝ) (c : Fin 2 → ℝ) (h : (c₀ : ℂ) • ((dg a b)ᴴ * dg a b) +
      ∑ μ, (c μ : ℂ) • Matrix.vecMulVec (star (pm a b μ)) (pm a b μ) = 1) : c₀ = 1 := by
  rw [dg_gram ha hb] at h
  have h1 := sqrt_sq_half ha1.le
  have h2 := sqrt_sq_half hb1.le
  have e : ∀ i j, (c₀ : ℂ) * Matrix.diagonal ![(a : ℂ), (b : ℂ)] i j +
      (c 0 * (pm a b 0 i * pm a b 0 j) + c 1 * (pm a b 1 i * pm a b 1 j)) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := fun i j => by
    have := congrFun (congrFun h i) j
    simpa only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pm_outer,
      Fin.sum_univ_two] using this
  have hs1 : ((Real.sqrt ((1 - a) / 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne'
  have hs2 : ((Real.sqrt ((1 - b) / 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne'
  have e01 := e 0 1
  have e00 := e 0 0
  have e11 := e 1 1
  simp only [pm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply_eq,
    Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.diagonal_apply_ne,
    Matrix.one_apply_ne, one_mul] at e01 e00 e11
  have hc : (c 0 : ℂ) = c 1 := by
    have : ((c 0 : ℂ) - c 1) * (((Real.sqrt ((1 - a) / 2) : ℝ) : ℂ) *
        ((Real.sqrt ((1 - b) / 2) : ℝ) : ℂ)) = 0 := by linear_combination e01
    rcases mul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h (mul_ne_zero hs1 hs2)
  push_cast at h1 h2
  have q0 : (c₀ : ℂ) * a + c 1 * (1 - a) = 1 := by
    rw [hc] at e00; linear_combination e00 - 2 * (c 1 : ℂ) * h1
  have q1 : (c₀ : ℂ) * b + c 1 * (1 - b) = 1 := by
    rw [hc] at e11; linear_combination e11 - 2 * (c 1 : ℂ) * h2
  have q0' : c₀ * a + c 1 * (1 - a) = 1 := by exact_mod_cast q0
  have q1' : c₀ * b + c 1 * (1 - b) = 1 := by exact_mod_cast q1
  have : (c₀ - c 1) * (a - b) = 0 := by linear_combination q0' - q1'
  rcases mul_eq_zero.1 this with h | h
  · have : c₀ = c 1 := sub_eq_zero.1 h
    rw [← this] at q0'; linarith
  · exact absurd (sub_eq_zero.1 h) hab

/-- The two-parameter family into a four-dimensional output. -/
noncomputable def fam (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ≤ 1) (hb1 : b ≤ 1) :
    Chan (Fin 2) (Fin 2 ⊕ Fin 2) := lvl (dg a b) (pm a b) (pm_complete ha hb ha1 hb1)

/-- `M(N_{a,b}) = h₂(ab/(a+b))` off the diagonal. -/
theorem fam_mixed (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a < 1) (hb1 : b < 1) (hab : a ≠ b) :
    mixedCost (fam a b ha hb ha1.le hb1.le) = binaryEntropy (a * b / (a + b)) :=
  lvl_mixed ha hb _ (pm_independent ha hb ha1 hb1 hab)

theorem fam_choi (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ≤ 1) (hb1 : b ≤ 1) :
    (fam a b ha hb ha1 hb1).choi = ∑ i : Option (Fin 2), proj (lvlK (dg a b) (pm a b) i)ᵀ :=
  Chan.choi_eq _

/-- On the diagonal the mixed cost collapses: `M(N_{s,s}) = s`. -/
theorem fam_diag_mixed {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    mixedCost (fam s s hs0.le hs0.le hs1.le hs1.le) = s := by
  have hD := card_block 2
  refine le_antisymm ?_ ?_
  · let C₁ := fam 1 1 zero_le_one zero_le_one le_rfl le_rfl
    let C₀ := fam 0 0 le_rfl le_rfl zero_le_one zero_le_one
    have t1 : chanTail C₁ = 1 / 2 := by
      have := lvl_tail (r := pm 1 1) zero_le_one zero_le_one
        (pm_complete zero_le_one zero_le_one le_rfl le_rfl)
      rw [show C₁ = lvl (dg 1 1) (pm 1 1) _ from rfl, this]; norm_num
    have t0 : chanTail C₀ = 0 := by
      have := lvl_tail (r := pm 0 0) le_rfl le_rfl
        (pm_complete le_rfl le_rfl zero_le_one zero_le_one)
      rw [show C₀ = lvl (dg 0 0) (pm 0 0) _ from rfl, this]; norm_num
    have hmix : IsMix (fam s s hs0.le hs0.le hs1.le hs1.le) ![s, 1 - s] ![C₁, C₀] := by
      refine ⟨fun k => ?_, by simp [Fin.sum_univ_two], ?_⟩
      · fin_cases k
        · exact hs0.le
        · exact sub_nonneg.2 hs1.le
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        simp only [C₁, C₀, fam_choi, Fintype.sum_option]
        have r0 : ((Real.sqrt s : ℝ) : ℂ) * ((Real.sqrt s : ℝ) : ℂ) = s := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hs0.le]
        have r1 := sqrt_sq_half hs1.le
        have r2 := sqrt_sq_half (x := 0) zero_le_one
        push_cast at r1 r2
        have e0 : proj (lvlK (dg s s) (pm s s) none)ᵀ =
            (s : ℂ) • proj (lvlK (dg 1 1) (pm 1 1) none)ᵀ := by
          have : lvlK (dg s s) (pm s s) none =
              ((Real.sqrt s : ℝ) : ℂ) • lvlK (dg 1 1) (pm 1 1) none := by
            ext d x
            rcases d with d | d
            · fin_cases d <;> fin_cases x <;> simp [lvlK, dg]
            · simp [lvlK]
          rw [this, Matrix.transpose_smul, proj_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
            Real.sq_sqrt hs0.le]
        have e0' : proj (lvlK (dg 0 0) (pm 0 0) none)ᵀ = 0 := by
          have : lvlK (dg 0 0) (pm 0 0) none = 0 := by
            ext d x
            rcases d with d | d
            · fin_cases d <;> fin_cases x <;> simp [lvlK, dg]
            · simp [lvlK]
          rw [this]; ext x y; simp [proj]
        have hq : Real.sqrt ((1 - s) / 2) = Real.sqrt (1 - s) * Real.sqrt ((1 - 0) / 2) := by
          rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
        have e1 : ∀ μ, proj (lvlK (dg s s) (pm s s) (some μ))ᵀ =
            ((1 - s : ℝ) : ℂ) • proj (lvlK (dg 0 0) (pm 0 0) (some μ))ᵀ := fun μ => by
          have : lvlK (dg s s) (pm s s) (some μ) =
              ((Real.sqrt (1 - s) : ℝ) : ℂ) • lvlK (dg 0 0) (pm 0 0) (some μ) := by
            ext d x
            rcases d with d | d
            · simp [lvlK]
            · have hx : pm s s μ x = ((Real.sqrt (1 - s) : ℝ) : ℂ) * pm 0 0 μ x := by
                fin_cases x
                · simp only [pm, Fin.zero_eta, Matrix.cons_val_zero]; rw [hq]; push_cast; ring
                · simp only [pm, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
                  rw [hq]; push_cast; ring
              simp only [lvlK, Matrix.of_apply, Sum.elim_inr, Matrix.smul_apply, smul_eq_mul, hx]
              split <;> simp
          rw [this, Matrix.transpose_smul, proj_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
            Real.sq_sqrt (by linarith)]
        have e1' : ∀ μ, proj (lvlK (dg 1 1) (pm 1 1) (some μ))ᵀ = 0 := fun μ => by
          have : lvlK (dg 1 1) (pm 1 1) (some μ) = 0 := by
            ext d x
            rcases d with d | d
            · simp [lvlK]
            · fin_cases x <;> simp [lvlK, pm]
          rw [this]; ext x y; simp [proj]
        simp only [e0, e0', e1, e1', Finset.sum_const_zero, add_zero, zero_add, Finset.smul_sum]
    rw [mixedCost_eq hD]
    refine (envelope_le hD hmix).trans (le_of_eq ?_)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, t1, t0]
    rw [Known.binaryEntropy_half, h2_zero]; ring
  · have h1 := universal_chain hD (fam s s hs0.le hs0.le hs1.le hs1.le)
    have h2 : chanTail (fam s s hs0.le hs0.le hs1.le hs1.le) = s * s / (s + s) :=
      lvl_tail hs0.le hs0.le _
    have h3 : 2 * (s * s / (s + s)) = s := by field_simp; ring
    rw [h2, h3] at h1
    exact h1.1.trans h1.2.1

/-- The approaching parameter `b_k = 2/5 + 1/(2(k+1))`. -/
noncomputable def bk (k : ℕ) : ℝ := 2 / 5 + 1 / 2 * (1 / ((k : ℝ) + 1))

theorem bk_facts (k : ℕ) : 2 / 5 < bk k ∧ bk k < 1 := by
  have h0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  constructor <;> simp only [bk] <;> linarith

theorem bk_tendsto : Tendsto bk atTop (𝓝 (2 / 5)) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2)
  have := this.const_add (2 / 5)
  have e : bk = fun k : ℕ => 2 / 5 + 1 / 2 * (1 / ((k : ℝ) + 1)) := rfl
  rw [e]
  simpa using this

/-- The approaching sequence. -/
noncomputable def seqN (k : ℕ) : Chan (Fin 2) (Fin 2 ⊕ Fin 2) :=
  fam (2 / 5) (bk k) (by norm_num) (by linarith [(bk_facts k).1]) (by norm_num) (bk_facts k).2.le

/-- Its limit. -/
noncomputable def limN : Chan (Fin 2) (Fin 2 ⊕ Fin 2) :=
  fam (2 / 5) (2 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem seqN_tendsto : Tendsto seqN atTop (𝓝 limN) := by
  rw [tendsto_chan]
  let F : ℝ → Matrix (Fin 2 × (Fin 2 ⊕ Fin 2)) (Fin 2 × (Fin 2 ⊕ Fin 2)) ℂ := fun b =>
    ∑ i : Option (Fin 2), proj (lvlK (dg (2 / 5) b) (pm (2 / 5) b) i)ᵀ
  have hF : Continuous F := by
    have hdg : ∀ d x, Continuous fun b : ℝ => dg (2 / 5) b d x := fun d x => by
      fin_cases d <;> fin_cases x <;> simp [dg] <;> fun_prop
    have hpm : ∀ μ x, Continuous fun b : ℝ => pm (2 / 5) b μ x := fun μ x => by
      fin_cases x <;> simp [pm] <;> fun_prop
    have hK : ∀ i d x, Continuous fun b : ℝ => lvlK (dg (2 / 5) b) (pm (2 / 5) b) i d x := by
      intro i d x
      cases i with
      | none =>
        rcases d with d | d
        · exact hdg d x
        · exact continuous_const
      | some μ =>
        rcases d with d | d
        · exact continuous_const
        · by_cases h : d = μ
          · simp only [lvlK, Matrix.of_apply, Sum.elim_inr, h, if_true]; exact hpm μ x
          · simp only [lvlK, Matrix.of_apply, Sum.elim_inr, h, if_false]; exact continuous_const
    refine continuous_finsetSum _ fun i _ => ?_
    refine continuous_matrix fun u v => ?_
    exact (hK i u.2 u.1).mul (hK i v.2 v.1).star
  have h1 : (fun k => (seqN k).choi) = fun k => F (bk k) := funext fun k => fam_choi _ _ _ _
  have h2 : limN.choi = F (2 / 5) := fam_choi _ _ _ _
  rw [h1, h2]
  exact (hF.tendsto _).comp bk_tendsto

/-- **Theorem 3, part 2.** Along the sequence the mixed cost tends to `h₂(1/5)`, the entanglement
cost equals `E_F` and tends to `2/5`, while the limit channel has mixed cost `2/5`. So both the
overhead over `E_C` and the jump at the limit tend to `log₂(5/4)`. -/
theorem sharp_sequence :
    Tendsto seqN atTop (𝓝 limN) ∧ (∀ k, entCost (seqN k) = chanEF (seqN k)) ∧
      Tendsto (fun k => mixedCost (seqN k) - entCost (seqN k)) atTop (𝓝 (log2 (5 / 4))) ∧
      Tendsto (fun k => mixedCost (seqN k) - mixedCost limN) atTop (𝓝 (log2 (5 / 4))) := by
  have hb0 : ∀ k, 0 < bk k := fun k => by linarith [(bk_facts k).1]
  have hE : ∀ k, ∃ E, (2 / 5 ≤ E ∧ E ≤ bk k) ∧ chanEF (seqN k) = E ∧ entCost (seqN k) = E := by
    intro k
    obtain ⟨E, hE0, hE⟩ := root_two (a := 2 / 5) (b := bk k) (by norm_num) (hb0 k) (by norm_num)
      (bk_facts k).2.le
    obtain ⟨h1, h2, -, -⟩ := lvl_costs (r := pm (2 / 5) (bk k)) (by norm_num) (hb0 k)
      (pm_complete (by norm_num) (hb0 k).le (by norm_num) (bk_facts k).2.le) hE
    exact ⟨E, root_between hE0 (by norm_num) (bk_facts k).1.le hE, h1, h2⟩
  have hEC : Tendsto (fun k => entCost (seqN k)) atTop (𝓝 (2 / 5)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds bk_tendsto ?_ ?_
    · intro k; obtain ⟨E, h, -, h2⟩ := hE k; change 2 / 5 ≤ entCost (seqN k); rw [h2]; exact h.1
    · intro k; obtain ⟨E, h, -, h2⟩ := hE k; change entCost (seqN k) ≤ bk k; rw [h2]; exact h.2
  have hM : Tendsto (fun k => mixedCost (seqN k)) atTop (𝓝 (binaryEntropy (1 / 5))) := by
    have h1 : ∀ k, mixedCost (seqN k) = binaryEntropy (2 / 5 * bk k / (2 / 5 + bk k)) := fun k =>
      fam_mixed (by norm_num) (hb0 k).le (by norm_num) (bk_facts k).2 (bk_facts k).1.ne
    simp only [h1]
    have h2 : Tendsto (fun k => 2 / 5 * bk k / (2 / 5 + bk k)) atTop (𝓝 (1 / 5)) := by
      have := (bk_tendsto.const_mul (2 / 5)).div (bk_tendsto.const_add (2 / 5)) (by norm_num)
      convert this using 2; norm_num
    have h3 : Tendsto (fun k => 2 / 5 * bk k / (2 / 5 + bk k)) atTop
        (𝓝[Set.Icc 0 1] (1 / 5)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨h2, Eventually.of_forall fun k => ?_⟩
      have := hb0 k; have h5 := (bk_facts k).2
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by positivity)]; nlinarith
    exact (h2_continuousOn (1 / 5) ⟨by norm_num, by norm_num⟩).tendsto.comp h3
  have hlim : mixedCost limN = 2 / 5 := fam_diag_mixed (by norm_num) (by norm_num)
  have h5 : log2 (5 / 4) = binaryEntropy (1 / 5) - 2 / 5 := by rw [← h2_fifth]; ring
  refine ⟨seqN_tendsto, fun k => ?_, ?_, ?_⟩
  · obtain ⟨E, -, h1, h2⟩ := hE k; rw [h1, h2]
  · rw [h5]; exact hM.sub hEC
  · rw [h5, hlim]; exact hM.sub_const _

/-- **Theorem 3, part 2.** The constant `log₂(5/4)` is the supremum of `M - E_F` over all channels
from a qubit into a four-dimensional system, and `M - E_C` gets arbitrarily close to it. -/
theorem sharp_sup :
    IsLUB {x : ℝ | ∃ N : Chan (Fin 2) (Fin 2 ⊕ Fin 2), x = mixedCost N - chanEF N} (log2 (5 / 4)) ∧
      ∀ ε > 0, ∃ N : Chan (Fin 2) (Fin 2 ⊕ Fin 2), log2 (5 / 4) - ε < mixedCost N - entCost N := by
  obtain ⟨-, h1, h2, -⟩ := sharp_sequence
  have h3 : ∀ ε > 0, ∃ k, log2 (5 / 4) - ε < mixedCost (seqN k) - entCost (seqN k) := fun ε hε =>
    (h2.eventually (lt_mem_nhds (by linarith))).exists
  refine ⟨⟨?_, fun u hu => ?_⟩, fun ε hε => (h3 ε hε).imp' seqN fun _ h => h⟩
  · rintro x ⟨N, rfl⟩
    have := universal_gap (card_block 2) N
    exact this.1.trans this.2
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := h3 ε hε
    have := hu ⟨seqN k, rfl⟩
    rw [h1] at hk
    linarith

end InfoTheory.PaperProofs.QubitLocc

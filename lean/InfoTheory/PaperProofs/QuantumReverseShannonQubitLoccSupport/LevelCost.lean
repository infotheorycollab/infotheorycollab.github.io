import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.Mixed
import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.Block
import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.Rank

/-!
# Two-parameter channels with diagonal coherent block: all costs
-/

open scoped BigOperators Matrix ComplexOrder Kronecker Topology
open Filter

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace InfoTheory.PaperProofs.QubitLocc

open InfoTheory

section
variable {n : ℕ} {a b : ℝ} {r : Fin n → Fin 2 → ℂ}

theorem mk_congr {A B κ : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype κ]
    {K K' : κ → Matrix B A ℂ} (h : K = K') (tp : ∑ i, (K i)ᴴ * K i = 1)
    (tp' : ∑ i, (K' i)ᴴ * K' i = 1) :
    (⟨κ, K, tp⟩ : Chan A B) = ⟨κ, K', tp'⟩ := by subst h; rfl

/-- A level channel is a heralded channel. -/
theorem lvl_eq_her {K₀ : Matrix (Fin 2) (Fin 2) ℂ}
    (h : K₀ᴴ * K₀ + ∑ μ, Matrix.vecMulVec (star (r μ)) (r μ) = 1) :
    ∃ h', lvl K₀ r h = her K₀ (fun μ ν => if ν = μ then 1 else 0) (fun μ => star (r μ)) h' := by
  have hK : lvlK K₀ r = herK K₀ (fun μ ν => if ν = μ then 1 else 0) (fun μ => star (r μ)) := by
    funext i
    cases i with
    | none => rfl
    | some μ =>
      ext d x
      rcases d with d | d
      · rfl
      · simp only [lvlK, herK, Matrix.of_apply, Sum.elim_inr, Pi.star_apply, star_star]
        split <;> simp
  exact ⟨hK ▸ lvlK_complete h, mk_congr hK _ _⟩

theorem dg_singVals (ha : 0 < a) (hb : 0 < b) : SingVals (dg a b) 1 ![a, b] where
  unitary := by simp
  gram := by
    rw [dg_gram ha.le hb.le, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    congr 1; funext i; fin_cases i <;> rfl
  pos := fun i => by fin_cases i <;> simpa

/-- `E_F`, `E_C`, the Choi value and the Schmidt-rank cost of a level channel. -/
theorem lvl_costs (ha : 0 < a) (hb : 0 < b)
    (h : (dg a b)ᴴ * dg a b + ∑ μ, Matrix.vecMulVec (star (r μ)) (r μ) = 1) {E : ℝ}
    (hE : kw E a + kw E b = 1) :
    chanEF (lvl (dg a b) r h) = E ∧ entCost (lvl (dg a b) r h) = E ∧
      EF ((lvl (dg a b) r h).ext (proj (maxEnt (Fin 2)))) = choiVal ![a, b] ∧
      rankCost (lvl (dg a b) r h) = 1 := by
  obtain ⟨h', e⟩ := lvl_eq_her h
  have hs' := dg_singVals ha hb
  have hE' : ∑ i, kw E ((![a, b] : Fin 2 → ℝ) i) = 1 := by simpa [Fin.sum_univ_two] using hE
  rw [e]
  refine ⟨her_EF_eq two_pos hs' hE', her_entCost two_pos hs' hE', her_choi two_pos hs', ?_⟩
  rw [her_rankCost two_pos hs', log2]
  exact div_self log_two_pos''.ne'

theorem root_two (ha : 0 < a) (hb : 0 < b) (ha1 : a ≤ 1) (hb1 : b ≤ 1) :
    ∃ E, 0 < E ∧ kw E a + kw E b = 1 := by
  obtain ⟨E, ⟨⟨h0, h1⟩, -⟩, -⟩ := exists_root (g := ![a, b]) le_rfl
    (fun i => by fin_cases i <;> simpa) (fun i => by fin_cases i <;> simpa)
  exact ⟨E, h0, by simpa [Fin.sum_univ_two] using h1⟩

theorem kw_self (ha : 0 < a) : kw a a = 1 / 2 := by
  rw [kw_eq_rpow, div_self ha.ne', Real.rpow_neg_one]; norm_num

theorem kw_mono_right {E : ℝ} (hE : 0 ≤ E) (ha : 0 < a) (hab : a ≤ b) : kw E a ≤ kw E b := by
  rw [kw, kw]
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  exact div_le_div_of_nonneg_left (mul_nonneg hE log_two_pos''.le) ha hab

/-- The root lies between the two squared singular values. -/
theorem root_between {E : ℝ} (hE0 : 0 < E) (ha : 0 < a) (hab : a ≤ b) (hE : kw E a + kw E b = 1) :
    a ≤ E ∧ E ≤ b := by
  have hb := ha.trans_le hab
  have hm := kw_mono_right hE0.le ha hab
  constructor
  · by_contra hc
    push Not at hc
    have := kw_lt ha hc
    rw [kw_self ha] at this
    linarith
  · by_contra hc
    push Not at hc
    have := kw_lt hb hc
    rw [kw_self hb] at this
    linarith

end

end InfoTheory.PaperProofs.QubitLocc

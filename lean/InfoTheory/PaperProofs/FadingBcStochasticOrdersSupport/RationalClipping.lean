import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RationalExponential
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Computable choices for the clipping radius and the mesh spacing
in the two unit-mean coherent channels. -/

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

def gridRadius (P τ : ℚ) : ℚ := (2*P+1) + (5*P+2)/τ

def gridScale (τ : ℚ) : ℚ := τ/(4+4*τ)

private theorem first_entropy_term {q : ℝ} (hq : 0 < q) :
    q * Real.log q⁻¹ ≤ 2*Real.sqrt q := by
  have ha : 0 < Real.sqrt q := by positivity
  have he : Real.log q⁻¹ = 2 * Real.log (Real.sqrt q)⁻¹ := by
    rw [Real.log_inv,Real.log_inv,Real.log_sqrt hq.le]
    ring
  rw [he]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
  have hu : Real.sqrt q * Real.log (Real.sqrt q)⁻¹ ≤ 1 := by
    rw [mul_comm,← le_div_iff₀ ha,one_div]
    exact h.trans (sub_le_self _ zero_le_one)
  have hv := mul_le_mul_of_nonneg_left hu ha.le
  rw [← mul_assoc,Real.mul_self_sqrt hq.le,mul_one] at hv
  linarith only [hv]

private theorem second_entropy_term {q : ℝ} (hq : q < 1) :
    (1-q) * Real.log (1-q)⁻¹ ≤ q := by
  have ha := sub_pos.mpr hq
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
  refine (mul_le_mul_of_nonneg_left h ha.le).trans_eq ?_
  rw [mul_sub,mul_inv_cancel₀ ha.ne',mul_one]
  ring

private theorem clipping_loss {P L : ℝ} (hp : 0 < P) (hl : 1 ≤ L) (hs : P < L^2) :
    let q := P/L^2
    Real.binEntropy q + q*Real.log (1+1*(P/q)) ≤ (5*P+2)/L := by
  intro q
  have hl' := zero_lt_one.trans_le hl
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := (div_lt_one (by positivity)).mpr hs
  have ha : Real.sqrt q ≤ (P+1)/L := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    unfold q
    rw [div_pow]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg P]) (by positivity)
  have hb : q ≤ P/L := div_le_div_of_nonneg_left hp.le hl' (by nlinarith)
  have hc : Real.log (1+1*(P/q)) ≤ 2*L := by
    rw [one_mul,show P/q = L^2 by unfold q; field_simp]
    have h := Real.log_le_log (show 0 < 1+L^2 by positivity)
      (show 1+L^2 ≤ (1+L)^2 by nlinarith)
    rw [Real.log_pow] at h
    push_cast at h
    linarith only [h,Real.log_le_sub_one_of_pos (show 0 < 1+L by positivity)]
  rw [Real.binEntropy]
  refine (add_le_add (add_le_add ((first_entropy_term hq).trans (by
      exact mul_le_mul_of_nonneg_left ha (by norm_num)))
    ((second_entropy_term hq').trans hb)) (mul_le_mul_of_nonneg_left hc hq.le)).trans_eq ?_
  unfold q
  field_simp
  <;> ring

theorem gridRadius_bound {P τ : ℚ} (hp : 0 < P) (ht : 0 < τ) :
    let L := (gridRadius P τ:ℝ)
    let q := (P:ℝ)/L^2
    Real.sqrt (2*P) < L ∧ Real.binEntropy q + q*Real.log (1+1*((P:ℝ)/q)) ≤ τ := by
  intro L q
  have hp' : 0 < (P:ℝ) := by exact_mod_cast hp
  have ht' : 0 < (τ:ℝ) := by exact_mod_cast ht
  have he : L = (2*(P:ℝ)+1) + (5*P+2)/τ := by unfold L gridRadius; push_cast; rfl
  have ha : 2*(P:ℝ)+1 < L := he.symm ▸ lt_add_of_pos_right _ (by positivity)
  have hb : 2*(P:ℝ) < L^2 := by nlinarith [sq_nonneg (L-1)]
  have hl : 1 ≤ L := by linarith
  refine ⟨(Real.sqrt_lt (by positivity) (by linarith)).mpr hb,(clipping_loss hp' hl (by linarith)).trans ?_⟩
  rw [div_le_iff₀ (by linarith),mul_comm (τ:ℝ),← div_le_iff₀ ht',he]
  exact le_add_of_nonneg_left (by positivity)

theorem gridScale_bound {τ : ℚ} (ht : 0 < τ) :
    let η := (gridScale τ:ℝ)
    0 < η ∧ η < 1 ∧ -Real.log (1-η) + Real.log (1+1*η) ≤ τ := by
  intro η
  have ht' : 0 < (τ:ℝ) := by exact_mod_cast ht
  have he : η = (τ:ℝ)/(4+4*τ) := by unfold η gridScale; push_cast; rfl
  have ha : 0 < η := by rw [he]; positivity
  have hb : η < 1/2 := by rw [he,div_lt_iff₀ (by positivity)]; linarith
  have hc : η ≤ (τ:ℝ)/4 := by
    rw [he]
    exact div_le_div_of_nonneg_left ht'.le (by norm_num) (by linarith)
  have hd : 0 < 1-η := by linarith
  have hi : (1-η)⁻¹ ≤ 1+2*η := by
    rw [inv_le_iff_one_le_mul₀ hd]
    nlinarith
  rw [← Real.log_inv]
  exact ⟨ha,by linarith,by linarith only [ha,hc,hi,Real.log_le_sub_one_of_pos (inv_pos.mpr hd),
    Real.log_le_sub_one_of_pos (show 0 < 1+1*η by positivity)]⟩

open Lean in
run_cmd do
  for decl in [``gridRadius,``gridScale,``gridRadius_bound,``gridScale_bound] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders

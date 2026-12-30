import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.BkmOrderEquiv
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Data.EReal.Basic

/-! The extended relative-entropy order in Lemma 1, including unsupported pairs. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped BigOperators Matrix ComplexOrder MatrixOrder CStarAlgebra Matrix.Norms.L2Operator

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private def pairAverage (t : ℝ) (ρ σ : Matrix I I ℂ) : Matrix I I ℂ :=
  (t : ℂ) • ρ + ((1 - t : ℝ) : ℂ) • σ

private lemma pairAverage_density {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {ρ σ : Matrix I I ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (pairAverage t ρ σ) := by
  refine ⟨(hρ.1.smul (Complex.zero_le_real.mpr ht)).add
    (hσ.1.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr ht1))), ?_⟩
  simp [pairAverage, Matrix.trace_add, Matrix.trace_smul, hρ.2, hσ.2, Complex.ofReal_sub]

omit [DecidableEq I] in
private lemma support_of_positive_multiple {P Q : Matrix I I ℂ} (hP : P.PosSemidef)
    {s : ℝ} (hs : 0 < s) (hPQ : (Q - (s : ℂ) • P).PosSemidef) :
    suppIncluded P Q := by
  intro v hv
  have hquad := hPQ.re_dotProduct_nonneg v
  change 0 ≤ (star v ⬝ᵥ (Q - (s : ℂ) • P).mulVec v).re at hquad
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, hv, dotProduct_zero, Complex.zero_re] at hquad
  have hzero : (star v ⬝ᵥ P.mulVec v).re = 0 := by
    have hneg := nonpos_of_mul_nonpos_right (by linarith only [hquad] :
      s * (star v ⬝ᵥ P.mulVec v).re ≤ 0) hs
    exact le_antisymm hneg (hP.re_dotProduct_nonneg v)
  exact hP.dotProduct_mulVec_zero_iff.1
    (Complex.ext hzero (hP.isHermitian.im_star_dotProduct_mulVec_self v))

omit [DecidableEq I] in
private lemma support_pairAverage_left {ρ σ : Matrix I I ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    suppIncluded ρ (pairAverage t ρ σ) := by
  apply support_of_positive_multiple hρ ht
  have heq : pairAverage t ρ σ - (t : ℂ) • ρ = ((1 - t : ℝ) : ℂ) • σ := by
    unfold pairAverage
    abel
  rw [heq]
  exact hσ.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr ht1))

omit [DecidableEq I] in
private lemma support_pairAverage_right {ρ σ : Matrix I I ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    suppIncluded σ (pairAverage t ρ σ) := by
  apply support_of_positive_multiple hσ (sub_pos.mpr ht1)
  simpa only [pairAverage, add_sub_cancel_right] using hρ.smul (Complex.zero_le_real.mpr ht)

private lemma trace_mul_nonneg {P Q : Matrix I I ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ (P * Q).trace.re := by
  let S := CFC.sqrt P
  have hS : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hSS : S * S = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  have hprod := hQ.mul_mul_conjTranspose_same S
  have htrace := (Complex.le_def.mp hprod.trace_nonneg).1
  rw [hS.eq, Matrix.trace_mul_cycle S Q S, hSS] at htrace
  exact htrace

private lemma effect_separates_unsupported {ρ σ : Matrix I I ℂ}
    (hρ : ρ.PosSemidef) (hfail : ¬ suppIncluded ρ σ) :
    ∃ P : Matrix I I ℂ, P.PosSemidef ∧ (1 - P).PosSemidef ∧
      0 < (P * ρ).trace.re ∧ (P * σ).trace.re = 0 := by
  unfold suppIncluded at hfail
  push Not at hfail
  obtain ⟨v, hvσ, hvρ⟩ := hfail
  let Q := Matrix.vecMulVec v (star v)
  let c : ℝ := (‖Q‖ + 1)⁻¹
  let P : Matrix I I ℂ := c • Q
  have hc : 0 < c := inv_pos.mpr (by positivity)
  have hQ : Q.PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
  have hP : P.PosSemidef := hQ.smul hc.le
  have hPnorm : ‖P‖ ≤ 1 := by
    rw [show P = c • Q from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    dsimp only [c]
    rw [← div_eq_inv_mul, div_le_one (by positivity : 0 < ‖Q‖ + 1)]
    linarith
  have hP1 : (1 - P).PosSemidef := by
    have hle := (CStarAlgebra.norm_le_iff_le_algebraMap P zero_le_one hP.nonneg).1 hPnorm
    rw [map_one, Matrix.le_iff] at hle
    exact hle
  have hTrace (X : Matrix I I ℂ) : (P * X).trace.re = c * (star v ⬝ᵥ X.mulVec v).re := by
    rw [show P = c • Q from rfl, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
      Complex.re_ofReal_mul, Matrix.trace_mul_comm, show Q = Matrix.vecMulVec v (star v) from rfl,
      Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  refine ⟨P, hP, hP1, ?_, ?_⟩
  · rw [hTrace]
    apply mul_pos hc
    by_contra! h
    have hz := le_antisymm h (hρ.re_dotProduct_nonneg v)
    exact hvρ (hρ.dotProduct_mulVec_zero_iff.1
      (Complex.ext hz (hρ.isHermitian.im_star_dotProduct_mulVec_self v)))
  · rw [hTrace, hvσ, dotProduct_zero, Complex.zero_re, mul_zero]

private lemma binary_relative_entropy_lower {p t : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (ht : 0 < t) (ht1 : t < 1) :
    p * (-Real.log t) - 1 ≤ Real.log 2 * binRelEnt p (t * p) := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hq₁ : 0 < 1 - t * p := by
    have h := mul_lt_mul_of_pos_right ht1 hp
    linarith
  have hq₁le : 1 - t * p ≤ 1 := by linarith [mul_nonneg ht.le hp.le]
  have hratio : p / (t * p) = t⁻¹ := by field_simp [hp.ne', ht.ne']
  rw [binRelEnt, ite_eq_left hp, hratio, log2, Real.log_inv, mul_add]
  have hfirst : Real.log 2 * (p * (-Real.log t / Real.log 2)) = p * (-Real.log t) := by
    field_simp [hl]
  rw [hfirst]
  split_ifs with hcomp
  · rw [log2, Real.log_div hcomp.ne' hq₁.ne']
    have heq : Real.log 2 *
        ((1 - p) * ((Real.log (1 - p) - Real.log (1 - t * p)) / Real.log 2)) =
        (1 - p) * Real.log (1 - p) - (1 - p) * Real.log (1 - t * p) := by
      field_simp [hl]
    rw [heq]
    have hlog : -(Real.log (1 - p)) ≤ (1 - p)⁻¹ - 1 := by
      rw [← Real.log_inv]
      exact Real.log_le_sub_one_of_pos (inv_pos.mpr hcomp)
    have hprod := mul_le_mul_of_nonneg_left hlog hcomp.le
    rw [mul_sub, mul_inv_cancel₀ hcomp.ne', mul_one] at hprod
    have hother := mul_nonpos_of_nonneg_of_nonpos hcomp.le (Real.log_nonpos hq₁.le hq₁le)
    linarith
  · linarith

/-- Finite uniform relative entropy to mixtures with vanishing first weight
forces the limiting reference to contain the support of the first state. -/
private lemma support_of_bounded_relative_entropy {ρ σ : Matrix I I ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) {C : ℝ}
    (hbound : ∀ t, 0 < t → t < 1 → relEntNat ρ (pairAverage t ρ σ) ≤ C) :
    suppIncluded ρ σ := by
  by_contra hfail
  obtain ⟨P, hP, hP1, hp, hzero⟩ := effect_separates_unsupported hρ.1 hfail
  let p := (P * ρ).trace.re
  have hp1 : p ≤ 1 := by
    have h := trace_mul_nonneg hP1 hρ.1
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, hρ.2, Complex.one_re] at h
    exact sub_nonneg.mp h
  let a := (|C| + 2) / p
  let t := Real.exp (-a)
  have ha : 0 < a := div_pos (by positivity) hp
  have ht : 0 < t := Real.exp_pos _
  have ht1 : t < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hq : (P * pairAverage t ρ σ).trace.re = t * p := by
    simp [pairAverage, p, Matrix.mul_add, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, Complex.add_re, hzero]
  have hq0 : 0 < (P * pairAverage t ρ σ).trace.re := by
    rw [hq]
    exact mul_pos ht hp
  have hq1 : 0 < 1 - (P * pairAverage t ρ σ).trace.re := by
    rw [hq]
    have h := mul_lt_mul_of_pos_right ht1 hp
    linarith
  have hbin := qRelEnt_binary_measurement_le hρ (pairAverage_density ht.le ht1.le hρ hσ)
    (support_pairAverage_left hρ.1 hσ.1 ht ht1.le) hP hP1 (fun _ => hq0) (fun _ => hq1)
  rw [hq] at hbin
  have hle := (binary_relative_entropy_lower hp hp1 ht ht1).trans
    (mul_le_mul_of_nonneg_left hbin (Real.log_pos one_lt_two).le)
  have htlog : p * (-Real.log t) = |C| + 2 := by
    rw [show t = Real.exp (-a) from rfl, Real.log_exp, neg_neg, show a = (|C| + 2) / p from rfl]
    rw [mul_comm, div_mul_cancel₀ _ (show p ≠ 0 from hp.ne')]
  rw [htlog] at hle
  exact (not_lt_of_ge ((show |C| + 2 - 1 ≤ relEntNat ρ (pairAverage t ρ σ) from hle).trans
    (hbound t ht ht1))) (by linarith [le_abs_self C])

private def pairHolevo (t : ℝ) (ρ σ : Matrix I I ℂ) : ℝ :=
  t * relEntNat ρ (pairAverage t ρ σ) + (1 - t) * relEntNat σ (pairAverage t ρ σ)

private lemma relEntNat_nonneg_density {ρ σ : Matrix I I ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (hs : suppIncluded ρ σ) :
    0 ≤ relEntNat ρ σ :=
  mul_nonneg (Real.log_pos one_lt_two).le (qRelEnt_nonneg hρ.1 hσ.1 hs (hρ.2.trans hσ.2.symm))

private lemma pairHolevo_lower {ρ σ : Matrix I I ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    t * relEntNat ρ (pairAverage t ρ σ) ≤ pairHolevo t ρ σ := by
  apply le_add_of_nonneg_right
  exact mul_nonneg (sub_nonneg.mpr ht1.le)
    (relEntNat_nonneg_density hσ (pairAverage_density ht.le ht1.le hρ hσ)
      (support_pairAverage_right hρ.1 hσ.1 ht.le ht1))

/-- Donald's identity bounds binary Holevo information even when the
reference is singular, provided it contains the input support. -/
private lemma pairHolevo_upper {ρ σ : Matrix I I ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (hs : suppIncluded ρ σ)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    pairHolevo t ρ σ ≤ t * relEntNat ρ σ := by
  let μ := pairAverage t ρ σ
  have hμ : IsDensityMatrix μ := pairAverage_density ht.le ht1.le hρ hσ
  have hρμ : suppIncluded ρ μ := support_pairAverage_left hρ.1 hσ.1 ht ht1.le
  have hσμ : suppIncluded σ μ := support_pairAverage_right hρ.1 hσ.1 ht.le ht1
  have hμσ : suppIncluded μ σ := by
    intro v hv
    simp [μ, pairAverage, Matrix.add_mulVec, Matrix.smul_mulVec, hv, hs v hv]
  have hTrace (Y : Matrix I I ℂ) : (μ * Y).trace.re =
      t * (ρ * Y).trace.re + (1 - t) * (σ * Y).trace.re := by
    simp [μ, pairAverage, Matrix.add_mul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, Complex.add_re]
  have hIdentity : pairHolevo t ρ σ + relEntNat μ σ = t * relEntNat ρ σ := by
    change t * relEntNat ρ μ + (1 - t) * relEntNat σ μ + relEntNat μ σ =
      t * relEntNat ρ σ
    rw [relEntNat_eq_trace_log hρ.1 hμ.1 hρμ, relEntNat_eq_trace_log hσ.1 hμ.1 hσμ,
      relEntNat_eq_trace_log hμ.1 hσ.1 hμσ, relEntNat_eq_trace_log hρ.1 hσ.1 hs, hTrace]
    simp only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    ring
  linarith only [hIdentity, relEntNat_nonneg_density hμ hσ hμσ]

variable {O₁ O₂ : Type*} [Fintype O₁] [DecidableEq O₁] [Fintype O₂] [DecidableEq O₂]
  {M₁ : FaithfulChannelMap I O₁} {M₂ : FaithfulChannelMap I O₂}

private lemma faithful_map_density {O : Type*} [Fintype O] [DecidableEq O]
    (M : FaithfulChannelMap I O) {X : Matrix I I ℂ} (hX : IsDensityMatrix X) :
    IsDensityMatrix (M.toFun X) :=
  ⟨M.map_posSemidef hX.1, (M.map_trace X).trans hX.2⟩

/-- A Holevo order preserves finiteness of relative entropy from the
dominating output pair to the dominated output pair. -/
theorem support_of_holevo_order (h : IsLessNoisy M₁ M₂)
    {ρ σ : Matrix I I ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (h₂ : suppIncluded (M₂.toFun ρ) (M₂.toFun σ)) :
    suppIncluded (M₁.toFun ρ) (M₁.toFun σ) := by
  apply support_of_bounded_relative_entropy (faithful_map_density M₁ hρ) (faithful_map_density M₁ hσ)
    (C := relEntNat (M₂.toFun ρ) (M₂.toFun σ))
  intro t ht ht1
  let p : Fin 2 → ℝ := ![t, 1 - t]
  let states : Fin 2 → Matrix I I ℂ := ![ρ, σ]
  have hp (j : Fin 2) : 0 ≤ p j := by
    fin_cases j <;> simp [p, ht.le, ht1.le]
  have hsum : ∑ j, p j = 1 := by simp [p, Fin.sum_univ_two]
  have hstates (j : Fin 2) : IsDensityMatrix (states j) := by
    fin_cases j <;> simp [states, hρ, hσ]
  have hPair : pairHolevo t (M₁.toFun ρ) (M₁.toFun σ) ≤
      pairHolevo t (M₂.toFun ρ) (M₂.toFun σ) := by
    simpa only [p, states, holevoNat, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      pairHolevo, pairAverage] using h 2 p states hp hsum hstates
  have hLower := pairHolevo_lower (faithful_map_density M₁ hρ) (faithful_map_density M₁ hσ) ht ht1
  have hUpper := pairHolevo_upper (faithful_map_density M₂ hρ) (faithful_map_density M₂ hσ) h₂ ht ht1
  exact le_of_mul_le_mul_left (hLower.trans (hPair.trans hUpper)) ht

/-- Umegaki relative entropy in nats, with positive infinity when
the second matrix does not contain the support of the first. -/
def extendedRelEntNat (ρ σ : Matrix I I ℂ) : EReal := by
  classical
  exact if suppIncluded ρ σ then (relEntNat ρ σ : EReal) else ⊤

/-- The relative-entropy comparison on all density pairs, allowing infinity. -/
def IsExtendedRelEntDominated (M₁ : FaithfulChannelMap I O₁) (M₂ : FaithfulChannelMap I O₂) : Prop :=
  ∀ (ρ σ : Matrix I I ℂ), IsDensityMatrix ρ → IsDensityMatrix σ →
    extendedRelEntNat (M₁.toFun ρ) (M₁.toFun σ) ≤ extendedRelEntNat (M₂.toFun ρ) (M₂.toFun σ)

/-- Lemma 1 with the relative-entropy clause interpreted on all states. -/
theorem lem_bkm_equiv_extended [Nonempty I] [Nonempty O₁] [Nonempty O₂] :
    (IsLessNoisy M₁ M₂ ↔ IsExtendedRelEntDominated M₁ M₂) ∧
    (IsExtendedRelEntDominated M₁ M₂ ↔ IsBkmDominated M₁ M₂) := by
  classical
  have hFinite := lem_bkm_equiv (M₁ := M₁) (M₂ := M₂)
  have hExtended : IsLessNoisy M₁ M₂ ↔ IsExtendedRelEntDominated M₁ M₂ := by
    constructor
    · intro hχ ρ σ hρ hσ
      by_cases h₂ : suppIncluded (M₂.toFun ρ) (M₂.toFun σ)
      · have h₁ := support_of_holevo_order hχ hρ hσ h₂
        simpa only [extendedRelEntNat, ite_eq_left h₁, ite_eq_left h₂, EReal.coe_le_coe_iff] using
          hFinite.1.mp hχ ρ σ hρ hσ h₁ h₂
      · simp only [extendedRelEntNat, ite_eq_right h₂, le_top]
    · intro hExt
      apply hFinite.1.mpr
      intro ρ σ hρ hσ h₁ h₂
      simpa only [extendedRelEntNat, ite_eq_left h₁, ite_eq_left h₂, EReal.coe_le_coe_iff] using
        hExt ρ σ hρ hσ
  exact ⟨hExtended, hExtended.symm.trans (hFinite.1.trans hFinite.2)⟩

run_cmd do
  for result in #[``support_of_holevo_order, ``lem_bkm_equiv_extended] do
    let axioms ← Lean.collectAxioms result
    let unexpected := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless unexpected.isEmpty do
      throwError "{result} depends on disallowed axioms: {unexpected}"

end

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

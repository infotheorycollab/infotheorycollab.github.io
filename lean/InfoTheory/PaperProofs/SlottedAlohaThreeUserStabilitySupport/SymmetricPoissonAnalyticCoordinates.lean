import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricPoissonGraphDomain
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The exact radicand of the symmetric Poisson graph and the signs of
its endpoint derivatives. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Set

/-- Squared modulus of the Poisson contour at real coordinate x. -/
def symmetricPoissonGraphQ (lam s x : ℝ) : ℝ :=
  x / (1 + symmetricPoissonGraphU lam s x)

/-- Squared height of the Poisson graph on its defining interval. -/
def symmetricPoissonGraphRadicand (lam s x : ℝ) : ℝ :=
  symmetricPoissonGraphQ lam s x - x ^ 2

/-- Numerator of the graph coefficient κ. -/
def symmetricPoissonGraphNumerator (lam s x : ℝ) : ℝ :=
  x - symmetricPoissonGraphQ lam s x

private theorem poissonGraphU_nonneg {lam s x : ℝ}
    (hl : 0 ≤ lam) (hs : 0 ≤ s) (hx : x ≤ 1) : 0 ≤ symmetricPoissonGraphU lam s x := by
  apply div_nonneg _ (by positivity)
  exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity [sub_nonneg.mpr hx]))

private theorem poissonGraphU_analyticAt (lam s x : ℝ) :
    AnalyticAt ℝ (symmetricPoissonGraphU lam s) x := by
  have he : AnalyticAt ℝ (fun y : ℝ => Real.exp (2 * lam * (1 - y))) x :=
    analyticAt_rexp.comp (analyticAt_const.mul (analyticAt_const.sub analyticAt_id))
  have ht : AnalyticAt ℝ (fun y : ℝ => (Real.exp (2 * lam * (1 - y)) - 1) * (2 * s)⁻¹) x :=
    (he.sub analyticAt_const).mul analyticAt_const
  have heq : symmetricPoissonGraphU lam s =
      (fun y : ℝ => (Real.exp (2 * lam * (1 - y)) - 1) * (2 * s)⁻¹) := by
    funext y
    exact div_eq_mul_inv _ _
  rwa [heq]

theorem symmetric_poisson_graph_q_analyticAt {lam s x : ℝ}
    (hl : 0 ≤ lam) (hs : 0 ≤ s) (hx : x ≤ 1) :
    AnalyticAt ℝ (symmetricPoissonGraphQ lam s) x := by
  unfold symmetricPoissonGraphQ
  exact analyticAt_id.div (analyticAt_const.add (poissonGraphU_analyticAt lam s x))
    (add_pos_of_pos_of_nonneg zero_lt_one (poissonGraphU_nonneg hl hs hx)).ne'

theorem symmetric_poisson_graph_coordinates_analyticAt {lam s x : ℝ}
    (hl : 0 ≤ lam) (hs : 0 ≤ s) (hx : x ≤ 1) :
    AnalyticAt ℝ (symmetricPoissonGraphRadicand lam s) x ∧
      AnalyticAt ℝ (symmetricPoissonGraphNumerator lam s) x := by
  have hq := symmetric_poisson_graph_q_analyticAt hl hs hx
  exact ⟨hq.sub (analyticAt_id.pow 2), analyticAt_id.sub hq⟩

theorem symmetric_poisson_graph_height_eq_sqrt {lam s x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    symmetricPoissonGraphHeight lam s x = Real.sqrt (symmetricPoissonGraphRadicand lam s x) := by
  have h : max 0 (min 1 x) = x := by rw [min_eq_right hx.2, max_eq_right hx.1]
  simp only [symmetricPoissonGraphHeight, symmetricPoissonGraphRadicand, symmetricPoissonGraphQ, h]

theorem symmetric_poisson_graph_radicand_pos {lam s x : ℝ} (hl : 0 < lam) (hls : lam < s)
    (hl1 : lam ≤ 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < symmetricPoissonGraphRadicand lam s x := by
  obtain ⟨_, _, _, hY, _⟩ := symmetric_poisson_graph_domain hl hls hl1
  have hp := hY x hx
  rw [symmetric_poisson_graph_height_eq_sqrt ⟨hx.1.le, hx.2.le⟩] at hp
  exact Real.sqrt_pos.mp hp

theorem symmetric_poisson_graph_endpoint_values (lam s : ℝ) :
    symmetricPoissonGraphRadicand lam s 0 = 0 ∧ symmetricPoissonGraphRadicand lam s 1 = 0 ∧
    symmetricPoissonGraphNumerator lam s 0 = 0 ∧ symmetricPoissonGraphNumerator lam s 1 = 0 := by
  simp [symmetricPoissonGraphRadicand, symmetricPoissonGraphNumerator,
    symmetricPoissonGraphQ, symmetricPoissonGraphU]

private theorem poissonGraphU_hasDerivAt_one {lam s : ℝ} (hs : 0 < s) :
    HasDerivAt (symmetricPoissonGraphU lam s) (-lam / s) 1 := by
  have ha : HasDerivAt (fun x : ℝ => 2 * lam * (1 - x)) (-(2 * lam)) 1 := by
    simpa only [zero_sub, mul_neg, mul_one, id_eq] using
      (((hasDerivAt_id (1 : ℝ)).const_sub (1 : ℝ)).const_mul (2 * lam))
  have he : HasDerivAt (fun x : ℝ => Real.exp (2 * lam * (1 - x))) (-(2 * lam)) 1 := by
    simpa only [sub_self, mul_zero, Real.exp_zero, one_mul] using ha.exp
  have hv : -(2 * lam) / (2 * s) = -lam / s := by field_simp [hs.ne']
  change HasDerivAt (fun x : ℝ => (Real.exp (2 * lam * (1 - x)) - 1) / (2 * s)) (-lam / s) 1
  simpa only [hv] using (he.sub_const (1 : ℝ)).div_const (2 * s)

/-- The explicit Poisson radicand has a simple zero at each endpoint,
with positive derivative at zero and negative derivative at one. -/
theorem symmetric_poisson_graph_endpoint_slopes {lam s : ℝ} (hl : 0 < lam) (hls : lam < s) :
    deriv (symmetricPoissonGraphRadicand lam s) 0 = 1 / (1 + symmetricPoissonGraphU lam s 0) ∧
    deriv (symmetricPoissonGraphRadicand lam s) 1 = lam / s - 1 ∧
    0 < deriv (symmetricPoissonGraphRadicand lam s) 0 ∧
    deriv (symmetricPoissonGraphRadicand lam s) 1 < 0 := by
  have hs := hl.trans hls
  have hU0 : 0 < 1 + symmetricPoissonGraphU lam s 0 :=
    add_pos_of_pos_of_nonneg zero_lt_one (poissonGraphU_nonneg hl.le hs.le zero_le_one)
  have hU1 : symmetricPoissonGraphU lam s 1 = 0 := by simp [symmetricPoissonGraphU]
  have hQ0 := (hasDerivAt_id (0 : ℝ)).fun_div
    ((poissonGraphU_analyticAt lam s 0).differentiableAt.hasDerivAt.const_add 1) hU0.ne'
  have hQ1 := (hasDerivAt_id (1 : ℝ)).fun_div
    ((poissonGraphU_hasDerivAt_one (lam := lam) hs).const_add 1)
    (by simp [hU1] : 1 + symmetricPoissonGraphU lam s 1 ≠ 0)
  have hLeft : deriv (symmetricPoissonGraphRadicand lam s) 0 =
      1 / (1 + symmetricPoissonGraphU lam s 0) := by
    have hD := (hQ0.sub (hasDerivAt_pow 2 (0 : ℝ))).deriv
    change deriv (symmetricPoissonGraphRadicand lam s) 0 = _ at hD
    rw [hD]
    simp only [id_eq, one_mul, zero_mul, sub_zero, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one,
      mul_zero]
    field_simp [hU0.ne']
  have hRight : deriv (symmetricPoissonGraphRadicand lam s) 1 = lam / s - 1 := by
    have hD := (hQ1.sub (hasDerivAt_pow 2 (1 : ℝ))).deriv
    change deriv (symmetricPoissonGraphRadicand lam s) 1 = _ at hD
    rw [hD]
    simp [hU1] <;> ring
  exact ⟨hLeft, hRight, hLeft.symm ▸ one_div_pos.mpr hU0,
    hRight.symm ▸ sub_neg.mpr ((div_lt_one hs).mpr hls)⟩

open Lean Elab Command in
run_cmd do
  for n in [``symmetric_poisson_graph_q_analyticAt, ``symmetric_poisson_graph_coordinates_analyticAt,
    ``symmetric_poisson_graph_height_eq_sqrt, ``symmetric_poisson_graph_radicand_pos,
    ``symmetric_poisson_graph_endpoint_values, ``symmetric_poisson_graph_endpoint_slopes] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

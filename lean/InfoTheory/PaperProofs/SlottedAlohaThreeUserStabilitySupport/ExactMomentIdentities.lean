import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Lean.Util.CollectAxioms

/-! Stationary moment and PGF identities for the three-user dominant system. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- Antidiagonal emptiness in Proposition `exact-identities` (3), from the
stationary quadrant balance equations. -/
theorem exact_antidiagonal_emptiness {P : Params3} (S : StationaryQuadrants P)
    (hanti : P.p2 + P.p3 = 1) :
    S.pi00 = 1 - P.lam2 / (P.q1 * P.p2) - P.lam3 / (P.q1 * (1 - P.p2)) := by
  have hp3 : 1 - P.p2 = P.p3 := by linarith only [hanti]
  have hb2 : P.a2 / P.p2 = S.pi10 + S.pi11 - P.p3 * S.pi11 := by
    apply (div_eq_iff P.hp2_pos.ne').mpr
    linear_combination S.hbal2
  have hb3 : P.a3 / P.p3 = S.pi01 + S.pi11 - P.p2 * S.pi11 := by
    apply (div_eq_iff P.hp3_pos.ne').mpr
    linear_combination S.hbal3
  simp only [hp3, div_mul_eq_div_div]
  change S.pi00 = 1 - P.a2 / P.p2 - P.a3 / P.p3
  rw [hb2, hb3]
  linear_combination S.hsum - S.pi11 * hanti

/-- The bivariate generating function of a stationary queue-length PMF. -/
def stationaryQueuePGF (π : PMF (ℕ × ℕ)) (x y : ℝ) : ℝ :=
  ∑' q, (π q).toReal * x ^ q.1 * y ^ q.2

/-- The arrival generating function for an arbitrary nonnegative integer arrival law. -/
def stationaryArrivalPGF (A : PMF ℕ) (x : ℝ) : ℝ :=
  ∑' n, (A n).toReal * x ^ n

/-- The stationary functional equation, with separate arrival PGFs and the
boundary PGFs expressed directly in terms of the stationary queue law. -/
def stationaryQueuePGFEquation (P : Params3) (π : PMF (ℕ × ℕ))
    (A2 A3 : PMF ℕ) (x y : ℝ) : Prop :=
  let u := x⁻¹ - 1
  let v := y⁻¹ - 1
  let π00 := (π (0, 0)).toReal
  ((stationaryArrivalPGF A2 x * stationaryArrivalPGF A3 y)⁻¹ - 1 - P.s2 * u - P.s3 * v) *
      stationaryQueuePGF π x y =
    (P.c * u - P.s3 * v) * (stationaryQueuePGF π x 0 - π00) +
    (P.c * v - P.s2 * u) * (stationaryQueuePGF π 0 y - π00) -
    (P.s2 * u + P.s3 * v) * π00

/-- The exact diagonal PGF in Proposition `exact-identities` (3), on the
interior real interval, under the stationary functional equation. -/
theorem exact_diagonal_pgf {P : Params3} (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hp2 : P.p2 = 1 / 2) (hp3 : P.p3 = 1 / 2) (hπ00 : 0 < (π (0, 0)).toReal)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hstat : stationaryQueuePGFEquation P π A2 A3 x x) :
    stationaryQueuePGF π x x =
      (P.q1 / 2 * (x⁻¹ - 1)) /
        (1 + P.q1 / 2 * (x⁻¹ - 1) - (stationaryArrivalPGF A2 x * stationaryArrivalPGF A3 x)⁻¹) *
        (π (0, 0)).toReal := by
  have hs2 : P.s2 = P.q1 / 4 := by unfold Params3.s2; rw [hp2, hp3]; ring
  have hs3 : P.s3 = P.q1 / 4 := by unfold Params3.s3; rw [hp2, hp3]; ring
  have hc : P.c = P.q1 / 4 := by unfold Params3.c; rw [hp2, hp3]; ring
  simp only [stationaryQueuePGFEquation] at hstat
  rw [hs2, hs3, hc] at hstat
  let denom := 1 + P.q1 / 2 * (x⁻¹ - 1) - (stationaryArrivalPGF A2 x * stationaryArrivalPGF A3 x)⁻¹
  have hdiag : denom * stationaryQueuePGF π x x = P.q1 / 2 * (x⁻¹ - 1) * (π (0, 0)).toReal := by
    dsimp only [denom]
    linear_combination -hstat
  have hu : 0 < x⁻¹ - 1 := by
    rw [sub_pos, ← one_div, lt_div_iff₀ hx0, one_mul]
    exact hx1
  have hpos : 0 < P.q1 / 2 * (x⁻¹ - 1) * (π (0, 0)).toReal :=
    mul_pos (mul_pos (div_pos P.q1_pos (by norm_num)) hu) hπ00
  have hdenom : denom ≠ 0 := by
    intro h
    rw [h, zero_mul] at hdiag
    exact hpos.ne' hdiag.symm
  change stationaryQueuePGF π x x = (P.q1 / 2 * (x⁻¹ - 1)) / denom * (π (0, 0)).toReal
  rw [div_mul_eq_mul_div, eq_div_iff hdenom]
  simpa only [mul_comm (stationaryQueuePGF π x x)] using hdiag

/-- Cross-moment identity in Proposition `exact-identities` (1), with the
departure moment formulas and the independent-arrival factorizations explicit. -/
theorem exact_cross_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (P : Params3)
    (Q2 Q3 D2 D3 A2 A3 : Ω → ℝ)
    (hqq : Integrable (fun ω => Q2 ω * Q3 ω) μ)
    (hq2d3 : Integrable (fun ω => Q2 ω * D3 ω) μ)
    (hd2q3 : Integrable (fun ω => D2 ω * Q3 ω) μ)
    (hq2a3 : Integrable (fun ω => (Q2 ω - D2 ω) * A3 ω) μ)
    (ha2q3 : Integrable (fun ω => A2 ω * (Q3 ω - D3 ω)) μ)
    (haa : Integrable (fun ω => A2 ω * A3 ω) μ)
    (hdisjoint : ∀ᵐ ω ∂μ, D2 ω * D3 ω = 0)
    (hdep3 : (∫ ω, Q2 ω * D3 ω ∂μ) = P.s3 * (∫ ω, if 0 < Q3 ω then Q2 ω else 0 ∂μ))
    (hdep2 : (∫ ω, D2 ω * Q3 ω ∂μ) = P.s2 * (∫ ω, if 0 < Q2 ω then Q3 ω else 0 ∂μ))
    (harr3 : (∫ ω, (Q2 ω - D2 ω) * A3 ω ∂μ) = P.lam3 * ((∫ ω, Q2 ω ∂μ) - P.lam2))
    (harr2 : (∫ ω, A2 ω * (Q3 ω - D3 ω) ∂μ) = P.lam2 * ((∫ ω, Q3 ω ∂μ) - P.lam3))
    (harr23 : (∫ ω, A2 ω * A3 ω ∂μ) = P.lam2 * P.lam3)
    (hstat : (∫ ω, (Q2 ω - D2 ω + A2 ω) * (Q3 ω - D3 ω + A3 ω) ∂μ) =
      (∫ ω, Q2 ω * Q3 ω ∂μ)) :
    P.s3 * (∫ ω, if 0 < Q3 ω then Q2 ω else 0 ∂μ) +
      P.s2 * (∫ ω, if 0 < Q2 ω then Q3 ω else 0 ∂μ) =
      P.lam3 * (∫ ω, Q2 ω ∂μ) + P.lam2 * (∫ ω, Q3 ω ∂μ) - P.lam2 * P.lam3 := by
  have hexpand : (fun ω => (Q2 ω - D2 ω + A2 ω) * (Q3 ω - D3 ω + A3 ω)) =ᵐ[μ]
      (fun ω => Q2 ω * Q3 ω - Q2 ω * D3 ω - D2 ω * Q3 ω +
        (Q2 ω - D2 ω) * A3 ω + A2 ω * (Q3 ω - D3 ω) + A2 ω * A3 ω) := by
    filter_upwards [hdisjoint] with ω hω
    linear_combination hω
  have hI1 : Integrable (fun ω => Q2 ω * Q3 ω - Q2 ω * D3 ω) μ := hqq.sub hq2d3
  have hI2 : Integrable (fun ω => Q2 ω * Q3 ω - Q2 ω * D3 ω - D2 ω * Q3 ω) μ := hI1.sub hd2q3
  have hI3 : Integrable (fun ω => Q2 ω * Q3 ω - Q2 ω * D3 ω - D2 ω * Q3 ω +
      (Q2 ω - D2 ω) * A3 ω) μ := hI2.add hq2a3
  have hI4 : Integrable (fun ω => Q2 ω * Q3 ω - Q2 ω * D3 ω - D2 ω * Q3 ω +
      (Q2 ω - D2 ω) * A3 ω + A2 ω * (Q3 ω - D3 ω)) μ := hI3.add ha2q3
  rw [integral_congr_ae hexpand,
    integral_add hI4 haa, integral_add hI3 ha2q3, integral_add hI2 hq2a3,
    integral_sub hI1 hd2q3, integral_sub hqq hq2d3,
    hdep3, hdep2, harr3, harr2, harr23] at hstat
  linear_combination -hstat

/-- The one-queue second-moment balance used twice in the boundary identity.
The first-moment departure balance and the arrival factorization are explicit. -/
theorem exact_queue_second_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Q R D A : Ω → ℝ) (r s lam : ℝ)
    (hqq : Integrable (fun ω => Q ω ^ 2) μ) (hqd : Integrable (fun ω => Q ω * D ω) μ)
    (hd : Integrable D μ) (hqa : Integrable (fun ω => (Q ω - D ω) * A ω) μ)
    (haa : Integrable (fun ω => A ω ^ 2) μ) (hBernoulli : ∀ᵐ ω ∂μ, D ω ^ 2 = D ω)
    (hfirst : (∫ ω, D ω ∂μ) = lam)
    (hserv : (∫ ω, Q ω * D ω ∂μ) =
      r * (∫ ω, if R ω = 0 then Q ω else 0 ∂μ) + s * (∫ ω, if 0 < R ω then Q ω else 0 ∂μ))
    (harrival : (∫ ω, (Q ω - D ω) * A ω ∂μ) = lam * ((∫ ω, Q ω ∂μ) - lam))
    (hstat : (∫ ω, (Q ω - D ω + A ω) ^ 2 ∂μ) = (∫ ω, Q ω ^ 2 ∂μ)) :
    r * (∫ ω, if R ω = 0 then Q ω else 0 ∂μ) + s * (∫ ω, if 0 < R ω then Q ω else 0 ∂μ) =
      lam * (∫ ω, Q ω ∂μ) + ((∫ ω, A ω ^ 2 ∂μ) + lam - 2 * lam ^ 2) / 2 := by
  have hexpand : (fun ω => (Q ω - D ω + A ω) ^ 2) =ᵐ[μ]
      (fun ω => Q ω ^ 2 - 2 * (Q ω * D ω) + D ω + 2 * ((Q ω - D ω) * A ω) + A ω ^ 2) := by
    filter_upwards [hBernoulli] with ω hω
    linear_combination hω
  have hsub : Integrable (fun ω => Q ω ^ 2 - 2 * (Q ω * D ω)) μ := hqq.sub (hqd.const_mul 2)
  have hlin : Integrable (fun ω => Q ω ^ 2 - 2 * (Q ω * D ω) + D ω) μ := hsub.add hd
  have hquad : Integrable (fun ω => Q ω ^ 2 - 2 * (Q ω * D ω) + D ω + 2 * ((Q ω - D ω) * A ω)) μ :=
    hlin.add (hqa.const_mul 2)
  rw [integral_congr_ae hexpand, integral_add hquad haa,
    integral_add hlin (hqa.const_mul 2), integral_add hsub hd, integral_sub hqq (hqd.const_mul 2),
    integral_const_mul 2 (fun ω => Q ω * D ω), integral_const_mul 2 (fun ω => (Q ω - D ω) * A ω),
    hfirst, hserv, harrival] at hstat
  linear_combination -(1 / 2) * hstat

/-- Asymmetric 2-homogeneous boundary moment in Proposition `exact-identities`
(2), from the cross identity and the two second-moment balances. -/
theorem exact_two_homogeneous_boundary_moment (P : Params3)
    (mean2 mean3 busy2 busy3 empty2 empty3 arrivalSq2 arrivalSq3 : ℝ)
    (hsame : P.lam2 / P.s2 = P.lam3 / P.s3)
    (hcross : P.s3 * busy2 + P.s2 * busy3 = P.lam3 * mean2 + P.lam2 * mean3 - P.lam2 * P.lam3)
    (h2 : P.r2 * empty2 + P.s2 * busy2 = P.lam2 * mean2 + (arrivalSq2 + P.lam2 - 2 * P.lam2 ^ 2) / 2)
    (h3 : P.r3 * empty3 + P.s3 * busy3 = P.lam3 * mean3 + (arrivalSq3 + P.lam3 - 2 * P.lam3 ^ 2) / 2) :
    P.s3 ^ 2 * P.r2 * empty2 + P.s2 ^ 2 * P.r3 * empty3 =
      P.s3 ^ 2 / 2 * (arrivalSq2 + P.lam2 - 2 * P.lam2 ^ 2) +
      P.s2 ^ 2 / 2 * (arrivalSq3 + P.lam3 - 2 * P.lam3 ^ 2) + P.s2 * P.s3 * P.lam2 * P.lam3 := by
  have hloads := (div_eq_div_iff P.s2_pos.ne' P.s3_pos.ne').mp hsame
  linear_combination P.s3 ^ 2 * h2 + P.s2 ^ 2 * h3 - P.s2 * P.s3 * hcross +
    P.s3 * mean2 * hloads - P.s2 * mean3 * hloads

/-- The boundary and mean queue lengths in the symmetric Bernoulli case,
with the common moments and their stationarity balances made explicit. -/
theorem exact_symmetric_bernoulli_moments (P : Params3) (hp : P.p3 = P.p2)
    (hl : P.lam3 = P.lam2) (hstable : P.lam2 < P.s2) (mean busy empty : ℝ)
    (hpartition : busy + empty = mean)
    (hcross : P.s3 * busy + P.s2 * busy = P.lam3 * mean + P.lam2 * mean - P.lam2 * P.lam3)
    (h2 : P.r2 * empty + P.s2 * busy = P.lam2 * mean + (P.lam2 + P.lam2 - 2 * P.lam2 ^ 2) / 2) :
    empty = P.lam2 * (1 - P.lam2 / 2) / (P.q1 * P.p2) ∧
    mean = P.lam2 * (1 - P.p2 - (1 - P.p2 / 2) * P.lam2) /
      (P.q1 * P.p2 * (1 - P.p2) - P.lam2) := by
  have hs3 : P.s3 = P.s2 := by simp only [Params3.s3, Params3.s2, hp]
  have hs2 : P.s2 = P.r2 * (1 - P.p2) := by simp only [Params3.s2, Params3.r2, hp]
  rw [hs3, hl] at hcross
  have hboundary : P.r2 * empty = P.lam2 * (1 - P.lam2 / 2) := by
    linear_combination h2 - (1 / 2) * hcross
  have hbusy : P.s2 * empty = (1 - P.p2) * P.lam2 * (1 - P.lam2 / 2) := by
    rw [hs2]
    linear_combination (1 - P.p2) * hboundary
  have hmean : mean * (P.s2 - P.lam2) = P.lam2 * (1 - P.p2 - (1 - P.p2 / 2) * P.lam2) := by
    linear_combination (1 / 2) * hcross - P.s2 * hpartition + hbusy
  constructor
  · change empty = _ / P.r2
    exact (eq_div_iff P.r2_pos.ne').mpr (by simpa only [mul_comm empty] using hboundary)
  · rw [show P.q1 * P.p2 * (1 - P.p2) = P.s2 by simp only [Params3.s2, hp]]
    exact (eq_div_iff (sub_pos.mpr hstable).ne').mpr hmean

open Lean Elab Command in
run_cmd do
  for n in [``exact_antidiagonal_emptiness, ``exact_diagonal_pgf, ``exact_cross_moment,
      ``exact_queue_second_moment, ``exact_two_homogeneous_boundary_moment,
      ``exact_symmetric_bernoulli_moments] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

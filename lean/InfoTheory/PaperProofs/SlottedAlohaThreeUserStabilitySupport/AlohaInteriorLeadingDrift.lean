import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaInteriorWeights
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryMomentWiring
import Lean.Util.CollectAxioms

/-! A weighted cubic plus a coordinate cubic has a uniformly negative
quadratic leading drift on a strict stable branch. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

/-- The first cubic controls both queues when user 3 is busy. On the
remaining axis, increasing the coefficient of (Q_2^3) absorbs the
potentially positive drift of the weighted cubic. -/
theorem aloha_branch_one_leading_drift (P : Params3) (hB : P.Branch1) :
    ∃ u v c : ℕ, 0 < u ∧ 0 < v ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ q : ℕ × ℕ,
        let x : ℝ := q.1
        let y : ℝ := q.2
        let d2 := P.lam2 - alohaDepartureProb2 P q
        let d3 := P.lam3 - alohaDepartureProb3 P q
        ((v : ℝ)*x+(u : ℝ)*y)^2 * ((v : ℝ)*d2+(u : ℝ)*d3) +
          (c : ℝ)*x^2*d2 ≤ -ε*(x^2+y^2) := by
  obtain ⟨u,v,hu,hv,hi,ha⟩ := aloha_branch_one_weights P hB
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hu.ne'
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hv.ne'
  have hs : P.lam2 < P.s2 := P.lam2_lt_s2 hB
  have hr : P.lam2 < P.r2 := by linarith only [hs, P.s2_add_c, P.c_pos]
  let axis : ℝ := (v : ℝ)^2*((v : ℝ)*(P.lam2-P.r2) + (u : ℝ)*P.lam3)
  obtain ⟨c, hc⟩ := exists_nat_gt ((axis+1)/(P.r2-P.lam2))
  have hc' : axis+(c : ℝ)*(P.lam2-P.r2) ≤ -1 := by
    have h := (div_lt_iff₀ (sub_pos.mpr hr)).1 hc
    nlinarith only [h]
  let ε := min 1 (min (-((v : ℝ)*(P.lam2-P.s2)+(u : ℝ)*(P.lam3-P.s3)))
    (-((v : ℝ)*P.lam2+(u : ℝ)*(P.lam3-P.r3))))
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (neg_pos.mpr hi) (neg_pos.mpr ha))
  refine ⟨u,v,c,hu,hv,ε,hε,?_⟩
  rintro ⟨i,j⟩
  dsimp only
  have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
  have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hL : (i : ℝ)+(j : ℝ) ≤ (v : ℝ)*(i : ℝ)+(u : ℝ)*(j : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hv1 hi0
    have h2 := mul_le_mul_of_nonneg_right hu1 hj0
    linarith only [h1,h2]
  have hL2 : (i : ℝ)^2+(j : ℝ)^2 ≤ ((v : ℝ)*(i : ℝ)+(u : ℝ)*(j : ℝ))^2 := by
    have h := pow_le_pow_left₀ (add_nonneg hi0 hj0) hL 2
    nlinarith only [h, mul_nonneg hi0 hj0]
  have hvj : 0 ≤ ((v : ℝ)*(i : ℝ)+(u : ℝ)*(j : ℝ))^2 := sq_nonneg _
  by_cases hjz : j = 0
  · subst j
    by_cases hiz : i = 0
    · subst i; simp
    · simp only [Nat.cast_zero, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
        alohaDepartureProb2, alohaDepartureProb3, ite_eq_right hiz]
      calc
        _ = (i : ℝ)^2*(axis + (c : ℝ)*(P.lam2-P.r2)) := by dsimp [axis]; ring
        _ ≤ (i : ℝ)^2*(-ε) := mul_le_mul_of_nonneg_left
          (hc'.trans (neg_le_neg (min_le_left _ _))) (sq_nonneg _)
        _ = _ := by ring
  · by_cases hiz : i = 0
    · subst i
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, zero_pow (by decide : 2 ≠ 0),
        alohaDepartureProb2, alohaDepartureProb3, ite_eq_right hjz, ite_true, sub_zero, add_zero]
      have he : (v : ℝ)*P.lam2+(u : ℝ)*(P.lam3-P.r3) ≤ -ε :=
        by
          have h : ε ≤ -((v : ℝ)*P.lam2+(u : ℝ)*(P.lam3-P.r3)) :=
            (min_le_right _ _).trans (min_le_right _ _)
          linarith only [h]
      have hw := mul_le_mul_of_nonneg_left he (sq_nonneg ((u : ℝ)*(j : ℝ)))
      have hjw : (j : ℝ)^2 ≤ ((u : ℝ)*(j : ℝ))^2 := by simpa using hL2
      exact hw.trans ((mul_le_mul_of_nonpos_right hjw (neg_nonpos.mpr hε.le)).trans_eq (mul_comm _ _))
    · simp only [alohaDepartureProb2, alohaDepartureProb3, ite_eq_right hiz, ite_eq_right hjz]
      have he : (v : ℝ)*(P.lam2-P.s2)+(u : ℝ)*(P.lam3-P.s3) ≤ -ε :=
        by
          have h : ε ≤ -((v : ℝ)*(P.lam2-P.s2)+(u : ℝ)*(P.lam3-P.s3)) :=
            (min_le_right _ _).trans (min_le_left _ _)
          linarith only [h]
      have hw := mul_le_mul_of_nonneg_left he hvj
      have hc0 : (c : ℝ)*(i : ℝ)^2*(P.lam2-P.s2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hs.le)
      have hf := mul_le_mul_of_nonpos_right hL2 (neg_nonpos.mpr hε.le)
      linarith only [hw, hc0, hf]

open Lean Elab Command in
run_cmd do
  let n := ``aloha_branch_one_leading_drift
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

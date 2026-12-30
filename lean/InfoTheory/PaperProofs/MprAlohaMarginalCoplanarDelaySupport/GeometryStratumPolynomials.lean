import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.Defs
import Lean.Util.CollectAxioms

/-! Polynomial tests for the coplanarity, supporting inequalities, and
block relations on positive marginal coordinates. -/

open Finset Set MvPolynomial
open scoped BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

abbrev ProfileCoordinate (N : ℕ) := {p : Finset (Fin N) × Fin N // p.2 ∈ p.1}

def marginalPolynomial {N : ℕ} (S : Finset (Fin N)) (i : Fin N) :
    MvPolynomial (ProfileCoordinate N) ℝ :=
  if hi : i ∈ S then X ⟨(S,i),hi⟩ else 0

def planeCoefficientNum {N : ℕ} (i j : Fin N) : MvPolynomial (ProfileCoordinate N) ℝ :=
  if i = j then 1 else marginalPolynomial {i} i - marginalPolynomial {i,j} i

def planeCoefficientDen {N : ℕ} (i j : Fin N) : MvPolynomial (ProfileCoordinate N) ℝ :=
  if i = j then marginalPolynomial {i} i
  else marginalPolynomial {i} i * marginalPolynomial {i,j} j

def planePolynomial {N : ℕ} (S : Finset (Fin N)) (i : Fin N) :
    MvPolynomial (ProfileCoordinate N) ℝ :=
  (∑ j ∈ S, planeCoefficientNum i j * marginalPolynomial S j *
    ∏ k ∈ S.erase j, planeCoefficientDen i k) - ∏ j ∈ S, planeCoefficientDen i j

def blockPairPolynomial {N : ℕ} (i j : Fin N) : MvPolynomial (ProfileCoordinate N) ℝ :=
  marginalPolynomial {i,j} i * marginalPolynomial {j} j +
    marginalPolynomial {i,j} j * marginalPolynomial {i} i -
    marginalPolynomial {i} i * marginalPolynomial {j} j

def profileCoordinates {N : ℕ} (P : MarginalProfile N) : ProfileCoordinate N → ℝ :=
  fun q => P.q q.val.1 q.val.2

theorem eval_marginalPolynomial {N : ℕ} (P : MarginalProfile N) (S : Finset (Fin N)) (i : Fin N) :
    eval (profileCoordinates P) (marginalPolynomial S i) = P.q S i := by
  by_cases hi : i ∈ S
  · simp [marginalPolynomial, hi, profileCoordinates]
  · simp [marginalPolynomial, hi, P.zero_of_not_mem S i hi]

theorem eval_planeCoefficientDen_pos {N : ℕ} (P : MarginalProfile N) (i j : Fin N) :
    0 < eval (profileCoordinates P) (planeCoefficientDen i j) := by
  by_cases hij : i = j
  · simpa only [planeCoefficientDen, ite_eq_left hij, eval_marginalPolynomial] using
      P.pos {i} i (mem_singleton_self i)
  · simp only [planeCoefficientDen, ite_eq_right hij, map_mul, eval_marginalPolynomial]
    exact mul_pos (P.pos {i} i (mem_singleton_self i)) (P.pos {i,j} j (by simp))

theorem eval_planeCoefficient {N : ℕ} (P : MarginalProfile N) (i j : Fin N) :
    eval (profileCoordinates P) (planeCoefficientNum i j) =
      P.aMat i j * eval (profileCoordinates P) (planeCoefficientDen i j) := by
  by_cases hij : i = j
  · subst j
    rw [planeCoefficientNum, planeCoefficientDen, ite_eq_left rfl, ite_eq_left rfl, map_one,
      eval_marginalPolynomial, P.aMat_diag, one_div_mul_cancel (P.pos {i} i (by simp)).ne']
  · simp only [planeCoefficientNum, planeCoefficientDen, ite_eq_right hij, map_sub, map_mul,
      eval_marginalPolynomial]
    rw [P.aMat_offdiag hij]
    field_simp [(P.pos {i} i (by simp)).ne', (P.pos {i,j} j (by simp)).ne']

theorem eval_planePolynomial {N : ℕ} (P : MarginalProfile N) (S : Finset (Fin N)) (i : Fin N) :
    eval (profileCoordinates P) (planePolynomial S i) =
      (∏ j ∈ S, eval (profileCoordinates P) (planeCoefficientDen i j)) *
        (P.L i (P.vertex S) - 1) := by
  rw [P.L_vertex]
  simp only [planePolynomial, map_sub, map_sum, map_mul, map_prod, eval_marginalPolynomial]
  rw [mul_sub, mul_one, mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [eval_planeCoefficient P i j, ← prod_erase_mul _ _ hj]
  ring

theorem eval_blockPairPolynomial {N : ℕ} (P : MarginalProfile N) (i j : Fin N) :
    eval (profileCoordinates P) (blockPairPolynomial i j) =
      P.q {i} i * P.q {j} j * (P.D_pair i j - 1) := by
  simp only [blockPairPolynomial, map_sub, map_add, map_mul, eval_marginalPolynomial, MarginalProfile.D_pair]
  field_simp [(P.pos {i} i (by simp)).ne', (P.pos {j} j (by simp)).ne']

/-- The supporting and active coplanarity tests are exactly polynomial
tests on positive marginal profiles. -/
theorem profile_planePolynomial_tests {N : ℕ} (P : MarginalProfile N) (S : Finset (Fin N)) (i : Fin N) :
    (eval (profileCoordinates P) (planePolynomial S i) = 0 ↔ P.L i (P.vertex S) = 1) ∧
    (eval (profileCoordinates P) (planePolynomial S i) ≤ 0 ↔ P.L i (P.vertex S) ≤ 1) := by
  have h : 0 < ∏ j ∈ S, eval (profileCoordinates P) (planeCoefficientDen i j) :=
    Finset.prod_pos fun j _ => eval_planeCoefficientDen_pos P i j
  rw [eval_planePolynomial]
  constructor
  · rw [mul_eq_zero, or_iff_right h.ne', sub_eq_zero]
  · simpa only [mul_zero, sub_nonpos] using
      (mul_le_mul_iff_right₀ (b := P.L i (P.vertex S) - 1) (c := 0) h)

theorem profile_blockPairPolynomial_tests {N : ℕ} (P : MarginalProfile N) (i j : Fin N) :
    (eval (profileCoordinates P) (blockPairPolynomial i j) = 0 ↔ P.D_pair i j = 1) ∧
    (0 < eval (profileCoordinates P) (blockPairPolynomial i j) ↔ 1 < P.D_pair i j) := by
  have h := mul_pos (P.pos {i} i (by simp)) (P.pos {j} j (by simp))
  rw [eval_blockPairPolynomial]
  constructor
  · rw [mul_eq_zero, or_iff_right h.ne', sub_eq_zero]
  · rw [mul_pos_iff_of_pos_left h, sub_pos]

def profileBlockStratum {N r : ℕ} (blk : Fin N → Fin r) : Set (ProfileCoordinate N → ℝ) :=
  {x | ∃ P : MarginalProfile N, P.CondA ∧ P.CondB ∧
    (∀ i j, (i = j ∨ P.D_pair i j = 1) ↔ blk i = blk j) ∧ profileCoordinates P = x}

/-- The tests range over finite index types. They give a basic semialgebraic
description of the entire stratum, including all of its faces. -/
theorem mem_profileBlockStratum_iff_polynomials {N r : ℕ} (blk : Fin N → Fin r)
    (x : ProfileCoordinate N → ℝ) :
    x ∈ profileBlockStratum blk ↔
      (∀ c, 0 < eval x (X c)) ∧
      (∀ c, 0 ≤ eval x (1 - X c)) ∧
      (∀ (c d : ProfileCoordinate N), c.val.2 = d.val.2 → c.val.1 ⊆ d.val.1 →
        0 ≤ eval x (X c - X d)) ∧
      (∀ S i, i ∈ S → eval x (planePolynomial S i) = 0) ∧
      (∀ S i, i ∉ S → eval x (planePolynomial S i) ≤ 0) ∧
      (∀ i j, i ≠ j → blk i = blk j → eval x (blockPairPolynomial i j) = 0) ∧
      (∀ i j, blk i ≠ blk j → 0 < eval x (blockPairPolynomial i j)) := by
  constructor
  · rintro ⟨P, hA, hB, hblk, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c
      simpa [profileCoordinates] using P.pos c.val.1 c.val.2 c.property
    · intro c
      simpa [profileCoordinates] using P.le_one c.val.1 c.val.2 c.property
    · intro c d hcd hsub
      simp only [map_sub, eval_X, sub_nonneg, profileCoordinates]
      rw [← hcd]
      exact P.mono hsub c.val.2 c.property
    · exact fun S i hi => (profile_planePolynomial_tests P S i).1.mpr (hA S i hi)
    · exact fun S i hi => (profile_planePolynomial_tests P S i).2.mpr (hB S i hi)
    · intro i j hij he
      exact (profile_blockPairPolynomial_tests P i j).1.mpr (((hblk i j).mpr he).resolve_left hij)
    · intro i j hne
      have hij : i ≠ j := fun h => hne (congrArg blk h)
      have hge := (P.L_singleton_other_le_one_iff hij).mp (hB {j} i (by simp [hij]))
      have he : P.D_pair i j ≠ 1 := fun h => hne ((hblk i j).mp (Or.inr h))
      exact (profile_blockPairPolynomial_tests P i j).2.mpr (lt_of_le_of_ne hge (Ne.symm he))
  · rintro ⟨hpos, hone, hmono, hA, hB, heq, hlt⟩
    let q : Finset (Fin N) → Fin N → ℝ := fun S i => if h : i ∈ S then x ⟨(S,i),h⟩ else 0
    let P : MarginalProfile N := {
      q := q
      pos := fun S i hi => by simpa [q, hi] using hpos ⟨(S,i),hi⟩
      le_one := fun S i hi => by simpa [q, hi] using hone ⟨(S,i),hi⟩
      zero_of_not_mem := fun S i hi => by simp [q, hi]
      mono := fun {S S'} hs i hi => by
        simpa [q, hi, hs hi] using hmono ⟨(S,i),hi⟩ ⟨(S',i),hs hi⟩ rfl hs }
    have hx : profileCoordinates P = x := by
      funext c
      simp [profileCoordinates, P, q, c.property]
    refine ⟨P, ?_, ?_, ?_, hx⟩
    · intro S i hi
      exact (profile_planePolynomial_tests P S i).1.mp (hx.symm ▸ hA S i hi)
    · intro S i hi
      exact (profile_planePolynomial_tests P S i).2.mp (hx.symm ▸ hB S i hi)
    · intro i j
      by_cases hij : i = j
      · subst j; simp
      simp only [hij, false_or]
      constructor
      · intro hd
        by_contra hblk
        have h := (profile_blockPairPolynomial_tests P i j).2.mp (hx.symm ▸ hlt i j hblk)
        exact (ne_of_gt h) hd
      · intro hblk
        exact (profile_blockPairPolynomial_tests P i j).1.mp (hx.symm ▸ heq i j hij hblk)

open Lean Elab Command in
run_cmd do
  for n in [``eval_planePolynomial, ``eval_blockPairPolynomial,
      ``profile_planePolynomial_tests, ``profile_blockPairPolynomial_tests,
      ``mem_profileBlockStratum_iff_polynomials] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

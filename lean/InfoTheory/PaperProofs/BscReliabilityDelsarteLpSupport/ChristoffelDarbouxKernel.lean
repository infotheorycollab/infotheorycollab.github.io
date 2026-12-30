import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.KrawtchoukJacobi
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Lean.Util.CollectAxioms

/-! The real Christoffel–Darboux identity and the point selecting the MRRW1 certificate. -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Finset Set

private def christoffelDarbouxEdge (n j : ℕ) (a x : ℝ) : ℝ :=
  ((j : ℝ) + 1) / (n.choose j : ℝ) *
    (krawtchouk n j a * krawtchouk n (j + 1) x - krawtchouk n (j + 1) a * krawtchouk n j x)

private lemma choose_adjacent_weight {n j : ℕ} (hj₀ : 0 < j) (hjn : j ≤ n) :
    ((n - j + 1 : ℕ) : ℝ) / (n.choose j : ℝ) = ((j - 1 : ℕ) + 1 : ℝ) / (n.choose (j - 1) : ℝ) := by
  have hprev : j - 1 + 1 = j := by omega
  have hrest : n - (j - 1) = n - j + 1 := by omega
  have hn₁ : (n.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hjn).ne'
  have hn₂ : (n.choose (j - 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : j - 1 ≤ n)).ne'
  apply (div_eq_div_iff hn₁ hn₂).2
  have hNat := Nat.choose_succ_right_eq n (j - 1)
  rw [hprev, hrest] at hNat
  have hReal : (n.choose j : ℝ) * (j : ℝ) = (n.choose (j - 1) : ℝ) * ((n - j + 1 : ℕ) : ℝ) := by
    exact_mod_cast hNat
  have hcast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast hprev
  rw [hcast, mul_comm ((n - j + 1 : ℕ) : ℝ), mul_comm (j : ℝ)]
  exact hReal.symm

private lemma christoffelDarboux_step {n j : ℕ} (hj : j < n) (a x : ℝ) :
    (2 * (a - x)) * (krawtchouk n j a * krawtchouk n j x / (n.choose j : ℝ)) =
    christoffelDarbouxEdge n j a x - (if j = 0 then 0 else christoffelDarbouxEdge n (j - 1) a x) := by
  have ha := krawtchouk_three_term_real hj a
  have hx := krawtchouk_three_term_real hj x
  have hnum : 2 * (a - x) * (krawtchouk n j a * krawtchouk n j x) =
      ((j : ℝ) + 1) *
        (krawtchouk n j a * krawtchouk n (j + 1) x - krawtchouk n (j + 1) a * krawtchouk n j x) +
      if j = 0 then 0 else ((n - j + 1 : ℕ) : ℝ) *
        (krawtchouk n j a * krawtchouk n (j - 1) x - krawtchouk n (j - 1) a * krawtchouk n j x) := by
    calc
      _ = krawtchouk n j a * (((n : ℝ) - 2 * x) * krawtchouk n j x) -
          (((n : ℝ) - 2 * a) * krawtchouk n j a) * krawtchouk n j x := by ring
      _ = _ := by rw [ha, hx]; split_ifs <;> ring
  rw [← mul_div_assoc, hnum, add_div, christoffelDarbouxEdge, ← div_mul_eq_mul_div]
  by_cases hj₀ : j = 0
  · simp [hj₀]
  · have hprev : j - 1 + 1 = j := by omega
    rw [ite_eq_right hj₀, ite_eq_right hj₀, ← div_mul_eq_mul_div,
      choose_adjacent_weight (Nat.pos_of_ne_zero hj₀) hj.le]
    unfold christoffelDarbouxEdge
    rw [hprev]
    ring

/-- The identity after multiplying out the diagonal factor, valid at all real `a` and `x`. -/
theorem krawtchouk_christoffel_darboux {n t : ℕ} (ht : t < n) (a x : ℝ) :
    (2 * (a - x)) * (∑ j ∈ Finset.range (t + 1), krawtchouk n j a * krawtchouk n j x / (n.choose j : ℝ)) =
      ((t : ℝ) + 1) / (n.choose t : ℝ) *
        (krawtchouk n t a * krawtchouk n (t + 1) x - krawtchouk n (t + 1) a * krawtchouk n t x) := by
  change _ = christoffelDarbouxEdge n t a x
  induction t with
  | zero =>
    simpa only [Nat.zero_add, Finset.sum_range_one, ite_true, sub_zero] using christoffelDarboux_step ht a x
  | succ t ih =>
    rw [Finset.sum_range_succ, mul_add, ih (by omega), christoffelDarboux_step ht a x,
      ite_eq_right (Nat.succ_ne_zero t), Nat.succ_sub_one]
    ring

/-- The printed quotient identity with `c₁ = -K_(t+1)(a)` and `c₂ = K_t(a)`. -/
theorem krawtchouk_christoffel_darboux_div {n t : ℕ} (ht : t < n) {a x : ℝ} (hax : a ≠ x) :
    (-krawtchouk n (t + 1) a * krawtchouk n t x + krawtchouk n t a * krawtchouk n (t + 1) x) / (a - x) =
      (2 * (n.choose t : ℝ) / ((t : ℝ) + 1)) *
        ∑ j ∈ Finset.range (t + 1), krawtchouk n j a * krawtchouk n j x / (n.choose j : ℝ) := by
  have hchoose : 0 < (n.choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht.le
  have ht₁ : 0 < (t : ℝ) + 1 := by positivity
  have h := krawtchouk_christoffel_darboux ht a x
  field_simp [hchoose.ne', ht₁.ne', sub_ne_zero.mpr hax] at h ⊢
  linarith

private lemma krawtchouk_at_zero (n j : ℕ) : krawtchouk n j 0 = (n.choose j : ℝ) := by
  have h := GilbertVarshamovStoppedSieve.krawtchoukPoly_eval_nat n j 0 (Nat.zero_le n)
  rw [krawtchoukPoly_eval_eq, Nat.cast_zero, Nat.sub_zero] at h
  rw [h, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]
  · simp

private lemma krawtchouk_continuous (n j : ℕ) : Continuous (krawtchouk n j) := by
  have hEq : (GilbertVarshamovStoppedSieve.krawtchoukPoly n j).eval = krawtchouk n j :=
    funext (krawtchoukPoly_eval_eq n j)
  rw [← hEq]
  exact (GilbertVarshamovStoppedSieve.krawtchoukPoly n j).continuous

private lemma krawtchouk_pos_below_smallestRoot {n p : ℕ} (hp : p < n) {x : ℝ}
    (hx₀ : 0 ≤ x) (hx : x < krawtchoukSmallestRoot n p) : 0 < krawtchouk n (p + 1) x := by
  by_contra! hxneg
  have hzero : 0 < krawtchouk n (p + 1) 0 := by
    rw [krawtchouk_at_zero]
    exact_mod_cast Nat.choose_pos (Nat.succ_le_of_lt hp)
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hx₀
    (krawtchouk_continuous n (p + 1)).continuousOn (show 0 ∈ Set.Icc _ _ from ⟨hxneg, hzero.le⟩)
  exact (not_le_of_gt (hy.2.trans_lt hx)) ((krawtchoukSmallestRoot_isLeast hp).2 (show y ∈ _ from hy0))

private lemma krawtchoukSmallestRoot_le_of_le {n p q : ℕ} (hpq : p ≤ q) (hq : q < n) :
    krawtchoukSmallestRoot n q ≤ krawtchoukSmallestRoot n p := by
  induction q, hpq using Nat.le_induction with
  | base => exact le_rfl
  | succ q hpq ih =>
    exact (krawtchoukSmallestRoot_step_lt hq).le.trans (ih (Nat.lt_of_succ_lt hq))

private lemma krawtchouk_positive_through_cutoff {n t j : ℕ} (ht : t < n) (hjt : j ≤ t) {a : ℝ}
    (ha₀ : 0 ≤ a) (ha : a < krawtchoukSmallestRoot n (t - 1)) : 0 < krawtchouk n j a := by
  cases j with
  | zero => simp [krawtchouk, realChoose]
  | succ j =>
    apply krawtchouk_pos_below_smallestRoot (by omega : j < n) ha₀
    exact ha.trans_le (krawtchoukSmallestRoot_le_of_le (by omega : j ≤ t - 1) (by omega))

/-- A point strictly between the two consecutive least roots with the exact printed coefficient ratio. -/
theorem krawtchouk_christoffel_darboux_point {n t : ℕ} (ht₀ : 1 ≤ t) (ht : t < n)
    (hrootPos : 0 < krawtchoukSmallestRoot n t) :
    ∃ a : ℝ, krawtchoukSmallestRoot n t < a ∧ a < krawtchoukSmallestRoot n (t - 1) ∧
      0 < -krawtchouk n (t + 1) a ∧ (∀ j ≤ t, 0 < krawtchouk n j a) ∧
      -krawtchouk n (t + 1) a * (n.choose t : ℝ) = krawtchouk n t a * (n.choose (t + 1) : ℝ) := by
  let l := krawtchoukSmallestRoot n t
  let u := krawtchoukSmallestRoot n (t - 1)
  have hdeg : t - 1 + 1 = t := by omega
  have hlu : l < u := by
    have h := krawtchoukSmallestRoot_step_lt (n := n) (p := t - 1) (by rwa [hdeg])
    simpa only [hdeg] using h
  have hu₀ : 0 < u := hrootPos.trans hlu
  have hlRoot : krawtchouk n (t + 1) l = 0 := (krawtchoukSmallestRoot_isLeast ht).1
  have huRoot : krawtchouk n t u = 0 := by
    have h : krawtchouk n (t - 1 + 1) u = 0 := (krawtchoukSmallestRoot_isLeast (by omega : t - 1 < n)).1
    simpa only [hdeg] using h
  have hPrev : 0 < krawtchouk n (t - 1) u := by
    by_cases ht₁ : t = 1
    · simp [ht₁, krawtchouk, realChoose]
    · have hprev : t - 2 + 1 = t - 1 := by omega
      have hm : u < krawtchoukSmallestRoot n (t - 2) := by
        have h := krawtchoukSmallestRoot_step_lt (n := n) (p := t - 2) (by omega)
        simpa only [hprev] using h
      simpa only [hprev] using krawtchouk_pos_below_smallestRoot (by omega : t - 2 < n) hu₀.le hm
  have hNext : krawtchouk n (t + 1) u < 0 := by
    have h := krawtchouk_three_term_real ht u
    rw [huRoot, mul_zero, ite_eq_right (by omega : t ≠ 0)] at h
    have hp : 0 < ((n - t + 1 : ℕ) : ℝ) * krawtchouk n (t - 1) u := mul_pos (by positivity) hPrev
    have hp' : ((t : ℝ) + 1) * krawtchouk n (t + 1) u < 0 := by linarith
    exact neg_of_mul_neg_right hp' (by positivity)
  let f (x : ℝ) := -krawtchouk n (t + 1) x * (n.choose t : ℝ) -
    krawtchouk n t x * (n.choose (t + 1) : ℝ)
  have hCont : Continuous f := ((krawtchouk_continuous n (t + 1)).neg.mul continuous_const).sub
    ((krawtchouk_continuous n t).mul continuous_const)
  have hCt : 0 < (n.choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht.le
  have hCt₁ : 0 < (n.choose (t + 1) : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.succ_le_of_lt ht)
  have hfl : f l < 0 := by
    have hp := krawtchouk_positive_through_cutoff ht (le_refl t) hrootPos.le hlu
    simpa only [f, hlRoot, neg_zero, zero_mul, zero_sub, neg_lt_zero] using mul_pos hp hCt₁
  have hfu : 0 < f u := by
    simpa only [f, huRoot, zero_mul, sub_zero] using mul_pos (neg_pos.mpr hNext) hCt
  obtain ⟨a, ha, hfa⟩ := intermediate_value_Ioo hlu.le hCont.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (f l) (f u) from ⟨hfl, hfu⟩)
  have ha₀ := hrootPos.trans ha.1
  have haPos j (hj : j ≤ t) := krawtchouk_positive_through_cutoff ht hj ha₀.le ha.2
  have hfa' : -krawtchouk n (t + 1) a * (n.choose t : ℝ) =
      krawtchouk n t a * (n.choose (t + 1) : ℝ) := sub_eq_zero.mp hfa
  have hprod : 0 < -krawtchouk n (t + 1) a * (n.choose t : ℝ) := by
    rw [hfa']
    exact mul_pos (haPos t le_rfl) hCt₁
  exact ⟨a, ha.1, ha.2, pos_of_mul_pos_left hprod hCt.le, haPos, hfa'⟩

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in [``krawtchouk_christoffel_darboux, ``krawtchouk_christoffel_darboux_div,
      ``krawtchouk_christoffel_darboux_point] do
    let axs ← collectAxioms decl
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

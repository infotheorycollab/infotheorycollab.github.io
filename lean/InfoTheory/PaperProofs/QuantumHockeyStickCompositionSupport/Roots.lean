module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.LinearCombination

@[expose] public section
/-! Scalar identities for Appendix A. Variables are s = 1-δ and v = g-1. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition

def M (s : ℝ) := s*(1-s)
def A (s v : ℝ) := (1+v)*(1-s)
def L (s v : ℝ) := s^2*v
def num (s v : ℝ) := (A s v)^2 * M s +
  L s v * (2*(2+v)*A s v - (A s v)^2 - (2+v)*M s) + (2+v)*(L s v)^2
def den (s v : ℝ) := (M s + L s v)*((M s + L s v)^2 + L s v*(2+v-4*M s))
def numP (s v : ℝ) := (A s v)^2 * M s +
  (2+v)*L s v*(2*A s v - M s) + 2*(2+v)*(L s v)^2
def denP (s v : ℝ) := (M s + 2*L s v)*((M s)^2 + L s v*(2+v-2*M s))

theorem unrestricted (s v : ℝ) :
    s^2 * num s v - den s v = s^5*v^2*(1-(1+v)*s) := by
  simp only [num, den, M, A, L]
  ring

theorem ppt (s v : ℝ) :
    s^2 * numP s v - denP s v = -2*v^3*s^5*(1-s) := by
  simp only [numP, denP, M, A, L]
  ring

theorem threshold {s v : ℝ} (hs : 0 < s) (hu : s < 1) (hv : 0 < v) :
    (1/s^2 < num s v / den s v ↔ 1-1/(1+v) < 1-s) ∧
    numP s v / denP s v < 1/s^2 := by
  have hm : 0 < M s := mul_pos hs (sub_pos.mpr hu)
  have hL : 0 < L s v := by unfold L; positivity
  have h4 : 0 < 2+v-4*M s := by
    unfold M
    nlinarith [sq_nonneg (2*s-1)]
  have h2 : 0 < 2+v-2*M s := by linarith
  have hd : 0 < den s v := by unfold den; positivity
  have hdp : 0 < denP s v := by unfold denP; positivity
  have hs2 : 0 < s^2 := by positivity
  have hq : 0 < 1+v := by positivity
  constructor
  · rw [div_lt_div_iff₀ hs2 hd]
    have he : 1-1/(1+v) < 1-s ↔ s < 1/(1+v) := by constructor <;> intro h <;> linarith
    rw [he, lt_div_iff₀ hq]
    have hsign : 0 < s^5*v^2*(1-(1+v)*s) ↔ 0 < 1-(1+v)*s :=
      mul_pos_iff_of_pos_left (by positivity)
    rw [← unrestricted] at hsign
    constructor
    · intro h
      have := hsign.mp (by linarith)
      linarith
    · intro h
      have := hsign.mpr (by linarith)
      linarith
  · rw [div_lt_div_iff₀ hdp hs2]
    have hneg : 0 < 2*v^3*s^5*(1-s) := by
      have := sub_pos.mpr hu
      positivity
    linarith only [ppt s v, hneg]

def secularMoment (n : ℕ) (p q w z c : ℝ) :=
  w^2 / (p^2+c)^n + 2*w*z / (p*q+c)^n + z^2 / (q^2+c)^n

theorem benchmark :
    let S := secularMoment 1 (7/8) (1/8) (19/24) (5/24) (1/32)
    let V := secularMoment 2 (7/8) (1/8) (19/24) (5/24) (1/32)
    S = 5588/1377 ∧ V = 7883776/210681 ∧
    numP (1/2) (2/7) / denP (1/2) (2/7) = 6492/1639 ∧
    25/32 + S*((1/2)^2*S-1)/V = 3471535/4434624 ∧
    25/32 < (3471535/4434624 : ℝ) := by
  norm_num [secularMoment, numP, denP, M, A, L]

open Lean in
run_cmd do
  for n in #[``unrestricted, ``ppt, ``threshold, ``benchmark] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Qutrit parameters and positive roots of the finite secular equation. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Set

theorem parameters {g δ : ℝ} (hg : 1 < g) (hd : 0 < δ) (hu : δ < 1) :
    let m := δ*(1-δ)/(g+1)
    let a := g*δ/(g+1)
    let p := (1 + Real.sqrt (1-4*m))/2
    let q := 1-p
    let w := (p-a)/(p-q)
    let z := (a-q)/(p-q)
    0 < q ∧ q < a ∧ a < p ∧ p < 1 ∧ 0 < w ∧ w < 1 ∧ 0 < z ∧ z < 1 ∧
      w + z = 1 ∧ p*q = m ∧ p*z + q*w = a ∧ w/p + z/q = g/(1-δ) := by
  intro m a p q w z
  have hg0 : 0 < g := by linarith
  have hs : 0 < 1-δ := sub_pos.mpr hu
  have hm : 0 < m := by unfold m; positivity
  have h4 : 0 < 1-4*m := by
    unfold m
    rw [← mul_div_assoc, sub_pos, div_lt_iff₀ (by positivity : 0 < g+1)]
    nlinarith [sq_nonneg (2*δ-1)]
  have hroot := Real.sq_sqrt h4.le
  have hpos := Real.sqrt_pos.mpr h4
  have hprod : p*q = m := by unfold q p; nlinarith
  have hqp : q < p := by unfold q p; linarith
  have hsum : p+q = 1 := by unfold q; ring
  have hp : 0 < p := by linarith
  have hq : 0 < q := pos_of_mul_pos_right (hprod.symm ▸ hm) hp.le
  have hx : 0 < (a-q)*(p-a) := by
    have he : a*(1-a)-m = δ*((1-δ)*(g^2-1) + δ*g)/(g+1)^2 := by
      unfold a m
      field_simp
      ring
    have hg2 : 0 < g^2-1 := by nlinarith
    have h : 0 < a*(1-a)-m := by rw [he]; positivity
    nlinarith [congrArg (fun r => a*r) hsum]
  have ha : q < a := by
    by_contra! h
    exact (not_le.mpr hx) (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hb : a < p := by
    by_contra! h
    exact (not_le.mpr hx) (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  have hpq := sub_pos.mpr hqp
  have hw : 0 < w := div_pos (by linarith) hpq
  have hz : 0 < z := div_pos (by linarith) hpq
  have hsumw : w+z = 1 := by unfold w z; field_simp; ring
  have hmix : p*z+q*w = a := by unfold z w; field_simp; ring
  refine ⟨hq,ha,hb,by linarith,hw,by linarith,hz,by linarith,hsumw,hprod,hmix,?_⟩
  calc
    _ = (p*z + q*w)/(p*q) := by field_simp; ring
    _ = _ := by rw [hmix, hprod]; unfold a m; field_simp

variable {ι : Type} [Fintype ι] [Nonempty ι]

def resolvent (d w : ι → ℝ) (c : ℝ) := ∑ i, w i / (d i + c)

theorem resolvent_decreases {d w : ι → ℝ} (hd : ∀ i, 0 < d i) (hw : ∀ i, 0 < w i) :
    StrictAntiOn (resolvent d w) (Ici 0) := by
  intro a ha b hb hab
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  exact div_lt_div_of_pos_left (hw i) (add_pos_of_pos_of_nonneg (hd i) ha)
    (by linarith)

theorem positive_root {d w : ι → ℝ} (hd : ∀ i, 0 < d i) (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i = 1) {t : ℝ} (ht : 0 < t) (he : 1/t < resolvent d w 0) :
    ∃! c, 0 < c ∧ resolvent d w c = 1/t := by
  have hc : ContinuousOn (resolvent d w) (Icc 0 t) := by
    unfold resolvent
    apply continuousOn_finsetSum
    intro i hi
    exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun y hy => (add_pos_of_pos_of_nonneg (hd i) hy.1).ne')
  have hb : resolvent d w t ≤ 1/t := by
    calc
      _ ≤ ∑ i, w i / t := Finset.sum_le_sum fun i _ =>
        div_le_div_of_nonneg_left (hw i).le ht (le_add_of_nonneg_left (hd i).le)
      _ = 1/t := by simp only [div_eq_mul_inv, ← Finset.sum_mul, hs]
  obtain ⟨c,hc',hc''⟩ := intermediate_value_Icc' ht.le hc (show 1/t ∈ Icc _ _ from ⟨hb,he.le⟩)
  have hp : 0 < c := lt_of_le_of_ne hc'.1 (by intro h; subst c; linarith)
  refine ⟨c,⟨hp,hc''⟩,?_⟩
  intro y hy
  exact (resolvent_decreases hd hw).injOn hy.1.le hp.le (hy.2.trans hc''.symm)

open Lean in
run_cmd do
  for n in #[``parameters, ``resolvent_decreases, ``positive_root] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

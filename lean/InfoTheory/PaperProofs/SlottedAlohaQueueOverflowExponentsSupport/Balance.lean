module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp

/-! Theorem 9(1). Normalize the polynomial residual by the silence probability.
Bernoulli’s inequality gives a strict sign crossing without differentiating the radical. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Balance
open Set

def s (N : ℕ) (x : ℝ) := (1-x/N)^(N-1)
def residual (N : ℕ) (x : ℝ) :=
  N*(s N x)^2 - 1 + x*s N x*(1-(s N x)^2)/2

variable {N : ℕ} {x y : ℝ} (hN : 2 ≤ N)
include hN

theorem box (hx : x ∈ Ioo (0:ℝ) N) : 0 < s N x ∧ s N x < 1 := by
  have hn : 0 < (N:ℝ) := hx.1.trans hx.2
  have hp : 0 < 1-x/N := sub_pos.mpr ((div_lt_one hn).mpr hx.2)
  have hl : 1-x/N < 1 := sub_lt_self _ (div_pos hx.1 hn)
  exact ⟨pow_pos hp _, pow_lt_one₀ hp.le hl (by omega : N-1 ≠ 0)⟩

theorem decay (hx : x ∈ Ioo (0:ℝ) N) (hy : y ∈ Ioo (0:ℝ) N) (h : x < y) :
    s N y + (y-x)/2*s N y ≤ s N x := by
  have hn : 0 < (N:ℝ) := hx.1.trans hx.2
  have hd := sub_pos.mpr hy.2
  have hv : 0 < (y-x)/(N-y) := div_pos (sub_pos.mpr h) hd
  have hratio : 1+(y-x)/(N-y) = (1-x/N)/(1-y/N) := by
    have he : 0 < 1-y/N := sub_pos.mpr ((div_lt_one hn).mpr hy.2)
    field_simp
    ring
  have hpow := one_add_mul_le_pow (show -2 ≤ (y-x)/(N-y) by linarith) (N-1)
  rw [hratio, div_pow] at hpow
  have hcoeff : (y-x)/2 ≤ ((N-1:ℕ):ℝ)*((y-x)/(N-y)) := by
    rw [← mul_div_assoc, le_div_iff₀ hd, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have hn2 : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith only [mul_nonneg (sub_nonneg.mpr h.le)
      (show (0:ℝ) ≤ (N:ℝ)-2+y by linarith only [hn2,hy.1])]
  have hle : 1+(y-x)/2 ≤ s N x/s N y := le_trans (add_le_add_right hcoeff 1) hpow
  simpa only [add_mul, one_mul] using (le_div_iff₀ (box hN hy).1).mp hle

theorem anti : StrictAntiOn (fun x => residual N x / s N x) (Ioo (0:ℝ) N) := by
  intro x hx y hy hxy
  obtain ⟨hx0,hx1⟩ := box hN hx
  obtain ⟨hy0,hy1⟩ := box hN hy
  have hg := decay hN hx hy hxy
  have hlt : s N y < s N x := by
    linarith only [hg, mul_pos (sub_pos.mpr hxy) hy0]
  have hinv : (y-x)/2 ≤ 1/s N y-1/s N x := by
    rw [div_sub_div _ _ hy0.ne' hx0.ne', le_div_iff₀ (mul_pos hy0 hx0)]
    linarith only [hg, mul_nonneg (mul_nonneg (sub_nonneg.mpr hxy.le) hy0.le)
      (sub_nonneg.mpr hx1.le)]
  have hdiff : 0 < (s N x-s N y)*((N:ℝ)-x*(s N x+s N y)/2) := by
    apply mul_pos (sub_pos.mpr hlt)
    linarith only [hx.2, mul_pos hx.1 (show 0 < 2-(s N x+s N y) by linarith)]
  have form (t : ℝ) (ht : 0 < s N t) :
      residual N t / s N t = N*s N t - 1/s N t + t*(1-(s N t)^2)/2 := by
    unfold residual
    field_simp
  change residual N y / s N y < residual N x / s N x
  rw [form y hy0, form x hx0]
  linarith only [hinv, hdiff, mul_nonneg (sub_nonneg.mpr hxy.le) (sq_nonneg (s N y))]

theorem root :
    ∃! x : ℝ, x ∈ Ioo (0:ℝ) N ∧ residual N x = 0 := by
  have hn2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn : 0 < (N:ℝ) := by linarith
  have hc : Continuous (residual N) := by unfold residual s; fun_prop
  have ha : 0 < residual N 0 := by simp [residual,s]; linarith
  have hb : residual N N < 0 := by
    simp [residual, s, hn.ne', show N-1 ≠ 0 by omega]
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hn.le hc.continuousOn
    (show (0:ℝ) ∈ Icc (residual N N) (residual N 0) from ⟨hb.le,ha.le⟩)
  have hi : x ∈ Ioo (0:ℝ) N := by
    refine ⟨hx.1.lt_of_ne ?_, hx.2.lt_of_ne ?_⟩
    · intro e; rw [← e] at he; exact ha.ne' he
    · intro e; rw [e] at he; exact hb.ne he
  refine ⟨x, ⟨hi,he⟩, ?_⟩
  rintro y ⟨hy,hz⟩
  apply (anti hN).injOn hy hi
  simp only [hz, he, zero_div]

theorem original (hx : x ∈ Ioo (0:ℝ) N) :
    let c := 1-(1/2)*x*s N x
    let n := ((N-1:ℕ):ℝ)
    residual N x = 0 ↔ c + Real.sqrt (c*(c+n)) = n*s N x/(1-s N x) := by
  intro c n
  let R := n*s N x/(1-s N x)
  obtain ⟨hs,hl⟩ := box hN hx
  have hd := sub_pos.mpr hl
  have hn : 0 < n := by unfold n; exact_mod_cast (by omega : 0 < N-1)
  have hr : 0 < R := div_pos (mul_pos hn hs) hd
  have ident : (R^2 - 2*c*R - n*c)*(1-s N x)^2 = n * residual N x := by
    unfold R n c residual
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    field_simp
    ring
  have eq : residual N x = 0 ↔ R^2 - 2*c*R - n*c = 0 := by
    constructor
    · intro he
      rw [he, mul_zero] at ident
      exact (mul_eq_zero.mp ident).resolve_right (pow_ne_zero _ hd.ne')
    · intro he
      rw [he, zero_mul] at ident
      exact (mul_eq_zero.mp ident.symm).resolve_left hn.ne'
  rw [eq]
  change _ ↔ c + Real.sqrt (c*(c+n)) = R
  constructor
  · intro h
    have hrc : c ≤ R := by
      by_contra! hgt
      linarith only [h, mul_pos (sub_pos.mpr hgt) hr, mul_pos hn (hr.trans hgt), sq_nonneg R]
    rw [show c*(c+n) = (R-c)^2 by linarith only [h], Real.sqrt_sq (sub_nonneg.mpr hrc)]
    ring
  · intro h
    have hprod : 0 ≤ c*(c+n) := by
      by_contra! hneg
      rw [Real.sqrt_eq_zero_of_nonpos hneg.le, add_zero] at h
      have hc : 0 < c := by linarith
      exact (not_lt_of_ge (mul_nonneg hc.le (add_pos hc hn).le)) hneg
    have hsqr := Real.sq_sqrt hprod
    have he : Real.sqrt (c*(c+n)) = R-c := by linarith
    rw [he] at hsqr
    linarith only [hsqr]

theorem unique_balance :
    ∃! x : ℝ, x ∈ Ioo (0:ℝ) N ∧
      (let c := 1-(1/2)*x*s N x
       let n := ((N-1:ℕ):ℝ)
       c + Real.sqrt (c*(c+n)) = n*s N x/(1-s N x)) := by
  obtain ⟨x, ⟨hx, he⟩, hu⟩ := root hN
  refine ⟨x, ⟨hx, (original hN hx).mp he⟩, ?_⟩
  rintro y ⟨hy, heq⟩
  exact hu y ⟨hy, (original hN hy).mpr heq⟩

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Balance

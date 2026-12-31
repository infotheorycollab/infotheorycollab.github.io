module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Kernel
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Finset Polynomial Module
variable {F : Type*} [Field F] [Fintype F] {q t i j c : ℕ}
namespace Data
variable (D : Data F q t)

theorem row (hi : i ≠ t ∨ j ≠ t) :
    D.pairing (X^i) (X^j) = ∑ x : F, D.w x * x^(i+j*q) := by
  rw [pairing]
  have he : D.a * (X^i : F[X]).coeff t * (X^j : F[X]).coeff t^q = 0 := by
    rcases hi with hi|hj
    · simp [coeff_X_pow,Ne.symm hi]
    · simp [coeff_X_pow,Ne.symm hj,zero_pow D.pos.ne']
  rw [he,add_zero]
  simp only [eval_pow,eval_X,pow_add,pow_mul,mul_assoc]

variable {z : F[X]} (hD : t ≤ finrank F D.hull) (ht : q ≤ t)
  (hz : z.natDegree ≤ t) (hzz : D.pairing z z ≠ 0)
include hD ht hz hzz

theorem recurrence (hc : c < q) (hc' : q+c ≤ t)
    (hj : j < q) :
    D.against z (X^(j+1)) * D.against z (X^c)^q =
      D.against z (X^j) * D.against z (X^(q+c))^q := by
  have he : D.pairing (X^(j+1)) (X^c) = D.pairing (X^j) (X^(q+c)) := by
    have e : D.pairing (X^c) (X^(j+1)) = D.pairing (X^(q+c)) (X^j) := by
      rw [D.row (Or.inl (by omega : c ≠ t)),D.row (Or.inr (by omega : j ≠ t)),
        show c+(j+1)*q = q+c+j*q by ring]
    rw [← D.symmetry,← D.symmetry (X^(q+c)) (X^j), e]
  have deg : ∀ a ≤ t, (X^a : F[X]).natDegree ≤ t := by simp
  rw [D.factor hD z hz hzz (deg _ (by omega)) (deg _ (by omega)),
    D.factor hD z hz hzz (deg _ (by omega)) (deg _ (by omega))] at he
  field_simp at he
  exact he

theorem low_zero (hc : c < q) (hc' : q+c ≤ t) : D.against z (X^c) = 0 := by
  classical
  by_contra hn
  let L := D.against z
  let r := L (X^(q+c))^q / L (X^c)^q
  have hgeom : ∀ j ≤ q, L (X^j) = L 1 * r^j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [pow_succ r,← mul_assoc,← ih (by omega)]
      unfold r
      rw [← mul_div_assoc,eq_div_iff (pow_ne_zero q hn)]
      exact D.recurrence hD ht hz hzz hc hc' hj
  have he : ∀ x, L (deltaPoly q x) = L 1 * (deltaPoly q x).eval r := by
    intro x
    rw [deltaPoly,map_sum,eval_finsetSum,mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [map_smul,smul_eq_mul,hgeom _ (mem_range.mp hi).le,eval_smul,eval_pow,
      eval_X,smul_eq_mul,mul_left_comm]
  have h1 : D.pairing 1 1 = ∑ x, D.w x := by
    have := D.pos
    simp [pairing,coeff_one,show t ≠ 0 by omega]
  have hs : D.S ⊆ {r} := by
    classical
    intro x hx
    by_contra he'
    have hxr : r ≠ x := Ne.symm (mt mem_singleton.mpr he')
    have hdlt := (deltaDegree x D.pos).le.trans ht
    have hp := D.delta_pair ht x
    rw [← h1,D.factor hD z hz hzz hdlt hdlt,
      D.factor hD z hz hzz (f := 1) (g := 1) (by simp) (by simp)] at hp
    change (L (deltaPoly q x) / _) * (L (deltaPoly q x))^q = L 1 / _ * L 1 ^ q - _ at hp
    rw [he,mul_pow] at hp
    have heq : L 1 / D.pairing z z * L 1 ^ q =
        L 1 / D.pairing z z * L 1 ^ q - D.w x := by
      conv_lhs =>
        rw [← mul_one (L 1 / D.pairing z z * L 1 ^ q)]
      have hh := D.delta_norm x r
      simp only [hxr,↓reduceIte] at hh
      rw [← hh,← hp]
      ring
    exact (D.support x).mpr hx ((sub_eq_self.mp heq.symm))
  have hcard := card_le_card hs
  rw [card_singleton] at hcard
  have := D.size
  have := D.pos
  omega

theorem all_high_zero (hc : c < q) (hc' : q+c ≤ t) :
    D.against z (X^(q+c)) = 0 := by
  by_contra hn
  have ha : ∀ j < q, D.against z (X^j) = 0 := by
    intro j hj
    have he := D.recurrence hD ht hz hzz hc hc' hj
    rw [D.low_zero hD ht hz hzz hc hc',zero_pow D.pos.ne',mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_right (pow_ne_zero q hn)
  have h1 := D.low_zero hD ht hz hzz (show 0 < q from D.pos) (by omega)
  rw [pow_zero] at h1
  have ho := (D.hull_pairing (by simp : (1:F[X]).natDegree ≤ t)).mp
    (D.rank_kernel hD z hz hzz (by simp) h1) 1 (by simp)
  have := D.pos
  simp [pairing,coeff_one,show t ≠ 0 by omega] at ho
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.S.card by have := D.size; omega)
  have he : D.against z (deltaPoly q x) = 0 := by
    rw [deltaPoly,map_sum]
    apply sum_eq_zero
    intro i hi
    rw [map_smul, ha i (mem_range.mp hi),smul_zero]
  have hdeg := (deltaDegree x D.pos).le.trans ht
  have hh := (D.hull_pairing hdeg).mp (D.rank_kernel hD z hz hzz hdeg he) _ hdeg
  rw [D.delta_pair ht,ho,zero_sub,neg_eq_zero] at hh
  exact (D.support x).mpr hx hh
end Data
end InfoTheory.PaperProofs.MaximalHermitianHullMds

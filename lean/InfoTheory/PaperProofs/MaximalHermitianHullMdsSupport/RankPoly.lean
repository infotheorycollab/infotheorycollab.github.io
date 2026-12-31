module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.MomentRank

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Finset Polynomial Module
variable {F : Type*} [Field F] [Fintype F] {q t i j c a : ℕ}
namespace Data
variable (D : Data F q t)

def rankPoly (z : F[X]) := ∑ i ∈ range q, D.against z (X^i) • (X^(q-1-i) : F[X])

theorem rank_coeff (z : F[X]) (hc : c < q) :
    (D.rankPoly z).coeff (q-1-c) = D.against z (X^c) := by
  rw [rankPoly,finsetSum_coeff,sum_eq_single_of_mem c (mem_range.mpr hc)]
  · simp
  · intro j hj hne
    have := mem_range.mp hj
    simp [coeff_X_pow,show q-1-c ≠ q-1-j by omega]

variable {z : F[X]} (hD : t ≤ finrank F D.hull) (ht : q ≤ t)
  (hz : z.natDegree ≤ t) (hzz : D.pairing z z ≠ 0)
include hD ht hz hzz

theorem rank_bound : t+1 < 2*q := by
  by_contra! he
  have h1 := D.low_zero hD ht hz hzz (show 0 < q from D.pos) (by omega)
  rw [pow_zero] at h1
  have ho := (D.hull_pairing (by simp : (1:F[X]).natDegree ≤ t)).mp
    (D.rank_kernel hD z hz hzz (by simp) h1) 1 (by simp)
  have := D.pos
  simp [pairing,coeff_one,show t ≠ 0 by omega] at ho
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.S.card by have := D.size; omega)
  have hh : D.against z (deltaPoly q x) = 0 := by
    rw [deltaPoly,map_sum]
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [map_smul,D.low_zero hD ht hz hzz this (by omega),smul_zero]
  have hdeg := (deltaDegree x D.pos).le.trans ht
  have hhh := (D.hull_pairing hdeg).mp (D.rank_kernel hD z hz hzz hdeg hh) _ hdeg
  rw [D.delta_pair ht,ho,zero_sub,neg_eq_zero] at hhh
  exact (D.support x).mpr hx hhh

theorem rank_degree : (D.rankPoly z).natDegree ≤ 2*q-2-t := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have := mem_range.mp hi
  by_cases h : q+i ≤ t
  · simp [D.low_zero hD ht hz hzz this h]
  · exact (natDegree_smul_le _ _).trans (by rw [natDegree_X_pow]; omega)

omit ht in
theorem pair_iff {f : F[X]} (hf : f.natDegree ≤ t) :
    D.pairing f f = 0 ↔ D.against z f = 0 := by
  rw [D.factor hD z hz hzz hf hf]
  simp [hzz,D.pos.ne']

theorem rank_support (x : F) : (D.rankPoly z).eval x = 0 ↔ x ∉ D.S := by
  have he : (D.rankPoly z).eval x = D.against z (deltaPoly q x) := by
    rw [rankPoly,deltaPoly,map_sum,eval_finsetSum]
    apply sum_congr rfl
    intro i _
    rw [map_smul,eval_smul,eval_pow,eval_X,smul_eq_mul,smul_eq_mul,mul_comm]
  have h1 := D.low_zero hD ht hz hzz (show 0 < q from D.pos) (by omega)
  rw [pow_zero,← D.pair_iff hD hz hzz (by simp : (1:F[X]).natDegree ≤ t)] at h1
  have := D.pos
  simp [pairing,coeff_one,show t ≠ 0 by omega] at h1
  rw [he, ← D.pair_iff hD hz hzz ((deltaDegree x D.pos).le.trans ht),
    D.delta_pair ht,h1,zero_sub,neg_eq_zero, ← D.support,not_ne_iff]

theorem rank_inf : (D.rankPoly z).coeff (2*q-2-t) = 0 ↔ D.a = 0 := by
  let c := t+1-q
  have hb := D.rank_bound hD ht hz hzz
  have hc : c < q := by unfold c; omega
  have hc' : c > 0 := by unfold c; omega
  have he : t = c + (q-1) := by unfold c; omega
  have ht0 := D.all_high_zero hD ht hz hzz (show t-q < q by omega) (by omega)
  rw [Nat.add_sub_of_le ht, ← D.pair_iff hD hz hzz (by simp : (X^t:F[X]).natDegree ≤ t)] at ht0
  have hid : D.pairing (X^t) (X^t) = D.pairing (X^c) (X^c) + D.a := by
    rw [D.row (i := c) (j := c) (Or.inl (by omega)),pairing]
    simp only [eval_pow,eval_X,coeff_X_pow,ite_true,one_pow,mul_one]
    congr 1
    apply sum_congr rfl
    intro x _
    rw [mul_assoc,← pow_mul,← pow_add,show t+t*q = (c+c*q)+(q*q-1) by
      have h := Nat.mul_le_mul_right q (show 1 ≤ q from D.pos)
      rw [one_mul] at h
      rw [he,Nat.add_mul,Nat.sub_mul q 1 q,one_mul]
      omega, pow_add,← D.card]
    by_cases hx : x = 0
    · simp [hx,zero_pow (by omega : c+c*q ≠ 0)]
    · rw [FiniteField.pow_card_sub_one_eq_one _ hx,mul_one]
  rw [hid] at ht0
  rw [show 2*q-2-t = q-1-c by omega,D.rank_coeff z hc,
    ← D.pair_iff hD hz hzz (by rw [natDegree_X_pow]; omega : (X^c:F[X]).natDegree ≤ t)]
  exact ⟨fun h => by simpa [h] using ht0,fun h => by simpa [h] using ht0⟩

end Data
end InfoTheory.PaperProofs.MaximalHermitianHullMds

module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.DualBand
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Polynomial Finset Module
variable {F : Type*} [Field F] [Fintype F] {q t : ℕ}

namespace Data
variable (D : Data F q t)

def against (g : F[X]) : F[X] →ₗ[F] F where
  toFun f := D.pairing f g
  map_add' := by
    intro f h
    simp only [pairing,eval_add,coeff_add,mul_add,add_mul,sum_add_distrib]
    ring
  map_smul' := by
    intro c f
    simp only [pairing,eval_smul,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,
      RingHom.id_apply,mul_add,mul_sum]
    congr 1
    · apply sum_congr rfl
      intro x _
      ring
    · ring

theorem symmetry (f g : F[X]) : D.pairing f g ^ q = D.pairing g f := by
  rw [← D.power,pairing,pairing,map_add,map_sum]
  congr 1
  · apply sum_congr rfl
    intro x _
    rw [D.power,mul_pow,mul_pow,D.fixed,← pow_mul,← D.card,FiniteField.pow_card]
    ring
  · rw [D.power,mul_pow,mul_pow,D.infFixed,← pow_mul,← D.card,FiniteField.pow_card]
    ring

theorem rank_kernel (hd : t ≤ finrank F D.hull)
    (z : F[X]) (hz : z.natDegree ≤ t) (hzz : D.pairing z z ≠ 0)
    {f : F[X]} (hf : f.natDegree ≤ t) (h : D.against z f = 0) : D.InHull f := by
  let V := degreeLT F (t+1)
  let T := (D.against z).comp V.subtype
  have hV : ∀ g : F[X], g.natDegree ≤ t → g ∈ V := by
    intro g hg
    rw [show V = degreeLT F (t+1) from rfl,mem_degreeLT]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hg)
  have hT : T ≠ 0 := by
    intro he
    apply hzz
    exact DFunLike.congr_fun he (⟨z,hV z hz⟩ : V)
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hT
  unfold V at hdim
  rw [(degreeLTEquiv F (t+1)).finrank_eq,finrank_pi,Fintype.card_fin] at hdim
  have hsub : D.hull ≤ (LinearMap.ker T).map V.subtype := by
    intro g hg
    exact ⟨⟨g,hV g hg.1⟩, LinearMap.mem_ker.mpr ((D.hull_pairing hg.1).mp hg z hz),rfl⟩
  have heq : D.hull = (LinearMap.ker T).map V.subtype := by
    apply Submodule.eq_of_le_of_finrank_le hsub
    rw [← (Submodule.equivMapOfInjective V.subtype V.subtype_injective (LinearMap.ker T)).finrank_eq]
    exact (Nat.add_right_cancel hdim).le.trans hd
  change f ∈ D.hull
  rw [heq]
  exact ⟨⟨f,hV f hf⟩, LinearMap.mem_ker.mpr h,rfl⟩

theorem factor (hd : t ≤ finrank F D.hull)
    (z : F[X]) (hz : z.natDegree ≤ t) (hzz : D.pairing z z ≠ 0)
    {f g : F[X]} (hf : f.natDegree ≤ t) (hg : g.natDegree ≤ t) :
    D.pairing f g = (D.against z f / D.pairing z z) * (D.against z g)^q := by
  let c := D.against z f / D.pairing z z
  have h : D.InHull (f-c • z) := by
    apply D.rank_kernel hd z hz hzz
      ((natDegree_sub_le _ _).trans (max_le hf ((natDegree_smul_le _ _).trans hz)))
    rw [map_sub,map_smul,smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hzz).symm
  have he : D.against g (f-c • z) = 0 :=
    (D.hull_pairing h.1).mp h g hg
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at he
  change D.pairing f g = c * D.pairing g z ^ q
  rw [D.symmetry]
  exact he

end Data

def deltaPoly (q : ℕ) (x : F) := ∑ i ∈ range q, x^(q-1-i) • (X^i : F[X])

omit [Fintype F] in
theorem deltaDegree (x : F) (hq : 0 < q) : (deltaPoly q x).natDegree < q := by
  apply Nat.lt_of_le_of_lt _ (Nat.sub_lt hq (by decide : 0 < 1))
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_smul_le _ _).trans (by rw [natDegree_X_pow]; exact Nat.le_sub_one_of_lt (mem_range.mp hi))

namespace Data
variable (D : Data F q t)
include D

theorem delta_eval (x y : F) : (deltaPoly q x).eval y = (y-x)^(q-1) := by
  have hq : 1 < q := by
    have hc := Fintype.one_lt_card (α := F)
    rw [D.card] at hc
    by_contra! h
    have := Nat.mul_le_mul h h
    omega
  simp only [deltaPoly,eval_finsetSum,eval_smul,eval_pow,eval_X, smul_eq_mul]
  simp_rw [mul_comm (x^_) (y^_)]
  by_cases h : y = x
  · have hc : (q:F)*(q:F) = 0 := by
      rw [← Nat.cast_mul,← D.card,FiniteField.cast_card_eq_zero]
    have h0 := (mul_eq_zero.mp hc).elim id id
    rw [h,geom_sum₂_self,h0,zero_mul,sub_self,zero_pow (by omega : q-1 ≠ 0)]
  · apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    rw [geom_sum₂_mul,← pow_succ,Nat.sub_add_cancel hq.le,← D.power,← D.power,← D.power,map_sub]

theorem delta_norm (x y : F) [DecidableEq F] :
    (deltaPoly q x).eval y * ((deltaPoly q x).eval y)^q = if y=x then 0 else 1 := by
  rw [D.delta_eval, mul_comm,← pow_succ,← pow_mul]
  have he : (q-1)*(q+1) = q*q-1 := by
    rw [Nat.mul_add,Nat.mul_one,Nat.sub_mul,one_mul]
    have := Nat.mul_le_mul_right q (show 1 ≤ q from D.pos)
    rw [one_mul] at this
    have := D.pos
    omega
  rw [he,← D.card]
  split
  · subst y
    rw [sub_self,zero_pow (Nat.sub_pos_of_lt Fintype.one_lt_card).ne']
  · exact FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr ‹_›)

theorem delta_pair (ht : q ≤ t) (x : F) :
    D.pairing (deltaPoly q x) (deltaPoly q x) = (∑ y, D.w y) - D.w x := by
  classical
  rw [pairing, coeff_eq_zero_of_natDegree_lt ((deltaDegree x D.pos).trans_le ht),
    mul_zero, zero_mul, add_zero]
  simp_rw [mul_assoc, D.delta_norm, mul_ite, mul_zero, mul_one]
  rw [← sum_erase_add _ _ (mem_univ x), ← sum_erase_add _ D.w (mem_univ x)]
  simp only [↓reduceIte,add_zero,add_sub_cancel_right]
  exact sum_congr rfl fun y hy => by simp [(mem_erase.mp hy).1]

theorem diagonal (ht : q ≤ t) :
    ∃ z : F[X], z.natDegree ≤ t ∧ D.pairing z z ≠ 0 := by
  have hone : D.pairing 1 1 = ∑ y, D.w y := by
    have := D.pos
    simp [pairing,coeff_one,show t ≠ 0 by omega]
  by_cases h : D.pairing 1 1 = 0
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.S.card from lt_of_le_of_lt (Nat.zero_le _) D.size)
    refine ⟨deltaPoly q x, (deltaDegree x D.pos).le.trans ht,?_⟩
    rw [D.delta_pair ht, ← hone, h, zero_sub]
    exact neg_ne_zero.mpr ((D.support x).mpr hx)
  · exact ⟨1, by simp, h⟩

end Data
end InfoTheory.PaperProofs.MaximalHermitianHullMds

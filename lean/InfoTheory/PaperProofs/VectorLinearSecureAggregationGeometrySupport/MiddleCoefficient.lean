import Mathlib.RingTheory.Polynomial.Vieta
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Hankel

/-! Removing one monomial from an evaluation system. The missing
coefficient of the polynomial of prescribed roots controls injectivity. -/
namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.UniformInstance
open Polynomial
open scoped BigOperators Matrix
set_option maxHeartbeats 1600000
noncomputable section
variable {F : Type} [Field F] {d K p : ℕ}

def rootForm (t : Fin d → F) : F[X] := ∏ i, (X-C (t i))

lemma root_natDegree (t : Fin d → F) : (rootForm t).natDegree = d := by
  unfold rootForm
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp

lemma missing (t : Fin d → F) (ht : Function.Injective t)
    (u : Fin (d+1) → F) (hu : ∀ i, ∑ j : Fin (d+1), t i ^ j.val * u j = 0)
    (s : Fin (d+1)) (hs : (rootForm t).coeff s ≠ 0) (hz : u s = 0) : u = 0 := by
  let P := rootForm t
  let v (j : Fin (d+1)) := P.coeff j
  have hv (i : Fin d) : ∑ j : Fin (d+1), t i ^ j.val * v j = 0 := by
    have he : P.eval (t i) = 0 := by
      simp only [P,rootForm,eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [eval_eq_sum_range' (show P.natDegree < d+1 by rw [show P = rootForm t from rfl,root_natDegree];omega),
      ← Fin.sum_univ_eq_sum_range] at he
    simpa [v,mul_comm] using he
  let a := u (Fin.last d)
  let w (j : Fin (d+1)) := u j - a*v j
  have hw : w (Fin.last d) = 0 := by
    have he : v (Fin.last d) = 1 := by
      change (rootForm t).coeff d = 1
      have h := (monic_prod_X_sub_C t Finset.univ).coeff_natDegree
      change (rootForm t).coeff (rootForm t).natDegree = 1 at h
      rwa [root_natDegree] at h
    simp [w,he,a]
  have hsum (i : Fin d) : ∑ j : Fin (d+1), t i ^ j.val * w j = 0 := by
    simp only [w,mul_sub,Finset.sum_sub_distrib,hu, mul_left_comm _ a,
      ← Finset.mul_sum,hv,mul_zero,sub_zero]
  have hl : (fun j : Fin d => w j.castSucc) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero ht
    intro i
    simpa [Fin.sum_univ_castSucc,hw] using hsum i
  have hall (j : Fin (d+1)) : w j = 0 := by
    refine Fin.lastCases hw (fun i => ?_) j
    exact congrFun hl i
  have ha : a = 0 := by
    have he := sub_eq_zero.mp (hall s)
    exact (mul_eq_zero.mp (he.symm.trans hz)).resolve_right hs
  ext j
  simpa [w,ha] using hall j

lemma coefficient_nonzero [CharP F p] (s : ℕ) (hd : d = s+s)
    (a : Fin d → ℕ) (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, a i ≤ K)
    (hp : d.choose s * K^s < p) :
    (rootForm (fun i => (a i:F))).coeff s ≠ 0 := by
  classical
  let S := (Finset.univ : Finset (Fin d)).powersetCard s
  let N := ∑ t ∈ S, ∏ i ∈ t, a i
  have hn : 0 < N := by
    have hs : S.Nonempty := Finset.powersetCard_nonempty.mpr (by rw [Finset.card_univ,Fintype.card_fin];omega)
    exact Finset.sum_pos (fun t _ => Finset.prod_pos (fun i _ => ha i)) hs
  have hu : N ≤ d.choose s * K^s := by
    calc
      _ ≤ ∑ _t ∈ S, K^s := by
        refine Finset.sum_le_sum fun t ht => ?_
        have he := (Finset.mem_powersetCard.mp ht).2
        simpa [he] using Finset.prod_le_prod (s := t) (fun i _ => hb i)
      _ = _ := by simp [S,Finset.card_powersetCard]
  have hne : (N:F) ≠ 0 := fun h => (hu.trans_lt hp).not_ge
    (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff F p N).mp h))
  have he : (rootForm (fun i => (a i:F))).coeff s = (-1:F)^s * N := by
    unfold rootForm
    simp_rw [sub_eq_add_neg, ← map_neg]
    rw [Finset.prod_X_add_C_coeff _ _ (by simp;omega), Finset.card_univ,Fintype.card_fin,
      show d-s=s by omega]
    dsimp only [N,S]
    rw [Nat.cast_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Nat.cast_prod,Finset.prod_neg,(Finset.mem_powersetCard.mp ht).2]
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hne

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.UniformInstance

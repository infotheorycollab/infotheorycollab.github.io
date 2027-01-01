import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ArcConic
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.TwoConics

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ConicModel
open MvPolynomial MovingLines ArcBounds VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 2200000
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {M : ℕ}
    {inst : VLSAInstance F M 1 6} (H : AdaptedBasis inst 2)

def sixProfile (j i : Fin 6) : ℕ := if i = j then 0 else 1
def sixRank (j i : Fin 6) : ℝ := if i = j then 2 else 1
def sixBoundary (j i : Fin 6) : ℝ := if i = j then 1/2 else 3/5

variable {P : Fin 6 → Plane F}
    (hP : ∀ j, Curve (point H) (P j) (sixProfile j) 2)
    (hp : ∀ j, eval (basePoint 2) (P j) ≠ 0 →
      (fun i => sixRank j i / (2:ℕ)) ∈ inst.R_lin_single 2)

include hP hp in
lemma six_avoids (h0 : ∀ j, eval (basePoint 2) (P j) ≠ 0) :
    (∀ R ∈ inst.R_lin, 7/2 ≤ ∑ i, R i) ∧
    (fun _ => 7/12) ∈ inst.R_lin_single 12 ∧ inst.R_Z_lin_star = 7/12 := by
  have h := six_rates H hP
  have hb (i : Fin 6) : ∑ j, sixRank j i = 7 := by
    fin_cases i <;> norm_num [sixRank,Fin.sum_univ_succ]
  have he : (fun _ => 7/12) ∈ inst.R_lin_single 12 := by
    simpa using balanced (by decide) sixRank 7 (fun j => hp j (h0 j)) hb
  exact ⟨h.1,he,attained he h.2 (by decide)⟩

include hP hp in
lemma six_meets (j : Fin 6) (h0 : eval (basePoint 2) (P j) = 0)
    (ho : ∀ k, k ≠ j → eval (basePoint 2) (P k) ≠ 0) :
    (∀ R ∈ inst.R_lin, 3 ≤ ∑ i ∈ Finset.univ.erase j, R i) ∧
    sixBoundary j ∈ inst.R_lin_single 10 ∧ inst.R_Z_lin_star = 3/5 := by
  have hb := through_base H (hP j) h0
  have he : ∑ i, sixProfile j i = 5 := by
    fin_cases j <;> decide
  have hl := weighted_symmetric H _ _ (by rw [he]; decide) hb
  rw [he] at hl
  have hle : 3/5 ≤ inst.R_Z_lin_star := by norm_num at hl;linarith
  let a (k : Fin 5) := sixRank (j.succAbove k)
  have ha (k : Fin 5) : (fun i => a k i / (2:ℕ)) ∈ inst.R_lin_single 2 :=
    hp _ (ho _ (Fin.succAbove_ne _ _))
  have hs := stack_many (fun _ => 2) a ha Finset.univ Finset.univ_nonempty
  have ht (i : Fin 6) : (∑ k, a k i) / (10:ℝ) = sixBoundary j i := by
    unfold a
    have hu : ∑ k, sixRank k i = 7 := by
      fin_cases i <;> norm_num [sixRank,Fin.sum_univ_succ]
    rw [Fin.sum_univ_succAbove _ j] at hu
    unfold sixBoundary
    split <;> rename_i h <;> simp only [sixRank,h,if_true,if_false] at * <;> linarith
  have hm : sixBoundary j ∈ inst.R_lin_single 10 := by simpa [show (5:ℝ)*2 = 10 by norm_num,ht] using hs
  refine ⟨?_,hm,attained (L := 10) ?_ hle (by decide)⟩
  · intro R hR
    have hh := hb R hR
    have ht' : ∑ i, (sixProfile j i : ℝ)*(1-R i) =
        ∑ i ∈ Finset.univ.erase j, (1-R i) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      simp only [sixProfile,if_true,Nat.cast_zero,zero_mul,add_zero]
      exact Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
    rw [ht',Finset.sum_sub_distrib] at hh
    simp at hh
    simp
    linarith
  · obtain ⟨r,h,hr⟩ := hm
    refine ⟨r,h,fun i => (hr i).trans ?_⟩
    unfold sixBoundary;split <;> norm_num

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ConicModel

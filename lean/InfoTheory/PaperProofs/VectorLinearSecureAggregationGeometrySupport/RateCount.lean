import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Multiplicity

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.TwoGraphs
open VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {K : ℕ}

/-- Distinct attained sum minima on one uniform matroid pair. -/
theorem sum_count_rates (hK : 8 ≤ K) (hF : K^2 ≤ Fintype.card F) :
    ∃ z : Fin ((K-1)/3+1) ↪ ℝ, ∀ i,
      ∃ inst : VLSAInstance F (K-3) 1 K, common inst ∧ IsLeast (sumSet inst) (z i) := by
  let a (i : Fin ((K-1)/3)) := (K:ℝ)-((K-i.val:ℕ):ℝ)/2
  have ha : Function.Injective a := by
    intro i j he
    have h : ((K-i.val:ℕ):ℝ) = ((K-j.val:ℕ):ℝ) := by unfold a at he;linarith
    have hm : K-i.val = K-j.val := by exact_mod_cast h
    omega
  have hn : (K:ℝ)-2 ∉ Set.range a := by
    rintro ⟨i,hi⟩
    have hh : (5:ℝ) ≤ ((K-i.val:ℕ):ℝ) := by exact_mod_cast (show 5 ≤ K-i.val by omega)
    unfold a at hi;linarith
  refine ⟨⟨Fin.cons ((K:ℝ)-2) a,Fin.cons_injective_iff.mpr ⟨hn,ha⟩⟩,fun i => ?_⟩
  induction i using Fin.cases
  · obtain ⟨inst,hu,h,_⟩ := all_inside hK hF
    exact ⟨inst,hu,h⟩
  · rename_i i
    obtain ⟨inst,hu,h,_⟩ := totals hK hF (K-i.val) i.val (by omega) (by omega)
    exact ⟨inst,hu,h⟩

lemma rise {a b : ℝ} (ha : 0 < a) (hab : a < b) : 1-2/a < 1-2/b :=
  sub_lt_sub_left (div_lt_div_of_pos_left (by norm_num) ha hab) _

/-- The disjoint intervals at r = 5,8,11,... are separated from both
single-conic endpoints. -/
theorem symmetric_count_rates (hK : 15 ≤ K) (hF : K^2 ≤ Fintype.card F) :
    ∃ z : Fin ((K-15)/9+3) ↪ ℝ, ∀ i,
      ∃ inst : VLSAInstance F (K-3) 1 K, common inst ∧ inst.R_Z_lin_star = z i := by
  let r (i : Fin ((K-15)/9+1)) := 5+3*i.val
  have he (i : Fin ((K-15)/9+1)) := interval (by omega : 8 ≤ K) hF (K-r i) (r i)
    (by unfold r;omega) (by unfold r;omega) (by unfold r;omega)
  choose A hu hl hh using he
  let a (i : Fin ((K-15)/9+1)) := (A i).R_Z_lin_star
  have ha : StrictMono a := by
    intro i j hij
    have hr : (r i:ℝ)+4 < r j+2 := by
      exact_mod_cast (show r i+4 < r j+2 by unfold r;omega)
    exact lt_of_le_of_lt (hh i) ((rise (by positivity) hr).trans_le (hl j))
  have hv : (1:ℝ)/2 ∉ Set.range a := by
    rintro ⟨i,hi⟩
    have h : (4:ℝ) < r i+2 := by exact_mod_cast (show 4 < r i+2 by unfold r;omega)
    have hh := (rise (by norm_num) h).trans_le (hl i)
    unfold a at hi;linarith
  let b : Fin ((K-15)/9+2) → ℝ := Fin.cons (1/2) a
  have hb : Function.Injective b := Fin.cons_injective_iff.mpr ⟨hv,ha.injective⟩
  have hw : 1-2/(K:ℝ) ∉ Set.range b := by
    rintro ⟨i,hi⟩
    induction i using Fin.cases
    · have h : (4:ℝ) < K := by exact_mod_cast (show 4 < K by omega)
      have ht := rise (by norm_num) h
      change 1/2 = 1-2/(K:ℝ) at hi
      linarith
    · rename_i i
      have h : (r i:ℝ)+4 < K := by exact_mod_cast (show r i+4 < K by unfold r;omega)
      exact ((hh i).trans_lt (rise (by positivity) h)).ne hi
  refine ⟨⟨Fin.cons (1-2/(K:ℝ)) b,Fin.cons_injective_iff.mpr ⟨hw,hb⟩⟩,fun i => ?_⟩
  induction i using Fin.cases
  · obtain ⟨inst,hi,_,h⟩ := all_inside (by omega : 8 ≤ K) hF
    exact ⟨inst,hi,h⟩
  · rename_i i
    induction i using Fin.cases
    · exact all_outside (by omega : 8 ≤ K) hF
    · rename_i i; exact ⟨A i,hu i,rfl⟩

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.TwoGraphs

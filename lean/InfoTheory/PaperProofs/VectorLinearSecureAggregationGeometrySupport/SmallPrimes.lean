import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.SumRegion

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Harmonic
open VLSAInstance ThreeUsers
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
noncomputable section

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance : Fact (Nat.Prime 131) := ⟨by decide⟩
local instance : Fact (Nat.Prime 139) := ⟨by decide⟩

theorem nineteen :
    (instK3 (16 : ZMod 19) (by decide) (by decide)).R_ind ≠
      (instK3 (2 : ZMod 19) (by decide) (by decide)).R_ind := by
  let s := euclidSection (p := 19) 4 (by decide) (by decide)
  intro h
  have hm : s.coordEntropyVec ∈ (instK3 (16 : ZMod 19) (by decide) (by decide)).R_ind :=
    member s
  rw [h] at hm
  have hb := ((rates (p := 19) (by decide)).1 _ hm).1
  have ht : 4*s.coordEntropyVec 0 + 3*s.coordEntropyVec 1 + 4*s.coordEntropyVec 2 <
      (5.9590:ℝ) := thm_sumdiff_c_p19
  linarith

theorem one_thirty_one (σ : Equiv.Perm (Fin 3)) :
    ∃ R ∈ (instK3 (121 : ZMod 131) (by decide) (by decide)).R_ind,
      R ∘ σ ∉ (instK3 (2 : ZMod 131) (by decide) (by decide)).R_ind := by
  let s := euclidSection (p := 131) 11 (by decide) (by decide)
  refine ⟨s.coordEntropyVec,member s,fun h => ?_⟩
  have hb := ((rates (p := 131) (by decide)).1 _ h).2
  have ht : s.coordEntropyVec 0 + s.coordEntropyVec 1 + s.coordEntropyVec 2 <
      (1.5992:ℝ) := thm_sumdiff_c_p131
  have he := Equiv.sum_comp σ s.coordEntropyVec
  rw [Fin.sum_univ_three,Fin.sum_univ_three] at he
  simp only [Function.comp_apply] at hb
  linarith

theorem one_thirty_nine :
    (instK3 (128 : ZMod 139) (by decide) (by decide)).R_Z_star < 0.5446 ∧
    6/11 ≤ (instK3 (2 : ZMod 139) (by decide) (by decide)).R_Z_star := by
  let s := euclidSection (p := 139) 12 (by decide) (by decide)
  obtain ⟨t,ht,ht',hh⟩ := thm_sumdiff_c_p139
  let R (i : Fin 3) := (1-t)*s.coordEntropyVec i+t*vertex 1 i
  refine ⟨symmetric_lt (R := R) ?_ ?_,(rates (by decide)).2⟩
  · have hv := R_lin_sub_R_ind _ (P_bin_sub_R_lin _ (pair (128:ZMod 139)
      (by decide) (by decide) 1))
    exact time_share _ _ _ hv (member s) t ht ht' (fun i => le_of_eq (add_comm _ _))
  · intro i
    have hi : vertex 1 i = if i=1 then (0:ℝ) else 1 := by by_cases h : i=1 <;> simp [vertex,indicatorVec,h]
    unfold R; rw [hi]; exact hh i
end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Harmonic

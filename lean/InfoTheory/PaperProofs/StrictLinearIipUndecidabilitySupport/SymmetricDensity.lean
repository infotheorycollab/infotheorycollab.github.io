import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.DiscreteProfiles

/-! Simultaneous Chan–Yeung approximation by symmetric groups. No group
density theorem is assumed. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace Cutoff
open Filter Topology Finset InfoTheory.Bridge

private def rays (n : ℕ) : Set (Vector n) :=
  {v | ∃ d k, ∃ hd : 0 < d, 0 < k ∧ ∃ x : Fin d → Fin n → Fin k,
    ∃ c : ℝ, 0 < c ∧ v = c • symVector hd x}

private theorem entropic_mem_rays {a : ℕ} {h : Vector (a+1)} (he : IsEntropicVector (a+1) h) :
    h ∈ closure (rays (a+1)) := by
  obtain ⟨k,P,hP⟩ := he
  obtain ⟨d,hd,x,ht,hx⟩ := empirical_limit P
  have hk : 0 < k := (x 0 ⟨0,hd 0⟩ 0).val.zero_le.trans_lt (x 0 ⟨0,hd 0⟩ 0).isLt
  let c (i : ℕ) := ((d i : ℝ) * Real.log 2)⁻¹
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc (i) : 0 < c i := inv_pos.mpr (mul_pos (Nat.cast_pos.mpr (hd i)) hl)
  have hv : Tendsto (fun i => c i • symVector (hd i) (x i)) atTop (𝓝 h) := by
    apply tendsto_pi_nhds.mpr
    intro S
    let f (u : Fin (a+1) → Fin k) (j : S) := u j.val
    have hm : Tendsto (fun i => shannonEntropy (empiricalType (hd i) (project (x i) S)))
        atTop (𝓝 (h S)) := by
      rw [hP S]
      have hp (i) : empiricalType (hd i) (project (x i) S) =
          (empiricalType (hd i) (x i)).map f := empirical_project _ _ f
      simp only [hp]
      exact mapped_limit hx f
    have hh := (type_limit hd ht _ hm).div_const (Real.log 2)
    rw [mul_div_cancel_right₀ _ hl.ne'] at hh
    refine hh.congr' (Eventually.of_forall fun i => ?_)
    simp only [c,Pi.smul_apply,smul_eq_mul,symVector]
    ring
  exact mem_closure_of_tendsto hv (Eventually.of_forall fun i =>
    ⟨d i,k,hd i,hk,x i,c i,hc i,rfl⟩)

theorem symmetric_density (a : ℕ) (v : Vector (a+1)) (hv : v ∈ slice (a+1)) (ε : ℝ)
    (hε : 0 < ε) : ∃ N, ∃ w ∈ symLevels a N, dist v w < ε := by
  have hm : v ∈ closure (rays (a+1)) :=
    closure_minimal (fun _ h => entropic_mem_rays h) isClosed_closure
      (almostEntropic_iff_mem_closure.mp hv.1)
  have hc : ContinuousAt (normProfile (n := a+1)) v := by
    unfold normProfile
    apply continuousAt_pi.mpr
    intro S
    exact (continuous_apply S).continuousAt.div (continuous_apply univ).continuousAt
      (by rw [hv.2]; exact one_ne_zero)
  obtain ⟨δ,hδ,hc'⟩ := Metric.continuousAt_iff.mp hc ε hε
  obtain ⟨u,hu,hdist⟩ := Metric.mem_closure_iff.mp hm (min 1 δ) (by positivity)
  have h1 := (dist_le_pi_dist v u univ).trans_lt (lt_min_iff.mp hdist).1
  rw [Real.dist_eq,hv.2,abs_lt] at h1
  have hp : 0 < u univ := by linarith only [h1.2]
  have hd' := hc' (show dist u v < δ from by rw [dist_comm]; exact (lt_min_iff.mp hdist).2)
  have hnv : normProfile v = v := by ext S; simp [normProfile,hv.2]
  rw [hnv,dist_comm] at hd'
  obtain ⟨d,k,hd,hk,x,c,hc,rfl⟩ := hu
  rw [normProfile_smul hc] at hd'
  exact ⟨max d k,_,⟨d,k,hd,le_max_left _ _,hk,le_max_right _ _,x,
    (mul_pos_iff_of_pos_left hc).mp hp,rfl⟩,hd'⟩

theorem group_density (a : ℕ) (v : Vector (a+1)) (hv : v ∈ slice (a+1)) (ε : ℝ)
    (hε : 0 < ε) : ∃ N, ∃ w ∈ groupLevels a N, dist v w < ε := by
  obtain ⟨N,w,hw,h⟩ := symmetric_density a v hv ε hε
  exact ⟨_,w,sym_subset_group _ _ hw,h⟩

theorem law_density (a : ℕ) (v : Vector (a+1)) (hv : v ∈ slice (a+1)) (ε : ℝ)
    (hε : 0 < ε) : ∃ N, ∃ w ∈ lawLevels a N, dist v w < ε := by
  obtain ⟨N,w,hw,h⟩ := group_density a v hv ε hε
  exact ⟨N,w,group_subset_law _ _ hw,h⟩

end Cutoff

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.symmetric_density,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.group_density,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.law_density] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"

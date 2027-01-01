import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.KChoice
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryBenchmarks

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.KChoice
open VLSAInstance InfoTheory.Bridge
open scoped Matrix BigOperators
set_option maxHeartbeats 1800000
noncomputable section
variable {N M K : ℕ}

theorem operational (I : VLSAInstance (ZMod 2) M N K) (hn : 0 < N) (hk : 0 < K)
    {a b : ℝ} (h : ∃ s : DetSection I 1,∀ i,s.coordEntropyVec i = a)
    (hb : ∀ r : ℝ,(fun _ => r) ∈ I.P_bin → b ≤ r) :
    (fun _ => a) ∈ I.R_ind_fix ∧ 0 < I.R_Z_star ∧ I.R_Z_star ≤ a ∧ b ≤ I.R_Z_bin_star := by
  obtain ⟨s,hs⟩ := h
  have ha : (fun _ => a) ∈ I.R_ind := by
    rw [prop_foundations_a_ind]
    exact ⟨_,subset_closure (show s.coordEntropyVec ∈ I.H_set from ⟨1,s,rfl⟩),fun i => (hs i).le⟩
  have hr : (N:ℝ)/K ≤ I.R_Z_star := by
    refine le_csInf (s:={r : ℝ | (fun _ => r) ∈ I.R_ind}) ⟨a,ha⟩ ?_
    intro r h
    have he := (prop_foundations_b I h).2 Finset.univ
    have hz : I.rho ∅ = 0 := by
      have hu := Matrix.rank_le_card_width (I.subFG ∅)
      simp at hu
      simp [rho,hu]
    rw [Finset.compl_univ,hz,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
    rw [div_le_iff₀ (by positivity)]
    push_cast at he;linarith
  have hp : (fun _ => (1:ℝ)) ∈ I.P_bin :=
    ⟨indicatorVec Finset.univ,subset_convexHull ℝ _ ⟨_,rho_univ_eq_N I,rfl⟩,
      fun i => by simp [indicatorVec]⟩
  exact ⟨(prop_foundations_a_fix I).1.symm ▸ ha, lt_of_lt_of_le (by positivity) hr,
    csInf_le ⟨0,fun _ h => (prop_foundations_b I h).1 ⟨0,hk⟩⟩ ha,le_csInf (s:={r : ℝ | (fun _ => r) ∈ I.P_bin}) ⟨1,hp⟩ hb⟩

theorem ratio (h : 16 ≤ N) :
    let k := count N
    let K := Nat.choose (ksetM N) k
    ∃ I : VLSAInstance (ZMod 2) (K - ksetM N) N K,
      (fun _ => binaryEntropy ((k:ℝ)/((2^N:ℕ):ℝ))) ∈ I.R_ind_fix ∧
      1-3/(N:ℝ) ≤ I.R_Z_bin_star ∧
      I.R_Z_star ≤ 6*(Real.log (N:ℝ))^2/((N:ℝ)*Real.log 2) ∧
      ((N:ℝ)*Real.log 2)/(12*(Real.log (N:ℝ))^2) ≤ I.R_Z_bin_star / I.R_Z_star := by
  intro k K
  obtain ⟨ho,hk,hm,hlo,hhi,hl,hu⟩ := bounds h
  obtain ⟨I,_,_,_,_,hs,hb⟩ := kset_VLSAInstance_exists (by omega : 7 ≤ N) ho hk hm
  obtain ⟨hf,hp,ha,hb⟩ := operational I (by omega) (Nat.choose_pos (by omega)) hs hb
  obtain ⟨hc,hd⟩ := thm_binary_kset_asymptotic (by omega : 7 ≤ N) hlo hhi hl hu
  have hn : (16:ℝ) ≤ N := by exact_mod_cast h
  have hz : (0:ℝ) < N := by linarith
  have hx := hc.trans hb
  have hy := ha.trans hd
  refine ⟨I,hf,hx,hy,?_⟩
  have hn' : (1:ℝ)/2 ≤ I.R_Z_bin_star :=
    le_trans (by rw [le_sub_comm,div_le_iff₀ hz];linarith) hx
  have hlog : 0 < Real.log (N:ℝ) := Real.log_pos (by linarith)
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hp]
  refine le_trans ?_ hn'
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at hy
  linarith
end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.KChoice

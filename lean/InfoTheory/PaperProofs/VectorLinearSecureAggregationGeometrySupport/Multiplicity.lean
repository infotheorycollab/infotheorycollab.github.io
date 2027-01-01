import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.GraphRates

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.TwoGraphs
open ConicModel UniformInstance ArcBounds MovingLines MvPolynomial VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {K : ℕ}

lemma all_inside (hK : 8 ≤ K) (hF : K^2 ≤ Fintype.card F) :
    ∃ inst : VLSAInstance F (K-3) 1 K, common inst ∧
      IsLeast (sumSet inst) ((K:ℝ)-2) ∧ inst.R_Z_lin_star = 1-2/K := by
  obtain ⟨inst,H,m,n,hu,h1,hs,hr,_,hc⟩ := construct hK hF 0 K (zero_add _)
  have he : n = fun _ => 1 := by
    ext i
    have hh := h1 i
    have hl := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  rw [he] at hc
  have hv := valid (inst := inst) (d := 2) (by omega) hu.2
  obtain ⟨_,_,hh⟩ := conic_inside H hc inside_base (by omega) hv
  have hb := through_base H hc inside_base
  have hp : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hm : (fun _ => 1-2/(K:ℝ)) ∈ inst.R_lin := by
    apply P_bin_sub_R_lin inst (uniformRegion_sub_bin inst (by omega : 2 < K) hv ?_)
    constructor
    · intro i
      exact sub_nonneg.mpr ((div_le_one hp).mpr (by exact_mod_cast (show 2 ≤ K by omega)))
    · simp only [sub_sub_cancel,max_eq_right (by positivity : 0 ≤ (2:ℝ)/K),Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      exact (mul_div_cancel₀ _ hp.ne').le
  refine ⟨inst,hu,⟨⟨_,hm,?_⟩,?_⟩,hh⟩
  · simp;field_simp
  · rintro _ ⟨R,hR,rfl⟩
    have h := hb R hR
    simp [Finset.sum_sub_distrib] at h
    linarith

lemma all_outside (hK : 8 ≤ K) (hF : K^2 ≤ Fintype.card F) :
    ∃ inst : VLSAInstance F (K-3) 1 K, common inst ∧ inst.R_Z_lin_star = 1/2 := by
  obtain ⟨inst,H,m,n,hu,h1,hs,hr,hc,_⟩ := construct hK hF K 0 (add_zero _)
  have he : m = fun _ => 1 := by
    ext i
    have hh := h1 i
    have hl := Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hd := direct H h1 hc
  rw [he] at hc hd
  have hm : half K ∈ inst.R_lin_single 2 := by
    convert hd using 1;ext i;norm_num [discounted,half]
  have hv := valid (inst := inst) (d := 2) (by omega) hu.2
  exact ⟨inst,hu,(conic_outside H hc outside_base (by omega) hv hm).2.2.2⟩

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.TwoGraphs

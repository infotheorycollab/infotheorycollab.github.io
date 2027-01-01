import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ThreeUsers

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ThreeUsers
open VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {M N K : ℕ}

def EqualRegions (I : VLSAInstance F M N K) :=
  I.R_ind = I.R_lin ∧ I.R_lin = I.P_bin ∧ I.P_bin = I.P_cut

theorem no_slack (I : VLSAInstance F M N K) (hd : K ≤ M + N) : EqualRegions I := by
  have hz : I.codim = 0 := by unfold codim;omega
  have he := exists_adaptedBasis I
  rw [hz] at he
  obtain ⟨B,_⟩ := he
  obtain ⟨ha,hb,hc⟩ := thm_collapse_d0 I B
  refine ⟨ha,hb,Set.Subset.antisymm (by rw [← hb,← ha];exact prop_foundations_b I) ?_⟩
  rw [hc]
  intro R hR
  refine ⟨hR.1,fun k hk => ?_⟩
  have hle : I.rho {k}ᶜ ≤ N := by
    rw [rho_eq_finrank_range_G_kerF]
    exact (Submodule.finrank_le _).trans_eq (by simp)
  have hlt : I.rho {k}ᶜ < N := by
    refine lt_of_le_of_ne hle (fun h => ?_)
    have hmem := indicatorVec_mem_R_lin I _ h
    rw [hb,hc] at hmem
    have hh := hmem.2 k hk; norm_num [indicatorVec] at hh
  have h : (I.rho {k}ᶜ : ℝ) + 1 ≤ N := by exact_mod_cast hlt
  have hu := hR.2 {k}
  rw [Finset.sum_singleton] at hu;linarith

lemma empty_secret (I : VLSAInstance F M 0 K) : EqualRegions I := by
  have h : I.P_cut ⊆ I.P_bin := by
    intro R hR
    refine ⟨_,subset_convexHull ℝ _ ⟨∅,?_,rfl⟩,fun k => by simpa [indicatorVec] using hR.1 k⟩
    rw [rho_eq_finrank_range_G_kerF]
    exact Nat.eq_zero_of_le_zero ((Submodule.finrank_le _).trans_eq (by simp))
  have hc := prop_foundations_b I
  have hl := R_lin_sub_R_ind I
  have hb := P_bin_sub_R_lin I
  exact ⟨Set.Subset.antisymm ((hc.trans h).trans hb) hl,
    Set.Subset.antisymm ((hl.trans hc).trans h) hb,Set.Subset.antisymm ((hb.trans hl).trans hc) h⟩

def ratio (I : VLSAInstance F 1 1 K) (i : Fin K) : F := I.G 0 i / I.F 0 i

lemma column_ne (I : VLSAInstance F 1 1 K) (i : Fin K) : I.F 0 i ≠ 0 := by
  obtain ⟨j,hj⟩ := I.col_ne_zero i
  rwa [Subsingleton.elim j 0] at hj

lemma flat_zero (I : VLSAInstance F 1 1 K) (A : Finset (Fin K)) (a : F)
    (ha : ∀ i ∈ A, ratio I i = a) : I.rho A = 0 := by
  have hl := rho_le_N I A
  by_contra hn
  obtain ⟨c,hf,hg,hs⟩ := exists_codeword_supp_subset_of_rho_eq_one I A (by omega)
  have he : I.G.mulVec c 0 = a * I.F.mulVec c 0 := by
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : c i = 0
    · simp [h]
    rw [(div_eq_iff (column_ne I i)).mp (ha i (hs i h)),mul_assoc]
  rw [hf,hg,Pi.zero_apply,mul_zero] at he
  exact one_ne_zero he

theorem two_values (I : VLSAInstance F 1 1 K) (a b : F)
    (h : ∀ i, ratio I i = a ∨ ratio I i = b) : EqualRegions I := by
  let A := Finset.univ.filter fun i => ratio I i = a
  have ha := flat_zero I A a (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hb := flat_zero I Aᶜ b (fun i hi => (h i).resolve_left fun hi' =>
    Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi'⟩))
  obtain ⟨hl,he⟩ := thm_collapse_a_i I (by decide)
  have hc : I.P_cut ⊆ I.P_bin := by
    rw [he]
    intro R hR
    refine ⟨hR,hR.1,?_⟩
    have h1 := hR.2 A
    have h2 := hR.2 Aᶜ
    rw [← Finset.sum_add_sum_compl A]
    norm_num [ha,hb] at h1 h2 ⊢
    linarith
  have hi := prop_foundations_b I
  have hi' := R_lin_sub_R_ind I
  exact ⟨Set.Subset.antisymm (by rw [hl];exact hi.trans hc) hi',hl,
    Set.Subset.antisymm (by rw [← hl];exact hi'.trans hi) hc⟩

lemma duplicate (I : VLSAInstance F 1 1 3) (h : ¬Function.Injective (ratio I)) : EqualRegions I := by
  by_cases h01 : ratio I 0 = ratio I 1
  · apply two_values I (ratio I 1) (ratio I 2);intro i;fin_cases i <;>simp [h01]
  by_cases h02 : ratio I 0 = ratio I 2
  · apply two_values I (ratio I 1) (ratio I 2);intro i;fin_cases i <;>simp [h02]
  by_cases h12 : ratio I 1 = ratio I 2
  · apply two_values I (ratio I 0) (ratio I 2);intro i;fin_cases i <;>simp [h12]
  exfalso;apply h;intro i j;fin_cases i <;> fin_cases j <;>
    simp [h01,h02,h12,Ne.symm h01,Ne.symm h02,Ne.symm h12]

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ThreeUsers

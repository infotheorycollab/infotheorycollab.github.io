import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.SmallCuts

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ThreeUsers
open VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {K L : ℕ}
    {I J : VLSAInstance F 1 1 K}

/-- A change of variables in the section outputs, preserving the input. -/
structure Scaling (I J : VLSAInstance F 1 1 K) where
  c : Fin K → F
  a : F
  b : F
  unit : ∀ i, c i ≠ 0
  nz : a ≠ 0
  f : ∀ i, J.F 0 i * c i = a * I.F 0 i
  g : ∀ i, J.G 0 i * c i = I.G 0 i + b * I.F 0 i

namespace Scaling
variable (e : Scaling I J)

def inv : Scaling J I where
  c i := (e.c i)⁻¹
  a := e.a⁻¹
  b := -e.b / e.a
  unit i := inv_ne_zero (e.unit i)
  nz := inv_ne_zero e.nz
  f i := by field_simp [e.unit,e.nz];linear_combination -e.f i
  g i := by field_simp [e.unit,e.nz];linear_combination -e.a * e.g i + e.b * e.f i

lemma vector (v : Fin K → F) (h : I.F.mulVec v = 0) :
    J.F.mulVec (fun i => e.c i * v i) = 0 ∧
    J.G.mulVec (fun i => e.c i * v i) = I.G.mulVec v := by
  constructor <;> ext j <;> rw [Subsingleton.elim j 0]
  · simp only [Matrix.mulVec,dotProduct,← mul_assoc,e.f]
    simp only [mul_assoc,← Finset.mul_sum]
    exact congrArg (e.a * ·) (congrFun h 0) |>.trans (mul_zero _)
  · simp only [Matrix.mulVec,dotProduct,← mul_assoc,e.g,add_mul]
    simp only [Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
    rw [show ∑ i, I.F 0 i * v i = 0 from congrFun h 0,mul_zero,add_zero]

def send (s : DetSection I L) : DetSection J L where
  hL := s.hL
  toFun u := Matrix.of fun i j => e.c i * s.toFun u i j
  ker_F u := by
    ext i j
    exact congrFun (e.vector (fun k => s.toFun u k j) (funext fun k =>
      congrFun (congrFun (s.ker_F u) k) j)).1 i
  sec_G u := by
    ext i j
    exact (congrFun (e.vector (fun k => s.toFun u k j) (funext fun k =>
      congrFun (congrFun (s.ker_F u) k) j)).2 i).trans (congrFun (congrFun (s.sec_G u) i) j)

lemma entropy (s : DetSection I L) : (e.send s).coordEntropyVec = s.coordEntropyVec := by
  ext i
  unfold DetSection.coordEntropyVec Hq
  congr 2
  apply le_antisymm
  · exact H2_map_le _ (fun u => s.toFun u i) (fun v j => e.c i * v j)
  · have he : (fun u => s.toFun u i) =
        (fun (v : Fin L → F) j => (e.c i)⁻¹ * v j) ∘ (fun u => (e.send s).toFun u i) := by
      ext u j; simp [send,← mul_assoc,e.unit]
    rw [he]; exact H2_map_le _ _ _

include e in
lemma subset_ind : I.R_ind ⊆ J.R_ind := by
  rw [prop_foundations_a_ind,prop_foundations_a_ind]
  have hh : I.H_set ⊆ J.H_set := by
    rintro _ ⟨ℓ,s,rfl⟩
    exact ⟨ℓ,e.send s,e.entropy s⟩
  rintro _ ⟨r,hr,h⟩
  exact ⟨r,closure_mono hh hr,h⟩

include e in
lemma subset_cut : I.P_cut ⊆ J.P_cut := by
  have hr (A : Finset (Fin K)) : I.rho A ≤ J.rho A := by
    have hle := rho_le_N I A
    by_cases he : I.rho A = 0
    · omega
    obtain ⟨v,hf,hg,hs⟩ := exists_codeword_supp_subset_of_rho_eq_one I A (by omega)
    have hh : J.rho A = 1 := by
      refine rho_eq_N_of_supported_right_inv J A (Matrix.of fun i _ => e.c i * v i) ?_ ?_ ?_
      · ext i j; exact congrFun (e.vector v hf).1 i
      · ext i j;fin_cases i;fin_cases j
        exact ((congrFun (e.vector v hf).2 0).trans hg).trans (by simp)
      · intro i hi j; simp [show v i = 0 from Classical.byContradiction fun h => hi (hs i h)]
    omega
  intro R hR
  exact ⟨hR.1, fun A => (sub_le_sub_left (Nat.cast_le.mpr (hr Aᶜ)) _).trans (hR.2 A)⟩

include e in
lemma regions : I.R_ind = J.R_ind ∧ I.P_cut = J.P_cut ∧ I.R_lin = J.R_lin ∧ I.P_bin = J.P_bin := by
  have hc := Set.Subset.antisymm e.subset_cut e.inv.subset_cut
  have hi := thm_collapse_a_i I (by decide)
  have hj := thm_collapse_a_i J (by decide)
  have hb : I.P_bin = J.P_bin := by rw [hi.2,hj.2,hc]
  exact ⟨Set.Subset.antisymm e.subset_ind e.inv.subset_ind,hc,by rw [hi.1,hj.1,hb],hb⟩

end Scaling
end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ThreeUsers

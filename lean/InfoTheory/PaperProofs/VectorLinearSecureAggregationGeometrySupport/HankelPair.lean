import Mathlib.Logic.Equiv.Fin.Rotate
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.MiddleCoefficient
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.UniformInstance

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.UniformInstance
open VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] {d K p r : ℕ}

def permuted (t : Fin K → F) (e : Equiv.Perm (Fin (d+1))) :
    Matrix (Fin K) (Fin (d+1)) F := Matrix.of fun i j => t i ^ (e j).val

lemma permuted_spark (t : Fin K → F) (ht : Function.Injective t)
    (e : Equiv.Perm (Fin (d+1))) : FullSpark (permuted t e) := by
  intro u v h
  have he : (v ∘ e.symm) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (ht.comp u.injective)
    intro i
    rw [← Equiv.sum_comp e]
    simpa [permuted,Matrix.mulVec,dotProduct] using h i
  ext j
  simpa using congrFun he (e j)

lemma missing_spark (t : Fin K → F) (ht : Function.Injective t)
    (e : Equiv.Perm (Fin (d+1)))
    (h : ∀ u : Fin d ↪ Fin K, (rootForm (t ∘ u)).coeff (e 0).val ≠ 0) :
    FullSpark ((permuted t e).submatrix id Fin.succ) := by
  intro u v hv
  let w : Fin (d+1) → F := Fin.cons 0 v
  have he : (w ∘ e.symm) = 0 := by
    apply missing (t ∘ u) (ht.comp u.injective) _ _ (e 0) (h u) (by simp [w])
    intro i
    rw [← Equiv.sum_comp e,Fin.sum_univ_succ]
    simpa [w,permuted,Matrix.mulVec,dotProduct] using hv i
  ext j
  simpa [w] using congrFun he (e j.succ)

variable [Fintype F] [DecidableEq F]

lemma inside (t : Fin K → F) (ht : Function.Injective t) (hn : ∀ i, t i ≠ 0)
    (hk : d+2 ≤ K) :
    ∃ inst : VLSAInstance F (K-(d+1)) 1 K, ∃ H : AdaptedBasis inst d,
      (∀ i, H.H1 i 0 = 1) ∧ (∀ i j, H.H2 i j = t i ^ (d-j.val)) ∧
      Uniform inst.F (K-(d+1)) ∧ Uniform (stackMatrix inst.F inst.G) (K-d) ∧
      inst.R_Z_lin_star = 1 - (d:ℝ)/K := by
  let v (i : Fin K) := (t i)⁻¹
  let c (i : Fin K) := t i ^ d
  have hv : Function.Injective v := fun _ _ h => ht (inv_injective h)
  have hc (i : Fin K) : c i ≠ 0 := pow_ne_zero d (hn i)
  let U := Matrix.of fun (i : Fin K) (j : Fin (d+1)) =>
    c i * (Fin.cons (v i ^ d) (fun j : Fin d => v i ^ j.val) : Fin (d+1) → F) j
  have hU : FullSpark U := by
    let e : Equiv.Perm (Fin (d+1)) := finRotate (d+1) |>.symm
    have he : ∀ i j, U i j = c i * permuted v e i j := by
      intro i j; refine Fin.cases ?_ (fun k => ?_) j
      · have he0 : e 0 = Fin.last d := (Equiv.symm_apply_eq _).mpr finRotate_last.symm
        simp [U,permuted,he0]
      · have hek : e k.succ = k.castSucc :=
          (Equiv.symm_apply_eq _).mpr (finRotate_of_lt k.isLt).symm
        simp [U,permuted,hek]
    intro u w hw
    apply permuted_spark v hv e u
    intro i
    apply (mul_eq_zero.mp (show c (u i) * (permuted v e).mulVec w (u i) = 0 from ?_)).resolve_left
      (hc _)
    simpa only [Matrix.mulVec,dotProduct,he,mul_assoc,← Finset.mul_sum] using hw i
  have hV : FullSpark (U.submatrix id Fin.succ) := by
    intro u w hw
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (hv.comp u.injective)
    intro i
    have h := hw i
    simp only [Matrix.mulVec,dotProduct,Matrix.submatrix_apply,U,Matrix.of_apply,
      Fin.cons_succ,id_eq,mul_assoc,← Finset.mul_sum] at h
    exact (mul_eq_zero.mp h).resolve_left (hc _)
  obtain ⟨inst,H,h1,h2,hF,hG⟩ := realize U hk hU hV
  have hu (i : Fin K) : H.H1 i 0 = c i * v i ^ d := by simp [h1,U]
  have hw (i : Fin K) (j : Fin d) : H.H2 i j = c i * v i ^ j.val := by simp [h2,U]
  refine ⟨inst,H,fun i => ?_,fun i j => ?_,hF,hG,?_⟩
  · rw [hu];simp [c,v,hn]
  · rw [hw]; simp [c,v,← pow_sub₀ _ (hn i) j.isLt.le]
  · exact (thm_rnc inst H (by omega) v c hv hc hu hw).2.2

lemma middle (t : Fin K → F) (ht : Function.Injective t)
    (hk : d+2 ≤ K) (hr : 2 ≤ r) (hd : d = 2*r-2)
    (hc : ∀ u : Fin d ↪ Fin K, (rootForm (t ∘ u)).coeff (r-1) ≠ 0) :
    ∃ inst : VLSAInstance F (K-(d+1)) 1 K, ∃ H : AdaptedBasis inst d,
      (∀ i, H.H1 i 0 = t i ^ (r-1)) ∧
      (∀ i j, H.H2 i j = t i ^ ((⟨r-1,by omega⟩ : Fin (d+1)).succAbove j).val) ∧
      Uniform inst.F (K-(d+1)) ∧ Uniform (stackMatrix inst.F inst.G) (K-d) ∧
      (fun _ => 1/(r:ℝ)) ∈ inst.R_lin_single r ∧ inst.R_Z_lin_star ≤ 1/(r:ℝ) := by
  let s : Fin (d+1) := ⟨r-1,by omega⟩
  let e := (finSuccEquiv d).trans (finSuccEquiv' s).symm
  have he : e 0 = s := by simp [e]
  have hc' : ∀ u : Fin d ↪ Fin K, (rootForm (t ∘ u)).coeff (e 0).val ≠ 0 := by rw [he];exact hc
  obtain ⟨inst,H,h1,h2,hF,hG⟩ := realize _ hk (permuted_spark t ht e) (missing_spark t ht e hc')
  have hv (j : Fin (d+1)) : inst.F.mulVec (fun i => t i ^ (e j).val) = 0 ∧
      inst.G.mulVec (fun i => t i ^ (e j).val) 0 = if j = 0 then 1 else 0 := by
    refine Fin.cases ?_ (fun k => ?_) j
    · have hf := H.FH1; have hg := H.GH1
      rw [h1] at hf hg
      exact ⟨funext fun i => congrFun (congrFun hf i) 0,
        (congrFun (congrFun hg 0) 0).trans (by simp)⟩
    · have hf := H.FH2; have hg := H.GH2
      rw [h2] at hf hg
      exact ⟨funext fun i => congrFun (congrFun hf i) k,
        (congrFun (congrFun hg 0) k).trans (by simp)⟩
  refine ⟨inst,H,fun i => by simp [h1,permuted,he,s],fun i j => by simp [h2,permuted,e,s],hF,hG,?_⟩
  apply thm_hankel_section inst hr (by omega) t
  · intro n hn
    simpa using (hv (e.symm ⟨n,by omega⟩)).1
  · intro n hn
    simpa [Equiv.symm_apply_eq,he,s,Fin.ext_iff] using (hv (e.symm ⟨n,by omega⟩)).2

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.UniformInstance

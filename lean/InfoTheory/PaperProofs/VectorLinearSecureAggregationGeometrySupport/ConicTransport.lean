import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ConicModel
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Balanced

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ConicModel
open MvPolynomial MovingLines ArcBounds VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] {K M D : ℕ}

def Separate (x : Fin K → Fin 3 → F) : Prop :=
  ∀ i j, i ≠ j → ∃ u v, x i u * x j v - x i v * x j u ≠ 0

lemma split {x : Fin K → Fin 3 → F} (hx : ∀ i, x i ≠ 0) (hs : Separate x) :
    Curve x (Q : Plane F) (fun i => mvPolyMult Q (x i)) 2 := by
  refine ⟨by decide,ne,hQ,fun _ => rfl,?_⟩
  intro P L _ hP hnd
  have hn : aeval (f (F := F)) P ≠ 0 := fun h => hnd (kernel hP h)
  refine projected_bezout x hx hs coprime hf Q ?_ hP hn
  intro i
  by_cases he : eval (x i) Q = 0
  · rw [order_one (hx i) he]
    exact line_factor he
  · have hz : mvPolyMult Q (x i) = 0 := by
      by_contra h
      exact he ((mvPolyMult_pos_iff ne).mp (Nat.pos_of_ne_zero h))
    rw [hz]
    exact ⟨1,one_ne_zero,by simpa using isHomogeneous_C (Fin 2) (1:F),fun _ _ => one_dvd _⟩

lemma homogeneous (T : Matrix (Fin 3) (Fin 3) F)
    {P : Plane F} (hP : P.IsHomogeneous D) : (linSubst T P).IsHomogeneous D := by
  have hh (i : Fin 3) :
      (∑ j, C (T i j) * (X j : Plane F)).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_X F j).C_mul (T i j)
  simpa [linSubst] using hP.aeval _ hh

lemma transport {T Tinv : Matrix (Fin 3) (Fin 3) F} (htt : T*Tinv = 1) (ht' : Tinv*T = 1)
    {x : Fin K → Fin 3 → F} {P : Plane F} {m : Fin K → ℕ}
    (h : Curve (fun i => T.mulVec (x i)) P m D) : Curve x (linSubst T P) m D := by
  have hin (A B : Matrix (Fin 3) (Fin 3) F) (hab : A*B = 1) (R : Plane F) (hr : R ≠ 0) :
      linSubst A R ≠ 0 := by
    intro hz; have he := congrArg (linSubst B) hz
    rw [linSubst_mul,hab,linSubst_one] at he
    exact hr (by simpa [linSubst] using he)
  refine ⟨h.pos, hin T Tinv htt P h.ne,homogeneous T h.hom,fun i =>
    (mvPolyMult_linSubst_eq htt ht' P (x i) h.ne).trans (h.profile i),?_⟩
  intro R L hr hL hnd
  have hn : ¬ P ∣ linSubst Tinv R := by
    rintro ⟨W,hw⟩
    have he := congrArg (linSubst T) hw
    rw [linSubst_mul,ht',linSubst_one] at he
    apply hnd; exact ⟨linSubst T W,he.trans (map_mul _ _ _)⟩
  have hb := h.bezout _ _ (hin Tinv T ht' R hr) (homogeneous Tinv hL) hn
  simpa only [mvPolyMult_linSubst_eq ht' htt R _ hr,Matrix.mulVec_mulVec,ht',Matrix.one_mulVec] using hb

lemma split_image {x : Fin K → Fin 3 → F} (hx : ∀ i, x i ≠ 0) (hs : Separate x)
    {T : Matrix (Fin 3) (Fin 3) F} (ht : T.det ≠ 0) (m : Fin K → ℕ)
    (hm : ∀ i, (m i = 1 ∧ eval (x i) (linSubst T Q) = 0) ∨
      (m i = 0 ∧ eval (x i) (linSubst T Q) ≠ 0)) :
    Curve x (linSubst T Q) m 2 := by
  have ht' := Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr ht)
  apply transport (Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr ht)) ht'
  let y (i : Fin K) := T.mulVec (x i)
  have hy (i : Fin K) : y i ≠ 0 := fun h => hx i
    (Matrix.eq_zero_of_mulVec_eq_zero ht h)
  have hy' : Separate y := by
    intro i j hij
    by_contra! hz
    obtain ⟨k,hk⟩ := Function.ne_iff.mp (hy j)
    obtain ⟨u,v,hu⟩ := hs i j hij
    have hv : y j k • y i = y i k • y j := by
      ext l
      simpa [smul_eq_mul,mul_comm] using sub_eq_zero.mp (hz l k)
    have he := congrArg (T⁻¹).mulVecLin hv
    simp only [map_smul,Matrix.mulVecLin_apply] at he
    have hm' (i : Fin K) : (T⁻¹).mulVec (y i) = x i := by
      unfold y; rw [Matrix.mulVec_mulVec,ht',Matrix.one_mulVec]
    rw [hm',hm'] at he
    have h1 := congrFun he u; have h2 := congrFun he v
    simp only [Pi.smul_apply,smul_eq_mul] at h1 h2
    apply mul_ne_zero hk hu
    change y j k * _ = 0
    linear_combination x j v * h1 - x j u * h2
  have heq : m = fun i => mvPolyMult Q (y i) := by
    ext i
    have h := hm i
    rw [eval_linSubst] at h
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact h₁.trans (order_one (hy i) h₂).symm
    · rw [h₁]; symm
      by_contra hne
      exact h₂ ((mvPolyMult_pos_iff ne).mp (Nat.pos_of_ne_zero hne))
  rw [heq]
  exact split hy hy'

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ConicModel

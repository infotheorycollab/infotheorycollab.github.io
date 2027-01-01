import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.UniformInstance

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry
open VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1600000
noncomputable section
variable {F X : Type} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup X] [Module F X]
    [FiniteDimensional F X] {M K : ℕ}

/-- A linear evaluation code with minimum distance at least two and a
nonzero functional admits a reduced instance of the predicted size. -/
theorem prescribed_instance (ev : X →ₗ[F] (Fin K → F)) (g : (Fin K → F) →ₗ[F] F)
    (h : Function.Injective ev) (hc : ∀ k, Pi.single k 1 ∉ LinearMap.range ev)
    (x : X) (hx : g (ev x) = 1) (hm : K - Module.finrank F X = M) :
    ∃ I : VLSAInstance F M 1 K,
      (∀ c, I.F.mulVec c = 0 ↔ ∃ v, c = ev v) ∧
      ∀ v, I.G.mulVec v 0 = g v := by
  let V := LinearMap.range ev
  have he : Module.finrank F ((Fin K → F) ⧸ V) = Module.finrank F (Fin M → F) := by
    have hh := V.finrank_quotient_add_finrank
    rw [Module.finrank_fin_fun,show Module.finrank F V = Module.finrank F X from
      LinearMap.finrank_range_of_inj h] at hh
    rw [Module.finrank_fin_fun];omega
  let e := LinearEquiv.ofFinrankEq _ _ he
  let f := e.toLinearMap.comp V.mkQ
  let a : (Fin K → F) →ₗ[F] (Fin 1 → F) := LinearMap.pi (fun _ => g)
  let A := LinearMap.toMatrix' f
  let B := LinearMap.toMatrix' a
  have hker (v : Fin K → F) : A.mulVec v = 0 ↔ ∃ y, v = ev y := by
    change A.mulVecLin v = 0 ↔ _
    have heq : A.mulVecLin = f := Matrix.toLin'_toMatrix' f
    rw [heq]
    simp [f,Submodule.Quotient.mk_eq_zero,V,LinearMap.mem_range]
    exact exists_congr fun _ => eq_comm
  have hB (y : Fin K → F) (i : Fin 1) : B.mulVec y i = g y := by
    change B.mulVecLin y i = _
    have heq : B.mulVecLin = a := Matrix.toLin'_toMatrix' a
    rw [heq]
    rfl
  have hcol (k : Fin K) : ∃ i, A i k ≠ 0 := by
    by_contra! h
    have ha : A.mulVec (Pi.single k 1) = 0 := by ext i; simp [Matrix.mulVec,dotProduct,Pi.single_apply,h]
    obtain ⟨y,hy⟩ := (hker _).mp ha
    exact hc k ⟨y,hy.symm⟩
  have surj : Function.Surjective A.mulVecLin := by
    rw [show A.mulVecLin = f from Matrix.toLin'_toMatrix' f]
    exact e.surjective.comp V.mkQ_surjective
  have hA : A.rank = M := by rw [Matrix.rank,LinearMap.range_eq_top.mpr surj];simp
  have hAB : (stackMatrix A B).rank = M+1 := by
    rw [Matrix.rank,LinearMap.range_eq_top.mpr (show Function.Surjective
      (stackMatrix A B).mulVecLin from ?_)]
    · simp
    intro v
    obtain ⟨u,hu⟩ := surj (fun i => v (Sum.inl i))
    let c := v (Sum.inr 0)-B.mulVec u 0
    have hz : A.mulVec (ev x) = 0 := (hker _).mpr ⟨_,rfl⟩
    refine ⟨u+c • ev x,?_⟩
    ext i
    rcases i with i|i
    · change A.mulVecLin (u+c • ev x) i = _
      rw [map_add,map_smul,hu,Matrix.mulVecLin_apply,hz,smul_zero,add_zero]
    · rw [Subsingleton.elim i 0]
      change B.mulVecLin (u+c • ev x) 0 = _
      rw [map_add,map_smul,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,
        Pi.add_apply,Pi.smul_apply,hB (ev x),hx,smul_eq_mul,mul_one]
      unfold c;ring
  exact ⟨⟨A,B,hcol,hA,hAB⟩,hker,fun y => hB y 0⟩

theorem code_instance (ev : X →ₗ[F] (Fin K → F)) (g : X →ₗ[F] F)
    (h : Function.Injective ev) (hc : ∀ k, Pi.single k 1 ∉ LinearMap.range ev)
    (x : X) (hx : g x = 1) (hm : K - Module.finrank F X = M) :
    ∃ I : VLSAInstance F M 1 K,
      (∀ c, I.F.mulVec c = 0 ↔ ∃ v, c = ev v) ∧
      ∀ v, I.G.mulVec (ev v) 0 = g v := by
  obtain ⟨j,hj⟩ := ev.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  have he (v) : (g.comp j) (ev v) = g v := by
    change g ((j.comp ev) v) = _
    rw [hj];rfl
  obtain ⟨I,hk,hG⟩ := prescribed_instance ev (g.comp j) h hc x ((he x).trans hx) hm
  exact ⟨I,hk,fun v => (hG _).trans (he v)⟩

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry

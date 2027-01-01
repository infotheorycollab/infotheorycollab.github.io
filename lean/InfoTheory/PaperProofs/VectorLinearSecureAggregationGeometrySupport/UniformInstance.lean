import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Hankel

/-! From a full-spark adapted array to a reduced VLSA instance. -/
namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.UniformInstance
open VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section

variable {F : Type} [Field F] {K d n M : ℕ} {α : Type} [Fintype α]

def FullSpark (U : Matrix (Fin K) (Fin n) F) : Prop :=
  ∀ e : Fin n ↪ Fin K, ∀ u : Fin n → F, (∀ i, U.mulVec u (e i) = 0) → u = 0

def Uniform (A : Matrix α (Fin K) F) (r : ℕ) : Prop :=
  ∀ I : Finset (Fin K), I.card ≤ r →
    (A.submatrix id (fun i : ↥I => i.val)).rank = I.card

lemma FullSpark.zero {U : Matrix (Fin K) (Fin n) F}
    (hu : FullSpark U) (x : Fin n → F) (I : Finset (Fin K)) (hI : n ≤ I.card)
    (hx : ∀ i ∈ I, U.mulVec x i = 0) : x = 0 := by
  obtain ⟨J,hj,hc⟩ := Finset.exists_subset_card_eq hI
  let e := J.equivFinOfCardEq hc
  let f : Fin n ↪ Fin K := ⟨fun i => (e.symm i).val,fun _ _ h => e.symm.injective (Subtype.ext h)⟩
  exact hu f x fun i => hx _ (hj (e.symm i).property)

lemma dual_uniform (A : Matrix α (Fin K) F) (U : Matrix (Fin K) (Fin n) F)
    (hu : FullSpark U) (h : ∀ x, A.mulVec x = 0 → ∃ y, x = U.mulVec y)
    (r : ℕ) (hr : r+n ≤ K) : Uniform A r := by
  classical
  intro I hi
  let e (i : ↥I) := i.val
  let B := A.submatrix id e
  have hi' : Function.Injective B.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    let v (i : Fin K) := if h : i ∈ I then x ⟨i,h⟩ else 0
    have he : A.mulVec v = B.mulVec x := by
      ext j
      symm
      apply Fintype.sum_of_injective e Subtype.val_injective
      · intro i hni
        have ht : i ∉ I := fun hh => hni ⟨⟨i,hh⟩,rfl⟩
        simp [v,ht]
      · intro i
        simp [B,e,v]
    obtain ⟨u,hu'⟩ := h v (he.trans hx)
    have hz : u = 0 := by
      apply hu.zero _ Iᶜ (by rw [Finset.card_compl,Fintype.card_fin];omega)
      intro i hne; rw [← hu']; simp [v,Finset.mem_compl.mp hne]
    rw [hz,Matrix.mulVec_zero] at hu'
    ext i
    simpa [v] using congrFun hu' i.val
  change B.rank = _
  rw [Matrix.rank,LinearMap.finrank_range_of_inj hi',Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

lemma Uniform.rank {A : Matrix α (Fin K) F} {r : ℕ}
    (h : Uniform A r) (hr : Fintype.card α = r) (hk : r ≤ K) : A.rank = r := by
  obtain ⟨I,_,hi⟩ := Finset.exists_subset_card_eq
    (show r ≤ (Finset.univ : Finset (Fin K)).card by simpa using hk)
  exact le_antisymm (A.rank_le_card_height.trans_eq hr)
    (hi.symm.le.trans ((h I hi.le).symm.le.trans (Matrix.rank_submatrix_le _ _ _)))

variable [Fintype F] [DecidableEq F]

theorem realize (U : Matrix (Fin K) (Fin (d+1)) F)
    (hK : d+2 ≤ K) (hU : FullSpark U)
    (hV : FullSpark (U.submatrix id Fin.succ)) :
    ∃ inst : VLSAInstance F (K-(d+1)) 1 K, ∃ H : AdaptedBasis inst d,
      H.H1 = U.submatrix id (fun _ => 0) ∧ H.H2 = U.submatrix id Fin.succ ∧
      Uniform inst.F (K-(d+1)) ∧ Uniform (stackMatrix inst.F inst.G) (K-d) := by
  let V := LinearMap.range U.mulVecLin
  have hinj : Function.Injective U.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact hU.zero x Finset.univ (by simp;omega) fun i _ => congrFun hx i
  have he : Module.finrank F ((Fin K → F) ⧸ V) =
      Module.finrank F (Fin (K-(d+1)) → F) := by
    have hh := V.finrank_quotient_add_finrank
    have hv : Module.finrank F V = d+1 := by
      rw [show V = LinearMap.range U.mulVecLin from rfl, LinearMap.finrank_range_of_inj hinj,
        Module.finrank_fin_fun]
    rw [hv,Module.finrank_fin_fun] at hh
    rw [Module.finrank_fin_fun];omega
  let f := (LinearEquiv.ofFinrankEq _ _ he).toLinearMap.comp V.mkQ
  obtain ⟨j,hj⟩ := U.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let g : (Fin K → F) →ₗ[F] (Fin 1 → F) :=
    LinearMap.pi (fun _ => (LinearMap.proj (0 : Fin (d+1))).comp j)
  let A := LinearMap.toMatrix' f
  let B := LinearMap.toMatrix' g
  have hker (x : Fin K → F) : A.mulVec x = 0 ↔ ∃ y, x = U.mulVec y := by
    change A.mulVecLin x = 0 ↔ _
    have heq : A.mulVecLin = f := Matrix.toLin'_toMatrix' f
    rw [heq]
    simp [f,Submodule.Quotient.mk_eq_zero,V,LinearMap.mem_range]
    exact exists_congr fun _ => eq_comm
  have hBU (x : Fin (d+1) → F) (i : Fin 1) : B.mulVec (U.mulVec x) i = x 0 := by
    change B.mulVecLin (U.mulVecLin x) i = _
    have heq : B.mulVecLin = g := Matrix.toLin'_toMatrix' g
    rw [heq]
    change (j.comp U.mulVecLin) x 0 = _
    rw [hj];rfl
  have hAu : Uniform A (K-(d+1)) :=
    dual_uniform A U hU (fun x => (hker x).mp) _ (by omega)
  have hABu : Uniform (stackMatrix A B) (K-d) := by
    apply dual_uniform _ _ hV _ _ (by omega)
    intro x hx
    have hAx : A.mulVec x = 0 := funext fun i => congrFun hx (Sum.inl i)
    obtain ⟨y,rfl⟩ := (hker x).mp hAx
    have hy : y 0 = 0 := (hBU y 0).symm.trans (congrFun hx (Sum.inr 0))
    refine ⟨fun i => y i.succ,?_⟩
    ext i
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hy]
  have hcol (k : Fin K) : ∃ i, A i k ≠ 0 := by
    by_contra! h
    have ha : A.mulVec (Pi.single k 1) = 0 := by ext i; simp [Matrix.mulVec,dotProduct,Pi.single_apply,h]
    obtain ⟨x,hx⟩ := (hker _).mp ha
    have he : x = 0 := by
      apply hU.zero x ({k} : Finset (Fin K))ᶜ (by rw [Finset.card_compl,Fintype.card_fin,Finset.card_singleton]; omega)
      intro i hi; rw [← hx]; simp [Pi.single_apply,show i ≠ k by simpa using hi]
    rw [he,Matrix.mulVec_zero] at hx
    simpa using congrFun hx k
  let inst : VLSAInstance F (K-(d+1)) 1 K :=
    ⟨A,B,hcol,hAu.rank (Fintype.card_fin _) (by omega),by
      rw [hABu.rank (by simp;omega) (by omega)];omega⟩
  let H1 := U.submatrix id (fun _ : Fin 1 => (0 : Fin (d+1)))
  let H2 := U.submatrix id Fin.succ
  have hAU (i : Fin (d+1)) : A.mulVec (fun k => U k i) = 0 := by
    exact (hker _).mpr ⟨Pi.single i 1,by ext k;simp [Matrix.mulVec,dotProduct,Pi.single_apply]⟩
  have hBcol (i : Fin (d+1)) (r : Fin 1) : B.mulVec (fun k => U k i) r =
      (if (0 : Fin (d+1)) = i then 1 else 0) := by
    simpa [Matrix.mulVec,dotProduct,Pi.single_apply] using hBU (Pi.single i 1) r
  refine ⟨inst,⟨H1,H2,?_,?_,?_,?_,?_⟩,rfl,rfl,hAu,hABu⟩
  · ext i k; exact congrFun (hAU 0) i
  · ext i k; exact congrFun (hAU k.succ) i
  · ext i k; rw [Matrix.one_apply,if_pos (Subsingleton.elim i k)]
    exact (hBcol 0 i).trans (if_pos rfl)
  · ext i k; exact (hBcol k.succ i).trans (if_neg (Fin.succ_ne_zero _).symm)
  · intro v hv
    obtain ⟨y,rfl⟩ := (hker _).mp hv
    refine ⟨fun _ => y 0,fun i => y i.succ,?_⟩
    ext i
    simp [H1,H2,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.UniformInstance

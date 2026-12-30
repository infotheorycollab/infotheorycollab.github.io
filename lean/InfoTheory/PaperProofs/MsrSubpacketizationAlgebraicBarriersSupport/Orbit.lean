module
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Triples
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Triple
open Module Submodule Finset
variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]




namespace Arrangement
variable (D : Arrangement F V) (A : D.Chart)
open scoped Classical

omit [FiniteDimensional F W] in
theorem descend (f : ∀ i, D.H i →ₗ[F] W)
    (h : ∀ t, ∑ i, (if t ∈ D.active i then f i (A.e i t) else 0) = 0) :
    ∃ M : V →ₗ[F] W, ∀ i (x : D.H i), M x.val = f i x := by
  let g : D.Whole →ₗ[F] W :=
    { toFun := fun x => ∑ i, f i (x i)
      map_add' := by intros;simp [sum_add_distrib]
      map_smul' := by intros;simp [smul_sum] }
  have hg : g.comp D.K.subtype = 0 := by
    apply A.b.ext
    intro t
    change ∑ i, f i ((A.b t).val i) = 0
    rw [A.ok]
    simpa [col,apply_ite] using h t
  obtain ⟨r,hr⟩ := D.total.exists_rightInverse_of_surjective D.onto
  have hv (x : D.Whole) : g (r (D.total x)) = g x := by
    have hx : r (D.total x) - x ∈ D.K := by
      rw [LinearMap.mem_ker,map_sub,show D.total (r (D.total x)) = D.total x from
        LinearMap.congr_fun hr (D.total x),sub_self]
    have hy : g (r (D.total x) - x) = 0 := LinearMap.congr_fun hg ⟨_,hx⟩
    rw [map_sub] at hy
    exact sub_eq_zero.mp hy
  refine ⟨g.comp r,fun i x => ?_⟩
  have he : D.total (Pi.single i x) = x.val := by
    change ∑ j, ((Pi.single i x : D.Whole) j).val = x.val
    rw [sum_eq_single i]
    · simp
    · intro j _ hj;rw [Pi.single_eq_of_ne hj];rfl
    simp
  rw [LinearMap.comp_apply,← he,hv]
  change ∑ j, f j ((Pi.single i x : D.Whole) j) = f i x
  rw [sum_eq_single i]
  · simp
  · intro j _ hj;rw [Pi.single_eq_of_ne hj,map_zero]
  simp

theorem iso (B : Arrangement F W) (h : D.mask = B.mask) :
    ∃ M : V ≃ₗ[F] W, ∀ i, (D.H i).map M.toLinearMap = B.H i := by
  obtain ⟨X⟩ := D.chart
  obtain ⟨Y⟩ := B.chart
  let f (i : I) := (X.e i).equiv (Y.e i) (Equiv.refl _)
  have hz (t : I) : ∑ i, (if t ∈ D.active i then
      ((B.H i).subtype.comp (f i).toLinearMap) (X.e i t) else 0) = 0 := by
    have he : ∑ i, ((Y.b t).val i).val = 0 := (Y.b t).property
    rw [Y.ok] at he
    simpa [col,active,h,f,apply_ite] using he
  obtain ⟨M,hM⟩ := D.descend X (fun i => (B.H i).subtype.comp (f i).toLinearMap) hz
  have he (i : I) : (D.H i).map M = B.H i := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rw [show M x = (f i ⟨x,hx⟩).val from hM i ⟨x,hx⟩]
      exact Subtype.property _
    intro w hw
    obtain ⟨x,hx⟩ := (f i).surjective ⟨w,hw⟩
    exact ⟨x.val,x.property,(hM i x).trans (congrArg Subtype.val hx)⟩
  have hr (i : I) : B.H i ≤ LinearMap.range M := (he _).symm.le.trans (by rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩)
  have hs : Function.Surjective M := LinearMap.range_eq_top.mp (top_unique
    (B.full.symm.le.trans (sup_le (hr 0) (sup_le (hr 1) (hr 2)))))
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := M)
    (D.dim.trans B.dim.symm)).mpr hs
  exact ⟨LinearEquiv.ofBijective M ⟨hi,hs⟩,he⟩

def partialSum (t : I) : D.Whole →ₗ[F] V where
  toFun x := ∑ i, if t ∈ D.active i then (x i).val else 0
  map_add' := by
    intro x y
    rw [← sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp
  map_smul' := by
    intro a x
    simp [smul_sum,smul_ite]

abbrev Grid := ∀ t : I, LinearMap.ker (D.partialSum t)

theorem partial_rank (t : I) :
    finrank F (LinearMap.ker (D.partialSum t)) = 3 + finrank F (D.L t) := by
  have h1 := (D.partialSum t).finrank_range_add_finrank_ker
  have h2 : finrank F D.Whole = 9 := by simp [Whole,Module.finrank_pi_fintype,D.rank,I]
  by_cases ht : t ∈ D.mask
  · have h3 : finrank F (D.L t) = 1 := le_antisymm (D.small _) (Submodule.one_le_finrank_iff.mpr ht)
    obtain ⟨j,k,hj,hk,hjk⟩ : ∃ j k : I, t ≠ j ∧ t ≠ k ∧ j ≠ k := by fin_cases t <;> decide
    have hu : ({t,j,k} : Finset I) = univ := eq_univ_of_card _ (by simp [hj,hk,hjk,I])
    have he (x : D.Whole) : D.partialSum t x = (x j).val + (x k).val := by
      change (∑ i, if t ∈ D.active i then (x i).val else 0) = _
      rw [← hu,sum_insert (by simp [hj,hk]),sum_pair hjk]
      simp [active,hj,hk,ht]
    have hr : LinearMap.range (D.partialSum t) = D.H j ⊔ D.H k := by
      apply le_antisymm
      · rintro _ ⟨x,rfl⟩
        rw [he]
        exact Submodule.mem_sup.mpr ⟨_,(x j).property,_,(x k).property,rfl⟩
      apply sup_le
      · intro x hx
        exact ⟨Pi.single j ⟨x,hx⟩,by rw [he];simp [hjk.symm]⟩
      intro x hx
      exact ⟨Pi.single k ⟨x,hx⟩,by rw [he];simp [hjk]⟩
    have h4 := Submodule.finrank_sup_add_finrank_inf_eq (D.H j) (D.H k)
    rw [← hr,← D.rankL t j k hj hk hjk,D.rank,D.rank] at h4
    omega
  have he : D.partialSum t = D.total := by
    apply LinearMap.ext
    intro x
    change (∑ i, if t ∈ D.active i then (x i).val else 0) = ∑ i, (x i).val
    apply Finset.sum_congr rfl
    intro i _
    exact ite_eq_left (fun h : t = i ∧ i ∈ D.mask => ht (h.1.symm ▸ h.2))
  have hl : D.L t = ⊥ := by by_contra h;exact ht h
  rw [he,hl,finrank_bot]
  exact D.dimK

def Stab := univ.inf (fun i => sends (D.H i) (D.H i))

theorem stable (M : Module.End F V) : M ∈ D.Stab ↔ ∀ i, ∀ x ∈ D.H i, M x ∈ D.H i := by
  simp only [Stab,Finset.inf_eq_iInf,Submodule.mem_iInf,mem_univ,forall_true_left]
  rfl

def eval : D.Stab →ₗ[F] D.Grid where
  toFun M t :=
    let x : D.Whole := fun i => ⟨_,(D.stable M.val).mp M.property i _ (A.e i t).property⟩
    ⟨x,by
      have h := (A.b t).property
      change ∑ i, ((A.b t).val i).val = 0 at h
      rw [A.ok] at h
      change (∑ i, if t ∈ D.active i then M.val (A.e i t).val else 0) = 0
      have he := congrArg M.val h
      rw [map_sum,map_zero] at he
      exact Eq.trans (Finset.sum_congr rfl (fun i _ => by by_cases hi : t ∈ D.active i <;> simp [col,hi])) he⟩
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

theorem eval_bij : Function.Bijective (D.eval A) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro M hm
    have h (i : I) : D.H i ≤ LinearMap.ker M.val := by
      have he : M.val.comp (D.H i).subtype = 0 := by
        apply (A.e i).ext
        intro t
        exact congrArg (fun g : D.Grid => ((g t).val i).val) hm
      intro x hx
      exact LinearMap.congr_fun he ⟨x,hx⟩
    exact Subtype.ext (LinearMap.ker_eq_top.mp (top_unique
      (D.full.symm.le.trans (sup_le (h 0) (sup_le (h 1) (h 2))))))
  intro y
  let f (i : I) := (A.e i).constr F (fun t => (y t).val i)
  have hf (t : I) : ∑ i, (if t ∈ D.active i then
      ((D.H i).subtype.comp (f i)) (A.e i t) else 0) = 0 := by
    simp only [f,LinearMap.comp_apply,Basis.constr_basis,Submodule.subtype_apply]
    exact (y t).property
  obtain ⟨M,hM⟩ := D.descend A _ hf
  have hs : M ∈ D.Stab := by
    rw [D.stable]
    intro i x hx
    rw [show M x = (f i ⟨x,hx⟩).val from hM i ⟨x,hx⟩]
    exact Subtype.property _
  refine ⟨⟨M,hs⟩,?_⟩
  funext t;apply Subtype.ext;funext i;apply Subtype.ext
  change M (A.e i t).val = ((y t).val i).val
  rw [hM]
  simp [f]

theorem dimension :
    finrank F D.Stab = 9 + finrank F ↥(D.H 1 ⊓ D.H 2) +
      finrank F ↥(D.H 0 ⊓ D.H 2) + finrank F ↥(D.H 0 ⊓ D.H 1) := by
  obtain ⟨X⟩ := D.chart
  rw [(LinearEquiv.ofBijective (D.eval X) (D.eval_bij X)).finrank_eq]
  unfold Grid
  rw [Module.finrank_pi_fintype,Fin.sum_univ_three,D.partial_rank,D.partial_rank,D.partial_rank,
    D.rankL 0 1 2 (by decide) (by decide) (by decide),D.rankL 1 0 2 (by decide) (by decide) (by decide),
    D.rankL 2 0 1 (by decide) (by decide) (by decide)]
  omega

end Arrangement
variable {J : Type} (C : Family F V J 2 3)

def triple (e : I ↪ J) (h : finrank F ↥(C.H (e 0) ⊓ C.H (e 1)) = 1) : Arrangement F V where
  H i := C.H (e i)
  dim := C.ambient
  rank i := C.dimH _
  full := by
    rw [← sup_assoc,sup_comm]
    exact C.triple_full _ _ _ (e.injective.ne (by decide : (2:I) ≠ 0))
      (e.injective.ne (by decide : (2:I) ≠ 1)) h
  zero := C.triple_zero _ _ _ (e.injective.ne (by decide : (0:I) ≠ 1))
    (e.injective.ne (by decide : (0:I) ≠ 2)) (e.injective.ne (by decide : (1:I) ≠ 2))
  pair i j hij := by
    have he := C.contraction (i := e i) (W := C.H (e j))
      (fun t => (C.fix _ _ (e.injective.ne hij) t).le)
    rw [C.dimH] at he
    omega

theorem same (B : Family F W J 2 3) (e : I ↪ J)
    (h : finrank F ↥(C.H (e 0) ⊓ C.H (e 1)) = 1)
    (h' : finrank F ↥(B.H (e 0) ⊓ B.H (e 1)) = 1)
    (h0 : finrank F ↥(C.H (e 0) ⊓ C.H (e 2)) = finrank F ↥(B.H (e 0) ⊓ B.H (e 2)))
    (h1 : finrank F ↥(C.H (e 1) ⊓ C.H (e 2)) = finrank F ↥(B.H (e 1) ⊓ B.H (e 2))) :
    ∃ M : V ≃ₗ[F] W, ∀ i, (C.H (e i)).map M.toLinearMap = B.H (e i) := by
  apply (triple C e h).iso (triple B e h')
  let X := triple C e h
  let Y := triple B e h'
  have hr (i : I) : finrank F (X.L i) = finrank F (Y.L i) := by
    fin_cases i
    · exact (X.rankL 0 1 2 (by decide) (by decide) (by decide)).trans
        (h1.trans (Y.rankL 0 1 2 (by decide) (by decide) (by decide)).symm)
    · exact (X.rankL 1 0 2 (by decide) (by decide) (by decide)).trans
        (h0.trans (Y.rankL 1 0 2 (by decide) (by decide) (by decide)).symm)
    exact (X.rankL 2 0 1 (by decide) (by decide) (by decide)).trans
      ((h.trans h'.symm).trans (Y.rankL 2 0 1 (by decide) (by decide) (by decide)).symm)
  ext i
  change X.L i ≠ ⊥ ↔ Y.L i ≠ ⊥
  rw [Ne,Ne,← Submodule.finrank_eq_zero (R := F),← Submodule.finrank_eq_zero (R := F),hr]

theorem stabilizer (e : I ↪ J) (h : finrank F ↥(C.H (e 0) ⊓ C.H (e 1)) = 1) :
    finrank F ((C.pull e).stab univ) = 10 + finrank F ↥(C.H (e 0) ⊓ C.H (e 2)) +
      finrank F ↥(C.H (e 1) ⊓ C.H (e 2)) := by
  have hh := (triple C e h).dimension
  change finrank F ((C.pull e).stab univ) = 9 + finrank F ↥(C.H (e 1) ⊓ C.H (e 2)) +
    finrank F ↥(C.H (e 0) ⊓ C.H (e 2)) + finrank F ↥(C.H (e 0) ⊓ C.H (e 1)) at hh
  omega


module
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Intertwine
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Five
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section
noncomputable section

/-! A commuting six-cycle in bipartite order. The cyclic ordering is
T₀, P₁, T₂, P₀, T₁, P₂. -/
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers
open Module Submodule _root_.InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Small

structure Cycle (F V : Type) [Field F] [AddCommGroup V] [Module F V] where
  T : Fin 3 → Module.End F V
  P : Fin 3 → Module.End F V
  near : ∀ i j, i ≠ j → Commute (T i) (P j)
  opposite : ∀ i, Function.Injective (bracket (T i) (P i))

variable {F E V W : Type} [Field F] [Field E] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]

theorem eig_bound {A X : Module.End F V} (h : Function.Injective (bracket A X)) (a : F) :
    2 * finrank F (A.eigenspace a) ≤ finrank F V := by
  have he : (A.eigenspace a).map (bracket A X) ≤ LinearMap.range (shift A a) := by
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨X v,?_⟩
    change A (X v) - a • X v = A (X v) - X (A v)
    rw [Module.End.mem_eigenspace_iff.mp hv,map_smul]
  have hd := Submodule.finrank_mono he
  rw [← (Submodule.equivMapOfInjective _ h _).finrank_eq] at hd
  have ht := shift_rank A a
  omega

omit [FiniteDimensional F V] in
theorem bracket_flip {A X : Module.End F V} (h : Function.Injective (bracket A X)) :
    Function.Injective (bracket X A) := by
  intro x y he
  apply h
  exact sub_eq_sub_iff_add_eq_add.mpr (by
    have hh := sub_eq_sub_iff_add_eq_add.mp
      (show (X*A) x - (A*X) x = (X*A) y - (A*X) y from he)
    rw [add_comm,← hh,add_comm])

namespace Cycle
variable (D : Cycle F V)

def transport (φ : Module.End F V →+* Module.End E W) : Cycle E W where
  T i := φ (D.T i)
  P i := φ (D.P i)
  near i j h := (D.near i j h).map φ
  opposite i := by
    apply LinearMap.ker_eq_bot.mp
    apply (LinearMap.isUnit_iff_ker_eq_bot _).mp
    have hi := (LinearMap.isUnit_iff_ker_eq_bot _).mpr (LinearMap.ker_eq_bot.mpr (D.opposite i))
    simpa [bracket] using hi.map φ

def coordinates (E : Type) [Field E] [Algebra F E] :
    Cycle E (Fin (finrank F V) → E) :=
  D.transport (Matrix.toLinAlgEquiv'.toAlgHom.toRingHom.comp
    ((algebraMap F E).mapMatrix.comp (LinearMap.toMatrixAlgEquiv (Module.finBasis F V)).toAlgHom.toRingHom))

include D in
theorem impossible [IsAlgClosed F] (ho : Odd (finrank F V)) (hn : finrank F V ≤ 5) : False := by
  have h1 : multTwo (D.P 2) := by
    intro a
    have := eig_bound (bracket_flip (D.opposite 2)) a
    omega
  have h2 : multTwo (D.T 1) := by
    intro a
    have := eig_bound (D.opposite 1) a
    omega
  exact singular ho h1 h2 (D.near 1 2 (by decide)).symm (D.near 0 2 (by decide))
    (D.near 1 0 (by decide)).symm (D.opposite 0)

include D in
theorem impossible_any (ho : Odd (finrank F V)) (hn : finrank F V ≤ 5) : False :=
  (D.coordinates (AlgebraicClosure F)).impossible (by simpa using ho) (by simpa using hn)

def Stable (U : Submodule F V) := (∀ i, ∀ x ∈ U, D.T i x ∈ U) ∧
    (∀ i, ∀ x ∈ U, D.P i x ∈ U)

def restrict (U : Submodule F V) (h : D.Stable U) : Cycle F U where
  T i := (D.T i).restrict (h.1 i)
  P i := (D.P i).restrict (h.2 i)
  near i j he := commute_restrict (D.near i j he) U (h.1 i) (h.2 j)
  opposite i _ _ he := Subtype.ext (D.opposite i (congrArg Subtype.val he))

def quotient (U : Submodule F V) (h : D.Stable U) : Cycle F (V ⧸ U) where
  T i := U.mapQ U (D.T i) (h.1 i)
  P i := U.mapQ U (D.P i) (h.2 i)
  near i j he := by
    apply LinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := U.mkQ_surjective z
    exact congrArg U.mkQ (LinearMap.congr_fun (D.near i j he).eq v)
  opposite i := by
    apply LinearMap.injective_iff_surjective.mpr
    intro z
    obtain ⟨v,rfl⟩ := U.mkQ_surjective z
    obtain ⟨x,rfl⟩ := LinearMap.injective_iff_surjective.mp (D.opposite i) v
    refine ⟨U.mkQ x,?_⟩
    change U.mkQ (D.T i (D.P i x)) - U.mkQ (D.P i (D.T i x)) =
      U.mkQ (D.T i (D.P i x) - D.P i (D.T i x))
    rw [map_sub]

theorem irreducible (h7 : finrank F V = 7) (U : Submodule F V) (h : D.Stable U) :
    U = ⊥ ∨ U = ⊤ := by
  by_contra! hn
  have hp : 0 < finrank F U := by
    have : Nontrivial U := nontrivial_iff_ne_bot.mpr hn.1
    exact finrank_pos
  have hq : 0 < finrank F (V ⧸ U) := by
    have : Nontrivial (V ⧸ U) := Submodule.Quotient.nontrivial_iff.mpr hn.2
    exact finrank_pos
  have ht := U.finrank_quotient_add_finrank
  by_cases he : finrank F U % 2 = 1
  · exact (D.restrict U h).impossible_any (Nat.odd_iff.mpr he) (by omega)
  exact (D.quotient U h).impossible_any (Nat.odd_iff.mpr (by omega)) (by omega)

end Cycle

namespace Frame
variable {U W H D : Submodule F V}

omit [FiniteDimensional F V] in
theorem natural (h : IsCompl U W) (M : Module.End F V)
    (hu : ∀ x ∈ U, M x ∈ U) (hw : ∀ x ∈ W, M x ∈ W) (x : V) :
    U.projection W h (M x) = M (U.projection W h x) := by
  have he := hw _ (Submodule.sub_projection_mem h x)
  rw [map_sub] at he
  have hh := Submodule.projection_apply_of_mem_right h he
  rw [map_sub,Submodule.projection_apply_of_mem_left h
    (hu _ (Submodule.projection_apply_mem h x))] at hh
  exact sub_eq_zero.mp hh

def slope (h : IsCompl W H) (h' : IsCompl U D) :
    Module.End F U :=
  (U.projectionOnto _ h').comp ((W.projection _ h).comp U.subtype)

omit [FiniteDimensional F V] in
theorem slope_commute (h : IsCompl W H) (h' : IsCompl U D)
    (M : Module.End F V) (hu : ∀ x ∈ U, M x ∈ U) (hw : ∀ x ∈ W, M x ∈ W)
    (hd : ∀ x ∈ D, M x ∈ D) (hh : ∀ x ∈ H, M x ∈ H) :
    Commute (slope h h') (M.restrict hu) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change U.projection D h' (W.projection H h (M x.val)) =
    M (U.projection D h' (W.projection H h x.val))
  rw [natural h M hw hh,natural h' M hu hd]

omit [FiniteDimensional F V] in
theorem slope_inj (h : IsCompl W H) (h' : IsCompl U D)
    (huw : Disjoint U W) (hwd : Disjoint W D)
    (M : Module.End F V) (hu : ∀ x ∈ U, M x ∈ U) (hw : ∀ x ∈ W, M x ∈ W)
    (hd : ∀ x ∈ D, M x ∈ D) (hm : Function.Injective M) (hs : Disjoint H (H.map M)) :
    Function.Injective (bracket (slope h h') (M.restrict hu)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have he := congrArg Subtype.val (sub_eq_zero.mp (show slope h h' (M.restrict hu x) -
      M.restrict hu (slope h h' x) = 0 from hx))
  change U.projection D h' (W.projection H h (M x.val)) =
    M (U.projection D h' (W.projection H h x.val)) at he
  rw [← natural h' M hu hd] at he
  have he' : W.projection H h (M x.val) = M (W.projection H h x.val) := by
    apply sub_eq_zero.mp
    apply Submodule.disjoint_def.mp hwd
    · exact W.sub_mem (Submodule.projection_apply_mem h _) (hw _ (Submodule.projection_apply_mem h _))
    exact (Submodule.projection_apply_eq_zero_iff h').mp (by rw [map_sub,he,sub_self])
  have hh : M (x.val - W.projection H h x.val) ∈ H := by
    rw [map_sub,← he']
    exact Submodule.sub_projection_mem h _
  have hz := Submodule.disjoint_def.mp hs _ hh ⟨_,Submodule.sub_projection_mem h _,rfl⟩
  have hx' := sub_eq_zero.mp (hm (hz.trans (map_zero M).symm))
  exact Subtype.ext (Submodule.disjoint_def.mp huw _ x.property
    (by rw [hx']; exact Submodule.projection_apply_mem h _))

end Frame

namespace Family
variable {ι : Type} {b : ℕ} (C : Family F V ι 2 b)
    (hp : ∀ i j, i ≠ j → Disjoint (C.H i) (C.H j))

include hp in
theorem frame_compl (i j : ι) (h : i ≠ j) : IsCompl (C.H i) (C.H j) := by
  have hd := hp i j h
  refine ⟨hd,codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  have he := Submodule.finrank_sup_add_finrank_inf_eq (C.H i) (C.H j)
  rw [hd.eq_bot,finrank_bot,C.dimH,C.dimH] at he
  rw [C.ambient]
  omega

theorem moves_disjoint (i : ι) : Disjoint (C.H i) ((C.H i).map (C.A i 1).toLinearMap) := by
  have h : Disjoint ((C.H i).map (C.A i 0).toLinearMap) ((C.H i).map (C.A i 1).toLinearMap) :=
    (C.split i 0).mono_right (le_iSup₂_of_le 1 (by decide : (1:Fin 2) ≠ 0) le_rfl)
  rw [C.identity i 0 rfl] at h
  simpa using h

theorem keeps (i j : ι) (h : i ≠ j) : ∀ x ∈ C.H j, (C.A i 1).toLinearMap x ∈ C.H j :=
  fun _ hx => (C.fix i j h 1).le (Submodule.mem_map_of_mem hx)

def cycle (u w d : ι) (r : Fin 3 ↪ ι)
    (huw : u ≠ w) (hud : u ≠ d) (hwd : w ≠ d)
    (hr : ∀ i, r i ≠ u ∧ r i ≠ w ∧ r i ≠ d) : Cycle F (C.H u) where
  T i := Frame.slope (C.frame_compl hp w (r i) (hr i).2.1.symm) (C.frame_compl hp u d hud)
  P i := (C.A (r i) 1).toLinearMap.restrict (C.keeps _ _ (hr i).1)
  near _i j h := Frame.slope_commute _ _ _ _ (C.keeps _ _ (hr j).2.1)
    (C.keeps _ _ (hr j).2.2) (C.keeps _ _ (r.injective.ne h.symm))
  opposite i := Frame.slope_inj _ _ (hp u w huw) (hp w d hwd) _ _
    (C.keeps _ _ (hr i).2.1) (C.keeps _ _ (hr i).2.2) (C.A _ _).injective (C.moves_disjoint _)

include hp in
theorem extract (e : Fin 6 ↪ ι) : ∃ u : ι, Nonempty (Cycle F (C.H u)) := by
  let r : Fin 3 ↪ ι :=
    { toFun := fun i => e ⟨i.val+3,by omega⟩
      inj' := by
        intro i j h
        have he := congrArg Fin.val (e.injective h)
        simp only at he
        omega }
  refine ⟨e 0,⟨C.cycle hp (e 0) (e 1) (e 2) r (e.injective.ne (by decide))
    (e.injective.ne (by decide)) (e.injective.ne (by decide)) ?_⟩⟩
  intro i
  refine ⟨e.injective.ne ?_,e.injective.ne ?_,e.injective.ne ?_⟩ <;>
    apply Fin.ne_of_val_ne <;> simp only <;> omega

include hp in
theorem disjoint_small_upper [Fintype ι] (hb : b = 3 ∨ b = 5) : Fintype.card ι ≤ 5 := by
  by_contra! h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 6) ≤ Fintype.card ι by simp;omega)
  obtain ⟨u,⟨D⟩⟩ := C.extract hp e
  exact D.impossible_any (by rw [C.dimH,Nat.odd_iff];omega) (by rw [C.dimH];omega)

end Family

theorem five_exact (F : Type) [Field F] [IsAlgClosed F] (b : ℕ) (hb : b = 3 ∨ b = 5) :
    IsGreatest {m : ℕ | Realizes F b m} 5 := by
  refine ⟨five_realizes F (fun S _ => Infinite.exists_notMem_finset S) b (by omega),?_⟩
  rintro _ ⟨V,_,_,_,J,_,C,rfl,hC⟩
  exact C.disjoint_small_upper (fun _ _ h => hC h) hb

theorem nonmonotone (F : Type) [Field F] [IsAlgClosed F] :
    IsGreatest {m : ℕ | Realizes F 3 m} 5 ∧ IsGreatest {m : ℕ | Realizes F 4 m} 7 ∧
      IsGreatest {m : ℕ | Realizes F 5 m} 5 :=
  ⟨five_exact F 3 (Or.inl rfl),disjoint_power_exact F 2,five_exact F 5 (Or.inr rfl)⟩

namespace Composite
variable {W : Type} [AddCommGroup W] [Module F W] [FiniteDimensional F W]

def available (F : Type) [Field F] (n : ℕ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module F V) (_ : FiniteDimensional F V),
    finrank F V = n ∧ ∃ X Y : Module.End F V, Function.Injective (bracket X Y)

theorem all (F : Type) [Field F] (n : ℕ) (hn : 2 ≤ n) : available F n := by
  let X : Module.End F (F × F) :=
    { toFun := fun p => (p.2,0)
      map_add' := by intros;simp
      map_smul' := by intros;simp }
  let Y : Module.End F (F × F) :=
    { toFun := fun p => (0,p.1)
      map_add' := by intros;simp
      map_smul' := by intros;simp }
  have he : Function.Injective (bracket X Y) := by
    rintro ⟨x,y⟩ ⟨z,w⟩ h
    simpa [bracket,X,Y] using h
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n=2
    · exact ⟨F × F,inferInstance,inferInstance,inferInstance,by simp [finrank_prod,h],X,Y,he⟩
    by_cases h' : n=3
    · let P : Module.End F (F × F × F) :=
        { toFun := fun p => (p.2.1,p.2.2,0)
          map_add' := by intros;simp
          map_smul' := by intros;simp }
      let Q : Module.End F (F × F × F) :=
        { toFun := fun p => (0,p.2.2,p.1)
          map_add' := by intros;simp
          map_smul' := by intros;simp }
      refine ⟨F × F × F,inferInstance,inferInstance,inferInstance,by simp [finrank_prod,h'],P,Q,?_⟩
      rintro ⟨x,y,z⟩ ⟨u,v,w⟩ hxy
      simp [bracket,P,Q] at hxy
      grind
    obtain ⟨W,_,_,_,hd,P,Q,hpq⟩ := ih (n-2) (by omega) (by omega)
    refine ⟨(F × F) × W,inferInstance,inferInstance,inferInstance,?_,X.prodMap P,Y.prodMap Q,?_⟩
    · rw [finrank_prod,finrank_prod,hd,finrank_self];omega
    · intro x y h
      exact Prod.ext (he (congrArg Prod.fst h)) (hpq (congrArg Prod.snd h))

def L (W : Type) [AddCommGroup W] [Module F W] (X : Module.End F V) :
    Module.End F (W →ₗ[F] V) := LinearMap.llcomp F W V V X

def R (V : Type) [AddCommGroup V] [Module F V] (X : Module.End F W) :
    Module.End F (W →ₗ[F] V) := LinearMap.lcomp F V X

omit [FiniteDimensional F V] [FiniteDimensional F W] in
theorem left_inj {X Y : Module.End F V} (h : Function.Injective (bracket X Y)) :
    Function.Injective (bracket (L W X) (L W Y)) := by
  intro f g he
  exact LinearMap.ext fun x => h (LinearMap.congr_fun he x)

omit [FiniteDimensional F V] in
theorem right_inj {X Y : Module.End F W} (h : Function.Injective (bracket X Y)) :
    Function.Injective (bracket (R V Y) (R V X)) := by
  intro f g he
  apply LinearMap.ext
  intro w
  obtain ⟨x,rfl⟩ := LinearMap.injective_iff_surjective.mp h w
  change f (X (Y x) - Y (X x)) = g (X (Y x) - Y (X x))
  rw [map_sub,map_sub]
  exact LinearMap.congr_fun he x

theorem composite (F : Type) [Field F] (r s : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s) :
    Nonempty (Cycle F (Fin (r*s) → F)) := by
  obtain ⟨V,_,_,_,hv,X,Y,hxy⟩ := all F r hr
  obtain ⟨W,_,_,_,hw,P,Q,hpq⟩ := all F s hs
  let D : Cycle F (W →ₗ[F] V) :=
    { T := ![L W X,R V Q,R V P]
      P := ![L W Y,R V P,R V Q]
      near := by intro i j hij;fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | rfl
      opposite := by
        intro i
        fin_cases i
        · exact left_inj hxy
        · exact right_inj hpq
        · exact right_inj (bracket_flip hpq) }
  have hd : finrank F (W →ₗ[F] V) = r*s := by rw [finrank_linearMap,hv,hw,mul_comm]
  rw [← hd]
  exact ⟨D.coordinates F⟩

end Composite
end InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers


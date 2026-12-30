module
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Tactic.Linarith
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

@[expose] public section
noncomputable section

/-! A two-generator lemma for endomorphisms of small geometric multiplicity.
The proof uses finite avoidance, without Jordan form. -/
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Small
open Module Submodule
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (A : Module.End F V)

abbrev R := Algebra.adjoin F ({A} : Set (Module.End F V))

def ev (x : V) : R A →ₗ[F] V where
  toFun T := T.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def gen : R A := ⟨A,Algebra.subset_adjoin (Set.mem_singleton _)⟩

def left : Module.End F (R A) := LinearMap.mulLeft F (gen A)

def shift (a : F) : Module.End F V := A - a • (1 : Module.End F V)

def multTwo : Prop := ∀ a : F, finrank F (A.eigenspace a) ≤ 2

omit [FiniteDimensional F V] in
theorem comm (T S : R A) : Commute T.val S.val :=
  Algebra.commute_of_mem_adjoin_singleton_of_commute S.property
    (Algebra.commute_of_mem_adjoin_self T.property).symm

omit [FiniteDimensional F V] in
theorem shift_apply (a : F) (v : V) : shift A a v = A v - a • v := rfl

omit [FiniteDimensional F V] in
theorem eig_ker (a : F) : A.eigenspace a = LinearMap.ker (shift A a) := by
  ext x
  rw [Module.End.mem_eigenspace_iff,LinearMap.mem_ker,shift_apply,sub_eq_zero]

theorem shift_rank (a : F) :
    finrank F (LinearMap.range (shift A a)) + finrank F (A.eigenspace a) = finrank F V := by
  rw [eig_ker]
  exact (shift A a).finrank_range_add_finrank_ker

omit [FiniteDimensional F V] in
theorem left_range (a : F) (T : R A) :
    ∃ b : F, ∃ S : R A, T.val - b • (1 : Module.End F V) = (A - a • (1 : Module.End F V)) * S.val := by
  obtain ⟨T,hT⟩ := T
  change ∃ b : F, ∃ S : R A, T - b • (1 : Module.End F V) = _
  induction hT using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨a,1,(mul_one _).symm⟩
  | algebraMap r =>
    exact ⟨r,0,by rw [Algebra.algebraMap_eq_smul_one,sub_self,Subalgebra.coe_zero,mul_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨b,S,hb⟩ := hx
    obtain ⟨c,T,hc⟩ := hy
    refine ⟨b+c,S+T,?_⟩
    rw [add_smul,Subalgebra.coe_add,mul_add,← hb,← hc]
    abel
  | mul x y _ hy hx hz =>
    obtain ⟨b,S,hb⟩ := hx
    obtain ⟨c,T,hc⟩ := hz
    refine ⟨b*c,S*⟨y,hy⟩+b • T,?_⟩
    rw [Subalgebra.coe_add,Subalgebra.coe_mul,Subalgebra.coe_smul,mul_add,
      ← mul_assoc,← hb,mul_smul_comm,← hc,sub_mul,smul_mul_assoc,one_mul,smul_sub,smul_smul]
    abel

theorem left_simple (a : F) : finrank F ((left A).eigenspace a) ≤ 1 := by
  let W := LinearMap.range (shift (left A) a)
  have h : W ⊔ F ∙ (1 : R A) = ⊤ := by
    apply top_unique
    intro T _
    obtain ⟨b,S,hS⟩ := left_range A a T
    refine mem_sup.mpr ⟨_,⟨S,rfl⟩,b • (1:R A),smul_mem _ _ (mem_span_singleton_self _),?_⟩
    apply Subtype.ext
    change A*S.val - a • S.val + b • (1 : Module.End F V) = T.val
    rw [sub_mul,smul_mul_assoc,one_mul] at hS
    exact (eq_sub_iff_add_eq.mp hS.symm)
  have he := Submodule.finrank_sup_add_finrank_inf_eq W (F ∙ (1:R A))
  rw [h,finrank_top] at he
  have hk := shift_rank (left A) a
  have hb : finrank F (F ∙ (1:R A)) ≤ 1 := by
    by_cases h : (1:R A) = 0
    · rw [h,span_singleton_eq_bot.mpr rfl,finrank_bot];omega
    exact (finrank_span_singleton h).le
  unfold W at he
  omega

theorem choose_eigen_test (a : (left A).Eigenvalues) :
    ∃ T : R A, T ≠ 0 ∧ (left A).eigenspace a.val = F ∙ T := by
  obtain ⟨T,hT⟩ := Module.End.HasEigenvalue.exists_hasEigenvector (show (left A).HasEigenvalue a.val from a.property)
  refine ⟨T,hT.2,Eq.symm (Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem ..).mpr hT.1) ?_)⟩
  rw [finrank_span_singleton hT.2]
  apply le_antisymm _ (left_simple A a.val)
  rw [← finrank_span_singleton (K := F) hT.2]
  exact Submodule.finrank_mono ((span_singleton_le_iff_mem ..).mpr hT.1)

variable [IsAlgClosed F]

theorem invariant_eigen (W : Submodule F V) (hW : W ≠ ⊥) (h : ∀ x ∈ W, A x ∈ W) :
    ∃ (a : A.Eigenvalues) (v : V), v ∈ W ∧ v ≠ 0 ∧ v ∈ A.eigenspace a.val := by
  have : Nontrivial W := nontrivial_iff_ne_bot.mpr hW
  obtain ⟨a,ha⟩ := Module.End.exists_eigenvalue (A.restrict h)
  obtain ⟨v,hv⟩ := ha.exists_hasEigenvector
  have he : A.HasEigenvector a v.val := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,fun he => hv.2 (Subtype.ext he)⟩
    exact congrArg Subtype.val hv.apply_eq_smul
  exact ⟨⟨a,Module.End.hasEigenvalue_of_hasEigenvector he⟩,v.val,v.property,he.2,he.1⟩

theorem separating :
    ∃ x : V, Function.Injective (ev A x) ∧
      ∀ a : A.Eigenvalues, x ∉ LinearMap.range (shift A a.val) := by
  classical
  choose T hn ht using choose_eigen_test A
  let p : (left A).Eigenvalues ⊕ A.Eigenvalues → Submodule F V :=
    Sum.elim (fun a => LinearMap.ker (T a).val) (fun a => LinearMap.range (shift A a.val))
  have h (i) : p i ≠ ⊤ := by
    cases i with
    | inl a => exact fun h => hn a (Subtype.ext (LinearMap.ker_eq_top.mp h))
    | inr a =>
      intro he
      change LinearMap.range _ = ⊤ at he
      have hi := LinearMap.injective_iff_surjective.mpr
        (LinearMap.range_eq_top.mp he)
      exact a.property ((eig_ker A a.val).trans (LinearMap.ker_eq_bot.mpr hi))
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p h
  refine ⟨x,LinearMap.ker_eq_bot.mp ?_,fun a => hx (.inr a)⟩
  by_contra hk
  obtain ⟨a,v,hv,hv',he⟩ := invariant_eigen (left A) _ hk (by
    intro t ht'
    change A (t.val x) = 0
    rw [show t.val x = 0 from ht',map_zero])
  rw [ht] at he
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp he
  have hc : c ≠ 0 := fun h => hv' (by rw [h,zero_smul])
  exact hx (.inl a) ((smul_eq_zero.mp (show c • (T a).val x = 0 from hv)).resolve_left hc)

theorem proper_range (W : Submodule F V) (hW : W ≠ ⊤) (h : ∀ x ∈ W, A x ∈ W) :
    ∃ a : A.Eigenvalues, LinearMap.range (shift A a.val) ⊔ W ≠ ⊤ := by
  have : Nontrivial (V ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr hW
  let B := W.mapQ W A h
  obtain ⟨a,ha⟩ := Module.End.exists_eigenvalue B
  have hh : LinearMap.range (shift A a) ⊔ W ≠ ⊤ := by
    intro he
    have hs : Function.Surjective (shift B a) := by
      intro z
      obtain ⟨v,rfl⟩ := W.mkQ_surjective z
      obtain ⟨_,⟨x,rfl⟩,y,hy,rfl⟩ := mem_sup.mp (show v ∈ LinearMap.range (shift A a) ⊔ W by
        rw [he];exact mem_top)
      refine ⟨W.mkQ x,?_⟩
      rw [map_add,show W.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero W).mpr hy,add_zero,
        shift_apply,shift_apply,map_sub,map_smul]
      rfl
    exact ha ((eig_ker B a).trans (LinearMap.ker_eq_bot.mpr (LinearMap.injective_iff_surjective.mpr hs)))
  have hn : A.HasEigenvalue a := by
    intro h'
    have hk : LinearMap.ker (shift A a) = ⊥ := (eig_ker A a).symm.trans h'
    have hr := LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (LinearMap.ker_eq_bot.mp hk))
    exact hh (by rw [hr,top_sup_eq])
  exact ⟨⟨a,hn⟩,hh⟩

def pairs (x y : V) := (ev A x).coprod (ev A y)

omit [FiniteDimensional F V] [IsAlgClosed F] in
theorem stable (x y : V) : ∀ v ∈ LinearMap.range (pairs A x y),
    A v ∈ LinearMap.range (pairs A x y) := by
  rintro _ ⟨⟨p,q⟩,rfl⟩
  exact ⟨(gen A * p,gen A * q),(map_add A (p.val x) (q.val y)).symm⟩

theorem two_generators (hm : multTwo A) :
    ∃ x y : V, Function.Injective (ev A x) ∧ Function.Surjective (pairs A x y) := by
  classical
  obtain ⟨x,hx,hx'⟩ := separating A
  let U := fun a : A.Eigenvalues => LinearMap.range (shift A a.val) ⊔ F ∙ x
  let J := {a : A.Eigenvalues // U a ≠ ⊤}
  obtain ⟨y,hy⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun j : J => U j.val) (fun j => j.property)
  refine ⟨x,y,hx,LinearMap.range_eq_top.mp ?_⟩
  by_contra h
  obtain ⟨a,ha⟩ := proper_range A _ h (stable A x y)
  have hu : U a ≤ LinearMap.range (shift A a.val) ⊔ LinearMap.range (pairs A x y) := by
    apply sup_le_sup_left
    exact (span_singleton_le_iff_mem ..).mpr ⟨(1,0),show x + 0 = x from add_zero _⟩
  have hv := hy ⟨a,fun he => ha (top_unique (he ▸ hu))⟩
  have hw : U a ⊔ F ∙ y ≤ LinearMap.range (shift A a.val) ⊔ LinearMap.range (pairs A x y) :=
    sup_le hu (le_sup_of_le_right ((span_singleton_le_iff_mem ..).mpr ⟨(0,1),show 0 + y = y from zero_add _⟩))
  apply ha
  apply top_unique
  have he : U a ⊔ F ∙ y = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    rw [finrank_sup_span_singleton (show y ∉ U a from hv)]
    unfold U
    rw [finrank_sup_span_singleton (hx' a)]
    have := shift_rank A a.val
    have := hm a.val
    omega
  exact he ▸ hw

abbrev Form (F V : Type) [Field F] [AddCommGroup V] [Module F V] := V →ₗ[F] V →ₗ[F] F

def balanced (A : Module.End F V) : Submodule F (Form F V) where
  carrier := {S | ∀ v w, S (A v) w = S v (A w)}
  zero_mem' := by intro a b; rfl
  add_mem' := by intro S T h k x y; simp [h x y,k x y]
  smul_mem' := by intro c S h x y; simp [h x y]

def symmetric (F V : Type) [Field F] [AddCommGroup V] [Module F V] : Submodule F (Form F V) where
  carrier := {S | ∀ v w, S v w = S w v}
  zero_mem' := by intro a b; rfl
  add_mem' := by intro S T h k x y; simp only [LinearMap.add_apply,h x y,k x y]
  smul_mem' := by intro c S h x y; simp only [LinearMap.smul_apply,h x y]

def strong : Submodule F (Form F V) where
  carrier := {S | ∀ (T : R A) v, S v (T.val v) = 0}
  zero_mem' := by intro a b; rfl
  add_mem' := by intro S T h k P x; simp [h P x,k P x]
  smul_mem' := by intro c S h P x; simp [h P x]

omit [IsAlgClosed F] [FiniteDimensional F V] in
theorem balance_adjoin {S : Form F V} (h : S ∈ balanced A) (T : R A) (x y : V) :
    S (T.val x) y = S x (T.val y) := by
  obtain ⟨T,hT⟩ := T
  change S (T x) y = S x (T y)
  induction hT using Algebra.adjoin_induction generalizing x y with
  | mem z hz => obtain rfl := Set.mem_singleton_iff.mp hz; exact h x y
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add u v _ _ hu hv => simp [hu x y,hv x y]
  | mul u v h₁ h₂ hu hv =>
    rw [mul_apply_eq_comp,hu,hv]
    exact congrArg (S x) (LinearMap.congr_fun (comm A ⟨v,h₂⟩ ⟨u,h₁⟩).eq y)

def defect (x y : V) : (Dual F V × Dual F V) →ₗ[F] Dual F (R A) where
  toFun f := f.1.comp (ev A y) - f.2.comp (ev A x)
  map_add' f g := by ext p; simp;abel
  map_smul' c f := by ext p; simp [mul_sub]

def extend (f : Dual F V × Dual F V) : R A × R A →ₗ[F] Dual F V where
  toFun p := f.1.comp p.1.val + f.2.comp p.2.val
  map_add' p q := by ext v; simp;abel
  map_smul' c p := by ext v; simp

omit [IsAlgClosed F] [FiniteDimensional F V] in
theorem extend_flip {x y : V} {f : Dual F V × Dual F V} (h : f ∈ LinearMap.ker (defect A x y))
    (p q : R A × R A) : extend A f p (pairs A x y q) = extend A f q (pairs A x y p) := by
  have he (p q : R A) : f.1 (p.val (q.val y)) = f.2 (p.val (q.val x)) := by
    apply sub_eq_zero.mp
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp h) (p*q)
  have hm (p q : R A) (v : V) : p.val (q.val v) = q.val (p.val v) :=
    LinearMap.congr_fun (comm A p q).eq v
  change f.1 (p.1.val (q.1.val x + q.2.val y)) + f.2 (p.2.val (q.1.val x + q.2.val y)) =
    f.1 (q.1.val (p.1.val x + p.2.val y)) + f.2 (q.2.val (p.1.val x + p.2.val y))
  simp only [map_add]
  rw [he p.1 q.2,he q.1 p.2,hm p.1 q.1,hm p.2 q.2,hm p.1 q.2,hm p.2 q.1]
  abel

abbrev symA := symmetric F V ⊓ balanced A

def readPair (x y : V) : symA A →ₗ[F] (Dual F V × Dual F V) where
  toFun S := (S.val x,S.val y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsAlgClosed F] [FiniteDimensional F V] in
theorem read_surj (x y : V) (hp : Function.Surjective (pairs A x y)) :
    LinearMap.ker (defect A x y) ≤ LinearMap.range (readPair A x y) := by
  intro f hf
  obtain ⟨L,hL⟩ := (pairs A x y).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hl (v : V) : pairs A x y (L v) = v := LinearMap.congr_fun hL v
  let S : Form F V := (extend A f).comp L
  have hm (v w : V) : S v w = extend A f (L w) v := by
    exact (congrArg (extend A f (L v)) (hl w).symm).trans
      ((extend_flip A hf _ _).trans (congrArg (extend A f (L w)) (hl v)))
  have hs : S ∈ symmetric F V := fun v w => hm v w
  have he (p : R A × R A) (v : V) : S (pairs A x y p) v = extend A f p v := by
    rw [hm,extend_flip A hf,hl]
  have hb : S ∈ balanced A := by
    intro v w
    obtain ⟨⟨p,q⟩,rfl⟩ := hp v
    rw [show A (pairs A x y (p,q)) = pairs A x y (p*gen A,q*gen A) by
        change A (p.val x + q.val y) = p.val (A x) + q.val (A y)
        rw [map_add]
        exact congrArg₂ (· + ·) (LinearMap.congr_fun (comm A (gen A) p).eq x)
          (LinearMap.congr_fun (comm A (gen A) q).eq y),he,he]
    rfl
  refine ⟨⟨S,hs,hb⟩,Prod.ext ?_ ?_⟩
  · apply LinearMap.ext
    intro v
    change S x v = f.1 v
    have he' : pairs A x y (1,0) = x := add_zero x
    simpa [extend,he'] using he (1,0) v
  · apply LinearMap.ext
    intro v
    change S y v = f.2 v
    have he' : pairs A x y (0,1) = y := zero_add y
    simpa [extend,he'] using he (0,1) v

def altA : Submodule F (Form F V) := strong A ⊓ balanced A

def value (x : V) : altA A →ₗ[F] Dual F V where
  toFun S := S.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional F V] [IsAlgClosed F] in
theorem value_inj (x y : V) (hp : Function.Surjective (pairs A x y)) :
    Function.Injective (value A x) := by
  let _ : AddCommGroup (altA A) := Module.addCommMonoidToAddCommGroup F
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro S hs
  rw [LinearMap.mem_ker] at hs
  change S = 0
  have hz (v : V) : S.val x v = 0 := LinearMap.congr_fun hs v
  have hy (v : V) : S.val v x = 0 := by
    have h (w : V) : S.val w w = 0 := S.property.1 1 w
    have he := h (v+x)
    rw [map_add S.val,LinearMap.add_apply,map_add,map_add,h v,hz,hz] at he
    simpa using he
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  obtain ⟨⟨p,q⟩,rfl⟩ := hp v
  obtain ⟨⟨r,s⟩,rfl⟩ := hp w
  change S.val (p.val x + q.val y) (r.val x + s.val y) = 0
  rw [map_add S.val,LinearMap.add_apply,balance_adjoin A S.property.2 p,hz,zero_add,map_add,
    ← balance_adjoin A S.property.2 r,hy,zero_add,balance_adjoin A S.property.2 q]
  exact S.property.1 (q*s) y

omit [IsAlgClosed F] in
theorem value_bound (x y : V) (hp : Function.Surjective (pairs A x y))
    (hi : Function.Injective (ev A x)) :
    finrank F (altA A) + finrank F (R A) ≤ finrank F V := by
  let f : Dual F V →ₗ[F] Dual F (R A) := LinearMap.lcomp F F (ev A x)
  have hs : Function.Surjective f := by
    intro g
    obtain ⟨h,hh⟩ := IsSemisimpleModule.extension_property (ev A x) hi g
    exact ⟨h,hh⟩
  have hl : LinearMap.range (value A x) ≤ LinearMap.ker f := by
    rintro _ ⟨S,rfl⟩
    apply LinearMap.mem_ker.mpr
    exact LinearMap.ext fun p => S.property.1 p x
  have hm := Submodule.finrank_mono hl
  rw [LinearMap.finrank_range_of_inj (value_inj A x y hp)] at hm
  have he := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top] at he
  have hd (M : Type) [AddCommGroup M] [Module F M] [FiniteDimensional F M] :
      finrank F (Dual F M) = finrank F M := by
    simp [Module.Dual,finrank_linearMap]
  rw [hd,hd] at he
  omega

theorem form_bounds (hm : multTwo A) :
    finrank F V + finrank F (altA A) ≤ finrank F (symA A) ∧
    2 * finrank F (altA A) ≤ finrank F V := by
  obtain ⟨x,y,hx,hy⟩ := two_generators A hm
  have h1 := (Submodule.finrank_mono (read_surj A x y hy)).trans
    (LinearMap.finrank_range_le (readPair A x y))
  have h2 := (defect A x y).finrank_range_add_finrank_ker
  have h3 := Submodule.finrank_le (LinearMap.range (defect A x y))
  have h4 := LinearMap.finrank_le_finrank_of_surjective hy
  have h5 := value_bound A x y hy hx
  have hd (M : Type) [AddCommGroup M] [Module F M] [FiniteDimensional F M] :
      finrank F (Dual F M) = finrank F M := by
    simp [Module.Dual,finrank_linearMap]
  rw [finrank_prod,hd] at h2
  rw [hd] at h3
  rw [finrank_prod] at h4
  omega

end InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Small

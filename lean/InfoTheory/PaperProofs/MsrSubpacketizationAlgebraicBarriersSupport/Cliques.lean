module
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Stabilizer
public import Mathlib.Order.Minimal
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.LeftIdeal
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section
noncomputable section

/-!A direct proof of the Schur–Jacobson dimension bound over arbitrary fields.
Use a minimal separating set S. A map carrying S into its span W acts diagonally
on S. If U = W + Fw for w = N x outside W, projecting evaluations modulo U
costs at most |S| + 1 additional scalars: one for the eigenvalue at x, and
one per generator for either the w-coordinate or the diagonal entry. -/
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Schur
open Module Submodule Finset
open scoped Classical
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

def Separates (A : Submodule F (V →ₗ[F] V)) (S : Finset V) : Prop :=
  ∀ M ∈ A, (∀ x ∈ S, M x = 0) → M = 0

structure Test (A : Submodule F (V →ₗ[F] V)) where
  S : Finset V
  sep : Separates A S
  T : S → (V →ₗ[F] V)
  mem : ∀ x, T x ∈ A
  nonzero : ∀ x, T x x ≠ 0
  off : ∀ x y : S, y ≠ x → T x y = 0

variable (A : Submodule F (V →ₗ[F] V))

theorem hasTest : Nonempty (Test A) := by
  obtain ⟨B,hB⟩ := (Module.finite_def.mp (inferInstance : Module.Finite F V))
  have h : Separates A B := by
    intro M _ hm
    have hk : (⊤ : Submodule F V) ≤ LinearMap.ker M := by
      rw [← hB, Submodule.span_le]
      exact fun _ hx => hm _ hx
    exact LinearMap.ext fun v => hk (mem_top : v ∈ (⊤ : Submodule F V))
  obtain ⟨S,hs,hm⟩ := exists_minimalFor_of_wellFoundedLT (Separates A) Finset.card ⟨B,h⟩
  have ht (x : S) : ∃ T ∈ A, T x ≠ 0 ∧ ∀ y : S, y ≠ x → T y = 0 := by
    have hn : ¬Separates A (S.erase x.val) := by
      intro he
      exact (not_le.mpr (card_erase_lt_of_mem x.property)) (hm he (card_erase_le ..))
    unfold Separates at hn
    push Not at hn
    obtain ⟨M,hM,he,hn⟩ := hn
    refine ⟨M,hM,?_,fun y hy => he y (mem_erase.mpr ⟨fun h => hy (Subtype.ext h),y.property⟩)⟩
    intro hz
    apply hn
    apply hs M hM
    intro v hv
    by_cases h' : v = x
    · exact h' ▸ hz
    · exact he v (mem_erase.mpr ⟨h',hv⟩)
  choose T hT hh hg using ht
  exact ⟨⟨S,hs,T,hT,hh,hg⟩⟩

variable {A}
namespace Test
variable (D : Test A)
def W := span F (D.S : Set V)

omit [FiniteDimensional F V] in
theorem independent : LinearIndependent F (fun x : D.S => x.val) := by
  rw [linearIndependent_iff_notMem_span]
  intro x hx
  have hk : span F ((fun y : D.S => y.val) '' (Set.univ \ {x} : Set D.S)) ≤ LinearMap.ker (D.T x) := by
    rw [Submodule.span_le]
    rintro _ ⟨y,hy,rfl⟩
    exact D.off x y hy.2
  exact D.nonzero x (hk hx)

omit [FiniteDimensional F V] in
theorem dimW : finrank F D.W = D.S.card := by
  have he : Set.range (fun x : D.S => x.val) = (D.S : Set V) := by ext; simp
  have h := finrank_span_eq_card D.independent
  rw [he, Fintype.card_coe] at h
  exact h

omit [FiniteDimensional F V] in
theorem sepW (y : V) (hy : y ∈ D.W) (hz : ∀ x, D.T x y = 0) : y = 0 := by
  have hco (v : V) (hv : v ∈ span F (D.S : Set V)) :
      ∃ c : D.S → F, (∑ x, c x • x.val) = v := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      refine ⟨fun x => if x = (⟨v,hv⟩ : D.S) then 1 else 0, ?_⟩
      simp [ite_smul]
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ h₁ h₂ =>
      obtain ⟨a, rfl⟩ := h₁
      obtain ⟨b, rfl⟩ := h₂
      exact ⟨a + b, by simp [add_smul, sum_add_distrib]⟩
    | smul c x _ h =>
      obtain ⟨a,rfl⟩ := h
      exact ⟨c • a, by simp [smul_sum, mul_smul]⟩
  obtain ⟨c,rfl⟩ := hco y hy
  have hc (x : D.S) : c x = 0 := by
    specialize hz x
    rw [map_sum, Finset.sum_eq_single x] at hz
    · rw [map_smul, smul_eq_zero] at hz
      exact hz.resolve_right (D.nonzero _)
    · intro i _ hi
      rw [map_smul, D.off x i hi, smul_zero]
    · simp
  simp [hc]

omit [FiniteDimensional F V] in
theorem diagonal (hc : ∀ M ∈ A, ∀ N ∈ A, ∀ v, M (N v) = N (M v))
    {M : V →ₗ[F] V} (hm : M ∈ A) (x : D.S) (hw : M x ∈ D.W) :
    ∃ c : F, M x = c • x.val := by
  have hi : D.W ≤ (F ∙ D.T x x).comap (D.T x) := by
    rw [W, Submodule.span_le]
    intro y hy
    change D.T x y ∈ F ∙ D.T x x
    by_cases h : y = x.val
    · rw [h]; exact mem_span_singleton_self _
    · rw [D.off x ⟨y,hy⟩ (fun e => h (congrArg Subtype.val e))]
      exact zero_mem _
  obtain ⟨c,he⟩ := Submodule.mem_span_singleton.mp (show D.T x (M x) ∈ F ∙ D.T x x from hi hw)
  refine ⟨c, sub_eq_zero.mp (D.sepW _ (D.W.sub_mem hw
    (D.W.smul_mem c (Submodule.subset_span x.property))) ?_)⟩
  intro y
  rw [map_sub, map_smul]
  by_cases hy : x = y
  · subst y; exact sub_eq_zero.mpr he.symm
  · rw [hc _ (D.mem y) _ hm, D.off y x hy, map_zero, smul_zero, sub_self]

include D in
theorem estimate (hc : ∀ M ∈ A, ∀ N ∈ A, ∀ v, M (N v) = N (M v)) :
    finrank F A ≤ finrank F V ^ 2 / 4 + 1 := by
  have hφ (x : D.S) : ∃ f : V →ₗ[F] F, f x ≠ 0 := by
    have hx : x.val ∉ (⊥ : Submodule F V) := by
      rw [Submodule.mem_bot]
      exact D.independent.ne_zero x
    obtain ⟨f,hf,_⟩ := Submodule.exists_le_ker_of_notMem hx
    exact ⟨f,hf⟩
  choose φ hφ using hφ
  have hd {M : V →ₗ[F] V} (hm : M ∈ A) (x : D.S) (hw : M x ∈ D.W)
      (hz : φ x (M x) = 0) : M x = 0 := by
    obtain ⟨c,he⟩ := D.diagonal hc hm x hw
    rw [he,map_smul,smul_eq_mul,mul_eq_zero] at hz
    rw [he,hz.resolve_right (hφ _),zero_smul]
  by_cases h : ∀ M ∈ A, ∀ x : D.S, M x ∈ D.W
  · let f : A →ₗ[F] (D.S → F) :=
      { toFun := fun M x => φ x (M.val x)
        map_add' := by intros; ext; simp
        map_smul' := by intros; ext; simp }
    have hf : Function.Injective f := by
      apply (injective_iff_map_eq_zero f).mpr
      intro M hm
      apply Subtype.ext
      exact D.sep _ M.property fun v hv =>
        hd M.property ⟨v,hv⟩ (h _ M.property _) (congrFun hm ⟨v,hv⟩)
    have hr := LinearMap.finrank_le_finrank_of_injective hf
    simp only [finrank_pi, Fintype.card_coe] at hr
    have hl := Submodule.finrank_le D.W
    rw [D.dimW] at hl
    have hh : 4 * finrank F V ≤ finrank F V ^ 2 + 4 := by
      nlinarith [sq_nonneg ((finrank F V : ℤ) - 2)]
    omega
  push Not at h
  obtain ⟨N,hN,x,hn⟩ := h
  let U := D.W ⊔ F ∙ N x
  obtain ⟨p,hp,hk⟩ := Submodule.exists_le_ker_of_notMem hn
  let moves (y : D.S) := ∃ T ∈ A, T y ∈ U ∧ p (T y) ≠ 0
  let g (y : D.S) := if moves y then p else φ y
  let f : A →ₗ[F] ((D.S → V ⧸ U) × (D.S → F) × F) :=
    { toFun := fun M => (fun y => U.mkQ (M.val y), fun y => g y (M.val y), φ x (M.val x))
      map_add' := by intros; ext <;> simp
      map_smul' := by intros; ext <;> simp }
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro M hM
    have hu (y : D.S) : M.val y ∈ U :=
      (Submodule.Quotient.mk_eq_zero U).mp (congrFun (congrArg Prod.fst hM) y)
    have hg (y : D.S) : g y (M.val y) = 0 :=
      congrFun (congrArg (fun z => z.2.1) hM) y
    have hw (y : D.S) : M.val y ∈ D.W := by
      have hz : p (M.val y) = 0 := by
        by_cases hy : moves y
        · simpa [g,hy] using hg y
        · exact of_not_not fun hz => hy ⟨M.val,M.property,hu y,hz⟩
      obtain ⟨v,hv,w,hw,he⟩ := Submodule.mem_sup.mp (hu y)
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [← he, map_add, map_smul, show p v = 0 from hk hv, zero_add,
        smul_eq_mul, mul_eq_zero] at hz
      rwa [← he, hz.resolve_right hp, zero_smul, add_zero]
    have hmx := hd M.property x (hw x) (congrArg (fun z => z.2.2) hM)
    have hmw : D.W ≤ D.W.comap M.val := by
      rw [W, Submodule.span_le]
      exact fun y hy => hw ⟨y,hy⟩
    have hmu : U ≤ D.W.comap M.val := by
      refine sup_le hmw ?_
      rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_comap, hc _ M.property _ hN,
        hmx, map_zero]
      exact zero_mem _
    apply Subtype.ext
    apply D.sep _ M.property
    intro v hv
    let y : D.S := ⟨v,hv⟩
    change M.val y = 0
    by_cases hy : moves y
    · obtain ⟨T,hT,htu,ht⟩ := hy
      obtain ⟨a,he⟩ := D.diagonal hc M.property y (hw y)
      have hz : p (M.val (T y)) = 0 := hk (hmu htu)
      rw [hc _ M.property _ hT, he, map_smul, map_smul, smul_eq_mul, mul_eq_zero] at hz
      rw [he,hz.resolve_right ht,zero_smul]
    · apply hd M.property y (hw y)
      simpa [g,hy] using hg y
  have hr := LinearMap.finrank_le_finrank_of_injective hf
  simp only [finrank_prod, finrank_pi_fintype, finrank_self, sum_const, card_univ,
    Fintype.card_coe, smul_eq_mul, Nat.mul_one] at hr
  have hq := U.finrank_quotient_add_finrank
  rw [show finrank F U = D.S.card+1 from
    (Submodule.finrank_sup_span_singleton hn).trans (congrArg (· + 1) D.dimW)] at hq
  have hh : 4 * (D.S.card * finrank F (V ⧸ U) + D.S.card) ≤ finrank F V ^ 2 := by
    rw [← hq]
    nlinarith [sq_nonneg ((D.S.card : ℤ) - (finrank F (V ⧸ U) + 1 : ℤ))]
  omega

end Test

theorem bound (hc : ∀ M ∈ A, ∀ N ∈ A, ∀ v, M (N v) = N (M v)) :
    finrank F A ≤ finrank F V ^ 2 / 4 + 1 := by
  obtain ⟨D⟩ := hasTest A
  exact D.estimate hc
end InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Schur

/-!Independence by grouping products by their first repair factor.
Cliques are ordered by an arbitrary enumeration with no repeated index. -/
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers
open Module Submodule Finset
variable {F V ι J : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable {s b n : ℕ}

def central (T : V →ₗ[F] V) : Submodule F (V →ₗ[F] V) where
  carrier := {M | ∀ v, M (T v) = T (M v)}
  zero_mem' := by intro v; simp
  add_mem' := by
    intro M N hM hN v
    simp only [LinearMap.add_apply, map_add, hM v, hN v]
  smul_mem' := by
    intro a M hM v
    simp only [LinearMap.smul_apply, map_smul, hM v]

omit [FiniteDimensional F V] in
theorem span_comm {P : J → V →ₗ[F] V}
    (h : ∀ u v, P u ∈ central (P v)) (M : V →ₗ[F] V) (hM : M ∈ span F (Set.range P))
    (N : V →ₗ[F] V) (hN : N ∈ span F (Set.range P)) (v : V) :
    M (N v) = N (M v) := by
  have ha (j : J) : span F (Set.range P) ≤ central (P j) := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact h i j
  have hb : span F (Set.range P) ≤ central M := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩ x
    exact (ha i hM x).symm
  exact (hb hN v).symm

namespace Family
variable (C : Family F V ι s b)

theorem step_independent [Fintype J] (i : ι) (P : J → V →ₗ[F] V)
    (hp : LinearIndependent F P)
    (hfix : ∀ j, P j ∈ sends (C.H i) (C.H i))
    (hcomm : ∀ j t, P j ∈ central (C.A i t).toLinearMap) :
    LinearIndependent F (fun p : Fin s × J => (C.A i p.1).toLinearMap.comp (P p.2)) := by
  rw [Fintype.linearIndependent_iff] at hp ⊢
  intro g h
  let M := fun t : Fin s => ∑ j : J, g (t,j) • P j
  have hm (t : Fin s) : M t ∈ sends (C.H i) (C.H i) :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hfix j)
  have hc (t u : Fin s) : M t ∈ central (C.A i u).toLinearMap :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hcomm j u)
  have hz (t : Fin s) (x : V) (hx : x ∈ C.H i) : M t x = 0 := by
    let v := fun u => C.A i u (M u x)
    have hv : ∑ u, v u = 0 := by
      have he := LinearMap.congr_fun h x
      simpa [v, M, LinearMap.sum_apply, Fintype.sum_prod_type, map_sum] using he
    apply (C.A i t).injective
    rw [map_zero]
    exact sum_indep_zero (C.split i) v (fun u => ⟨M u x, hm u x hx, rfl⟩) hv t
  rintro ⟨t,j⟩
  apply hp (fun u => g (t,u)) _ j
  have he : (⊤ : Submodule F V) ≤ LinearMap.ker (M t) := by
    rw [← C.full i]
    apply iSup_le
    intro u
    rintro _ ⟨x,hx,rfl⟩
    exact (hc t u x).trans (by rw [hz t x hx, map_zero])
  exact LinearMap.ext fun x => he (mem_top : x ∈ (⊤ : Submodule F V))

def word : {m : ℕ} → (Fin m → ι) → (Fin m → Fin s) → V →ₗ[F] V
  | 0, _, _ => LinearMap.id
  | _+1, e, t => (C.A (e 0) (t 0)).toLinearMap.comp
    (word (fun j => e j.succ) (fun j => t j.succ))

theorem word_keeps (e : Fin n → ι) (t : Fin n → Fin s) (i : ι)
    (h : ∀ j, e j ≠ i) : C.word e t ∈ sends (C.H i) (C.H i) := by
  induction n with
  | zero => exact fun _ hx => hx
  | succ n ih =>
    intro x hx
    exact (C.fix _ _ (h 0) (t 0)).le ⟨_, ih (fun j => e j.succ) (fun j => t j.succ)
      (fun j => h j.succ) x hx,rfl⟩

theorem word_central (e : Fin n → ι) (t : Fin n → Fin s) (M : V →ₗ[F] V)
    (h : ∀ j, (C.A (e j) (t j)).toLinearMap ∈ central M) : C.word e t ∈ central M := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro x
    have hr := ih (fun j => e j.succ) (fun j => t j.succ) (fun j => h j.succ) x
    rw [word, LinearMap.comp_apply, LinearMap.comp_apply, hr]
    exact h 0 _

def Clique (e : Fin n → ι) : Prop :=
  Function.Injective e ∧ ∀ i j, i ≠ j → ∀ t u,
    (C.A (e i) t).toLinearMap ∈ central (C.A (e j) u).toLinearMap

theorem word_independent (e : Fin n → ι) (hc : C.Clique e) :
    LinearIndependent F (C.word e) := by
  induction n with
  | zero =>
    have hs := C.hs
    have hb := C.hb
    have : Nontrivial V := Module.finrank_pos_iff.mp (by rw [C.ambient]; exact Nat.mul_pos hb (by omega))
    rw [Fintype.linearIndependent_iff]
    intro g h i
    have he : g i • (LinearMap.id : V →ₗ[F] V) = 0 := by
      simpa [word, Fintype.sum_unique, Subsingleton.elim i (default : Fin 0 → Fin s)] using h
    exact (smul_eq_zero.mp he).resolve_right (show (LinearMap.id : V →ₗ[F] V) ≠ 0 from fun he => by
      obtain ⟨v,hv⟩ := exists_ne (0 : V)
      exact hv (LinearMap.congr_fun he v))
  | succ n ih =>
    let f := fun j : Fin n => e j.succ
    have hf : C.Clique f := ⟨hc.1.comp (Fin.succ_injective _),
      fun i j h => hc.2 _ _ (fun hh => h (Fin.succ_injective _ hh))⟩
    have h := C.step_independent (e 0) (C.word f) (ih f hf)
      (fun t => C.word_keeps f t _ (fun j he => Fin.succ_ne_zero j (hc.1 he)))
      (fun t u => C.word_central f t _ (fun j => hc.2 _ _ (Fin.succ_ne_zero j) _ _))
    apply (linearIndependent_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Fin s))).mp
    convert h using 1
    funext p
    simp [word, Function.comp, f, Fin.consEquiv_apply]

theorem clique_bound (e : Fin n → ι) (hc : C.Clique e) :
    s ^ n ≤ finrank F V ^ 2 := by
  have h := (C.word_independent e hc).fintype_card_le_finrank
  simpa [finrank_linearMap,pow_two] using h

theorem clique_schur (e : Fin n → ι) (hc : C.Clique e)
    (hin : ∀ i t u, (C.A (e i) t).toLinearMap ∈ central (C.A (e i) u).toLinearMap) :
    s ^ n ≤ finrank F V ^ 2 / 4 + 1 := by
  have h (t u : Fin n → Fin s) : C.word e t ∈ central (C.word e u) := by
    apply C.word_central
    intro j x
    symm
    apply C.word_central e u _ _ x
    intro k
    by_cases h : k = j
    · subst k; exact hin _ _ _
    · exact hc.2 _ _ h _ _
  have hr := Schur.bound (span_comm h)
  rw [finrank_span_eq_card (C.word_independent e hc)] at hr
  simpa using hr

end Family
end InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers

/-!Spectral product independence after extension of scalars, without an
assumption that the original field already splits the repair operators. -/
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers
open Module Submodule Finset
variable {F E V ι J K I : Type} [Field F] [Field E] [Algebra F E]
variable [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable {s b n : ℕ}

/-- Simultaneous diagonal coordinates over E. The coordinate map takes
an F-basis of V onto an E-basis of E^J. -/
structure Extension (F E V I J : Type) [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] where
  source : Basis I F V
  target : Basis I E (J → E)
  coord : V →ₗ[F] (J → E)
  compatible : ∀ i, coord (source i) = target i

namespace Extension
variable [Fintype I] (D : Extension F E V I J)

def project (φ : E →ₗ[F] F) : (J → E) →ₗ[F] V where
  toFun x := ∑ i, φ (D.target.repr x i) • D.source i
  map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro a x
    rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul E a x, map_smul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finsupp.smul_apply, IsScalarTower.algebraMap_smul, map_smul, smul_assoc]

omit [FiniteDimensional F V] in
theorem project_apply (φ : E →ₗ[F] F) (a : E) (v : V) :
    D.project φ (a • D.coord v) = φ a • v := by
  classical
  let f : V →ₗ[F] V :=
    { toFun := fun x => D.project φ (a • D.coord x)
      map_add' := by intros; simp [smul_add]
      map_smul' := by intro c x; rw [map_smul D.coord, smul_comm a c, map_smul]; rfl }
  have he : f = φ a • (LinearMap.id : V →ₗ[F] V) := by
    apply D.source.ext
    intro i
    simp [f, D.compatible, project, Finsupp.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  exact LinearMap.congr_fun he v

omit [FiniteDimensional F V] in
theorem spectral_independent [Fintype K] (P : K → V →ₗ[F] V)
    (hp : LinearIndependent F P) (spectra : K → J → E)
    (h : ∀ k v j, D.coord (P k v) j = spectra k j * D.coord v j) :
    LinearIndependent E spectra := by
  rw [Fintype.linearIndependent_iff] at hp ⊢
  intro g hg k
  by_contra hn
  obtain ⟨φ,hφ,_⟩ := Submodule.exists_le_ker_of_notMem
    (show g k ∉ (⊥ : Submodule F E) by simpa using hn)
  have hz (v : V) : ∑ u, g u • D.coord (P u v) = 0 := by
    ext j
    have hj := congrFun hg j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
    simp only [h, ← mul_assoc, ← Finset.sum_mul, hj, zero_mul]
  apply hφ
  apply hp (fun u => φ (g u)) _ k
  apply LinearMap.ext
  intro v
  have he := congrArg (D.project φ) (hz v)
  simpa [LinearMap.sum_apply, map_sum, D.project_apply] using he

end Extension

namespace Family
variable (C : Family F V ι s b)

theorem diagonal_clique [Fintype I] [Fintype J] (e : Fin n → ι) (hc : C.Clique e)
    (D : Extension F E V I J)
    (h : ∀ i t, ∃ c : J → E, ∀ v j, D.coord (C.A (e i) t v) j = c j * D.coord v j) :
    s ^ n ≤ finrank F V := by
  have hw (t : Fin n → Fin s) :
      ∃ c : J → E, ∀ v j, D.coord (C.word e t v) j = c j * D.coord v j := by
    clear hc
    induction n with
    | zero => exact ⟨1, fun _ _ => (one_mul _).symm⟩
    | succ n ih =>
      obtain ⟨c,hc⟩ := h 0 (t 0)
      obtain ⟨d,hd⟩ := ih (fun i => e i.succ) (fun i => h i.succ) (fun i => t i.succ)
      refine ⟨c*d, fun v j => ?_⟩
      rw [word, LinearMap.comp_apply, LinearEquiv.coe_coe, hc, hd, Pi.mul_apply, mul_assoc]
  choose c hc' using hw
  have hr := (D.spectral_independent _ (C.word_independent e hc) c hc').fintype_card_le_finrank
  rw [Module.finrank_eq_card_basis D.source, ← Module.finrank_eq_card_basis D.target]
  simpa using hr

end Family
end InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers

/-!Tensor powers attaining the simultaneous diagonal bound over each field
having an element other than zero and one. -/
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.DiagonalExamples
open Module Submodule Finset LineExamples
variable {F : Type} [Field F] {s h : ℕ}

abbrev Grid (h s : ℕ) := Fin h → Fin s
def erase (i : Fin (h+1)) (x : Grid (h+1) s) : Grid h s := fun j => x (i.succAbove j)
def fill (i : Fin (h+1)) (t : Fin s) (y : Grid h s) : Grid (h+1) s :=
  Fin.insertNth (α := fun _ => Fin s) i t y

theorem erase_fill (i : Fin (h+1)) (t : Fin s) (y : Grid h s) :
    erase i (fill i t y) = y := by ext; simp [erase, fill]

theorem fill_erase (i : Fin (h+1)) (x : Grid (h+1) s) :
    fill i (x i) (erase i x) = x := Fin.insertNth_self_removeNth i x

def lift (i : Fin (h+1)) : (Grid h s → F) →ₗ[F] (Grid (h+1) s → F) where
  toFun f x := f (erase i x)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

variable (a : F) (ha : a ≠ 0)

def scale (i : Fin (h+1)) (t : Fin s) : (Grid (h+1) s → F) ≃ₗ[F] (Grid (h+1) s → F) :=
  LinearEquiv.piCongrRight fun x =>
    if x i = t ∧ t.val ≠ 0 then LinearEquiv.smulOfNeZero F F a ha else LinearEquiv.refl _ _

theorem scale_apply (i : Fin (h+1)) (t : Fin s) (v : Grid (h+1) s → F) (x : Grid (h+1) s) :
    scale a ha i t v x = (if x i = t ∧ t.val ≠ 0 then a else 1) * v x := by
  rw [scale, LinearEquiv.piCongrRight_apply]
  split <;> simp

theorem scale_fix (i j : Fin (h+1)) (hij : i ≠ j) (t : Fin s) :
    (LinearMap.range (lift (F := F) (s := s) j)).map (scale a ha i t).toLinearMap =
      LinearMap.range (lift j) := by
  apply Submodule.eq_of_le_of_finrank_eq _ ((scale a ha i t).finrank_map_eq _)
  rintro _ ⟨_,⟨f,rfl⟩,rfl⟩
  refine ⟨fun y => (if fill j t y i = t ∧ t.val ≠ 0 then a else 1) * f y, ?_⟩
  ext x
  have he : fill j t (erase j x) i = x i := by
    change Fin.insertNth (α := fun _ => Fin s) j t (Fin.removeNth j x) i = _
    rw [Fin.insertNth_removeNth, Function.update_of_ne hij]
  simp [lift, scale_apply, he]

def sample (i : Fin (h+1)) (f : Grid h s → F) :
    (Fin s → F) →ₗ[F] (Grid (h+1) s → F) where
  toFun w x := w (x i) * f (erase i x)
  map_add' := by intros; ext; simp [add_mul]
  map_smul' := by intros; ext; simp [mul_assoc]

theorem scale_full (h1 : a ≠ 1) (hs : 2 ≤ s) (i : Fin (h+1)) :
    (⨆ t : Fin s, (LinearMap.range (lift i)).map (scale a ha i t).toLinearMap) = ⊤ := by
  let W := ⨆ t : Fin s, (LinearMap.range (lift i)).map (scale a ha i t).toLinearMap
  have hw (f : Grid h s → F) (w : Fin s → F) : sample i f w ∈ W := by
    have he : W.comap (sample i f) = ⊤ := by
      apply LineExamples.diagonal_spans a ha h1 hs
      intro t
      apply le_iSup (fun u : Fin s => (LinearMap.range (lift i)).map
        (scale a ha i u).toLinearMap) t
      refine ⟨lift i f, ⟨f,rfl⟩, ?_⟩
      ext x
      simp [sample, diagonal_apply, scale_apply, lift]
    exact (show w ∈ W.comap (sample i f) by rw [he]; exact mem_top)
  apply top_unique
  intro v _
  have he : v = ∑ t : Fin s, sample i (fun y => v (fill i t y)) (axis F t) := by
    ext x
    simp [sample, axis, Pi.single_apply, ite_mul, fill_erase]
  rw [he]
  exact W.sum_mem fun _ _ => hw _ _

def tensor (h1 : a ≠ 1) (hs : 2 ≤ s) (h : ℕ) :
    Family F (Grid (h+1) s → F) (Fin (h+1)) s (s^h) := by
  refine Family.ofFull hs (Nat.one_le_pow _ _ (by omega)) (by simp [Grid, pow_succ])
    (fun i => LinearMap.range (lift i)) (fun i => ?_) (scale a ha)
    (fun i t ht => ?_) (scale_full a ha h1 hs) (scale_fix a ha)
  · have hf : Function.Injective (lift (F := F) (s := s) i) := by
      intro f g hfg
      ext x
      simpa [lift, erase_fill] using congrFun hfg (fill i ⟨0, by omega⟩ x)
    rw [LinearMap.finrank_range_of_inj hf]
    simp [Grid]
  · ext v x
    simp [scale_apply,ht]

theorem tensor_diagonal (h1 : a ≠ 1) (hs : 2 ≤ s) (h : ℕ) :
    let C := tensor a ha h1 hs h
    C.Clique id ∧ ∀ i t, ∃ c : Grid (h+1) s → F, ∀ v x, C.A i t v x = c x * v x := by
  refine ⟨⟨Function.injective_id, ?_⟩, ?_⟩
  · intro i j _ t u v
    change scale a ha i t (scale a ha j u v) = scale a ha j u (scale a ha i t v)
    ext x
    simp only [scale_apply]; exact mul_left_comm ..
  · intro i t
    exact ⟨_, scale_apply a ha i t⟩

end InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.DiagonalExamples

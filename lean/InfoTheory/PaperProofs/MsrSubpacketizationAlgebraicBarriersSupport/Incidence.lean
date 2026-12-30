module
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Semisim
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Nilpotent.Basic

@[expose] public section
noncomputable section

/-! Incidence algebras and their subalgebras over arbitrary fields. -/
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Incidence
open Module Finset Matrix Semisim

variable (F : Type) [Field F] {P : Type} [Fintype P] [DecidableEq P]

def pattern (r : P → P → Prop) : Submodule F (Matrix P P F) where
  carrier := {x | ∀ i j, x i j ≠ 0 → r i j}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i j h
    by_cases h' : x i j = 0
    · exact hy i j (by simpa [h'] using h)
    exact hx i j h'
  smul_mem' := by
    intro a x hx i j h
    exact hx i j (fun e => h (by simp [e]))

def count (r : P → P → Prop) : ℕ := by
  classical
  exact #{z : P × P | r z.1 z.2}

omit [DecidableEq P] in
theorem rank (r : P → P → Prop) : finrank F (pattern F r) = count r := by
  classical
  let e : (pattern F r) ≃ₗ[F] ({z : P × P // r z.1 z.2} → F) :=
    { toFun := fun x z => x.val z.val.1 z.val.2
      invFun := fun f => ⟨Matrix.of fun i j => if h : r i j then f ⟨(i,j),h⟩ else 0, by
        intro i j h
        exact of_not_not fun he => h (by simp [he])⟩
      left_inv := by
        intro x
        ext i j
        by_cases h : r i j
        · simp [h]
        · simp [h, not_ne_iff.mp (mt (x.property i j) h)]
      right_inv := by intro f; funext z; simp [z.property]
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  rw [e.finrank_eq,finrank_pi]
  simp [count,Fintype.card_subtype]

variable [PartialOrder P]

def alg (P : Type) [Fintype P] [DecidableEq P] [PartialOrder P] :
    Subalgebra F (Matrix P P F) where
  __ := pattern F (· ≤ ·)
  one_mem' := by
    intro i j h
    exact le_of_eq (of_not_not fun e => h (by simp [e]))
  mul_mem' := by
    intro x y hx hy i j h
    rw [Matrix.mul_apply] at h
    obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero h
    exact le_trans (hx i k (left_ne_zero_of_mul hk)) (hy k j (right_ne_zero_of_mul hk))
  algebraMap_mem' := by
    intro a i j h
    exact le_of_eq (of_not_not fun e => h (by simp [Algebra.algebraMap_eq_smul_one,e]))

def coord (U : Finset P) : Submodule F (P → F) where
  carrier := {v | ∀ x ∉ U, v x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy i hi => by simp [hx i hi,hy i hi]
  smul_mem' := fun _ _ hx i hi => by simp [hx i hi]

def action (P : Type) [Fintype P] [DecidableEq P] :=
  (Matrix.toLinAlgEquiv' : Matrix P P F ≃ₐ[F] End F (P → F)).toAlgHom

def cut (H : Submodule F (P → F)) : Subalgebra F (Matrix P P F) :=
  alg F P ⊓ stab (action F P) H

variable {F}

theorem cut_mem {H : Submodule F (P → F)} {X : Matrix P P F} :
    X ∈ cut F H ↔ X ∈ alg F P ∧ ∀ v ∈ H, X *ᵥ v ∈ H := Iff.rfl

def retained (U : Finset P) (x y : P) := x ≤ y ∧ (y ∈ U → x ∈ U)

theorem cut_pattern (U : Finset P) :
    (cut F (coord F U)).toSubmodule = pattern F (retained U) := by
  ext X
  change X ∈ cut F (coord F U) ↔ ∀ i j, X i j ≠ 0 → retained U i j
  rw [cut_mem]
  constructor
  · rintro ⟨hx,h⟩ i j h'
    refine ⟨hx _ _ h',fun hj => of_not_not fun hi => ?_⟩
    have hv : Pi.single j (1:F) ∈ coord F U := by
      intro k hk
      exact Pi.single_eq_of_ne (show k ≠ j by grind) _
    have hh := h _ hv i hi
    exact h' (by simpa [Matrix.mulVec_single] using hh)
  · intro h
    refine ⟨fun i j hx => (h i j hx).1,?_⟩
    intro v hv i hi
    apply sum_eq_zero
    intro j _
    change X i j * v j = 0
    by_cases e : X i j = 0
    · rw [e,zero_mul]
    · rw [show v j = 0 from hv j (mt (h i j e).2 hi),mul_zero]

variable (B : Subalgebra F (Matrix P P F)) (hb : B ≤ alg F P)

include hb in
theorem diagonal_mul (x y : B) (i : P) : (x*y).val i i = x.val i i * y.val i i := by
  change (x.val * y.val) i i = _
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ h
    by_contra he
    exact h (le_antisymm (hb y.property j i (right_ne_zero_of_mul he))
      (hb x.property i j (left_ne_zero_of_mul he)))
  · simp

def diagonalHom (hb : B ≤ alg F P) : B →ₐ[F] (P → F) where
  toFun x i := x.val i i
  map_one' := by ext i; simp
  map_mul' x y := funext (diagonal_mul B hb x y)
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' a := by ext i; simp [Algebra.algebraMap_eq_smul_one]

open scoped Classical in
def down (i : P) := #{j | j ≤ i}

omit [DecidableEq P] in
theorem down_strict {i j : P} (h : i < j) : down i < down j := by
  classical
  apply card_lt_card
  refine ⟨fun x hx => mem_filter.mpr ⟨mem_univ _, le_trans (mem_filter.mp hx).2 h.le⟩,?_⟩
  exact fun hn => h.not_ge (mem_filter.mp (hn (mem_filter.mpr ⟨mem_univ _, le_rfl⟩))).2

include hb

theorem nilpotent {x : B} (hx : diagonalHom B hb x = 0) : IsNilpotent x := by
  have he (n : ℕ) (i j : P) (h : (x^n).val i j ≠ 0) : down i + n ≤ down j := by
    induction n generalizing j with
    | zero =>
      have hj : i = j := of_not_not fun hn => h (by simp [hn])
      simp [hj]
    | succ n ih =>
      rw [pow_succ,Subalgebra.coe_mul, Matrix.mul_apply] at h
      obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero h
      have h1 := ih k (left_ne_zero_of_mul hk)
      have h2 := right_ne_zero_of_mul hk
      have h3 := down_strict (lt_of_le_of_ne (hb x.property k j h2)
        (fun e => h2 (by rw [e]; exact congrFun hx j)))
      omega
  refine ⟨Fintype.card P + 1,?_⟩
  ext i j
  by_contra h
  have h1 := he _ i j h
  have h2 : down j ≤ Fintype.card P := Finset.card_le_univ _
  omega

theorem radical : Ring.jacobson B = RingHom.ker (diagonalHom B hb) := by
  ext x
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff, RingHom.mem_ker]
  constructor
  · intro h
    ext i
    by_contra hi
    let d := diagonalHom B hb
    obtain ⟨z,hz⟩ := h (algebraMap F B (-(d x i)⁻¹))
    rw [Ideal.mem_bot,sub_eq_zero] at hz
    have eq := congrFun (congrArg d hz) i
    rw [map_add,map_mul,map_mul,AlgHom.commutes,map_one,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,
      Pi.one_apply] at eq
    change d z i * (-(d x i)⁻¹) * d x i + d z i = 1 at eq
    rw [mul_assoc,neg_mul,inv_mul_cancel₀ hi,mul_neg,mul_one,neg_add_cancel] at eq
    exact zero_ne_one eq
  · intro h y
    have hu := (nilpotent B hb (x := y*x) (by rw [map_mul,h,mul_zero])).isUnit_add_one
    obtain ⟨z,hz⟩ := hu.exists_left_inv
    exact ⟨z,by rw [Ideal.mem_bot,sub_eq_zero, mul_assoc]; simpa [mul_add] using hz⟩

theorem ss_onto : ss F B = Fintype.card P ↔ Function.Surjective (diagonalHom B hb) := by
  let d := (diagonalHom B hb).toLinearMap
  have he : (Ring.jacobson B).restrictScalars F = LinearMap.ker d := by
    rw [radical B hb]
    rfl
  have hr := d.finrank_range_add_finrank_ker
  unfold ss
  rw [he,← hr,Nat.add_sub_cancel]
  change _ ↔ Function.Surjective d
  rw [← LinearMap.range_eq_top]
  exact ⟨fun h => Submodule.eq_top_of_finrank_eq (h.trans (finrank_pi (R := F)).symm),
    fun h => by rw [h,finrank_top,finrank_pi]⟩

theorem quotient_iso (h : Function.Surjective (diagonalHom B hb)) :
    Nonempty ((B ⧸ Ring.jacobson B) ≃ₐ[F] (P → F)) := by
  exact ⟨(Ideal.quotientEquivAlgOfEq F (radical B hb)).trans (Ideal.quotientKerAlgEquivOfSurjective h)⟩

omit hb
variable (F)

theorem diagonal_mem (v : P → F) (U : Finset P) : Matrix.diagonal v ∈ cut F (coord F U) := by
  change Matrix.diagonal v ∈ (cut F (coord F U)).toSubmodule
  rw [cut_pattern]
  intro i j h
  have e : i = j := of_not_not fun he => h (by simp [he])
  exact ⟨e.le,fun h' => e ▸ h'⟩

theorem alg_iso : Nonempty ((alg F P ⧸ Ring.jacobson (alg F P)) ≃ₐ[F] (P → F)) := by
  apply quotient_iso _ le_rfl
  intro v
  exact ⟨⟨Matrix.diagonal v,(diagonal_mem F v ∅).1⟩,funext fun i => Matrix.diagonal_apply_eq _ _⟩

theorem cut_iso (U : Finset P) :
    Nonempty ((cut F (coord F U) ⧸ Ring.jacobson (cut F (coord F U))) ≃ₐ[F] (P → F)) := by
  apply quotient_iso _ inf_le_left
  intro v
  exact ⟨⟨Matrix.diagonal v,diagonal_mem F v U⟩,funext fun i => Matrix.diagonal_apply_eq _ _⟩

omit [PartialOrder P] [Fintype P] in
theorem coord_dim (U : Finset P) : finrank F (coord F U) = U.card := by
  let e : coord F U ≃ₗ[F] (U → F) :=
    { toFun := fun v i => v.val i
      invFun := fun v => ⟨fun i => if h : i ∈ U then v ⟨i,h⟩ else 0,fun i hi => dite_eq_right hi⟩
      left_inv := by
        intro v
        ext i
        by_cases h : i ∈ U
        · simp [h]
        · simp [h,v.property i h]
      right_inv := by intro v; ext i; simp
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  rw [e.finrank_eq,finrank_pi,Fintype.card_coe]

variable {F}

open scoped Classical in
def pivots (H : Submodule F (P → F)) : Finset P :=
  {i | ∃ v ∈ H, v i ≠ 0 ∧ ∀ j, i < j → v j = 0}

omit [DecidableEq P] in
theorem pivot_dim (H : Submodule F (P → F)) : finrank F H ≤ (pivots H).card := by
  classical
  let f : H →ₗ[F] (pivots H → F) :=
    { toFun := fun v i => v.val i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro v hv
    ext i
    by_contra h
    let S : Finset P := {j | v.val j ≠ 0}
    obtain ⟨j,hj,hm⟩ := exists_max_image S down ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    have he : v.val j ≠ 0 := (mem_filter.mp hj).2
    have hp : j ∈ pivots H := mem_filter.mpr ⟨mem_univ _,v.val,v.property,he,fun k hk =>
      of_not_not fun h' => (down_strict hk).not_ge (hm k (mem_filter.mpr ⟨mem_univ _,h'⟩))⟩
    exact he (congrFun hv ⟨j,hp⟩)
  simpa [finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

theorem pivot_vector (H : Submodule F (P → F)) (h : ss F (cut F H) = Fintype.card P)
    (i : P) (hi : i ∈ pivots H) :
    ∃ v ∈ H, v i = 1 ∧ ∀ j, v j ≠ 0 → j ≤ i := by
  classical
  obtain ⟨v,hv,hv',hm⟩ := (mem_filter.mp hi).2
  obtain ⟨x,hx⟩ := (ss_onto (cut F H) inf_le_left).mp h (Pi.single i 1)
  let w := fun n : ℕ => (x^n).val *ᵥ v
  have hz (n : ℕ) : w n i = v i := by
    change ∑ j, (x^n).val i j * v j = v i
    rw [sum_eq_single i]
    · have he := congrFun ((map_pow (diagonalHom (cut F H) inf_le_left) x n).trans
        (congrArg (· ^ n) hx)) i
      have he' : (x^n).val i i = 1 := by
        change (x^n).val i i = ((Pi.single i 1 : P → F)^n) i at he
        simpa only [Pi.pow_apply,Pi.single_eq_same,one_pow] using he
      rw [he',one_mul]
    · intro j _ e
      by_cases hy : (x^n).val i j = 0
      · rw [hy,zero_mul]
      · rw [hm _ (lt_of_le_of_ne ((x^n).property.1 i j hy) (Ne.symm e)),mul_zero]
    · simp
  have hk (n : ℕ) (j : P) (hj : ¬j ≤ i) (hn : w n j ≠ 0) :
      down j + n ≤ Fintype.card P := by
    induction n generalizing j with
    | zero => exact card_le_univ _
    | succ n ih =>
      change (x^(n+1)).val.mulVec v j ≠ 0 at hn
      rw [pow_succ',Subalgebra.coe_mul,← Matrix.mulVec_mulVec] at hn
      obtain ⟨k,_,h'⟩ := exists_ne_zero_of_sum_ne_zero hn
      have he := left_ne_zero_of_mul h'
      have hle := x.property.1 j k he
      have hlt : j < k := lt_of_le_of_ne hle fun e => he (by
        subst k
        exact (congrFun hx j).trans (Pi.single_eq_of_ne (ne_of_not_le hj) _))
      have d := down_strict hlt
      have g := ih k (fun hki => hj (hle.trans hki)) (right_ne_zero_of_mul h')
      omega
  let N := Fintype.card P + 1
  refine ⟨(v i)⁻¹ • w N, H.smul_mem _ ((x^N).property.2 _ hv),?_,?_⟩
  · rw [Pi.smul_apply,smul_eq_mul,hz,inv_mul_cancel₀ hv']
  · intro j hj
    by_contra e
    have he := hk N j e (fun hh => hj (by simp [hh]))
    unfold N at he
    omega

def unipotent (u : (alg F P)ˣ) : Prop := (u.val - 1 : alg F P) ∈ Ring.jacobson (alg F P)

def act (u : (alg F P)ˣ) : (P → F) ≃ₗ[F] (P → F) :=
  { action F P u.val.val with
    invFun := action F P (↑u⁻¹ : alg F P).val
    left_inv := fun v => by
      change (↑u⁻¹ : alg F P).val *ᵥ (u.val.val *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, ← Subalgebra.coe_mul,u.inv_mul,Subalgebra.coe_one,one_mulVec]
    right_inv := fun v => by
      change u.val.val *ᵥ ((↑u⁻¹ : alg F P).val *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, ← Subalgebra.coe_mul,u.mul_inv,Subalgebra.coe_one,one_mulVec] }

theorem straighten (H : Submodule F (P → F)) (h : ss F (cut F H) = Fintype.card P) :
    ∃ u : (alg F P)ˣ, unipotent u ∧ (coord F (pivots H)).map (act u).toLinearMap = H := by
  classical
  have hh (i : P) : ∃ v : P → F, (i ∈ pivots H → v ∈ H) ∧ v i = 1 ∧ ∀ j, v j ≠ 0 → j ≤ i := by
    by_cases hi : i ∈ pivots H
    · obtain ⟨v,hv,he,hj⟩ := pivot_vector H h i hi
      exact ⟨v,fun _ => hv,he,hj⟩
    exact ⟨Pi.single i 1,fun h' => (hi h').elim,Pi.single_eq_same _ _,
      fun j hj => le_of_eq (of_not_not fun e => hj (Pi.single_eq_of_ne e _))⟩
  choose v hv he hj using hh
  let a : alg F P := ⟨Matrix.of fun j i => v i j,fun j i => hj i j⟩
  have ha : diagonalHom (alg F P) le_rfl (a-1) = 0 := by
    rw [map_sub,map_one,sub_eq_zero]
    exact funext he
  have hu : IsUnit a := by simpa using (nilpotent _ _ ha).isUnit_add_one
  refine ⟨hu.unit,?_,?_⟩
  · unfold unipotent
    rw [radical _ le_rfl,RingHom.mem_ker]
    exact ha
  · have hs : (coord F (pivots H)).map (act hu.unit).toLinearMap ≤ H := by
      rintro _ ⟨x,hx,rfl⟩
      change a.val *ᵥ x ∈ H
      have eq : a.val *ᵥ x = ∑ i, x i • v i := by
        ext j
        simp [Matrix.mulVec,dotProduct,a,Finset.sum_apply,mul_comm]
      rw [eq]
      apply H.sum_mem
      intro i _
      by_cases hi : i ∈ pivots H
      · exact H.smul_mem _ (hv i hi)
      · rw [show x i = 0 from hx i hi,zero_smul]
        exact H.zero_mem
    apply Submodule.eq_of_le_of_finrank_eq hs
    refine (Submodule.finrank_mono hs).antisymm ?_
    rw [LinearEquiv.finrank_map_eq, coord_dim]
    exact pivot_dim H

theorem matching (U : Finset P) (A : (alg F P)ˣ)
    (h : IsCompl (coord F U) ((coord F U).map (act A).toLinearMap)) :
    ∃ f : U ≃ ↥(Uᶜ), ∀ i, (f i).val < i.val := by
  classical
  let t : U → Finset ↥(Uᶜ) := fun i => {j : ↥(Uᶜ) | j.val < i.val}
  have hall (S : Finset U) : S.card ≤ (S.biUnion t).card := by
    let W := S.map (Function.Embedding.subtype fun i => i ∈ U)
    let K := (S.biUnion t).map (Function.Embedding.subtype fun j => j ∈ Uᶜ)
    have hm : coord F W ≤ coord F U := by
      intro v hv i hi
      apply hv
      rintro h'
      obtain ⟨j,_,rfl⟩ := mem_map.mp h'
      exact hi j.property
    have hd := h.disjoint.mono_right (Submodule.map_mono (f := (act A).toLinearMap) hm)
    have hs : coord F U ⊔ (coord F W).map (act A).toLinearMap ≤ coord F (U ∪ K) := by
      apply sup_le
      · exact fun _ hv i hi => hv i (fun hi' => hi (mem_union_left _ hi'))
      · rintro _ ⟨v,hv,rfl⟩ i hi
        obtain ⟨hiu,hik⟩ := not_or.mp (mt mem_union.mpr hi)
        by_contra he
        change ∑ j, A.val.val i j * v j ≠ 0 at he
        obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero he
        have hjw : j ∈ W := of_not_not fun h' => right_ne_zero_of_mul hj (hv j h')
        obtain ⟨k,hk,rfl⟩ := mem_map.mp hjw
        apply hik
        refine mem_map.mpr ⟨⟨i,mem_compl.mpr hiu⟩,mem_biUnion.mpr ⟨k,hk,?_⟩,rfl⟩
        exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (A.val.property i _ (left_ne_zero_of_mul hj))
          (fun e => hiu ((show i = k.val from e).symm ▸ k.property))⟩
    have hm' := Submodule.finrank_mono hs
    rw [pairrank hd,LinearEquiv.finrank_map_eq,coord_dim,coord_dim,coord_dim] at hm'
    have hk : K.card = (S.biUnion t).card := card_map _
    have hw : W.card = S.card := card_map _
    have hb := card_union_le U K
    omega
  obtain ⟨f,hf,hf'⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
  have hu := Submodule.finrank_sup_add_finrank_inf_eq (coord F U) ((coord F U).map (act A).toLinearMap)
  rw [h.sup_eq_top,h.inf_eq_bot,finrank_top,finrank_bot,finrank_pi,LinearEquiv.finrank_map_eq,
    coord_dim] at hu
  have he : Fintype.card ↥U = Fintype.card ↥(Uᶜ) := by
    rw [Fintype.card_coe,Fintype.card_coe,card_compl]
    omega
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,he⟩),
    fun i => (mem_filter.mp (hf' i)).2⟩

theorem act_mul (u v : (alg F P)ˣ) (x : P → F) :
    act (u*v) x = act u (act v x) := (Matrix.mulVec_mulVec _ _ _).symm

theorem act_one (x : P → F) : act (1 : (alg F P)ˣ) x = x := Matrix.one_mulVec _

theorem conjugate_rank_le (H : Submodule F (P → F)) (u : (alg F P)ˣ) :
    finrank F (cut F H) ≤ finrank F (cut F (H.map (act u).toLinearMap)) := by
  let a := u.val.val
  let b := (↑u⁻¹ : alg F P).val
  have he : b*a = 1 := congrArg Subtype.val u.inv_mul
  let f := (LinearMap.mulLeft F a).comp (LinearMap.mulRight F b)
  have hi : Function.Injective f := by
    intro x y h
    change a*(x*b) = a*(y*b) at h
    have e := congrArg (fun z => b*z*a) h
    simpa only [← mul_assoc, he,one_mul, mul_assoc x b a, mul_assoc y b a,mul_one] using e
  have hs : (cut F H).toSubmodule.map f ≤ (cut F (H.map (act u).toLinearMap)).toSubmodule := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨(alg F P).mul_mem u.val.property ((alg F P).mul_mem hx.1 (↑u⁻¹ : alg F P).property),?_⟩
    rintro _ ⟨v,hv,rfl⟩
    change (a*(x*b)) *ᵥ (a *ᵥ v) ∈ H.map (act u).toLinearMap
    refine ⟨_,hx.2 v hv,?_⟩
    change a *ᵥ (x *ᵥ v) = _
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec v b a,he,one_mulVec]
  exact (Submodule.equivMapOfInjective f hi _).finrank_eq.trans_le (Submodule.finrank_mono hs)

theorem conjugate_rank (H : Submodule F (P → F)) (u : (alg F P)ˣ) :
    finrank F (cut F (H.map (act u).toLinearMap)) = finrank F (cut F H) := by
  refine le_antisymm ?_ (conjugate_rank_le H u)
  have h := conjugate_rank_le (H.map (act u).toLinearMap) u⁻¹
  have he : (act u⁻¹).toLinearMap.comp (act u).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change act u⁻¹ (act u x) = x
    rw [← act_mul,inv_mul_cancel,act_one]
  rwa [← Submodule.map_comp,he,Submodule.map_id] at h

theorem conjugate_matching (U : Finset P) (A u : (alg F P)ˣ)
    (h : IsCompl ((coord F U).map (act u).toLinearMap)
      (((coord F U).map (act u).toLinearMap).map (act A).toLinearMap)) :
    ∃ f : U ≃ ↥(Uᶜ), ∀ i, (f i).val < i.val := by
  apply matching U (u⁻¹*A*u)
  have h' := h.map (Submodule.orderIsoMapComap (act u⁻¹))
  change IsCompl (((coord F U).map (act u).toLinearMap).map (act u⁻¹).toLinearMap)
    ((((coord F U).map (act u).toLinearMap).map (act A).toLinearMap).map (act u⁻¹).toLinearMap) at h'
  have he : (act u⁻¹).toLinearMap.comp (act u).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change act u⁻¹ (act u x) = x
    rw [← act_mul,inv_mul_cancel,act_one]
  have hf : ((act u⁻¹).toLinearMap.comp (act A).toLinearMap).comp (act u).toLinearMap =
      (act (u⁻¹*A*u)).toLinearMap := by
    apply LinearMap.ext
    intro x
    change act u⁻¹ (act A (act u x)) = act (u⁻¹*A*u) x
    rw [act_mul,act_mul]
  rwa [← Submodule.map_comp,he,Submodule.map_id,← Submodule.map_comp,← Submodule.map_comp,hf] at h'

theorem alg_dim (F : Type) [Field F] :
    finrank F (alg F P) = count (P := P) (· ≤ ·) := rank F _

theorem cut_dim (F : Type) [Field F] (U : Finset P) :
    finrank F (cut F (coord F U)) = count (retained U) := by
  change finrank F (cut F (coord F U)).toSubmodule = _
  rw [cut_pattern, rank]


end InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Incidence

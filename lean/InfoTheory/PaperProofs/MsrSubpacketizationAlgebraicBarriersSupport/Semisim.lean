module
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Stabilizer
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section

/-! Universal two-half contraction, using the two-sided structure of the
regular module instead of splitting the field. -/
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Semisim
open Module Submodule

variable {F V R : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring R] [Algebra F R] [FiniteDimensional F R]
    (ρ : R →ₐ[F] Module.End F V) (H J : Submodule F V)

def block : Submodule F R := (sends H J).comap ρ.toLinearMap

def stab : Subalgebra F R where
  __ := block ρ H H
  one_mem' := by intro x hx; change ρ 1 x ∈ H; simpa using hx
  mul_mem' := by
    intro x y (hx : x ∈ block ρ H H) (hy : y ∈ block ρ H H) v hv
    change ρ (x*y) v ∈ H
    rw [map_mul]
    exact hx _ (hy v hv)
  algebraMap_mem' := by
    intro a v hv
    change ρ (algebraMap F R a) v ∈ H
    rw [AlgHom.commutes]
    exact H.smul_mem _ hv

abbrev ann := block ρ H ⊥
abbrev img := block ρ ⊤ H
abbrev corner := ann ρ H ⊓ img ρ H

def projects : Prop := ∃ p : R, (∀ v ∈ H, ρ p v = v) ∧ (∀ v ∈ J, ρ p v = 0)

def ss (F R : Type) [Field F] [Ring R] [Algebra F R] :=
  finrank F R - finrank F ((Ring.jacobson R).restrictScalars F)

def theta : ℝ := Real.log 2 / (2 * Real.log (3/2))

def potential (F R : Type) [Field F] [Ring R] [Algebra F R] :=
  (finrank F R : ℝ) ^ theta * (ss F R : ℝ) ^ (1-theta)

variable (T : Rˣ) (ht : H.map (ρ ↑T) = J) (W : Submodule F V)

omit [FiniteDimensional F R] in
theorem backwards (ht : H.map (ρ ↑T) = J) :
    J.map (ρ ↑(T⁻¹)) = H := by
  rw [← ht, ← Submodule.map_comp]
  change H.map (ρ ↑(T⁻¹) * ρ ↑T) = H
  rw [← map_mul, T.inv_mul, map_one]
  exact Submodule.map_id _

include ht in
theorem postLe : finrank F (block ρ W H) ≤ finrank F (block ρ W J) := by
  let f := LinearMap.mulLeft F (↑T : R)
  have hf : Function.Injective f := fun x y h => T.isUnit.mul_right_inj.mp h
  have h : (block ρ W H).map f ≤ block ρ W J := by
    rintro _ ⟨x,hx,rfl⟩ v hv
    change ρ (↑T * x) v ∈ J
    rw [map_mul, ← ht]
    exact ⟨_, hx v hv, rfl⟩
  exact (Submodule.equivMapOfInjective f hf _).finrank_eq.trans_le (finrank_mono h)

include ht in
theorem preLe : finrank F (block ρ J W) ≤ finrank F (block ρ H W) := by
  let f := LinearMap.mulRight F (↑T : R)
  have hf : Function.Injective f := fun x y h => T.isUnit.mul_left_inj.mp h
  have h : (block ρ J W).map f ≤ block ρ H W := by
    rintro _ ⟨x,hx,rfl⟩ v hv
    change ρ (x * ↑T) v ∈ W
    rw [map_mul]
    exact hx _ (ht ▸ (show ρ ↑T v ∈ H.map (ρ ↑T) from ⟨v, hv, rfl⟩))
  exact (Submodule.equivMapOfInjective f hf _).finrank_eq.trans_le (finrank_mono h)

include ht in
theorem post : finrank F (block ρ W H) = finrank F (block ρ W J) :=
  le_antisymm (postLe ρ H J T ht W) (postLe ρ J H T⁻¹ (backwards ρ H J T ht) W)

include ht in
theorem pre : finrank F (block ρ H W) = finrank F (block ρ J W) :=
  le_antisymm (preLe ρ J H T⁻¹ (backwards ρ H J T ht) W) (preLe ρ H J T ht W)

variable (hf : Function.Injective ρ) (hc : IsCompl H J)
include hc

omit [FiniteDimensional F R] in
theorem cross : block ρ W H ⊓ block ρ W J = ann ρ W := by
  unfold ann block
  rw [← Submodule.comap_inf, sends_inf_right, hc.inf_eq_bot]

omit [FiniteDimensional F R] in
theorem cross' : block ρ H W ⊓ block ρ J W = img ρ W := by
  unfold img block
  rw [← Submodule.comap_inf, sends_inf_left, hc.sup_eq_top]

include hf in
omit [FiniteDimensional F R] in
theorem joint : Disjoint (ann ρ H) (ann ρ J) ∧ Disjoint (img ρ H) (img ρ J) := by
  have zero : block ρ ⊤ ⊥ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    apply (show x = 0 → x ∈ (⊥ : Submodule F R) from fun a => a)
    apply hf
    rw [map_zero]
    exact LinearMap.ext fun v => hx v mem_top
  exact ⟨disjoint_iff.mpr ((cross' ρ H J ⊥ hc).trans zero),
    disjoint_iff.mpr ((cross ρ H J ⊤ hc).trans zero)⟩

include ht in
theorem upper :
    2 * finrank F (stab ρ H) ≤ finrank F R + finrank F (ann ρ H) ∧
    2 * finrank F (stab ρ H) ≤ finrank F R + finrank F (img ρ H) := by
  change 2 * finrank F (block ρ H H) ≤ _ ∧ 2 * finrank F (block ρ H H) ≤ _
  have p := Submodule.finrank_sup_add_finrank_inf_eq (block ρ H H) (block ρ H J)
  have q := Submodule.finrank_sup_add_finrank_inf_eq (block ρ H H) (block ρ J H)
  rw [cross ρ H J H hc, ← post ρ H J T ht H] at p
  rw [cross' ρ H J H hc, ← pre ρ H J T ht H] at q
  have h := Submodule.finrank_le (block ρ H H ⊔ block ρ H J : Submodule F R)
  have k := Submodule.finrank_le (block ρ H H ⊔ block ρ J H : Submodule F R)
  omega

def annA : Submodule R R where
  __ := (ann ρ H).toAddSubmonoid
  smul_mem' := by
    intro x y hy v hv
    change ρ (x*y) v = 0
    rw [map_mul, mul_apply_eq_comp, show ρ y v = 0 from hy v hv, map_zero]

omit hc [FiniteDimensional F R] in
theorem splitter [IsSemisimpleRing R] (hd : Disjoint (ann ρ H) (ann ρ J)) :
    ∃ e : R, (∀ x ∈ ann ρ H, x * e = x) ∧ (∀ y ∈ ann ρ J, y * e = 0) := by
  let f := (annA ρ H).subtype.coprod (annA ρ J).subtype
  let g := (annA ρ H).subtype.comp (LinearMap.fst R (annA ρ H) (annA ρ J))
  have h : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨x,y⟩ (he : x.val + y.val = 0)
    have hz : x.val = 0 := Submodule.disjoint_def.mp hd _ x.property
      (by rw [eq_neg_of_add_eq_zero_left he]; exact (ann ρ J).neg_mem y.property)
    rw [hz, zero_add] at he
    exact Prod.ext (Subtype.ext hz) (Subtype.ext he)
  obtain ⟨a,ha⟩ := IsSemisimpleModule.extension_property f h g
  have hm (x : R) : x * a 1 = a x := by simpa using (a.map_smul x (1 : R)).symm
  refine ⟨a 1, fun x hx => ?_, fun y hy => ?_⟩
  · rw [hm]; nth_rw 1 [← add_zero x]
    exact LinearMap.congr_fun ha (⟨x,hx⟩,0)
  · rw [hm, ← zero_add y]
    exact LinearMap.congr_fun ha (0,⟨y,hy⟩)

omit hc [FiniteDimensional F R] in
theorem img_mul (x : R) (hx : x ∈ img ρ H) (y : R) : x * y ∈ img ρ H := by
  intro v _
  change ρ (x*y) v ∈ H
  rw [map_mul]
  exact hx _ mem_top

omit hc [FiniteDimensional F R] in
theorem distribute [IsSemisimpleRing R] (hd : Disjoint (ann ρ H) (ann ρ J))
    (K : Submodule F R) (hK : ∀ x ∈ K, ∀ y, x * y ∈ K) :
    (ann ρ H ⊔ ann ρ J) ⊓ K = (ann ρ H ⊓ K) ⊔ (ann ρ J ⊓ K) := by
  obtain ⟨e,he,hf'⟩ := splitter ρ H J hd
  refine le_antisymm ?_ (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
  rintro z ⟨hz,hz'⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp hz
  have hk := hK _ hz' e
  rw [add_mul, he x hx, hf' y hy, add_zero] at hk
  exact mem_sup.mpr ⟨x,⟨hx,hk⟩,y,⟨hy,by simpa using K.sub_mem hz' hk⟩,rfl⟩

omit [FiniteDimensional F R] in
theorem distribute' :
    ann ρ W ⊓ (img ρ H ⊔ img ρ J) = (ann ρ W ⊓ img ρ H) ⊔ (ann ρ W ⊓ img ρ J) := by
  refine le_antisymm ?_ (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
  rintro z ⟨hz,hz'⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp hz'
  have he (v : V) (hv : v ∈ W) : ρ x v + ρ y v = 0 := by
    have eq : ρ (x+y) v = 0 := hz v hv
    rwa [map_add, LinearMap.add_apply] at eq
  have hz₁ (v : V) (hv : v ∈ W) : ρ x v = 0 :=
    Submodule.disjoint_def.mp hc.disjoint _ (hx v mem_top)
      (by rw [eq_neg_of_add_eq_zero_left (he v hv)]; exact J.neg_mem (hy v mem_top))
  exact mem_sup.mpr ⟨x,⟨hz₁,hx⟩,y,⟨fun v hv => by
    have h := he v hv
    rwa [hz₁ v hv, zero_add] at h, hy⟩,rfl⟩


omit hc in
include ht in
theorem cornerPostLe : finrank F ↥(ann ρ W ⊓ img ρ H) ≤ finrank F ↥(ann ρ W ⊓ img ρ J) := by
  let f := LinearMap.mulLeft F (↑T : R)
  have hf' : Function.Injective f := fun x y h => T.isUnit.mul_right_inj.mp h
  have h : (ann ρ W ⊓ img ρ H : Submodule F R).map f ≤ ann ρ W ⊓ img ρ J := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨(annA ρ W).smul_mem (↑T : R) hx.1, ?_⟩
    intro v hv
    change ρ (↑T * x) v ∈ J
    rw [map_mul, ← ht]
    exact ⟨_, hx.2 v hv, rfl⟩
  exact (Submodule.equivMapOfInjective f hf' _).finrank_eq.trans_le (finrank_mono h)

omit hc in
include ht in
theorem cornerPreLe : finrank F ↥(ann ρ J ⊓ img ρ W) ≤ finrank F ↥(ann ρ H ⊓ img ρ W) := by
  let f := LinearMap.mulRight F (↑T : R)
  have hf' : Function.Injective f := fun x y h => T.isUnit.mul_left_inj.mp h
  have h : (ann ρ J ⊓ img ρ W : Submodule F R).map f ≤ ann ρ H ⊓ img ρ W := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨?_,img_mul ρ W x hx.2 ↑T⟩
    intro v hv
    change ρ (x * ↑T) v = 0
    rw [map_mul]
    exact hx.1 _ (ht ▸ (show ρ ↑T v ∈ H.map (ρ ↑T) from ⟨v, hv, rfl⟩))
  exact (Submodule.equivMapOfInjective f hf' _).finrank_eq.trans_le (finrank_mono h)

omit hc in
theorem pairrank {U W : Submodule F R} (hd : Disjoint U W) :
    finrank F ↥(U ⊔ W) = finrank F U + finrank F W := by
  have e := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [hd.eq_bot, finrank_bot, Nat.add_zero] at e
  exact e

include hf ht in
theorem ranks [IsSemisimpleRing R] :
    finrank F ↥(ann ρ H ⊔ ann ρ J) = 2 * finrank F (ann ρ H) ∧
    finrank F ↥(img ρ H ⊔ img ρ J) = 2 * finrank F (img ρ H) ∧
    finrank F ↥((ann ρ H ⊔ ann ρ J) ⊓ (img ρ H ⊔ img ρ J)) = 4 * finrank F (corner ρ H) := by
  obtain ⟨ha,hi⟩ := joint ρ H J hf hc
  refine ⟨?_,?_,?_⟩
  · rw [pairrank ha, two_mul]
    exact congrArg (_ + ·) (pre ρ H J T ht ⊥).symm
  · rw [pairrank hi, two_mul]
    exact congrArg (_ + ·) (post ρ H J T ht ⊤).symm
  · have hm : ∀ x ∈ (img ρ H ⊔ img ρ J : Submodule F R), ∀ y, x * y ∈ (img ρ H ⊔ img ρ J : Submodule F R) := by
      intro x hx y
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hx
      rw [add_mul]
      exact mem_sup.mpr ⟨_,img_mul ρ H u hu y,_,img_mul ρ J v hv y,rfl⟩
    have hs (W : Submodule F V) :
        finrank F ↥(ann ρ W ⊓ (img ρ H ⊔ img ρ J)) = 2 * finrank F ↥(ann ρ W ⊓ img ρ H) := by
      rw [distribute' ρ H J W hc, pairrank (hi.mono inf_le_right inf_le_right), two_mul]
      exact congrArg (_ + ·) (le_antisymm (cornerPostLe ρ J H T⁻¹ (backwards ρ H J T ht) W)
        (cornerPostLe ρ H J T ht W))
    have he := le_antisymm (cornerPreLe ρ H J T ht H)
      (cornerPreLe ρ J H T⁻¹ (backwards ρ H J T ht) H)
    rw [distribute ρ H J ha _ hm, pairrank (ha.mono inf_le_left inf_le_left), hs, hs, he]
    unfold corner
    omega

include hf ht in
theorem linear_bound [IsSemisimpleRing R] :
    4 * finrank F (stab ρ H) ≤ 3 * finrank F R ∧
    8 * finrank F (stab ρ H) ≤ 5 * finrank F R + 4 * finrank F (corner ρ H) ∧
    (4 * finrank F (stab ρ H) = 3 * finrank F R → projects ρ H J) := by
  obtain ⟨ha,hi,hc'⟩ := ranks ρ H J T ht hf hc
  obtain ⟨hp,hq⟩ := upper ρ H J T ht hc
  let U : Submodule F R := ann ρ H ⊔ ann ρ J
  let W : Submodule F R := img ρ H ⊔ img ρ J
  have hm := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hu := Submodule.finrank_le U
  have hw := Submodule.finrank_le (U ⊔ W : Submodule F R)
  change finrank F U = _ at ha
  change finrank F W = _ at hi
  change finrank F ↥(U ⊓ W) = _ at hc'
  refine ⟨by omega,by omega,fun he => ?_⟩
  have hu' : U = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  obtain ⟨x,hx,p,hp',he'⟩ := mem_sup.mp (show 1 ∈ U by rw [hu']; exact mem_top)
  refine ⟨p,fun v hv => ?_,fun v hv => hp' v hv⟩
  have h := LinearMap.congr_fun (congrArg ρ he') v
  rwa [map_add, LinearMap.add_apply, show ρ x v = 0 from hx v hv, zero_add,
    map_one, one_apply_eq_self] at h

omit hc

def rad : Submodule F R :=
  ((Ring.jacobson (stab ρ H)).restrictScalars F).map (stab ρ H).val.toLinearMap

omit [FiniteDimensional F R] in
theorem ss_eq : ss F (stab ρ H) = finrank F (stab ρ H) - finrank F (rad ρ H) := by
  unfold ss rad
  rw [← (Submodule.equivMapOfInjective (stab ρ H).val.toLinearMap Subtype.val_injective
    ((Ring.jacobson (stab ρ H)).restrictScalars F)).finrank_eq]

omit [FiniteDimensional F R] in
theorem ann_stab : ann ρ H ≤ (stab ρ H).toSubmodule :=
  fun _ hx v hv => show ρ _ v ∈ H by rw [show ρ _ v = 0 from hx v hv]; exact H.zero_mem

omit [FiniteDimensional F R] in
theorem img_stab : img ρ H ≤ (stab ρ H).toSubmodule := fun _ hx v _ => hx v mem_top

omit [FiniteDimensional F R] in
include hf in
theorem rad_lower : corner ρ H ≤ rad ρ H := by
  intro x hx
  let X : stab ρ H := ⟨x,ann_stab ρ H hx.1⟩
  refine ⟨X,?_,rfl⟩
  change X ∈ Ring.jacobson _
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  have hz : X * y * X = 0 := by
    apply Subtype.ext
    change x * y.val * x = 0
    apply hf
    rw [map_mul, map_mul, map_zero]
    exact LinearMap.ext fun v => hx.1 _ (y.property _ (hx.2 v mem_top))
  refine ⟨1 - y*X,?_⟩
  rw [Ideal.mem_bot, sub_eq_zero, mul_assoc, sub_mul, one_mul,
    ← mul_assoc, mul_assoc y X y, mul_assoc, hz]
  simp

omit [FiniteDimensional F R] in
theorem regular [IsSemisimpleRing R] (x : R) : ∃ y : R, x * y * x = x := by
  let f := LinearMap.mulRight R x
  obtain ⟨g,hg⟩ := IsSemisimpleModule.lifting_property f.rangeRestrict
    f.surjective_rangeRestrict LinearMap.id
  obtain ⟨h,hh⟩ := IsSemisimpleModule.extension_property f.range.subtype
    f.range.subtype_injective g
  let X := f.rangeRestrict 1
  have he : X.val = x := one_mul _
  have hm : x * h 1 = h x := by simpa using (h.map_smul x (1 : R)).symm
  have he' : h x = g X := by rw [← he]; exact LinearMap.congr_fun hh X
  refine ⟨h 1,?_⟩
  rw [hm, he']
  exact (congrArg Subtype.val (LinearMap.congr_fun hg X)).trans he

omit [FiniteDimensional F R] in
theorem rad_regular_zero {x : R} (hx : x ∈ Ring.jacobson R)
    (y : R) (he : x * y * x = x) : x = 0 := by
  rw [← Ideal.jacobson_bot] at hx
  obtain ⟨z,hz⟩ := Ideal.mem_jacobson_iff.mp hx (-y)
  rw [Ideal.mem_bot, sub_eq_zero, mul_neg, neg_mul] at hz
  have e := congrArg (fun t => t * y * x) hz
  change (-(z*y*x)+z)*y*x = 1*y*x at e
  rw [one_mul, add_mul, add_mul, neg_mul, neg_mul, mul_assoc (z*y) x y,
    mul_assoc (z*y) (x*y) x, he, neg_add_cancel] at e
  rw [← he, mul_assoc, ← e, mul_zero]

omit [FiniteDimensional F R] in
include hf hc in
theorem proj_data (hp : projects ρ H J) :
    ∃ p q : R, p+q=1 ∧ p ∈ img ρ H ∧ p ∈ ann ρ J ∧ q ∈ img ρ J ∧ q ∈ ann ρ H ∧ p*p=p ∧ q*q=q := by
  obtain ⟨p,hp,hj⟩ := hp
  let q := 1-p
  have he : p+q = 1 := add_sub_cancel _ _
  have hq (v : V) : ρ q v = v - ρ p v := by simp [q]
  have hi : p ∈ img ρ H ∧ q ∈ img ρ J := by
    suffices hu : ∀ v, ρ p v ∈ H ∧ ρ q v ∈ J from
      ⟨fun v _ => (hu v).1,fun v _ => (hu v).2⟩
    intro v
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp (show v ∈ H ⊔ J by rw [hc.sup_eq_top]; exact mem_top)
    rw [hq, map_add, hp a ha, hj b hb, add_zero, add_sub_cancel_left]
    exact ⟨ha,hb⟩
  refine ⟨p,q,he,hi.1,hj,hi.2,fun v hv => ?_,?_,?_⟩
  · change ρ q v = 0
    rw [hq, hp v hv, sub_self]
  · apply hf
    rw [map_mul]
    exact LinearMap.ext fun v => hp _ (hi.1 v mem_top)
  · apply hf
    rw [map_mul]
    ext v
    change ρ q (ρ q v) = _
    rw [hq (ρ q v), hj (ρ q v) (hi.2 v mem_top), sub_zero]

include hf hc

omit [FiniteDimensional F R] in
theorem rad_exact [IsSemisimpleRing R] (hp : projects ρ H J) :
    rad ρ H = corner ρ H := by
  obtain ⟨p,q,he,hp',_,_,hq,hpp,hqq⟩ := proj_data ρ H J hf hc hp
  refine le_antisymm ?_ (rad_lower ρ H hf)
  rintro _ ⟨x,hx,rfl⟩
  change x ∈ Ring.jacobson (stab ρ H) at hx
  let P : stab ρ H := ⟨p,img_stab ρ H hp'⟩
  let Q : stab ρ H := ⟨q,ann_stab ρ H hq⟩
  have ep : x.val*p = 0 := by
    obtain ⟨y,hy⟩ := regular (x.val*p)
    have hz : x*P = 0 := by
      apply rad_regular_zero (Ideal.mul_mem_right P _ hx)
        (⟨p*y,img_stab ρ H (img_mul ρ H p hp' y)⟩ : stab ρ H)
      apply Subtype.ext
      change x.val*p*(p*y)*(x.val*p) = x.val*p
      rw [← mul_assoc (x.val*p) p y, mul_assoc x.val p p, hpp]
      exact hy
    exact congrArg Subtype.val hz
  have eq : q*x.val = 0 := by
    obtain ⟨y,hy⟩ := regular (q*x.val)
    have hz : Q*x = 0 := by
      apply rad_regular_zero (Ideal.mul_mem_left _ Q hx)
        (⟨y*q,ann_stab ρ H ((annA ρ H).smul_mem y hq)⟩ : stab ρ H)
      apply Subtype.ext
      change q*x.val*(y*q)*(q*x.val) = q*x.val
      rw [mul_assoc, ← mul_assoc (y*q) q, mul_assoc y q q, hqq, mul_assoc y q, ← mul_assoc (q*x.val) y (q*x.val)]
      exact hy
    exact congrArg Subtype.val hz
  change x.val ∈ corner ρ H
  constructor
  · have hh : x.val = x.val*q := by
      calc x.val = x.val*(p+q) := by rw [he,mul_one]
           _ = _ := by rw [mul_add,ep,zero_add]
    rw [hh]
    exact (annA ρ H).smul_mem x.val hq
  · have hh : x.val = p*x.val := by
      calc x.val = (p+q)*x.val := by rw [he,one_mul]
           _ = _ := by rw [add_mul,eq,add_zero]
    rw [hh]
    exact img_mul ρ H p hp' x.val

include ht in
theorem exact_ranks [IsSemisimpleRing R] (hp : projects ρ H J) :
    4 * finrank F (stab ρ H) = 3 * finrank F R ∧
    2 * ss F (stab ρ H) = finrank F R := by
  obtain ⟨p,q,he,hp',hj,hq',hq,_,_⟩ := proj_data ρ H J hf hc hp
  have hu : ann ρ H ⊔ ann ρ J = ⊤ := by
    apply top_unique
    intro x _
    exact mem_sup.mpr ⟨x*q,(annA ρ H).smul_mem x hq,x*p,(annA ρ J).smul_mem x hj,by
      rw [add_comm, ← mul_add, he, mul_one]⟩
  have hw : img ρ H ⊔ img ρ J = ⊤ := by
    apply top_unique
    intro x _
    exact mem_sup.mpr ⟨p*x,img_mul ρ H p hp' x,q*x,img_mul ρ J q hq' x,by
      rw [← add_mul, he, one_mul]⟩
  obtain ⟨ha,hi,hc'⟩ := ranks ρ H J T ht hf hc
  rw [hu,finrank_top] at ha
  rw [hw,finrank_top] at hi
  rw [hu,hw,inf_top_eq,finrank_top] at hc'
  rw [ss_eq,rad_exact ρ H J hf hc hp]
  have hm := Submodule.finrank_sup_add_finrank_inf_eq (ann ρ H) (img ρ H)
  change _ + finrank F (corner ρ H) = _ at hm
  have hk := Submodule.finrank_mono (sup_le (ann_stab ρ H) (img_stab ρ H))
  change _ ≤ finrank F (stab ρ H) at hk
  have hl := (linear_bound ρ H J T ht hf hc).1
  omega

omit hf hc
open Real

theorem theta_bounds : 3/4 < theta ∧ theta < 1 := by
  have h : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have hl : Real.log ((3/2)^3) < Real.log ((2:ℝ)^2) := Real.log_lt_log (by norm_num) (by norm_num)
  have hu : Real.log 2 < Real.log ((3/2:ℝ)^2) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow,Real.log_pow] at hl
  rw [Real.log_pow] at hu
  norm_num at hl hu
  unfold theta
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith

theorem theta_log : theta * Real.log (3/2) = Real.log 2 / 2 := by
  have h : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  unfold theta
  field_simp

theorem tangent {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : 4*b ≤ 3*a) (k : 4*(b+c) ≤ 5*a) :
    theta * Real.log (b/(3*a/4)) + (1-theta) * Real.log (c/(a/2)) ≤ 0 ∧
    (theta * Real.log (b/(3*a/4)) + (1-theta) * Real.log (c/(a/2)) = 0 → 4*b = 3*a) := by
  obtain ⟨ht,ht'⟩ := theta_bounds
  have he := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (show 0 < b/(3*a/4) by positivity)) (show 0 ≤ theta by linarith)
  have hf' := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (show 0 < c/(a/2) by positivity)) (show 0 ≤ 1-theta by linarith)
  have hd : a * (theta * (b/(3*a/4)-1) + (1-theta)*(c/(a/2)-1)) =
      (5*theta-3)/6 * (4*b-3*a) + (1-theta)/2 * (4*(b+c)-5*a) := by
    field_simp
    ring
  have hg : 0 < (5*theta-3)/6 := by linarith
  have hp := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (1-theta)/2 by linarith) (sub_nonpos.mpr k)
  have hx := mul_le_mul_of_nonneg_left (add_le_add he hf') ha.le
  rw [hd] at hx
  constructor
  · apply nonpos_of_mul_nonpos_right _ ha
    linarith only [hx,hp,mul_nonpos_of_nonneg_of_nonpos hg.le (sub_nonpos.mpr h)]
  · intro hz
    rw [hz,mul_zero] at hx
    exact h.antisymm (le_of_not_gt fun hl => by
      linarith only [hx,hp,mul_neg_of_pos_of_neg hg (sub_neg.mpr hl)])

theorem scalar_bound {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : 4*b ≤ 3*a) (k : 4*(b+c) ≤ 5*a) :
    b^theta * c^(1-theta) / a ≤ (2:ℝ)^(-(1/2:ℝ)) ∧
    (b^theta * c^(1-theta) / a = (2:ℝ)^(-(1/2:ℝ)) → 4*b = 3*a) ∧
    (4*b = 3*a → 2*c = a → b^theta * c^(1-theta) / a = (2:ℝ)^(-(1/2:ℝ))) := by
  obtain ⟨ht,ht'⟩ := theta_bounds
  have hp : 0 < (2:ℝ)^(-(1/2:ℝ)) := by positivity
  rcases hb.eq_or_lt with rfl | hb
  · rw [Real.zero_rpow (by linarith : theta ≠ 0), zero_mul,zero_div]
    exact ⟨hp.le,fun h' => (hp.ne h').elim,fun e => by linarith⟩
  rcases hc.eq_or_lt with rfl | hc
  · rw [Real.zero_rpow (by linarith : 1-theta ≠ 0), mul_zero,zero_div]
    exact ⟨hp.le,fun h' => (hp.ne h').elim,fun _ e => by linarith⟩
  have hb' : 0 < b^theta * c^(1-theta) / a := by positivity
  have hl : Real.log (b^theta * c^(1-theta) / a) - Real.log ((2:ℝ)^(-(1/2:ℝ))) =
      theta * Real.log (b/(3*a/4)) + (1-theta) * Real.log (c/(a/2)) := by
    rw [show 3*a/4 = 3/2*(a/2) by ring,
      Real.log_div (by positivity) ha.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hb,Real.log_rpow hc,Real.log_rpow (by norm_num),
      Real.log_div hb.ne' (by positivity),Real.log_div hc.ne' (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_div ha.ne' (by positivity)]
    linarith only [theta_log]
  obtain ⟨hl',he⟩ := tangent ha hb hc h k
  refine ⟨(Real.log_le_log_iff hb' hp).mp (sub_nonpos.mp (hl.trans_le hl')),
    fun e => he (hl.symm.trans (sub_eq_zero.mpr (congrArg _ e))),fun e f => ?_⟩
  apply (Real.log_injOn_pos hb' hp)
  apply sub_eq_zero.mp
  rw [hl,show 3*a/4 = b by linarith, show a/2 = c by linarith, div_self hb.ne',
    div_self hc.ne',Real.log_one,mul_zero,mul_zero,add_zero]

omit [FiniteDimensional F R] in
theorem potential_semisimple [IsSemisimpleRing R] :
    potential F R = (finrank F R : ℝ) := by
  unfold potential ss
  rw [IsSemisimpleRing.jacobson_eq_bot, Submodule.restrictScalars_bot, finrank_bot,
    Nat.sub_zero]
  by_cases h : finrank F R = 0
  · rw [h,Nat.cast_zero,Real.zero_rpow (show theta ≠ 0 by linarith [theta_bounds.1]),zero_mul]
  rw [← Real.rpow_add (by positivity), add_sub_cancel,Real.rpow_one]

theorem universal [IsSemisimpleRing R] [Nontrivial R]
    (hf : Function.Injective ρ) (hc : IsCompl H J)
    (T : Rˣ) (ht : H.map (ρ ↑T) = J) :
    potential F (stab ρ H) / potential F R ≤ (2:ℝ)^(-(1/2:ℝ)) ∧
    (potential F (stab ρ H) / potential F R = (2:ℝ)^(-(1/2:ℝ)) ↔ projects ρ H J) := by
  rw [potential_semisimple (R := R)]
  have hr : finrank F (corner ρ H) ≤ finrank F (rad ρ H) := finrank_mono (rad_lower ρ H hf)
  obtain ⟨hu,hk,he⟩ := linear_bound ρ H J T ht hf hc
  have hk' : 4*(finrank F (stab ρ H) + ss F (stab ρ H)) ≤ 5*finrank F R := by
    rw [ss_eq]
    omega
  have ha : 0 < (finrank F R : ℝ) := by exact_mod_cast (finrank_pos (R := F) (M := R))
  obtain ⟨h,g,f⟩ := scalar_bound ha (Nat.cast_nonneg (α := ℝ) (finrank F (stab ρ H)))
    (Nat.cast_nonneg (α := ℝ) (ss F (stab ρ H))) (by exact_mod_cast hu) (by exact_mod_cast hk')
  refine ⟨h,fun e => he (by exact_mod_cast g e),fun hp => ?_⟩
  obtain ⟨hb,hc'⟩ := exact_ranks ρ H J T ht hf hc hp
  exact f (by exact_mod_cast hb) (by exact_mod_cast hc')

end InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Semisim

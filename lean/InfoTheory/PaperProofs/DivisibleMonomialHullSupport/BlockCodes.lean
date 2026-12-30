module

public import InfoTheory.PaperProofs.DivisibleMonomialHullSupport.RowExposure
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace InfoTheory.PaperProofs.DivisibleMonomialHull.Exposure
open Finset Module
noncomputable section
open scoped Classical
variable {F B V E : Type*} [Field F] [Fintype F] [AddCommGroup B] [Module F B] [Fintype B]
  [AddCommGroup E] [Module F E] [Fintype E] [AddCommGroup V] [Module F V] [Fintype V]
  {h n t : ℕ}

theorem frame_count (hh : h ≤ finrank F E) :
    Fintype.card F ^ (h*(h-1)) ≤
      Fintype.card {x : Fin h → E // LinearIndependent F x} := by
  rw [← Nat.card_eq_fintype_card (α := {x : Fin h → E // LinearIndependent F x}),card_linearIndependent hh,mul_comm h,pow_mul]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have he : (Fintype.card F ^ (h-1))^h = ∏ _ : Fin h, Fintype.card F ^ (h-1) := by simp
  rw [he]
  refine prod_le_prod (fun i _ => ?_)
  have ht := i.isLt
  have hi := Nat.pow_le_pow_right (Fintype.card_pos (α := F)) (show i.val ≤ h-1 by omega)
  have hj := Nat.pow_le_pow_right (Fintype.card_pos (α := F)) hh
  have hk := Nat.mul_le_mul_left (Fintype.card F^(h-1)) hq
  rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ h)] at hk
  omega

omit [Fintype F] in
theorem extend_frame (hk : finrank F E = h+n) (x : Fin h → E) (hx : LinearIndependent F x) :
    ∃ b : Basis (Fin h ⊕ Fin n) F E, ∀ i, b (.inl i) = x i := by
  let U := Submodule.span F (Set.range x)
  obtain ⟨W,hW⟩ := Submodule.exists_isCompl U
  have hu : finrank F U = h := by
    simpa only [Fintype.card_fin] using finrank_eq_card_basis (Basis.span hx)
  have hw : finrank F W = n := by
    have := Submodule.finrank_add_eq_of_isCompl hW
    omega
  let b := (Basis.span hx).prod (Module.finBasisOfFinrankEq F W hw)
  refine ⟨b.map (U.prodEquivOfIsCompl W hW),fun i => ?_⟩
  simp [b]

omit [Fintype V] [Fintype F] in
theorem frame_equiv (hk : finrank F E = h+n) (x : Fin h → E) (hx : LinearIndependent F x) :
    ∃ L : ((Fin h → V) × (Fin n → V)) ≃ (E →ₗ[F] V),
      (∀ u v i, L (u,v) (x i) = u i) ∧ ∀ u v j, ∃ z, L (u,v) z = v j := by
  obtain ⟨b,hb⟩ := extend_frame hk x hx
  let L := (Equiv.sumArrowEquivProdArrow (Fin h) (Fin n) V).symm.trans
    (b.constr (M' := V) F).toEquiv
  refine ⟨L,(fun u v i => ?_),fun u v j => ⟨b (.inr j),?_⟩⟩
  rw [← hb]
  all_goals simp [L,Equiv.sumArrowEquivProdArrow]

variable [Fintype (E →ₗ[F] V)]
theorem fixed_frame (A : Tests F V) (hk : finrank F E = h+n)
    (x : Fin h → E) (hx : LinearIndependent F x)
    (P : (E →ₗ[F] V) → Prop) (hl : ∀ L, P L → ∀ i y, A.left (L (x i)) (L y) = 0)
    (hr : ∀ L, P L → ∀ i j, A.right (L (x i)) (L (x j)) = 0)
    (hb : bounded A t) (ht : n + 8*h + 4 ≤ t) :
    Fintype.card {L // P L} * Fintype.card F ^ (h*n+A.width*(h.choose 2)) ≤
      3^h * Fintype.card V^(h+n) := by
  obtain ⟨T,hT,hTv⟩ := frame_equiv (V := V) hk x hx
  apply le_trans _ (row_bound A hb ht)
  apply Nat.mul_le_mul_right
  rw [Fintype.card_subtype,card_filter,← Equiv.sum_comp T,Fintype.sum_prod_type]
  unfold count
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro v _
  by_cases h : P (T (u,v))
  · have hh : admissible A v _ u ⊥ ⊥ := by
      apply accept
      · intro i; simp
      · intro i; simp
      · intro i j
        obtain ⟨z,hz⟩ := hTv u v j
        simpa [hT,hz] using hl _ h i z
      · intro i j; simpa [hT] using hl _ h i (x j)
      intro i j; simpa [hT] using hr _ h i j
    rw [ite_eq_left h,ite_eq_left hh]
  rw [ite_eq_right h]
  omega

theorem union_multiplicity {J X : Type*} [Fintype X] [Fintype J]
    (P : X → Prop) (Q : J → X → Prop) (d q N : ℕ)
    (hm : ∀ x, P x → d ≤ Nat.card {j // Q j x})
    (hQ : ∀ j, Fintype.card {x // Q j x} * q ≤ N) :
    Fintype.card {x // P x} * d * q ≤ N * Fintype.card J := by
  have hh (x : X) : (if P x then 1 else 0 : ℕ)*d ≤ ∑ j, (if Q j x then 1 else 0 : ℕ) := by
    split
    next hp =>
      have hh' := hm x hp
      rw [one_mul]
      rwa [Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter] at hh'
    simp
  rw [Fintype.card_subtype,card_filter,sum_mul]
  refine (Nat.mul_le_mul_right _ (sum_le_sum fun x _ => hh x)).trans ?_
  rw [sum_comm,sum_mul]
  have hu (j : J) : (∑ x, (if Q j x then 1 else 0 : ℕ))*q ≤ N := by
    have h' := hQ j
    rwa [Fintype.card_subtype,card_filter] at h'
  simpa only [sum_const,smul_eq_mul,card_univ,mul_comm (Fintype.card J)] using
    sum_le_sum (s := univ) (fun j _ => hu j)

def Bad (A : Tests F V) (h : ℕ) (L : E →ₗ[F] V) :=
  ∃ H : Submodule F E, h ≤ finrank F H ∧
    (∀ x ∈ H, ∀ y, A.left (L x) (L y) = 0) ∧
    (∀ x ∈ H, ∀ y ∈ H, A.right (L x) (L y) = 0)

theorem kernel_estimate (A : Tests F V) (hk : finrank F E = h+n)
    (hb : bounded A t) (ht : n + 8*h + 4 ≤ t) :
    Fintype.card {L : E →ₗ[F] V // Bad A h L} *
      Fintype.card F ^ (h*(h-1)+(h*n+A.width*(h.choose 2))) ≤
      3^h * Fintype.card V^(h+n) * Fintype.card F^((h+n)*h) := by
  let J := {x : Fin h → E // LinearIndependent F x}
  let Q (x : J) (L : E →ₗ[F] V) :=
    (∀ i y, A.left (L (x.val i)) (L y) = 0) ∧
    (∀ i j, A.right (L (x.val i)) (L (x.val j)) = 0)
  have hm (L : E →ₗ[F] V) (hL : Bad A h L) :
      Fintype.card F^(h*(h-1)) ≤ Fintype.card {x : J // Q x L} := by
    obtain ⟨H,hH,hl,hr⟩ := hL
    let f (x : {x : Fin h → H // LinearIndependent F x}) : {x : J // Q x L} :=
      ⟨⟨H.subtype ∘ x.val,x.property.map' H.subtype (Submodule.ker_subtype H)⟩,
        fun i => hl _ (x.val i).property,
        fun i j => hr _ (x.val i).property _ (x.val j).property⟩
    apply (frame_count hH).trans
    apply Fintype.card_le_of_injective f
    intro x y e
    exact Subtype.ext (funext fun i => Subtype.ext
      (congrArg (fun z : {x : J // Q x L} => z.val.val i) e))
  rw [pow_add,← mul_assoc]
  refine (union_multiplicity (Bad A h) Q _ _ _ (fun L hL =>
    (hm L hL).trans_eq Nat.card_eq_fintype_card.symm) (fun j =>
    fixed_frame A hk j.val j.property (Q j) (fun _ h => h.1) (fun _ h => h.2) hb ht)).trans ?_
  apply Nat.mul_le_mul_left
  have hu := Fintype.card_subtype_le (fun x : Fin h → E => LinearIndependent F x)
  rw [Fintype.card_fun,Fintype.card_fin,Module.card_eq_pow_finrank (K := F) (V := E),
    hk,← pow_mul] at hu
  exact hu
end
end InfoTheory.PaperProofs.DivisibleMonomialHull.Exposure

namespace InfoTheory.PaperProofs.DivisibleMonomialHull.Exposure
open Finset Module
noncomputable section
open scoped Classical
variable {F V E I J : Type*} [Field F] [Fintype F] [AddCommGroup E] [Module F E] [Fintype E]
    [AddCommGroup V] [Module F V] [Fintype V] [Fintype I] [Fintype J] {h k n t : ℕ}

omit [Fintype F] in
theorem map_card [Fintype (E →ₗ[F] V)] (hk : finrank F E = k) :
    Fintype.card (E →ₗ[F] V) = Fintype.card V ^ k := by
  let b := Module.finBasisOfFinrankEq F E hk
  rw [Fintype.card_congr ((b.constr (M' := V) F).symm.toEquiv),Fintype.card_fun,Fintype.card_fin]

omit [Fintype F] [Fintype E] in
theorem kernel_zero [Fintype (E →ₗ[F] V)] (x : E) (hx : x ≠ 0) :
    Fintype.card {L : E →ₗ[F] V // L x = 0} * Fintype.card V ≤ Fintype.card (E →ₗ[F] V) := by
  obtain ⟨φ,_,hφ⟩ := LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule F E) →ₗ[F] F) (show x ∉ (⊥ : Submodule F E) from hx) 1
  let f (z : V) := φ.smulRight z
  have hh (L : E →ₗ[F] V) : Fintype.card {z // (L + f z) x = 0} ≤ 1 := by
    apply Fintype.card_le_one_iff.mpr
    intro u v
    have h := u.property.trans v.property.symm
    exact Subtype.ext (by simpa [f,hφ] using h)
  simpa only [mul_one] using translate_bound (fun L : E →ₗ[F] V => L x = 0) f 1 hh

theorem singular_bound [Fintype (E →ₗ[F] V)] (hk : finrank F E = k) :
    Fintype.card {L : E →ₗ[F] V // ¬ Function.Injective L} * Fintype.card V ≤
      Fintype.card (E →ₗ[F] V) * Fintype.card F ^ k := by
  rw [← hk,← Module.card_eq_pow_finrank (K := F) (V := E)]
  let W := {x : E // x ≠ 0}
  refine le_trans (union_cost _ (fun x : W => fun L : E →ₗ[F] V => L x = 0)
    _ _ ?_ (fun x => kernel_zero x.val x.property)) ?_
  · intro L hL
    by_contra! h
    apply hL
    intro x y he
    by_contra hn
    exact h ⟨x-y,sub_ne_zero.mpr hn⟩ (by simp [he])
  exact Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)

theorem flatten_bound [Fintype (E →ₗ[F] V)] (hk : finrank F E = k)
    (f : I → Dual F V) :
    Fintype.card {L : E →ₗ[F] V // ∃ i, f i ≠ 0 ∧ ∀ x, f i (L x) = 0} * Fintype.card F^k ≤
      Fintype.card (E →ₗ[F] V) * Fintype.card I := by
  refine union_cost _ (fun i => fun L : E →ₗ[F] V => f i ≠ 0 ∧ ∀ x, f i (L x) = 0)
    _ _ (fun _ h => h) ?_
  intro i
  by_cases hf : f i = 0
  · simp [hf]
  let W := LinearMap.ker (f i)
  let := Fintype.ofInjective (fun L : E →ₗ[F] W => (L : E → W))
    (fun _ _ e => LinearMap.ext (congrFun e))
  let g (L : {L : E →ₗ[F] V // f i ≠ 0 ∧ ∀ x, f i (L x) = 0}) :=
    L.val.codRestrict W L.property.2
  have hg : Function.Injective g := by
    intro L M h
    exact Subtype.ext (LinearMap.ext fun x => congrArg (fun z : E →ₗ[F] W => (z x).val) h)
  have hle := Fintype.card_le_of_injective g hg
  rw [map_card hk] at hle
  have hc : ∀ (P : (E →ₗ[F] V) → Prop) (a b : Fintype {z // P z}), @Fintype.card _ a = @Fintype.card _ b := fun P a b => congrArg _ (Subsingleton.elim a b)
  refine (Nat.mul_le_mul_right _ ((hc _ _ _).le.trans hle)).trans ?_
  rw [← mul_pow,map_card hk,Module.card_eq_pow_finrank (K := F) (V := W),
    ← pow_succ,show finrank F W + 1 = finrank F V from
      Dual.finrank_ker_add_one_of_ne_zero hf,Module.card_eq_pow_finrank (K := F) (V := V)]

theorem three_avoid {X : Type*} [Fintype X] (P Q R : X → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (hp : Fintype.card {x // P x} * 3 < Fintype.card X)
    (hq : Fintype.card {x // Q x} * 3 < Fintype.card X)
    (hr : Fintype.card {x // R x} * 3 < Fintype.card X) :
    ∃ x, ¬ P x ∧ ¬ Q x ∧ ¬ R x := by
  by_contra! h
  have hc : Fintype.card X ≤ Fintype.card {x // P x ∨ Q x ∨ R x} := by
    refine Fintype.card_le_of_injective (fun x => ⟨x,or_iff_not_imp_left.mpr
      (fun hn => or_iff_not_imp_left.mpr (h x hn))⟩) ?_
    exact fun _ _ e => congrArg (fun z : {x // P x ∨ Q x ∨ R x} => z.val) e
  have h1 := Fintype.card_subtype_or P (fun x => Q x ∨ R x)
  have h2 := Fintype.card_subtype_or Q R
  omega

theorem third_lt {X d c N : ℕ}
    (h : X*d ≤ N*c) (hc : 3*c < d) (hn : 0 < N) : X*3 < N := by
  apply Nat.lt_of_mul_lt_mul_right (a := d)
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ h).trans_lt (by
    rw [mul_assoc,mul_comm c]
    exact Nat.mul_lt_mul_of_pos_left hc hn)

theorem choose_map (hk : finrank F E = h+n) (A : J → Tests F V)
    (f : I → Dual F V) (D : ℕ) (hw : ∀ j, (A j).width = D)
    (hb : ∀ j, bounded (A j) t) (ht : n + 8*h + 4 ≤ t)
    (hS : 3 * Fintype.card F ^ (h+n) < Fintype.card V)
    (hF : 3 * Fintype.card I < Fintype.card F ^ (h+n))
    (hK : 3 * (3^h * Fintype.card F^((h+n)*h) * Fintype.card J) <
      Fintype.card F^(h*(h-1)+(h*n+D*(h.choose 2)))) :
    ∃ L : E →ₗ[F] V, Function.Injective L ∧
      (∀ i, f i ≠ 0 → ∃ x, f i (L x) ≠ 0) ∧ ∀ j, ¬ Bad (A j) h L := by
  let := Fintype.ofInjective (fun L : E →ₗ[F] V => (L : E → V))
    (fun _ _ h => LinearMap.ext (congrFun h))
  have hg := union_cost (fun L : E →ₗ[F] V => ∃ j, Bad (A j) h L)
    (fun j => Bad (A j) h) (Fintype.card F ^ (h*(h-1)+(h*n+D*(h.choose 2))))
    (3^h * Fintype.card V^(h+n) * Fintype.card F^((h+n)*h))
    (fun _ h => h) (fun j => by rw [← hw j]; exact kernel_estimate _ hk (hb j) ht)
  rw [← map_card (V := V) hk,mul_assoc,mul_assoc,mul_left_comm] at hg
  rw [mul_assoc (3^h)] at hK
  have hc := third_lt hg hK Fintype.card_pos
  obtain ⟨L,hL,hf,hg'⟩ := three_avoid (fun L : E →ₗ[F] V => ¬ Function.Injective L) (fun L => ∃ i, f i ≠ 0 ∧ ∀ x, f i (L x) = 0) (fun L => ∃ j, Bad (A j) h L) (third_lt (singular_bound (V := V) hk)
    hS Fintype.card_pos) (third_lt (flatten_bound hk f) hF Fintype.card_pos) hc
  push Not at hL hf hg'
  exact ⟨L,hL,hf,hg'⟩
end
end InfoTheory.PaperProofs.DivisibleMonomialHull.Exposure

namespace InfoTheory.PaperProofs.DivisibleMonomialHull.Exposure
open Finset Module
noncomputable section
open scoped Classical
variable {F I J E : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [Fintype J]
  [AddCommGroup E] [Module F E] [Fintype E]
  {C : Submodule F (I → F)} {h n t e d : ℕ} {σ : F ≃+* F}

def gram (e : ℕ) (C : Submodule F (I → F)) (v : I → Fˣ) (x y : C) :=
  form e (fun i => (v i : F)^(1+e)) x y

/-- The set of distinct weighted Gram forms on a seed code. -/
def grams (e : ℕ) (C : Submodule F (I → F)) : Finset (C → C → F) :=
  univ.image (gram e C)

theorem seed_gram (he : ∀ z, σ z = z^e) (hb : hMax e C < finrank F C)
    (j : grams e C) : Seed σ j.val := by
  obtain ⟨g,hg⟩ := j
  obtain ⟨v,_,rfl⟩ := mem_image.mp hg
  constructor
  · intro x y z; simp [gram,form,mul_add,add_mul,sum_add_distrib]
  · intro x y z; simp only [gram,form,Submodule.coe_add,Pi.add_apply,← he,map_add,
      mul_add,sum_add_distrib]
  · intro a x y
    simp only [gram,form,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl; intros; ring
  · intro a x y
    simp only [gram,form,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,mul_sum,
      ← he,map_mul]
    apply sum_congr rfl; intros; ring
  by_contra! h
  exact hb.ne ((hMax_eq_iff _ _).mpr ⟨v,fun x hx y hy => h ⟨x,hx⟩ ⟨y,hy⟩⟩)

def blocks (C : Submodule F (I → F)) (t : ℕ) :
    (Fin t → C) →ₗ[F] (Fin t × I → F) where
  toFun x j := (x j.1).val j.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype F] [DecidableEq F] [Fintype I] in
theorem blocks_inj : Function.Injective (blocks C t) :=
  fun _ _ h => funext fun j => Subtype.ext (funext fun i => congrFun h (j,i))

omit [Fintype F] [DecidableEq F] [Fintype I] in
theorem blocks_eff (hc : Effective C) : Effective (blocks C t).range := by
  intro j
  obtain ⟨x,hx,hxi⟩ := hc j.2
  exact ⟨_,⟨fun _ => ⟨x,hx⟩,rfl⟩,hxi⟩

omit [Fintype F] [DecidableEq F] [Fintype I] in
theorem blocks_proj (hc : Projective C) : Projective (blocks C t).range := by
  refine ⟨blocks_eff hc.1,?_⟩
  rintro ⟨i,j⟩ ⟨k,l⟩ hn ⟨a,ha⟩
  by_cases h : i = k
  · subst k
    exact hc.2 j l (fun he => hn (by rw [he]))
      ⟨a,fun x hx => ha _ ⟨fun _ => ⟨x,hx⟩,rfl⟩⟩
  obtain ⟨x,hx,hxj⟩ := hc.1 j
  have hh := ha _ ⟨Pi.single i (⟨x,hx⟩ : C),rfl⟩
  simp [blocks,Pi.single_eq_of_ne (Ne.symm h),hxj] at hh

abbrev Features (F J : Type*) [Field F] := J ⊕ (J × J × Fˣ)

def feat {V : Type*} [AddCommGroup V] [Module F V] (U : V →ₗ[F] (J → F)) :
    Features F J → Dual F V
  | .inl i => (LinearMap.proj i).comp U
  | .inr (i,j,a) => (LinearMap.proj i).comp U - (a:F) • (LinearMap.proj j).comp U

omit [Fintype F] [DecidableEq F] [Fintype J] [Fintype E] in
theorem preserve {V : Type*} [AddCommGroup V] [Module F V] (U : V →ₗ[F] (J → F))
    (L : E →ₗ[F] V) (h : ∀ i, feat U i ≠ 0 → ∃ x, feat U i (L x) ≠ 0)
    (he : Effective U.range) :
    Effective (U.comp L).range ∧ (Projective U.range → Projective (U.comp L).range) := by
  have he' : Effective (U.comp L).range := by
    intro i
    obtain ⟨_,⟨x,rfl⟩,hxi⟩ := he i
    have hne : feat U (.inl i) ≠ 0 := fun hh => hxi (LinearMap.congr_fun hh x)
    obtain ⟨y,hy⟩ := h _ hne
    exact ⟨_,⟨y,rfl⟩,hy⟩
  refine ⟨he',fun hp => ⟨he',?_⟩⟩
  rintro i j hn ⟨a,ha⟩
  have hne : feat U (.inr (i,j,a)) ≠ 0 := by
    intro hh
    apply hp.2 i j hn
    refine ⟨a,?_⟩
    rintro _ ⟨x,rfl⟩
    exact sub_eq_zero.mp (LinearMap.congr_fun hh x)
  obtain ⟨x,hx⟩ := h _ hne
  exact hx (sub_eq_zero.mpr (ha _ ⟨x,rfl⟩))

omit [Fintype F] [Fintype E] in
theorem blocks_dvd (hd : DivisibleBy C d) (L : E →ₗ[F] (Fin t → C)) :
    DivisibleBy ((blocks C t).comp L).range d := by
  rintro _ ⟨x,rfl⟩
  unfold wt
  rw [Fintype.sum_prod_type]
  exact dvd_sum fun i _ => hd _ (L x i).property

omit [Fintype E] in
theorem hull_flag (he : ∀ z, σ z = z^e) (hb : hMax e C < finrank F C)
    (L : E →ₗ[F] (Fin t → C)) (hi : Function.Injective L)
    (hh : h ≤ hMax e ((blocks C t).comp L).range) :
    ∃ j : Fin t → grams e C, Bad (tests (fun i => seed_gram he hb (j i))) h L := by
  let U := (blocks C t).comp L
  let D := U.range
  let T := LinearEquiv.ofInjective U (blocks_inj.comp hi)
  obtain ⟨v,hv⟩ := hMax_attained e D
  let a (i : Fin t) (r : I) := v (i,r)
  let j (i : Fin t) : grams e C := ⟨gram e C (a i),mem_image.mpr ⟨a i,mem_univ _,rfl⟩⟩
  let H := (scaledHull e D v).map T.symm.toLinearMap
  have hxy (x : E) (hx : x ∈ H) (y : E) :
      joint (fun i => (j i).val) (L x) (L y) = 0 := by
    obtain ⟨x,hx,rfl⟩ := hx
    obtain ⟨z,rfl⟩ := T.surjective x
    have ht := hx (U y) ⟨y,rfl⟩
    unfold form at ht
    rw [Fintype.sum_prod_type] at ht
    change joint _ (L (T.symm (T z))) _ = 0
    rw [T.symm_apply_apply]
    exact ht
  refine ⟨j,H,?_,?_,?_⟩
  · unfold H
    rw [LinearEquiv.finrank_map_eq,← hv]
    exact hh
  · intro x hx y
    change σ.symm (joint (fun i => (j i).val) (L x) (L y)) = 0
    rw [hxy _ hx,map_zero]
  intro x _ y hy
  change (if width σ = 2 then joint (fun i => (j i).val) (L y) (L x) else 0) = 0
  rw [hxy _ hy,ite_self]

theorem blocks_exist (he : ∀ z, σ z = z^e) (hb : hMax e C < finrank F C)
    (heff : Effective C) (hd : DivisibleBy C d)
    (ht : n + 8*h + 4 ≤ t)
    (hS : 3 * Fintype.card F ^ (h+n) < Fintype.card C ^ t)
    (hF : 3 * (t * Fintype.card I +
      t * Fintype.card I * (t * Fintype.card I * (Fintype.card F-1))) < Fintype.card F ^ (h+n))
    (hK : 3 * (3^h * Fintype.card F^((h+n)*h) * (grams e C).card^t) <
      Fintype.card F^(h*(h-1)+(h*n+width σ*(h.choose 2)))) :
    ∃ D : Submodule F (Fin t × I → F), Effective D ∧ DivisibleBy D d ∧
      finrank F D = h+n ∧ hMax e D < h ∧ (Projective C → Projective D) := by
  let A := fun j : Fin t → grams e C => tests (fun i => seed_gram he hb (j i))
  obtain ⟨L,hL,hf,hA⟩ := choose_map (F := F) (E := Fin (h+n) → F)
    (by rw [finrank_pi,Fintype.card_fin] : finrank F (Fin (h+n) → F) = h+n)
    A (feat (blocks C t)) (width σ) (fun _ => rfl) (fun _ => tests_bounded _) ht
    (by simpa only [Fintype.card_fun,Fintype.card_fin] using hS)
    (by simpa only [Features,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_units] using hF)
    (by simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using hK)
  obtain ⟨hd',hp⟩ := preserve _ L hf (blocks_eff heff)
  refine ⟨_,hd',blocks_dvd hd _,?_,?_,fun h => hp (blocks_proj h)⟩
  · rw [LinearMap.finrank_range_of_inj (show Function.Injective ((blocks C t).comp L) from blocks_inj.comp hL),finrank_pi,Fintype.card_fin]
  by_contra! hh
  obtain ⟨j,hj⟩ := hull_flag he hb L hL hh
  exact hA j hj
end
end InfoTheory.PaperProofs.DivisibleMonomialHull.Exposure

namespace InfoTheory.PaperProofs.DivisibleMonomialHull.Exposure
open Finset Module Real
noncomputable section
open scoped Classical
variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I]
  {C : Submodule F (I → F)} {h n t e d D k q N : ℕ} {σ : F ≃+* F}

def rate (q N : ℕ) := Real.log N / Real.log q
def leading (a : ℝ) (D k : ℕ) := Real.sqrt (2*a*k/D)
def offset (a : ℝ) := ⌈32*(1+a)⌉₊
def threshold (a : ℝ) (D k : ℕ) := ⌈leading a D k⌉₊ + offset a

theorem cutoff (a : ℝ) (ha : 0 ≤ a) (hD : D = 1 ∨ D = 2)
    (hk : 2*(offset a + 1) ≤ k) :
    1 ≤ threshold a D k ∧ threshold a D k ≤ k ∧
      (threshold a D k : ℝ) ≤ leading a D k + offset a + 1 ∧
      2*(threshold a D k : ℝ) + 1 + a*(k + 7*(threshold a D k : ℝ)+4) <
        (D : ℝ)*((threshold a D k : ℝ)*((threshold a D k : ℝ)-1)/2) := by
  let b := leading a D k
  let r := (threshold a D k : ℝ)
  have ho : 32*(1+a) ≤ (offset a : ℝ) := Nat.le_ceil _
  have hk' : 2*((offset a : ℝ) + 1) ≤ k := by exact_mod_cast hk
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hl : b + (offset a : ℝ) ≤ r := by
    unfold r threshold
    rw [Nat.cast_add]
    exact add_le_add_left (Nat.le_ceil _) _
  have hu : r ≤ b + (offset a : ℝ) + 1 := by
    unfold r threshold
    rw [Nat.cast_add]
    linarith [Nat.ceil_lt_add_one hb]
  have hs : (D : ℝ)*b^2 = 2*a*k := by
    have hpos : 0 < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    unfold b leading
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hpos.ne']
  have hb' : b ≤ (k:ℝ)/2 := by
    have hh := mul_nonneg (show 0 ≤ (k:ℝ)-8*a by linarith) (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    rcases hD with hD|hD <;> rw [hD] at hs <;> norm_num at hs <;> nlinarith [sq_nonneg b]
  have hr : 1 ≤ r := by linarith
  refine ⟨by unfold r at hr; exact_mod_cast hr,?_,hu,?_⟩
  · have hr' : r ≤ k := by linarith
    unfold r at hr'; exact_mod_cast hr'
  have hq : b^2 + 32*(1+a)*r ≤ r^2 := by
    nlinarith [mul_nonneg hb (show 0 ≤ r-b by linarith),
      mul_nonneg (show 0 ≤ r-b-32*(1+a) by linarith) (show 0 ≤ r by linarith)]
  change 2*r+1+a*(k+7*r+4) < D*(r*(r-1)/2)
  rcases hD with hD|hD <;> rw [hD] at hs ⊢ <;> norm_num at hs ⊢ <;>
    nlinarith [mul_nonneg ha (show 0 ≤ r-1 by linarith)]

theorem log_compare (hq : 3 < q) (hN : 0 < N) {u v : ℕ}
    (h : (u : ℝ) + rate q N*t < v) : q^u * N^t < q^v := by
  have hq' : (1:ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0:ℝ) < q := by linarith
  have hN0 : (0:ℝ) < N := by positivity
  have hl := Real.log_pos hq'
  have hh := mul_lt_mul_of_pos_right h hl
  unfold rate at hh
  rw [add_mul,mul_right_comm _ (t:ℝ),div_mul_cancel₀ _ hl.ne'] at hh
  have hr : (q:ℝ)^u * (N:ℝ)^t < (q:ℝ)^v := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity),Real.log_mul (by positivity)
      (by positivity),Real.log_pow,Real.log_pow,Real.log_pow]
    linarith
  exact_mod_cast hr

theorem union_exponent (hq : 3 < q) (hN : 0 < N) (hh : 1 ≤ h) (ht : t = h+n+7*h+4)
    (hb : 2*(h:ℝ)+1+rate q N*(↑(h+n) + 7*(h:ℝ)+4) < (D:ℝ)*(h*(h-1)/2)) :
    3*(3^h*q^((h+n)*h)*N^t) < q^(h*(h-1)+(h*n+D*h.choose 2)) := by
  have h1 : 3*(3^h*q^((h+n)*h)*N^t) = 3^(h+1)*q^((h+n)*h)*N^t := by
    rw [pow_succ]; ring
  rw [h1]
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left hq.le (h+1)))) ?_
  rw [← pow_add]
  apply log_compare hq hN
  rw [ht]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Nat.cast_sub hh,
    Nat.cast_choose_two] at hb ⊢
  linarith

theorem cube_lt (hk : 10 ≤ k) : k^3 < 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : 10*k ≤ k^2 := by nlinarith
    have h2 : 10*k^2 ≤ k^3 := by nlinarith [Nat.mul_le_mul_right (k^2) hk]
    rw [pow_succ (2:ℕ)]
    nlinarith

theorem poly_lt (hq : 3 < q) (hs : 10 ≤ k) {r : ℕ} (ht : t ≤ 9*k)
    (hk : 3*(9*r + (9*r)^2*q) ≤ k) :
    3 * (t*r + t*r*(t*r*(q-1))) < q^k := by
  have ht' : t*r ≤ 9*r*k := (Nat.mul_le_mul_right _ ht).trans_eq (by ring)
  have h1 : t*r ≤ 9*r*k^2 := ht'.trans (Nat.mul_le_mul_left _ (by nlinarith))
  have h2 : t*r*(t*r*(q-1)) ≤ (9*r)^2*q*k^2 := by
    refine (Nat.mul_le_mul ht' (Nat.mul_le_mul ht' (Nat.sub_le q 1))).trans_eq ?_
    ring
  calc
    _ ≤ 3*(9*r+(9*r)^2*q)*k^2 := by linarith
    _ ≤ k^3 := (Nat.mul_le_mul_right _ hk).trans_eq (by ring)
    _ < 2^k := cube_lt hs
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _

theorem rate_nonneg (hq : 3 < q) (hN : 0 < N) : 0 ≤ rate q N :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q)))

def start (q r N : ℕ) :=
  10 + 2*(offset (rate q N)+1) + 3*(9*r + (9*r)^2*q)

theorem gram_positive (e : ℕ) (C : Submodule F (I → F)) : 0 < (grams e C).card := by
  exact card_pos.mpr ⟨_,mem_image.mpr ⟨1,mem_univ _,rfl⟩⟩

theorem large_codes (he : ∀ z, σ z = z^e) (hq : 3 < Fintype.card F)
    (hb : hMax e C < finrank F C) (heff : Effective C) (hd : DivisibleBy C d)
    (hk : start (Fintype.card F) (Fintype.card I) (grams e C).card ≤ k) :
    let a := rate (Fintype.card F) (grams e C).card
    ∃ t ≤ 9*k, ∃ D : Submodule F (Fin t × I → F), Effective D ∧ DivisibleBy D d ∧
      finrank F D = k ∧ (hMax e D : ℝ) ≤ leading a (width σ) k + offset a + 1 ∧
      (Projective C → Projective D) := by
  intro a
  let h := threshold a (width σ) k
  let t := k + 7*h + 4
  have ha := rate_nonneg hq (gram_positive e C)
  unfold start at hk
  have hw : width σ = 1 ∨ width σ = 2 := by unfold width; split <;> simp
  obtain ⟨hh,hk',hu,hb'⟩ := cutoff a ha hw (show 2*(offset a+1) ≤ k by unfold a; omega)
  change h ≤ k at hk'
  have htk : t ≤ 9*k := by unfold t; omega
  have hS : 3*Fintype.card F^k < Fintype.card C ^ t := by
    have hdim : 1 ≤ finrank F C := by omega
    have hc : Fintype.card F ≤ Fintype.card C := by
      rw [Module.card_eq_pow_finrank (K := F) (V := C)]
      simpa using Nat.pow_le_pow_right (Fintype.card_pos (α := F)) hdim
    rw [mul_comm]
    exact (Nat.mul_lt_mul_of_pos_left hq (pow_pos Fintype.card_pos k)).trans_le (by
      rw [← pow_succ]
      exact (Nat.pow_le_pow_right Fintype.card_pos (show k+1 ≤ t by unfold t; omega)).trans
        (Nat.pow_le_pow_left hc _))
  have hF := poly_lt hq (by omega : 10 ≤ k) htk (r := Fintype.card I) (by omega)
  have hh' : h+(k-h) = k := by omega
  have hK := union_exponent (D := width σ) hq (gram_positive e C) hh
    (n := k-h) (t := t) (by change t = h+(k-h)+7*h+4; rw [hh']) (by
      change 2*(h:ℝ)+1+rate _ _*(↑(h+(k-h)) + 7*(h:ℝ)+4) < _
      rw [hh']; exact hb')
  obtain ⟨D,hE,hD,hkD,hmax,hP⟩ := blocks_exist he hb heff hd
    (n := k-h) (h := h) (t := t) (by unfold t; omega) (by rw [hh']; exact hS)
    (by rw [hh']; exact hF) hK
  exact ⟨t,htk,D,hE,hD,hkD.trans hh',(Nat.cast_le.mpr hmax.le).trans hu,hP⟩
end
end InfoTheory.PaperProofs.DivisibleMonomialHull.Exposure

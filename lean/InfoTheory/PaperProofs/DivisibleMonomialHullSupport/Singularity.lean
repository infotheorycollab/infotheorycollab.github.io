module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Tactic.Linarith
public import InfoTheory.PaperProofs.DivisibleMonomialHullSupport.Preliminaries
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace InfoTheory.PaperProofs.DivisibleMonomialHull
open Finset Module Matrix
noncomputable section
open scoped Classical

variable {F I : Type*} [Field F] [Fintype I]

def fixed (σ : F ≃+* F) : Subfield F :=
  RingHom.eqLocusField σ.toRingHom (RingHom.id _)

def twist (σ : F ≃+* F) (x : I → F) := fun i => σ (x i)

def sols (σ : F ≃+* F) (A B : Matrix I I F) : Submodule (fixed σ) (I → F) where
  carrier := {x | A *ᵥ x + B *ᵥ twist σ x = 0}
  zero_mem' := by simp [show twist σ (0 : I → F) = 0 by ext; simp [twist]]
  add_mem' := by
    intro x y hx hy
    have h : twist σ (x+y) = twist σ x + twist σ y := by ext; simp [twist]
    change A *ᵥ x + B *ᵥ twist σ x = 0 at hx
    change A *ᵥ y + B *ᵥ twist σ y = 0 at hy
    change A *ᵥ (x+y) + B *ᵥ twist σ (x+y) = 0
    rw [h,mulVec_add,mulVec_add,add_add_add_comm,hx,hy,add_zero]
  smul_mem' := by
    intro a x hx
    have ha : σ (a : F) = (a : F) := a.property
    have h : twist σ ((a : F) • x) = (a : F) • twist σ x := by ext; simp [twist,ha]
    change A *ᵥ x + B *ᵥ twist σ x = 0 at hx
    change A *ᵥ ((a : F) • x) + B *ᵥ twist σ ((a : F) • x) = 0
    rw [h,mulVec_smul,mulVec_smul,← smul_add,hx,smul_zero]

omit [Fintype I] in
/-- Descent by subtracting a normalized relation from its conjugate. -/
theorem descent {J : Type*} {σ : F ≃+* F} {v : J → I → F}
    (hli : LinearIndependent (fixed σ) v)
    (hσ : ∀ (s : Finset J) (a : J → F), ∑ i ∈ s, a i • v i = 0 →
      ∑ i ∈ s, σ (a i) • v i = 0) : LinearIndependent F v := by
  classical
  apply linearIndependent_iff'.mpr
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro a ha j hj
    by_contra hne
    let f := fun i => (a j)⁻¹ * a i
    have hfj : f j = 1 := inv_mul_cancel₀ hne
    have hf : ∑ i ∈ s, f i • v i = 0 := by
      simp only [f,mul_smul,← Finset.smul_sum,ha,smul_zero]
    let g := fun i => σ (f i) - f i
    have hj0 : g j = 0 := by simp [g,hfj]
    have hg : ∑ i ∈ s.erase j, g i • v i = 0 := by
      have hh := sum_erase_add _ (fun i => g i • v i) hj
      rw [hj0,zero_smul,add_zero] at hh
      rw [hh]
      simp only [g,sub_smul, sum_sub_distrib,hσ s f hf,hf,sub_self]
    have hg0 : ∀ i ∈ s, g i = 0 := by
      intro i hi
      by_cases hij : i = j
      · exact hij ▸ hj0
      exact ih _ (erase_ssubset hj) g hg i (mem_erase.mpr ⟨hij,hi⟩)
    let c : J → fixed σ := fun i => if hi : i ∈ s then
      ⟨f i,sub_eq_zero.mp (hg0 i hi)⟩ else 0
    have hc : ∑ i ∈ s, c i • v i = 0 := by
      refine Eq.trans (sum_congr rfl fun i hi => ?_) hf
      dsimp only [c]
      rw [dite_eq_left hi]
      rfl
    have h0 := congrArg Subtype.val ((linearIndependent_iff'.mp hli) s c hc j hj)
    simp [c,hj,hfj] at h0

theorem descent_sols {J : Type*} {σ : F ≃+* F} {A B : Matrix I I F}
    {U : Submodule F (I → F)} (hd : Disjoint A.mulVecLin.ker U)
    {v : J → I → F} (hv : ∀ j, v j ∈ sols σ A B) (hu : ∀ j, v j ∈ U)
    (hli : LinearIndependent (fixed σ) v) : LinearIndependent F v := by
  apply descent hli
  intro s a ha
  apply Submodule.disjoint_def.mp hd
  · have ht : (∑ i ∈ s, σ (a i) • twist σ (v i)) = 0 := by
      have h := congrArg (twist σ) ha
      ext j
      simpa [twist, Finset.sum_apply] using congrFun h j
    change A *ᵥ (∑ i ∈ s, σ (a i) • v i) = 0
    have hsum : ∑ i ∈ s, σ (a i) • (A *ᵥ v i + B *ᵥ twist σ (v i)) = 0 :=
      sum_eq_zero fun i _ => by
        rw [show A *ᵥ v i + B *ᵥ twist σ (v i) = 0 from hv i,smul_zero]
    simp only [smul_add,sum_add_distrib,← mulVec_smul,← mulVec_sum,ht,mulVec_zero,add_zero] at hsum
    exact hsum
  · exact U.sum_mem fun i _ => U.smul_mem _ (hu i)

variable [Fintype F]

theorem semilinearDimension (σ : F ≃+* F) (A B : Matrix I I F) :
    finrank (fixed σ) (sols σ A B) ≤
      finrank (fixed σ) F * (Fintype.card I - A.rank) + A.rank := by
  let K := fixed σ
  obtain ⟨U,hU⟩ := Submodule.exists_isCompl A.mulVecLin.ker
  have hr : finrank F U = A.rank := by
    have h1 := A.mulVecLin.finrank_range_add_finrank_ker
    have h2 := Submodule.finrank_add_eq_of_isCompl hU
    unfold Matrix.rank
    omega
  let S := sols σ A B
  let V := U.restrictScalars K
  let W := S ⊓ V
  have hw : finrank K W ≤ A.rank := by
    let b := Module.finBasis K W
    let v := W.subtype ∘ b
    have hli : LinearIndependent K v :=
      b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
    have hl : LinearIndependent F v :=
      descent_sols hU.disjoint (fun j => (b j).property.1) (fun j => (b j).property.2) hli
    let t : Fin (finrank K W) → U := fun j => ⟨v j,(b j).property.2⟩
    have ht : LinearIndependent F t := LinearIndependent.of_comp U.subtype hl
    simpa [hr] using ht.fintype_card_le_finrank
  have ha := Submodule.finrank_sup_add_finrank_inf_eq S V
  have hb := (S ⊔ V).finrank_le
  have hc : finrank K V = finrank K F * A.rank := by
    rw [← hr]
    exact (Module.finrank_mul_finrank K F U).symm
  rw [← Module.finrank_mul_finrank K F (I → F), finrank_pi] at hb
  change finrank K S ≤ finrank K F * (Fintype.card I - A.rank) + A.rank
  have hdec : finrank K F * Fintype.card I = finrank K F * (Fintype.card I - A.rank) + finrank K F * A.rank := by
    rw [← Nat.mul_add,Nat.sub_add_cancel A.rank_le_card_width]
  rw [hdec] at hb
  change finrank K ↥(S ⊓ V) ≤ A.rank at hw
  refine Nat.le_of_add_le_add_right (show _ + finrank K V ≤ _ + finrank K V from ?_)
  calc
    _ = _ := ha.symm
    _ ≤ _ := Nat.add_le_add hb hw
    _ = _ := by rw [hc]; ac_rfl

theorem semilinearKernel (σ : F ≃+* F) (A B : Matrix I I F)
    (hs : 2 ≤ finrank (fixed σ) F) :
    Nat.card {x : I → F // A *ᵥ x + B *ᵥ twist σ x = 0} ≤
      Nat.card F ^ (Fintype.card I - A.rank) * Nat.card (fixed σ) ^ A.rank ∧
    (Nat.card F ^ (Fintype.card I - A.rank) * Nat.card (fixed σ) ^ A.rank)^2 ≤
      Nat.card F ^ (2*Fintype.card I-A.rank) := by
  let K := fixed σ
  have hcard : Nat.card F = Nat.card K ^ finrank K F := Module.natCard_eq_pow_finrank
  change Nat.card (sols σ A B) ≤ _ ∧ _
  rw [Module.natCard_eq_pow_finrank (K := K) (V := sols σ A B),hcard,← pow_mul,← pow_add,
    ← pow_mul,← pow_mul]
  refine ⟨Nat.pow_le_pow_right Nat.card_pos (semilinearDimension σ A B),
    Nat.pow_le_pow_right Nat.card_pos ?_⟩
  have hle := A.rank_le_card_width
  have h1 : 2*Fintype.card I - A.rank = (Fintype.card I - A.rank)*2 + A.rank := by omega
  rw [h1]
  change 2 ≤ finrank K F at hs
  nlinarith [Nat.mul_le_mul_right A.rank hs]

end
end InfoTheory.PaperProofs.DivisibleMonomialHull

namespace InfoTheory.PaperProofs.DivisibleMonomialHull

open Finset Module
noncomputable section
open scoped Classical
variable {F I : Type*} [Field F] [Fintype I] {e : ℕ} {C : Submodule F (I → F)}

def Good (e : ℕ) (w : I → F) : Prop := ∀ i, ∃ u : Fˣ, (u : F)^(1+e) = w i

def Resolves (e : ℕ) (C : Submodule F (I → F)) (w : I → F) (i : I) (x : I → F) :=
  x ∈ C ∧ ∀ y ∈ C, form e w x y = (y i)^e

structure ReflexivePower (F : Type*) [Field F] (e : ℕ) where
  σ : F ≃+* F
  pow : ∀ x, σ x = x^e
  inv : ∀ x, σ (σ x) = x

structure FullPower (F : Type*) [Field F] (e : ℕ) extends ReflexivePower F e where
  root : ∀ z, z ≠ 0 → σ z = z → ∃ u : Fˣ, (u : F)^(1+e) = z
  many : ∃ a b, σ a = a ∧ σ b = b ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b

variable [Fintype F] [DecidableEq F]

theorem nonsingular (hh : hMax e C = 0) {w : I → F} (hw : Good e w)
    {x : I → F} (hx : x ∈ C) (h : ∀ y ∈ C, form e w x y = 0) : x = 0 := by
  choose v hv using hw
  have he : finrank F (scaledHull e C v) = 0 :=
    Nat.eq_zero_of_le_zero ((le_sup (f := fun w => finrank F (scaledHull e C w))
      (mem_univ v)).trans_eq hh)
  have hm : (⟨x,hx⟩ : C) ∈ scaledHull e C v := by
    intro y hy
    simp_rw [hv]
    exact h _ hy
  rw [Submodule.finrank_eq_zero.mp he,Submodule.mem_bot] at hm
  exact congrArg Subtype.val hm

omit [Fintype F] [DecidableEq F] in
theorem expand_right {σ : F ≃+* F} (hp : ∀ z, σ z = z^e)
    {J : Type*} [Fintype J] (b : Basis J F C) (w x : I → F)
    (y : C) : form e w x y = ∑ j, σ (b.equivFun y j) * form e w x (b j) := by
  have h (i : I) : y.val i = ∑ j, b.equivFun y j * (b j).val i := by
    have := congrArg (fun u : C => u.val i) (b.sum_equivFun y)
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using this.symm
  unfold form
  simp only [h,← hp,map_sum,map_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem resolve (R : ReflexivePower F e) (hh : hMax e C = 0) {w : I → F}
    (hw : Good e w) (i : I) : ∃ x, Resolves e C w i x := by
  let b := Module.finBasis F C
  let L : C →ₗ[F] (Fin (finrank F C) → F) :=
    { toFun := fun x j => form e w x (b j)
      map_add' := by
        intro x y
        ext
        simp [form,mul_add,add_mul,sum_add_distrib]
      map_smul' := by
        intro a x
        ext
        simp [form,mul_sum]
        exact sum_congr rfl fun _ _ => by ring }
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    refine nonsingular hh hw x.property ?_
    intro y hy
    rw [expand_right R.pow b w x ⟨y,hy⟩]
    exact sum_eq_zero fun j _ => by rw [show form e w x (b j) = 0 from congrFun hx j,mul_zero]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_pi,Fintype.card_fin]) (f := L)).mp hi
  obtain ⟨x,hx⟩ := hs (fun j => (b j).val i ^ e)
  refine ⟨x,x.property,fun y hy => ?_⟩
  rw [expand_right R.pow b w x ⟨y,hy⟩]
  have h : y i = ∑ j, b.equivFun ⟨y,hy⟩ j * (b j).val i := by
    have := congrArg (fun u : C => u.val i) (b.sum_equivFun ⟨y,hy⟩)
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using this.symm
  conv_rhs => rw [h,← R.pow,map_sum]
  exact sum_congr rfl fun j _ => by rw [map_mul,R.pow ((b j).val i)]; exact congrArg _ (congrFun hx j)

omit [Fintype F] [DecidableEq F] in
theorem form_update (w x y : I → F) (j : I) (t : F) :
    form e (fun i => w i + if i = j then t else 0) x y =
      form e w x y + t * x j * (y j)^e := by
  simp [form,add_mul,sum_add_distrib,ite_mul]

omit [Fintype F] [DecidableEq F] in
theorem form_sub_smul (w x y z : I → F) (a : F) :
    form e w (x - a • z) y = form e w x y - a * form e w z y := by
  simp only [form, Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype F] [DecidableEq F] in
theorem form_conj (R : ReflexivePower F e) {w : I → F} (hw : ∀ i, R.σ (w i) = w i)
    (x y : I → F) : R.σ (form e w x y) = form e w y x := by
  simp only [form,← R.pow,map_sum,map_mul,hw,R.inv]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype F] [DecidableEq F] in
theorem resolv_conj (R : ReflexivePower F e) {w : I → F} (hw : ∀ i, R.σ (w i) = w i)
    {i j : I} {x y : I → F} (hx : Resolves e C w i x) (hy : Resolves e C w j y) :
    R.σ (x j) = y i := by
  have h := form_conj R hw y x
  rw [hy.2 _ hx.1,hx.2 _ hy.1,← R.pow,← R.pow,R.inv] at h
  rw [h,R.inv]

theorem diagonal (R : FullPower F e) (hh : hMax e C = 0)
    {w : I → F} (hw : Good e w) (hfix : ∀ j, R.σ (w j) = w j)
    {i : I} {x : I → F} (hx : Resolves e C w i x) (hw1 : w i = 1) :
    x i = 0 ∨ x i = 1 := by
  by_cases h0 : x i = 0
  · exact Or.inl h0
  right
  by_contra h1
  have hs : R.σ (x i) = x i := resolv_conj R.toReflexivePower hfix hx hx
  let t := -(x i)⁻¹
  have hg : Good e (fun j => w j + if j = i then t else 0) := by
    intro j
    by_cases hj : j = i
    · subst j
      simp only [ite_true,hw1]
      exact R.root _ (by rw [show 1+t = 1-(x i)⁻¹ by rw [sub_eq_add_neg],ne_eq,sub_eq_zero,eq_comm]; simp [h1])
        (by simp [t,hs])
    simpa [hj] using hw j
  have h := nonsingular hh hg hx.1 (fun y hy => by
    rw [form_update,hx.2 y hy,show t * x i = -1 by simp [t,h0]]
    ring)
  exact h0 (congrFun h i)

omit [Fintype F] [DecidableEq F] in
theorem resolve_adjust {w : I → F} {i j : I} {x z : I → F}
    (hx : Resolves e C w i x) (hz : Resolves e C w j z)
    {t : F} (ht : 1+t*z j ≠ 0) :
    Resolves e C (fun k => w k + if k = j then t else 0) i
      (x - (t*x j / (1+t*z j)) • z) := by
  refine ⟨C.sub_mem hx.1 (C.smul_mem _ hz.1),fun y hy => ?_⟩
  rw [form_update, form_sub_smul,hx.2 _ hy,hz.2 _ hy,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

theorem off_diag (R : FullPower F e) (hh : hMax e C = 0)
    {i j : I} (hij : i ≠ j) {x z : I → F}
    (hx : Resolves e C 1 i x) (hz : Resolves e C 1 j z) : x j = 0 := by
  have hg : Good e (1 : I → F) := fun _ => ⟨1,by simp⟩
  have hf : ∀ j, R.σ ((1 : I → F) j) = (1 : I → F) j := fun _ => map_one _
  have hi := diagonal R hh hg hf hx rfl
  have hj := diagonal R hh hg hf hz rfl
  by_contra hne
  have hz0 : z i ≠ 0 := by
    rw [← resolv_conj R.toReflexivePower hf hx hz]
    exact (map_ne_zero _).mpr hne
  have H (a : F) (hs : R.σ a = a) (ha : a ≠ 0) (h1 : a ≠ 1) :
      ((a-1)*x j / (1+(a-1)*z j)) * z i = x i - (1 - x i) := by
    have ht : 1+(a-1)*z j ≠ 0 := by
      rcases hj with h | h <;> simp [h,ha]
    have hv : Good e (fun k => (1 : I → F) k + if k = j then a-1 else 0) := by
      intro k
      by_cases h : k = j
      · simpa [h] using R.root _ ha hs
      simpa [h] using hg k
    have hw := diagonal R hh hv (by intro k; split <;> simp [hs])
      (resolve_adjust hx hz ht) (by simp [hij])
    have hnn := mul_ne_zero (div_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1) hne) ht) hz0
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hw
    rcases hw with h | h <;> rcases hi with g | g <;> grind
  obtain ⟨a,b,hsa,hsb,ha,hb,ha1,hb1,hab⟩ := R.many
  have h := mul_right_cancel₀ hz0 ((H a hsa ha ha1).trans (H b hsb hb hb1).symm)
  have hta : 1+(a-1)*z j ≠ 0 := by rcases hj with h | h <;> simp [h,ha]
  have htb : 1+(b-1)*z j ≠ 0 := by rcases hj with h | h <;> simp [h,hb]
  rw [div_eq_div_iff hta htb] at h
  exact (mul_ne_zero (sub_ne_zero.mpr hab) hne) (by linear_combination h)

theorem universal_singularity (R : FullPower F e)
    (hc : Effective C) (hn : finrank F C < Fintype.card I) : 1 ≤ hMax e C := by
  by_contra! h
  have hh : hMax e C = 0 := by omega
  have hg : Good e (1 : I → F) := fun _ => ⟨1,by simp⟩
  choose x hx using (fun i => resolve R.toReflexivePower hh hg i)
  have ho (i j : I) (h : i ≠ j) := off_diag R hh h (hx i) (hx j)
  have h1 (i : I) : x i i = 1 := by
    obtain ⟨y,hy,hi⟩ := hc i
    have he := (hx i).2 y hy
    unfold form at he
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hji => by simp [ho i j hji.symm]),
      Pi.one_apply,one_mul] at he
    exact mul_right_cancel₀ (pow_ne_zero e hi) (he.trans (one_mul _).symm)
  have ht : C = ⊤ := by
    apply eq_top_iff.mpr
    intro y _
    have hy : y = ∑ i, y i • x i := by
      ext j
      rw [Finset.sum_apply, sum_eq_single_of_mem j (mem_univ _) (fun i _ hij => by simp [ho i j hij])]
      simp [h1]
    rw [hy]
    exact C.sum_mem fun i _ => C.smul_mem _ (hx i).1
  rw [ht,finrank_top,finrank_pi] at hn
  exact lt_irrefl _ hn

omit [DecidableEq F] in
theorem many_fixed (R : ReflexivePower F e) (d : ℕ) (hd : 0 < d)
    (hdeg : d*2 < Fintype.card F - 1) (hf : ∀ z : F, R.σ (z^d) = z^d) :
    ∃ a b, R.σ a = a ∧ R.σ b = b ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b := by
  have hex : ∃ u : Fˣ, u^(d*2) ≠ 1 := by
    by_contra! h
    have := Nat.le_of_dvd (by omega : 0 < d*2)
      ((FiniteField.forall_pow_eq_one_iff F _).mp h)
    omega
  obtain ⟨u,hu⟩ := hex
  let a := (u : F)^d
  have ha : a ≠ 0 := pow_ne_zero _ u.ne_zero
  have ha2 : a^2 ≠ 1 := fun h => hu (Units.ext (by
    rw [Units.val_pow_eq_pow_val,Units.val_one,pow_mul]
    exact h))
  have ha1 : a ≠ 1 := fun h => ha2 (by rw [h,one_pow])
  have hfa : R.σ a = a := hf _
  refine ⟨a,a^2,hfa,by rw [map_pow,hfa],ha,pow_ne_zero _ ha,ha1,ha2,?_⟩
  intro h
  rw [sq] at h
  exact ha1 (mul_left_cancel₀ ha (h.symm.trans (mul_one _).symm))

omit [DecidableEq F] in
theorem norm_root (hq : Fintype.card F = e^2) (he : 2 ≤ e)
    (z : F) (hz : z ≠ 0) (hf : z^e = z) : ∃ u : Fˣ, (u : F)^(1+e) = z := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  obtain ⟨n,hn⟩ := hg (Units.mk0 z hz)
  change g^n = Units.mk0 z hz at hn
  have hu : g^(n*(e-1)) = 1 := by
    rw [pow_mul,hn]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_mk0,Units.val_one]
    apply mul_right_cancel₀ hz
    rw [← pow_succ,Nat.sub_add_cancel (by omega),hf,one_mul]
  have hdiv := orderOf_dvd_of_pow_eq_one hu
  rw [orderOf_eq_card_of_forall_mem_powers hg,Nat.card_eq_fintype_card,Fintype.card_units,hq,
    show e^2-1 = (1+e)*(e-1) by
      have := Nat.mul_sub_left_distrib (1+e) e 1
      rw [this,add_mul,one_mul,mul_one,sq]; omega,
    Nat.mul_dvd_mul_iff_right (by omega : 0 < e-1)] at hdiv
  obtain ⟨k,hk⟩ := hdiv
  refine ⟨g^k,?_⟩
  rw [← Units.val_pow_eq_pow_val,← pow_mul,mul_comm k,← hk,hn,Units.val_mk0]

def euclidean (F : Type*) [Field F] : ReflexivePower F 1 :=
  ⟨RingEquiv.refl _, fun _ => (pow_one _).symm,fun _ => rfl⟩

def charTwoPower [CharP F 2] (hq : 4 ≤ Fintype.card F) : FullPower F 1 where
  toReflexivePower := euclidean F
  root z hz _ := by
    obtain ⟨x,hx⟩ := (frobeniusEquiv F 2).surjective z
    have hp : x^2 = z := hx
    exact ⟨Units.mk0 x (fun h => hz (by rw [← hp,h]; simp)),hp⟩
  many := many_fixed (euclidean F) 1 (by decide) (by omega) (fun _ => rfl)

def hermitian {p l : ℕ} [ExpChar F p] (hq : Fintype.card F = (p^l)^2) :
    ReflexivePower F (p^l) where
  σ := iterateFrobeniusEquiv F p l
  pow _ := rfl
  inv z := by
    change (z^(p^l))^(p^l) = z
    rw [← pow_mul,← sq,← hq,FiniteField.pow_card]

def hermitianPower {p l : ℕ} [ExpChar F p] (hq : Fintype.card F = (p^l)^2)
    (hq0 : 4 ≤ p^l) : FullPower F (p^l) where
  toReflexivePower := hermitian hq
  root := norm_root hq (by omega)
  many := by
    apply many_fixed (hermitian hq) (1+p^l) (by omega)
    · have : (1+p^l)*2+1 < (p^l)^2 := by nlinarith
      omega
    intro z
    rw [pow_add,pow_one,map_mul,← (hermitian hq).pow,(hermitian hq).inv,mul_comm]

theorem charTwo_singularity [CharP F 2] (hq : 4 ≤ Fintype.card F)
    (hc : Effective C) (hn : finrank F C < Fintype.card I) : 1 ≤ hMax 1 C :=
  universal_singularity (charTwoPower hq) hc hn

theorem hermitian_singularity {p l : ℕ} [ExpChar F p] (hq : Fintype.card F = (p^l)^2)
    (hq0 : 4 ≤ p^l) (hc : Effective C) (hn : finrank F C < Fintype.card I) :
    1 ≤ hMax (p^l) C :=
  universal_singularity (hermitianPower hq hq0) hc hn

omit [Fintype F] in
theorem wt_card (x : I → F) : wt x = Fintype.card I - Fintype.card {i // x i = 0} := by
  rw [← Fintype.card_subtype_compl, Fintype.card_subtype]
  unfold wt
  calc
    _ = ∑ i, if ¬x i = 0 then (1 : ℕ) else 0 := sum_congr rfl fun i _ => by split <;> simp_all
    _ = _ := by rw [← sum_filter]; simp

omit [Fintype F] in
theorem wt_restrict (x c : I → F) :
    wt (fun i : {i // c i = 0} => x i.val) = residual x c := by
  unfold residual
  rw [← sum_filter,sum_subtype _ (p := fun i => c i = 0) (by simp)]
  rfl

theorem residual_weight_constant {c : I → F} (hc : c ∈ C)
    (hw : ∀ x ∈ C, x ≠ 0 → wt x = wt c)
    (z : {i // c i = 0} → F) (hz : z ≠ 0)
    (hm : z ∈ LinearMap.range (restrictCode C (fun i => c i = 0))) :
    Fintype.card F * wt z + (Fintype.card F - 1)*wt c = Fintype.card F * wt c := by
  obtain ⟨x,rfl⟩ := hm
  change Fintype.card F * wt (fun i : {i // c i = 0} => x.val i.val) + _ = _
  rw [wt_restrict,← residual_count]
  calc
    _ = ∑ _ : F, wt c := by
      refine sum_congr rfl fun t _ => hw _ (C.add_mem x.property (C.smul_mem t hc)) ?_
      intro h
      apply hz
      ext i
      simpa [restrictCode,i.property] using congrFun h i.val
    _ = _ := by simp

theorem not_constant {c : I → F} (hc : c ∈ C)
    (hw : ∀ x ∈ C, x ≠ 0 → wt x = wt c)
    (hl : 2 ≤ Fintype.card {i // c i = 0})
    (hs : LinearMap.range (restrictCode C (fun i => c i = 0)) = ⊤) : False := by
  let Z := {i // c i = 0}
  change 2 ≤ Fintype.card Z at hl
  have hne : Nonempty Z := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 2) hl)
  obtain ⟨j⟩ := hne
  let y : Z → F := fun i => if i = j then 1 else 0
  have h1 : (1 : Z → F) ≠ 0 := fun h => one_ne_zero (congrFun h j)
  have hy : y ≠ 0 := fun h => (one_ne_zero : (1 : F) ≠ 0) (by simpa [y] using congrFun h j)
  have A := residual_weight_constant hc hw 1 h1 (by rw [hs]; trivial)
  have B := residual_weight_constant hc hw y hy (by rw [hs]; trivial)
  have H := Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := F)) (Nat.add_right_cancel (A.trans B.symm))
  have hwy : wt y = 1 := by
    unfold wt
    rw [sum_eq_single_of_mem j (mem_univ _) (fun i _ hij => by simp [y,hij])]
    simp [y]
  rw [hwy,show wt (1 : Z → F) = Fintype.card Z by simp [wt]] at H
  exact (by omega : Fintype.card Z ≠ 1) H

theorem uniform_hull_two {p l : ℕ} [CharP F p] [ExpChar F p] (R : FullPower F (p^l))
    (he : 1+p^l < Fintype.card F-1) {k : ℕ} (hk : 3 ≤ k) : 2 ≤ muStar F p l k := by
  apply muStar_ge
  intro n C hC hd hdim
  by_contra! hh
  have info (c : Fin n → F) (hc : c ∈ C) (hn : c ≠ 0) :
      Fintype.card {i // c i = 0} = k-1 ∧
      LinearMap.range (restrictCode C (fun i => c i = 0)) = ⊤ := by
    let D := LinearMap.range (restrictCode C (fun i => c i = 0))
    have H := disjointSupport hd he (fun _ : Unit => c) (fun _ => hc)
      (fun _ => hn) (fun _ _ _ _ _ => Subsingleton.elim _ _)
    have hZ : outside (fun _ : Unit => c) = fun i => c i = 0 := by
      ext; simp [outside]
    dsimp only at H
    rw [hZ,Fintype.card_unit] at H
    have hi : (fun a => Classical.propDecidable (c a = 0)) =
        (fun a => (inferInstance : Decidable (c a = 0))) := Subsingleton.elim _ _
    rw [hi] at H
    change 1 ≤ finrank F C - finrank F D ∧
      finrank F C - finrank F D + hMax (p^l) D ≤ hMax (p^l) C at H
    have hd' : Effective D := by
      intro i
      obtain ⟨x,hx,hi⟩ := hC i.val
      exact ⟨_,⟨⟨x,hx⟩,rfl⟩,hi⟩
    have hle := D.finrank_le
    rw [finrank_pi] at hle
    have hge : Fintype.card {i // c i = 0} ≤ finrank F D := by
      by_contra! hn'
      have := universal_singularity R hd' hn'
      omega
    exact ⟨by omega,Submodule.eq_top_of_finrank_eq (S := D) (by rw [finrank_pi]; omega)⟩
  have := Module.nontrivial_of_finrank_pos (R := F) (M := C) (by omega)
  obtain ⟨x,hx⟩ := exists_ne (0 : C)
  obtain ⟨hx1,hx2⟩ := info x x.property (fun h => hx (Subtype.ext h))
  refine not_constant x.property ?_ (by omega) hx2
  intro y hy hn
  rw [wt_card,wt_card,hx1,(info y hy hn).1]

theorem charTwo_hull_two [CharP F 2] (hq : 4 ≤ Fintype.card F) {k : ℕ} (hk : 3 ≤ k) :
    2 ≤ muStar F 2 0 k :=
  uniform_hull_two (charTwoPower hq) (by simp; omega) hk

theorem hermitian_hull_two {p l : ℕ} [CharP F p] [ExpChar F p] (hq : Fintype.card F = (p^l)^2)
    (hq0 : 4 ≤ p^l) {k : ℕ} (hk : 3 ≤ k) : 2 ≤ muStar F p l k := by
  apply uniform_hull_two (hermitianPower hq hq0) _ hk
  have : 1+p^l+1 < (p^l)^2 := by nlinarith
  omega

end
end InfoTheory.PaperProofs.DivisibleMonomialHull

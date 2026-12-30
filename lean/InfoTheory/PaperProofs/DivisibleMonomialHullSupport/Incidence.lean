module

public import InfoTheory.PaperProofs.DivisibleMonomialHullSupport.Gram
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace InfoTheory.PaperProofs.DivisibleMonomialHull
open Finset Module
noncomputable section
open scoped Classical

variable {F I : Type*} [Field F] [Fintype I] {C : Submodule F (I → F)}

def coord (C : Submodule F (I → F)) (i : I) : Module.Dual F C where
  toFun x := x.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def SymSpace (W : Submodule F (Module.Dual F C)) : Submodule F (C → C → F) :=
  Submodule.span F ((fun a : Module.Dual F C => fun x y : C => a x * a y) '' (W : Set _))

def GramOn (W : Submodule F (Module.Dual F C)) : Set (C → C → F) :=
  Set.range (fun u : I → Fˣ => fun x y : C =>
    ∑ i ∈ univ.filter (fun i => coord C i ∈ W), (u i : F)^2 * x.val i * y.val i)

def Proportional (C : Submodule F (I → F)) (i j : I) :=
  ∃ a : Fˣ, ∀ x ∈ C, x i = (a : F) * x j

def Shiftable (C : Submodule F (I → F)) (i : I) :=
  ∀ (w : I → F), Good 1 w → ∀ t : F, ∃ w' : I → F, Good 1 w' ∧
    ∀ x ∈ C, ∀ y ∈ C, form 1 w' x y = form 1 w x y + t * x i * y i

variable [Fintype F] [DecidableEq F]

theorem diag_zero (hh : hMax 1 C = 0) {i : I} (hs : Shiftable C i)
    {w x : I → F} (hw : Good 1 w) (hx : Resolves 1 C w i x) : x i = 0 := by
  by_contra h
  obtain ⟨u,hu,hv⟩ := hs w hw (-(x i)⁻¹)
  have he := nonsingular hh hu hx.1 (fun y hy => by
    rw [hv x hx.1 y hy,hx.2 y hy,neg_mul,inv_mul_cancel₀ h]
    simp)
  exact h (congrFun he i)

theorem not_shiftable (hq : 3 < Fintype.card F) (hC : Effective C) (hh : hMax 1 C = 0)
    (i : I) : ¬ Shiftable C i := by
  intro hs
  have hw : Good 1 (1 : I → F) := fun _ => ⟨1,by simp⟩
  obtain ⟨x,hx⟩ := resolve (euclidean F) hh hw i
  have hxi := diag_zero hh hs hw hx
  obtain ⟨y,hy,hi⟩ := hC i
  have hxne : x ≠ 0 := by
    intro h
    apply hi
    simpa [form,h] using (hx.2 y hy).symm
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hxne
  change x j ≠ 0 at hj
  obtain ⟨z,hz⟩ := resolve (euclidean F) hh hw j
  have hzi : z i ≠ 0 := by
    have h : x j = z i := resolv_conj (w := (1 : I → F)) (i := i) (j := j) (C := C) (x := x) (y := z) (euclidean F) (fun _ => rfl) hx hz
    exact h ▸ hj
  have hex : ∃ u : Fˣ, (u : F)^2 ≠ 1 := by
    by_contra! h
    have h1 : ∀ u : Fˣ, u^2 = 1 := fun u => Units.ext (by
      rw [Units.val_pow_eq_pow_val,Units.val_one,h])
    have := Nat.le_of_dvd (by decide : 0 < 2)
      ((FiniteField.forall_pow_eq_one_iff F _).mp h1)
    omega
  obtain ⟨u,hu⟩ := hex
  let t := (u : F)^2-1
  have ht : t ≠ 0 := sub_ne_zero.mpr hu
  let v : I → F := fun k => (1 : I → F) k + if k = j then t else 0
  have hv : Good 1 v := by
    intro k
    by_cases h : k = j
    · exact ⟨u,by simp [v,t,h]⟩
    exact ⟨1,by simp [v,h]⟩
  have hd : 1+t*z j ≠ 0 := by
    intro h
    have hz0 := nonsingular hh hv hz.1 (fun y hy => by
      unfold v
      rw [form_update,hz.2 y hy,← one_add_mul,h,zero_mul])
    exact hzi (congrFun hz0 i)
  have h := diag_zero hh hs hv (resolve_adjust hx hz hd)
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hxi,zero_sub,neg_eq_zero] at h
  exact mul_ne_zero (div_ne_zero (mul_ne_zero ht hj) hd) hzi h

omit [Fintype F] [DecidableEq F] in
theorem localized_shift {j : I} (s : Finset I)
    (h : ∀ w : I → F, Good 1 w → ∀ t : F, ∃ u : I → Fˣ, ∀ x ∈ C, ∀ y ∈ C,
      ∑ i ∈ s, (u i : F)^2 * x i * y i =
        (∑ i ∈ s, w i * x i * y i) + t * x j * y j) :
    Shiftable C j := by
  intro w hw t
  obtain ⟨u,hu⟩ := h w hw t
  let v : I → F := fun i => if i ∈ s then (u i : F)^2 else w i
  have hv : Good 1 v := by
    intro i
    by_cases hi : i ∈ s
    · exact ⟨u i,by simp [v,hi]⟩
    simpa [v,hi] using hw i
  refine ⟨v,hv,?_⟩
  intro x hx y hy
  have h1 : (∑ i ∈ s, v i * x i * y i) = ∑ i ∈ s, (u i : F)^2 * x i * y i :=
    sum_congr rfl fun i hi => by simp [v,hi]
  have h2 : (∑ i ∈ sᶜ, v i * x i * y i) = ∑ i ∈ sᶜ, w i * x i * y i :=
    sum_congr rfl fun i hi => by simp [v,mem_compl.mp hi]
  simp only [form,pow_one]
  rw [← sum_add_sum_compl s, h1,h2,hu _ hx _ hy,add_right_comm,sum_add_sum_compl]

theorem schur_complement (hq : Fintype.card F = 5) (hC : Effective C) (hh : hMax 1 C = 0)
    (W : Submodule F (Module.Dual F C)) (hne : W ≠ ⊥) :
    GramOn W ≠ (SymSpace W : Set (C → C → F)) := by
  intro heq
  let S := univ.filter fun i => coord C i ∈ W
  have hs : S.Nonempty := by
    obtain ⟨f,hf,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hx : ∃ x : C, f x ≠ 0 := by
      by_contra! h
      exact hne (LinearMap.ext h)
    obtain ⟨x,hx⟩ := hx
    have h : (fun x y : C => f x * f y) ∈ GramOn W := by
      rw [heq]
      exact Submodule.subset_span ⟨f,hf,rfl⟩
    obtain ⟨u,hu⟩ := h
    by_contra h0
    have h1 := congrFun (congrFun hu x) x
    change (∑ i ∈ S, (u i : F)^2 * x.val i * x.val i) = f x * f x at h1
    rw [not_nonempty_iff_eq_empty.mp h0,sum_empty] at h1
    exact mul_ne_zero hx hx h1.symm
  obtain ⟨j,hj⟩ := hs
  apply not_shiftable (by omega : 3 < Fintype.card F) hC hh j
  apply localized_shift S
  intro w hw t
  choose v hv using hw
  let Q := fun x y : C => ∑ i ∈ S, w i * x.val i * y.val i
  have hQ : Q ∈ SymSpace W := by
    change Q ∈ (SymSpace W : Set (C → C → F))
    rw [← heq]
    exact ⟨v,by ext x y; exact sum_congr rfl fun i _ => by rw [show (v i : F)^2 = w i from hv i]⟩
  have hP : (fun x y : C => x.val j * y.val j) ∈ SymSpace W :=
    Submodule.subset_span ⟨coord C j,(mem_filter.mp hj).2,rfl⟩
  have h : Q + t • (fun x y : C => x.val j * y.val j) ∈ GramOn W := by
    rw [heq]
    exact (SymSpace W).add_mem hQ ((SymSpace W).smul_mem _ hP)
  obtain ⟨u,hu⟩ := h
  refine ⟨u,fun x hx y hy => ?_⟩
  simpa only [Q,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_assoc] using
    congrFun (congrFun hu ⟨x,hx⟩) ⟨y,hy⟩

omit [Fintype F] [DecidableEq F] in
theorem shift_class (j : I)
    (hW : Covers F 1 (Fintype.card {i // Proportional C i j}) ⊤) : Shiftable C j := by
  let S := {i // Proportional C i j}
  let s := univ.filter fun i => Proportional C i j
  have hs : ∀ i, i ∈ s ↔ Proportional C i j := by simp [s]
  choose a ha using (fun i : S => i.property)
  apply localized_shift s
  intro w _ t
  let r := ∑ i : S, w i.val * (a i : F)^2
  obtain ⟨v,hv⟩ := InW.index (I := S) (hW (r+t) (by trivial))
  let u : I → Fˣ := fun i => if hi : Proportional C i j then
    v ⟨i,hi⟩ / a ⟨i,hi⟩ else 1
  refine ⟨u,fun x hx y hy => ?_⟩
  rw [sum_subtype s hs,sum_subtype s hs]
  have h1 : (∑ i : S, (u i.val : F)^2 * x i.val * y i.val) = (r+t)*x j*y j := by
    rw [← hv,sum_mul,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [ha i x hx,ha i y hy]
    simp only [u,dite_eq_left i.property,Units.val_div_eq_div_val]
    field_simp
    cases i
    ring
  have h2 : (∑ i : S, w i.val * x i.val * y i.val) = r * x j * y j := by
    unfold r
    rw [sum_mul,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [ha i x hx,ha i y hy]
    ring
  rw [h1,h2]
  ring

theorem multiplicity_le_three (hq : Fintype.card F = 5) (hC : Effective C)
    (hh : hMax 1 C = 0) (j : I) :
    Fintype.card {i // Proportional C i j} ≤ 3 := by
  by_contra! h
  exact not_shiftable (by omega : 3 < Fintype.card F) hC hh j (shift_class j (cover_five hq h))

end
end InfoTheory.PaperProofs.DivisibleMonomialHull

namespace InfoTheory.PaperProofs.DivisibleMonomialHull
open Finset Module
noncomputable section
open scoped Classical

variable {F I : Type*} [Field F] [Fintype I] [Fintype F] [DecidableEq F]
  {C : Submodule F (I → F)}

def Projective (C : Submodule F (I → F)) :=
  Effective C ∧ ∀ i j, i ≠ j → ¬ Proportional C i j

def zeros (x : I → F) := ∑ i, if x i = 0 then (1 : ℕ) else 0

def NoFull (C : Submodule F (I → F)) := ∀ x ∈ C, ∃ i, x i = 0

omit [Fintype F] in
theorem zeros_weight (x : I → F) : zeros x + wt x = Fintype.card I := by
  unfold zeros wt
  rw [← sum_add_distrib]
  calc
    _ = ∑ _ : I, (1 : ℕ) := sum_congr rfl fun i _ => by split <;> simp
    _ = _ := by simp

omit [Fintype I] [Fintype F] [DecidableEq F] in
theorem projective_sep (hc : Projective C) {i j : I} (hne : i ≠ j) :
    ∃ x ∈ C, x i = 0 ∧ x j ≠ 0 := by
  by_contra! h
  obtain ⟨x,hx,hxi⟩ := hc.1 i
  have hrel (y : I → F) (hy : y ∈ C) : y j = (x j / x i)*y i := by
    have H := h (y - (y i / x i) • x) (C.sub_mem hy (C.smul_mem _ hx))
      (by simp [div_mul_cancel₀ _ hxi])
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_zero] at H
    rw [H]; ring
  have hxj : x j ≠ 0 := by
    obtain ⟨y,hy,hyj⟩ := hc.1 j
    exact fun h0 => hyj (by rw [hrel y hy,h0,zero_div,zero_mul])
  exact hc.2 j i hne.symm ⟨Units.mk0 _ (div_ne_zero hxj hxi),hrel⟩

omit [Fintype I] [Fintype F] [DecidableEq F] in
theorem coord_ne (hc : Effective C) (i : I) : coord C i ≠ 0 := by
  obtain ⟨x,hx,hi⟩ := hc i
  intro h
  exact hi (congrArg (fun g : Dual F C => g ⟨x,hx⟩) h)

omit [Fintype F] in
theorem sum_ker {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    (f : Dual F V) (g : V → ℕ) [Fintype f.ker] :
    ∑ x : V, (if f x = 0 then g x else 0) = ∑ x : f.ker, g x.val := by
  rw [← sum_filter]
  apply sum_subtype
  intro x
  simp only [mem_filter,mem_univ,true_and,LinearMap.mem_ker]

theorem functional_count {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    (f : Dual F V) (hf : f ≠ 0) :
    (∑ x : V, if f x = 0 then (1 : ℕ) else 0) =
      Fintype.card F ^ (finrank F V - 1) := by
  have H := Dual.finrank_ker_add_one_of_ne_zero hf
  have h := sum_ker f (fun _ => 1)
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at h
  exact h.trans (Module.card_eq_pow_finrank.trans (by rw [← H,Nat.add_sub_cancel]))

theorem zero_count (hc : Effective C) (i : I) :
    (∑ x : C, if x.val i = 0 then (1 : ℕ) else 0) =
      Fintype.card F ^ (finrank F C - 1) :=
  functional_count _ (coord_ne hc i)

theorem pair_count (hc : Projective C) {i j : I} (hne : i ≠ j) :
    (∑ x : C, (if x.val i = 0 then (1 : ℕ) else 0) *
      (if x.val j = 0 then 1 else 0)) = Fintype.card F ^ (finrank F C - 2) := by
  let K := LinearMap.ker (coord C i)
  let f := (coord C j).comp K.subtype
  have hf : f ≠ 0 := by
    obtain ⟨x,hx,hi,hj⟩ := projective_sep hc hne
    intro h
    exact hj (congrArg (fun g : Dual F K => g ⟨⟨x,hx⟩,hi⟩) h)
  have h1 : finrank F K + 1 = finrank F C :=
    Dual.finrank_ker_add_one_of_ne_zero (coord_ne hc.1 i)
  simp only [ite_mul,one_mul,zero_mul]
  refine (sum_ker (coord C i) (fun x => if x.val j = 0 then 1 else 0)).trans ?_
  refine (functional_count (F := F) (V := K) f hf).trans ?_
  rw [← h1]
  congr 1

theorem first_moment (hc : Effective C) :
    ∑ x : C, zeros x.val = Fintype.card I * Fintype.card F ^ (finrank F C - 1) := by
  unfold zeros
  rw [sum_comm]
  simp_rw [zero_count hc]
  simp

theorem second_moment (hc : Projective C) :
    ∑ x : C, zeros x.val * zeros x.val =
      Fintype.card I * ((Fintype.card I-1) * Fintype.card F ^ (finrank F C-2) +
        Fintype.card F ^ (finrank F C-1)) := by
  unfold zeros
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  rw [← card_univ]
  apply sum_const_nat
  intro i _
  rw [sum_comm,← sum_erase_add _ _ (mem_univ i)]
  congr 1
  · refine (sum_const_nat (m := Fintype.card F ^ (finrank F C-2)) ?_).trans ?_
    · exact fun j hj => pair_count hc (mem_erase.mp hj).1
    · rw [card_erase_of_mem (mem_univ i)]
  · refine Eq.trans (sum_congr rfl fun x _ => ?_) (zero_count hc.1 i)
    split <;> simp

theorem gap_incidence (hc : Projective C) (hd : DivisibleBy C 3)
    (hn : Fintype.card I % 3 = 1) (hn4 : 4 ≤ Fintype.card I) :
    let n := Fintype.card I
    let k := finrank F C
    let q := Fintype.card F
    5*(n*q^(k-1)) + (n-1)*(n-4) ≤ n*((n-1)*q^(k-2)+q^(k-1)) + q^k*4 := by
  let n := Fintype.card I
  have H : ∀ x : C, 5*zeros x.val + (if x = 0 then (n-1)*(n-4) else 0) ≤
      zeros x.val * zeros x.val + 4 := by
    intro x
    by_cases hx : x = 0
    · rw [ite_eq_left hx, hx,show zeros (0 : C).val = n by simp [zeros,n]]
      change 4 ≤ n at hn4
      have := Nat.sub_add_cancel hn4
      have : n = (n-4)+4 := by omega
      rw [this]
      simp
      nlinarith
    have hz := zeros_weight x.val
    have hd' := hd _ x.property
    rw [ite_eq_right hx,add_zero]
    have hs : zeros x.val = 1 ∨ 4 ≤ zeros x.val := by omega
    rcases hs with hh | hh
    · rw [hh]
    nlinarith
  have h := sum_le_sum (s := univ) (fun x _ => H x)
  rw [sum_add_distrib,← mul_sum,first_moment hc.1,sum_ite_eq',ite_eq_left (mem_univ _),
    sum_add_distrib,second_moment hc,sum_const,card_univ,nsmul_eq_mul,
    Module.card_eq_pow_finrank (K := F) (V := C)] at h
  exact h

theorem nine_plane (hq : Fintype.card F = 9) (hc : Projective C) (hd : DivisibleBy C 3)
    (hk : finrank F C = 3) :
    Fintype.card I ∉ ({16,19,22,25} : Set ℕ) := by
  intro hn
  simp at hn
  have H := gap_incidence hc hd (by omega) (by omega)
  dsimp only at H
  rw [hq,hk] at H
  rcases hn with h|h|h|h <;> rw [h] at H <;> revert H <;> decide

theorem nine_short (hq : Fintype.card F = 9) (hc : Effective C) (hd : DivisibleBy C 3)
    (hk : 3 ≤ finrank F C) (hn : Fintype.card I % 3 = 2) :
    20 ≤ Fintype.card I := by
  have H : ∀ x : C, 2 ≤ zeros x.val := fun x => by
    have := zeros_weight x.val
    have := hd _ x.property
    omega
  have h := sum_le_sum (s := univ) (fun x _ => H x)
  rw [first_moment hc,sum_const,card_univ,nsmul_eq_mul,Module.card_eq_pow_finrank (K := F),
    hq] at h
  have he : 9^finrank F C = 9*9^(finrank F C-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  rw [he,Nat.cast_id,mul_right_comm] at h
  have := Nat.le_of_mul_le_mul_right h (pow_pos (by decide) _)
  omega

theorem nine_space (hq : Fintype.card F = 9) (hc : Projective C) (hd : DivisibleBy C 3)
    (hk : finrank F C = 4) :
    Fintype.card I ∉ ({16,19,22} : Set ℕ) := by
  intro hn
  simp at hn
  have H := gap_incidence hc hd (by omega) (by omega)
  dsimp only at H
  rw [hq,hk] at H
  rcases hn with h|h|h <;> rw [h] at H <;> revert H <;> decide
end
end InfoTheory.PaperProofs.DivisibleMonomialHull

namespace InfoTheory.PaperProofs.DivisibleMonomialHull
open Finset Module
noncomputable section
open scoped Classical

universe u v w
variable {F : Type u} {I : Type v} {J : Type w} [Field F] [Fintype I]
    {C : Submodule F (I → F)}

def Separated (D : Classes C J) := ∀ i j, i ≠ j → ∃ x, D.rep i x = 0 ∧ D.rep j x ≠ 0

omit [Fintype I] in
theorem separate_column (hC : Effective C) (i j : I)
    (h : ¬ ∃ x : C, x.val i = 0 ∧ x.val j ≠ 0) :
    ∃ a : Fˣ, ∀ x : C, x.val j = (a:F)*x.val i := by
  push Not at h
  obtain ⟨x,hx,hxi⟩ := hC i
  have hrel (y : I → F) (hy : y ∈ C) : y j = (x j / x i)*y i := by
    have H := h ⟨y - (y i / x i) • x,C.sub_mem hy (C.smul_mem _ hx)⟩
      (by simp [div_mul_cancel₀ _ hxi])
    change (y - (y i / x i) • x) j = 0 at H
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_zero] at H
    rw [H]; ring
  have hxj : x j ≠ 0 := by
    obtain ⟨y,hy,hyj⟩ := hC j
    exact fun h0 => hyj (by rw [hrel y hy,h0,zero_div,zero_mul])
  exact ⟨Units.mk0 _ (div_ne_zero hxj hxi),fun y => hrel y y.property⟩

theorem partition (hC : Effective C) :
    ∃ (J : Type (max u v)) (_ : Fintype J) (D : Classes C J), Separated D := by
  let f (i : I) := {x : C | x.val i = 0}
  let J := Set.range f
  let g := Set.rangeFactorization f
  have hg : Function.Surjective g := Set.rangeFactorization_surjective
  choose r hr using hg
  have he (i : I) : f (r (g i)) = f i := congrArg Subtype.val (hr (g i))
  have hh (i : I) : ¬ ∃ x : C, x.val (r (g i)) = 0 ∧ x.val i ≠ 0 := by
    rintro ⟨x,hx,hi⟩
    apply hi
    change x ∈ f i
    rw [← he i]
    exact hx
  choose a ha using fun i => separate_column hC _ _ (hh i)
  refine ⟨J,Fintype.ofFinite J,⟨g,fun j x => x.val (r j),a,fun x i => ha i x,?_,Set.rangeFactorization_surjective⟩,?_⟩
  · intro j
    obtain ⟨x,hx,hi⟩ := hC (r j)
    exact ⟨⟨x,hx⟩,hi⟩
  intro i j hij
  by_contra h
  obtain ⟨b,hb⟩ := separate_column hC (r i) (r j) h
  apply hij
  rw [← hr i,← hr j]
  apply Subtype.ext
  change f (r i) = f (r j)
  ext x
  change x.val (r i) = 0 ↔ x.val (r j) = 0
  rw [hb]
  simp

variable [Fintype F] [DecidableEq F] {p m n : ℕ} [CharP F p]

theorem ratio_moment (hq : Fintype.card F = p^m) (hd : DivisibleBy C (p^(1+m*n)))
    (c : C) (x : Fin n → C) (f : (Fin n → F) → F) :
    ∑ i, (if c.val i = 0 then 0 else f (fun j => (x j).val i / c.val i)) = 0 := by
  induction n generalizing I with
  | zero =>
    have h := hd _ c.property
    simp only [mul_zero,add_zero,pow_one] at h
    have h' : (wt c.val : F) * f 0 = 0 := by
      rw [(CharP.cast_eq_zero_iff F p _).mpr h,zero_mul]
    simp only [wt,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,sum_mul] at h'
    refine Eq.trans (sum_congr rfl fun i _ => ?_) h'
    rw [Subsingleton.elim (fun j => (x j).val i / c.val i) 0]
    split <;> simp
  | succ n ih =>
    have hh (a : F) :
        ∑ i, (if (x 0).val i - a * c.val i = 0 then
          (if c.val i = 0 then 0 else f (fun j => (x j).val i / c.val i)) else 0) = 0 := by
      let z := x 0 - a • c
      let L := restrictCode C (fun i => z.val i = 0)
      let R (y : C) : L.range := ⟨L y,y,rfl⟩
      have hd' := residual_restriction hq (m := m) (by rw [Nat.mul_succ]; omega) hd z.property
      rw [Nat.mul_succ,← add_assoc,Nat.add_sub_cancel] at hd'
      have H := ih hd' (R c) (fun j => R (x j.succ)) (fun v => f (Fin.cons a v))
      rw [← sum_filter,sum_subtype _ (p := fun i => z.val i = 0) (by simp [z])]
      refine Eq.trans (sum_congr rfl fun i _ => ?_) H
      change (if c.val i.val = 0 then 0 else f _) =
        if c.val i.val = 0 then 0 else f (Fin.cons a (fun j => (x j.succ).val i.val / c.val i.val))
      split
      · rfl
      next hi =>
        congr 1
        ext j
        cases j using Fin.cases with
        | zero =>
          rw [Fin.cons_zero,div_eq_iff hi]
          exact sub_eq_zero.mp i.property
        | succ => rfl
    have H := sum_eq_zero (s := univ) fun a _ => hh a
    rw [sum_comm] at H
    refine Eq.trans (sum_congr rfl fun i _ => ?_) H
    by_cases hi : c.val i = 0
    · simp [hi]
    simp [hi,sub_eq_zero,← div_eq_iff hi]


variable [Fintype J] (D : Classes C J) (c : C)

def level (n : ℕ) : Submodule F (J → F) :=
  Submodule.span F {v | ∃ (x : Fin n → C) (f : (Fin n → F) → F),
    ∀ j, v j = f (fun i => D.rep j (x i) / D.rep j c)}

omit [Fintype I] [Fintype F] [DecidableEq F] [Fintype J] in
theorem level_mul {a b : ℕ} {f g : J → F} (hf : f ∈ level D c a) (hg : g ∈ level D c b) :
    f*g ∈ level D c (a+b) := by
  induction hf using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul z x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  | mem v hv =>
    induction hg using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul z x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
    | mem w hw =>
      obtain ⟨x,f,hf⟩ := hv
      obtain ⟨y,g,hg⟩ := hw
      refine Submodule.subset_span ⟨Fin.append x y,
        fun t => f (fun i => t (Fin.castAdd b i)) * g (fun i => t (Fin.natAdd a i)),?_⟩
      intro j
      simp [hf,hg]

omit [Fintype I] [Fintype F] [DecidableEq F] [Fintype J] in
theorem level_one (n : ℕ) : (1 : J → F) ∈ level D c n :=
  Submodule.subset_span ⟨0,fun _ => 1,fun _ => rfl⟩

omit [Fintype I] [Fintype F] [DecidableEq F] [Fintype J] in
theorem level_mono {a b : ℕ} (hab : a ≤ b) : level D c a ≤ level D c b := by
  intro f hf
  simpa only [mul_one,Nat.add_sub_of_le hab] using level_mul D c hf (level_one D c (b-a))

theorem vanishing (hq : Fintype.card F = p^m) (hd : DivisibleBy C (p^(1+m*n)))
    {v : J → F} (hv : v ∈ level D c n) :
    ∑ j, (D.mult j:F) * (if D.rep j c = 0 then 0 else v j) = 0 := by
  induction hv using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    have H := congrArg₂ (· + ·) hx hy
    rw [← sum_add_distrib,add_zero] at H
    refine Eq.trans ?_ H
    apply sum_congr rfl
    intro j _
    split <;> simp [mul_add]
  | smul z x _ hx =>
    have H := congrArg (z * ·) hx
    rw [mul_sum,mul_zero] at H
    refine Eq.trans ?_ H
    apply sum_congr rfl
    intro j _
    split <;> simp [mul_left_comm]
  | mem v hv =>
    obtain ⟨x,f,hf⟩ := hv
    have H := ratio_moment hq hd c x f
    rw [← Fintype.sum_fiberwise D.π] at H
    refine Eq.trans (sum_congr rfl fun j _ => ?_) H
    rw [← nsmul_eq_mul,Classes.mult,← card_univ,← sum_const,hf]
    apply sum_congr rfl
    intro i _
    simp only [D.eval c,D.eval (x _),i.property,mul_div_mul_left _ _ (D.coeff i.val).ne_zero,
      mul_eq_zero,Units.ne_zero, false_or]

end
end InfoTheory.PaperProofs.DivisibleMonomialHull

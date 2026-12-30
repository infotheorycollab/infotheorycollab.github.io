module

public import InfoTheory.PaperProofs.DivisibleMonomialHullSupport.Singularity
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.Norm.Basic

@[expose] public section

namespace InfoTheory.PaperProofs.DivisibleMonomialHull

open Finset Module
noncomputable section
open scoped Classical
variable {F I J : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [Fintype J]

def lineEval (F : Type*) [Field F] : F × F →ₗ[F] (Option F → F) where
  toFun x t := match t with
    | none => x.2
    | some a => x.1 + a*x.2
  map_add' x y := by ext t; cases t <;> simp; ring
  map_smul' a x := by ext t; cases t <;> simp; ring

def simplex (F : Type*) [Field F] := (lineEval F).range

omit [Fintype F] [DecidableEq F] in
theorem simplex_dim : finrank F (simplex F) = 2 := by
  have hi : Function.Injective (lineEval F) := by
    intro x y h
    exact Prod.ext (by simpa [lineEval] using congrFun h (some 0)) (congrFun h none)
  rw [simplex, LinearMap.finrank_range_of_inj hi, Module.finrank_prod]
  simp

omit [Fintype F] [DecidableEq F] in
theorem simplex_eff : Effective (simplex F) := by
  intro i
  cases i with
  | none => exact ⟨_,⟨(0,1),rfl⟩,one_ne_zero⟩
  | some a => exact ⟨_,⟨(1,0),rfl⟩,by simp [lineEval]⟩

theorem simplex_dvd : DivisibleBy (simplex F) (Fintype.card F) := by
  rintro _ ⟨⟨x,y⟩,rfl⟩
  unfold wt
  rw [Fintype.sum_option]
  by_cases hy : y = 0
  · simp [lineEval,hy]
    split <;> simp
  have hz (t : F) : x + t * y = 0 ↔ t = -x / y := by
    rw [eq_div_iff hy, add_comm, add_eq_zero_iff_eq_neg]
  have h : (∑ t : F, if t = -x/y then 1 else 0 : ℕ) = 1 := by simp
  have hc : (∑ t : F, if t = -x/y then 0 else 1 : ℕ) + 1 = Fintype.card F := by
    conv_lhs => rhs; rw [← h]
    rw [← sum_add_distrib]
    simpa using (sum_congr (s₁ := (univ : Finset F)) rfl
      (fun t _ => show (if t = -x/y then 0 else 1 : ℕ) +
        (if t = -x/y then 1 else 0 : ℕ) = 1 by split <;> simp))
  simpa [lineEval,hy,hz,add_comm] using (show Fintype.card F ∣
    (∑ t : F, if t = -x/y then 0 else 1 : ℕ) + 1 by rw [hc])

theorem simplex_moments (h : hMax 1 (simplex F) = 2) :
    ∃ w : Option F → Fˣ, (∑ t, (w (some t) : F)^2) = 0 ∧
      (∑ t, (w (some t) : F)^2 * t) = 0 ∧
      (w none : F)^2 + (∑ t, (w (some t) : F)^2 * t^2) = 0 := by
  obtain ⟨w,hw⟩ := (hMax_eq_iff _ _).mp (h.trans simplex_dim.symm)
  have ha := hw _ ⟨(1,0),rfl⟩ _ ⟨(1,0),rfl⟩
  have hb := hw _ ⟨(1,0),rfl⟩ _ ⟨(0,1),rfl⟩
  have hc := hw _ ⟨(0,1),rfl⟩ _ ⟨(0,1),rfl⟩
  exact ⟨w,by simpa [form,Fintype.sum_option,lineEval] using ha,
    by simpa [form,Fintype.sum_option,lineEval] using hb,
    by simpa [form,Fintype.sum_option,lineEval,mul_assoc,← sq] using hc⟩

theorem four_affine (hq : Fintype.card F = 4) (w : F → F)
    (ha : ∑ t, w t = 0) (hb : ∑ t, w t * t = 0)  :
    ∀ a, w a = (∑ t, w t*t^2)*(3*a) - ∑ t, w t * t^3 := by
  intro a
  have he (t : F) : w t * (t-a)^3 = w t - (if t = a then w t else 0) := by
    split
    · subst t; simp
    next h =>
      have := FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr h)
      rw [hq] at this
      rw [this,mul_one,sub_zero]
  have H := sum_congr (s₁ := univ) rfl fun t _ => he t
  have ep (t : F) : w t * (t-a)^3 =
      w t * t^3 - w t*t^2*(3*a) + w t*t*(3*a^2) - w t*a^3 := by ring
  simp only [ep,sum_sub_distrib,sum_add_distrib,← sum_mul,ha,hb,zero_mul,
    sub_zero,add_zero,sum_ite_eq',mem_univ,ite_true,zero_sub] at H
  linear_combination H

theorem five_constant [CharP F 5] (hq : Fintype.card F = 5) (w : F → Fˣ)
    (ha : ∑ t, (w t : F)^2 = 0) : ∃ c : F, ∀ a, (w a : F)^2 = c := by
  let S := univ.filter fun t => (w t : F)^2 = 1
  have he (t : F) : (w t : F)^2 + 1 = if t ∈ S then (2 : F) else 0 := by
    simp only [S,mem_filter,mem_univ,true_and]
    split
    next h => rw [h,one_add_one_eq_two]
    next h =>
      have hh := FiniteField.pow_card_sub_one_eq_one _ (w t).ne_zero
      rw [hq] at hh
      exact (mul_eq_zero.mp (show ((w t : F)^2-1)*((w t : F)^2+1) = 0 by
        linear_combination hh)).resolve_left (sub_ne_zero.mpr h)
  have h2 : (2 : F) ≠ 0 := fun h => (by decide : ¬ 5 ∣ 2)
    ((CharP.cast_eq_zero_iff F 5 2).mp (by simpa using h))
  have H := sum_congr (s₁ := univ) rfl fun t _ => he t
  rw [sum_add_distrib,ha,zero_add,sum_const,card_univ,hq,← sum_filter,
    show univ.filter (· ∈ S) = S by ext; simp,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    CharP.cast_eq_zero F 5,zero_mul] at H
  have hu := (CharP.cast_eq_zero_iff F 5 S.card).mp ((mul_eq_zero.mp H.symm).resolve_right h2)
  have hm := S.card_le_univ
  rcases hu with ⟨k,hk⟩
  by_cases h : S.card = 0
  · refine ⟨-1,fun a => ?_⟩
    have := he a
    rw [card_eq_zero.mp h] at this
    simpa [eq_neg_iff_add_eq_zero] using this
  have hu : S = univ := eq_univ_of_card S (by omega)
  exact ⟨1,fun a => (mem_filter.mp (show a ∈ S by rw [hu]; simp)).2⟩

theorem simplex_bad (hq : Fintype.card F = 4 ∨ Fintype.card F = 5 ∧ CharP F 5) :
    hMax 1 (simplex F) ≤ 1 := by
  have hm := (hMax_le 1 (simplex F)).trans_eq simplex_dim
  by_contra! hs
  obtain ⟨v,ha,hb,hc⟩ := simplex_moments (F := F) (by omega)
  have hs2 := FiniteField.sum_pow_lt_card_sub_one F 2 (by rcases hq with h|⟨h,_⟩ <;> omega)
  have hh : ∃ c : F, ∀ a, (v (some a) : F)^2 = c := by
    rcases hq with h|⟨h,h5⟩
    · let w := fun t => (v (some t) : F)^2
      let a := (∑ t, w t*t^2)*3
      let b := ∑ t, w t*t^3
      have hh (t : F) : w t = a*t-b := by
        rw [four_affine h w ha hb t]
        unfold a b
        ring
      by_cases hz : a = 0
      · exact ⟨-b,fun t => by simpa [hz] using hh t⟩
      have hf := hh (b/a)
      rw [mul_div_cancel₀ _ hz,sub_self] at hf
      exact (pow_ne_zero 2 (v (some (b/a))).ne_zero hf).elim
    exact five_constant h (fun t => v (some t)) ha
  obtain ⟨c,hc'⟩ := hh
  simp only [hc',← mul_sum,hs2,mul_zero,add_zero] at hc
  exact pow_ne_zero _ (v none).ne_zero hc

/-- Arbitrary finite coordinate sets give upper witnesses after relabelling. -/
theorem upper_witness {p l k a : ℕ} (C : Submodule F (I → F)) (he : Effective C)
    (hd : DivisibleBy C (delta p l)) (hk : finrank F C = k) (hh : hMax (p^l) C ≤ a) :
    muStar F p l k ≤ a := by
  let E := Fintype.equivFin I
  let L : C →ₗ[F] (Fin (Fintype.card I) → F) :=
    { toFun := fun x i => x.val (E.symm i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective L := by
    intro x y h
    exact Subtype.ext (funext fun i => by simpa [L] using congrFun h (E i))
  let D := L.range
  let B := LinearEquiv.ofInjective L hinj
  suffices h : hMax (p^l) D ≤ a by
    refine le_trans (csInf_le (OrderBot.bddBelow _) ?_) h
    refine ⟨_,D,?_,?_,(LinearMap.finrank_range_of_inj hinj).trans hk,rfl⟩
    · intro i
      obtain ⟨x,hx,hxi⟩ := he (E.symm i)
      exact ⟨_,⟨⟨x,hx⟩,rfl⟩,hxi⟩
    rintro _ ⟨x,rfl⟩
    unfold wt
    rw [← Equiv.sum_comp E]
    simpa [L,wt] using hd x x.property
  obtain ⟨v,hv⟩ := hMax_attained (p^l) D
  rw [hv]
  let H := scaledHull (p^l) D v
  let w : I → Fˣ := v ∘ E
  have hm : H.map B.symm.toLinearMap ≤ scaledHull (p^l) C w := by
    rintro _ ⟨x,hx,rfl⟩ y hy
    obtain ⟨z,rfl⟩ := B.surjective x
    have h := hx (L ⟨y,hy⟩) ⟨_,rfl⟩
    unfold form at h
    rw [← Equiv.sum_comp E] at h
    change form _ _ (B.symm (B z)).val y = 0
    rw [B.symm_apply_apply]
    change (∑ i, (v (E i) : F)^(1+p^l)*z.val (E.symm (E i))*y (E.symm (E i))^(p^l)) = 0 at h
    simpa [form,w] using h
  have hc := Submodule.finrank_mono hm
  rw [LinearEquiv.finrank_map_eq] at hc
  exact hc.trans ((le_sup (f := fun u => finrank F (scaledHull (p^l) C u)) (mem_univ w)).trans hh)

theorem four_min [CharP F 2] (hq : Fintype.card F = 4) : muStar F 2 0 2 = 1 := by
  refine le_antisymm (upper_witness _ simplex_eff ?_ simplex_dim (simplex_bad (.inl hq)))
    (muStar_pos (by rw [hq]; decide) (by decide))
  simpa [delta,hq] using (simplex_dvd (F := F))

theorem five_min [CharP F 5] (hq : Fintype.card F = 5) : muStar F 5 0 2 = 1 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine le_antisymm (upper_witness _ simplex_eff ?_ simplex_dim
    (simplex_bad (.inr ⟨hq,inferInstance⟩))) (muStar_pos (by rw [hq]; decide) (by decide))
  simpa [delta,hq] using (simplex_dvd (F := F))

def concatenate (C : Submodule F (I → F)) (D : Submodule F (J → F)) :
    (C × D) →ₗ[F] (I ⊕ J → F) where
  toFun x := Sum.elim x.1.val x.2.val
  map_add' x y := by ext i; cases i <;> rfl
  map_smul' a x := by ext i; cases i <;> rfl

omit [Fintype F] [DecidableEq F] [Fintype I] [Fintype J] in
theorem concatenate_inj (C : Submodule F (I → F)) (D : Submodule F (J → F)) :
    Function.Injective (concatenate C D) := fun _ _ h =>
  Prod.ext (Subtype.ext (funext fun i => congrFun h (.inl i)))
    (Subtype.ext (funext fun j => congrFun h (.inr j)))

theorem concatenate_hull (C : Submodule F (I → F)) (D : Submodule F (J → F)) :
    hMax 1 (concatenate C D).range ≤ hMax 1 C + hMax 1 D := by
  let L := concatenate C D
  let B := LinearEquiv.ofInjective L (concatenate_inj C D)
  obtain ⟨v,hv⟩ := hMax_attained 1 L.range
  let H := scaledHull 1 L.range v
  let K := scaledHull 1 C (v ∘ Sum.inl)
  let T := scaledHull 1 D (v ∘ Sum.inr)
  have hm : H.map B.symm.toLinearMap ≤ K.prod T := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,rfl⟩ := B.surjective x
    change B.symm (B z) ∈ K.prod T
    rw [B.symm_apply_apply]
    change ∀ y ∈ L.range, form 1 _ (L z) y = 0 at hx
    constructor
    · intro y hy
      have h := hx (L (⟨y,hy⟩,0)) ⟨_,rfl⟩
      simpa [form,Fintype.sum_sum_type,L,concatenate] using h
    intro y hy
    have h := hx (L (0,⟨y,hy⟩)) ⟨_,rfl⟩
    simpa [form,Fintype.sum_sum_type,L,concatenate] using h
  have hc := Submodule.finrank_mono hm
  let E : K.prod T ≃ₗ[F] K × T :=
    { toFun := fun x => (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩)
      invFun := fun x => ⟨(x.1.val,x.2.val),x.1.property,x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let : Free F K := Module.Free.of_divisionRing F K
  let : Free F T := Module.Free.of_divisionRing F T
  rw [LinearEquiv.finrank_map_eq,E.finrank_eq,Module.finrank_prod] at hc
  change hMax 1 L.range ≤ _
  rw [hv]
  exact hc.trans (Nat.add_le_add
    (le_sup (f := fun w => finrank F (scaledHull 1 C w)) (mem_univ (v ∘ Sum.inl)))
    (le_sup (f := fun w => finrank F (scaledHull 1 D w)) (mem_univ (v ∘ Sum.inr))))

theorem add_simplex {p : ℕ} [CharP F p] (hq : Fintype.card F = delta p 0)
    (hb : hMax 1 (simplex F) ≤ 1) (k : ℕ) :
    muStar F p 0 (k+2) ≤ muStar F p 0 k + 1 := by
  obtain ⟨n,C,he,hd,hk,ha⟩ := Nat.sInf_mem (candidates (F := F) (p := p) 0 k)
  let D := simplex F
  let L := concatenate C D
  refine upper_witness L.range ?_ ?_ ?_ ?_
  · rintro (i | j)
    · obtain ⟨x,hx,hxi⟩ := he i
      exact ⟨_,⟨(⟨x,hx⟩,0),rfl⟩,hxi⟩
    obtain ⟨x,hx,hxj⟩ := simplex_eff (F := F) j
    exact ⟨_,⟨(0,⟨x,hx⟩),rfl⟩,hxj⟩
  · rintro _ ⟨⟨x,y⟩,rfl⟩
    unfold wt
    rw [Fintype.sum_sum_type]
    exact dvd_add (hd _ x.property) (hq ▸ simplex_dvd _ y.property)
  · rw [LinearMap.finrank_range_of_inj (concatenate_inj C D),Module.finrank_prod,hk,simplex_dim]
  change hMax 1 C = muStar F p 0 k at ha
  rw [pow_zero]
  exact (concatenate_hull C D).trans (Nat.add_le_add ha.le hb)

theorem small_upper {p : ℕ} [CharP F p] (hq : Fintype.card F = delta p 0)
    (hb : hMax 1 (simplex F) ≤ 1) :
    ∀ k, muStar F p 0 k ≤ (k+1)/2
  | 0 => muStar_le 0 0
  | 1 => muStar_le 0 1
  | k+2 => by
    have hi := small_upper hq hb k
    have hu := add_simplex hq hb k
    omega

theorem four_three_four [CharP F 2] (hq : Fintype.card F = 4) :
    muStar F 2 0 3 = 2 ∧ muStar F 2 0 4 = 2 := by
  have hu := small_upper (p := 2) hq (simplex_bad (.inl hq))
  exact ⟨le_antisymm (hu 3) (charTwo_hull_two hq.ge (by decide)),
    le_antisymm (hu 4) (charTwo_hull_two hq.ge (by decide))⟩

theorem hull_le_max (e : ℕ) (C : Submodule F (I → F)) (v : I → Fˣ) :
    finrank F (scaledHull e C v) ≤ hMax e C :=
  le_sup (f := fun v => finrank F (scaledHull e C v)) (mem_univ v)

omit [DecidableEq F] in
/-- In the unscaled line Gram pairing only the coordinate at infinity survives. -/
theorem simplex_form (hq : 4 ≤ Fintype.card F) {x y : Option F → F}
    (hx : x ∈ simplex F) (hy : y ∈ simplex F) : ∑ i, x i*y i = x none*y none := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  rw [Fintype.sum_option]
  refine add_eq_left.mpr ?_
  have he (t : F) : lineEval F a (some t)*lineEval F b (some t) =
      a.1*b.1*t^0 + (a.1*b.2+a.2*b.1)*t^1 + a.2*b.2*t^2 := by simp [lineEval]; ring
  simp only [he,sum_add_distrib,← mul_sum,
    FiniteField.sum_pow_lt_card_sub_one F 0 (by omega),
    FiniteField.sum_pow_lt_card_sub_one F 1 (by omega),
    FiniteField.sum_pow_lt_card_sub_one F 2 (by omega),mul_zero,add_zero]

theorem simplex_subcode (hq : 4 ≤ Fintype.card F) (C : Submodule F (I × Option F → F))
    (h : ∀ x ∈ C, ∀ i, (fun j => x (i,j)) ∈ simplex F) :
    finrank F C - Fintype.card I ≤ hMax 1 C := by
  let L : C →ₗ[F] (I → F) :=
    { toFun := fun x i => x.val (i,none)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hk : LinearMap.ker L ≤ scaledHull 1 C 1 := by
    intro x hx y hy
    simp only [form,Fintype.sum_prod_type,Pi.one_apply,Units.val_one,one_pow,one_mul,pow_one]
    apply sum_eq_zero
    intro i _
    exact (simplex_form hq (h x x.property i) (h y hy i)).trans
      ((congrArg (· * y (i,none)) (congrFun (LinearMap.mem_ker.mp hx) i)).trans (zero_mul _))
  have hr := L.range.finrank_le
  rw [finrank_pi] at hr
  have ha := L.finrank_range_add_finrank_ker
  exact le_trans (by omega : finrank F C - Fintype.card I ≤ finrank F (LinearMap.ker L))
    ((Submodule.finrank_mono hk).trans
      (hull_le_max 1 C 1))
end
end InfoTheory.PaperProofs.DivisibleMonomialHull

namespace InfoTheory.PaperProofs.DivisibleMonomialHull
open Finset Module
noncomputable section
open scoped Classical
variable {F I : Type*} [Field F] [Fintype I] [Fintype F] [DecidableEq F]
  {C : Submodule F (I → F)} {p : ℕ} [CharP F p] [ExpChar F p]

open Polynomial in
omit [DecidableEq F] [CharP F p] [ExpChar F p] in
theorem first_derivative (u x y : I → F) (n : ℕ) (hn : n < Fintype.card F)
    (hn' : (n : F) ≠ 0) (h : ∀ t : F, ∑ i, u i*(x i+t*y i)^n = 0) :
    ∑ i, u i*y i*x i^(n-1) = 0 := by
  let g := fun i => Polynomial.C (u i) *
    (Polynomial.C (x i) + X*Polynomial.C (y i))^n
  have hd : natDegree (∑ i, g i) ≤ n := by
    refine natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)
    exact (natDegree_C_mul_le _ _).trans (by
      rw [natDegree_pow]
      have ht := natDegree_add_le (Polynomial.C (x i)) (X*Polynomial.C (y i))
      have hm := natDegree_mul_C_le X (y i)
      simp only [natDegree_C,natDegree_X] at ht hm
      exact (Nat.mul_le_mul_left _ (show natDegree (Polynomial.C (x i) +
        X*Polynomial.C (y i)) ≤ 1 by omega)).trans (by simp))
  have hz : ∑ i, g i = 0 := by
    apply eq_zero_of_forall_eval_zero_of_natDegree_lt_card
    · intro t; simpa [g,eval_finsetSum,mul_comm t] using h t
    simpa [Nat.card_eq_fintype_card] using hd.trans_lt hn
  have hh := congrArg (fun f => eval 0 (derivative f)) hz
  simp only [g,map_sum,derivative_mul,derivative_C,derivative_pow,derivative_X,map_add,
    zero_mul,zero_add,one_mul,add_zero,map_zero,eval_finsetSum,eval_mul,eval_C,eval_add,
    eval_X,eval_pow,eval_zero] at hh
  apply (mul_eq_zero.mp (show (n:F) * (∑ i, u i*y i*x i^(n-1)) = 0 from ?_)).resolve_left hn'
  rw [mul_sum]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) hh
  ring

omit [DecidableEq F] [ExpChar F p] in
theorem extract_digits (u : I → F) (σ : F ≃+* F) {n d : ℕ}
    (hn : n < Fintype.card F) (hn' : p ∣ n+1)
    (h : ∀ x ∈ C, ∑ i, u i*(σ (x i))^n = 0)
    {w : I → F} (hw : w ∈ C ^ d) (hd : d < p) :
    ∀ x ∈ C, ∑ i, u i*σ (w i)*(σ (x i))^(n-d) = 0 := by
  induction hw using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    intro x hx
    change (∑ i, u i * σ r * σ (x i)^(n-0)) = 0
    simp only [Nat.sub_zero,mul_right_comm (u _) (σ r),← sum_mul,h x hx,zero_mul]
  | add z v d hz hv ih iz =>
    intro x hx
    simp only [Pi.add_apply,map_add,mul_add,add_mul,sum_add_distrib,ih hd x hx,iz hd x hx,zero_add]
  | mem_mul y hy d z hz ih =>
    intro x hx
    have hdn : d < n := by
      have := Nat.le_of_dvd (Nat.succ_pos n) hn'
      omega
    have h0 : ((n-d : ℕ) : F) ≠ 0 := by
      intro hh
      have hdvd : p ∣ d + 1 := by
        have hh' := (CharP.cast_eq_zero_iff F p _).mp hh
        have : p ∣ n + 1 - (n-d) := Nat.dvd_sub hn' hh'
        rwa [show n+1-(n-d) = d+1 by omega] at this
      have := Nat.le_of_dvd (Nat.succ_pos d) hdvd
      omega
    have hh := first_derivative (fun i => u i*σ (z i)) (σ ∘ x) (σ ∘ y) (n-d) (by omega) h0
      (fun t => by
        simpa [Function.comp] using ih (by omega) _ (C.add_mem hx (C.smul_mem (σ.symm t) hy)))
    simpa only [Pi.mul_apply,map_mul,Function.comp_apply,← mul_assoc,
      show n-(d+1) = n-d-1 by omega,mul_right_comm (u _) (σ (y _))] using hh

omit [DecidableEq F] in
theorem digit_product (u : I → F) (r : ℕ) (hsmall : p^r ≤ Fintype.card F)
    (h : ∀ x ∈ C, ∑ i, u i*x i^(p^r-1) = 0)
    (w : ℕ → I → F) (hw : ∀ j < r, w j ∈ C ^ (p-1)) :
    ∑ i, u i * ∏ j ∈ range r, (w j i)^(p^j) = 0 := by
  have hp := (CharP.char_is_prime F p).pos
  suffices H : ∀ (a b : ℕ) (v : I → F), a + b = r →
      (∀ x ∈ C, ∑ i, v i * (x i^(p^a))^(p^b-1) = 0) →
      ∑ i, v i * ∏ j ∈ range b, (w (a+j) i)^(p^(a+j)) = 0 by
    simpa using H 0 r u (by simp) (by simpa using h)
  intro a b
  induction b generalizing a with
  | zero =>
    intro v _ hv
    simpa using hv 0 C.zero_mem
  | succ b ih =>
    intro v hab hv
    have ha : a < r := by omega
    have hlt : p^(b+1) - 1 < Fintype.card F :=
      lt_of_lt_of_le (Nat.sub_lt (pow_pos hp _) (by decide))
        ((Nat.pow_le_pow_right hp (show b+1 ≤ r by omega)).trans hsmall)
    have hdvd : p ∣ p^(b+1) - 1 + 1 := by
      rw [Nat.sub_add_cancel (pow_pos hp _),pow_succ]
      exact dvd_mul_left _ _
    have hh := extract_digits v (iterateFrobeniusEquiv F p a) hlt hdvd hv (hw a ha) (by omega)
    have hp' : p^(b+1) - 1 - (p-1) = p*(p^b-1) := by
      rw [pow_succ',Nat.mul_sub,mul_one]
      omega
    have he (x : F) : (x^(p^a))^(p^(b+1)-1-(p-1)) = (x^(p^(a+1)))^(p^b-1) := by
      rw [hp',pow_mul,← pow_mul x,← pow_succ]
    have hi := ih (a+1) (fun i => v i * w a i^(p^a)) (by omega) (by
      simpa only [iterateFrobeniusEquiv_def,he] using hh)
    refine Eq.trans (sum_congr rfl fun i _ => ?_) hi
    rw [prod_range_succ',Nat.add_zero,← mul_assoc]
    rw [mul_right_comm]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    rw [show a+(j+1)=a+1+j by omega]

omit [ExpChar F p] in
theorem polarization {m : ℕ} (hq : Fintype.card F = p^m) (hd : DivisibleBy C p)
    (w : ℕ → I → F) (hw : ∀ j < m, w j ∈ C ^ (p-1)) :
    ∑ i, ∏ j ∈ range m, (w j i)^(p^j) = 0 := by
  let : Fact (Nat.Prime p) := ⟨CharP.char_is_prime F p⟩
  have hn : Fintype.card F - 1 ≠ 0 := Nat.sub_ne_zero_of_lt Fintype.one_lt_card
  have hh (x : I → F) (hx : x ∈ C) : ∑ i, (1 : F)*x i^(p^m-1) = 0 := by
    have h := (CharP.cast_eq_zero_iff F p _).mpr (hd _ hx)
    unfold wt at h
    rw [Nat.cast_sum] at h
    refine Eq.trans (sum_congr rfl fun i _ => ?_) h
    rw [one_mul,← hq]
    split
    next h0 => rw [h0,zero_pow hn,Nat.cast_zero]
    next h0 => rw [FiniteField.pow_card_sub_one_eq_one _ h0,Nat.cast_one]
  simpa using digit_product (fun _ => 1) m hq.ge hh w hw

omit [Fintype I] [DecidableEq F] [Fintype F] in
theorem homogeneous_prod {J : Type*} (z : J → I → F) (hz : ∀ j, z j ∈ C)
    (s : Finset J) : (∏ j ∈ s, z j) ∈ C ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp; exact ⟨1,map_one _⟩
  | @insert a s ha ih =>
    rw [prod_insert ha,card_insert_of_notMem ha,pow_succ']
    exact Submodule.mul_mem_mul (hz a) ih

omit [ExpChar F p] [DecidableEq F] [Fintype I] in
theorem norm_form (p : ℕ) [CharP F p] {t d : ℕ} (ht : 0 < t) (htd : t ≤ d)
    (z : Fin t → I → F) (hz : ∀ j, z j ∈ C) :
    ∃ w ∈ C ^ d, ∀ i, w i = 0 ↔ ∀ j, z j i = 0 := by
  let : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let : NeZero d := ⟨by omega⟩
  let E := FiniteField.Extension F p d
  let B := Module.finBasisOfFinrankEq F E (FiniteField.finrank_extension F p d)
  let f := fun i => ∑ j, z j i • B (Fin.castLE htd j)
  have hf (i : I) : f i = 0 ↔ ∀ j, z j i = 0 :=
    ⟨Fintype.linearIndependent_iff.mp
      (B.linearIndependent.comp (Fin.castLE htd) (Fin.castLE_injective htd)) (fun j => z j i),
      fun h => by simp [f,h]⟩
  let A := Algebra.leftMulMatrix B
  have hA (a b : Fin d) : (fun i => A (f i) a b) ∈ C := by
    have hs : (fun i => A (f i) a b) =
        ∑ j, A (B (Fin.castLE htd j)) a b • z j := by
      ext i
      simp [A,f,Algebra.leftMulMatrix_eq_repr_mul,Finset.mul_sum,
        Finsupp.finsetSum_apply,mul_comm]
    rw [hs]
    exact Submodule.sum_mem _ (fun j _ => C.smul_mem _ (hz j))
  refine ⟨fun i => Algebra.norm F (f i),?_,fun i => Algebra.norm_eq_zero_iff.trans (hf i)⟩
  let v (σ : Equiv.Perm (Fin d)) (j : Fin d) (i : I) := A (f i) (σ j) j
  have he : (fun i => Algebra.norm F (f i)) =
      ∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • (∏ j, v σ j) := by
    ext i
    rw [Algebra.norm_eq_matrix_det B,Matrix.det_apply,Finset.sum_apply]
    refine sum_congr rfl fun σ _ => ?_
    simp [v,A,Finset.prod_apply]
  rw [he]
  apply Submodule.sum_mem
  intro σ _
  have hv := homogeneous_prod (C := C) (v σ) (fun j => hA _ _) univ
  rw [card_univ,Fintype.card_fin] at hv
  rw [Units.smul_def,← Int.cast_smul_eq_zsmul F]
  exact (C^d).smul_mem _ hv
end
end InfoTheory.PaperProofs.DivisibleMonomialHull

namespace InfoTheory.PaperProofs.DivisibleMonomialHull
open Finset Module
noncomputable section
open scoped Classical
variable {F I : Type*} [Field F] [Fintype I] [Fintype F] [DecidableEq F]
  {C : Submodule F (I → F)} {p m l : ℕ} [CharP F p] [ExpChar F p]

def normLimit (p m l : ℕ) := if 0 < l ∧ Even (m / m.gcd l) then p-2 else max 1 ((p-3)/2)

theorem marks [NeZero m] (hp : Odd p) (hl : l < m) (ht : 2 ≤ normLimit p m l) :
    ∃ a : Fin m → ℕ, normLimit p m l + 1 ≤ a 0 ∧
      (∀ i, a i = 0 ∨ normLimit p m l + 1 ≤ a i) ∧
      ∀ i, a i + a (i + ⟨l,hl⟩) = p-1 := by
  unfold normLimit at ht ⊢
  obtain ⟨r,hr⟩ := hp
  split
  next h =>
    rw [ite_eq_left h] at ht
    let g := m.gcd l
    have hg : 0 < g := Nat.gcd_pos_of_pos_left l (by omega)
    have hc : (m/g).Coprime (l/g) := Nat.coprime_div_gcd_div_gcd hg
    have hm : m/g % 2 = 0 := Nat.even_iff.mp h.2
    have ho : l/g % 2 = 1 := by
      by_contra! hh
      have h2 : 2 ∣ (m/g).gcd (l/g) := Nat.dvd_gcd
        (Nat.dvd_of_mod_eq_zero hm) (Nat.dvd_of_mod_eq_zero (by omega))
      rw [hc.gcd_eq_one] at h2
      omega
    refine ⟨fun i => if i.val/g % 2 = 0 then p-1 else 0,by simp; omega,
      fun i => by dsimp; split <;> omega,?_⟩
    intro i
    have he : (i.val+l)/g = i.val/g + l/g :=
      Nat.add_div_of_dvd_left (Nat.gcd_dvd_right _ _)
    simp only [Fin.val_add_eq_ite]
    by_cases hw : m ≤ i.val + l
    · rw [ite_eq_left hw]
      have hh : (i.val+l-m)/g + m/g = (i.val+l)/g := by
        rw [← Nat.add_div_of_dvd_left (Nat.gcd_dvd_left m l),Nat.sub_add_cancel hw]
      split <;> split <;> omega
    rw [ite_eq_right hw]
    split <;> split <;> omega
  next h =>
    rw [ite_eq_right h] at ht
    refine ⟨fun _ => (p-1)/2,by dsimp; omega,fun _ => .inr (by dsimp; omega),fun _ => by dsimp; omega⟩

omit [CharP F p] [ExpChar F p] [DecidableEq F] in
theorem shift_frob [NeZero m] (hq : Fintype.card F = p^m) (j b : Fin m) (x : F) :
    x^(p^(j+b).val) = (x^(p^j.val))^(p^b.val) := by
  rw [← pow_mul,← pow_add,Fin.val_add_eq_ite]
  split
  next h =>
    conv_rhs => rw [← Nat.sub_add_cancel h,pow_add,pow_mul,← hq,FiniteField.pow_card]
  rfl

omit [ExpChar F p] in
theorem mixed_moments [NeZero m] (hq : Fintype.card F = p^m) (hd : DivisibleBy C p)
    (b : Fin m) (a : Fin m → ℕ) (ha : ∀ j, a j + a (j+b) = p-1)
    (u v : Fin m → I → F) (hu : ∀ j, u j ∈ C ^ a j) (hv : ∀ j, v j ∈ C ^ a j) :
    ∑ i, (∏ j, (u j i)^(p^j.val)) * (∏ j, (v j i)^(p^j.val))^(p^b.val) = 0 := by
  let w (j : Fin m) := u j * v (j-b)
  have hw (j : Fin m) : w j ∈ C ^ (p-1) := by
    rw [← ha (j-b),sub_add_cancel,add_comm,pow_add]
    exact Submodule.mul_mem_mul (hu _) (hv _)
  let W (j : ℕ) := if h : j < m then w ⟨j,h⟩ else 0
  have H := polarization hq hd W (fun j hj => by rw [show W j = w ⟨j,hj⟩ by simp [W,hj]]; exact hw _)
  refine Eq.trans (sum_congr rfl fun i _ => ?_) H
  rw [← Equiv.prod_comp (Equiv.subRight b) (fun j => v j i ^ (p^j.val)),
    ← prod_pow,← prod_mul_distrib,Finset.prod_fin_eq_prod_range]
  refine prod_congr rfl fun j hj => ?_
  have hjm := mem_range.mp hj
  simp only [W,w,dite_eq_left hjm,Pi.mul_apply,mul_pow,show ∀ i, (Equiv.subRight b) i = i-b from fun _ => rfl]
  rw [← shift_frob hq,sub_add_cancel]

omit [ExpChar F p] in
theorem norm_scaling (hp : Odd p) (hl : l < m) (hq : Fintype.card F = p^m)
    (hd : DivisibleBy C p) (hD : 2 ≤ normLimit p m l)
    {t : ℕ} (ht : 0 < t) (htd : t ≤ normLimit p m l)
    (z : Fin t → I → F) (hz : ∀ j, z j ∈ C) :
    ∃ v : I → Fˣ, ∀ j, ∀ y ∈ C,
      form (p^l) (fun i => (v i : F)^(1+p^l)) (z j) y = 0 := by
  let : NeZero m := ⟨by omega⟩
  obtain ⟨a,h0,ha,hb⟩ := marks hp hl hD
  let d (j : Fin m) := a j - (if j = 0 then 1 else 0)
  have hd' (j : Fin m) : ∃ w ∈ C ^ d j, ∀ i, w i = 0 ↔ a j ≠ 0 ∧ ∀ k, z k i = 0 := by
    by_cases hj : a j = 0
    · refine ⟨1,?_,by simp [hj]⟩
      simp [d,hj]
      exact ⟨1,map_one _⟩
    have hj' := (ha j).resolve_left hj
    have htd' : t ≤ d j := by unfold d; split <;> omega
    simpa [hj] using norm_form p ht htd' z hz
  choose w hw hw' using hd'
  let f (i : I) := ∏ j, (w j i)^(p^j.val)
  have hf (i : I) : f i = 0 → ∀ k, z k i = 0 := by
    intro hi
    obtain ⟨j,_,hj⟩ := prod_eq_zero_iff.mp hi
    exact ((hw' j i).mp (eq_zero_of_pow_eq_zero hj)).2
  let v (i : I) := if h : f i = 0 then (1 : Fˣ) else Units.mk0 (f i) h
  let U (x : I → F) (j : Fin m) := w j * (if j = 0 then x else 1)
  have hu (x : I → F) (hx : x ∈ C) (j : Fin m) : U x j ∈ C ^ a j := by
    by_cases hj : j = 0
    · subst j
      have h := Submodule.mul_mem_mul (hw 0) (show x ∈ C^1 by simpa)
      rw [← pow_add,show d 0 + 1 = a 0 by simp [d]; omega] at h
      simpa [U] using h
    simpa [U,hj,d] using hw j
  have hu' (x : I → F) (i : I) : (∏ j, (U x j i)^(p^j.val)) = f i * x i := by
    simp only [U,Pi.mul_apply,mul_pow,prod_mul_distrib,f]
    congr 1
    rw [prod_eq_single_of_mem 0 (mem_univ 0)]
    · simp
    intro j _ hj
    simp [hj]
  refine ⟨v,?_⟩
  intro j y hy
  have H := mixed_moments hq hd ⟨l,hl⟩ a hb (U (z j)) (U y) (hu _ (hz j)) (hu _ hy)
  refine Eq.trans (sum_congr rfl fun i _ => ?_) H
  rw [hu',hu']
  by_cases hi : f i = 0
  · simp [hf i hi j,hi]
  simp only [v,dite_eq_right hi,Units.val_mk0,mul_pow,pow_add,pow_one]
  ring

omit [ExpChar F p] in
theorem norm_lower (hp : Odd p) (hl : l < m) (hq : Fintype.card F = p^m)
    (he : 1+p^l < Fintype.card F-1) (k : ℕ) (hk : 1 ≤ k) :
    min k (normLimit p m l) ≤ muStar F p l k := by
  let : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  by_cases hD : 2 ≤ normLimit p m l
  swap
  · exact le_trans (by omega : min k (normLimit p m l) ≤ 1) (muStar_pos he hk)
  apply muStar_ge
  intro n C _ hd hc
  have hp2 : p ≠ 2 := by obtain ⟨r,hr⟩ := hp; omega
  simp only [delta,hp2,false_and,ite_false] at hd
  let t := min k (normLimit p m l)
  let B := Module.finBasisOfFinrankEq F C hc
  let z := fun j : Fin t => B (Fin.castLE (min_le_left _ _) j)
  obtain ⟨v,hv⟩ := norm_scaling hp hl hq hd hD (by omega : 0 < t)
    (min_le_right _ _) (fun j => (z j).val) (fun j => (z j).property)
  let H := scaledHull (p^l) C v
  let y : Fin t → H := fun j => ⟨z j,hv j⟩
  have hy : LinearIndependent F y := by
    apply LinearIndependent.of_comp H.subtype
    exact B.linearIndependent.comp _ (Fin.castLE_injective _)
  have := hy.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  exact this.trans (hull_le_max _ _ _)
end
end InfoTheory.PaperProofs.DivisibleMonomialHull

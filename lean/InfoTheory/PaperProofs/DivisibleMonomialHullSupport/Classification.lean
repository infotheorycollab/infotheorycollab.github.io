module

public import InfoTheory.PaperProofs.DivisibleMonomialHullSupport.Simplex
public import InfoTheory.PaperProofs.DivisibleMonomialHullSupport.Gram
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.FieldTheory.ChevalleyWarning
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace InfoTheory.PaperProofs.DivisibleMonomialHull
open Finset Module
noncomputable section
open scoped Classical
variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I]
  {C : Submodule F (I → F)} {p l e : ℕ} [CharP F p] [ExpChar F p]

def LineFull (F : Type*) [Field F] [Fintype F] [DecidableEq F] (e : ℕ) :=
  hMax e (simplex F) = 2

def lineTag (a b : F) : Option F := if a = 0 then none else some (b/a)

def lineScalar (a b : F) : F := if a = 0 then b else a

omit [Fintype F] in
theorem line_restore (a b : F) (x : F × F) :
    lineScalar a b * lineEval F x (lineTag a b) = a*x.1 + b*x.2 := by
  by_cases ha : a = 0
  · simp [ha,lineTag,lineScalar,lineEval]
  simp [lineTag,lineScalar,ha,lineEval,mul_add,← mul_assoc,mul_div_cancel₀ _ ha]

omit [ExpChar F p] [Fintype F] in
theorem line_tag_fiber (h : ∀ x ∈ C, p ∣ wt x) (r s : C) (he : ∀ i, r.val i = 0 → s.val i ≠ 0)
    (t : Option F) :
    (Fintype.card {i // lineTag (r.val i) (s.val i) = t} : F) = Fintype.card I := by
  let x : C := match t with
    | none => r
    | some a => s - a • r
  have hh (i : I) : lineTag (r.val i) (s.val i) = t ↔ x.val i = 0 := by
    cases t with
    | none => simp [lineTag,x]
    | some a =>
      by_cases hi : r.val i = 0
      · simp [lineTag,x,hi,he i hi]
      simp [lineTag,x,hi,sub_eq_zero,div_eq_iff hi]
  have hm : Fintype.card {i // lineTag (r.val i) (s.val i) = t} + wt x.val = Fintype.card I := by
    unfold wt
    simp_rw [← hh]
    rw [Fintype.card_subtype,card_filter,← sum_add_distrib]
    simpa using sum_congr (s₁ := (univ : Finset I)) rfl (fun i _ => show
      (if lineTag (r.val i) (s.val i) = t then 1 else 0) +
      (if lineTag (r.val i) (s.val i) = t then 0 else 1) = 1 by split <;> simp)
  have hh' := congrArg (fun n : ℕ => (n : F)) hm
  simpa [((CharP.cast_eq_zero_iff F p _).mpr (h _ x.property))] using hh'

omit [ExpChar F p] in
theorem line_to_all (hC : Effective C) (hd : DivisibleBy C (delta p l))
    (hk : finrank F C = 2) (hf : LineFull F (p^l)) : hMax (p^l) C = 2 := by
  obtain ⟨v,hv⟩ := (hMax_eq_iff _ _).mp (hf.trans simplex_dim.symm)
  let B := Module.finBasisOfFinrankEq F C hk
  let r := B 0
  let s := B 1
  let π (i : I) := lineTag (r.val i) (s.val i)
  let c (i : I) := lineScalar (r.val i) (s.val i)
  let X (x : C) := (B.equivFun x 0,B.equivFun x 1)
  have hx (x : C) (i : I) : x.val i = c i * lineEval F (X x) (π i) := by
    have hh := congrArg (fun z : C => z.val i) (B.sum_equivFun x)
    rw [line_restore]
    simpa only [X,r,s,Fin.sum_univ_two,mul_comm,Submodule.coe_add,Submodule.coe_smul_of_tower,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using hh.symm
  have hc (i : I) : c i ≠ 0 := by
    obtain ⟨x,hx',hi⟩ := hC i
    intro h
    exact hi ((hx ⟨x,hx'⟩ i).trans (by rw [h,zero_mul]))
  have he (i : I) (hr : r.val i = 0) : s.val i ≠ 0 := by
    simpa [c,lineScalar,hr] using hc i
  have h (x : I → F) (hx : x ∈ C) : p ∣ wt x := by
    apply dvd_trans _ (hd _ hx)
    unfold delta
    split
    next h => rw [h.1]; decide
    exact dvd_refl _
  refine Eq.trans ((hMax_eq_iff _ _).mpr ⟨fun i => v (π i) / Units.mk0 _ (hc i),?_⟩) hk
  intro x hxc y hyc
  let a := X ⟨x,hxc⟩
  let b := X ⟨y,hyc⟩
  have H := hv _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
  unfold form at H ⊢
  rw [← Fintype.sum_fiberwise π]
  refine Eq.trans ?_ ((congrArg (fun z => (Fintype.card I : F)*z) H).trans (mul_zero _))
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  rw [← line_tag_fiber h r s he t,← nsmul_eq_mul,← card_univ,← sum_const]
  apply sum_congr rfl
  intro i _
  have ht : π i.val = t := i.property
  have hx' : x i.val = c i * lineEval F a t := (hx ⟨x,hxc⟩ _).trans (congrArg (fun z => c i * lineEval F a z) ht)
  have hy' : y i.val = c i * lineEval F b t := (hx ⟨y,hyc⟩ _).trans (congrArg (fun z => c i * lineEval F b z) ht)
  simp only [Units.val_div_eq_div_val,Units.val_mk0,hx',hy',ht,div_pow,mul_pow,pow_add,pow_one]
  field_simp [hc i]

omit [ExpChar F p] in
theorem line_min (hf : LineFull F (p^l)) : muStar F p l 2 = 2 := by
  apply le_antisymm (muStar_le _ _)
  exact muStar_ge fun _ _ he hd hk => (line_to_all he hd hk hf).ge

def Weight (e : ℕ) (w : F) := ∃ u : Fˣ, (u : F)^(1+e) = w

omit [Fintype F] [DecidableEq F] in
theorem unit_weight : Weight (F := F) e 1 := ⟨1,by simp⟩

def affineTerm (σ : F ≃+* F) (a b : F × F) (t : F) :=
  (a.1+t*a.2)*(σ b.1 + σ t * σ b.2)

omit [DecidableEq F] in
theorem background (σ : F ≃+* F) (hs : ∀ x, σ x = x^e) (he : 1+e < Fintype.card F-1)
    (a b : F × F) : ∑ t, affineTerm σ a b t = 0 := by
  have H (t : F) : affineTerm σ a b t =
      a.1*σ b.1*t^0 + a.2*σ b.1*t^1 + a.1*σ b.2*t^e + a.2*σ b.2*t^(1+e) := by
    unfold affineTerm
    rw [hs t,pow_add,pow_one,pow_zero]
    ring
  simp only [H,sum_add_distrib,← mul_sum,
    FiniteField.sum_pow_lt_card_sub_one F 0 (by omega),
    FiniteField.sum_pow_lt_card_sub_one F 1 (by omega),
    FiniteField.sum_pow_lt_card_sub_one F e (by omega),
    FiniteField.sum_pow_lt_card_sub_one F (1+e) he,mul_zero,add_zero]

theorem perturb (σ : F ≃+* F) (hs : ∀ x, σ x = x^e) (he : 1+e < Fintype.card F-1)
    (w : F → F) (b : F) (hw : ∀ t, Weight e (1 + w t)) (hb : Weight e b)
    (h : ∀ x y, b*x.2*σ y.2 + ∑ t, w t * affineTerm σ x y t = 0) : LineFull F e := by
  choose v hv using hw
  obtain ⟨u,hu⟩ := hb
  let f : Option F → Fˣ := fun i => Option.elim i u v
  refine Eq.trans ((hMax_eq_iff _ _).mpr ⟨f,?_⟩) simplex_dim
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  unfold form
  rw [Fintype.sum_option]
  change (u:F)^(1+e)*x.2*y.2^e + ∑ t, (v t:F)^(1+e)*(x.1+t*x.2)*(y.1+t*y.2)^e = 0
  simp only [hu,hv,← hs,map_add,map_mul,mul_assoc]
  simp only [add_mul (1:F),one_mul,sum_add_distrib]
  change b * (x.2 * σ y.2) +
    ((∑ t, affineTerm σ x y t) + ∑ t, w t * affineTerm σ x y t) = 0
  rw [background σ hs he,zero_add,← mul_assoc,h x y]

theorem four_perturb (σ : F ≃+* F) (hs : ∀ x, σ x = x^e) (he : 1+e < Fintype.card F-1)
    (c z : F) (hz : z ≠ 0) (hz1 : z ≠ 1) (hzn : z ≠ -1)
    (hc : Weight e (1+c)) (hd : Weight e (1-c)) (hb : Weight e (-(c*(z + σ z)))) :
    LineFull F e := by
  let w (t : F) := (if t = 0 then c else 0) + (if t = z+1 then c else 0)
    - (if t = 1 then c else 0) - (if t = z then c else 0)
  have hw (t : F) : Weight e (1+w t) := by
    have h0 : z+1 ≠ 0 := mt add_eq_zero_iff_eq_neg.mp hzn
    have h1 : z+1 ≠ 1 := by simpa
    have h2 : z+1 ≠ z := by simp
    by_cases ht : t = 0
    · simpa [w,ht,Ne.symm hz,Ne.symm h0] using hc
    by_cases ht' : t = z+1
    · simpa [w,ht',h0,h1,h2] using hc
    by_cases h : t = 1
    · simpa [w,h,hz1.symm,h1.symm,sub_eq_add_neg] using hd
    by_cases h' : t = z
    · simpa [w,h',hz,hz1,h2.symm,sub_eq_add_neg] using hd
    simpa [w,h',h,ht,ht'] using (unit_weight (F := F) (e := e))
  apply perturb σ hs he w _ hw hb
  intro x y
  simp only [w,sub_mul,add_mul,ite_mul,zero_mul,sum_sub_distrib,sum_add_distrib,
    sum_ite_eq',mem_univ,ite_true]
  simp only [affineTerm,map_one,map_add,map_zero]
  ring

theorem three_perturb [CharP F 3] (σ : F ≃+* F) (hs : ∀ x, σ x = x^e)
    (he : 1+e < Fintype.card F-1) (c : F) (hc : Weight e (1+c)) (hb : Weight e c) :
    LineFull F e := by
  let w (t : F) := (if t = 0 then c else 0) + (if t = 1 then c else 0)
    + (if t = -1 then c else 0)
  have h3 : (3:F) = 0 := by simpa using CharP.cast_eq_zero F 3
  have hn : (1:F) ≠ -1 := by
    intro h
    apply one_ne_zero (α := F)
    linear_combination h3 - h
  have hw (t : F) : Weight e (1+w t) := by
    by_cases ht : t = 0
    · simpa [w,ht] using hc
    by_cases h : t = 1
    · simpa [w,h,hn] using hc
    by_cases h' : t = -1
    · simpa [w,h',hn.symm] using hc
    simpa [w,h',h,ht] using (unit_weight (F := F) (e := e))
  apply perturb σ hs he w _ hw hb
  intro x y
  simp only [w,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  simp only [affineTerm,map_one,map_neg,map_zero]
  linear_combination (c*x.1*σ y.1 + c*x.2*σ y.2)*h3

end
end InfoTheory.PaperProofs.DivisibleMonomialHull

namespace InfoTheory.PaperProofs.DivisibleMonomialHull
open Finset Module
noncomputable section
open scoped Classical
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m p l e : ℕ}

open Polynomial in
omit [DecidableEq F] in
theorem conic_parameter (hq : 9 < Fintype.card F) (h2 : (2:F) ≠ 0) :
    ∃ c u v : F, c ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ 1+c = u^2 ∧ 1-c = v^2 := by
  let f : F[X] := (1-X^2)*(1+X^2)*(1-X^2+2*X)*(1-X^2-2*X)
  have hf : f ≠ 0 := fun h => one_ne_zero (α := F)
    (by simpa [f] using congrArg (eval 0) h)
  have hd : (X*f).natDegree ≤ 9 := by unfold f; compute_degree!
  obtain ⟨t,ht⟩ := exists_eval_ne_zero_of_natDegree_lt_card (X*f) (mul_ne_zero X_ne_zero hf)
    (by simpa using hd.trans_lt hq)
  simp only [f,eval_mul,eval_sub,eval_one,eval_X,eval_add,eval_pow,eval_ofNat,
    mul_ne_zero_iff] at ht
  obtain ⟨ht,⟨⟨⟨ha,hb⟩,hc⟩,hd'⟩⟩ := ht
  refine ⟨(2^2*t*(1-t^2))/(1+t^2)^2,(1-t^2+2*t)/(1+t^2),(1-t^2-2*t)/(1+t^2),
    div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) ht) ha) (pow_ne_zero _ hb),
    div_ne_zero hc hb,div_ne_zero hd' hb,?_,?_⟩ <;> field_simp <;> ring

open Polynomial in
omit [DecidableEq F] in
theorem choose_target (hq : 5 < Fintype.card F) (a : F) (ha : a ≠ 0) :
    ∃ t : F, t ≠ 0 ∧ t^2 ≠ a ∧ t^2 ≠ -a := by
  let f : F[X] := (X^2-C a)*(X^2+C a)
  have hf : f ≠ 0 := fun h => by simpa [f,ha] using congrArg (eval 0) h
  have hd : (X*f).natDegree ≤ 5 := by unfold f; compute_degree!
  obtain ⟨t,ht⟩ := exists_eval_ne_zero_of_natDegree_lt_card (X*f) (mul_ne_zero X_ne_zero hf)
    (by simpa using hd.trans_lt hq)
  simp only [f,eval_mul,eval_sub,eval_C,eval_X,eval_add,eval_pow,mul_ne_zero_iff,
    sub_ne_zero,ne_eq,add_eq_zero_iff_eq_neg] at ht
  exact ⟨t,ht⟩

omit [DecidableEq F] in
theorem periodic_frob (hq : Fintype.card F = p^m) (x : F) :
    x^((p^l)^(m / Nat.gcd m l)) = x := by
  have hd : m ∣ l*(m / Nat.gcd m l) := by
    obtain ⟨a,ha⟩ := Nat.gcd_dvd_right m l
    refine ⟨a,?_⟩
    calc
      _ = (Nat.gcd m l * a)*(m / Nat.gcd m l) := congrArg (· * (m / Nat.gcd m l)) ha
      _ = _ := by rw [mul_right_comm,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  obtain ⟨a,ha⟩ := hd
  rw [← pow_mul,ha,pow_mul,← hq,FiniteField.pow_card_pow]

omit [DecidableEq F] [Fintype F] in
theorem odd_square {s : ℕ} (hs : Odd s) (hp : ∀ x : F, x^(e^s) = x)
    (x : F) (hx : x ≠ 0) : Weight e (x^2) := by
  have h (n : ℕ) : Weight e (x*x^(e^(2*n+1))) := by
    induction n with
    | zero => exact ⟨Units.mk0 x hx,by simp [pow_add]⟩
    | succ n ih =>
      obtain ⟨v,hv⟩ := ih
      let y := x^(e^(2*n+1))
      have hy : y ≠ 0 := pow_ne_zero _ hx
      refine ⟨v * Units.mk0 _ (div_ne_zero (pow_ne_zero e hy) hy),?_⟩
      rw [Units.val_mul,Units.val_mk0,mul_pow,hv,show 2*(n+1)+1=2*n+1+1+1 by omega,
        pow_succ e (2*n+1+1),pow_mul,pow_succ e (2*n+1),pow_mul x]
      change x*y*(y^e/y)^(1+e)=x*(y^e)^e
      rw [pow_add,pow_one,div_pow]
      field_simp
  obtain ⟨n,rfl⟩ := hs
  simpa only [hp x,← sq] using h n

theorem odd_line (σ : F ≃+* F) (hs : ∀ x, σ x = x^e) (he : 1+e < Fintype.card F-1)
    (hq : 9 < Fintype.card F) (h2 : (2:F) ≠ 0)
    {s : ℕ} (ho : Odd s) (hp : ∀ x : F, x^(e^s) = x) : LineFull F e := by
  let f (x : F) := x + σ x
  have hf : Function.Injective f := by
    intro x y h
    let z := x-y
    have hz : σ z = -z := by
      unfold z
      rw [map_sub]
      unfold f at h
      linear_combination h
    have hi (n : ℕ) : z^(e^(2*n)) = z := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2*(n+1)=2*n+1+1 by omega,pow_succ,pow_mul,pow_succ,pow_mul z,ih,← hs,
          ← hs, hz,map_neg,hz,neg_neg]
    obtain ⟨n,rfl⟩ := ho
    have H := hp z
    rw [pow_succ,pow_mul,hi,← hs,hz] at H
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show 2*z=0 by linear_combination -H)).resolve_left h2)
  obtain ⟨c,u,v,hc,hu,hv,hplus,hminus⟩ := conic_parameter hq h2
  obtain ⟨t,ht,ha,hb⟩ := choose_target (by omega : 5 < Fintype.card F) (2*c) (mul_ne_zero h2 hc)
  obtain ⟨z,hz⟩ := (Finite.surjective_of_injective hf) (-(t^2)/c)
  have H : -(c*(z+σ z)) = t^2 := by
    change -(c*f z) = _
    rw [hz,mul_div_cancel₀ _ hc,neg_neg]
  apply four_perturb σ hs he c z
  · intro h
    simp [h] at H
    exact pow_ne_zero _ ht H.symm
  · intro h
    apply hb
    rw [← H,h,map_one]
    ring
  · intro h
    apply ha
    rw [← H,h,map_neg,map_one]
    ring
  · rw [hplus]; exact odd_square ho hp _ hu
  · rw [hminus]; exact odd_square ho hp _ hv
  rw [H]
  exact odd_square ho hp _ ht

theorem ternary_even [CharP F 3] (σ : F ≃+* F) (hs : ∀ x, σ x = x^e)
    (he : 1+e < Fintype.card F-1) (hm : Even m) (hq : Fintype.card F = 3^m) :
    LineFull F e := by
  have hm4 : Fintype.card F % 4 ≠ 3 := by
    obtain ⟨n,rfl⟩ := hm
    rw [hq,← two_mul,pow_mul]
    have h9 : (3^2:ℕ) ≡ 1 [MOD 4] := by decide
    have hmod := h9.pow n
    rw [one_pow] at hmod
    exact fun h => (by decide : (3:ℕ) ≠ 1%4) (h.symm.trans hmod)
  obtain ⟨i,hi⟩ := FiniteField.isSquare_neg_one_iff.mpr hm4
  have hi0 : i ≠ 0 := by intro h; simp [h] at hi
  have h3 : (3:F) = 0 := by simpa using CharP.cast_eq_zero F 3
  have hsi : σ i = i ∨ σ i = -i := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [sq,sq,← map_mul,← hi,map_neg,map_one]
  refine three_perturb σ hs he 1 ?_ unit_weight
  rcases hsi with h|h
  · refine ⟨Units.mk0 i hi0,?_⟩
    rw [Units.val_mk0,pow_add,pow_one,← hs,h,← hi]
    linear_combination -h3
  have h1 : 1+i ≠ 0 := by
    intro heq
    have ht := congrArg σ heq
    rw [map_add,map_one,h,map_zero] at ht
    apply one_ne_zero (α := F)
    linear_combination h3 - heq - ht
  refine ⟨Units.mk0 _ h1,?_⟩
  rw [Units.val_mk0,pow_add,pow_one,← hs,map_add,map_one,h]
  linear_combination hi
end
end InfoTheory.PaperProofs.DivisibleMonomialHull

namespace InfoTheory.PaperProofs.DivisibleMonomialHull
open Finset Module
noncomputable section
open scoped Classical
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {m l e : ℕ}

open MvPolynomial in
omit [DecidableEq F] in
theorem trace_zero (σ : F ≃+* F) (c : F) (L : Dual (fixed σ) F)
    (hd : 2 < finrank (fixed σ) F) : ∃ y : F, y ≠ 0 ∧ L (c*(y*σ y)) = 0 := by
  let K := fixed σ
  let d := finrank K F
  let b := Module.finBasis K F
  let q : MvPolynomial (Fin d) K := ∑ i, ∑ j, C (L (c*(b i * σ (b j)))) * X i * X j
  have hq : q.totalDegree < Fintype.card (Fin d) := by
    rw [Fintype.card_fin]
    refine lt_of_le_of_lt ?_ hd
    apply totalDegree_finsetSum_le
    intro i _
    apply totalDegree_finsetSum_le
    intro j _
    apply (totalDegree_mul _ _).trans
    refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
    simp
  have h := char_dvd_card_solutions 2 hq
  have h0 : eval (0 : Fin d → K) q = 0 := by simp [q]
  let S := {x : Fin d → K // eval x q = 0}
  let z : S := ⟨0,h0⟩
  have hS : 1 < Fintype.card S := by
    have := Fintype.card_pos_iff.mpr (show Nonempty S from ⟨z⟩)
    exact Nat.le_of_dvd this h
  let : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp hS
  obtain ⟨x,hx⟩ := exists_ne z
  let y := ∑ i, x.val i • b i
  have hy : y ≠ 0 := by
    intro he
    exact hx (Subtype.ext (funext (Fintype.linearIndependent_iff.mp b.linearIndependent x.val he)))
  refine ⟨y,hy,?_⟩
  have hs (a : K) (t : F) : σ (a • t) = a • σ t := by
    change σ ((a : F) * t) = (a : F) * σ t
    rw [map_mul,show σ (a : F) = (a : F) from a.property]
  have hm (i j : Fin d) : L (c*(x.val i • b i * (x.val j • σ (b j)))) =
      L (c*(b i * σ (b j))) * x.val i * x.val j := by
    rw [smul_mul_assoc,mul_smul_comm,mul_smul_comm,mul_smul_comm,map_smul,map_smul]
    change (x.val i * (x.val j * _)) = _
    ring
  have hq' := x.property
  simp only [q,map_sum,map_mul,eval_C,eval_X] at hq'
  unfold y
  simp only [map_sum,hs,sum_mul,mul_sum,hm]
  rw [sum_comm]
  exact hq'

omit [DecidableEq F] in
theorem image_trace (σ : F ≃+* F) (c : F) (hd : 2 < finrank (fixed σ) F) :
    ∃ y : F, y ≠ 0 ∧ ∃ x : F, x + σ x = c*(y*σ y) := by
  let K := fixed σ
  let T : F →ₗ[K] F :=
    { toFun := fun x => x + σ x
      map_add' := fun x y => by simp [add_add_add_comm]
      map_smul' := fun a x => by
        change (a:F)*x + σ ((a:F)*x) = (a:F)*(x+σ x)
        rw [map_mul,show σ (a:F) = (a:F) from a.property,mul_add] }
  have hker : T.ker = Submodule.span K ({1} : Set F) := by
    ext x
    rw [LinearMap.mem_ker,Submodule.mem_span_singleton]
    change x + σ x = 0 ↔ ∃ a : K, (a:F)*1=x
    constructor
    · intro h
      have hx : σ x = x := by
        rw [add_comm] at h
        exact (add_eq_zero_iff_eq_neg.mp h).trans (CharTwo.neg_eq _)
      exact ⟨⟨x,hx⟩,mul_one _⟩
    rintro ⟨a,rfl⟩
    rw [mul_one,show σ (a:F) = (a:F) from a.property,CharTwo.add_self_eq_zero]
  have hr := T.finrank_range_add_finrank_ker
  rw [hker,finrank_span_singleton (one_ne_zero : (1:F) ≠ 0)] at hr
  have hlt : T.range < ⊤ := lt_top_iff_ne_top.mpr fun h => by
    rw [h,finrank_top] at hr
    omega
  obtain ⟨L,hL,hsub⟩ := T.range.exists_le_ker_of_lt_top hlt
  have hk := Dual.finrank_ker_add_one_of_ne_zero hL
  have hEq := Submodule.eq_of_le_of_finrank_eq hsub (by omega)
  obtain ⟨y,hy,hz⟩ := trace_zero σ c L hd
  refine ⟨y,hy,?_⟩
  change c*(y*σ y) ∈ T.range
  rw [hEq]
  exact hz

omit [DecidableEq F] [CharP F 2] in
theorem small_involution (σ : F ≃+* F) (hd : finrank (fixed σ) F ≤ 2) (x : F) :
    σ (σ x) = x := by
  let K := fixed σ
  let τ : F ≃ₐ[K] F := { σ with commutes' := fun z => z.property }
  have h : τ^finrank K F = 1 := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  have h0 := finrank_pos (R := K) (M := F)
  change finrank K F ≤ 2 at hd
  have hh : τ ^ 2 = 1 := by
    rcases (show finrank K F = 1 ∨ finrank K F = 2 by omega) with h1|h2
    · rw [h1,pow_one] at h
      rw [h,one_pow]
    rwa [← h2]
  rw [sq] at hh
  exact congrArg (fun g : F ≃ₐ[K] F => g x) hh

theorem binary_line (σ : F ≃+* F) (hs : ∀ x, σ x = x^e) (he : 1+e < Fintype.card F-1)
    (he' : 1 < e) : LineFull F e := by
  obtain ⟨u,hu⟩ : ∃ u : Fˣ, u^(1+e) ≠ 1 := by
    by_contra! h
    have := Nat.le_of_dvd (by omega : 0 < 1+e) ((FiniteField.forall_pow_eq_one_iff F _).mp h)
    omega
  let c := 1+(u:F)^(1+e)
  have hc : c ≠ 0 := by
    intro h
    have h' := add_eq_zero_iff_eq_neg.mp (show (u:F)^(1+e)+1=0 from (add_comm _ _).trans h)
    exact hu (Units.ext (by simpa [CharTwo.neg_eq] using h'))
  have hw : Weight e (1+c) := by
    unfold c
    rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add]
    exact ⟨u,rfl⟩
  have hw' : Weight e (1-c) := by simpa [sub_eq_add_neg,CharTwo.neg_eq] using hw
  suffices hh : ∃ z : F, z+σ z ≠ 0 ∧ Weight e (c*(z+σ z)) by
    obtain ⟨z,hz,hb⟩ := hh
    apply four_perturb σ hs he c z _ _ _ hw hw'
    · simpa [CharTwo.neg_eq] using hb
    · intro h; simp [h] at hz
    · intro h; simp [h,CharTwo.add_self_eq_zero] at hz
    · intro h; simp [h,CharTwo.add_self_eq_zero] at hz
  by_cases hd : 2 < finrank (fixed σ) F
  · obtain ⟨y,hy,z,hz⟩ := image_trace σ c⁻¹ hd
    refine ⟨z,?_,Units.mk0 y hy,?_⟩
    · rw [hz]
      exact mul_ne_zero (inv_ne_zero hc) (mul_ne_zero hy ((map_ne_zero σ).mpr hy))
    rw [Units.val_mk0,pow_add,pow_one,hz,mul_inv_cancel_left₀ hc,hs]
  obtain ⟨z,hz⟩ : ∃ z : F, σ z ≠ z := by
    by_contra! h
    have h1 (a : Fˣ) : a^(e-1) = 1 := by
      apply mul_right_cancel (b := a)
      rw [← pow_succ,Nat.sub_add_cancel (by omega),one_mul]
      exact Units.ext (by simpa [← hs] using h a)
    have := Nat.le_of_dvd (by omega : 0 < e-1) ((FiniteField.forall_pow_eq_one_iff F _).mp h1)
    omega
  have hz' : z+σ z ≠ 0 := fun h => hz
    ((add_eq_zero_iff_eq_neg.mp ((add_comm _ _).trans h)).trans (CharTwo.neg_eq _))
  have hinv := small_involution σ (le_of_not_gt hd)
  let t := c*(z+σ z)
  have ht : σ t = t := by
    unfold t c
    rw [pow_add,pow_one,← hs,map_mul,map_add,map_add,map_one,map_mul,hinv,hinv,
      mul_comm (σ _),add_comm (σ _)]
  let R := frobeniusEquiv F 2
  obtain ⟨w,hw⟩ := R.surjective t
  have hw0 : w ≠ 0 := fun h => (mul_ne_zero hc hz') (by change t = 0; rw [← hw,h,map_zero])
  have hsw : σ w = w := by
    apply R.injective
    change (σ w)^2 = w^2
    rw [← map_pow,show w^2=t from hw,ht]
  refine ⟨z,hz',Units.mk0 w hw0,?_⟩
  rw [Units.val_mk0,pow_add,pow_one,← hs,hsw,← sq]
  exact hw
end
end InfoTheory.PaperProofs.DivisibleMonomialHull

namespace InfoTheory.PaperProofs.DivisibleMonomialHull
open Finset Module
noncomputable section
open scoped Classical
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m l p : ℕ} [CharP F p]

theorem strict_degree (hp : p.Prime) (hl : l < m) (hq : 3 < p^m)
    (ha : p^m = 4 → l = 0) : 1+p^l < p^m-1 := by
  by_cases hl0 : l = 0
  · simp [hl0]; omega
  have hh := Nat.pow_le_pow_right hp.pos (show l+1 ≤ m by omega)
  rw [pow_succ] at hh
  have hh' : p ≤ p^l := by simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ l by omega)
  have := hp.two_le
  by_cases h : p^l ≤ 2
  · have : 4 < p^m := by omega
    omega
  have := Nat.mul_le_mul_left (p^l) hp.two_le
  omega

theorem odd_two (hp : Odd p) (hl : l < m) (hq : Fintype.card F = p^m)
    (he : 1+p^l < Fintype.card F-1) (hn : Fintype.card F ≠ 5 ∨ l ≠ 0) :
    muStar F p l 2 = 2 := by
  let : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hp3 := (CharP.char_is_prime F p).odd_iff.mp hp
  have hpm : p ≤ p^m := by simpa using Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 1 ≤ m)
  by_cases hD : 2 ≤ normLimit p m l
  · have H := norm_lower hp hl hq he 2 (by decide)
    rw [min_eq_left hD] at H
    exact le_antisymm (muStar_le _ _) H
  have ht (h : Even m) (h3 : p = 3) : muStar F p l 2 = 2 := by
    subst p
    exact line_min (ternary_even (iterateFrobeniusEquiv F 3 l) (fun _ => rfl) he h hq)
  by_cases hs : Even (m / m.gcd l)
  · have hm : Even m := by
      have hh := hs.mul_left (m.gcd l)
      rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at hh
    have hl0 : 0 < l := by
      by_contra! h
      have hl' : l = 0 := by omega
      rw [hl',Nat.gcd_zero_right,Nat.div_self (by omega : 0 < m)] at hs
      exact Nat.not_even_one hs
    simp [normLimit,hs,hl0] at hD
    exact ht hm (by omega)
  by_cases hs' : 9 < Fintype.card F
  · have h2 : (2:F) ≠ 0 := by
      intro h
      have h' := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h)
      have := Nat.le_of_dvd (by decide : 0 < 2) h'
      omega
    exact line_min (odd_line (iterateFrobeniusEquiv F p l) (fun _ => rfl) he hs' h2
      (Nat.not_even_iff_odd.mp hs) (periodic_frob hq))
  simp [normLimit,hs] at hD
  have hm : m ≤ 2 := by
    by_contra! h
    have : 3^3 ≤ p^m := (Nat.pow_le_pow_left hp3 3).trans (Nat.pow_le_pow_right (by omega) h)
    omega
  obtain ⟨u,hu⟩ := hp
  rcases (show m = 1 ∨ m = 2 by omega) with h|h
  · subst m
    rw [pow_one] at hq
    have hl0 : l = 0 := by omega
    rw [hl0,pow_zero] at he
    omega
  apply ht (by rw [h]; decide)
  rw [h,sq] at hq
  nlinarith

/-- The full two-row classification for admissible pairings. -/
theorem two_rows (hl : l < m) (hq : Fintype.card F = p^m) (hlarge : 3 < Fintype.card F)
    (ha : Fintype.card F = 4 → l = 0) :
    muStar F p l 2 = if l = 0 ∧ (Fintype.card F = 4 ∨ Fintype.card F = 5) then 1 else 2 := by
  have hp := CharP.char_is_prime F p
  have he : 1+p^l < Fintype.card F - 1 := by
    rw [hq] at *
    exact strict_degree hp hl hlarge ha
  have hdiv : p ∣ Fintype.card F := hq.symm ▸ dvd_pow_self p (by omega : m ≠ 0)
  split
  next h =>
    obtain ⟨rfl,h4|h5⟩ := h
    · rw [h4] at hdiv
      have hp2 : p = 2 := by
        have h := hp.dvd_of_dvd_pow (n := 2) (m := 2) hdiv
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
      subst p
      exact four_min h4
    rw [h5] at hdiv
    have hp5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hdiv
    subst p
    exact five_min h5
  next h =>
    rcases hp.eq_two_or_odd' with h2|ho
    · subst p
      by_cases h0 : l = 0
      · subst l
        apply converse_euclidean (by omega)
        change 3 ≤ Fintype.card F - 2
        omega
      exact line_min (binary_line (iterateFrobeniusEquiv F 2 l) (fun _ => rfl) he
        (one_lt_pow₀ (by decide) h0))
    exact odd_two ho hl hq he (by omega)
end
end InfoTheory.PaperProofs.DivisibleMonomialHull

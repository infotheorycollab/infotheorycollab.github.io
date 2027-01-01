module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Density
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Families
open Finset Polynomial Real
open scoped Classical
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {g d : ℕ}

abbrev Family (F : Type*) [Field F] (d : ℕ) := {p : F[X] // p.Monic ∧ p.natDegree = d}

def parametrization (F : Type*) [Field F] (d : ℕ) : degreeLT F d ≃ Family F d where
  toFun p := ⟨X^d + (p:F[X]),monic_X_pow_add (mem_degreeLT.mp p.property),by
    have he : (p:F[X]).degree < (X^d:F[X]).degree := by
      rw [degree_X_pow]; exact mem_degreeLT.mp p.property
    rw [natDegree_add_eq_left_of_degree_lt he,natDegree_X_pow]⟩
  invFun p := ⟨(p:F[X])-X^d,by
    have hd : (p:F[X]).degree = d := (degree_eq_natDegree p.property.1.ne_zero).trans
      (by rw [p.property.2])
    apply mem_degreeLT.mpr
    exact (degree_sub_lt_left (hd.trans (degree_X_pow d).symm) p.property.1.ne_zero
      (p.property.1.trans (monic_X_pow d).symm)).trans_eq hd⟩
  left_inv p := Subtype.ext (add_sub_cancel_left _ _)
  right_inv p := Subtype.ext (add_sub_cancel _ _)

def coeffs (F : Type*) [Field F] (d : ℕ) : Family F d ≃ (Fin d → F) :=
  (parametrization F d).symm.trans (degreeLTEquiv F d).toEquiv

local instance familyFinite (d : ℕ) : Fintype (Family F d) :=
  Fintype.ofEquiv _ (coeffs F d).symm

lemma card_family : Fintype.card (Family F d) = Fintype.card F ^ d := by
  rw [Fintype.card_congr (coeffs F d),Fintype.card_fun,Fintype.card_fin]

def bad (F : Type*) [Field F] [Fintype F] (d : ℕ) :=
  univ.filter fun p : Family F d => ¬ Squarefree (p:F[X])

lemma factor (p : Family F d) (hp : p ∈ bad F d) :
    ∃ u v : F[X], u.Monic ∧ v.Monic ∧ Squarefree v ∧ 1 ≤ u.natDegree ∧
      2*u.natDegree + v.natDegree = d ∧ u^2*v = p := by
  obtain ⟨a,b,h,hs⟩ := exists_sq_mul_squarefree (p:F[X])
  have he := congrArg normalize h
  rw [normalize_mul,pow_two,normalize_mul,← pow_two,p.property.1.normalize_eq_self] at he
  have ha : a ≠ 0 := by rintro rfl; simp [p.property.1.ne_zero.symm] at h
  have hb : b ≠ 0 := by rintro rfl; simp [p.property.1.ne_zero.symm] at h
  have hu := monic_normalize ha
  have hv := monic_normalize hb
  have hs' : Squarefree (normalize b) := hs.squarefree_of_dvd (normalize_dvd_iff.mpr dvd_rfl)
  have hn : 1 ≤ (normalize a).natDegree := by
    by_contra! hz
    rw [hu.natDegree_eq_zero.mp (by omega),one_pow,one_mul] at he
    exact (mem_filter.mp hp).2 (he ▸ hs')
  refine ⟨_,_,hu,hv,hs',hn,?_,he⟩
  rw [← hu.natDegree_pow,← (hu.pow 2).natDegree_mul hv,he,p.property.2]

def candidates (F : Type*) [Field F] [Fintype F] (d i : ℕ) : Finset F[X] :=
  univ.image fun z : Family F (i+1) × Family F (d-2*(i+1)) => (z.1:F[X])^2 * z.2

lemma candidates_card (i : ℕ) (hi : 2*(i+1) ≤ d) :
    (candidates F d i).card ≤ Fintype.card F ^ (d-(i+1)) := by
  refine card_image_le.trans_eq ?_
  rw [card_univ,Fintype.card_prod,card_family,card_family,← pow_add]
  congr 1
  omega

lemma telescoping (r : ℕ) (hr : 1 ≤ r) (hd : g ≤ d) :
    (r-1)*(∑ i ∈ range g, r^(d-(i+1))) + r^(d-g) = r^d := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [sum_range_succ,mul_add,add_assoc,← Nat.succ_mul,Nat.succ_eq_add_one, Nat.sub_add_cancel hr,
      ← pow_succ',show d-(g+1)+1=d-g by omega]
    exact ih (by omega)

/-- A union bound over arbitrary monic square factors suffices in place of
the exact squarefree generating function. -/
lemma bad_card :
    (bad F (2*g+1)).card*(Fintype.card F-1) ≤ Fintype.card (Family F (2*g+1)) := by
  let d := 2*g+1
  let r := Fintype.card F
  have hs : (bad F d).image Subtype.val ⊆ (range g).biUnion (candidates F d) := by
    intro p hp
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hp
    obtain ⟨u,v,hu,hv,_,hn,hdeg,he⟩ := factor p hp'
    unfold d at *
    refine mem_biUnion.mpr ⟨u.natDegree-1,mem_range.mpr (by omega),?_⟩
    unfold candidates
    rw [Nat.sub_add_cancel hn]
    exact mem_image.mpr ⟨(⟨u,hu,rfl⟩,⟨v,hv,by omega⟩),mem_univ _,he⟩
  have hc := ((card_le_card hs).trans card_biUnion_le).trans (sum_le_sum (fun i hi =>
    candidates_card (F := F) (d := d) i (by unfold d; have := mem_range.mp hi; omega)))
  rw [card_image_of_injective _ Subtype.val_injective] at hc
  rw [card_family,mul_comm]
  exact (Nat.mul_le_mul_left _ hc).trans ((Nat.le_add_right _ _).trans_eq
    (telescoping (g := g) (d := d) r Fintype.card_pos (by unfold d; omega)))

def chi (x : F) : ℝ := quadraticChar F x

def translate (hd : 2 ≤ d) (u v : F) : Family F d ≃ Family F d :=
  let w : degreeLT F d := ⟨C u * X + C v, by
    rw [mem_degreeLT]
    exact (degree_add_le _ _).trans_lt (max_lt
      (degree_C_mul_X_le _ |>.trans_lt (by exact_mod_cast hd : (1:WithBot ℕ) < d))
      (degree_C_le.trans_lt (by exact_mod_cast (show 0 < d by omega) : (0:WithBot ℕ) < d)))⟩
  (parametrization F d).symm.trans ((Equiv.addRight w).trans (parametrization F d))

def oddData (hd : 2 ≤ d) (ho : ringChar F ≠ 2) : MomentData F (Family F d) where
  eval p x := (p:F[X]).eval x
  translate := translate hd
  shift := by
    intro u v p x
    change eval x (X^d + ((p:F[X]) - X^d + (C u * X + C v))) = _
    rw [← add_assoc,add_sub_cancel]
    simp
  χ := chi
  zero := by unfold chi; exact_mod_cast quadraticChar_sum_zero ho
  energy := by
    have hh (x : F) : chi x ^ 2 = if x ≠ 0 then 1 else 0 := by
      split_ifs with hx
      · unfold chi; exact_mod_cast quadraticChar_sq_one hx
      simp [chi,of_not_not hx]
    simp_rw [hh]
    rw [sum_boole,filter_ne',card_erase_of_mem (mem_univ _),card_univ,
      Nat.cast_sub Fintype.card_pos,Nat.cast_one]

def charSum (p : F[X]) : ℝ := ∑ x, chi (p.eval x)

lemma masked (u v : F[X]) (hu : u.Monic) :
    |charSum (u^2*v)-charSum v| ≤ u.natDegree := by
  let S := univ.filter fun x => u.eval x = 0
  have hc : S.card ≤ u.natDegree := card_le_degree_of_subset_roots
    (fun x hx => (mem_roots hu.ne_zero).mpr (mem_filter.mp hx).2)
  have h (x : F) : |chi ((u^2*v).eval x) - chi (v.eval x)| ≤ if x ∈ S then 1 else 0 := by
    by_cases hx : u.eval x = 0
    · rw [ite_eq_left (show x ∈ S from mem_filter.mpr ⟨mem_univ _,hx⟩)]
      simp only [chi,eval_mul,eval_pow,hx,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul]
      by_cases hv : v.eval x = 0
      · simp [hv]
      have hh := quadraticChar_sq_one hv
      rcases sq_eq_one_iff.mp hh with e|e <;> rw [e] <;> norm_num
    rw [ite_eq_right (show x ∉ S by simp [S,hx])]
    simp [chi,map_mul,quadraticChar_sq_one' hx]
  unfold charSum
  rw [← sum_sub_distrib]
  exact ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => h i))).trans (by
    rw [sum_boole,show univ.filter (fun x => x ∈ S) = S by ext; simp]
    exact_mod_cast hc)

/-- Lemma 6 in odd characteristic. The only geometric bound here is Hasse–Weil
on the smooth models of smaller odd degree. The conclusion gives the
polynomial and a choice of twist. -/
theorem odd_trace (ho : ringChar F ≠ 2) (hg : 2 ≤ g) (hr : 6*(g:ℝ)^2 < Fintype.card F)
    (weil : ∀ v : F[X], v.Monic → Squarefree v → Odd v.natDegree → v.natDegree ≤ 2*g-1 →
      |charSum v| ≤ ((v.natDegree:ℝ)-1)*√(Fintype.card F:ℝ))
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ p : F[X], p.Monic ∧ p.natDegree = 2*g+1 ∧ Squarefree p ∧
      ∃ a : ℝ, (a = charSum p ∨ a = -charSum p) ∧ √(Fintype.card F:ℝ)/2 ≤ σ*a := by
  let D := oddData (d := 2*g+1) (by omega) ho
  let r : ℝ := Fintype.card F
  have hr' : (g:ℝ) ≤ √r := by
    have hh : 6*(g:ℝ)^2 < r := hr
    nlinarith [Real.sq_sqrt (show 0 ≤ r by unfold r; positivity), Real.sqrt_nonneg r]
  have h (p : Family F (2*g+1)) (hp : p ∈ bad F (2*g+1)) : |D.trace p| ≤ 2*g*√r := by
    obtain ⟨u,v,hu,hv,hs,hn,hd,he⟩ := factor p hp
    have hw : |charSum v| ≤ ((v.natDegree:ℝ)-1)*√r :=
      weil v hv hs ⟨g-u.natDegree,by omega⟩ (by omega)
    have hd' : (v.natDegree:ℝ)+2 ≤ 2*g+1 := by exact_mod_cast (show v.natDegree+2 ≤ 2*g+1 by omega)
    have hn' : (u.natDegree:ℝ) ≤ g := by exact_mod_cast (show u.natDegree ≤ g by omega)
    change |charSum (p:F[X])| ≤ _
    rw [← he]
    have he' := abs_add_le (charSum (u^2*v) - charSum v) (charSum v)
    rw [sub_add_cancel] at he'
    linarith [masked u v hu, mul_le_mul_of_nonneg_right hd' (Real.sqrt_nonneg r)]
  let : Nonempty (Family F (2*g+1)) := ⟨(coeffs F _).symm 0⟩
  let occurs (a : ℝ) := ∃ p : Family F (2*g+1), Squarefree (p:F[X]) ∧
    (a = charSum (p:F[X]) ∨ a = -charSum (p:F[X]))
  have he (p : Family F (2*g+1)) (hp : p ∉ bad F (2*g+1)) :
      occurs (D.trace p) ∧ occurs (-D.trace p) := by
    have hs : Squarefree (p:F[X]) := by simpa [bad] using hp
    exact ⟨⟨p,hs,Or.inl rfl⟩,⟨p,hs,Or.inr rfl⟩⟩
  obtain ⟨a,⟨p,hs,ha⟩,hl⟩ := D.signed_trace hg hr _ bad_card h occurs he hσ
  exact ⟨p,p.property.1,p.property.2,hs,a,ha,hl⟩

section Even
variable [Algebra (ZMod 2) F]

def sign (x : F) : ℝ := if Algebra.trace (ZMod 2) F x = 0 then 1 else -1

lemma sign_sum : ∑ x : F, sign x = 0 := by
  obtain ⟨t,ht⟩ := Algebra.trace_surjective (ZMod 2) F 1
  have he (x : F) : sign (x+t) = -sign x := by
    unfold sign
    rw [map_add,ht]
    generalize Algebra.trace (ZMod 2) F x = a
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) a with rfl|rfl <;>
      simp [show (1:ZMod 2)+1 = 0 by decide]
  have hh := Equiv.sum_comp (Equiv.addRight t) sign
  simp only [Equiv.coe_addRight,he,sum_neg_distrib] at hh
  linarith

def evenData (g : ℕ) : MomentData F (F × F) where
  eval z x := x^(2*g+1) + z.1*x + z.2
  translate u v := Equiv.prodCongr (Equiv.addRight u) (Equiv.addRight v)
  shift := by intros; simp; ring
  χ := sign
  zero := sign_sum
  energy := by
    have hh (x : F) : sign x ^ 2 = 1 := by unfold sign; split <;> norm_num
    simp only [hh,sum_const,card_univ,nsmul_eq_mul,mul_one]
    linarith

theorem even_trace (hg : 2 ≤ g) (hr : 6*(g:ℝ)^2 < Fintype.card F)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ u v : F, √(Fintype.card F:ℝ)/2 ≤ σ*(-∑ x, sign (x^(2*g+1)+u*x+v)) := by
  let D := evenData (F := F) g
  obtain ⟨⟨u,v⟩,_,he⟩ := D.large_trace hg hr ∅ (by simp) (by simp)
  obtain ⟨t,ht⟩ := Algebra.trace_surjective (ZMod 2) F 1
  have hh : D.trace (u,v+t) = -D.trace (u,v) := by
    unfold MomentData.trace
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    change sign (x^(2*g+1)+u*x+(v+t)) = -sign (x^(2*g+1)+u*x+v)
    rw [← add_assoc]
    unfold sign
    rw [map_add _ _ t,ht]
    generalize Algebra.trace (ZMod 2) F (x^(2*g+1)+u*x+v) = a
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) a with rfl|rfl <;>
      simp [show (1:ZMod 2)+1 = 0 by decide]
  suffices ∃ w, √(Fintype.card F:ℝ)/2 ≤ σ*(-D.trace (u,w)) from
    this.elim fun w h => ⟨u,w,h⟩
  rcases le_total 0 (D.trace (u,v)) with h|h
  · rw [abs_of_nonneg h] at he
    rcases hσ with rfl|rfl
    · exact ⟨v+t,by simpa [hh] using he⟩
    exact ⟨v,by simpa using he⟩
  rw [abs_of_nonpos h] at he
  rcases hσ with rfl|rfl
  · exact ⟨v,by simpa using he⟩
  exact ⟨v+t,by simpa [hh] using he⟩

end Even
end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Families

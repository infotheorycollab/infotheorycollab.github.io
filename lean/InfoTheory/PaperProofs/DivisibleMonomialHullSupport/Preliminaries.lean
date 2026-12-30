module

public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace InfoTheory.PaperProofs.DivisibleMonomialHull

open Finset
variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I]
variable {C : Submodule F (I → F)} {c x y : I → F}

def wt (x : I → F) := ∑ i, if x i = 0 then (0 : ℕ) else 1

def residual (x c : I → F) := ∑ i, if c i = 0 then (if x i = 0 then (0 : ℕ) else 1) else 0

def DivisibleBy (C : Submodule F (I → F)) (d : ℕ) := ∀ x ∈ C, d ∣ wt x

theorem residual_count (x c : I → F) :
    ∑ t : F, wt (x + t • c) = Fintype.card F * residual x c + (Fintype.card F - 1) * wt c := by
  unfold wt residual
  rw [sum_comm, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi : c i = 0
  · by_cases h : x i = 0 <;> simp [hi, h]
  have hz (t : F) : x i + t * c i = 0 ↔ t = -x i / c i := by
    rw [eq_div_iff hi, add_comm, add_eq_zero_iff_eq_neg]
  simp only [hz, ite_eq_right hi, mul_zero, zero_add, mul_one]
  have total : (∑ t : F, if t = -x i / c i then (0 : ℕ) else 1) +
      (∑ t : F, if t = -x i / c i then (1 : ℕ) else 0) = Fintype.card F := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ : F, (1 : ℕ) := sum_congr rfl fun t _ => by split <;> simp
      _ = _ := by simp
  simp only [sum_ite_eq', mem_univ, ite_true] at total
  omega

theorem residual_dvd {p r m : ℕ} (hq : Fintype.card F = p ^ m) (hm : m ≤ r)
    (hd : DivisibleBy C (p^r)) (hx : x ∈ C) (hc : c ∈ C) :
    p^(r-m) ∣ residual x c := by
  have h : p^r ∣ ∑ t : F, wt (x + t • c) :=
    dvd_sum fun t _ => hd _ (C.add_mem hx (C.smul_mem t hc))
  rw [residual_count, ← Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (hd _ hc) (Fintype.card F - 1))] at h
  rw [← Nat.mul_dvd_mul_iff_left (Fintype.card_pos (α := F)), hq, ← pow_add,
    Nat.add_sub_of_le hm]
  rwa [hq] at h

def pairing (e : ℕ) (c x y : I → F) :=
  ∑ i, (x i / c i) * (y i / c i)^e

/-- Sum the divisible weights against a monomial instead of indexing fibers. -/
theorem moment {p d : ℕ} [CharP F p] (hd : DivisibleBy C p) (hd0 : 0 < d)
    (hdeg : d < Fintype.card F - 1) (hc : c ∈ C) (hx : x ∈ C) :
    ∑ i, (x i / c i)^d = 0 := by
  have hs := FiniteField.sum_pow_lt_card_sub_one F d hdeg
  have hw : ∑ z : F, (wt (x - z • c) : F) * z^d = 0 :=
    sum_eq_zero fun z _ => by
      rw [(CharP.cast_eq_zero_iff F p _).mpr (hd _ (C.sub_mem hx (C.smul_mem z hc))), zero_mul]
  simp only [wt, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_mul] at hw
  rw [sum_comm] at hw
  have H (i : I) :
      ∑ z : F, (if x i - z * c i = 0 then (0 : F) else 1) * z^d =
        -((x i / c i)^d) := by
    by_cases hi : c i = 0
    · by_cases h : x i = 0 <;> simp [hi, h, zero_pow hd0.ne', hs]
    have h (z : F) : (if x i - z * c i = 0 then (0 : F) else 1) * z^d =
        z^d - (if z = x i / c i then z^d else 0) := by
      simp only [sub_eq_zero, ← div_eq_iff hi, show x i / c i = z ↔ z = x i / c i from eq_comm]
      split <;> simp
    simp_rw [h]
    rw [sum_sub_distrib, hs]
    simp
  simp_rw [H] at hw
  simpa only [sum_neg_distrib, neg_eq_zero] using hw

omit [Fintype F] [DecidableEq F] in
theorem polar {p l : ℕ} [ExpChar F p] (t : F) (x y c : I → F) :
    pairing (p^l) c (x + t • y) (x + t • y) =
      pairing (p^l) c x x + t^(p^l) * pairing (p^l) c x y +
        t * pairing (p^l) c y x + (t * t^(p^l)) * pairing (p^l) c y y := by
  have hf (a b : F) : (a+b)^(p^l) = a^(p^l) + b^(p^l) :=
    map_add (iterateFrobenius F p l) a b
  unfold pairing
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, mul_div_assoc, hf, mul_pow]
  ring

theorem oneWord {p l : ℕ} [CharP F p] [ExpChar F p] (hd : DivisibleBy C p)
    (he : 1 + p^l < Fintype.card F - 1) (hcase : (2 : F) ≠ 0 ∨ 1 < p^l)
    (hc : c ∈ C) (hx : x ∈ C) (hy : y ∈ C) : pairing (p^l) c x y = 0 := by
  have hdiag (w : I → F) (hw : w ∈ C) : pairing (p^l) c w w = 0 := by
    simpa only [pairing, pow_add, pow_one] using moment hd (by omega) he hc hw
  have H (t : F) : t^(p^l) * pairing (p^l) c x y + t * pairing (p^l) c y x = 0 := by
    have h := hdiag _ (C.add_mem hx (C.smul_mem t hy))
    rw [polar (p := p) (l := l), hdiag _ hx, hdiag _ hy] at h
    simpa using h
  have h1 := H 1
  rw [one_pow, one_mul, one_mul] at h1
  by_cases he1 : p^l = 1
  · have hn := hcase.resolve_right (by omega)
    rw [he1] at h1 ⊢
    have sym : pairing 1 c y x = pairing 1 c x y := by
      unfold pairing
      exact sum_congr rfl fun _ _ => by rw [pow_one, pow_one, mul_comm]
    rw [sym, ← two_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hn
  have he0 : 0 < p^l := pow_pos (CharP.char_is_prime F p).pos _
  have hex : ∃ t : F, t^(p^l) ≠ t := by
    by_contra! h
    have hu : ∀ u : Fˣ, u^(p^l-1) = 1 := by
      intro u
      apply mul_right_cancel (b := u)
      rw [← pow_succ, Nat.sub_add_cancel he0, one_mul]
      exact Units.ext (by simpa using h (u : F))
    have hdiv := (FiniteField.forall_pow_eq_one_iff F _).mp hu
    have := Nat.le_of_dvd (by omega : 0 < p^l-1) hdiv
    omega
  obtain ⟨t, ht⟩ := hex
  have hz : (t^(p^l) - t) * pairing (p^l) c x y = 0 := by
    linear_combination H t - t * h1
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ht)

omit [Fintype F] in
theorem pairing_support (e : ℕ) (c x y : I → F) :
    pairing e c x y =
      ∑ i ∈ univ.filter (fun j => c j ≠ 0), (c i)⁻¹ ^ (1 + e) * x i * y i ^ e := by
  rw [sum_filter]
  unfold pairing
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : c i = 0
  · simp [hi]
  · rw [ite_eq_left hi, div_eq_mul_inv, div_eq_mul_inv, mul_pow, pow_add, pow_one]
    ring


/-- The two coordinates of a length-two Witt vector. Only the additive law is used. -/
@[ext] structure Lift₂ (F : Type*) where
  lo : F
  hi : F

namespace Lift₂

variable {K : Type*} [Field K]

instance : Zero (Lift₂ K) := ⟨⟨0,0⟩⟩
instance : Add (Lift₂ K) := ⟨fun a b => ⟨a.lo + b.lo, a.hi + b.hi + a.lo*b.lo⟩⟩

theorem add_def (a b : Lift₂ K) : a + b = ⟨a.lo+b.lo,a.hi+b.hi+a.lo*b.lo⟩ := rfl

instance : AddCommMonoid (Lift₂ K) where
  zero_add a := by rw [add_def]; change mk (0+a.lo) (0+a.hi+0*a.lo) = a; simp
  add_zero a := by rw [add_def]; change mk (a.lo+0) (a.hi+0+a.lo*0) = a; simp
  add_comm a b := by rw [add_def, add_def b a]; simp [add_comm, mul_comm]
  add_assoc a b c := by simp only [add_def]; ext <;> dsimp <;> ring
  nsmul := nsmulRec

def lift (z : K) : Lift₂ K := ⟨z,0⟩

def high : K →+ Lift₂ K where
  toFun z := ⟨0,z⟩
  map_zero' := rfl
  map_add' a b := by
    change mk 0 (a+b) = mk (0 + 0) (a+b+0*0)
    simp

def scale (b : K) : Lift₂ K →+ Lift₂ K where
  toFun z := ⟨b * z.lo,b^2 * z.hi⟩
  map_zero' := by change mk (b*0) (b^2*0) = mk 0 0; simp
  map_add' a c := by
    change mk (b * (a.lo+c.lo)) (b^2 * (a.hi+c.hi+a.lo*c.lo)) =
      mk (b*a.lo+b*c.lo) (b^2*a.hi+b^2*c.hi+(b*a.lo)*(b*c.lo))
    ext <;> dsimp <;> ring

theorem double_zero [CharP K 2] (a : K) : a+a = 0 := by
  rw [← two_mul, show (2 : K) = 0 by simpa using CharP.cast_eq_zero K 2, zero_mul]

theorem four_zero [CharP K 2] (z : K) : 4 • lift z = 0 := by
  rw [show 4 = 2+2 by rfl, add_smul, two_smul]
  change mk ((z+z)+(z+z)) ((0+0+z*z)+(0+0+z*z)+(z+z)*(z+z)) = mk 0 0
  simp [double_zero]

theorem total [Fintype K] (hq : 3 < Fintype.card K) : ∑ z : K, lift z = 0 := by
  have hex : ∃ u : Kˣ, u^2 ≠ 1 := by
    by_contra! h
    have hle := Nat.le_of_dvd (by decide : 0 < 2)
      ((FiniteField.forall_pow_eq_one_iff K _).mp h)
    omega
  obtain ⟨u,hu⟩ := hex
  let b := (u : K)
  have hb2 : b^2 ≠ 1 := fun h => hu (Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h))
  have hb : b ≠ 1 := fun h => hb2 (by rw [h, one_pow])
  have h : scale b (∑ z : K, lift z) = ∑ z : K, lift z := by
    rw [map_sum]
    refine Eq.trans (sum_congr rfl fun z _ => ?_) (Equiv.sum_comp (Equiv.mulLeft₀ b u.ne_zero) lift)
    change mk (b*z) (b^2*0) = mk (b*z) 0
    rw [mul_zero]
  generalize (∑ z : K, lift z) = w at *
  have hl : b*w.lo = w.lo := congrArg lo h
  have hh : b^2*w.hi = w.hi := congrArg hi h
  ext
  · exact (mul_eq_zero.mp (show (b-1)*w.lo = 0 by rw [sub_mul, hl, one_mul, sub_self])).resolve_left
      (sub_ne_zero.mpr hb)
  · exact (mul_eq_zero.mp (show (b^2-1)*w.hi = 0 by rw [sub_mul, hh, one_mul, sub_self])).resolve_left
      (sub_ne_zero.mpr hb2)

theorem moment_four [CharP F 2] (hq : 3 < Fintype.card F) (hd : DivisibleBy C 4)
    (hc : c ∈ C) (hx : x ∈ C) : ∑ i, lift (x i / c i) = 0 := by
  have hw : ∑ z : F, wt (x - z • c) • lift z = 0 :=
    sum_eq_zero fun z _ => by
      obtain ⟨k,hk⟩ := hd _ (C.sub_mem hx (C.smul_mem z hc))
      rw [hk, mul_comm, mul_smul, four_zero, smul_zero]
  simp only [wt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_smul] at hw
  rw [sum_comm] at hw
  rw [← zero_add (∑ i, lift (x i / c i)), ← hw, ← sum_add_distrib, hw]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : c i = 0
  · by_cases h : x i = 0 <;> simp [hi, h, total hq, show lift (0 : F) = 0 from rfl]
  have h (z : F) : x i - z * c i = 0 ↔ z = x i / c i := by
    rw [sub_eq_zero, eq_div_iff hi, eq_comm]
  simp only [h]
  conv_lhs =>
    rhs
    rw [← show (∑ z : F, if z = x i / c i then lift z else 0) = lift (x i / c i) by simp]
  rw [← sum_add_distrib]
  refine Eq.trans (sum_congr rfl fun z _ => ?_) (total hq)
  split <;> simp

end Lift₂

open Lift₂ in
theorem oneWord_four [CharP F 2] (hq : 3 < Fintype.card F) (hd : DivisibleBy C 4)
    (hc : c ∈ C) (hx : x ∈ C) (hy : y ∈ C) : pairing 1 c x y = 0 := by
  have h (a b : F) : lift a + lift b = lift (a+b) + high (a*b) := by
    change mk (a+b) (0+0+a*b) = mk ((a+b)+0) (0+a*b+(a+b)*0)
    simp
  have H : high (pairing 1 c x y) = 0 := by
    have A := moment_four hq hd hc (C.add_mem hx hy)
    simp only [Pi.add_apply, add_div] at A
    have B := congrArg₂ (· + ·) (moment_four hq hd hc hx) (moment_four hq hd hc hy)
    rw [← sum_add_distrib] at B
    simp_rw [h] at B
    rw [sum_add_distrib, A, zero_add, zero_add, ← map_sum] at B
    simpa only [pairing, pow_one] using B
  exact congrArg hi H

theorem oneWord_full {p l : ℕ} [CharP F p] [ExpChar F p]
    (hd : DivisibleBy C (if p = 2 ∧ l = 0 then 4 else p))
    (he : 1 + p^l < Fintype.card F - 1) (hc : c ∈ C) (hx : x ∈ C) (hy : y ∈ C) :
    (∑ i ∈ univ.filter (fun j => c j ≠ 0), (c i)⁻¹ ^ (1 + p^l) * x i * y i ^ (p^l)) = 0 ∧
    (∑ i, c i ^ (Fintype.card F - 2 - p^l) * x i * y i ^ (p^l)) = 0 := by
  have A : pairing (p^l) c x y = 0 := by
    split at hd
    · rename_i h
      rcases h with ⟨rfl,rfl⟩
      rw [pow_zero]
      exact oneWord_four (by omega) hd hc hx hy
    · rename_i h
      refine oneWord hd he ?_ hc hx hy
      by_cases hp : p = 2
      · exact Or.inr (one_lt_pow₀ (by omega) (fun hl => h ⟨hp,hl⟩))
      left
      intro h2
      have H := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h2)
      have := (CharP.char_is_prime F p).two_le
      have := Nat.le_of_dvd (by decide : 0 < 2) H
      omega
  rw [pairing_support] at A
  refine ⟨A, ?_⟩
  rw [← A, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : c i = 0
  · simp [hi, zero_pow (by omega : Fintype.card F - 2 - p^l ≠ 0)]
  rw [ite_eq_left hi]
  have hk : c i ^ (Fintype.card F - 2 - p^l) = (c i)⁻¹ ^ (1 + p^l) := by
    rw [inv_pow, ← one_div, eq_div_iff (pow_ne_zero _ hi), ← pow_add,
      show Fintype.card F - 2 - p^l + (1+p^l) = Fintype.card F - 1 by omega]
    exact FiniteField.pow_card_sub_one_eq_one _ hi
  rw [hk]

end InfoTheory.PaperProofs.DivisibleMonomialHull

namespace InfoTheory.PaperProofs.DivisibleMonomialHull

open Finset Module
noncomputable section
open scoped Classical

variable {F I J : Type*} [Field F] [Fintype I] [Fintype J]

def form (e : ℕ) (w x y : I → F) : F := ∑ i, w i * x i * (y i)^e

/-- Pull the scaled hull back to C along the diagonal isomorphism. -/
def scaledHull (e : ℕ) (C : Submodule F (I → F)) (v : I → Fˣ) : Submodule F C where
  carrier := {x | ∀ y ∈ C, form e (fun i => (v i : F)^(1+e)) x y = 0}
  zero_mem' := by simp [form]
  add_mem' := by
    intro x z hx hz y hy
    simp only [form, Submodule.coe_add, Pi.add_apply, mul_add, add_mul, sum_add_distrib]
    exact (congrArg₂ (· + ·) (hx y hy) (hz y hy)).trans (zero_add _)
  smul_mem' := by
    intro a x hx y hy
    change (∑ i, (v i : F)^(1+e)*(a*x.val i)*y i^e) = 0
    conv_rhs => rw [← mul_zero a, ← hx y hy]
    unfold form
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring

variable [Fintype F] [DecidableEq F]

def hMax (e : ℕ) (C : Submodule F (I → F)) : ℕ :=
  univ.sup (fun v : I → Fˣ => finrank F (scaledHull e C v))

def Effective (C : Submodule F (I → F)) := ∀ i, ∃ x ∈ C, x i ≠ 0

def delta (p l : ℕ) := if p = 2 ∧ l = 0 then 4 else p

def muStar (F : Type*) [Field F] [Fintype F] [DecidableEq F] (p l k : ℕ) : ℕ :=
  sInf {h | ∃ (n : ℕ) (C : Submodule F (Fin n → F)), Effective C ∧
    DivisibleBy C (delta p l) ∧ finrank F C = k ∧ hMax (p^l) C = h}

def restrictCode (C : Submodule F (I → F)) (Z : I → Prop) : C →ₗ[F] ({i // Z i} → F) where
  toFun x i := x.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def outside (c : J → I → F) (i : I) : Prop := ∀ j, c j i = 0

variable {p l : ℕ} [CharP F p] [ExpChar F p] {C : Submodule F (I → F)}

omit [CharP F p] [ExpChar F p] in
theorem residual_restriction {m r : ℕ} (hq : Fintype.card F = p^m) (hm : m ≤ r)
    (hd : DivisibleBy C (p^r)) {x : I → F} (hx : x ∈ C) :
    DivisibleBy (LinearMap.range (restrictCode C (fun i => x i = 0))) (p^(r-m)) := by
  rintro _ ⟨z, rfl⟩
  have H := residual_dvd hq hm hd z.property hx
  unfold residual at H
  rw [← sum_filter, sum_subtype _ (p := fun i => x i = 0) (by simp)] at H
  exact H

omit [CharP F p] [ExpChar F p] in
theorem hMax_attained (e : ℕ) (C : Submodule F (I → F)) :
    ∃ v : I → Fˣ, hMax e C = finrank F (scaledHull e C v) := by
  obtain ⟨v,_,hv⟩ := exists_mem_eq_sup univ univ_nonempty
    (fun v : I → Fˣ => finrank F (scaledHull e C v))
  exact ⟨v,hv⟩

omit [CharP F p] [ExpChar F p] in
theorem hMax_le (e : ℕ) (C : Submodule F (I → F)) : hMax e C ≤ finrank F C := by
  obtain ⟨v,hv⟩ := hMax_attained e C
  rw [hv]
  exact Submodule.finrank_le _

omit [CharP F p] [ExpChar F p] in
theorem hMax_eq_iff (e : ℕ) (C : Submodule F (I → F)) :
    hMax e C = finrank F C ↔
    ∃ v : I → Fˣ, ∀ x ∈ C, ∀ y ∈ C, form e (fun i => (v i : F)^(1+e)) x y = 0 := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := hMax_attained e C
    have htop := Submodule.eq_top_of_finrank_eq (S := scaledHull e C v) (hv.symm.trans h)
    exact ⟨v,fun x hx => show (⟨x,hx⟩ : C) ∈ scaledHull e C v by rw [htop]; trivial⟩
  rintro ⟨v,hv⟩
  have htop : scaledHull e C v = ⊤ := eq_top_iff.mpr fun x _ => hv x x.property
  refine le_antisymm (hMax_le e C) (le_trans ?_ (le_sup (f := fun v => finrank F (scaledHull e C v)) (mem_univ v)))
  rw [htop, finrank_top]

omit [CharP F p] [ExpChar F p] in
theorem hull_restrict (e : ℕ) (Z : I → Prop) (C : Submodule F (I → F))
    (v : I → Fˣ) (u : {i // Z i} → Fˣ)
    (h : ∀ x y : C, form e (fun i => (v i : F)^(1+e)) x y =
      form e (fun i => (u i : F)^(1+e)) (restrictCode C Z x) (restrictCode C Z y)) :
    let D := LinearMap.range (restrictCode C Z)
    finrank F C - finrank F D + finrank F (scaledHull e D u) ≤ hMax e C := by
  let L := restrictCode C Z
  let D := LinearMap.range L
  let H := scaledHull e D u
  let g := H.mkQ.comp L.rangeRestrict
  have hg : LinearMap.ker g ≤ scaledHull e C v := by
    intro x hx y hy
    have hm : L.rangeRestrict x ∈ H := by
      rw [← H.ker_mkQ]
      exact hx
    rw [h x ⟨y,hy⟩]
    exact hm _ (L.rangeRestrict ⟨y,hy⟩).property
  have ht : finrank F (LinearMap.ker g) ≤ hMax e C :=
    (Submodule.finrank_mono hg).trans
      (le_sup (f := fun w => finrank F (scaledHull e C w)) (mem_univ v))
  have ha := g.finrank_range_add_finrank_ker
  have hb := H.finrank_quotient_add_finrank
  have hc := (LinearMap.range g).finrank_le
  have hd := L.finrank_range_le
  change finrank F C - finrank F D + finrank F H ≤ hMax e C
  change finrank F D ≤ finrank F C at hd
  omega

omit [CharP F p] [ExpChar F p] [Fintype F] [DecidableEq F] in
theorem disjoint_independent (c : J → I → F) (hc : ∀ j, c j ∈ C) (hn : ∀ j, c j ≠ 0)
    (hp : ∀ i j k, c j i ≠ 0 → c k i ≠ 0 → j = k) :
    Fintype.card J ≤ finrank F C - finrank F (LinearMap.range (restrictCode C (outside c))) := by
  let L := restrictCode C (outside c)
  let b : J → LinearMap.ker L := fun j => ⟨⟨c j,hc j⟩,by
    rw [LinearMap.mem_ker]
    exact funext fun i => i.property j⟩
  have hli : LinearIndependent F c := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha j
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (hn j)
    change c j i ≠ 0 at hi
    have h := congrFun ha i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    rw [sum_eq_single_of_mem j (mem_univ _) (fun k _ hkj => by
      rw [show c k i = 0 from Classical.byContradiction fun hk => hkj (hp i k j hk hi), mul_zero])] at h
    exact (mul_eq_zero.mp h).resolve_right hi
  have hb : LinearIndependent F b :=
    LinearIndependent.of_comp (C.subtype.comp L.ker.subtype) (v := b) hli
  have h := hb.fintype_card_le_finrank
  have H := L.finrank_range_add_finrank_ker
  change Fintype.card J ≤ finrank F C - finrank F L.range
  omega

theorem disjointSupport (hd : DivisibleBy C (delta p l)) (he : 1+p^l < Fintype.card F-1)
    (c : J → I → F) (hc : ∀ j, c j ∈ C) (hn : ∀ j, c j ≠ 0)
    (hp : ∀ i j k, c j i ≠ 0 → c k i ≠ 0 → j = k) :
    let D := LinearMap.range (restrictCode C (outside c))
    Fintype.card J ≤ finrank F C - finrank F D ∧
    finrank F C - finrank F D + hMax (p^l) D ≤ hMax (p^l) C := by
  intro D
  refine ⟨disjoint_independent c hc hn hp, ?_⟩
  obtain ⟨u,hu⟩ := hMax_attained (p^l) D
  rw [hu]
  have hex (i : I) : ¬outside c i → ∃ j, c j i ≠ 0 := not_forall.mp
  let v : I → Fˣ := fun i => if h : outside c i then u ⟨i,h⟩ else
    (Units.mk0 _ (hex i h).choose_spec)⁻¹
  apply hull_restrict (p^l) (outside c) C v u
  intro x y
  let f (i : I) := (v i : F)^(1+p^l) * x.val i * y.val i^(p^l)
  have hsum (j : J) : (∑ i, if c j i ≠ 0 then f i else 0) = 0 := by
    rw [← sum_filter]
    refine Eq.trans ?_ (oneWord_full hd he (hc j) x.property y.property).1
    refine sum_congr rfl fun i hi => ?_
    have hij := (mem_filter.mp hi).2
    have h : ¬outside c i := fun ht => hij (ht j)
    have H := hp i (hex i h).choose j (hex i h).choose_spec hij
    simp [f,v,h,H]
  have hadd (i : I) : f i = (if outside c i then f i else 0) +
      ∑ j, if c j i ≠ 0 then f i else 0 := by
    by_cases h : outside c i
    · simp [h, show ∀ j, c j i = 0 from h]
    obtain ⟨j,hj⟩ := hex i h
    rw [sum_eq_single_of_mem j (mem_univ _) (fun k _ hkj =>
      ite_eq_right (fun hk => hkj (hp i k j hk hj)))]
    simp [h,hj]
  change ∑ i, f i = _
  rw [sum_congr rfl (fun i _ => hadd i), sum_add_distrib, sum_comm (s := univ (α := I))
    (t := univ (α := J)), sum_eq_zero (fun j _ => hsum j), add_zero, ← sum_filter,
    sum_subtype _ (p := outside c) (by simp)]
  exact sum_congr rfl fun i _ => by simp [f,v,i.property,restrictCode]

omit [ExpChar F p] in
theorem candidates (l k : ℕ) :
    {h | ∃ (n : ℕ) (C : Submodule F (Fin n → F)), Effective C ∧
      DivisibleBy C (delta p l) ∧ finrank F C = k ∧ hMax (p^l) C = h}.Nonempty := by
  let d := delta p l
  have hd : 0 < d := by
    have := (CharP.char_is_prime F p).pos
    unfold d delta
    split <;> omega
  let E : Fin k × Fin d ≃ Fin (k*d) := finProdFinEquiv
  let L : (Fin k → F) →ₗ[F] (Fin (k*d) → F) :=
    { toFun := fun x i => x (E.symm i).1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨_,_,L.range,?_,?_,?_,rfl⟩
  · intro i
    exact ⟨_,⟨fun _ => 1,rfl⟩,one_ne_zero⟩
  · rintro _ ⟨x,rfl⟩
    unfold wt
    rw [← Equiv.sum_comp E, Fintype.sum_prod_type]
    refine dvd_sum fun i _ => ?_
    simp [L]
    split <;> simp [d]
  · have hL : Function.Injective L := by
      intro x y h
      exact funext fun i => by simpa [L] using congrFun h (E (i,⟨0,hd⟩))
    rw [LinearMap.finrank_range_of_inj hL, finrank_pi, Fintype.card_fin]

omit [ExpChar F p] in
theorem muStar_le (l k : ℕ) : muStar F p l k ≤ k := by
  obtain ⟨h,hh⟩ := candidates (F := F) (p := p) l k
  apply le_trans (csInf_le (OrderBot.bddBelow _) hh)
  rcases hh with ⟨n,C,_,_,rfl,rfl⟩
  exact hMax_le _ _

omit [ExpChar F p] in
theorem muStar_ge {k a : ℕ}
    (h : ∀ (n : ℕ) (C : Submodule F (Fin n → F)), Effective C →
      DivisibleBy C (delta p l) → finrank F C = k → a ≤ hMax (p^l) C) :
    a ≤ muStar F p l k := by
  refine le_csInf (candidates (F := F) (p := p) l k) ?_
  rintro _ ⟨n,C,hc,hd,hk,rfl⟩
  exact h n C hc hd hk

theorem muStar_pos (he : 1+p^l < Fintype.card F-1) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ muStar F p l k := by
  apply muStar_ge
  intro n C _ hd hk'
  have := Module.nontrivial_of_finrank_pos (R := F) (M := C) (by omega)
  obtain ⟨x,hx⟩ := exists_ne (0 : C)
  have H := disjointSupport hd he (fun _ : Unit => x.val) (fun _ => x.property)
    (fun _ h => hx (Subtype.ext h)) (fun _ _ _ _ _ => Subsingleton.elim _ _)
  simp only [Fintype.card_unit] at H
  omega

end
end InfoTheory.PaperProofs.DivisibleMonomialHull

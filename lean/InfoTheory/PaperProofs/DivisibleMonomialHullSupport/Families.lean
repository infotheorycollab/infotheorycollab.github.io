module

public import InfoTheory.PaperProofs.DivisibleMonomialHullSupport.Dichotomy
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section

namespace InfoTheory.PaperProofs.DivisibleMonomialHull
open Finset Module
noncomputable section
open scoped Classical
variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I]
  {C : Submodule F (I → F)} {q n : ℕ}

def rays (C : Submodule F (I → F)) : Option (Fˣ × I) → Dual F C
  | none => 0
  | some (a,i) => (a:F) • coord C i

omit [Fintype I] [Fintype F] [DecidableEq F] in
theorem rays_inj (hc : Projective C) : Function.Injective (rays C) := by
  rintro (_|⟨a,i⟩) (_|⟨b,j⟩) h
  · rfl
  · exact (smul_ne_zero b.ne_zero (coord_ne hc.1 j) h.symm).elim
  · exact (smul_ne_zero a.ne_zero (coord_ne hc.1 i) h).elim
  change (a:F) • coord C i = (b:F) • coord C j at h
  have he : i = j := by
    by_contra hn
    obtain ⟨x,hx,hxi,hxj⟩ := projective_sep hc hn
    have h0 : (a:F)*x i = (b:F)*x j := LinearMap.congr_fun h ⟨x,hx⟩
    rw [hxi,mul_zero] at h0
    exact mul_ne_zero b.ne_zero hxj h0.symm
  subst j
  obtain ⟨x,hx,hxi⟩ := hc.1 i
  have h0 : (a:F)*x i = (b:F)*x i := LinearMap.congr_fun h ⟨x,hx⟩
  rw [show a = b from Units.ext (mul_right_cancel₀ hxi h0)]

theorem line_size_le (hc : Projective C) (hk : finrank F C = 3)
    (x : C) (hx : x ≠ 0) : zeros x.val ≤ Fintype.card F+1 := by
  let φ : Dual F (Dual F C) := Dual.eval F C x
  have hφ : φ ≠ 0 := by
    intro h
    apply hx
    exact Subtype.ext (funext fun i => LinearMap.congr_fun h (coord C i))
  have hd := Dual.finrank_ker_add_one_of_ne_zero hφ
  rw [Subspace.dual_finrank_eq,hk] at hd
  let := Fintype.ofInjective (fun f : Dual F C => (f : C → F))
    (fun _ _ h => LinearMap.ext (congrFun h))
  let Z := {i // x.val i = 0}
  let L : Option (Fˣ × Z) → Option (Fˣ × I) := Option.map (fun z => (z.1,z.2.val))
  have hi : Function.Injective L := by
    rintro (_|⟨a,i⟩) (_|⟨b,j⟩) h <;> simp [L] at h ⊢
    exact ⟨h.1,Subtype.ext h.2⟩
  have he (a : Option (Fˣ × Z)) : rays C (L a) ∈ φ.ker := by
    rcases a with _|⟨a,i⟩
    · exact φ.ker.zero_mem
    change (a:F)*x.val i.val = 0
    rw [i.property,mul_zero]
  have H := Fintype.card_le_of_injective (fun a => (⟨_,he a⟩ : φ.ker))
    (fun _ _ e => hi (rays_inj hc (congrArg (fun z : φ.ker => z.val) e)))
  have hZ : Fintype.card Z = zeros x.val := by rw [Fintype.card_subtype,card_filter]; rfl
  rw [Fintype.card_option,Fintype.card_prod,hZ,Fintype.card_units,
    Module.card_eq_pow_finrank (K := F) (V := φ.ker),show finrank F φ.ker = 2 by omega] at H
  have hq := Fintype.one_lt_card (α := F)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Fintype.card F - 1 by omega)
  nlinarith [Nat.sub_add_cancel (show 1 ≤ Fintype.card F by omega)]

omit [Fintype F] in
theorem positive_zeros (hn : NoFull C) (x : C) : 1 ≤ zeros x.val := by
  obtain ⟨i,hi⟩ := hn x x.property
  have h := single_le_sum (s := univ) (f := fun j => if x.val j = 0 then (1:ℕ) else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [ite_eq_left hi] at h
  exact h

omit [Fintype F] in
theorem weight_nonzero (x : C) (hx : x ≠ 0) : 0 < wt x.val := by
  have hi : ∃ i, x.val i ≠ 0 := by
    by_contra! h
    exact hx (Subtype.ext (funext h))
  obtain ⟨i,hi⟩ := hi
  have h := single_le_sum (s := univ) (f := fun j => if x.val j = 0 then (0:ℕ) else 1)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [ite_eq_right hi] at h
  exact h

theorem equal_incidence (hc : Effective C) (hk : finrank F C = 3)
    {a : ℕ} (h : ∀ x : C, x ≠ 0 → zeros x.val = a) (ha : 1 ≤ a)
    (hu : a ≤ Fintype.card F + 1) : a = Fintype.card F + 1 := by
  let q := Fintype.card F
  let n := Fintype.card I
  have he (x : C) : zeros x.val + (if x = 0 then a else 0) =
      a + (if x = 0 then n else 0) := by
    by_cases hx : x = 0
    · simp [hx,n,zeros,add_comm]
    simp [hx,h x hx]
  have H := sum_congr (s₁ := univ) rfl fun x _ => he x
  rw [sum_add_distrib,sum_add_distrib,first_moment hc,sum_const,card_univ,
    Module.card_eq_pow_finrank (K := F) (V := C),hk,smul_eq_mul] at H
  simp only [sum_ite_eq',mem_univ,ite_true] at H
  change n*q^2 + a = q^3*a + n at H
  have hq : 1 < q := Fintype.one_lt_card
  have heq : (q+1)*n = (q^2+q+1)*a := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < q-1)
    have hqq : q = (q-1)+1 := by omega
    rw [hqq] at H ⊢
    rw [Nat.add_sub_cancel]
    linarith
  have he' : (q+1)*n = (q+1)*(q*a)+a := by rw [heq]; ring
  have hdiv : q+1 ∣ a := (Nat.dvd_add_iff_right (dvd_mul_right _ (q*a))).mpr
    (he' ▸ dvd_mul_right _ n)
  exact le_antisymm hu (Nat.le_of_dvd ha hdiv)

theorem plane_levels (hc : Projective C) (hk : finrank F C = 3)
    (hd : DivisibleBy C (Fintype.card F)) (hn : NoFull C)
    (x : C) (hx : x ≠ 0) : zeros x.val = 1 ∨ zeros x.val = Fintype.card F+1 := by
  have h1 := positive_zeros hn x
  have h2 := line_size_le hc hk x hx
  by_cases ht : zeros x.val = 1
  · exact .inl ht
  by_cases hs : zeros x.val = Fintype.card F+1
  · exact .inr hs
  right
  apply equal_incidence hc.1 hk _ h1 h2
  intro y hy
  have h3 := positive_zeros hn y
  have h4 := line_size_le hc hk y hy
  let q := Fintype.card F
  have h5 (z : C) : zeros z.val % q = Fintype.card I % q := by
    rw [← zeros_weight z.val,Nat.add_mod,Nat.mod_eq_zero_of_dvd (hd _ z.property),add_zero,
      Nat.mod_mod]
  have h6 := (h5 y).trans (h5 x).symm
  change zeros y.val % q = zeros x.val % q at h6
  change zeros x.val ≤ q+1 at h2
  change zeros x.val ≠ q+1 at hs
  change zeros y.val ≤ q+1 at h4
  have hq : 1 < q := Fintype.one_lt_card
  by_cases hy' : zeros y.val = q+1
  · rw [hy',Nat.add_mod_left,Nat.mod_eq_of_lt hq] at h6
    by_cases hx' : zeros x.val = q
    · rw [hx',Nat.mod_self] at h6; omega
    rw [Nat.mod_eq_of_lt (by omega : zeros x.val < q)] at h6
    omega
  by_cases hx' : zeros x.val = q
  · rw [hx',Nat.mod_self] at h6
    have hle := Nat.le_of_dvd h3 (Nat.dvd_of_mod_eq_zero h6)
    omega
  rw [Nat.mod_eq_of_lt (by omega : zeros x.val < q)] at h6
  by_cases hyq : zeros y.val = q
  · rw [hyq,Nat.mod_self] at h6; omega
  rw [Nat.mod_eq_of_lt (by omega : zeros y.val < q)] at h6
  exact h6

theorem plane_complete (hc : Projective C) (hk : finrank F C = 3)
    (hd : DivisibleBy C (Fintype.card F)) (hn : NoFull C) :
    Fintype.card I = Fintype.card F^2 + Fintype.card F + 1 := by
  let n := Fintype.card I
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hn' : q+1 < n := by
    have : Nontrivial C := Module.nontrivial_of_finrank_pos (R := F) (by omega)
    obtain ⟨x,hx⟩ := exists_ne (0 : C)
    have hz : 1 ≤ zeros x.val := positive_zeros hn x
    have hw : q ≤ wt x.val := Nat.le_of_dvd (weight_nonzero x hx) (hd _ x.property)
    have ht : zeros x.val + wt x.val = n := zeros_weight x.val
    by_contra! h
    have hall (y : C) (hy : y ≠ 0) : zeros y.val = 1 := by
      have h1 := positive_zeros hn y
      have h2 : q ≤ wt y.val := Nat.le_of_dvd (weight_nonzero y hy) (hd _ y.property)
      have h3 : zeros y.val + wt y.val = n := zeros_weight y.val
      omega
    have hbad : 1 = q+1 := equal_incidence hc.1 hk hall le_rfl (by omega)
    omega
  have he (x : C) : zeros x.val * zeros x.val + (q+1) +
      (if x = 0 then (q+2)*n else 0) =
      (q+2)*zeros x.val + (if x = 0 then n*n+(q+1) else 0) := by
    by_cases hx : x = 0
    · rw [ite_eq_left hx,ite_eq_left hx,hx,show zeros (0:C).val = n by simp [zeros,n]]
      ring
    rw [ite_eq_right hx,ite_eq_right hx]
    rcases plane_levels hc hk hd hn x hx with h|h <;> rw [h] <;> unfold q <;> ring
  have H := sum_congr (s₁ := univ) rfl fun x _ => he x
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_add_distrib,← mul_sum,first_moment hc.1,
    second_moment hc,card_univ,smul_eq_mul,Module.card_eq_pow_finrank
      (K := F) (V := C),hk] at H
  simp only [sum_ite_eq',mem_univ,ite_true] at H
  change n*((n-1)*q^1 + q^2) + q^3*(q+1) + (q+2)*n =
    (q+2)*(n*q^2)+(n*n+(q+1)) at H
  have h1 : (q:ℤ) ≠ 1 := by omega
  have h2 : (n:ℤ) ≠ q+1 := by omega
  have HH : ((q:ℤ)-1)*(n-q-1)*(n-q^2-q-1) = 0 := by
    have he' := congrArg (fun a : ℕ => (a:ℤ)) H
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] at he'
    linear_combination he'
  have := (mul_eq_zero.mp HH).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr h1) (show (n:ℤ)-q-1 ≠ 0 by omega))
  change n = q^2+q+1
  have ht : (n:ℤ) = (q:ℤ)^2+q+1 := by linarith
  exact_mod_cast ht

theorem plane_bijective (hc : Projective C) (hk : finrank F C = 3)
    (hd : DivisibleBy C (Fintype.card F)) (hn : NoFull C) : Function.Bijective (rays C) := by
  let := Fintype.ofInjective (fun f : Dual F C => (f : C → F))
    (fun _ _ e => LinearMap.ext (congrFun e))
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨rays_inj hc,?_⟩
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_units,plane_complete hc hk hd hn,
    Module.card_eq_pow_finrank (K := F) (V := Dual F C),Subspace.dual_finrank_eq,hk]
  have hh : Fintype.card F = Fintype.card F-1+1 := by
    have := Fintype.card_pos (α := F)
    omega
  rw [hh,Nat.add_sub_cancel]
  ring
end
end InfoTheory.PaperProofs.DivisibleMonomialHull

namespace InfoTheory.PaperProofs.DivisibleMonomialHull
open Finset Module
noncomputable section
open scoped Classical
variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I]
  {C : Submodule F (I → F)} {p d : ℕ}

def evaluateDual (C : Submodule F (I → F)) : C →ₗ[F] (Dual F C → F) where
  toFun x φ := φ x
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

def evaluationCode (C : Submodule F (I → F)) := (evaluateDual C).range

omit [Fintype F] [DecidableEq F] [Fintype I] in
theorem ray_degree {u : Dual F C → F} (hu : u ∈ evaluationCode C ^ d)
    (φ : Dual F C) (a : F) : u (a • φ) = a^d * u φ := by
  induction hu using Submodule.pow_induction_on_left' with
  | algebraMap r => change r = a^0*r; simp
  | add x y d hx hy ih ih' => rw [Pi.add_apply,ih,ih',Pi.add_apply,mul_add]
  | mem_mul x hx d y hy ih =>
    obtain ⟨z,rfl⟩ := hx
    rw [Pi.mul_apply,Pi.mul_apply,ih,pow_succ]
    change (a*φ z)*(a^d*y φ) = a^d*a*(φ z*y φ)
    ring

open MvPolynomial in
omit [Fintype F] [DecidableEq F] [Fintype I] in
theorem eval_polynomial (b : Basis (Fin 3) F (Dual F C))
    {u : Dual F C → F} (hu : u ∈ evaluationCode C ^ d) :
    ∃ f : MvPolynomial (Fin 3) F, f.totalDegree ≤ d ∧
      ∀ x, eval x f = u (b.equivFun.symm x) := by
  induction hu using Submodule.pow_induction_on_left' with
  | algebraMap r => exact ⟨MvPolynomial.C r,by simp,fun _ => eval_C _⟩
  | add x y d hx hy ih ih' =>
    obtain ⟨f,hf,hx'⟩ := ih
    obtain ⟨g,hg,hy'⟩ := ih'
    exact ⟨f+g,(totalDegree_add _ _).trans (max_le hf hg),fun z =>
      by rw [map_add,hx',hy',Pi.add_apply]⟩
  | mem_mul x hx d y hy ih =>
    obtain ⟨z,rfl⟩ := hx
    obtain ⟨f,hf,hf'⟩ := ih
    let g : MvPolynomial (Fin 3) F := ∑ i, X i * MvPolynomial.C (b i z)
    have hg : g.totalDegree ≤ 1 := by
      apply totalDegree_finsetSum_le
      intro i _
      exact (totalDegree_mul _ _).trans (by simp)
    refine ⟨g*f,(totalDegree_mul _ _).trans (by omega),fun a => ?_⟩
    rw [map_mul,hf',Pi.mul_apply,Basis.equivFun_symm_apply]
    simp [g,evaluateDual,LinearMap.sum_apply]

omit [Fintype F] [DecidableEq F] in
theorem eval_detect (hk : finrank F C = 3) (φ : Dual F C)
    (h : ∀ j, φ (Module.finBasisOfFinrankEq F C hk j) = 0) : φ = 0 :=
  (Module.finBasisOfFinrankEq F C hk).ext (fun i => h i)

omit [DecidableEq F] in
theorem dual_vanish [Fintype (Dual F C)] (hk : finrank F C = 3)
    {u : Dual F C → F} (hu : u ∈ evaluationCode C ^ d)
    (hd : d < (Fintype.card F-1)*3) : ∑ φ, u φ = 0 := by
  let b := Module.finBasisOfFinrankEq F (Dual F C) (Subspace.dual_finrank_eq.trans hk)
  obtain ⟨f,hf,he⟩ := eval_polynomial b hu
  rw [← Equiv.sum_comp b.equivFun.symm.toEquiv]
  have h := MvPolynomial.sum_eval_eq_zero f (by rw [Fintype.card_fin]; omega)
  simp_rw [he] at h
  exact h

omit [DecidableEq F] in
theorem projective_sum (hk : finrank F C = 3)
    (hb : Function.Bijective (rays C)) {u : Dual F C → F}
    (hu : u ∈ evaluationCode C ^ (2*(Fintype.card F-1))) :
    ∑ i, u (coord C i) = 0 := by
  let := Fintype.ofInjective (fun f : Dual F C => (f : C → F)) (fun _ _ h =>
    LinearMap.ext (congrFun h))
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have h := dual_vanish hk hu (by omega)
  rw [← Equiv.sum_comp (Equiv.ofBijective _ hb),Fintype.sum_option,Fintype.sum_prod_type] at h
  have hz : u 0 = 0 := by
    simpa [zero_pow (by omega : 2*(Fintype.card F-1) ≠ 0)] using ray_degree hu 0 0
  have ha (a : Fˣ) (i : I) : u (rays C (some (a,i))) = u (coord C i) := by
    change u ((a:F) • coord C i) = _
    rw [ray_degree hu,mul_comm 2,pow_mul,FiniteField.pow_card_sub_one_eq_one _ a.ne_zero,
      one_pow,one_mul]
  change u 0 + ∑ a : Fˣ, ∑ i, u (rays C (some (a,i))) = 0 at h
  simp only [ha,hz,zero_add,sum_const,card_univ,nsmul_eq_mul,Fintype.card_units,
    Nat.cast_sub (by omega : 1 ≤ Fintype.card F),FiniteField.cast_card_eq_zero,
    Nat.cast_one,zero_sub,neg_one_mul,neg_eq_zero] at h
  exact h

omit [DecidableEq F] in
theorem plane_weight [CharP F p] (hk : finrank F C = 3)
    (hq : Fintype.card F = 4 ∧ p = 2 ∨ 5 ≤ Fintype.card F) :
    ∃ w ∈ evaluationCode C ^ (2*(Fintype.card F-1)-2),
      ∀ φ : Dual F C, φ ≠ 0 → ∃ a : Fˣ, (a:F)^2 = w φ := by
  let z := fun j => evaluateDual C (Module.finBasisOfFinrankEq F C hk j)
  have hz (j) : z j ∈ evaluationCode C := ⟨_,rfl⟩
  have hn {d : ℕ} (hd : 3 ≤ d) :
      ∃ u ∈ evaluationCode C ^ d, ∀ φ, φ ≠ 0 → u φ ≠ 0 := by
    obtain ⟨u,hu,hz'⟩ := norm_form p (by decide : 0 < 3) hd z hz
    exact ⟨u,hu,fun φ hφ h0 => hφ (eval_detect hk φ ((hz' φ).mp h0))⟩
  rcases hq with ⟨h,rfl⟩|h
  · rw [h]
    obtain ⟨u,hu,hz'⟩ := hn (by decide : 3 ≤ 4)
    refine ⟨u,hu,fun φ hφ => ?_⟩
    obtain ⟨a,ha⟩ := (frobeniusEquiv F 2).surjective (u φ)
    exact ⟨Units.mk0 a (by intro h0; apply hz' φ hφ; rw [← ha,h0,map_zero]),ha⟩
  obtain ⟨u,hu,hz'⟩ := hn (by omega : 3 ≤ Fintype.card F-2)
  rw [show 2*(Fintype.card F-1)-2 = (Fintype.card F-2)*2 by omega,pow_mul]
  exact ⟨u^2,Submodule.pow_mem_pow _ hu _,fun φ hφ => ⟨Units.mk0 _ (hz' φ hφ),by simp⟩⟩

theorem projective_three [CharP F p] (hk : finrank F C = 3) (hc : Projective C)
    (hd : DivisibleBy C (delta p 0)) (hq : Fintype.card F = 4 ∧ p = 2 ∨
      5 ≤ p ∧ Fintype.card F = p) : hMax 1 C = 3 := by
  have hlarge : 3 < Fintype.card F := by omega
  refine Eq.trans ((hMax_eq_iff _ _).mpr ?_) hk
  by_cases hn : NoFull C
  · have hd' : DivisibleBy C (Fintype.card F) := by
      rw [show Fintype.card F = delta p 0 by unfold delta; split <;> omega]
      exact hd
    have hb := plane_bijective hc hk hd' hn
    obtain ⟨w,hw,hs⟩ := plane_weight (p := p) hk (by omega)
    choose a ha using fun i => hs (coord C i) (coord_ne hc.1 i)
    refine ⟨a,?_⟩
    intro x hx y hy
    have he {z : I → F} (hz : z ∈ C) : evaluateDual C ⟨z,hz⟩ ∈ evaluationCode C ^ 1 := by
      rw [pow_one]; exact ⟨_,rfl⟩
    have hu := Submodule.mul_mem_mul (Submodule.mul_mem_mul hw (he hx)) (he hy)
    rw [← pow_add,← pow_add,show 2*(Fintype.card F-1)-2+1+1 = 2*(Fintype.card F-1) by omega] at hu
    have H := projective_sum hk hb hu
    unfold form
    simp only [pow_one,show 1+1=2 from rfl,ha]
    exact H
  unfold NoFull at hn
  push Not at hn
  obtain ⟨x,hx,hn⟩ := hn
  let : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  refine ⟨fun i => (Units.mk0 _ (hn i))⁻¹,?_⟩
  intro y hy z hz
  have H := (oneWord_full (p := p) (l := 0) hd (by simp; omega) hx hy hz).1
  simpa [form,hn] using H
end
end InfoTheory.PaperProofs.DivisibleMonomialHull

namespace InfoTheory.PaperProofs.DivisibleMonomialHull
open Finset Module
noncomputable section
open scoped Classical
universe u

/-- A column configuration with two distinguished anchor forms. -/
structure Frame (F : Type u) [Field F] where
  I : Type u
  E : Type u
  [finI : Fintype I]
  [addE : AddCommGroup E]
  [modE : Module F E]
  [finE : Fintype E]
  gen : E →ₗ[F] (I → F)
  a : Dual F E
  b : Dual F E

attribute [local instance] Frame.finI Frame.finE Frame.addE Frame.modE

namespace Frame
variable {F : Type u} [Field F] [Fintype F] [DecidableEq F] (A : Frame F)

def extendGen : (A.E × F) →ₗ[F] (A.I ⊕ Option F → F) where
  toFun x := Sum.elim (A.gen x.1) (lineEval F (A.a x.1,x.2))
  map_add' x y := by
    ext i
    cases i <;> simp [lineEval]; split <;> ring
  map_smul' a x := by
    ext i
    cases i <;> simp [lineEval]; split <;> ring

def extend : Frame F where
  I := A.I ⊕ Option F
  E := A.E × F
  gen := A.extendGen
  a := A.b.comp (LinearMap.fst F A.E F) + LinearMap.snd F A.E F
  b := A.b.comp (LinearMap.fst F A.E F)

def chain : ℕ → Frame F
  | 0 => A
  | r+1 => (chain r).extend

def Valid :=
  Function.Injective A.gen ∧ Projective A.gen.range ∧ Connected A.gen ∧
    DivisibleBy A.gen.range (Fintype.card F) ∧
    (∀ i (c : F), ¬ ∀ x, A.gen x i = c * A.a x) ∧
    (∃ x, A.a x = 1) ∧ (∃ x, A.a x = 0 ∧ A.b x = 1)

def Separated := ∃ x y, A.a x = 1 ∧ A.a y = 1 ∧ ∀ i, A.gen x i * A.gen y i = 0

omit [Fintype F] [DecidableEq F] in
theorem extend_inj (hi : Function.Injective A.gen) : Function.Injective A.extendGen := by
  intro x y h
  exact Prod.ext (hi (funext fun i => congrFun h (.inl i))) (congrFun h (.inr none))

omit [Fintype F] [DecidableEq F] in
theorem extend_surj (ha : ∃ x, A.a x = 1) (x : F × F) :
    ∃ y : A.E × F, (A.a y.1,y.2) = x := by
  obtain ⟨z,hz⟩ := ha
  exact ⟨(x.1 • z,x.2),by simp [hz]⟩

omit [Fintype F] [DecidableEq F] in
theorem extend_proj (hp : Projective A.gen.range)
    (ha : ∃ x, A.a x = 1) (hf : ∀ i (c : F), ¬ ∀ x, A.gen x i = c * A.a x) :
    Projective A.extendGen.range := by
  have h (i : A.I) (t : Option F) (a : F) : ¬ ∀ x, A.extendGen x (.inl i) =
      a * A.extendGen x (.inr t) := by
    intro he
    cases t with
    | none => exact hf i 0 (fun x => by simpa [extendGen,lineEval] using he (x,0))
    | some t => exact hf i a (fun x => by simpa [extendGen,lineEval] using he (x,0))
  constructor
  · rintro (i|j)
    · obtain ⟨_,⟨x,rfl⟩,hxi⟩ := hp.1 i
      exact ⟨_,⟨(x,0),rfl⟩,hxi⟩
    obtain ⟨_,⟨x,rfl⟩,hxi⟩ := simplex_eff (F := F) j
    obtain ⟨y,rfl⟩ := A.extend_surj ha x
    exact ⟨_,⟨y,rfl⟩,hxi⟩
  rintro (i|s) (j|t) hn ⟨a,he⟩
  · apply hp.2 i j (fun h => hn (by rw [h]))
    refine ⟨a,?_⟩
    rintro _ ⟨x,rfl⟩
    exact he _ ⟨(x,0),rfl⟩
  · exact h i t a (fun x => he _ ⟨x,rfl⟩)
  · exact h j s (a:F)⁻¹ (fun x => by rw [he _ ⟨x,rfl⟩,inv_mul_cancel_left₀ a.ne_zero])
  apply (simplex_proj (F := F)).2 s t (fun h => hn (by rw [h]))
  refine ⟨a,?_⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,rfl⟩ := A.extend_surj ha x
  exact he _ ⟨y,rfl⟩

omit [Fintype F] [DecidableEq F] in
theorem extend_connected (hi : Function.Injective A.gen) (hc : Connected A.gen)
    (ha : ∃ x, A.a x = 1) : Connected A.extendGen := by
  intro P hp
  let R := (LinearMap.fst F A.E F).comp (P.comp (LinearMap.inl F A.E F))
  have hr : Mask A.gen R := by
    intro i
    rcases hp (.inl i) with h|h
    · exact .inl fun x => h (x,0)
    exact .inr fun x => h (x,0)
  have he (x : A.E × F) : (P x).1 = R x.1 := by
    apply hi
    ext i
    rcases hp (.inl i) with h|h
    · exact (h x).trans (h (x.1,0)).symm
    exact (h x).trans (h (x.1,0)).symm
  obtain ⟨z,hz⟩ := ha
  let y : A.E × F := (z,1)
  have hm : A.a (P y).1 + (P y).2 = 0 ∨ A.a (P y).1 + (P y).2 = 1+1 := by
    rcases hp (.inr (some 1)) with h|h
    · left; simpa [extendGen,lineEval] using h y
    right
    have hh := h y
    change A.a (P y).1 + 1*(P y).2 = A.a z + 1*1 at hh
    simpa [hz] using hh
  rw [he] at hm
  rcases hc R hr with h0|h1
  · left
    rcases hp (.inr none) with h|h
    · exact LinearMap.ext fun x => Prod.ext ((he x).trans (by rw [h0]; rfl)) (h x)
    have h2 : (P y).2 = 1 := h y
    simp [h0,h2] at hm
  right
  rcases hp (.inr none) with h|h
  · have h2 : (P y).2 = 0 := h y
    rw [h1,h2,LinearMap.id_apply,show y.1=z by rfl,hz] at hm
    simp at hm
  exact LinearMap.ext fun x => Prod.ext ((he x).trans (by rw [h1]; rfl)) (h x)

theorem extend_valid (h : A.Valid) : A.extend.Valid := by
  obtain ⟨hi,hp,hc,hd,hf,ha,z,hz,hb⟩ := h
  refine ⟨A.extend_inj hi,A.extend_proj hp ha hf,A.extend_connected hi hc ha,?_,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    change Fintype.card F ∣ wt (A.extendGen x)
    unfold wt
    rw [Fintype.sum_sum_type]
    exact dvd_add (hd _ ⟨x.1,rfl⟩) (simplex_dvd _ ⟨(A.a x.1,x.2),rfl⟩)
  · rintro (i|t) c he
    · obtain ⟨_,⟨x,rfl⟩,hx⟩ := hp.1 i
      have hh : A.gen x i = c * (A.b x + -A.b x) := he (x,-A.b x)
      exact hx (by simpa using hh)
    cases t with
    | none =>
      have h1 : 0 = c*(A.b z + 0) := he (z,0)
      have h2 : 1 = c*(A.b z + 1) := he (z,1)
      rw [hb,add_zero,mul_one] at h1
      simp [← h1] at h2
    | some t =>
      obtain ⟨x,hx⟩ := ha
      have h1 : A.a z + t*0 = c*(A.b z + 0) := he (z,0)
      have h2 : A.a x + t*0 = c*(A.b x + 0) := he (x,0)
      simp [hz,hb] at h1
      simp [hx,← h1] at h2
  · exact ⟨(0,1),show A.b 0 + 1 = 1 by simp⟩
  exact ⟨(z,-1),show A.b z + -1 = 0 by rw [hb]; simp,hb⟩

theorem extend_separated (h : A.Valid) : A.extend.Separated := by
  obtain ⟨_,_,_,_,_,_,z,hz,hb⟩ := h
  refine ⟨(0,1),(z,0),show A.b 0 + 1 = 1 by simp,show A.b z + 0 = 1 by simp [hb],?_⟩
  change ∀ i, A.extendGen (0,1) i * A.extendGen (z,0) i = 0
  rintro (i|i)
  · simp [extendGen]
  cases i <;> simp [extendGen,lineEval,hz]

theorem chain_valid (h : A.Valid) (r : ℕ) : (A.chain r).Valid := by
  induction r with
  | zero => exact h
  | succ r ih => exact (A.chain r).extend_valid ih

omit [DecidableEq F] in
theorem chain_size (r : ℕ) :
    Fintype.card (A.chain r).I = Fintype.card A.I + r*(Fintype.card F+1) ∧
      finrank F (A.chain r).E = finrank F A.E + r := by
  induction r with
  | zero => simp [chain]; constructor <;> rfl
  | succ r ih =>
    change Fintype.card ((A.chain r).I ⊕ Option F) = _ ∧ finrank F ((A.chain r).E × F) = _
    rw [Fintype.card_sum,Fintype.card_option,ih.1,Module.finrank_prod,ih.2,finrank_self]
    constructor <;> ring

omit [Fintype F] [DecidableEq F] in
theorem extend_nofull : NoFull A.extendGen.range := by
  rintro _ ⟨x,rfl⟩
  by_cases h : x.2 = 0
  · exact ⟨.inr none,h⟩
  refine ⟨.inr (some (-A.a x.1/x.2)),?_⟩
  change A.a x.1 + (-A.a x.1/x.2)*x.2 = 0
  rw [div_mul_cancel₀ _ h,add_neg_cancel]

theorem extend_bad (hs : A.Separated) (hq : Fintype.card F = 4 ∨ Fintype.card F = 5 ∧ CharP F 5) :
    hMax 1 A.extendGen.range < finrank F A.extendGen.range := by
  refine lt_of_le_of_ne (hMax_le _ _) ?_
  intro he
  obtain ⟨v,hv⟩ := (hMax_eq_iff _ _).mp he
  obtain ⟨x,y,hx,hy,hxy⟩ := hs
  have h : hMax 1 (simplex F) = 2 := by
    refine Eq.trans ((hMax_eq_iff _ _).mpr ⟨v ∘ Sum.inr,?_⟩) simplex_dim
    rintro _ ⟨u,rfl⟩ _ ⟨w,rfl⟩
    have H := hv _ ⟨(u.1 • x,u.2),rfl⟩ _ ⟨(w.1 • y,w.2),rfl⟩
    unfold form at H
    rw [Fintype.sum_sum_type] at H
    have h0 (i : A.I) : (v (.inl i):F)^(1+1) * A.gen (u.1 • x) i *
        A.gen (w.1 • y) i ^ 1 = 0 := by
      rw [map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,pow_one]
      rcases mul_eq_zero.mp (hxy i) with h|h <;> simp [h]
    have hsub (i : A.I) : (v (.inl i):F)^(1+1) * A.extendGen (u.1 • x,u.2) (.inl i) *
        A.extendGen (w.1 • y,w.2) (.inl i) ^ 1 = 0 := h0 i
    simp only [hsub,sum_const_zero,zero_add] at H
    simpa [form,extendGen,hx,hy] using H
  have := simplex_bad hq
  omega

/-- Adding two or more lines makes the last line impossible to cancel,
independently of the starting Gram matrices. -/
theorem chain_family (hv : A.Valid) (r : ℕ)
    (hq : Fintype.card F = 4 ∨ Fintype.card F = 5 ∧ CharP F 5) :
    let D := (A.chain (r+2)).gen.range
    Fintype.card (A.chain (r+2)).I = Fintype.card A.I + (r+2)*(Fintype.card F+1) ∧
      finrank F D = finrank F A.E + (r+2) ∧ Projective D ∧ IndecomposableCode D ∧
      DivisibleBy D (Fintype.card F) ∧ NoFull D ∧ hMax 1 D < finrank F D := by
  intro D
  obtain ⟨hi,hp,hc,hd,_⟩ := A.chain_valid hv (r+2)
  have hs := (A.chain r).extend_separated (A.chain_valid hv r)
  exact ⟨(A.chain_size _).1,(LinearMap.finrank_range_of_inj hi).trans (A.chain_size _).2,
    hp,connected_range _ hi hc,hd,(A.chain (r+1)).extend_nofull,
      (A.chain (r+1)).extend_bad hs hq⟩
end Frame
end
end InfoTheory.PaperProofs.DivisibleMonomialHull

namespace InfoTheory.PaperProofs.DivisibleMonomialHull.Cycle
open Finset Module
noncomputable section
open scoped Classical
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k s : ℕ}

def edge (v : Option F → Fˣ) (x y : F × F) :=
  form 1 (fun t => (v t:F)^2) (lineEval F x) (lineEval F y)
def left (v : Option F → Fˣ) := edge v (1,0) (1,0)
def right (v : Option F → Fˣ) := edge v (0,1) (0,1)
def cross (v : Option F → Fˣ) := edge v (1,0) (0,1)
def sign (a : F) := a = 1 ∨ a = -1

/-- The finite edge table checked by the F5 certificate. -/
def Table (F : Type*) [Field F] [Fintype F] :=
  (∀ v : Option F → Fˣ, cross v = 0 → (sign (left v) ↔ ¬ sign (right v))) ∧
  (∃ v : Option F → Fˣ, left v = 1 ∧ right v = 0 ∧ cross v = 0) ∧
  (∃ v : Option F → Fˣ, left v = 0 ∧ right v = -1 ∧ cross v = 0)

omit [DecidableEq F] in
theorem edge_eq (v : Option F → Fˣ) (x y : F × F) :
    edge v x y = left v*x.1*y.1 + right v*x.2*y.2 + cross v*(x.1*y.2+x.2*y.1) := by
  unfold left right cross edge form
  simp only [sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases i <;> simp [lineEval]; ring

def gen (F : Type*) [Field F] (k : ℕ) :
    (Fin k → F) →ₗ[F] (Fin k × Option F → F) where
  toFun x j := lineEval F (x j.1,x (finRotate k j.1)) j.2
  map_add' x y := by
    ext j
    exact congrFun (map_add (lineEval F) (x j.1,x (finRotate k j.1))
      (y j.1,y (finRotate k j.1))) _
  map_smul' a x := by
    ext j
    exact congrFun (map_smul (lineEval F) a (x j.1,x (finRotate k j.1))) _

omit [DecidableEq F] [Fintype F] in
theorem gen_inj : Function.Injective (gen F k) := by
  intro x y h
  exact funext fun i => by simpa [gen,lineEval] using congrFun h (i,some 0)

omit [DecidableEq F] [Fintype F] in
theorem gen_dim : finrank F (gen F k).range = k := by
  rw [LinearMap.finrank_range_of_inj gen_inj,finrank_pi,Fintype.card_fin]

theorem gen_divisible : DivisibleBy (gen F k).range (Fintype.card F) := by
  rintro _ ⟨x,rfl⟩
  unfold wt
  rw [Fintype.sum_prod_type]
  exact dvd_sum fun i _ => simplex_dvd _ ⟨(x i,x (finRotate k i)),rfl⟩

theorem rotor (i : Fin (k+1)) (hk : 2 ≤ k) :
    finRotate (k+1) i ≠ i ∧ finRotate (k+1) (finRotate (k+1) i) ≠ i := by
  have h1 : (1 : Fin (k+1)).val = 1 := by
    change 1 % (k+1) = 1; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (1+1 : Fin (k+1)).val = 2 := by
    rw [Fin.val_add,h1,Nat.mod_eq_of_lt (by omega)]
  rw [finRotate_apply,finRotate_apply,add_assoc]
  constructor
  · intro h
    have h' := add_left_cancel (h.trans (add_zero i).symm)
    rw [h',Fin.val_zero] at h1
    omega
  intro h
  have h' := add_left_cancel (h.trans (add_zero i).symm)
  rw [h',Fin.val_zero] at h2
  omega

omit [Fintype F] [DecidableEq F] in
theorem gen_connected (hk : 2 ≤ k) : Connected (gen F (k+1)) := by
  intro P hp
  have hm (i : Fin (k+1)) : ∃ a : F, (a = 0 ∨ a = 1) ∧ ∀ x, P x i = a*x i := by
    rcases hp (i,some 0) with h|h
    · exact ⟨0,.inl rfl,fun x => by simpa [gen,lineEval] using h x⟩
    exact ⟨1,.inr rfl,fun x => by simpa [gen,lineEval] using h x⟩
  choose a ha he using hm
  have hrot (i : Fin (k+1)) : a (finRotate (k+1) i) = a i := by
    let j := finRotate (k+1) i
    have hj : j ≠ i := (rotor i hk).1
    let x : Fin (k+1) → F := Pi.single i 1 - Pi.single j 1
    have hx : x i = 1 := by simp [x,Ne.symm hj]
    have hy : x j = -1 := by simp [x,hj]
    have hz : P x i + 1*P x j = 0 ∨ P x i + 1*P x j = x i+1*x j :=
      (hp (i,some 1)).imp (fun h => h x) (fun h => h x)
    rw [he,he,hx,hy] at hz
    simp at hz
    exact (sub_eq_zero.mp (show a i - a j = 0 by rw [sub_eq_add_neg]; exact hz)).symm
  have hconst (n : ℕ) (hn : n < k+1) : a ⟨n,hn⟩ = a 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hh : n < k := by omega
      rw [← finRotate_of_lt hh,hrot,ih]
  rcases ha 0 with h|h
  · left; apply LinearMap.ext; intro x; funext i; rw [he,hconst i i.isLt,h,zero_mul]; rfl
  right; apply LinearMap.ext; intro x; funext i; rw [he,hconst i i.isLt,h,one_mul]; rfl

omit [DecidableEq F] in
theorem decompose (v : Fin k × Option F → Fˣ) (x y : Fin k → F) :
    form 1 (fun i => (v i:F)^2) (gen F k x) (gen F k y) =
      ∑ j, edge (fun t => v (j,t)) (x j,x (finRotate k j)) (y j,y (finRotate k j)) := by
  unfold form
  rw [Fintype.sum_prod_type]
  rfl

omit [DecidableEq F] in
theorem cross_zero (hk : 2 ≤ k) (v : Fin (k+1) × Option F → Fˣ)
    (h : ∀ x y, form 1 (fun i => (v i:F)^2) (gen F (k+1) x) (gen F (k+1) y) = 0)
    (i : Fin (k+1)) : cross (fun t => v (i,t)) = 0 := by
  let R := finRotate (k+1)
  let x : Fin (k+1) → F := Pi.single i 1
  let y : Fin (k+1) → F := Pi.single (R i) 1
  have h' := h x y
  rw [decompose,sum_eq_single_of_mem i (mem_univ _)] at h'
  · have hi := (rotor i hk).1
    simpa only [cross,x,y,R,Pi.single_eq_same,Pi.single_eq_of_ne hi,Pi.single_eq_of_ne (Ne.symm hi)] using h'
  intro j _ hj
  have hx : x j = 0 := Pi.single_eq_of_ne hj _
  have hy : y (R j) = 0 := Pi.single_eq_of_ne (R.injective.ne hj) _
  by_cases hji : j = R i
  · have he : x (R j) = 0 := by
      rw [hji]
      exact Pi.single_eq_of_ne (rotor i hk).2 _
    rw [edge_eq,hx,he]; ring
  have he : y j = 0 := Pi.single_eq_of_ne hji _
  rw [edge_eq,hy,he]; ring

omit [DecidableEq F] in
theorem diagonal_sum (v : Fin k × Option F → Fˣ)
    (h : ∀ i, cross (fun t => v (i,t)) = 0) (x y : Fin k → F) :
    form 1 (fun i => (v i:F)^2) (gen F k x) (gen F k y) =
      ∑ j, (left (fun t => v (j,t)) + right (fun t => v ((finRotate k).symm j,t)))*x j*y j := by
  rw [decompose]
  simp only [edge_eq,h,zero_mul,add_zero,add_mul,sum_add_distrib]
  congr 1
  rw [← Equiv.sum_comp (finRotate k) (fun j => right (fun t => v ((finRotate k).symm j,t))*x j*y j)]
  simp only [Equiv.symm_apply_apply]

theorem cycle_upper (hs : 1 ≤ s) (ht : Table F) :
    hMax 1 (gen F (2*s+1)).range < 2*s+1 := by
  have hdim := gen_dim (k := 2*s+1) (F := F)
  refine lt_of_le_of_ne ((hMax_le _ _).trans_eq hdim) ?_
  intro he
  obtain ⟨v,hv⟩ := (hMax_eq_iff _ _).mp (he.trans hdim.symm)
  have h (x y : Fin (2*s+1) → F) :
      form 1 (fun i => (v i:F)^2) (gen F _ x) (gen F _ y) = 0 := hv _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  have hc := cross_zero (by omega : 2 ≤ 2*s) v h
  let R := finRotate (2*s+1)
  let A (i : Fin (2*s+1)) := left (fun t => v (i,t))
  let B (i : Fin (2*s+1)) := right (fun t => v (i,t))
  have hd (i : Fin (2*s+1)) : A i + B (R.symm i) = 0 := by
    have hh := h (Pi.single i 1) (Pi.single i 1)
    rw [diagonal_sum v hc] at hh
    simpa [Pi.single_apply,A,B,R] using hh
  let f (i) := if sign (A i) then (1:ℕ) else 0
  have hf (i) : f i + f (R i) = 1 := by
    have hi : A (R i) = -B i :=
      add_eq_zero_iff_eq_neg.mp (by simpa using hd (R i))
    have he : sign (A i) ↔ ¬ sign (B i) := ht.1 _ (hc i)
    have hn : sign (-B i) ↔ sign (B i) := by simp [sign,neg_eq_iff_eq_neg,or_comm]
    unfold f
    rw [hi,hn,he]
    by_cases h : sign (B i) <;> simp [h]
  have H := sum_congr (s₁ := univ) rfl fun i _ => hf i
  rw [sum_add_distrib,Equiv.sum_comp R f,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one] at H
  omega

theorem cycle_lower (ht : Table F) : 2*s ≤ hMax 1 (gen F (2*s+1)).range := by
  obtain ⟨_,⟨v,hv⟩,w,hw⟩ := ht
  let R := finRotate (2*s+1)
  let u (j : Fin (2*s+1)) := if j.val % 2 = 0 then v else w
  let z (i : Fin (2*s+1) × Option F) := u i.1 i.2
  have hz (i : Fin (2*s+1)) : cross (fun t => z (i,t)) = 0 := by
    change cross (u i) = 0
    unfold u; split
    · exact hv.2.2
    exact hw.2.2
  have he (j : Fin (2*s+1)) (hj : j ≠ 0) : left (u j) + right (u (R.symm j)) = 0 := by
    have hr : (R.symm j).val = j.val - 1 := coe_finRotate_symm_of_ne_zero hj
    have hj' : j.val ≠ 0 := by exact fun h => hj (Fin.ext h)
    unfold u
    rw [hr]
    by_cases h : j.val % 2 = 0
    · rw [ite_eq_left h,ite_eq_right (by omega),hv.1,hw.2.1,add_neg_cancel]
    rw [ite_eq_right h,ite_eq_left (by omega),hw.1,hv.2.1,zero_add]
  let D := (gen F (2*s+1)).range
  let B := LinearEquiv.ofInjective (gen F (2*s+1)) gen_inj
  let L : D →ₗ[F] F := (LinearMap.proj 0).comp B.symm.toLinearMap
  have hk : L.ker ≤ scaledHull 1 D z := by
    intro x hx
    obtain ⟨x,rfl⟩ := B.surjective x
    have hx' : x 0 = 0 := by
      change B.symm (B x) 0 = 0 at hx
      rwa [B.symm_apply_apply] at hx
    rintro _ ⟨y,rfl⟩
    change form 1 (fun i => (z i:F)^2) (gen F _ x) (gen F _ y) = 0
    rw [diagonal_sum z hz]
    apply sum_eq_zero
    intro j _
    by_cases hj : j = 0
    · simp [hj,hx']
    change (left (u j) + right (u (R.symm j)))*x j*y j = 0
    rw [he j hj,zero_mul,zero_mul]
  have h1 := (Submodule.finrank_mono hk).trans (hull_le_max _ _ _)
  have h2 := L.finrank_range_add_finrank_ker
  have h3 := L.range.finrank_le
  rw [finrank_self] at h3
  have h4 : finrank F D = 2*s+1 := gen_dim
  change 2*s ≤ hMax 1 D
  omega

theorem cycle (hs : 1 ≤ s) (ht : Table F) :
    let C := (gen F (2*s+1)).range
    Fintype.card (Fin (2*s+1) × Option F) = (2*s+1)*(Fintype.card F+1) ∧
      finrank F C = 2*s+1 ∧ IndecomposableCode C ∧ DivisibleBy C (Fintype.card F) ∧
      hMax 1 C = 2*s :=
  ⟨by simp,gen_dim,connected_range _ gen_inj (gen_connected (by omega)),gen_divisible,
    le_antisymm (Nat.le_of_lt_succ (cycle_upper hs ht)) (cycle_lower ht)⟩

end
end InfoTheory.PaperProofs.DivisibleMonomialHull.Cycle

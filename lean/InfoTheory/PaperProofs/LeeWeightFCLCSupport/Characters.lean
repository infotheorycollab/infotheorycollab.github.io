module
public import InfoTheory.PaperProofs.LeeWeightFCLCSupport.Interval
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.CharP.Two
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import InfoTheory.PaperProofs.LeeWeightFCLCSupport.Transforms
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Character arrays, maximal arcs and projective block constructions. -/
@[expose] public section
noncomputable section

/-! ## Characters -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC
open Finset
variable {q : ℕ} [NeZero q] {F : Type} [Field F] [Fintype F] [DecidableEq F]

abbrev Character (F : Type) [Field F] (q : ℕ) := Fˣ →* Multiplicative (ZMod q)
variable (χ : Character F q)

def symb (a : F) : ZMod q := if h : a = 0 then 0 else (χ (Units.mk0 a h)).toAdd
def array (x : F) (i : F × ZMod q) : ZMod q :=
  if i.1 = x then i.2 else symb χ (x-i.1)
def padded (x : F) : (F × ZMod q) ⊕ ZMod q → ZMod q :=
  Sum.elim (array χ x) (fun _ => 0)

variable {χ} {x y : F}

omit [NeZero q] [Fintype F] in
theorem symb_mul {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) :
    symb χ (u*v) = symb χ u + symb χ v := by
  simp only [symb,dite_eq_right (mul_ne_zero hu hv),dite_eq_right hu,dite_eq_right hv]
  rw [show Units.mk0 (u*v) (mul_ne_zero hu hv) = Units.mk0 u hu * Units.mk0 v hv by apply Units.ext; rfl,map_mul]
  rfl

omit [NeZero q] [Fintype F] in
theorem symb_one : symb χ 1 = 0 := by
  rw [symb,dite_eq_right one_ne_zero,show Units.mk0 (1:F) one_ne_zero = 1 by apply Units.ext; rfl,map_one]
  rfl

omit [NeZero q] in
theorem char_translate (hs : Function.Surjective χ) (g : ZMod q → ℝ) (u : ZMod q) :
    ∑ z : F, g (u + symb χ z) = (∑ z : F, g (symb χ z)) + (g u - g 0) := by
  obtain ⟨v,hv⟩ := hs (Multiplicative.ofAdd u)
  have he : symb χ v.val = u := by
    rw [symb,dite_eq_right v.ne_zero,show Units.mk0 (v:F) v.ne_zero = v by apply Units.ext; rfl,hv]
    rfl
  have h (z : F) : g (u + symb χ z) =
      g (symb χ ((v:F)*z)) + if z = 0 then g u - g 0 else 0 := by
    by_cases hz : z = 0
    · subst z
      simp [symb]
    · rw [ite_eq_right hz,add_zero,symb_mul v.ne_zero hz,he]
  simp_rw [h]
  rw [sum_add_distrib]
  have ht : (∑ z : F, g (symb χ ((v:F)*z))) = ∑ z : F, g (symb χ z) :=
    Equiv.sum_comp (Equiv.mulLeft₀ (v:F) v.ne_zero) (fun z => g (symb χ z))
  rw [ht]
  simp

theorem char_sum (hs : Function.Surjective χ) (g : ZMod q → ℝ) :
    (q:ℝ) * (∑ z : F, g (symb χ z)) =
      ((Fintype.card F:ℝ)-1) * (∑ a, g a) + q * g 0 := by
  have h := sum_congr (s₁ := univ) rfl (fun u _ => char_translate hs g u)
  rw [sum_comm] at h
  have he (z : F) : ∑ u, g (u + symb χ z) = ∑ a, g a :=
    Equiv.sum_comp (Equiv.addRight (symb χ z)) g
  simp only [he,sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,sum_sub_distrib,ZMod.card] at h
  linarith

def ratio (x y z : F) := 1 + (x-y)*(y-z)⁻¹

omit [DecidableEq F] in
theorem ratio_bij (hxy : x ≠ y) : Function.Bijective (ratio x y) := by
  apply Fintype.bijective_iff_injective_and_card _ |>.mpr
  refine ⟨fun a b h => ?_,rfl⟩
  unfold ratio at h
  exact sub_right_inj.mp (inv_injective (mul_left_cancel₀ (sub_ne_zero.mpr hxy) (add_left_cancel h)))

omit [NeZero q] [Fintype F] in
theorem ratio_symb {z : F} (hx : z ≠ x) (hy : z ≠ y) :
    symb χ (ratio x y z) = symb χ (x-z) - symb χ (y-z) := by
  have h := sub_ne_zero.mpr (Ne.symm hy)
  have he : ratio x y z * (y-z) = x-z := by
    rw [ratio,add_mul,one_mul,mul_assoc,inv_mul_cancel₀ h,mul_one]
    abel
  have hr : ratio x y z ≠ 0 := by
    intro hr
    rw [hr,zero_mul] at he
    exact hx (sub_eq_zero.mp he.symm).symm
  apply eq_sub_iff_add_eq.mpr
  rw [← symb_mul hr h,he]

omit [Fintype F] in
theorem char_row (hxy : x ≠ y) (g : ZMod q → ℝ) (z : F) :
    (∑ a : ZMod q, g (array χ x (z,a) - array χ y (z,a))) =
      (q:ℝ)*g (symb χ (ratio x y z)) +
      (if z=x then (∑ a, g a)-q*g 0 else 0) + (if z=y then (∑ a, g a)-q*g 0 else 0) := by
  by_cases hx : z=x
  · subst z
    have he : ratio x y x = 0 := by
      unfold ratio
      rw [← neg_sub x y,inv_neg,mul_neg,mul_inv_cancel₀ (sub_ne_zero.mpr hxy)]
      abel
    have hu : ∑ a, g (a-symb χ (y-x)) = ∑ a, g a := (Equiv.subRight _).sum_comp g
    simp only [array,hxy,ite_false,ite_true,hu,he,show symb χ 0 = 0 by simp [symb]]
    ring
  by_cases hy : z=y
  · subst z
    have hu : ∑ a, g (symb χ (x-y)-a) = ∑ a, g a := (Equiv.subLeft _).sum_comp g
    simp only [array,hx,ite_false,ite_true,hu,show ratio x y y = 1 by simp [ratio],symb_one]
    ring
  simp [array,hx,hy,ratio_symb (χ := χ) hx hy,ZMod.card]

theorem char_uniform (hs : Function.Surjective χ) (hxy : x ≠ y) (g : ZMod q → ℝ) :
    ∑ i, g (padded χ x i - padded χ y i) =
      ((Fintype.card F:ℝ)+1) * ∑ a, g a := by
  have h : (∑ z, g (symb χ (ratio x y z))) = ∑ z : F, g (symb χ z) :=
    (Equiv.ofBijective _ (ratio_bij hxy)).sum_comp (fun z => g (symb χ z))
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [padded,Sum.elim_inl,Sum.elim_inr,sub_self,char_row hxy,sum_add_distrib,
    sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul,ZMod.card,← mul_sum,h]
  linarith [char_sum hs g]

theorem char_count (hs : Function.Surjective χ) (hxy : x ≠ y) (a : ZMod q) :
    (univ.filter (fun i => padded χ x i - padded χ y i = a)).card =
      Fintype.card F + 1 := by
  have h := char_uniform hs hxy (fun b => if b=a then 1 else 0)
  rw [sum_boole,sum_ite_eq',ite_eq_left (mem_univ _),mul_one] at h
  exact_mod_cast h

theorem lee_sum (q : ℕ) [NeZero q] : ∑ a : ZMod q, (lee a:ℝ) = q * delta q := by
  have hh : ∑ a : ZMod q, ∑ s, phi a s * phi 0 s = 0 := by
    rw [sum_comm]
    simp only [← sum_mul,centered,zero_mul,sum_const_zero]
  simp only [gram,sub_zero,sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hh
  linarith

theorem char_dist (hs : Function.Surjective χ) (hxy : x ≠ y) :
    (leeDist (array χ x) (array χ y) : ℝ) = q*((Fintype.card F:ℝ)+1)*delta q := by
  have h := char_uniform hs hxy (fun a => (lee a:ℝ))
  rw [Fintype.sum_sum_type,lee_sum] at h
  simp only [padded,Sum.elim_inl,Sum.elim_inr,sub_self,show lee (0:ZMod q) = 0 by simp [lee],
    Nat.cast_zero,sum_const_zero,add_zero] at h
  rw [leeDist,Nat.cast_sum,h]
  ring

theorem char_gram (hs : Function.Surjective χ) (hxy : x ≠ y) :
    (∑ i, ∑ s, phi (array χ x i) s * phi (array χ y i) s) = -(q:ℝ)*delta q := by
  rw [word_gram,char_dist hs hxy,Fintype.card_prod,ZMod.card,Nat.cast_mul]
  ring

end InfoTheory.PaperProofs.LeeWeightFCLC

/-! ## Denniston -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC
open Finset
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

def line (K : Finset (F × F)) (a b c : F) :=
  K.filter (fun p => a*p.1 + b*p.2 + c = 0)

def quad (e x y : F) := x^2+x*y+e*y^2

def Arc (F : Type) [Field F] [Fintype F] [DecidableEq F] (r : ℕ) :=
  ∃ K : Finset (F × F), K.card = Fintype.card F*r - Fintype.card F + r ∧
    ∀ a b c : F, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      (line K a b c).card = 0 ∨ (line K a b c).card = r

omit [DecidableEq F] in
theorem anisotropic :
    ∃ e : F, ∀ x y : F, quad e x y = 0 → x = 0 ∧ y = 0 := by
  let f (x : F) := x^2+x
  have hn : ¬Function.Surjective f := by
    intro hs
    have hi := (Finite.injective_iff_surjective (f := f)).mpr hs
    exact zero_ne_one (hi (show f 0 = f 1 by simp [f,CharTwo.add_self_eq_zero]))
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨e,he⟩ := hn
  refine ⟨e,fun x y h => ?_⟩
  by_cases hy : y=0
  · subst y
    simpa [quad] using h
  · exfalso
    apply he (x/y)
    rw [← CharTwo.add_eq_zero]
    unfold f
    unfold quad at h
    field_simp
    linear_combination h

omit [DecidableEq F] [CharP F 2] in
theorem subgroup_size {u s : ℕ} (hL : Fintype.card F = 2^u) (hs : s ≤ u) :
    ∃ H : AddSubgroup F, Nat.card H = 2^s := by
  have hd : 2^s ∣ Nat.card (Multiplicative F) := by
    change 2^s ∣ Nat.card F
    rw [Nat.card_eq_fintype_card,hL]
    exact pow_dvd_pow 2 hs
  obtain ⟨K,h⟩ := Sylow.exists_subgroup_card_pow_prime 2 hd
  exact ⟨K.toAddSubgroup',h⟩

/- The two-to-one quadratic map on a secant becomes a permutation after
moving one member of each fiber to the disjoint coset. -/
omit [DecidableEq F] in
theorem translate_perm (g : F → F) (v z : F)
    (ha : ∀ x y, g (x+y) = g x + g y)
    (hk : ∀ t, g t = 0 → t = 0 ∨ t = z) (hv : ∀ t, g t ≠ v) :
    ∃ e : F ≃ F, ∀ t, e t = g t ∨ e t = g t + v := by
  let idx := Fintype.equivFin F
  let f (t : F) := if idx t ≤ idx (t+z) then g t else g t + v
  have hdiff (x y : F) : g x ≠ g y + v := by
    intro h
    apply hv (x+y)
    rw [ha,h,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  have hi : Function.Injective f := by
    intro x y he
    have hg : g x = g y := by
      unfold f at he
      split_ifs at he
      · exact he
      · exact (hdiff _ _ he).elim
      · exact (hdiff _ _ he.symm).elim
      · exact add_right_cancel he
    have hz := hk (x+y) (by rw [ha,hg,CharTwo.add_self_eq_zero])
    rcases hz with hz|hz
    · exact CharTwo.add_eq_zero.mp hz
    · have hx : x+z=y := by rw [← hz,CharTwo.add_cancel_left]
      have hy : y+z=x := by rw [← hz,add_comm x y,CharTwo.add_cancel_left]
      unfold f at he
      rw [hx,hy] at he
      split_ifs at he with u w
      · exact idx.injective (le_antisymm u w)
      · exact (hdiff _ _ he).elim
      · exact (hdiff _ _ he.symm).elim
      · exact (u (le_of_not_ge ‹¬ idx y ≤ idx x›)).elim
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,rfl⟩),?_⟩
  intro t
  change f t = _ ∨ f t = _
  unfold f
  split <;> simp

theorem quad_count (H : AddSubgroup F) [DecidablePred (· ∈ H)]
    (u w v : F) (hu : u ≠ 0) (hv : v ∈ H)
    (hn : w ≠ 0 → ∀ t, v + (u*t^2+w*t) ≠ 0) :
    (univ.filter (fun t => v + (u*t^2+w*t) ∈ H)).card = Nat.card H := by
  let g (t : F) := u*t^2+w*t
  have ha (x y : F) : g (x+y) = g x + g y := by
    unfold g; rw [CharTwo.add_sq];ring
  have hk (t : F) (h : g t = 0) : t = 0 ∨ t = w/u := by
    have he : (u*t+w)*t=0 := by rw [← h];unfold g;ring
    rcases mul_eq_zero.mp he with hh|hh
    · exact Or.inr ((eq_div_iff hu).mpr (by rw [mul_comm];exact CharTwo.add_eq_zero.mp hh))
    · exact Or.inl hh
  have hp : ∃ e : F ≃ F, ∀ t, e t = g t ∨ e t = g t + v := by
    by_cases hw : w=0
    · have hi : Function.Injective g := by
        intro x y h
        have := hk (x+y) (by rw [ha,h,CharTwo.add_self_eq_zero])
        rw [hw,zero_div,or_self] at this
        exact CharTwo.add_eq_zero.mp this
      exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hi,rfl⟩),
        fun _ => Or.inl rfl⟩
    · exact translate_perm g v (w/u) ha hk (fun t h => hn hw t
        (CharTwo.add_eq_zero.mpr h.symm))
  obtain ⟨e,he⟩ := hp
  have hh (t : F) : v + g t ∈ H ↔ e t ∈ H := by
    rcases he t with h|h
    · rw [h]
      exact ⟨fun hu => by simpa only [CharTwo.add_cancel_left] using H.add_mem hv hu,
        H.add_mem hv⟩
    · rw [h,add_comm]
  rw [Nat.card_eq_fintype_card,← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquiv e (fun t => by
    simpa only [mem_filter,mem_univ,true_and] using hh t))

def points (H : AddSubgroup F) [DecidablePred (· ∈ H)] (e : F) :=
  univ.filter (fun p : F × F => quad e p.1 p.2 ∈ H)

theorem secant (H : AddSubgroup F) [DecidablePred (· ∈ H)]
    {e : F} (he : ∀ x y, quad e x y = 0 → x = 0 ∧ y = 0)
    (a b c x y : F) (hab : a ≠ 0 ∨ b ≠ 0)
    (hm : quad e x y ∈ H) (hxy : a*x+b*y+c=0) :
    (line (points H e) a b c).card = Nat.card H := by
  let p (t : F) := (x+t*b,y+t*a)
  have hp (t : F) : a*(x+t*b)+b*(y+t*a)+c=0 := by
    rw [show a*(x+t*b)+b*(y+t*a)+c = a*x+b*y+c+(a*b*t+a*b*t) by ring,
      CharTwo.add_self_eq_zero,add_zero,hxy]
  have hf (t : F) : quad e (x+t*b) (y+t*a) = quad e x y + (quad e b a*t^2+c*t) := by
    have hc := (CharTwo.add_eq_zero.mp hxy).symm
    rw [hc]
    unfold quad
    rw [CharTwo.add_sq,CharTwo.add_sq]
    ring
  have hu : quad e b a ≠ 0 := by
    intro h
    obtain ⟨hb,ha⟩ := he _ _ h
    exact hab.elim (· ha) (· hb)
  have hn (hc : c ≠ 0) (t : F) : quad e x y + (quad e b a*t^2+c*t) ≠ 0 := by
    rw [← hf]
    intro h
    obtain ⟨hx,hy⟩ := he _ _ h
    exact hc (by simpa only [hx,hy,mul_zero,zero_add] using hp t)
  rw [← quad_count H _ _ _ hu hm hn,eq_comm]
  refine card_bij (fun t _ => p t) ?_ ?_ ?_
  · intro t ht
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by
      change quad e (x+t*b) (y+t*a) ∈ H; rw [hf];exact (mem_filter.mp ht).2⟩,hp t⟩
  · intro s _ t _ h
    obtain ⟨hx,hy⟩ := Prod.mk.inj h
    rcases hab with ha|hb
    · exact mul_right_cancel₀ ha (add_left_cancel hy)
    · exact mul_right_cancel₀ hb (add_left_cancel hx)
  · rintro ⟨u,v⟩ ht
    simp only [line,points,mem_filter,mem_univ,true_and] at ht
    have h : ∃ t, p t = (u,v) := by
      rcases hab with ha|hb
      · refine ⟨(v-y)/a,Prod.ext ?_ ?_⟩
        · change x+(v-y)/a*b=u
          field_simp
          rw [show v-y=y-v by rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add,add_comm]]
          linear_combination hxy - ht.2
        · change y+(v-y)/a*a=v
          rw [div_mul_cancel₀ _ ha];abel
      · refine ⟨(u-x)/b,Prod.ext ?_ ?_⟩
        · change x+(u-x)/b*b=u
          rw [div_mul_cancel₀ _ hb];abel
        · change y+(u-x)/b*a=v
          field_simp
          rw [show u-x=x-u by rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add,add_comm]]
          linear_combination hxy - ht.2
    obtain ⟨t,heq⟩ := h
    refine ⟨t,mem_filter.mpr ⟨mem_univ _,?_⟩,heq⟩
    rw [← hf]
    obtain ⟨hx,hy⟩ := Prod.mk.inj heq
    rw [hx,hy]
    exact ht.1


/-- Count the origin once and each nonzero point via its projective direction. -/
theorem arc_card (K : Finset (F × F)) (r : ℕ)
    (h₀ : (0,0) ∈ K) (hv : (line K 1 0 0).card = r)
    (hs : ∀ a, (line K a 1 0).card = r) :
    K.card = Fintype.card F*r - Fintype.card F + r := by
  let S := K.filter (fun p => p.1 ≠ 0)
  have hf (a : F) : (S.filter (fun p => p.2/p.1=a)).card = r-1 := by
    have he : (S.filter (fun p => p.2/p.1=a)) = (line K a 1 0).erase (0,0) := by
      ext ⟨x,y⟩
      simp only [S,line,mem_filter,mem_erase,ne_eq,Prod.mk.injEq,one_mul,add_zero,
        CharTwo.add_eq_zero]
      by_cases hx : x=0
      · subst x; simp [eq_comm]; tauto
      · rw [div_eq_iff hx]
        simp [hx,eq_comm]
    rw [he,card_erase_of_mem (by simp [line,h₀]),hs]
  have ht := sum_card_fiberwise_eq_card_filter S univ (fun p => p.2/p.1)
  simp only [hf,sum_const,card_univ,smul_eq_mul,mem_univ,filter_true] at ht
  have hh := card_filter_add_card_filter_not (s := K) (fun p => p.1=0)
  have he : K.filter (fun p => p.1=0) = line K 1 0 0 := by simp [line]
  rw [he,hv] at hh
  change r + S.card = K.card at hh
  rw [Nat.mul_sub,Nat.mul_one] at ht
  omega

theorem denniston {u s : ℕ} (hL : Fintype.card F = 2^u) (hs : s ≤ u) :
    Arc F (2^s) := by
  classical
  obtain ⟨e,he⟩ := anisotropic (F := F)
  obtain ⟨H,hH⟩ := subgroup_size hL hs
  let K := points H e
  have hm : quad e 0 0 ∈ H := by simp [quad]
  have h₀ : (0,0) ∈ K := mem_filter.mpr ⟨mem_univ _,hm⟩
  refine ⟨K,arc_card K (2^s) h₀ ?_ ?_,?_⟩
  · exact (secant H he 1 0 0 0 0 (Or.inl one_ne_zero) hm (by simp)).trans hH
  · intro a
    exact (secant H he a 1 0 0 0 (Or.inr one_ne_zero) hm (by simp)).trans hH
  · intro a b c h
    by_cases hn : (line K a b c).Nonempty
    · obtain ⟨⟨x,y⟩,hp⟩ := hn
      obtain ⟨hx,hxy⟩ := mem_filter.mp hp
      have hab : a ≠ 0 ∨ b ≠ 0 := by
        by_contra! hh
        simp [hh.1,hh.2] at hxy
        simp [hh.1,hh.2,hxy] at h
      exact Or.inr ((secant H he a b c x y hab (mem_filter.mp hx).2 hxy).trans hH)
    · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn))

end InfoTheory.PaperProofs.LeeWeightFCLC

/-! ## Blocks -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC
open Finset
variable {q M r A c n : ℕ} [NeZero q]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def InnerCode (F : Type) (q A c : ℕ) :=
  ∃ f : F → Word q (A-c), ∀ x y, x ≠ y →
    (leeDist (f x) (f y) : ℝ) = A*delta q

def Book (q M n d : ℕ) :=
  ∃ p : Fin M → Word q n, ∀ i j, i ≠ j →
    d*delta q ≤ (leeDist (p i) (p j):ℝ)

omit [NeZero q] in
theorem reshape {ι : Type} [Fintype ι] (hc : Fintype.card ι = n) :
    ∃ g : (ι → ZMod q) → Word q n, ∀ x y, leeDist (g x) (g y) = leeDist x y := by
  let e := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨fun x => x ∘ e,fun x y => Equiv.sum_comp e (fun i => lee (x i-y i))⟩

omit [NeZero q] in
theorem delta_pos (hq : 2 ≤ q) : 0 < delta q := by
  have hh : (0:ℝ) < half q := by exact_mod_cast (show 0 < half q by unfold half;omega)
  have hl : (half q:ℝ) < q := by exact_mod_cast (show half q < q by unfold half;omega)
  exact mul_pos hh (sub_pos.mpr ((div_lt_one (hh.trans hl)).mpr hl))

omit [NeZero q] in
theorem delta_even (hq : 2 ≤ q) (he : 2 ∣ q) : delta q = (half q:ℝ)/2 := by
  have h : (q:ℝ)=2*(half q:ℝ) := by exact_mod_cast (show q=2*half q by unfold half;omega)
  have hh : (0:ℝ) < half q := by exact_mod_cast (show 0 < half q by unfold half;omega)
  unfold delta
  rw [h]
  field_simp
  ring

omit [NeZero q] in
theorem character_exists (hd : q ∣ (Fintype.card F - 1)) :
    ∃ χ : Character F q, Function.Surjective χ := by
  have h : q ∣ Nat.card Fˣ := by rwa [Nat.card_eq_fintype_card,Fintype.card_units]
  let e := (zmodCyclicMulEquiv (G := Fˣ) inferInstance).symm
  let g := AddMonoidHom.toMultiplicative (ZMod.castHom h (ZMod q)).toAddMonoidHom
  refine ⟨g.comp e.toMonoidHom,?_⟩
  intro a
  obtain ⟨x,hx⟩ := ZMod.castHom_surjective h a.toAdd
  obtain ⟨b,hb⟩ := e.surjective (Multiplicative.ofAdd x)
  refine ⟨b,?_⟩
  change g (e b) = a
  rw [hb]
  exact congrArg Multiplicative.ofAdd hx

theorem inner_odd (hd : q ∣ (Fintype.card F - 1)) :
    InnerCode F q (q * (Fintype.card F + 1)) q := by
  obtain ⟨χ,hs⟩ := character_exists hd
  obtain ⟨g,hg⟩ := reshape (q := q) (ι := F × ZMod q)
    (show Fintype.card (F × ZMod q) = q*(Fintype.card F+1)-q by
      rw [Fintype.card_prod,ZMod.card,Nat.mul_succ,Nat.add_sub_cancel,mul_comm])
  refine ⟨g ∘ array χ,fun x y hxy => ?_⟩
  simp only [Function.comp_apply,hg,char_dist hs hxy,Nat.cast_mul,Nat.cast_add,Nat.cast_one]

def antipode (q : ℕ) (a : ZMod 2) : ZMod q := ↑(a.val*half q)

theorem antipode_dist (x y : ZMod 2) :
    lee (antipode q x-antipode q y) = lee (x-y)*half q := by
  have h (z : ZMod 2) : z.val*half q ≤ half q := by
    simpa using Nat.mul_le_mul_right (half q) (show z.val ≤ 1 by have := z.val_lt; omega)
  rw [antipode,antipode,lee_nat (h x) (h y),binary_lee,gap,← Nat.sub_mul,← Nat.sub_mul,
    ← Nat.add_mul,sub_value]
  congr 1
  have := x.val_lt
  have := y.val_lt
  split <;> omega

theorem inner_even [Algebra (ZMod 2) F] (hq : 2 ≤ q) (he : 2 ∣ q) :
    InnerCode F q (Fintype.card F) 1 := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) (one_ne_zero : (1:F) ≠ 0)
  let K := (univ : Finset F).erase 0
  obtain ⟨g,hg⟩ := reshape (q := q) (ι := K)
    (show Fintype.card K = Fintype.card F - 1 by simp [K])
  let c (x : F) (z : K) := antipode q (f (x*z.val))
  refine ⟨g ∘ c,fun x y hxy => ?_⟩
  let d (z : F) := lee (f ((x-y)*z))
  have e (z : F) : d (z+(x-y)⁻¹) + d z = 1 := by
    have hd : ∀ a : ZMod 2, lee (a+1)+lee a=1 := by decide
    unfold d
    rw [mul_add,mul_inv_cancel₀ (sub_ne_zero.mpr hxy),map_add,hf,hd]
  have hsum := sum_congr (s₁ := univ) rfl (fun z _ => e z)
  rw [sum_add_distrib,show (∑ z, d (z+(x-y)⁻¹)) = ∑ z, d z from Equiv.sum_comp (Equiv.addRight (x-y)⁻¹) d,sum_const,card_univ,
    smul_eq_mul,mul_one] at hsum
  have hzero : d 0=0 := by simp [d,lee]
  have hu : 2 * (∑ z : K, d z.val) = Fintype.card F := by
    change 2 * (∑ z ∈ K.attach, d z.val) = _
    rw [sum_attach]
    unfold K
    have hh := sum_erase_add univ d (mem_univ (0:F))
    rw [hzero,Nat.add_zero] at hh
    rw [hh,two_mul]
    exact hsum
  have hd : leeDist (c x) (c y) = (∑ z : K, d z.val)*half q := by
    unfold leeDist c d
    simp only [antipode_dist,← map_sub,← sub_mul,sum_mul]
  simp only [Function.comp_apply,hg,hd,delta_even hq he]
  rw [← hu]
  push_cast
  ring

def evalPoint (w : F × F × F) (p : F × F) := w.1*p.1 + w.2.1*p.2 + w.2.2

omit [NeZero q] in
theorem outer (hq : 2 ≤ q) (hM : M ≤ (Fintype.card F)^3) (hI : InnerCode F q A c)
    (K : Finset (F × F))
    (hK : ∀ a b z : F, (a ≠ 0 ∨ b ≠ 0 ∨ z ≠ 0) → (line K a b z).card ≤ r) :
    Book q M (K.card*(A-c)) ((K.card-r)*A) := by
  obtain ⟨f,hf⟩ := hI
  obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin M) ≤ Fintype.card (F × F × F) by
      simpa [Fintype.card_prod,pow_succ,mul_assoc] using hM)
  obtain ⟨g,hg⟩ := reshape (q := q) (ι := K × Fin (A-c))
    (show Fintype.card (K × Fin (A-c)) = K.card*(A-c) by simp)
  let v (i : Fin M) (p : K × Fin (A-c)) := f (evalPoint (w i) p.1.val) p.2
  refine ⟨g ∘ v,fun i j hij => ?_⟩
  let a := (w i).1-(w j).1
  let b := (w i).2.1-(w j).2.1
  let z := (w i).2.2-(w j).2.2
  have hn : a ≠ 0 ∨ b ≠ 0 ∨ z ≠ 0 := by
    by_contra! h
    exact hij (w.injective (Prod.ext (sub_eq_zero.mp h.1)
      (Prod.ext (sub_eq_zero.mp h.2.1) (sub_eq_zero.mp h.2.2))))
  let B (p : F × F) := a*p.1+b*p.2+z=0
  have hc : K.card-r ≤ (K.filter (fun p => ¬ B p)).card := by
    have h := card_filter_add_card_filter_not (s := K) B
    have hh : (K.filter B).card ≤ r := hK a b z hn
    omega
  have he (p : K) : (leeDist (f (evalPoint (w i) p.val)) (f (evalPoint (w j) p.val)):ℝ) =
      if ¬ B p.val then (A:ℝ)*delta q else 0 := by
    have h : B p.val ↔ evalPoint (w i) p.val = evalPoint (w j) p.val := by
      unfold B evalPoint a b z
      rw [← sub_eq_zero]
      constructor <;> intro h <;> linear_combination h
    by_cases hb : B p.val
    · rw [h.mp hb,self_dist,ite_eq_right (not_not.mpr hb),Nat.cast_zero]
    · rw [ite_eq_left hb]
      exact hf _ _ (h.not.mp hb)
  have hd : (leeDist (v i) (v j):ℝ) = ∑ p : K,
      (leeDist (f (evalPoint (w i) p.val)) (f (evalPoint (w j) p.val)):ℝ) := by
    simp only [leeDist,v,Fintype.sum_prod_type,Nat.cast_sum]
  simp only [Function.comp_apply,hg,hd,he]
  rw [show (∑ p : K, if ¬ B p.val then (A:ℝ)*delta q else 0) =
        (∑ p ∈ K, if ¬ B p then (A:ℝ)*delta q else 0) from
          sum_attach K (fun p => if ¬ B p then (A:ℝ)*delta q else 0),
      ← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
    (mul_nonneg (Nat.cast_nonneg _) (delta_pos hq).le)


theorem parabola (hn : n ≤ Fintype.card F) :
    ∃ K : Finset (F × F), K.card = n ∧
      ∀ a b z : F, (a ≠ 0 ∨ b ≠ 0 ∨ z ≠ 0) → (line K a b z).card ≤ 2 := by
  let f : F → F × F := fun x => (x,x^2)
  have hf : Function.Injective f := fun _ _ he => (Prod.mk.inj he).1
  obtain ⟨K,hK,hc⟩ := exists_subset_card_eq
    (show n ≤ (univ.image f).card by rw [card_image_of_injective _ hf,card_univ];exact hn)
  refine ⟨K,hc,fun a b z h => ?_⟩
  by_contra! hbad
  obtain ⟨p,u,v,hp,hu,hv,hpu,hpv,huv⟩ := two_lt_card_iff.mp hbad
  obtain ⟨x,_,rfl⟩ := mem_image.mp (hK (mem_filter.mp hp).1)
  obtain ⟨y,_,rfl⟩ := mem_image.mp (hK (mem_filter.mp hu).1)
  obtain ⟨w,_,rfl⟩ := mem_image.mp (hK (mem_filter.mp hv).1)
  have hx : a*x + b*x^2 + z = 0 := (mem_filter.mp hp).2
  have hs (j : F) (hj : f j ∈ line K a b z) (hne : f x ≠ f j) : a+b*(x+j) = 0 := by
    have hk : a*j + b*j^2 + z = 0 := (mem_filter.mp hj).2
    apply (mul_eq_zero.mp (show (x-j)*(a+b*(x+j))=0 by linear_combination hx - hk)).resolve_left
    exact sub_ne_zero.mpr (fun he => hne (congrArg f he))
  have hy := hs y hu hpu
  have hw := hs w hv hpv
  have hb : b=0 := (mul_eq_zero.mp (show b*(y-w)=0 by linear_combination hy - hw)).resolve_right
    (sub_ne_zero.mpr (fun he => huv (congrArg f he)))
  subst b
  simp at hy
  subst a
  simp at hx
  exact h.elim (fun h => h rfl) (fun h => h.elim (fun h => h rfl) (fun h => h hx))


/-- A redundancy budget with normalized target d*A and excess b. -/
def Budget (q M A d b : ℕ) :=
  ∃ n, Book q M n (d*A) ∧ n ≤ d*A+b

variable {b d d' b' u s L : ℕ}
omit [NeZero q] in
theorem Budget.zero : Budget q M A 0 b := by
  refine ⟨0,⟨fun _ => 0,fun i j _ => ?_⟩,by omega⟩
  simp [leeDist]

omit [NeZero q] in
theorem Budget.mono (h : Budget q M A d b) (hl : b ≤ b') : Budget q M A d b' := by
  obtain ⟨n,hn,hc⟩ := h
  exact ⟨n,hn,by omega⟩

omit [NeZero q] in
theorem Budget.add (h : Budget q M A d b) (g : Budget q M A d' b') :
    Budget q M A (d+d') (b+b') := by
  obtain ⟨n,⟨p,hp⟩,hc⟩ := h
  obtain ⟨k,⟨v,hv⟩,hh⟩ := g
  refine ⟨n+k,⟨fun i => Fin.append (p i) (v i),fun i j hne => ?_⟩,by rw [Nat.add_mul];omega⟩
  rw [append_dist,Nat.add_mul,Nat.cast_add,Nat.cast_add,add_mul]
  exact add_le_add (hp i j hne) (hv i j hne)

omit [NeZero q] in
theorem arc_budget [CharP F 2] (hq : 2 ≤ q) (hc : Fintype.card F = L)
    (hL : L = 2^u) (hM : M ≤ L^3) (hI : InnerCode F q A c)
    (hA : A ≤ c*(L+1)) (hs : s ≤ u) : Budget q M A (L*(2^s-1)) (c*L) := by
  obtain ⟨K,hK,hk⟩ := denniston (hc.trans hL) hs
  rw [hc,show L*2^s-L = L*(2^s-1) by rw [Nat.mul_sub,Nat.mul_one]] at hK
  have h := outer hq (by rwa [hc] : M ≤ (Fintype.card F)^3) hI K
    (r := 2^s) (fun a b z hn => (hk a b z hn).elim (fun hz => hz.trans_le (Nat.zero_le _)) (fun hz => hz.le))
  rw [hK,Nat.add_sub_cancel] at h
  refine ⟨_,h,?_⟩
  have hh := Nat.mul_le_mul_left (2^s) hA
  have he : L*(2^s-1)+L = L*2^s := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ 2^s from Nat.one_le_pow _ _ (by omega))]
  rw [Nat.mul_sub,Nat.add_mul,Nat.add_mul]
  have hg : (L*(2^s-1))*c + 2^s*c+c*L = 2^s*(c*(L+1)) := by
    calc
      _ = (L*(2^s-1)+L)*c+2^s*c := by ring
      _ = _ := by rw [he];ring
  omega

omit [NeZero q] in
theorem parabola_budget (hq : 2 ≤ q) (hc : Fintype.card F = L)
    (hM : M ≤ L^3) (hI : InnerCode F q A c) (hd : d+2 ≤ L) :
    Budget q M A d (2*A) := by
  obtain ⟨K,hK,hk⟩ := parabola (F := F) (n := d+2) (by rwa [hc])
  have h := outer hq (by rwa [hc] : M ≤ (Fintype.card F)^3) hI K hk
  rw [hK,Nat.add_sub_cancel] at h
  exact ⟨_,h,by rw [← Nat.add_mul]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)⟩

omit [NeZero q] in
theorem dyadic [CharP F 2] (hq : 2 ≤ q) (hc : Fintype.card F = L)
    (hL : L = 2^u) (hu : 2 ≤ u) (hM : M ≤ L^3) (hI : InnerCode F q A c)
    (hA : A ≤ c*(L+1)) (hs : s ≤ u) (hd : d ≤ 2^s) :
    Budget q M A (L*d) ((2*s+1)*(c*L)) := by
  have one : Budget q M A L (c*L) := by
    simpa using arc_budget hq hc hL hM hI hA (show 1 ≤ u by omega)
  induction s generalizing d with
  | zero =>
    rw [pow_zero] at hd
    rcases (show d=0 ∨ d=1 by omega) with rfl|rfl
    · rw [mul_zero];exact Budget.zero
    · simpa using one
  | succ s ih =>
    rw [pow_succ] at hd
    have hsu : s ≤ u := by omega
    rw [show (2*(s+1)+1)*(c*L) = (2*s+1)*(c*L)+(c*L+c*L) by ring]
    by_cases hh : d ≤ 2^s
    · exact (ih hsu hh).mono (Nat.le_add_right _ _)
    have h := arc_budget hq hc hL hM hI hA hsu
    have v := (ih (d := d-2^s) hsu (by omega)).add (h.add one)
    rwa [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ 2^s from Nat.one_le_pow _ _ (by omega)),
      ← Nat.mul_add,Nat.sub_add_cancel (le_of_not_ge hh)] at v

omit [NeZero q] in
theorem block_budget [CharP F 2] (hq : 2 ≤ q) (hc : Fintype.card F = L)
    (hL : L = 2^u) (hu : 2 ≤ u) (hM : M ≤ L^3) (hI : InnerCode F q A c)
    (hA : A ≤ c*(L+1)) (hd : d ≤ L^2) :
    Budget q M A d ((2*u+1)*(c*L)+4*A) := by
  have hl : 4 ≤ L := by rw [hL];exact Nat.pow_le_pow_right (by omega : 0 < 2) hu
  have hr := Nat.mod_lt d (show 0 < L by omega)
  have hh : d/L ≤ 2^u := by
    rw [← hL,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul (by omega),Nat.succ_mul]
    rw [sq] at hd; omega
  have v := (dyadic hq hc hL hu hM hI hA (le_refl u) hh).add
    ((parabola_budget hq hc hM hI (show d%L/2+2 ≤ L by omega)).add
      (parabola_budget hq hc hM hI (show d%L-d%L/2+2 ≤ L by omega)))
  rwa [show d%L/2 + (d%L-d%L/2) = d%L by omega,Nat.div_add_mod,
    show 2*A+2*A = 4*A by omega] at v

end InfoTheory.PaperProofs.LeeWeightFCLC

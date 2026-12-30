module
public import Mathlib.Data.Fin.VecNotation
public import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Floor
public import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Cut
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

/-! Equal-weight final parity. Pair the six *initial parity* nodes
arbitrarily. Even the relaxed model that permits joint reads within
each parity pair cannot attain both target rates. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Equal
open Finset

/-- Two families of information sets suffice. The stored systematic
symbols are x,y,z,w,u,v. The other six nodes are paired arbitrarily. -/
structure Code (A : Type) where
  store : A → A → A → A → A → A → Fin 3 → A × A
  two : ∀ x y z w i, Function.Surjective (fun p : A × A => store x y z w p.1 p.2 i)
  four : ∀ u v (i j : Fin 3), i ≠ j → ∀ b c,
    ∃ x y z w, store x y z w u v i = b ∧ store x y z w u v j = c

structure Mode (A : Type) (q : ℕ) where
  s : Fin 6 → ℕ
  b : Fin 3 → ℕ
  sys : ∀ i, A → Word q (s i)
  read : ∀ i, A × A → Word q (b i)

variable {A : Type} {q a : ℕ} (P : Code A) (D : Mode A q)

def Mode.total := D.s 0+D.s 1+D.s 2+D.s 3+D.s 4+D.s 5+D.b 0+D.b 1+D.b 2

abbrev Mode.Labels := ∀ i, Word q (D.b i)
def par (x y z w u v : A) : D.Labels := fun i => D.read i (P.store x y z w u v i)

def Recovers {B : Type} (out : A → A → A → A → A → A → B) :=
  ∀ {x y z w u v x' y' z' w' u' v'},
    D.sys 0 x = D.sys 0 x' → D.sys 1 y = D.sys 1 y' →
    D.sys 2 z = D.sys 2 z' → D.sys 3 w = D.sys 3 w' →
    D.sys 4 u = D.sys 4 u' → D.sys 5 v = D.sys 5 v' →
    par P D x y z w u v = par P D x' y' z' w' u' v' →
    out x y z w u v = out x' y' z' w' u' v'

theorem labels :
    Fintype.card D.Labels = q^(D.b 0+D.b 1+D.b 2) := by
  rw [Fintype.card_pi]
  simp [Word,prod_pow_eq_pow_sum,Fin.sum_univ_succ,add_assoc]

variable [AddCommGroup A]

def large (x y z w u v : A) := (x+y+(z+w),u+v)
def small (x y z w u v : A) := (x+y,z+w,u+v)

section
variable [Fintype A] (hq : 1 < q) (hA : Fintype.card A = q^a)
include hq hA

theorem c0_large (H : Recovers P D large) :
    2*a ≤ D.s 0+D.s 4+(D.b 0+D.b 1+D.b 2) ∧
    2*a ≤ D.s 1+D.s 4+(D.b 0+D.b 1+D.b 2) ∧
    2*a ≤ D.s 2+D.s 5+(D.b 0+D.b 1+D.b 2) ∧
    2*a ≤ D.s 3+D.s 5+(D.b 0+D.b 1+D.b 2) := by
  have h0 : 2*a ≤ D.s 0+D.s 4+(D.b 0+D.b 1+D.b 2) := by
    let F (p : A × A) :=
      let ⟨x,y⟩ := p
      (D.sys 0 x, D.sys 4 y, par P D x 0 0 0 y 0)
    have hi : Function.Injective F := by
      rintro ⟨x,y⟩ ⟨x',y'⟩ he
      simp only [F,Prod.mk.injEq] at he
      obtain ⟨b0, b4,b⟩ := he
      simpa [large,small] using H b0 rfl rfl rfl b4 rfl b
    have hc := Fintype.card_le_of_injective F hi
    rw [Fintype.card_prod, Fintype.card_prod] at hc
    simp only [Fintype.card_prod,labels,hA,Word,Fintype.card_fun,Fintype.card_fin,← pow_add] at hc
    have := (Nat.pow_le_pow_iff_right hq).mp hc
    omega
  have h1 : 2*a ≤ D.s 1+D.s 4+(D.b 0+D.b 1+D.b 2) := by
    let F (p : A × A) :=
      let ⟨x,y⟩ := p
      (D.sys 1 x, D.sys 4 y, par P D 0 x 0 0 y 0)
    have hi : Function.Injective F := by
      rintro ⟨x,y⟩ ⟨x',y'⟩ he
      simp only [F,Prod.mk.injEq] at he
      obtain ⟨b1, b4,b⟩ := he
      simpa [large,small] using H rfl b1 rfl rfl b4 rfl b
    have hc := Fintype.card_le_of_injective F hi
    rw [Fintype.card_prod, Fintype.card_prod] at hc
    simp only [Fintype.card_prod,labels,hA,Word,Fintype.card_fun,Fintype.card_fin,← pow_add] at hc
    have := (Nat.pow_le_pow_iff_right hq).mp hc
    omega
  have h2 : 2*a ≤ D.s 2+D.s 5+(D.b 0+D.b 1+D.b 2) := by
    let F (p : A × A) :=
      let ⟨x,y⟩ := p
      (D.sys 2 x, D.sys 5 y, par P D 0 0 x 0 0 y)
    have hi : Function.Injective F := by
      rintro ⟨x,y⟩ ⟨x',y'⟩ he
      simp only [F,Prod.mk.injEq] at he
      obtain ⟨b2, b5,b⟩ := he
      simpa [large,small] using H rfl rfl b2 rfl rfl b5 b
    have hc := Fintype.card_le_of_injective F hi
    rw [Fintype.card_prod, Fintype.card_prod] at hc
    simp only [Fintype.card_prod,labels,hA,Word,Fintype.card_fun,Fintype.card_fin,← pow_add] at hc
    have := (Nat.pow_le_pow_iff_right hq).mp hc
    omega
  have h3 : 2*a ≤ D.s 3+D.s 5+(D.b 0+D.b 1+D.b 2) := by
    let F (p : A × A) :=
      let ⟨x,y⟩ := p
      (D.sys 3 x, D.sys 5 y, par P D 0 0 0 x 0 y)
    have hi : Function.Injective F := by
      rintro ⟨x,y⟩ ⟨x',y'⟩ he
      simp only [F,Prod.mk.injEq] at he
      obtain ⟨b3, b5,b⟩ := he
      simpa [large,small] using H rfl rfl rfl b3 rfl b5 b
    have hc := Fintype.card_le_of_injective F hi
    rw [Fintype.card_prod, Fintype.card_prod] at hc
    simp only [Fintype.card_prod,labels,hA,Word,Fintype.card_fun,Fintype.card_fin,← pow_add] at hc
    have := (Nat.pow_le_pow_iff_right hq).mp hc
    omega
  exact ⟨h0,h1,h2,h3⟩

theorem me (H : Recovers P D large) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (l : Fin 6) (hl : l = 4 ∨ l = 5) :
    a ≤ D.s 0+D.s 1+D.s 2+D.s 3+D.s l+D.b i := by
  let u (t : A) := if l = 4 then t else 0
  let v (t : A) := if l = 5 then t else 0
  choose x y z w h using fun t => P.four (u t) (v t) j k hjk (0,0) (0,0)
  let F (t : A) := (D.sys 0 (x t), D.sys 1 (y t), D.sys 2 (z t), D.sys 3 (w t),
    D.sys l t, par P D (x t) (y t) (z t) (w t) (u t) (v t) i)
  have hi : Function.Injective F := by
    intro a b he
    simp only [F,Prod.mk.injEq] at he
    obtain ⟨b0,b1,b2,b3,bl,bi⟩ := he
    have hp : par P D (x a) (y a) (z a) (w a) (u a) (v a) =
        par P D (x b) (y b) (z b) (w b) (u b) (v b) := by
      funext t
      rcases show t = i ∨ t = j ∨ t = k by omega with rfl|rfl|rfl
      · exact bi
      · simp [par,(h a).1,(h b).1]
      · simp [par,(h a).2,(h b).2]
    have bu : D.sys 4 (u a) = D.sys 4 (u b) := by
      rcases hl with rfl|rfl <;> simp [u,bl]
    have bv : D.sys 5 (v a) = D.sys 5 (v b) := by
      rcases hl with rfl|rfl <;> simp [v,bl]
    have ht := congrArg Prod.snd (H b0 b1 b2 b3 bu bv hp)
    rcases hl with rfl|rfl <;> simpa [large,u,v] using ht
  have hc := Fintype.card_le_of_injective F hi
  simp only [Fintype.card_prod,hA,Word,Fintype.card_fun,Fintype.card_fin,← pow_add] at hc
  have := (Nat.pow_le_pow_iff_right hq).mp hc
  omega

theorem c0_small (H : Recovers P D small) (ht : D.total = 3*a) :
    (∀ i, D.s i = 0) ∧ D.b 0+D.b 1+D.b 2 = 3*a := by
  have h0 : 3*a ≤ D.s 0+D.s 2+D.s 4+(D.b 0+D.b 1+D.b 2) := by
    let F (p : A × A × A) :=
      let ⟨x,y,z⟩ := p
      (D.sys 0 x, D.sys 2 y, D.sys 4 z, par P D x 0 y 0 z 0)
    have hi : Function.Injective F := by
      rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ he
      simp only [F,Prod.mk.injEq] at he
      obtain ⟨b0, b2, b4,b⟩ := he
      simpa [large,small] using H b0 rfl b2 rfl b4 rfl b
    have hc := Fintype.card_le_of_injective F hi
    rw [Fintype.card_prod, Fintype.card_prod] at hc
    simp only [Fintype.card_prod,labels,hA,Word,Fintype.card_fun,Fintype.card_fin,← pow_add] at hc
    have := (Nat.pow_le_pow_iff_right hq).mp hc
    omega
  have h1 : 3*a ≤ D.s 1+D.s 3+D.s 5+(D.b 0+D.b 1+D.b 2) := by
    let F (p : A × A × A) :=
      let ⟨x,y,z⟩ := p
      (D.sys 1 x, D.sys 3 y, D.sys 5 z, par P D 0 x 0 y 0 z)
    have hi : Function.Injective F := by
      rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ he
      simp only [F,Prod.mk.injEq] at he
      obtain ⟨b1, b3, b5,b⟩ := he
      simpa [large,small] using H rfl b1 rfl b3 rfl b5 b
    have hc := Fintype.card_le_of_injective F hi
    rw [Fintype.card_prod, Fintype.card_prod] at hc
    simp only [Fintype.card_prod,labels,hA,Word,Fintype.card_fun,Fintype.card_fin,← pow_add] at hc
    have := (Nat.pow_le_pow_iff_right hq).mp hc
    omega
  unfold Mode.total at ht
  exact ⟨fun i => by fin_cases i <;> simp <;> omega, by omega⟩

theorem target (H : Recovers P D large) (ht : 11*D.total = 25*a) :
    (∀ i : Fin 6, i.val < 4 → 11*D.s i = a) ∧ D.s 4 = 0 ∧ D.s 5 = 0 ∧
      ∀ i, 11*D.b i = 7*a := by
  obtain ⟨h0,h1,h2,h3⟩ := c0_large P D hq hA H
  have p0 := me P D hq hA H 0 1 2 (by decide) (by decide) (by decide) 4 (Or.inl rfl)
  have p1 := me P D hq hA H 1 2 0 (by decide) (by decide) (by decide) 4 (Or.inl rfl)
  have p2 := me P D hq hA H 2 0 1 (by decide) (by decide) (by decide) 5 (Or.inr rfl)
  unfold Mode.total at ht
  have hz : D.s 4+D.s 5 = 0 := by omega
  refine ⟨?_,by omega,by omega,?_⟩
  · intro i; fin_cases i <;> simp <;> omega
  intro i; fin_cases i <;> simp <;> omega
end

end InfoTheory.PaperProofs.MdsConvertibleCodes.Equal

/-! Equality in the counting cuts forces decoded labels to be
functions of the sums and visible systematic labels. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Equal

variable {A : Type} [AddCommGroup A] [Fintype A] {q a : ℕ} (P : Code A) (D : Mode A q)
  (hq : 1 < q) (hA : Fintype.card A = q^a)

omit [AddCommGroup A] [Fintype A] in
theorem null_label {i : Fin 6} (hi : D.s i = 0) (x y : A) : D.sys i x = D.sys i y := by
  funext j
  have h := j.isLt
  omega

include hq hA

theorem large_full (H : Recovers P D large) (ht : 11*D.total = 25*a) (x y z v : A) :
    Function.Surjective (fun t : A × A => (D.sys 3 t.1, par P D x y z t.1 t.2 v)) := by
  obtain ⟨hs,h4,h5,hb⟩ := target P D hq hA H ht
  apply Function.Bijective.surjective
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨w,u⟩ ⟨w',u'⟩ he
    obtain ⟨hw,hp⟩ := Prod.mk.inj he
    have hh := H rfl rfl rfl hw (null_label D h4 u u') rfl hp
    simpa [large] using hh
  · have h : a+a = D.s 3+(D.b 0+D.b 1+D.b 2) := by
      have := hs 3 (by decide)
      have := hb 0
      have := hb 1
      have := hb 2
      omega
    rw [Fintype.card_prod,Fintype.card_prod,labels,hA,← pow_add,h,pow_add]
    simp [Word]

theorem large_factor (H : Recovers P D large) (ht : 11*D.total = 25*a)
    {x y z w u v x' y' z' w' u' v' : A}
    (hc : x+y+(z+w) = x'+y'+(z'+w')) (he : u+v = u'+v')
    (h0 : D.sys 0 x = D.sys 0 x') (h1 : D.sys 1 y = D.sys 1 y')
    (h2 : D.sys 2 z = D.sys 2 z') (h3 : D.sys 3 w = D.sys 3 w') :
    par P D x y z w u v = par P D x' y' z' w' u' v' := by
  obtain ⟨_,h4,h5,_⟩ := target P D hq hA H ht
  obtain ⟨⟨b,c⟩,hh⟩ := large_full P D hq hA H ht x y z v
    (D.sys 3 w,par P D x' y' z' w' u' v')
  obtain ⟨hb,hp⟩ := Prod.mk.inj hh
  have ht' := (H h0 h1 h2 (hb.trans h3) (null_label D h4 c u') (null_label D h5 v v') hp).trans
    (show large x' y' z' w' u' v' = large x y z w u v from Prod.ext hc.symm he.symm)
  have e : b = w ∧ c = u := by simpa [large] using ht'
  rw [← e.1,← e.2]
  exact hp

theorem small_full (H : Recovers P D small) (ht : D.total = 3*a) :
    Function.Surjective (fun t : A × A × A => par P D t.1 0 t.2.1 0 t.2.2 0) := by
  obtain ⟨hs,hb⟩ := c0_small P D hq hA H ht
  apply Function.Bijective.surjective
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨x,z,u⟩ ⟨x',z',u'⟩ he
    simpa [small] using H (null_label D (hs 0) x x') rfl (null_label D (hs 2) z z') rfl
      (null_label D (hs 4) u u') rfl he
  · rw [labels,hb,Fintype.card_prod,Fintype.card_prod,hA,← pow_add,← pow_add]
    ring_nf

theorem small_factor (H : Recovers P D small) (ht : D.total = 3*a)
    {x y z w u v x' y' z' w' u' v' : A}
    (h : small x y z w u v = small x' y' z' w' u' v') :
    par P D x y z w u v = par P D x' y' z' w' u' v' := by
  obtain ⟨hs,_⟩ := c0_small P D hq hA H ht
  have ht' (x y z w u v : A) :
      par P D x y z w u v = par P D (x+y) 0 (z+w) 0 (u+v) 0 := by
    obtain ⟨⟨b,c,d⟩,he⟩ := small_full P D hq hA H ht (par P D x y z w u v)
    have hh := H (null_label D (hs 0) b x) (null_label D (hs 1) 0 y)
      (null_label D (hs 2) c z) (null_label D (hs 3) 0 w) (null_label D (hs 4) d u)
      (null_label D (hs 5) 0 v) he
    simp only [small,add_zero,Prod.mk.injEq] at hh
    rw [← hh.1,← hh.2.1,← hh.2.2]
    exact he.symm
  simp only [small,Prod.mk.injEq] at h
  rw [ht',ht' x' y' z' w' u' v',h.1,h.2.1,h.2.2]

end InfoTheory.PaperProofs.MdsConvertibleCodes.Equal

/-! A nonlinear initial encoder cannot attain both optima when
the final checks are equal-weight sums in the nested alignment. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Equal

variable {A : Type} [AddCommGroup A] [Fintype A] {q a : ℕ} (P : Code A)
  (D E : Mode A q) (hq : 1 < q) (hA : Fintype.card A = q^a)

def line (i : Fin 3) (s : A) := par P E 0 0 0 0 s 0 i

include hq hA

theorem small_onto (G : Recovers P E small) (ht : E.total = 3*a) (i : Fin 3) :
    Function.Surjective (line P E i) := by
  intro w
  let l := Function.update (par P E 0 0 0 0 0 0) i w
  obtain ⟨⟨x,z,u⟩,he⟩ := small_full P E hq hA G ht l
  obtain ⟨⟨s,t⟩,hs⟩ := P.two 0 0 0 0 i (P.store x 0 z 0 u 0 i)
  refine ⟨s+t,?_⟩
  have hf := small_factor P E hq hA G ht (show small 0 0 0 0 (s+t) 0 = small 0 0 0 0 s t by
    simp [small])
  unfold line
  rw [hf]
  change E.read i (P.store 0 0 0 0 s t i) = w
  change P.store 0 0 0 0 s t i = _ at hs
  rw [hs]
  exact (congrFun he i).trans (Function.update_self ..)

theorem small_inj (G : Recovers P E small) (ht : E.total = 3*a) (i : Fin 3) :
    Function.Injective (line P E i) := by
  have hb (j : Fin 3) : E.b j ≤ a := by
    have h := Fintype.card_le_of_surjective _ (small_onto P E hq hA G ht j)
    simp only [hA,Word,Fintype.card_fun,Fintype.card_fin] at h
    exact (Nat.pow_le_pow_iff_right hq).mp h
  have he : E.b i = a := by
    have := (c0_small P E hq hA G ht).2
    have := hb 0
    have := hb 1
    have := hb 2
    fin_cases i <;> simp <;> omega
  exact ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨small_onto P E hq hA G ht i,by simp [hA,Word,he]⟩).1

theorem factor (H : Recovers P D large) (hs : 11*D.total = 25*a)
    (G : Recovers P E small) (ht : E.total = 3*a)
    {x y z w u v x' y' z' w' u' v' : A}
    (h : small x y z w u v = small x' y' z' w' u' v') :
    par P D x y z w u v = par P D x' y' z' w' u' v' := by
  have h₀ := small_factor P E hq hA G ht h
  funext i
  obtain ⟨⟨s,t⟩,h₁⟩ := P.two 0 0 0 0 i (P.store x y z w u v i)
  obtain ⟨⟨s',t'⟩,h₂⟩ := P.two 0 0 0 0 i (P.store x' y' z' w' u' v' i)
  have he : s+t = s'+t' := by
    apply small_inj P E hq hA G ht i
    unfold line
    rw [small_factor P E hq hA G ht (show small 0 0 0 0 (s+t) 0 = small 0 0 0 0 s t by
          simp [small]),small_factor P E hq hA G ht (show small 0 0 0 0 (s'+t') 0 =
          small 0 0 0 0 s' t' by simp [small])]
    unfold par
    change P.store 0 0 0 0 s t i = _ at h₁
    change P.store 0 0 0 0 s' t' i = _ at h₂
    rw [h₁,h₂]
    exact congrFun h₀ i
  have hh := large_factor P D hq hA H hs
    (show (0:A)+0+(0+0) = 0+0+(0+0) from rfl) he rfl rfl rfl rfl
  unfold par
  change P.store 0 0 0 0 s t i = _ at h₁
  change P.store 0 0 0 0 s' t' i = _ at h₂
  rw [← h₁,← h₂]
  exact congrFun hh i

theorem impossible (ha : 0 < a) (H : Recovers P D large) (hs : 11*D.total = 25*a)
    (G : Recovers P E small) (ht : E.total = 3*a) : False := by
  let L := Word q (D.b 0) × Word q (D.b 1)
  have hu (i : Fin 3) : Function.Surjective (D.read i) := by
    intro w
    let l := Function.update (par P D 0 0 0 0 0 0) i w
    obtain ⟨⟨b,c⟩,he⟩ := large_full P D hq hA H hs 0 0 0 0 (D.sys 3 0,l)
    exact ⟨P.store 0 0 0 b c 0 i,(congrFun (Prod.mk.inj he).2 i).trans (Function.update_self ..)⟩
  let out (x y z w : A) : L := (par P D x y z w 0 0 0,par P D x y z w 0 0 1)
  have ho (l : L) : ∃ y w, out 0 y 0 w = l := by
    obtain ⟨b,hb⟩ := hu 0 l.1
    obtain ⟨c,hc⟩ := hu 1 l.2
    obtain ⟨x,y,z,w,hx,hz⟩ := P.four 0 0 0 1 (by decide) b c
    have hh := factor P D E hq hA H hs G ht
      (show small 0 (x+y) 0 (z+w) 0 0 = small x y z w 0 0 by simp [small])
    refine ⟨x+y,z+w,?_⟩
    unfold out
    rw [hh]
    simp [par,hx,hz,hb,hc]
  choose y w hw using ho
  let index (l : L) := (y l+w l,D.sys 1 (y l),D.sys 3 (w l))
  have hi : Function.Injective index := by
    intro l m he
    simp only [index,Prod.mk.injEq] at he
    obtain ⟨h₁,h₂,h₃⟩ := he
    have hh := large_factor P D hq hA H hs
      (show 0+y l+(0+w l) = 0+y m+(0+w m) by simpa using h₁)
      (show (0:A)+0 = 0+0 from rfl) rfl h₂ rfl h₃
    have eq : out 0 (y l) 0 (w l) = out 0 (y m) 0 (w m) := by unfold out; rw [hh]
    rwa [hw,hw] at eq
  have hc := Fintype.card_le_of_injective index hi
  simp only [L,Fintype.card_prod,hA,Word,Fintype.card_fun,Fintype.card_fin,← pow_add] at hc
  have hh := (Nat.pow_le_pow_iff_right hq).mp hc
  obtain ⟨h,_,_,b⟩ := target P D hq hA H hs
  have := h 1 (by decide)
  have := h 3 (by decide)
  have := b 0
  have := b 1
  omega

end InfoTheory.PaperProofs.MdsConvertibleCodes.Equal

/-! In a profile whose groups are all proper, equality in the basic
cut can force systematic positions in an initially arbitrary MDS encoder.
These positions are intrinsic, and an additional local parity cannot
occupy another node. This applies to both local tests in Theorem 7. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Layout
open Finset

variable {A N : Type} [DecidableEq N] {k : ℕ}

/-- Every set of at most k nodes takes every value. This is the MDS
condition in information-set form. -/
def MDS (enc : (Fin k → A) → N → A) :=
  ∀ (s : Finset N), s.card ≤ k → ∀ w : N → A, ∃ x, ∀ i ∈ s, enc x i = w i

theorem from_storage [Fintype N] {q a r : ℕ} (C : Storage N q a k r) : MDS C.enc := by
  intro s hs w
  obtain ⟨T,hT,_,ht⟩ := exists_subsuperset_card_eq (subset_univ s) hs
    (by rw [card_univ,C.size]; omega)
  let G : (Fin k → Word q a) → T → Word q a := fun x i => C.enc x i.val
  have hb : Function.Bijective G := by
    refine (Fintype.bijective_iff_injective_and_card G).mpr ⟨?_,by simp [ht]⟩
    exact fun x y h => C.mds T ht x y (fun i hi => congrFun h ⟨i,hi⟩)
  obtain ⟨x,hx⟩ := hb.2 (fun i => w i.val)
  exact ⟨x,fun i hi => congrFun hx ⟨i,hT hi⟩⟩

variable {enc : (Fin k → A) → N → A}

theorem unique_node [Nontrivial A] (H : MDS enc) (hk : 2 ≤ k)
    {u v : N} (h : ∀ x, enc x u = enc x v) : u = v := by
  by_contra huv
  obtain ⟨a,b,hab⟩ := exists_pair_ne A
  obtain ⟨x,hx⟩ := H {u,v} (by simpa [huv] using hk) (fun i => if i = u then a else b)
  exact hab (by simpa [Ne.symm huv] using
    ((hx u (by simp)).symm.trans ((h x).trans (hx v (by simp)))))

/-- A retained coordinate is a message symbol or depends injectively
on an external symbol when the local message is held fixed. The latter
alternative includes both a foreign symbol and the parity in a strict
subset of a systematic MDS stripe with one parity. -/
def ProperMatch (enc : (Fin k → A) → N → A) (v : N) :=
  (∃ j, ∀ x, enc x v = x j) ∨
    ∃ f : (Fin k → A) → A → A, (∀ x, Function.Injective (f x)) ∧
      ∀ x z, enc x v = f x z

theorem systematic [Nontrivial A] (H : MDS enc) (hk : 2 ≤ k)
    (ret : Fin k ↪ N) (hr : ∀ i, ProperMatch enc (ret i)) :
    ∃ e : Fin k ≃ Fin k, ∀ i x, enc x (ret (e i)) = x i := by
  have h (i) : ∃ j, ∀ x, enc x (ret i) = x j := by
    rcases hr i with a|⟨f,hf,hg⟩
    · exact a
    obtain ⟨a,b,hab⟩ := exists_pair_ne A
    exact False.elim (hab (hf (fun _ => a)
      ((hg _ a).symm.trans (hg _ b))))
  choose g hg using h
  have hi : Function.Injective g := by
    intro i j h
    exact ret.injective (unique_node H hk (fun x => by rw [hg,hg,h]))
  let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi)
  refine ⟨e.symm, fun i x => ?_⟩
  rw [hg]
  exact congrArg x (e.apply_symm_apply i)

/-- A symbol determined by fewer than k inputs cannot occur as an
extra stored symbol once all raw inputs occur. -/
theorem no_extra [Nontrivial A] (H : MDS enc)
    (sys : Fin k → N) (hs : ∀ i x, enc x (sys i) = x i)
    (S : Finset (Fin k)) (hS : S.card < k) (p : (Fin k → A) → A)
    (hp : ∀ x y, (∀ i ∈ S, x i = y i) → p x = p y)
    (hne : ∀ i, ∃ x, p x ≠ x i) (v : N) : ¬ ∀ x, enc x v = p x := by
  intro he
  have hv (i) : sys i ≠ v := by
    obtain ⟨x,hx⟩ := hne i
    intro e
    exact hx ((he x).symm.trans (e ▸ hs i x))
  let s := insert v (S.image sys)
  have hcard : s.card ≤ k :=
    (card_insert_le ..).trans (Nat.succ_le_of_lt (lt_of_le_of_lt card_image_le hS))
  obtain ⟨a,_,_⟩ := exists_pair_ne A
  obtain ⟨b,hb⟩ := exists_ne (p (fun _ => a))
  obtain ⟨x,hx⟩ := H s hcard (fun i => if i = v then b else a)
  have ha : ∀ i ∈ S, x i = a := by
    intro i hi
    rw [← hs i x]
    simpa [hv i] using hx (sys i) (mem_insert_of_mem (mem_image_of_mem sys hi))
  have hv' : enc x v = b := by simpa using hx v (mem_insert_self ..)
  exact hb (hv'.symm.trans ((he x).trans (hp x (fun _ => a) ha)))

theorem no_parity [Nontrivial A] (H : MDS enc)
    (sys : Fin k → N) (hs : ∀ i x, enc x (sys i) = x i)
    (S : Finset (Fin k)) (hS : S.card < k) (h2 : 2 ≤ S.card) (p : (Fin k → A) → A)
    (hp : ∀ x y, (∀ i ∈ S, x i = y i) → p x = p y)
    (hin : ∀ j ∈ S, ∀ x, Function.Injective (fun a => p (Function.update x j a)))
    (v : N) : ¬ ∀ x, enc x v = p x := by
  refine no_extra H sys hs S hS p hp (fun i => ?_) v
  by_contra! h
  obtain ⟨j,hj,hji⟩ := exists_mem_ne (show 1 < S.card from h2) i
  obtain ⟨a,b,hab⟩ := exists_pair_ne A
  apply hab
  exact hin j hj (fun _ => a) (by simp [h,Ne.symm hji])

theorem pairs_match [Fintype N] {q a : ℕ} {u : Fin 3 → ℕ}
    (R : Row N q a 6 6 1 (fun _ => 2) u) (he : (∑ i, R.rate i) = 3) :
    u = fun _ => 2 := by
  apply R.full_at_charge (by intro i; right; decide)
  rw [he]; norm_num [charge]

abbrev Pair := Fin 3 × Bool

variable {C : (Fin 6 → A) → N → A} (H : MDS C)
    (sys : Fin 6 ↪ N) (hs : ∀ i x, C x (sys i) = x i)
    (b : Pair ↪ N) (hd : ∀ i j, sys i ≠ b j)

include H hs hd in
theorem complete (S : Finset (Fin 6)) (T : Finset Pair)
    (hc : S.card + T.card ≤ 6) (m : Fin 6 → A) (p : Pair → A) :
    ∃ x, (∀ i ∈ S, x i = m i) ∧ ∀ j ∈ T, C x (b j) = p j := by
  have hc' : (S.map sys ∪ T.map b).card ≤ 6 := by
    apply (card_union_le ..).trans
    simpa using hc
  let w := Function.extend sys m (Function.extend b p (fun _ => m 0))
  obtain ⟨x,hx⟩ := H _ hc' w
  refine ⟨x,fun i hi => ?_,fun j hj => ?_⟩
  · rw [← hs i x,hx _ (mem_union_left _ (mem_map.mpr ⟨i,hi,rfl⟩))]
    exact sys.injective.extend_apply _ _ _
  · rw [hx _ (mem_union_right _ (mem_map.mpr ⟨j,hj,rfl⟩))]
    unfold w
    rw [Function.extend_apply' _ _ _ (not_exists.mpr fun i => hd i j),
      b.injective.extend_apply]

/-- Convert an arbitrary MDS encoder to the two information-set
properties used by the nested-profile counting argument. -/
def paired (H : MDS C) (sys : Fin 6 ↪ N) (hs : ∀ i x, C x (sys i) = x i)
    (b : Pair ↪ N) (hd : ∀ i j, sys i ≠ b j) : Equal.Code A where
  store x y z w u v i :=
    (C ![x,y,z,w,u,v] (b (i,false)), C ![x,y,z,w,u,v] (b (i,true)))
  two x y z w i := by
    rintro ⟨a,d⟩
    obtain ⟨m,hm,hn⟩ := complete H sys hs b hd {0,1,2,3} ({i} ×ˢ univ)
      (by simp) ![x,y,z,w,x,x] (fun t => if t.2 then d else a)
    have h0 : m 0 = x := hm 0 (by simp)
    have h1 : m 1 = y := hm 1 (by simp)
    have h2 : m 2 = z := hm 2 (by simp)
    have h3 : m 3 = w := hm 3 (by simp)
    have h : ![x,y,z,w,m 4,m 5] = m := by
      funext j
      fin_cases j
      · exact h0.symm
      · exact h1.symm
      · exact h2.symm
      · exact h3.symm
      · rfl
      · rfl
    refine ⟨(m 4,m 5),?_⟩
    change (C ![x,y,z,w,m 4,m 5] _, C ![x,y,z,w,m 4,m 5] _) = _
    rw [h,hn (i,false) (by simp),hn (i,true) (by simp)]
    rfl
  four u v i j hij a d := by
    obtain ⟨m,hm,hn⟩ := complete H sys hs b hd {4,5} ({i,j} ×ˢ univ)
      (by simp [hij]) ![u,u,u,u,u,v]
      (fun t => if t.1 = i then (if t.2 then a.2 else a.1) else
        (if t.2 then d.2 else d.1))
    have h4 : m 4 = u := hm 4 (by simp)
    have h5 : m 5 = v := hm 5 (by simp)
    have h : ![m 0,m 1,m 2,m 3,u,v] = m := by
      funext l
      fin_cases l
      · rfl
      · rfl
      · rfl
      · rfl
      · exact h4.symm
      · exact h5.symm
    refine ⟨m 0,m 1,m 2,m 3,?_⟩
    simp only [h,hn (i,false) (by simp),hn (i,true) (by simp),
      hn (j,false) (by simp),hn (j,true) (by simp)]
    simp [Ne.symm hij]

open Equal

variable {q a : ℕ}

/-- Labels of the physical nodes, before learning their systematic order.
The last six nodes are paired, even allowing joint decoding within a pair. -/
def reads (C : (Fin 6 → A) → N → A) (ret : Fin 6 ↪ N) (b : Pair ↪ N)
    (D : Mode A q) {B : Type} (out : A → A → A → A → A → A → B) :=
  ∀ x y, (∀ i, D.sys i (C x (ret i)) = D.sys i (C y (ret i))) →
    (∀ i, D.read i (C x (b (i,false)),C x (b (i,true))) =
      D.read i (C y (b (i,false)),C y (b (i,true)))) →
      out (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = out (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)

def reorder (e : Equiv.Perm (Fin 6)) (D : Mode A q) : Mode A q where
  s i := D.s (e i)
  b := D.b
  sys i := D.sys (e i)
  read := D.read

theorem total (e : Equiv.Perm (Fin 6)) (D : Mode A q) : (reorder e D).total = D.total := by
  have h := Equiv.sum_comp e D.s
  simp only [Fin.sum_univ_succ] at h
  simp only [Mode.total,reorder]
  change D.s (e 0)+D.s (e 1)+D.s (e 2)+D.s (e 3)+D.s (e 4)+D.s (e 5)+_+_+_ = _
  have h' : D.s (e 0)+(D.s (e 1)+(D.s (e 2)+(D.s (e 3)+(D.s (e 4)+(D.s (e 5)+0))))) =
      D.s 0+(D.s 1+(D.s 2+(D.s 3+(D.s 4+(D.s 5+0))))) := h
  omega

include H hd in
theorem recover (e : Equiv.Perm (Fin 6)) (he : ∀ i x, C x (sys (e i)) = x i)
    (D : Mode A q) {B : Type} {out : A → A → A → A → A → A → B}
    (hr : reads C sys b D out) :
    Recovers (paired H (e.toEmbedding.trans sys) he b (fun i => hd (e i)))
      (reorder e D) out := by
  intro x y z w u v x' y' z' w' u' v' h0 h1 h2 h3 h4 h5 h
  apply hr ![x,y,z,w,u,v] ![x',y',z',w',u',v']
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [he,he]
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  · exact fun i => congrFun h i

include H hd in
theorem impossible [AddCommGroup A] [Nontrivial A] [Fintype A]
    (hq : 1 < q) (ha : 0 < a) (hA : Fintype.card A = q^a)
    (hr : ∀ i, ProperMatch C (sys i))
    (D E : Mode A q) (h : reads C sys b D large) (h' : reads C sys b E small)
    (hs' : 11*D.total = 25*a) (ht : E.total = 3*a) : False := by
  obtain ⟨e,he⟩ := systematic H (by decide) sys hr
  exact Equal.impossible _ _ _ hq hA ha (recover H sys b hd e he D h)
    (by rw [total]; exact hs') (recover H sys b hd e he E h') (by rw [total]; exact ht)

end InfoTheory.PaperProofs.MdsConvertibleCodes.Layout

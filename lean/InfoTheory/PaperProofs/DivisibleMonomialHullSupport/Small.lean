module

public import InfoTheory.PaperProofs.DivisibleMonomialHullSupport.Incidence
public import InfoTheory.PaperProofs.DivisibleMonomialHullSupport.Simplex
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace InfoTheory.PaperProofs.DivisibleMonomialHull
open Finset Module
noncomputable section
open scoped Classical
variable {F I J : Type*} [Field F] [Fintype I] [Fintype J]
  {C : Submodule F (I → F)} (D : Classes C J)

def Classes.column (D : Classes C J) (j : J) : Dual F C :=
  (D.coeff (D.onto j).choose : F)⁻¹ • coord C (D.onto j).choose

omit [Fintype I] [Fintype J] in
theorem Classes.column_apply (j : J) (x : C) : D.column j x = D.rep j x := by
  change (D.coeff (D.onto j).choose : F)⁻¹ * x.val (D.onto j).choose = _
  rw [D.eval x,(D.onto j).choose_spec,inv_mul_cancel_left₀ (Units.ne_zero _)]

omit [Fintype I] [Fintype J] in
theorem Classes.column_injective : Function.Injective (fun x : C => fun j => D.column j x) := by
  intro x y h
  ext i
  rw [D.eval x,D.eval y,← D.column_apply,← D.column_apply]
  exact congrArg ((D.coeff i : F)* ·) (congrFun h (D.π i))

omit [Fintype J] in
theorem Classes.mult_pos (j : J) : 0 < D.mult j :=
  Fintype.card_pos_iff.mpr ⟨⟨(D.onto j).choose,(D.onto j).choose_spec⟩⟩

theorem Classes.total : Fintype.card I = ∑ j, D.mult j := by
  simpa [Classes.mult] using (Fintype.sum_fiberwise D.π (fun _ => (1:ℕ))).symm

variable [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
theorem Classes.bound (hs : Separated D) : Fintype.card J ≤ Fintype.card F ^ finrank F C := by
  let b := Module.finBasis F C
  let f (j : J) (i : Fin (finrank F C)) := D.column j (b i)
  have hf : Function.Injective f := by
    intro i j hij
    have he : D.column i = D.column j := b.ext fun k => congrFun hij k
    by_contra hn
    obtain ⟨x,hx,hy⟩ := hs i j hn
    rw [← D.column_apply,he,D.column_apply] at hx
    exact hy hx
  simpa only [Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective _ hf

omit [Fintype J] in
theorem Classes.five_mult (hq : Fintype.card F = 5) (hc : Effective C)
    (hh : hMax 1 C = 0) (j : J) : D.mult j ≤ 3 := by
  obtain ⟨i,rfl⟩ := D.onto j
  let g (k : {k // D.π k = D.π i}) : {k // Proportional C k i} :=
    ⟨k.val,D.coeff k / D.coeff i,by
      intro x hx
      change (⟨x,hx⟩ : C).val _ = _ * (⟨x,hx⟩ : C).val i
      rw [D.eval,D.eval,k.property,Units.val_div_eq_div_val,← mul_assoc,
        div_mul_cancel₀ _ (D.coeff i).ne_zero]⟩
  exact (Fintype.card_le_of_injective g (fun _ _ h => Subtype.ext
    (congrArg (fun x : {k // Proportional C k i} => x.val) h))).trans (multiplicity_le_three hq hc hh i)

abbrev cut (c : C) := restrictCode C (fun i => c.val i = 0)
abbrev sectionSet (c : C) := {j // D.rep j c = 0}

omit [Fintype F] [DecidableEq F] [Fintype J] in
theorem mult_equiv {I₁ J₁ : Type*} [Fintype I₁] {C₁ : Submodule F (I₁ → F)}
    (E : Classes C₁ J₁) (D : Classes C J) (i : J₁) (j : J)
    (e : {a // E.π a = i} ≃ {b // D.π b = j}) : E.mult i = D.mult j := by
  unfold Classes.mult
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
  exact Nat.card_congr e

omit [Fintype J] [Fintype F] in
theorem sectionClasses (hs : Separated D) (c : C) :
    ∃ E : Classes (cut c).range (sectionSet D c), Separated E ∧
       (∀ j, E.mult j = D.mult j.val) ∧
       ∀ x j, E.rep j ((cut c).rangeRestrict x) = D.rep j.val x := by
  let Z := {i // c.val i = 0}
  let π (i : Z) : sectionSet D c := ⟨D.π i,by
    have h := i.property
    rw [D.eval] at h
    exact (mul_eq_zero.mp h).resolve_left (Units.ne_zero _)⟩
  have hπ : Function.Surjective π := by
    rintro ⟨j,hj⟩
    obtain ⟨i,rfl⟩ := D.onto j
    exact ⟨⟨i,by rw [D.eval,hj,mul_zero]⟩,rfl⟩
  let r (j) := (hπ j).choose
  have hr (j) : D.π (r j) = j.val := congrArg Subtype.val (hπ j).choose_spec
  let rep (j) (x : (cut c).range) := (D.coeff (r j) : F)⁻¹ * x.val (r j)
  have he (x : C) (j) : rep j ((cut c).rangeRestrict x) = D.rep j.val x := by
    change (D.coeff (r j) : F)⁻¹ * x.val (r j) = _
    rw [D.eval,hr,inv_mul_cancel_left₀ (Units.ne_zero _)]
  have hval (z : (cut c).range) (i : Z) : z.val i = (D.coeff i:F)*rep (π i) z := by
    obtain ⟨x,rfl⟩ := LinearMap.surjective_rangeRestrict (cut c) z
    change x.val i.val = (D.coeff i : F) * rep (π i) ((cut c).rangeRestrict x)
    rw [he]; exact D.eval x _
  have heff (j : sectionSet D c) : ∃ x, rep j x ≠ 0 := by
    obtain ⟨x,hx⟩ := D.effective j.val
    exact ⟨(cut c).rangeRestrict x,by rwa [he]⟩
  let E₀ : Classes (cut c).range (sectionSet D c) := ⟨π,rep,fun i => D.coeff i,hval,heff,hπ⟩
  refine ⟨E₀,?_,?_,he⟩
  · intro i j hij
    obtain ⟨x,hx,hx'⟩ := hs i.val j.val (fun h => hij (Subtype.ext h))
    exact ⟨(cut c).rangeRestrict x,(he x i).trans hx,fun hn => hx' ((he x j).symm.trans hn)⟩
  intro j
  let E : {i : Z // π i = j} ≃ {i // D.π i = j.val} := {
    toFun := fun i => ⟨i.val.val,congrArg (fun j : sectionSet D c => j.val) i.property⟩
    invFun := fun i => ⟨⟨i.val,by rw [D.eval,i.property,j.property,mul_zero]⟩,Subtype.ext i.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact mult_equiv E₀ D j j.val E

omit [Fintype J] in
theorem cut_info {p : ℕ} [CharP F p] (hc : Effective C)
    (hd : DivisibleBy C (delta p 0)) (hq : 3 < Fintype.card F) (c : C) (hn : c ≠ 0) :
    let W := (cut c).range
    Effective W ∧ 1 ≤ finrank F C - finrank F W ∧
      finrank F C - finrank F W + hMax 1 W ≤ hMax 1 C := by
  intro W
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have H := disjointSupport hd (by simp; omega) (fun _ : Unit => c.val) (fun _ => c.property)
    (fun _ h => hn (Subtype.ext h)) (fun _ _ _ _ _ => Subsingleton.elim _ _)
  have hZ : outside (fun _ : Unit => c.val) = fun i => c.val i = 0 := by
    ext; simp [outside]
  dsimp only at H
  rw [hZ,Fintype.card_unit] at H
  have hi : (fun a => Classical.propDecidable (c.val a = 0)) =
      (fun a => (inferInstance : Decidable (c.val a = 0))) := Subsingleton.elim _ _
  rw [hi,pow_zero] at H
  refine ⟨?_,H⟩
  intro i
  obtain ⟨x,hx,hi⟩ := hc i.val
  exact ⟨_,⟨⟨x,hx⟩,rfl⟩,hi⟩

omit [Fintype I] [Fintype F] in
theorem section_count (c : C) :
    Fintype.card (sectionSet D c) = ∑ j, if D.rep j c = 0 then (1:ℕ) else 0 := by
  unfold sectionSet
  rw [Fintype.card_subtype,← sum_filter]; simp

theorem class_moment :
    ∑ c : C, Fintype.card (sectionSet D c) =
      Fintype.card J * Fintype.card F ^ (finrank F C-1) := by
  simp_rw [section_count,← D.column_apply]
  rw [sum_comm]
  have hn (j) : D.column j ≠ 0 := by
    obtain ⟨x,hx⟩ := D.effective j
    rw [← D.column_apply] at hx
    exact fun h => hx (by rw [h]; rfl)
  simp_rw [functional_count _ (hn _)]
  simp

end
end InfoTheory.PaperProofs.DivisibleMonomialHull

namespace InfoTheory.PaperProofs.DivisibleMonomialHull
open Finset Module
noncomputable section
open scoped Classical
universe u

def fivePattern (k n s : ℕ) :=
  (k = 2 ∧ ((n = 2 ∧ s = 2) ∨ (n = 3 ∧ s = 3) ∨ (n = 4 ∧ s = 2) ∨ (n = 6 ∧ s = 2))) ∨
  (k = 3 ∧ (((n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9) ∧ s = 3) ∨ ((n = 4 ∨ n = 6) ∧ s = 4)))

/-- Finite PG(1,5) and PG(2,5) table projections, checked by exact enumeration. -/
def FiveTable (F : Type u) [Field F] [Fintype F] [DecidableEq F] :=
  ∀ {I : Type} {J : Type u} [Fintype I] [Fintype J] (C : Submodule F (I → F))
    (D : Classes C J), Effective C → Separated D → (finrank F C = 2 ∨ finrank F C = 3) →
      Fintype.card J ≤ 125 → Fintype.card I ≤ 375 → (∀ j, D.mult j ≤ 3) →
      hMax 1 C = 0 → fivePattern (finrank F C) (Fintype.card I) (Fintype.card J)

def price (k : ℕ) : ℕ := if k = 3 then 0 else 1
def price' (k : ℕ) : ℕ := if k = 3 then 1 else 5
def cost (k n : ℕ) : ℕ :=
  if k = 3 then (if n%5 = 3 then 3 else 2)
  else if n%5 = 0 then 20 else if n%5 = 1 then 26 else if n%5 = 2 then 22
  else if n%5 = 3 then 18 else 24

theorem five_affine {k n m s : ℕ} (h : fivePattern (k-1) m s) (hn : n%5 = m%5) :
    price k * m + price' k * s = cost k n := by
  unfold fivePattern at h
  unfold price price' cost
  by_cases h3 : k = 3 <;> simp [h3] <;> split_ifs <;> omega

variable {F : Type u} {I : Type} {J : Type u} [Field F] [Fintype I] [Fintype J]
  [Fintype F] [DecidableEq F] {C : Submodule F (I → F)}

omit [Fintype I] [Fintype J] [Fintype F] [DecidableEq F] in
theorem rep_zero (D : Classes C J) (j : J) : D.rep j 0 = 0 := by
  rw [← D.column_apply,map_zero]

theorem five_contradiction [CharP F 5] (hq : Fintype.card F = 5) (h : FiveTable F)
    (hc : Effective C) (hd : DivisibleBy C 5) {k : ℕ} (hk : k = 3 ∨ k = 4)
    (hr : finrank F C = k) (hh : hMax 1 C ≤ 1) : False := by
  obtain ⟨J,_,D,hs⟩ := partition hc
  let n := Fintype.card I
  let u := price k*n + price' k*Fintype.card J
  let f (c : C) := price k*zeros c.val + price' k*Fintype.card (sectionSet D c)
  have f0 : f 0 = u := by
    simp [f,u,n,section_count,rep_zero,zeros]
  have hf (c : C) (hn : c ≠ 0) : f c = cost k n := by
    obtain ⟨hw,hw',hh'⟩ := cut_info (p := 5) hc hd (by omega) c hn
    obtain ⟨E,he,_,_⟩ := sectionClasses D hs c
    have hg : finrank F (cut c).range = k-1 := by omega
    have hi : hMax 1 (cut c).range = 0 := by omega
    have hj := E.bound he
    rw [hq,hg] at hj
    have hj' : Fintype.card (sectionSet D c) ≤ 125 := by
      rcases hk with rfl|rfl <;> norm_num at hj <;> omega
    have hb := E.five_mult hq hw hi
    have hm : Fintype.card {i // c.val i = 0} ≤ 375 := by
      rw [E.total]
      apply le_trans (sum_le_sum (s := univ) (fun j _ => hb j))
      rw [sum_const,card_univ,smul_eq_mul]; omega
    have hp := h _ E hw he (by omega) hj' hm hb hi
    rw [hg] at hp
    have hz : zeros c.val = Fintype.card {i // c.val i = 0} := by
      unfold zeros
      rw [Fintype.card_subtype,← sum_filter]; simp
    rw [← hz] at hp
    apply five_affine hp
    unfold n
    rw [← zeros_weight c.val,Nat.add_mod,Nat.mod_eq_zero_of_dvd (hd _ c.property)]
    simp
  have hsum : (∑ c, f c) + cost k n = u + Fintype.card C * cost k n := by
    have h1 (c : C) : f c + (if c = 0 then cost k n else 0) =
        (if c = 0 then u else 0) + cost k n := by
      by_cases he : c = 0
      · rw [he,f0]; simp
      simp [he,hf c he]
    have hh1 := sum_congr (s₁ := univ) rfl fun i _ => h1 i
    simpa only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,
      smul_eq_mul] using hh1
  have H : (∑ c, f c) = u * 5^(k-1) := by
    unfold f u n
    rw [sum_add_distrib,← mul_sum,← mul_sum,first_moment hc,class_moment,hq,hr]
    ring
  rw [H,Module.card_eq_pow_finrank (K := F) (V := C),hq,hr] at hsum
  rcases hk with rfl|rfl <;> norm_num [cost] at hsum <;> split_ifs at hsum <;> omega

theorem five_small [CharP F 5] (hq : Fintype.card F = 5) (h : FiveTable F)
    {k : ℕ} (hk : k = 3 ∨ k = 4) : muStar F 5 0 k = 2 := by
  have hu := small_upper (p := 5) hq (simplex_bad (.inr ⟨hq,inferInstance⟩)) k
  refine le_antisymm (by omega) (muStar_ge ?_)
  intro n C hc hd hr
  rw [pow_zero]
  by_contra! hh
  exact five_contradiction hq h hc hd hk hr (by omega)

end
end InfoTheory.PaperProofs.DivisibleMonomialHull

namespace InfoTheory.PaperProofs.DivisibleMonomialHull
open Finset Module
noncomputable section
open scoped Classical
universe u

/-- The local finite certificate only sees projective columns and a binary multiplicity flag.
The maximal radical condition quantifies over the possible compressed weights. -/
def FourTable (F : Type u) [Field F] :=
  ∀ {V J : Type u} [AddCommGroup V] [Module F V] [Fintype V] [Fintype J]
    (A : J → Dual F V) (S : Finset J), finrank F V = 4 → Fintype.card V = 256 →
    Fintype.card J ≤ 256 → Function.Injective (fun x => fun j => A j x) →
    (∀ i j, i ≠ j → ∃ x, A i x = 0 ∧ A j x ≠ 0) →
    (∀ j, ∃ x, A j x ≠ 0) →
    (∀ w : J → F, (∀ j ∈ S, w j ≠ 0) → ∀ L : Submodule F V,
      (∀ x ∈ L, ∀ y, ∑ j, w j * A j x * A j y = 0) → finrank F L ≤ 1) →
    3 ≤ S.card ∧ Fintype.card J ≤ 7 ∧
      ∀ g : J → F, ∃ x, ∀ j ∉ S, A j x = g j

variable {F : Type u} {I : Type} {J : Type u} [Field F] [Fintype I] [Fintype J]
  [Fintype F] [DecidableEq F] {C : Submodule F (I → F)} (D : Classes C J)

def singles : Finset J := univ.filter fun j => D.mult j = 1
def repeated : Finset J := univ.filter fun j => D.mult j ≠ 1
def crossings (T : Finset J) (c : C) := T.filter (fun j => D.rep j c = 0)

omit [Fintype F] [DecidableEq F] in
theorem mem_singles (j) : j ∈ singles D ↔ D.mult j = 1 := by simp [singles]

omit [Fintype F] [DecidableEq F] in
theorem mem_repeated (j) : j ∈ repeated D ↔ D.mult j ≠ 1 := by simp [repeated]

theorem low_gram [CharP F 2] (hq : Fintype.card F = 4) (hh : hMax 1 C ≤ 1)
    (w : J → F) (hw : ∀ j ∈ singles D, w j ≠ 0) (L : Submodule F C)
    (hl : ∀ x ∈ L, ∀ y, ∑ j, w j * D.column j x * D.column j y = 0) :
    finrank F L ≤ 1 := by
  have hp : Powers 1 (⊤ : Subfield F) := fun z _ hz => (charTwoPower hq.ge).root z hz rfl
  have hw' (j) : InW 1 (D.mult j) (w j) := by
    by_cases hj : D.mult j = 1
    · obtain ⟨v,hv⟩ := hp (w j) (by trivial) (hw j ((mem_singles D j).mpr hj))
      rw [hj]
      exact ⟨fun _ => v,by simp [hv]⟩
    have hm := D.mult_pos j
    exact cover_two hp (by simp [hq]) (by omega) _ (by trivial)
  choose u hu using fun j => InW.index (I := {i // D.π i = j}) (hw' j)
  let v : I → Fˣ := fun i => u (D.π i) ⟨i,rfl⟩ / D.coeff i
  have hle : L ≤ scaledHull 1 C v := by
    intro x hx y hy
    unfold form
    rw [← Fintype.sum_fiberwise D.π]
    refine Eq.trans (sum_congr rfl fun j _ => ?_) (hl x hx ⟨y,hy⟩)
    rw [← hu j,sum_mul,sum_mul,D.column_apply,D.column_apply]
    apply sum_congr rfl
    rintro ⟨i,hi⟩ _
    subst j
    change (v i : F)^(1+1) * x.val i * y i^1 = _
    have hy' : y i = (D.coeff i : F) * D.rep (D.π i) ⟨y,hy⟩ := D.eval ⟨y,hy⟩ i
    rw [D.eval x,hy']
    simp only [v,Units.val_div_eq_div_val,div_pow,pow_one]
    field_simp
  exact (Submodule.finrank_mono hle).trans ((hull_le_max _ _ _).trans hh)

theorem four_local [CharP F 2] (hq : Fintype.card F = 4) (ht : FourTable F)
    (hs : Separated D) (he : Effective C)
    (hr : finrank F C = 3 ∨ finrank F C = 4)
    (hh : 5 - finrank F C + hMax 1 C ≤ 2) :
    3 ≤ (singles D).card ∧ Fintype.card J ≤ 7 ∧
      ∀ g : J → F, ∃ x, ∀ j ∈ repeated D, D.rep j x = g j := by
  rcases hr with h3|h4
  · have hn : Fintype.card I ≤ 3 := by
      by_contra! h
      have := charTwo_singularity hq.ge he (by omega)
      omega
    have hl : 3 ≤ Fintype.card J := by
      have H := Fintype.card_le_of_injective _ D.column_injective
      rw [Module.card_eq_pow_finrank (K := F) (V := C),Fintype.card_fun,h3,hq] at H
      by_contra! h
      exact (Nat.pow_lt_pow_right (by decide : 1 < 4) h).not_ge H
    have hu := Fintype.card_le_of_surjective _ D.onto
    have h0 : repeated D = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hm := (mem_repeated D i).mp hi
      have hm' := D.mult_pos i
      have hle : ∑ j, ((1:ℕ) + if i = j then 1 else 0) ≤ Fintype.card I := by
        rw [D.total]
        apply sum_le_sum
        intro j _
        by_cases h : i = j
        · subst j; simp; omega
        simp [h]; exact D.mult_pos j
      simp [sum_add_distrib] at hle
      omega
    have hs' : singles D = univ := by
      ext j; simp only [mem_singles,mem_univ,iff_true]
      by_contra h
      have hh := (mem_repeated D j).mpr h
      simp [h0] at hh
    exact ⟨by rwa [hs',card_univ],by omega,fun _ => ⟨0,by simp [h0]⟩⟩
  have hbound := D.bound hs
  rw [h4,hq] at hbound
  have hcard : Fintype.card C = 256 := by
    rw [Module.card_eq_pow_finrank (K := F) (V := C),h4,hq]
    rfl
  obtain ⟨h1,h2,h3⟩ := ht D.column (singles D) h4 hcard hbound D.column_injective
    (by simpa only [D.column_apply,Separated] using hs)
    (by simpa only [D.column_apply] using D.effective)
    (low_gram D hq (by omega))
  refine ⟨h1,h2,fun g => ?_⟩
  obtain ⟨x,hx⟩ := h3 g
  exact ⟨x,by simpa only [D.column_apply,mem_repeated,mem_singles] using hx⟩

omit [Fintype F] in
theorem split_section (c : C) :
    crossings D (singles D) c ∪ crossings D (repeated D) c =
      univ.filter (fun j => D.rep j c = 0) ∧
    Disjoint (crossings D (singles D) c) (crossings D (repeated D) c) := by
  constructor
  · ext j; simp [crossings,mem_singles,mem_repeated]; tauto
  exact Finset.disjoint_left.mpr fun j hj hj' =>
    (mem_repeated D j).mp (mem_filter.mp hj').1 ((mem_singles D j).mp (mem_filter.mp hj).1)

theorem four_section [CharP F 2] (hq : Fintype.card F = 4) (ht : FourTable F)
    (hs : Separated D) (he : Effective C)
    (hr : finrank F C = 5) (hd : DivisibleBy C 4) (hh : hMax 1 C ≤ 2)
    (c : C) (hn : c ≠ 0) :
    let x := (crossings D (singles D) c).card
    let R := crossings D (repeated D) c
    3 ≤ x ∧ x + R.card ≤ 7 ∧ (x + ∑ j ∈ R, D.mult j)%4 = Fintype.card I%4 ∧
      ∀ g : J → F, ∃ y, ∀ j ∈ R, D.rep j y = g j := by
  intro x R
  obtain ⟨E,hE,hm,heq⟩ := sectionClasses D hs c
  obtain ⟨hw,hw',hh'⟩ := cut_info (p := 2) he hd (by omega) c hn
  obtain ⟨h1,h2,h3⟩ := four_local E hq ht hE hw (by omega) (by omega)
  have hcard : x = (singles E).card := by
    have hEq : crossings D (singles D) c =
        (singles E).image (fun j : sectionSet D c => j.val) := by
      ext j
      rw [mem_image]
      constructor
      · intro hj
        obtain ⟨h,hj'⟩ := mem_filter.mp hj
        exact ⟨⟨j,hj'⟩,by rw [mem_singles,hm]; exact (mem_singles D j).mp h,rfl⟩
      rintro ⟨i,hi,rfl⟩
      rw [mem_singles,hm] at hi
      exact mem_filter.mpr ⟨(mem_singles D _).mpr hi,i.property⟩
    exact (congrArg card hEq).trans (card_image_of_injective _ Subtype.val_injective)
  obtain ⟨hsplit,hdis⟩ := split_section D c
  refine ⟨hcard.symm ▸ h1,?_,?_,?_⟩
  · unfold sectionSet at h2
    rw [Fintype.card_subtype,← hsplit,card_union_of_disjoint hdis] at h2
    exact h2
  · have hlen : Fintype.card {i // c.val i = 0} = x + ∑ j ∈ R, D.mult j := by
      rw [E.total]
      simp_rw [hm]
      rw [← sum_subtype (univ.filter (fun j => D.rep j c = 0))
        (p := fun j => D.rep j c = 0) (by simp) D.mult,← hsplit,sum_union hdis]
      congr 1
      exact (sum_congr rfl (fun j hj => (mem_singles D j).mp (mem_filter.mp hj).1)).trans
        (by simp [x,crossings])
    have hz := zeros_weight c.val
    unfold zeros at hz
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one,← Fintype.card_subtype,hlen] at hz
    have := hd _ c.property
    omega
  intro g
  obtain ⟨z,hz⟩ := h3 (fun j => g j.val)
  obtain ⟨y,rfl⟩ := (cut c).surjective_rangeRestrict z
  refine ⟨y,fun j hj => ?_⟩
  obtain ⟨h,hj'⟩ := mem_filter.mp hj
  let i : sectionSet D c := ⟨j,hj'⟩
  exact (heq y i).symm.trans (hz i (by rw [mem_repeated,hm]; exact (mem_repeated D j).mp h))

omit [Fintype J] in
theorem class_count (j : J) :
    (∑ x : C, if D.rep j x = 0 then (1:ℕ) else 0) = Fintype.card F^(finrank F C-1) := by
  simp_rw [← D.column_apply]
  apply functional_count
  obtain ⟨x,hx⟩ := D.effective j
  rw [← D.column_apply] at hx
  exact fun h => hx (by rw [h]; rfl)

omit [Fintype J] in
theorem class_pair (hs : Separated D) {i j : J} (hne : i ≠ j) :
    (∑ x : C, (if D.rep i x = 0 then (1:ℕ) else 0) *
      (if D.rep j x = 0 then 1 else 0)) = Fintype.card F ^ (finrank F C - 2) := by
  let K := LinearMap.ker (D.column i)
  let f := (D.column j).comp K.subtype
  have hf : f ≠ 0 := by
    obtain ⟨x,hi,hj⟩ := hs i j hne
    rw [← D.column_apply] at hi hj
    intro h
    exact hj (congrArg (fun g : Dual F K => g ⟨x,hi⟩) h)
  have h1 : finrank F K + 1 = finrank F C := by
    apply Dual.finrank_ker_add_one_of_ne_zero
    obtain ⟨x,hx⟩ := D.effective i
    rw [← D.column_apply] at hx
    exact fun h => hx (by rw [h]; rfl)
  simp only [ite_mul,one_mul,zero_mul,← D.column_apply]
  refine (sum_ker (D.column i) (fun x => if D.column j x = 0 then 1 else 0)).trans ?_
  refine (functional_count (F := F) (V := K) f hf).trans ?_
  rw [← h1]
  congr 1

omit [Fintype J] in
theorem cross_moments (hs : Separated D) (T : Finset J) :
    (∑ c, (crossings D T c).card) = T.card * Fintype.card F^(finrank F C-1) ∧
    (∑ c, (crossings D T c).card * (crossings D T c).card) =
      T.card * ((T.card-1) * Fintype.card F^(finrank F C-2) + Fintype.card F^(finrank F C-1)) := by
  have he (c) : (crossings D T c).card = ∑ j ∈ T, if D.rep j c = 0 then (1:ℕ) else 0 := by
    rw [← sum_filter]; simp [crossings]
  simp_rw [he]
  constructor
  · rw [sum_comm]
    exact sum_const_nat fun i _ => class_count D i
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_const_nat
  intro i hi
  rw [sum_comm,← sum_erase_add _ _ hi]
  congr 1
  · refine (sum_const_nat (m := Fintype.card F ^ (finrank F C-2)) ?_).trans ?_
    · exact fun j hj => class_pair D hs (mem_erase.mp hj).1
    · rw [card_erase_of_mem hi]
  · refine Eq.trans (sum_congr rfl fun x _ => ?_) (class_count D i)
    split <;> simp

theorem through_count (hq : Fintype.card F = 4) (hr : finrank F C = 5)
    (he : ∀ c : C, c ≠ 0 → ∀ g : J → F, ∃ y, ∀ j ∈ crossings D (repeated D) c,
      D.rep j y = g j) (T : Finset J) (ht : T ⊆ repeated D) :
    (∑ c, if T ⊆ crossings D (repeated D) c then (1:ℕ) else 0) = 4^(5-T.card) := by
  let L : C →ₗ[F] (T → F) := LinearMap.pi (fun j : T => D.column j.val)
  have heq (c : C) : T ⊆ crossings D (repeated D) c ↔ L c = 0 := by
    constructor
    · intro h
      ext j
      exact (D.column_apply _ _).trans (mem_filter.mp (h j.property)).2
    intro h j hj
    exact mem_filter.mpr ⟨ht hj,(D.column_apply j c).symm.trans (congrFun h ⟨j,hj⟩)⟩
  have hd := L.finrank_range_add_finrank_ker
  rw [hr] at hd
  have hk : finrank F L.ker = 5-T.card := by
    by_cases hb : ∃ c : C, c ≠ 0 ∧ L c = 0
    · obtain ⟨c,hc,h⟩ := hb
      have hs : Function.Surjective L := by
        intro z
        let g (j : J) := if hj : j ∈ T then z ⟨j,hj⟩ else 0
        obtain ⟨y,hy⟩ := he c hc g
        refine ⟨y,funext fun j => ?_⟩
        exact (D.column_apply _ _).trans
          ((hy _ ((heq c).mpr h j.property)).trans (by simp [g,j.property]))
      rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_pi,Fintype.card_coe] at hd
      omega
    have h0 : L.ker = ⊥ := LinearMap.ker_eq_bot'.mpr fun c hc =>
      Classical.byContradiction fun hn => hb ⟨c,hn,hc⟩
    have hle := L.range.finrank_le
    rw [finrank_pi,Fintype.card_coe] at hle
    rw [h0,finrank_bot] at hd ⊢
    omega
  simp_rw [heq]
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  have hh : (univ.filter fun c => L c = 0).card = Fintype.card L.ker := by
    rw [Fintype.card_subtype]; congr 1; ext; simp [LinearMap.mem_ker]
  rw [hh,Module.card_eq_pow_finrank (K := F) (V := L.ker),hk,hq]

/-- Pure finite incidence obstruction. All variables have explicit finite ranges.
Counts include the zero word. -/
def BucketTable : Prop :=
  ∀ {X J : Type u} [Fintype X] [Fintype J] (o : X) (R : Finset J)
    (y : X → Finset J) (x : X → ℕ) (n : ℕ) (d : J → ℕ) (r : ℕ),
    Fintype.card X = 1024 → Fintype.card J ≤ 1024 → n ≤ 1024 → r < 4 →
    (∀ j, d j < 4) → y o = R → x o = n → (∀ c, y c ⊆ R) →
    (∀ T ⊆ R, (∑ c, if T ⊆ y c then (1:ℕ) else 0) = 4^(5-T.card)) →
    (∑ c, x c) = n*256 → (∑ c, x c*x c) = n*((n-1)*64+256) →
    (∀ c, c ≠ o → 3 ≤ x c ∧ x c + (y c).card ≤ 7 ∧
      (x c + ∑ j ∈ y c, d j)%4 = r) → False

theorem four_contradiction [CharP F 2] (hq : Fintype.card F = 4) (ht : FourTable F)
    (hb : BucketTable.{u}) (hc : Effective C) (hd : DivisibleBy C 4)
    (hr : finrank F C = 5) (hh : hMax 1 C < 3) : False := by
  obtain ⟨J,_,D,hs⟩ := partition hc
  have h := four_section D hq ht hs hc hr hd (by omega)
  have h1 := D.bound hs
  have h2 := card_le_univ (singles D)
  have h3 := cross_moments D hs (singles D)
  rw [hr,hq] at h1 h3
  refine hb (0:C) (repeated D) (crossings D (repeated D))
    (fun c => (crossings D (singles D) c).card) (singles D).card
    (fun j => D.mult j%4) (Fintype.card I%4) ?_ h1 (h2.trans h1) (by omega) (fun j => by omega)
    (by simp [crossings,rep_zero]) (by simp [crossings,rep_zero])
    (fun _ => filter_subset _ _) (through_count D hq hr (fun c hn => (h c hn).2.2.2))
    h3.1 h3.2 ?_
  · rw [Module.card_eq_pow_finrank (K := F) (V := C),hr,hq]; rfl
  intro c hn
  obtain ⟨hx,hy,hz,_⟩ := h c hn
  refine ⟨hx,hy,?_⟩
  have hmod (s : Finset J) : (∑ j ∈ s, D.mult j%4)%4 = (∑ j ∈ s, D.mult j)%4 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi,Nat.add_mod,ih,Nat.mod_mod,← Nat.add_mod]
  rw [Nat.add_mod,hmod,← Nat.add_mod]
  exact hz

theorem four_five [CharP F 2] (hq : Fintype.card F = 4) (ht : FourTable F)
    (hb : BucketTable.{u}) : muStar F 2 0 5 = 3 := by
  have hu := small_upper (p := 2) hq (simplex_bad (.inl hq)) 5
  refine le_antisymm (by omega) (muStar_ge ?_)
  intro n C hc hd hr
  rw [pow_zero]
  by_contra! hh
  exact four_contradiction hq ht hb hc hd hr hh

end
end InfoTheory.PaperProofs.DivisibleMonomialHull

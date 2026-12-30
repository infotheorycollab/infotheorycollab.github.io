module

public import InfoTheory.PaperProofs.DivisibleMonomialHullSupport.BlockCodes
public import Mathlib.Algebra.Order.Chebyshev
public import InfoTheory.PaperProofs.DivisibleMonomialHullSupport.Simplex

@[expose] public section

namespace InfoTheory.PaperProofs.DivisibleMonomialHull.Exposure
open Finset Module
noncomputable section
open scoped Classical
variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]

omit [Field F] [AddCommGroup V] [Module F V] in
theorem collisions (Q : V → F) :
    (∑ a, (∑ x, if Q x = a then (1:ℕ) else 0)^2) =
      ∑ x, ∑ y, if Q x = Q y then (1:ℕ) else 0 := by
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp [eq_comm]

omit [Fintype F] in
theorem rotate (B : V → Dual F V) (hs : ∀ x y, B x y = B y x)
    (ht : (2:F) ≠ 0) :
    (∑ x, ∑ y, if B x x = B y y then (1:ℕ) else 0) =
      ∑ x, ∑ y, if B x y = 0 then (1:ℕ) else 0 := by
  let f (p : V × V) := (p.1+p.2,p.1-p.2)
  have hf : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨z,w⟩ h
    change (x+y,x-y) = (z+w,z-w) at h
    obtain ⟨h,h'⟩ := Prod.mk.inj h
    have hx : x = z := by
      apply smul_right_injective V ht
      change (2:F) • x = (2:F) • z
      rw [two_smul,two_smul]
      calc
        x+x = (x+y)+(x-y) := by abel
        _ = (z+w)+(z-w) := by rw [h,h']
        _ = z+z := by abel
    subst z
    exact Prod.ext rfl (add_left_cancel h)
  have h (x y : V) : B (x+y) (x-y) = 0 ↔ B x x = B y y := by
    rw [map_sub,hs (x+y) x,hs (x+y) y,map_add,map_add,hs y x,sub_eq_zero,
      add_comm (B x y) (B y y),add_left_inj]
  let E := Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩
  have H := Equiv.sum_comp E (fun p => if B p.1 p.2 = 0 then (1:ℕ) else 0)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at H
  change (∑ x, ∑ y, if B (x+y) (x-y) = 0 then (1:ℕ) else 0) = _ at H
  simpa only [h] using H

theorem orthogonal (B : V → Dual F V) (hq : Fintype.card F = 5) :
    5 * (∑ x, ∑ y, if B x y = 0 then (1:ℕ) else 0) =
      Fintype.card V ^ 2 + 4 * (Fintype.card V * Fintype.card {x // B x = 0}) := by
  let N := Fintype.card V
  have H (x : V) : 5 * (∑ y, if B x y = 0 then (1:ℕ) else 0) =
      N + 4 * (N * (if B x = 0 then 1 else 0)) := by
    by_cases h : B x = 0
    · simp [h,N]; omega
    rw [functional_count _ h,ite_eq_right h,mul_zero,mul_zero,add_zero]
    have hd := Dual.finrank_ker_add_one_of_ne_zero h
    unfold N
    rw [Module.card_eq_pow_finrank (K := F) (V := V),← hd,Nat.add_sub_cancel,pow_succ,hq,mul_comm]
  rw [Fintype.card_subtype,card_filter,mul_sum]
  simp_rw [H]
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum,← mul_sum]
  simp only [N,sq]

theorem number_isotropic (B : V → Dual F V) (hs : ∀ x y, B x y = B y x)
    (hq : Fintype.card F = 5) (ht : (2:F) ≠ 0) (H : ℕ)
    (hb : Fintype.card V * Fintype.card {x // B x = 0} ≤ H^2) :
    5 * Fintype.card {x // B x x = 0} ≤ Fintype.card V + 4*H := by
  let f (a : F) := ∑ x, if B x x = a then (1:ℕ) else 0
  have ha : (∑ a, f a) = Fintype.card V := by
    unfold f; rw [sum_comm]; simp
  have he : 5 * (∑ a, (f a)^2) ≤ Fintype.card V ^ 2 + 4*H^2 := by
    unfold f
    rw [collisions (fun x => B x x),rotate B hs ht,orthogonal B hq]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 4 hb) _
  have hd := sq_sum_le_card_mul_sum_sq (s := univ.erase (0:F)) (f := f)
  rw [card_erase_of_mem (mem_univ _),card_univ,hq] at hd
  rw [← sum_erase_add _ _ (mem_univ 0)] at ha he
  rw [Fintype.card_subtype,card_filter]
  change 5*f 0 ≤ Fintype.card V + 4*H
  generalize (∑ a ∈ univ.erase (0:F),f a) = m at *
  generalize (∑ a ∈ univ.erase (0:F),(f a)^2) = s at *
  rw [← ha] at he ⊢
  norm_num at hd
  nlinarith


def advance (q t r : ℕ) := if q = 5 then q^(2*t-r-1) + 4*q^(2*t-t/2-1) else q^(2*t-r)

theorem advance_bound (A : Tests F V) (R : States F V) {t : ℕ}
    (hv : finrank F V = 2*t) (hs : ∀ x y, A.left x y = A.left y x)
    (hp : Fintype.card F = 5 → (2:F) ≠ 0) (ht : finrank F R < t)
    (hb : bounded A t) :
    Fintype.card {x : V // x ∈ R.dualCoannihilator ∧ A.left x x = 0} ≤
      advance (Fintype.card F) t (finrank F R) := by
  let W := R.dualCoannihilator
  have hdim : finrank F R + finrank F W = 2*t :=
    (Subspace.finrank_add_finrank_dualCoannihilator_eq R).trans hv
  have hw : Fintype.card W = Fintype.card F^(2*t-finrank F R) := by
    rw [Module.card_eq_pow_finrank (K := F) (V := W),show 2*t-finrank F R = finrank F W by omega]
  unfold advance
  split
  next hq =>
    let B (x : W) := (A.left x.val).comp W.subtype
    have hB : Fintype.card {x // B x = 0} ≤ Fintype.card {x // A.left x ∈ R} := by
      have hh (x : W) (hx : B x = 0) : A.left x.val ∈ R := by
        rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := R)]
        apply (Submodule.mem_dualAnnihilator _).mpr
        intro y hy
        exact congrArg (fun f : Dual F W => f ⟨y,hy⟩) hx
      let g (x : {x // B x = 0}) : {x // A.left x ∈ R} := ⟨_,hh _ x.property⟩
      exact Fintype.card_le_of_injective g (fun _ _ h => Subtype.ext (Subtype.ext
        (congrArg (fun z : {x // A.left x ∈ R} => z.val) h)))
    have hc := (Nat.mul_le_mul_right (Fintype.card F^t) hB).trans (hb.1 R)
    rw [Module.card_eq_pow_finrank (K := F) (V := V),hv,← pow_add] at hc
    have hle : Fintype.card {x // B x = 0} ≤ Fintype.card F^(t+finrank F R) := by
      apply Nat.le_of_mul_le_mul_right _ (pow_pos (Fintype.card_pos (α := F)) t)
      rwa [← pow_add,show t+finrank F R+t = 2*t+finrank F R by omega]
    have hh : Fintype.card W * Fintype.card {x // B x = 0} ≤ (Fintype.card F^(2*t-t/2))^2 := by
      apply (Nat.mul_le_mul_left _ hle).trans
      rw [hw,← pow_add,← pow_mul]
      exact Nat.pow_le_pow_right (Fintype.card_pos (α := F)) (by omega)
    have hi := number_isotropic B (fun _ _ => hs _ _) hq (hp hq) _ hh
    let f (x : {x : V // x ∈ W ∧ A.left x x = 0}) : {x // B x x = 0} :=
      ⟨⟨x.val,x.property.1⟩,x.property.2⟩
    refine (Fintype.card_le_of_injective f (fun _ _ h => Subtype.ext
      (congrArg (fun z : {x // B x x = 0} => z.val.val) h))).trans ?_
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 5)
    rw [hw,hq] at hi
    rw [hq,mul_add,mul_left_comm 5 4,← pow_succ',← pow_succ',
      Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]
    exact hi
  rw [← hw]
  exact Fintype.card_le_of_injective (fun x => (⟨x.val,x.property.1⟩ : W))
    (fun _ _ h => Subtype.ext (congrArg (fun z : W => z.val) h))

end
end InfoTheory.PaperProofs.DivisibleMonomialHull.Exposure

namespace InfoTheory.PaperProofs.DivisibleMonomialHull.Exposure
open Finset Module
noncomputable section
open scoped Classical

/-- Keep the radical size X as a formal weight at every failed rank increment. -/
def raw (q t n X : ℕ) : ℕ → ℕ → ℕ
  | r, 0 => q^((2*t-r)*n)
  | r, h+1 => q^r*X*raw q t n X r h + advance q t r * raw q t n X (r+1) h

def bulk (q t n N M : ℕ) : ℕ → ℕ → ℕ → ℕ
  | r, s, 0 => q^((2*t-r)*n)*(N*q^s+M)^t
  | r, s, h+1 => q^r * bulk q t n N M r (s+1) h +
      advance q t r * bulk q t n N M (r+1) s h

variable {F V E : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
  [AddCommGroup E] [Module F E] [Fintype E]
  (A : Tests F V) (R : States F V) {n t h X : ℕ}

def quadOK (y : Fin n → V) : (h : ℕ) → (Fin h → V) → States F V → Prop
  | 0, _, S => ∀ i, y i ∈ S.dualCoannihilator
  | h+1, x, S => (x 0 ∈ S.dualCoannihilator ∧ A.left (x 0) (x 0) = 0) ∧
      quadOK y h (fun i => x i.succ) (stepL A S (x 0))

def quadCount (h n : ℕ) :=
  ∑ x : Fin h → V, ∑ y : Fin n → V, if quadOK A y h x R then 1 else 0

omit [Fintype F] [Fintype V] in
theorem quad_accept (x : Fin h → V) (y : Fin n → V)
    (hx : ∀ i, x i ∈ R.dualCoannihilator) (hy : ∀ i, y i ∈ R.dualCoannihilator)
    (hxy : ∀ i j, A.left (x i) (y j) = 0)
    (hxx : ∀ i j, A.left (x i) (x j) = 0) : quadOK A y h x R := by
  induction h generalizing R with
  | zero => exact hy
  | succ h ih =>
    exact ⟨⟨hx 0,hxx 0 0⟩,ih _ _ (fun i => add_annihilator _ _ _ (hx i.succ) (hxx 0 i.succ))
      (fun i => add_annihilator _ _ _ (hy i) (hxy 0 i)) (fun i => hxy i.succ)
      (fun i j => hxx i.succ j.succ)⟩

omit [Fintype F] in
theorem quad_succ (h n : ℕ) : quadCount A R (h+1) n =
    ∑ z : V, if z ∈ R.dualCoannihilator ∧ A.left z z = 0 then
      quadCount A (stepL A R z) h n else 0 := by
  unfold quadCount
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ => V)),Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : z ∈ R.dualCoannihilator ∧ A.left z z = 0
  · simp [quadOK,hz,Fin.consEquiv]
  simp only [Submodule.mem_dualCoannihilator] at hz
  simp [quadOK,Fin.consEquiv,Submodule.mem_dualCoannihilator,hz]

theorem quad_zero (hv : finrank F V = 2*t) (n : ℕ) :
    quadCount A R 0 n = Fintype.card F^((2*t-finrank F R)*n) := by
  have hh : quadCount A R 0 n = count A R R 0 n := by
    unfold count quadCount
    simp only [quadOK,admissible]; congr 1
  rw [hh]
  have he := count_zero A R R n
  simp only [potential,zero_mul,add_zero,Nat.choose_zero_succ,mul_zero] at he
  have hle := Subspace.finrank_add_finrank_dualCoannihilator_eq R
  rw [hv] at hle
  apply Nat.eq_of_mul_eq_mul_right (pow_pos (Fintype.card_pos (α := F)) (n*finrank F R))
  rw [he,Module.card_eq_pow_finrank (K := F) (V := V),hv,← pow_mul,← pow_add,
    mul_comm n,← add_mul,Nat.sub_add_cancel (by omega)]

theorem sharp_rows (hs : ∀ x y, A.left x y = A.left y x)
    (hv : finrank F V = 2*t) (hp : Fintype.card F = 5 → (2:F) ≠ 0)
    (hb : bounded A t)
    (hx : ∀ S : States F V, Fintype.card {x // A.left x ∈ S} ≤ Fintype.card F^finrank F S*X)
    (ht : finrank F R + h ≤ t) (n : ℕ) :
    quadCount A R h n ≤ raw (Fintype.card F) t n X (finrank F R) h := by
  induction h generalizing R with
  | zero => exact (quad_zero A R hv n).le
  | succ h ih =>
    rw [quad_succ,raw]
    let P (z : V) := z ∈ R.dualCoannihilator ∧ A.left z z = 0
    let Q (z : V) := A.left z ∈ R
    let f (z : V) := quadCount A (stepL A R z) h n
    let g (r : ℕ) := raw (Fintype.card F) t n X r h
    let r := finrank F R
    have H (z : V) : (if P z then f z else 0) ≤
        (if Q z then g r else 0) + (if P z then g (r+1) else 0) := by
      have hh := ih (stepL A R z) (by have := step_le A R z; omega)
      by_cases hp : P z
      · by_cases hq : Q z
        · have he : stepL A R z = R :=
            sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem ..).mpr hq)
          rw [he] at hh
          rw [ite_eq_left hp,ite_eq_left hq]
          unfold f
          rw [he]
          exact hh.trans (Nat.le_add_right ..)
        have he : finrank F (stepL A R z) = r+1 := Submodule.finrank_sup_span_singleton hq
        rw [he] at hh
        rw [ite_eq_left hp,ite_eq_left hp,ite_eq_right hq,zero_add]
        exact hh
      simp [hp]
    refine (sum_le_sum (s := univ) (fun z _ => H z)).trans ?_
    rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      ← Fintype.card_subtype,← Fintype.card_subtype]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (hx R))
      (Nat.mul_le_mul_right _ (advance_bound A R hv hs hp (by omega) hb))


theorem aggregate {J : Type*} [Fintype J] {q N M : ℕ} (x : J → ℕ)
    (hx : ∀ s : ℕ, ∑ j, x j ^ s = N*q^s+M) (t n r s h : ℕ) :
    ∑ a : Fin t → J, (∏ i, x (a i))^s * raw q t n (∏ i, x (a i)) r h =
      bulk q t n N M r s h := by
  induction h generalizing r s with
  | zero =>
    simp only [raw,bulk,← sum_mul]
    rw [mul_comm]
    have he := Fintype.prod_sum (ι := Fin t) (κ := fun _ => J) (fun _ j => x j ^ s)
    simp only [hx,prod_const,card_univ,Fintype.card_fin,prod_pow] at he
    rw [he]
  | succ h ih =>
    rw [bulk,← ih r (s+1),← ih (r+1) s,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [raw,pow_succ]
    ring

def frames (q k h : ℕ) := ∏ i : Fin h, (q^k - q^i.val)

theorem frame_exact (hh : h ≤ finrank F E) :
    Nat.card {x : Fin h → E // LinearIndependent F x} =
      frames (Fintype.card F) (finrank F E) h := by
  rw [card_linearIndependent hh]; rfl

theorem frame_lower (hh : h ≤ finrank F E) :
    frames (Fintype.card F) h h ≤ Fintype.card {x : Fin h → E // LinearIndependent F x} := by
  rw [← Nat.card_eq_fintype_card (α := {x : Fin h → E // LinearIndependent F x}),frame_exact hh]
  exact prod_le_prod (fun _ _ => Nat.sub_le_sub_right (Nat.pow_le_pow_right
    (Fintype.card_pos (α := F)) hh) _)

variable [Fintype (E →ₗ[F] V)]

def frameBad (x : Fin h → E) (L : E →ₗ[F] V) : Prop :=
  ∀ i y, A.left (L (x i)) (L y) = 0

theorem sharp_kernel (hs : ∀ x y, A.left x y = A.left y x)
    (hv : finrank F V = 2*t) (hp : Fintype.card F = 5 → (2:F) ≠ 0)
    (hb : bounded A t)
    (hx : ∀ S : States F V, Fintype.card {x // A.left x ∈ S} ≤ Fintype.card F^finrank F S*X)
    (ht : h ≤ t) (hk : finrank F E = h+n) :
    Fintype.card {L : E →ₗ[F] V // Bad A h L} * frames (Fintype.card F) h h ≤
      raw (Fintype.card F) t n X 0 h * frames (Fintype.card F) (h+n) h := by
  let J := {x : Fin h → E // LinearIndependent F x}
  let Q (x : J) (L : E →ₗ[F] V) := frameBad A x.val L
  have hm (L : E →ₗ[F] V) (hL : Bad A h L) :
      frames (Fintype.card F) h h ≤ Nat.card {x : J // Q x L} := by
    obtain ⟨H,hH,hl,_⟩ := hL
    let f (x : {x : Fin h → H // LinearIndependent F x}) : {x : J // Q x L} :=
      ⟨⟨H.subtype ∘ x.val,x.property.map' H.subtype (Submodule.ker_subtype H)⟩,
        fun i => hl _ (x.val i).property⟩
    rw [Nat.card_eq_fintype_card]
    apply (frame_lower hH).trans
    apply Fintype.card_le_of_injective f
    intro x y e
    exact Subtype.ext (funext fun i => Subtype.ext
      (congrArg (fun z : {x : J // Q x L} => z.val.val i) e))
  have hu (x : J) : Fintype.card {L // Q x L} * 1 ≤ raw (Fintype.card F) t n X 0 h := by
    obtain ⟨T,hT,hTv⟩ := frame_equiv (V := V) hk x.val x.property
    have hbound := sharp_rows A ⊥ (h := h) hs hv hp hb hx (by simpa using ht) n
    rw [finrank_bot] at hbound
    apply le_trans _ hbound
    rw [mul_one,Fintype.card_subtype,card_filter,← Equiv.sum_comp T,Fintype.sum_prod_type]
    unfold quadCount
    apply sum_le_sum
    intro u _
    apply sum_le_sum
    intro v _
    by_cases hQ : Q x (T (u,v))
    · have hh : quadOK A v _ u ⊥ := by
        apply quad_accept
        · intro i; simp
        · intro i; simp
        · intro i j
          obtain ⟨z,hz⟩ := hTv u v j
          simpa [hT,hz] using hQ i z
        intro i j; simpa [hT] using hQ i (x.val j)
      rw [ite_eq_left hQ,ite_eq_left hh]
    rw [ite_eq_right hQ]
    omega
  have hcard : Fintype.card J = frames (Fintype.card F) (h+n) h := by
    rw [← Nat.card_eq_fintype_card,← hk]
    exact frame_exact (by omega)
  have H := union_multiplicity (Bad A h) Q _ 1 (raw (Fintype.card F) t n X 0 h) hm hu
  simpa only [mul_one,hcard] using H

end
end InfoTheory.PaperProofs.DivisibleMonomialHull.Exposure

namespace InfoTheory.PaperProofs.DivisibleMonomialHull.Exposure
open Finset Module
noncomputable section
open scoped Classical
variable {F I E : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I]
  [AddCommGroup E] [Module F E] [Fintype E] {C : Submodule F (I → F)}
  {t n h N M U : ℕ}

def radicalSize (a : grams 1 C) := Fintype.card {x : C // ∀ y, a.val x y = 0}

/-- Exact numerical data of a two-dimensional seed. -/
structure Profile (C : Submodule F (I → F)) (N M U : ℕ) : Prop where
  ranks : ∀ a : grams 1 C, radicalSize a = Fintype.card F ∨ radicalSize a = 1
  rankOne : (univ.filter fun a : grams 1 C => radicalSize a = Fintype.card F).card = N
  rankTwo : (univ.filter fun a : grams 1 C => radicalSize a = 1).card = M
  scale : ∃ u : Fin U → Fˣ, Function.Injective (fun i => (u i : F)^2)

theorem Profile.moment (P : Profile C N M U) (s : ℕ) :
    ∑ a : grams 1 C, radicalSize a^s = N*Fintype.card F^s + M := by
  have h (a : grams 1 C) : radicalSize a^s =
      (if radicalSize a = Fintype.card F then Fintype.card F^s else 0) +
      (if radicalSize a = 1 then 1 else 0) := by
    have hq : 1 < Fintype.card F := Fintype.one_lt_card
    rcases P.ranks a with h|h <;> simp [h,hq.ne,hq.ne']
  simp_rw [h]
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,P.rankOne,P.rankTwo,
    smul_eq_mul,smul_eq_mul,mul_one]

variable (hb : hMax 1 C < finrank F C)

def euGram (hb : hMax 1 C < finrank F C) (j : Fin t → grams 1 C) : Tests F (Fin t → C) :=
  tests (fun i => seed_gram (euclidean F).pow hb (j i))

theorem gram_sym (a : grams 1 C) (x y : C) : a.val x y = a.val y x := by
  obtain ⟨g,hg⟩ := a
  obtain ⟨v,_,rfl⟩ := mem_image.mp hg
  unfold gram form
  apply sum_congr rfl
  intro i _
  ring

theorem eu_sym (j : Fin t → grams 1 C) (x y : Fin t → C) :
    (euGram hb j).left x y = (euGram hb j).left y x := by
  change joint (fun i => (j i).val) x y = joint (fun i => (j i).val) y x
  exact sum_congr rfl fun i _ => gram_sym (j i) _ _

theorem tube (j : Fin t → grams 1 C) (S : States F (Fin t → C)) :
    Fintype.card {x // (euGram hb j).left x ∈ S} ≤
      Fintype.card F^finrank F S * ∏ i, radicalSize (j i) := by
  let A := euGram hb j
  let : Finite (Dual F (Fin t → C)) := Finite.of_injective
    (fun f : Dual F (Fin t → C) => (f : (Fin t → C) → F)) (fun _ _ h => LinearMap.ext (congrFun h))
  let := Fintype.ofFinite S
  have h (a : S) : Fintype.card {x // A.left x = a.val} * 1 ≤ ∏ i, radicalSize (j i) := by
    rw [mul_one]
    by_cases ha : ∃ z, A.left z = a.val
    · obtain ⟨z,hz⟩ := ha
      let X := {x // A.left x = a.val}
      have hm (x : X) (i : Fin t) (y : C) : (j i).val (x.val i-z i) y = 0 := by
        let s := fun i => seed_gram (euclidean F).pow hb (j i)
        have he : (tests s).left x.val = (tests s).left z := x.property.trans hz.symm
        have he' := congrArg (fun f : Dual F (Fin t → C) => f (Pi.single i y)) he
        change (tests s).left _ _ = (tests s).left _ _ at he'
        rw [left_at,left_at] at he'
        rw [sub_eq_add_neg,(s i).add₁,← neg_one_smul F (z i),(s i).mul₁,neg_one_mul]
        rw [← sub_eq_add_neg,sub_eq_zero]
        exact (euclidean F).σ.symm.injective he'
      let f (x : X) (i) : {y : C // ∀ v, (j i).val y v = 0} :=
        ⟨x.val i-z i,hm x i⟩
      have hi : Function.Injective f := by
        intro x y e
        refine Subtype.ext (funext fun i => (sub_left_inj (a := z i)).mp ?_)
        exact congrArg Subtype.val (congrFun e i)
      have hh := Fintype.card_le_of_injective f hi
      rw [Fintype.card_pi] at hh
      exact hh
    let : IsEmpty {x // A.left x = a.val} := ⟨fun x => ha ⟨_,x.property⟩⟩
    simp
  have H := union_cost (fun x => A.left x ∈ S) (fun a : S => fun x => A.left x = a.val)
    1 _ (fun x hx => ⟨⟨_,hx⟩,rfl⟩) h
  rw [mul_one,mul_comm,Module.card_eq_pow_finrank (K := F) (V := S)] at H
  exact H

def dilate (z : Fˣ) (a : grams 1 C) : grams 1 C :=
  ⟨fun x y => (z:F)^2*a.val x y,by
    obtain ⟨g,hg⟩ := a
    obtain ⟨v,_,rfl⟩ := mem_image.mp hg
    refine mem_image.mpr ⟨fun i => z*v i,mem_univ _,?_⟩
    ext x y
    simp only [gram,form,Units.val_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    ring⟩

omit [Fintype E] in
theorem orbit (P : Profile C N M U) (ht : 0 < t)
    (L : E →ₗ[F] (Fin t → C)) (j : Fin t → grams 1 C)
    (hj : Bad (euGram hb j) h L) :
    U ≤ Nat.card {a : Fin t → grams 1 C // Bad (euGram hb a) h L} := by
  obtain ⟨u,hu⟩ := P.scale
  obtain ⟨H,hH,hxy,_⟩ := hj
  let W := {a : Fin t → grams 1 C // Bad (euGram hb a) h L}
  let f (k : Fin U) : W := ⟨fun i => dilate (u k) (j i),H,hH,by
    intro x hx y
    change ∑ i, (u k:F)^2 * (j i).val (L x i) (L y i) = 0
    rw [← mul_sum]
    exact mul_eq_zero_of_right _ (hxy x hx y),by
    intro x _ y _
    change (if width (euclidean F).σ = 2 then _ else (0:F)) = 0
    simp [width,euclidean]⟩
  have hi : Function.Injective f := by
    intro k l hkl
    let i : Fin t := ⟨0,ht⟩
    obtain ⟨x,y,h⟩ := (seed_gram (euclidean F).pow hb (j i)).nz
    apply hu
    exact mul_right_cancel₀ h (congrArg (fun z : W => (z.val i).val x y) hkl)
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hi


theorem multiplicity_union {J X : Type*} [Fintype J] [Fintype X]
    (P : X → Prop) (Q : J → X → Prop) (d : ℕ)
    (hm : ∀ x, P x → d ≤ Nat.card {j // Q j x}) :
    Fintype.card {x // P x} * d ≤ ∑ j, Fintype.card {x // Q j x} := by
  have hh (x : X) : (if P x then 1 else 0 : ℕ)*d ≤ ∑ j, (if Q j x then 1 else 0 : ℕ) := by
    split
    next hp =>
      have hh' := hm x hp
      rw [one_mul]
      rwa [Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter] at hh'
    simp
  simp_rw [Fintype.card_subtype,card_filter]
  rw [sum_mul,sum_comm (s := univ (α := J))]
  exact sum_le_sum fun x _ => hh x

def overflow (hb : hMax 1 C < finrank F C) (h : ℕ) (L : E →ₗ[F] (Fin t → C)) :=
  ∃ j : Fin t → grams 1 C, Bad (euGram hb j) h L

theorem stratified [Fintype (E →ₗ[F] (Fin t → C))] (P : Profile C N M U)
    (hp : Fintype.card F = 5 → (2:F) ≠ 0) (hc : finrank F C = 2)
    (ht : h ≤ t) (ht' : 0 < t) (hk : finrank F E = h+n) :
    Fintype.card {L : E →ₗ[F] (Fin t → C) // overflow hb h L} * U * frames (Fintype.card F) h h ≤
      bulk (Fintype.card F) t n N M 0 0 h * frames (Fintype.card F) (h+n) h := by
  let Q (j : Fin t → grams 1 C) := Bad (euGram hb j) h (E := E)
  have hu := multiplicity_union (overflow hb h) Q U
    (fun L hL => by obtain ⟨j,hj⟩ := hL; exact orbit hb P ht' L j hj)
  have hv : finrank F (Fin t → C) = 2*t := by
    rw [Module.finrank_pi_fintype]; simp [hc,mul_comm]
  apply (Nat.mul_le_mul_right _ hu).trans
  have hsum := aggregate radicalSize P.moment t n 0 0 h
  simp only [pow_zero,one_mul] at hsum
  rw [← hsum,sum_mul,sum_mul]
  refine sum_le_sum fun j _ => ?_
  exact sharp_kernel (euGram hb j) (eu_sym hb j) hv hp (tests_bounded _) (tube hb j) ht hk

end
end InfoTheory.PaperProofs.DivisibleMonomialHull.Exposure

namespace InfoTheory.PaperProofs.DivisibleMonomialHull.Exposure
open Finset Module
noncomputable section
open scoped Classical

def ceilingTest (q N M U k h t a b : ℕ) : Prop :=
  let d := U * frames q h h
  let maps := (q^(2*t))^k
  let gramTerm := bulk q t (k-h) N M 0 0 h * frames q k h
  (maps*q^k*q^k*d + maps*(t*(q+1))*q^(2*t)*d + gramTerm*q^(2*t)*q^k)*b <
    maps*q^(2*t)*q^k*d*a

theorem three_sum {X : Type*} [Fintype X] (P Q R : X → Prop) :
    Nat.card {x // P x ∨ Q x ∨ R x} ≤ Nat.card {x // P x} + Nat.card {x // Q x} +
      Nat.card {x // R x} := by
  have h1 := Fintype.card_subtype_or P (fun x => Q x ∨ R x)
  have h2 := Fintype.card_subtype_or Q R
  simp only [Nat.card_eq_fintype_card]
  omega

theorem card_change {X : Type*} (i : Fintype X) {c d : ℕ} (h : @Fintype.card X i * c ≤ d) :
    Nat.card X * c ≤ d := by let := i; rwa [Nat.card_eq_fintype_card]

theorem combine {u x y z d p q K a b m n : ℕ} (hu : u ≤ x+y+z)
    (hx : x*p ≤ m*q) (hy : y*q ≤ m*n) (hz : z*d ≤ K)
    (h : (m*q*q*d + m*n*p*d + K*p*q)*b < m*p*q*d*a) :
    u*b < m*a := by
  apply Nat.lt_of_mul_lt_mul_right (a := p*q*d)
  calc
    _ ≤ (x+y+z)*b*(p*q*d) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu)
    _ = (x*p*q*d + y*q*p*d + z*d*p*q)*b := by ring
    _ ≤ (m*q*q*d + m*n*p*d + K*p*q)*b := by gcongr
    _ < m*p*q*d*a := h
    _ = _ := by ring

variable {F E I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I]
    [AddCommGroup E] [Module F E] [Fintype E] {C : Submodule F (I → F)}
    {p N M U k h t a b : ℕ}

def coordTest (C : Submodule F (I → F)) (t : ℕ) (j : Fin t × I) :=
  (LinearMap.proj j).comp (blocks C t)

def flat (L : E →ₗ[F] (Fin t → C)) :=
  ∃ j, coordTest C t j ≠ 0 ∧ ∀ x, coordTest C t j (L x) = 0

def failed (hb : hMax 1 C < finrank F C) (h : ℕ) (L : E →ₗ[F] (Fin t → C)) :=
  ¬ Function.Injective L ∨ flat L ∨ overflow hb h L

theorem failure_bound [Fintype (E →ₗ[F] (Fin t → C))] (P : Profile C N M U)
    (hb : hMax 1 C < finrank F C)
    (hp : Fintype.card F = 5 → (2:F) ≠ 0) (hc : finrank F C = 2)
    (hi : Fintype.card I = Fintype.card F + 1)
    (ht : h ≤ t) (ht' : 0 < t) (hk : finrank F E = k) (hh : h ≤ k)
    (hcert : ceilingTest (Fintype.card F) N M U k h t a b) :
    Nat.card {L : E →ₗ[F] (Fin t → C) // failed hb h L} * b <
      Fintype.card (E →ₗ[F] (Fin t → C))*a := by
  let X := E →ₗ[F] (Fin t → C)
  let F₁ (L : X) := ¬ Function.Injective L
  let F₂ (L : X) := flat L
  let F₃ (L : X) := overflow hb h L
  have hsum := three_sum F₁ F₂ F₃
  have hV : Fintype.card (Fin t → C) = Fintype.card F^(2*t) := by
    rw [Fintype.card_fun,Fintype.card_fin,Module.card_eq_pow_finrank (K := F) (V := C),hc,
      ← pow_mul]
  have h1 := singular_bound (V := Fin t → C) hk
  rw [hV] at h1
  have h2 := flatten_bound hk (coordTest C t)
  rw [Fintype.card_prod,Fintype.card_fin,hi] at h2
  have h3 := stratified hb P hp hc ht ht' (n := k-h) (show finrank F E = h+(k-h)
    by omega)
  rw [Nat.add_sub_of_le hh,mul_assoc] at h3
  have h4 := map_card (V := Fin t → C) hk
  rw [hV] at h4
  have hsum' : Nat.card {L : X // failed hb h L} ≤
      Nat.card {L // F₁ L} + Nat.card {L // F₂ L} + Nat.card {L // F₃ L} := hsum
  have h1' := card_change _ h1
  have h2' := card_change _ h2
  have h3' := card_change _ h3
  refine combine hsum' h1' h2' h3' ?_
  rw [h4]
  exact hcert

theorem finite_bound [CharP F p] (hq : Fintype.card F = delta p 0)
    (hsmall : Fintype.card F = 4 ∨ Fintype.card F = 5 ∧ CharP F 5)
    (P : Profile (simplex F) N M U)
    (ht : h ≤ t) (ht' : 0 < t) (hh : h ≤ k) (hab : a ≤ b)
    (hcert : ceilingTest (Fintype.card F) N M U k h t a b) :
    muStar F p 0 k ≤ h-1 := by
  let E := Fin k → F
  let C := simplex F
  have hb : hMax 1 C < finrank F C := (simplex_bad hsmall).trans_lt
    (by rw [show finrank F C = 2 from simplex_dim]; decide)
  have hp : Fintype.card F = 5 → (2:F) ≠ 0 := by
    intro he
    have : CharP F 5 := (hsmall.resolve_left (by omega)).2
    exact fun h => (by decide : ¬5 ∣ 2) ((CharP.cast_eq_zero_iff F 5 2).mp (by simpa using h))
  let X := E →ₗ[F] (Fin t → C)
  let := Fintype.ofInjective (fun L : X => (L : E → Fin t → C))
    (fun _ _ e => LinearMap.ext (congrFun e))
  have hk : finrank F E = k := by rw [finrank_pi,Fintype.card_fin]
  have hB := failure_bound P hb hp simplex_dim (by simp) ht ht' hk hh hcert
  have hex : ∃ L : X, ¬failed hb h L := by
    by_contra! hn
    have hle : Fintype.card X ≤ Nat.card {L : X // failed hb h L} := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective (fun L => ⟨L,hn L⟩)
        (fun _ _ e => congrArg (fun z : {L : X // failed hb h L} => z.val) e)
    exact hB.not_ge (Nat.mul_le_mul hle hab)
  obtain ⟨L,hL⟩ := hex
  unfold failed at hL
  obtain ⟨hin,hf,ho⟩ := (show Function.Injective L ∧ ¬flat L ∧ ¬overflow hb h L by
    simpa only [not_or,not_not] using hL)
  have he : Effective ((blocks C t).comp L).range := by
    intro j
    obtain ⟨_,⟨x,rfl⟩,hxi⟩ := blocks_eff (t := t) (C := C) simplex_eff j
    have hn : coordTest C t j ≠ 0 := fun h => hxi (LinearMap.congr_fun h x)
    by_contra! hm
    exact hf ⟨j,hn,fun x => hm _ ⟨x,rfl⟩⟩
  have hd : DivisibleBy C (delta p 0) := hq ▸ simplex_dvd (F := F)
  refine upper_witness _ he (blocks_dvd hd L) ?_ ?_
  · exact (LinearMap.finrank_range_of_inj (show Function.Injective ((blocks C t).comp L)
      from blocks_inj.comp hin)).trans hk
  rw [pow_zero]
  by_contra! hh'
  exact ho (hull_flag (euclidean F).pow hb L hin (by omega))

end
end InfoTheory.PaperProofs.DivisibleMonomialHull.Exposure

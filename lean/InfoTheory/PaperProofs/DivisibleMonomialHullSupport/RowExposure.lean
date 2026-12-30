module

public import InfoTheory.PaperProofs.DivisibleMonomialHullSupport.Incidence
public import Mathlib.Data.Fin.Tuple.Basic
public import InfoTheory.PaperProofs.DivisibleMonomialHullSupport.Singularity

@[expose] public section

namespace InfoTheory.PaperProofs.DivisibleMonomialHull.Exposure

open Finset Module
noncomputable section
open scoped Classical
variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]

/-- Orthogonality tests for one new random generator row. -/
structure Tests (F V : Type*) [Field F] [AddCommGroup V] [Module F V] where
  left : V → Dual F V
  right : V → Dual F V
  width : ℕ
  width_le : width ≤ 2

abbrev States (F V : Type*) [Field F] [AddCommGroup V] [Module F V] := Submodule F (Dual F V)

variable (A : Tests F V) (R S : States F V)

def stepL (x : V) : States F V := R ⊔ Submodule.span F {A.left x}

def stepS (x : V) : States F V := stepL A S x ⊔ Submodule.span F {A.right x}

def bounded (t : ℕ) :=
  (∀ U : States F V, Fintype.card {x : V // A.left x ∈ U} * Fintype.card F ^ t ≤
    Fintype.card V * Fintype.card F ^ finrank F U) ∧
  (∀ U : States F V, Fintype.card {x : V // A.width = 2 ∧ A.right x ∈ stepL A U x} *
    Fintype.card F ^ (t/2) ≤ Fintype.card V * Fintype.card F ^ (finrank F U + 1))

def admissible {n : ℕ} (y : Fin n → V) :
    (h : ℕ) → (Fin h → V) → States F V → States F V → Prop
  | 0, _, W, _ => ∀ i, y i ∈ W.dualCoannihilator
  | h+1, x, W, U => x 0 ∈ U.dualCoannihilator ∧
      admissible y h (fun i => x i.succ) (stepL A W (x 0)) (stepS A U (x 0))

def count (h n : ℕ) : ℕ :=
  ∑ x : Fin h → V, ∑ y : Fin n → V, if admissible A y h x R S then 1 else 0

def potential (h n : ℕ) :=
  n*finrank F R + h*n + h*finrank F S + A.width*(h.choose 2)

omit [Fintype F] in
theorem count_succ (h n : ℕ) : count A R S (h+1) n =
    ∑ z : V, if z ∈ S.dualCoannihilator then count A (stepL A R z) (stepS A S z) h n else 0 := by
  unfold count
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ => V)),Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : z ∈ S.dualCoannihilator <;> simp [admissible,hz,Fin.consEquiv]

theorem count_zero (n : ℕ) :
    count A R S 0 n * Fintype.card F ^ potential A R S 0 n = Fintype.card V ^ n := by
  have he : count A R S 0 n = Fintype.card R.dualCoannihilator ^ n := by
    let E : {y : Fin n → V // ∀ i, y i ∈ R.dualCoannihilator} ≃ (Fin n → R.dualCoannihilator) :=
      { toFun := fun y i => ⟨y.val i,y.property i⟩
        invFun := fun y => ⟨fun i => y i,fun i => (y i).property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    unfold count
    rw [Fintype.sum_unique]
    have h := Fintype.card_congr E
    rw [Fintype.card_subtype,card_filter,Fintype.card_fun,Fintype.card_fin] at h
    refine Eq.trans (sum_congr rfl fun i _ => ?_) h
    simp only [admissible]; congr 1
  rw [he,show potential A R S 0 n = finrank F R*n by simp [potential,mul_comm],pow_mul,
    ← mul_pow,Module.card_eq_pow_finrank (K := F) (V := R.dualCoannihilator),← pow_add,
    add_comm,Subspace.finrank_add_finrank_dualCoannihilator_eq,Module.card_eq_pow_finrank (K := F) (V := V)]

omit [Fintype F] in
theorem step_le (x : V) : finrank F (stepL A R x) ≤ finrank F R + 1 := by
  by_cases h : A.left x ∈ R
  · rw [stepL,sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem ..).mpr h)]
    omega
  exact (Submodule.finrank_sup_span_singleton h).le

omit [Fintype F] in
theorem step_le_two (x : V) : finrank F (stepS A S x) ≤ finrank F S + 2 := by
  have h := step_le A S x
  by_cases h' : A.right x ∈ stepL A S x
  · rw [stepS,sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem ..).mpr h')]
    omega
  rw [stepS,Submodule.finrank_sup_span_singleton h']
  omega

omit [Fintype F] in
theorem step_ge (x : V) (hl : A.left x ∉ S)
    (hr : ¬ (A.width = 2 ∧ A.right x ∈ stepL A S x)) :
    finrank F S + A.width ≤ finrank F (stepS A S x) := by
  have he := Submodule.finrank_sup_span_singleton hl
  have h := A.width_le
  by_cases hw : A.width = 2
  · rw [stepS,Submodule.finrank_sup_span_singleton (fun hx => hr ⟨hw,hx⟩),stepL,he,hw]
  have hle := Submodule.finrank_mono (show stepL A S x ≤ stepS A S x from le_sup_left)
  unfold stepL at hle
  omega

theorem bucket_bound {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f g : α → ℕ) (q p d N M : ℕ) (hq : 0 < q)
    (hcard : Fintype.card {x // P x} * q ^ d ≤ N)
    (hind : ∀ x, f x * q ^ g x ≤ M) (hstep : ∀ x, P x → p ≤ g x + d) :
    (∑ x, if P x then f x else 0) * q ^ p ≤ N*M := by
  rw [← sum_filter,sum_mul]
  refine le_trans (sum_le_sum (g := fun _ => q^d * M) (fun x hx => ?_)) ?_
  · calc
      _ ≤ f x * q ^ (g x + d) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (hstep x (mem_filter.mp hx).2))
      _ = q^d * (f x * q ^ g x) := by rw [pow_add]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (hind x)
  rw [sum_const,smul_eq_mul,← mul_assoc,← Fintype.card_subtype]
  exact Nat.mul_le_mul_right _ hcard

theorem state_bound {h n t : ℕ} (ha : bounded A t) (hrs : R ≤ S)
    (ht : n + 8*h + 4*finrank F S + 4 ≤ t) :
    count A R S h n * Fintype.card F ^ potential A R S h n ≤
      3^h * Fintype.card V^(h+n) := by
  induction h generalizing R S with
  | zero => simp [count_zero]
  | succ h ih =>
    let q := Fintype.card F
    let N := Fintype.card V
    let s := finrank F S
    let f (x : V) := count A (stepL A R x) (stepS A S x) h n
    let g (x : V) := potential A (stepL A R x) (stepS A S x) h n
    let P := potential A R S (h+1) n
    let M := 3^h * N^(h+n)
    have hq : 0 < q := Fintype.card_pos
    have hind (x : V) : f x * q ^ g x ≤ M := by
      refine ih _ _ (le_trans (show stepL A R x ≤ stepL A S x from sup_le_sup_right hrs _) le_sup_left) ?_
      have := step_le_two A S x
      omega
    have hL : Fintype.card {x // A.left x ∈ S} * q^(s+n+h*A.width) ≤ N := by
      have he : s+n+h*A.width+s ≤ t := by
        have := Nat.mul_le_mul_left h A.width_le
        unfold s
        omega
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hq s)
      rw [mul_assoc,← pow_add]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq he)).trans (ha.1 S)
    have hT : Fintype.card {x // A.width = 2 ∧ A.right x ∈ stepL A S x} *
        q^(s+h*A.width) ≤ N := by
      have he : s+h*A.width+(s+1) ≤ t/2 := by
        have := Nat.mul_le_mul_left h A.width_le
        unfold s
        omega
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hq (s+1))
      rw [mul_assoc,← pow_add]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq he)).trans (ha.2 S)
    let B (x : V) := A.left x ∈ S
    let T (x : V) := A.width = 2 ∧ A.right x ∈ stepL A S x
    let G (x : V) := x ∈ S.dualCoannihilator ∧ ¬ B x ∧ ¬ T x
    have hG : Fintype.card {x // G x} * q^s ≤ N := by
      have hle : Fintype.card {x // G x} ≤ Fintype.card S.dualCoannihilator :=
        Fintype.card_le_of_injective (fun x => ⟨x.val,x.property.1⟩)
          (fun _ _ e => Subtype.ext (congrArg (fun u : S.dualCoannihilator => u.val) e))
      refine le_trans (Nat.mul_le_mul_right _ hle) ?_
      unfold q s N
      rw [Module.card_eq_pow_finrank (K := F) (V := S.dualCoannihilator),← pow_add,
        add_comm,Subspace.finrank_add_finrank_dualCoannihilator_eq,
        Module.card_eq_pow_finrank (K := F) (V := V)]
    have hT' : Fintype.card {x // ¬ B x ∧ T x} * q^(s+h*A.width) ≤ N := by
      refine le_trans (Nat.mul_le_mul_right _ ?_) hT
      exact Fintype.card_le_of_injective (fun x => ⟨x.val,x.property.2⟩)
        (fun _ _ e => Subtype.ext (congrArg (fun u : {x : V // T x} => u.val) e))
    have hsub (x : V) : S ≤ stepS A S x := le_trans le_sup_left le_sup_left
    have hp' : P = n * finrank F R + h*n + n + h * s + A.width * h.choose 2 + s + h*A.width := by
      unfold P potential s
      rw [show (h+1).choose 2 = h + h.choose 2 by
        simpa using Nat.choose_succ_succ h 1]
      ring
    have htL := bucket_bound B f g q P _ N M hq hL hind (by
      intro x _
      have hr := Nat.mul_le_mul_left n (Submodule.finrank_mono
        (show R ≤ stepL A R x from le_sup_left))
      have hs := Nat.mul_le_mul_left h (Submodule.finrank_mono (hsub x))
      rw [hp']
      unfold g potential s
      omega)
    have hrx (x : V) (hx : ¬ B x) : finrank F (stepL A R x) = finrank F R + 1 :=
      Submodule.finrank_sup_span_singleton (fun h => hx (hrs h))
    have htT := bucket_bound (fun x => ¬ B x ∧ T x) f g q P _ N M hq hT' hind (by
      intro x hx
      have hs := Nat.mul_le_mul_left h (Submodule.finrank_mono (hsub x))
      rw [hp']
      unfold g potential s
      rw [hrx x hx.1,Nat.mul_add,mul_one]
      omega)
    have htG := bucket_bound G f g q P _ N M hq hG hind (by
      intro x hx
      have hs := Nat.mul_le_mul_left h (step_ge A S x hx.2.1 hx.2.2)
      rw [Nat.mul_add] at hs
      rw [hp']
      unfold g potential s
      rw [hrx x hx.2.1,Nat.mul_add,mul_one]
      omega)
    rw [count_succ]
    refine le_trans ?_ (le_trans (Nat.add_le_add (Nat.add_le_add htL htT) htG) ?_)
    · rw [← add_mul,← add_mul,← sum_add_distrib,← sum_add_distrib]
      refine Nat.mul_le_mul_right _ (sum_le_sum fun x _ => ?_)
      by_cases hb : B x
      · simp [hb,G,f]
        split <;> omega
      by_cases hx : T x
      · simp [hb,hx,G,f]
        split <;> omega
      simp [hb,hx,G,f]
    · unfold M N
      rw [show h+1+n = h+n+1 by omega,pow_succ,pow_succ]
      exact le_of_eq (by ring)

omit [Fintype F] [Fintype V] in
theorem add_annihilator (x : V) (φ : Dual F V) (hx : x ∈ S.dualCoannihilator)
    (h : φ x = 0) : x ∈ (S ⊔ Submodule.span F {φ}).dualCoannihilator := by
  apply (Submodule.mem_dualCoannihilator x).mpr
  intro ψ hψ
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hψ
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [LinearMap.add_apply,LinearMap.smul_apply,h,smul_zero,add_zero]
  exact (Submodule.mem_dualCoannihilator x).mp hx _ hu

omit [Fintype F] [Fintype V] in
theorem accept {n h : ℕ} (x : Fin h → V) (y : Fin n → V)
    (hx : ∀ i, x i ∈ S.dualCoannihilator) (hy : ∀ i, y i ∈ R.dualCoannihilator)
    (hxy : ∀ i j, A.left (x i) (y j) = 0)
    (hxx : ∀ i j, A.left (x i) (x j) = 0)
    (hxx' : ∀ i j, A.right (x i) (x j) = 0) : admissible A y h x R S := by
  induction h generalizing R S with
  | zero => exact hy
  | succ h ih =>
    refine ⟨hx 0,ih _ _ _ ?_ ?_ (fun i => hxy i.succ)
      (fun i j => hxx i.succ j.succ) (fun i j => hxx' i.succ j.succ)⟩
    · exact fun i => add_annihilator _ _ _
        (add_annihilator _ _ _ (hx i.succ) (hxx 0 i.succ)) (hxx' 0 i.succ)
    exact fun i => add_annihilator _ _ _ (hy i) (hxy 0 i)

theorem row_bound {h n t : ℕ} (ha : bounded A t) (ht : n + 8*h + 4 ≤ t) :
    count A ⊥ ⊥ h n * Fintype.card F ^ (h*n+A.width*(h.choose 2)) ≤
      3^h * Fintype.card V^(h+n) := by
  simpa only [potential,finrank_bot,mul_zero,zero_add,add_zero] using
    state_bound A ⊥ ⊥ (h := h) (n := n) ha le_rfl (by simpa using ht)
end
end InfoTheory.PaperProofs.DivisibleMonomialHull.Exposure

namespace InfoTheory.PaperProofs.DivisibleMonomialHull.Exposure
open Finset Module
noncomputable section
open scoped Classical
variable {F B V : Type*} [Field F] [Fintype F] [AddCommGroup B] [Module F B] [Fintype B]
  [AddCommGroup V] [Fintype V] {t : ℕ}

theorem translate_bound {J : Type*} [Fintype J] (P : V → Prop) (f : J → V) (M : ℕ)
    (h : ∀ x, Fintype.card {j // P (x + f j)} ≤ M) :
    Fintype.card {x // P x} * Fintype.card J ≤ Fintype.card V * M := by
  have hf (j : J) : ∑ x, (if P (x + f j) then 1 else 0 : ℕ) = Fintype.card {x // P x} := by
    rw [Fintype.card_subtype,card_filter]
    exact Equiv.sum_comp (Equiv.addRight (f j)) (fun x => if P x then 1 else 0)
  have hg (x : V) : ∑ j, (if P (x + f j) then 1 else 0 : ℕ) ≤ M := by
    have hh := h x
    rwa [Fintype.card_subtype,card_filter] at hh
  have H := sum_le_sum (s := univ) (fun x _ => hg x)
  rw [sum_comm] at H
  simpa only [hf,sum_const,smul_eq_mul,card_univ,mul_comm (Fintype.card J)] using H

theorem union_cost {J X : Type*} [Fintype J] [Fintype X] (P : X → Prop) [DecidablePred P]
    (Q : J → X → Prop) (q N : ℕ)
    (h : ∀ x, P x → ∃ j, Q j x) (hQ : ∀ j, Fintype.card {x // Q j x} * q ≤ N) :
    Fintype.card {x // P x} * q ≤ N * Fintype.card J := by
  have hh (x : X) : (if P x then 1 else 0 : ℕ) ≤ ∑ j, (if Q j x then 1 else 0 : ℕ) := by
    split
    next hp =>
      obtain ⟨j,hj⟩ := h x hp
      have hr := single_le_sum (s := univ) (f := fun j => if Q j x then 1 else (0:ℕ))
        (fun _ _ => Nat.zero_le _) (mem_univ j)
      simpa [hj] using hr
    omega
  rw [Fintype.card_subtype,card_filter]
  refine (Nat.mul_le_mul_right _ (sum_le_sum fun x _ => hh x)).trans ?_
  rw [sum_comm,sum_mul]
  have hu (j : J) : (∑ x, (if Q j x then 1 else 0 : ℕ))*q ≤ N := by
    have h' := hQ j
    rwa [Fintype.card_subtype,card_filter] at h'
  simpa only [sum_const,smul_eq_mul,card_univ,mul_comm (Fintype.card J)] using
    sum_le_sum (s := univ) (fun j _ => hu j)

omit [Fintype F] in
theorem root_embed (σ : F ≃+* F) (c : F) :
    Nonempty ({z : F // σ z = c*z} ↪ fixed σ) := by
  by_cases h : ∃ z : F, z ≠ 0 ∧ σ z = c*z
  · obtain ⟨r,hr,hσ⟩ := h
    have hc : c ≠ 0 := by
      intro h
      rw [h,zero_mul] at hσ
      exact hr ((map_eq_zero σ).mp hσ)
    refine ⟨⟨fun z => ⟨z.val/r,?_⟩,fun z w e => ?_⟩⟩
    · change σ (z.val/r) = z.val/r
      rw [map_div₀,z.property,hσ,mul_div_mul_left _ _ hc]
    exact Subtype.ext ((div_left_inj₀ hr).mp (congrArg (fun u : fixed σ => u.val) e))
  push Not at h
  have hz (x : {z : F // σ z = c*z}) : x.val = 0 := by_contra fun hh => h x hh x.property
  exact ⟨⟨fun _ => 0,fun x y _ => Subtype.ext ((hz x).trans (hz y).symm)⟩⟩

theorem fixed_sq (σ : F ≃+* F) (h : ¬ ∀ z, σ z = z) :
    Fintype.card (fixed σ)^2 ≤ Fintype.card F := by
  have hlt : Fintype.card (fixed σ) < Fintype.card F := by
    apply Fintype.card_lt_of_injective_not_surjective (fun x : fixed σ => x.val) Subtype.val_injective
    exact fun hs => h fun z => by obtain ⟨x,rfl⟩ := hs z; exact x.property
  have hq := Module.card_eq_pow_finrank (K := fixed σ) (V := F)
  have hd : 2 ≤ finrank (fixed σ) F := by
    have hpos := finrank_pos (R := fixed σ) (M := F)
    by_contra! he
    rw [show finrank (fixed σ) F = 1 by omega,pow_one] at hq
    omega
  exact (Nat.pow_le_pow_right Fintype.card_pos hd).trans_eq hq.symm

theorem pair_count_bound (σ : F ≃+* F) (P : (Fin t → F) → Prop)
    (c : Fin t → F) (hp : ∀ x y, P x → P y → ∀ i, σ (x i-y i) = c i*(x i-y i)) :
    Fintype.card {x // P x} ≤ Fintype.card (fixed σ)^t := by
  by_cases hn : ∃ x, P x
  · obtain ⟨x,hx⟩ := hn
    let E (i : Fin t) := (root_embed σ (c i)).some
    let f (y : {x // P x}) (i : Fin t) := E i ⟨y.val i - x i,hp _ _ y.property hx i⟩
    have hi : Function.Injective f := by
      intro y z e
      refine Subtype.ext (funext fun i => (sub_left_inj (a := x i)).mp ?_)
      exact congrArg Subtype.val ((E i).injective (congrFun e i))
    simpa only [Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective f hi
  let : IsEmpty {x // P x} := ⟨fun x => hn ⟨x.val,x.property⟩⟩
  simp

/-- A nonzero sesquilinear form as a function. Distinct forms, not scalings,
contribute to the base of the union bound. -/
structure Seed (σ : F ≃+* F) (g : B → B → F) : Prop where
  add₁ : ∀ x y z, g (x+y) z = g x z + g y z
  add₂ : ∀ x y z, g x (y+z) = g x y + g x z
  mul₁ : ∀ a : F, ∀ x y, g (a • x) y = a*g x y
  mul₂ : ∀ a : F, ∀ x y, g x (a • y) = σ a*g x y
  nz : ∃ x y, g x y ≠ 0

variable {σ : F ≃+* F} {g : Fin t → B → B → F} (s : ∀ i, Seed σ (g i))

def joint (g : Fin t → B → B → F) (x y : Fin t → B) := ∑ i, g i (x i) (y i)

def width (σ : F ≃+* F) := if ∀ z, σ (σ z) = z then 1 else 2

def tests (s : ∀ i, Seed σ (g i)) : Tests F (Fin t → B) where
  left x :=
    { toFun := fun y => σ.symm (joint g x y)
      map_add' := fun y z => by
        simp only [joint,Pi.add_apply,fun i => (s i).add₂,sum_add_distrib,map_add]
      map_smul' := fun a y => by
        simp only [joint,Pi.smul_apply,fun i => (s i).mul₂,← mul_sum,map_mul,
          RingEquiv.symm_apply_apply,RingHom.id_apply,smul_eq_mul] }
  right x :=
    { toFun := fun y => if width σ = 2 then joint g y x else 0
      map_add' := fun y z => by
        by_cases hw : width σ = 2 <;>
          simp [joint,hw,fun i => (s i).add₁,sum_add_distrib]
      map_smul' := fun a y => by
        by_cases hw : width σ = 2 <;>
          simp [joint,hw,fun i => (s i).mul₁,← mul_sum] }
  width := width σ
  width_le := by unfold width; split <;> decide

include s
omit [Fintype B] in
theorem left_at (x : Fin t → B) (i : Fin t) (y : B) :
    (tests s).left x (Pi.single i y) = σ.symm (g i (x i) y) := by
  change σ.symm (joint g x (Pi.single i y)) = _
  unfold joint
  rw [sum_eq_single_of_mem i (mem_univ _),Pi.single_eq_same]
  intro j _ hji
  rw [Pi.single_eq_of_ne hji]
  simpa using (s j).mul₂ 0 (x j) y

omit [Fintype B] in
theorem right_at (hw : width σ = 2) (x : Fin t → B) (i : Fin t) (y : B) :
    (tests s).right x (Pi.single i y) = g i y (x i) := by
  change (if width σ = 2 then joint g (Pi.single i y) x else 0) = _
  rw [ite_eq_left hw]
  unfold joint
  rw [sum_eq_single_of_mem i (mem_univ _),Pi.single_eq_same]
  intro j _ hji
  rw [Pi.single_eq_of_ne hji]
  simpa using (s j).mul₁ 0 y (x j)

theorem left_fiber (a : Dual F (Fin t → B)) :
    Fintype.card {x // (tests s).left x = a} * Fintype.card F^t ≤ Fintype.card (Fin t → B) := by
  choose u v h using fun i => (s i).nz
  let T (z : Fin t → F) (i : Fin t) := z i • u i
  have H (x : Fin t → B) : Fintype.card {z // (tests s).left (x + T z) = a} ≤ 1 := by
    apply Fintype.card_le_one_iff.mpr
    intro y z
    refine Subtype.ext (funext fun i => ?_)
    have hh := LinearMap.congr_fun (y.property.trans z.property.symm) (Pi.single i (v i))
    rw [left_at s,left_at s,σ.symm.injective.eq_iff] at hh
    simp only [T,Pi.add_apply,(s i).add₁,(s i).mul₁,add_right_inj] at hh
    exact mul_right_cancel₀ (h i) hh
  simpa only [Fintype.card_fun,Fintype.card_fin,mul_one] using
    translate_bound (fun x => (tests s).left x = a) T 1 H

theorem pair_fiber (hw : width σ = 2) (a : Dual F (Fin t → B)) (k : F) :
    Fintype.card {x // (tests s).right x = a + k • (tests s).left x} *
      Fintype.card F^(t/2) ≤ Fintype.card (Fin t → B) := by
  choose u v h using fun i => (s i).nz
  let T (z : Fin t → F) (i : Fin t) := z i • v i
  let τ := σ.trans σ
  let K := fixed τ
  let c (i : Fin t) := (σ k * g i (v i) (u i)) / σ (g i (u i) (v i))
  let P (x : Fin t → B) := (tests s).right x = a + k • (tests s).left x
  have H (x : Fin t → B) : Fintype.card {z // P (x + T z)} ≤ Fintype.card K^t := by
    apply pair_count_bound τ _ c
    intro y z hy hz i
    have he (w : Fin t → F) (hh : P (x + T w)) :
        σ (g i (u i) (x i)) + τ (w i)*σ (g i (u i) (v i)) =
        σ (a (Pi.single i (u i))) + σ k * (g i (x i) (u i)+w i*g i (v i) (u i)) := by
      have H' := congrArg σ (LinearMap.congr_fun hh (Pi.single i (u i)))
      rw [right_at s hw,LinearMap.add_apply,LinearMap.smul_apply,left_at s,
        smul_eq_mul,map_add,map_mul,RingEquiv.apply_symm_apply] at H'
      simpa only [T,Pi.add_apply,(s i).add₂,(s i).mul₂,(s i).add₁,(s i).mul₁,
        map_add,map_mul,τ,RingEquiv.trans_apply] using H'
    rw [map_sub,show c i = (σ k * g i (v i) (u i)) / σ (g i (u i) (v i)) from rfl,div_mul_eq_mul_div,
      eq_div_iff ((map_ne_zero σ).mpr (h i))]
    linear_combination he y hy - he z hz
  have hτ : ¬ ∀ z, τ z = z := by
    intro hτ
    have h1 : width σ = 1 := ite_eq_left hτ
    omega
  have hsq := fixed_sq τ hτ
  have hq : Fintype.card K^t * Fintype.card F^(t/2) ≤ Fintype.card F^t := by
    apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    rw [mul_pow,pow_right_comm (Fintype.card K),← pow_mul (Fintype.card F),← pow_mul (Fintype.card F)]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left hsq t)
      (Nat.pow_le_pow_right Fintype.card_pos (show t/2*2 ≤ t by omega))).trans_eq
        (by rw [← pow_add]; congr 1; omega)
  have hc := translate_bound P T _ H
  rw [Fintype.card_fun,Fintype.card_fin] at hc
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Fintype.card_pos (α := F)) t)
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ hc).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hq)

omit s in
theorem bounded_of_fibers [Module F V] (A : Tests F V)
    (hl : ∀ a, Fintype.card {x // A.left x = a} * Fintype.card F^t ≤ Fintype.card V)
    (hr : A.width = 2 → ∀ a (k : F), Fintype.card {x // A.right x = a + k • A.left x} *
      Fintype.card F^(t/2) ≤ Fintype.card V) : bounded A t := by
  let : Finite (Dual F V) := Finite.of_injective (fun f : Dual F V => (f : V → F))
    (fun _ _ h => LinearMap.ext (congrFun h))
  constructor
  · intro U
    let := Fintype.ofFinite U
    rw [← Module.card_eq_pow_finrank (K := F) (V := U)]
    exact union_cost _ (fun a : U => fun x => A.left x = a.val) _ _
      (fun x hx => ⟨⟨_,hx⟩,rfl⟩) (fun _ => hl _)
  intro U
  let := Fintype.ofFinite U
  by_cases hw : A.width = 2
  · rw [pow_succ,← Module.card_eq_pow_finrank (K := F) (V := U),← Fintype.card_prod]
    refine union_cost (fun x => A.width = 2 ∧ A.right x ∈ stepL A U x) (fun a : U × F => fun x =>
      A.right x = a.1.val + a.2 • A.left x) _ _ ?_ (fun _ => hr hw _ _)
    intro x hx
    obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp hx.2
    obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨(⟨y,hy⟩,k),e.symm⟩
  let : IsEmpty {x // A.width = 2 ∧ A.right x ∈ stepL A U x} :=
    ⟨fun x => hw x.property.1⟩
  simp

theorem tests_bounded : bounded (tests s) t :=
  bounded_of_fibers _ (left_fiber s) (pair_fiber s)
end
end InfoTheory.PaperProofs.DivisibleMonomialHull.Exposure

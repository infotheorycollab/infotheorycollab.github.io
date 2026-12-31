module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Bruhat

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Polynomial Finset Module
variable {F : Type*} [Field F] [Fintype F] {q t : ℕ}

theorem swap_complement (hq : 0 < q) {z : ℕ} (hz : z < q*q) :
    swap q (q*q-1-z) = q*q-1-swap q z := by
  have hu := (Nat.div_lt_iff_lt_mul hq).mpr hz
  have hv := Nat.mod_lt z hq
  have hs := swap_lt hq hz
  let u := q-1-z/q
  let v := q-1-z%q
  have hu' : u + z/q + 1 = q := by unfold u; omega
  have hv' : v + z%q + 1 = q := by unfold v; omega
  have he : q*q-1-z = v + q*u := by
    have hm := congrArg (q * ·) hu'
    simp only [Nat.mul_add, Nat.mul_one] at hm
    have := Nat.mod_add_div z q
    omega
  rw [he, swap, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (show v < q by omega),
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show v < q by omega)]
  have hm := congrArg (q * ·) hv'
  simp only [Nat.mul_add, Nat.mul_one] at hm
  unfold swap at *
  omega

/-- The first and second coordinates are individually injective. The universal
vertex also satisfies the cross conditions since swap(0)=0 and the two
off-diagonal inequalities hold for our chosen witnesses. -/
structure Clique (q k L U : ℕ) (full : Bool) (B : Finset (ℕ × ℕ)) : Prop where
  box : ∀ p ∈ B, (p.1 < L ∧ k ≤ p.2 ∧ p.2 < U) ∨ (full = true ∧ p = (k-1,k-1))
  fst : Set.InjOn (fun p : ℕ × ℕ => p.1) ↑B
  snd : Set.InjOn (fun p : ℕ × ℕ => p.2) ↑B
  cross : ∀ p ∈ B, ∀ r ∈ B, p.2-r.1 ≤ swap q (r.2-p.1)

namespace Data
variable (D : Data F q t)

def pair (f : F[X]) := (f.natDegree, q*q-1-(D.phi f).natDegree)

theorem cross {f g : F[X]} (hf : D.Minimal f) (hg : D.Minimal g) :
    (D.pair f).2 - (D.pair g).1 ≤ swap q ((D.pair g).2 - (D.pair f).1) := by
  have h := D.digit_degree hf.1 hg.1 hf.2.1 hg.2.1
  have h1 := D.product_lt hf.1 hg.1
  rw [natDegree_mul hf.2.1 (D.phi_ne hg.1.1 hg.2.1)] at h1
  simp only [pair]
  rw [Nat.sub_sub (q*q-1) (D.phi g).natDegree f.natDegree, Nat.add_comm (D.phi g).natDegree, swap_complement D.pos h1]
  omega

theorem full_box {f : F[X]} (hf : D.Minimal f) (ha : D.a ≠ 0) :
    ((D.pair f).1 < t ∧ t+1 ≤ (D.pair f).2 ∧ (D.pair f).2 < q*q) ∨
    D.pair f = (t,t) := by
  obtain ⟨hd,he⟩ := (D.hull_iff hf.1.1).mp hf.1
  have hn := D.phi_ne hf.1.1 hf.2.1
  have hq := Nat.mul_pos D.pos D.pos
  have hbound := D.bound
  have hft := hf.1.1
  simp only [pair, Prod.mk.injEq]
  by_cases h : f.natDegree = t
  · right
    have hne : (D.phi f).coeff (q*q-1-t) ≠ 0 := by
      rw [he, show f.coeff t = f.leadingCoeff by rw [← h, coeff_natDegree]]
      exact mul_ne_zero ha (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf.2.1))
    have : ¬ (D.phi f).natDegree < q*q-1-t :=
      fun e => hne (coeff_eq_zero_of_natDegree_lt e)
    omega
  · left
    rw [coeff_eq_zero_of_natDegree_lt (show f.natDegree < t by omega),
      zero_pow D.pos.ne', mul_zero] at he
    have : (D.phi f).natDegree ≠ q*q-1-t := by
      intro h'
      rw [← h', coeff_natDegree] at he
      exact leadingCoeff_ne_zero.mpr hn he
    omega

theorem clique (L U : ℕ) (full : Bool)
    (hb : ∀ f, D.Minimal f →
      ((D.pair f).1 < L ∧ t+1 ≤ (D.pair f).2 ∧ (D.pair f).2 < U) ∨
        (full = true ∧ D.pair f = (t,t))) :
    ∃ B : Finset (ℕ × ℕ), B.card = finrank F D.hull ∧ Clique q (t+1) L U full B := by
  classical
  obtain ⟨A,hA,hm,hd,he⟩ := D.representatives
  have hinj : Set.InjOn D.pair ↑A := by
    intro f hf g hg e
    exact hd hf hg (congrArg Prod.fst e)
  refine ⟨A.image D.pair, (card_image_of_injOn hinj).trans hA, ⟨?_,?_,?_,?_⟩⟩
  · intro p hp
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hp
    exact hb _ (hm _ hf)
  · intro p hp r hr e
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hp
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hr
    exact congrArg D.pair (hd hf hg e)
  · intro p hp r hr e
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hp
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hr
    apply congrArg D.pair
    apply he hf hg
    have h1 := D.phi_lt f
    have h2 := D.phi_lt g
    simp only [pair] at e
    change (D.phi f).natDegree = (D.phi g).natDegree
    omega
  · intro p hp r hr
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hp
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hr
    exact D.cross (hm _ hf) (hm _ hg)

theorem full_clique (ha : D.a ≠ 0) :
    ∃ B : Finset (ℕ × ℕ), B.card = finrank F D.hull ∧ Clique q (t+1) t (q*q) true B := by
  apply D.clique
  intro f hf
  exact (D.full_box hf ha).imp_right fun e => ⟨rfl,e⟩

theorem affine_clique (ha : D.a = 0) (hs : t+1 < D.S.card) :
    ∃ B : Finset (ℕ × ℕ), B.card = finrank F D.hull ∧
      Clique q (t+1) (t+1) D.S.card false B := by
  apply D.clique
  intro f hf
  left
  obtain ⟨h1,h2⟩ := D.subfull hf.1 hf.2.1 ha (by omega)
  have h3 := hf.1.1
  have h4 := card_le_univ D.S
  rw [D.card] at h4
  simp only [pair]
  omega
end Data
end InfoTheory.PaperProofs.MaximalHermitianHullMds

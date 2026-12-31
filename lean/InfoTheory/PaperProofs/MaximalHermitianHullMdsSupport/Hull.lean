module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Moments
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.DigitSwap

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Polynomial Finset
variable {F : Type*} [Field F] [Fintype F] {q t : ℕ}

/-- Finite weights, extended by zero, and weight at infinity. The message
dimension is t+1. The support can be unnormalized. -/
structure Data (F : Type*) [Field F] [Fintype F] (q t : ℕ) where
  card : Fintype.card F = q*q
  frob : F →+* F
  power : ∀ x, frob x = x^q
  S : Finset F
  w : F → F
  a : F
  support : ∀ x, w x ≠ 0 ↔ x ∈ S
  fixed : ∀ x, w x ^ q = w x
  infFixed : a ^ q = a
  size : t < S.card

namespace Data
variable (D : Data F q t)
include D
open scoped Classical

theorem pos : 0 < q := by
  have h := Fintype.card_pos (α := F)
  rw [D.card] at h
  exact Nat.pos_of_ne_zero fun e => by simp [e] at h

theorem bound : t ≤ q*q-1 := by
  have h := D.size.trans_le (card_le_univ _)
  rw [D.card] at h
  omega

theorem card' : Fintype.card F = q*q-1+1 :=
  D.card.trans (Nat.sub_add_cancel (Nat.mul_pos D.pos D.pos)).symm

def phi (f : F[X]) : F[X] :=
  Lagrange.interpolate univ id fun x => D.w x * (f.eval x)^q

theorem phi_eval (f : F[X]) (x : F) : (D.phi f).eval x = D.w x * (f.eval x)^q :=
  Lagrange.eval_interpolate_at_node (fun y => D.w y * (f.eval y)^q)
    (v := id) (Set.injOn_id _) (mem_univ x)

theorem phi_lt (f : F[X]) : (D.phi f).natDegree < q*q := by
  by_cases h : D.phi f = 0
  · simpa [h] using Nat.mul_pos D.pos D.pos
  rw [natDegree_lt_iff_degree_lt h, ← D.card, ← card_univ]
  exact Lagrange.degree_interpolate_lt _ (Set.injOn_id _)

theorem phi_add (f g : F[X]) : D.phi (f+g) = D.phi f + D.phi g := by
  unfold phi
  rw [← map_add]
  congr 1
  funext x
  simp only [Pi.add_apply, eval_add, ← D.power, map_add, mul_add]

theorem phi_smul (c : F) (f : F[X]) : D.phi (c • f) = c^q • D.phi f := by
  unfold phi
  rw [← map_smul]
  congr 1
  funext x
  simp only [Pi.smul_apply, eval_smul, smul_eq_mul, mul_pow, mul_left_comm]

theorem phi_inj {f g : F[X]} (hf : f.natDegree ≤ t) (hg : g.natDegree ≤ t)
    (he : D.phi f = D.phi g) : f = g := by
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ D.S _ ((max_le hf hg).trans_lt D.size)
  intro x hx
  have e := congrArg (eval x) he
  rw [phi_eval, phi_eval, ← D.power, ← D.power] at e
  exact D.frob.injective (mul_left_cancel₀ ((D.support x).mpr hx) e)

theorem phi_ne {f : F[X]} (hf : f.natDegree ≤ t) (hn : f ≠ 0) : D.phi f ≠ 0 := by
  intro he
  apply hn
  apply D.phi_inj hf (by simp)
  rw [he]
  have h := D.phi_smul 0 f
  simpa [zero_pow D.pos.ne'] using h.symm

/-- The orthogonality tests against the t+1 generator rows. -/
def test (f : F[X]) (j : ℕ) : F :=
  (∑ x : F, D.w x * f.eval x * (x^j)^q) +
    if j = t then D.a * f.coeff t else 0

def InHull (f : F[X]) : Prop := f.natDegree ≤ t ∧ ∀ j ≤ t, D.test f j = 0

theorem test_frob (f : F[X]) (j : ℕ) :
    D.frob (D.test f j) = (∑ x : F, (D.phi f).eval x * x^j) +
      if j = t then D.a * f.coeff t ^ q else 0 := by
  rw [test, map_add, map_sum]
  congr 1
  · apply sum_congr rfl
    intro x _
    have he : ((x^j)^q)^q = x^j := by rw [← pow_mul, ← D.card, FiniteField.pow_card]
    rw [D.power, mul_pow, mul_pow, he, D.fixed, phi_eval]
  · split
    · rw [D.power, mul_pow, D.infFixed]
    · exact map_zero _

theorem hull_iff {f : F[X]} (hf : f.natDegree ≤ t) :
    D.InHull f ↔ (D.phi f).natDegree ≤ q*q-1-t ∧
      (D.phi f).coeff (q*q-1-t) = D.a * f.coeff t ^ q := by
  rw [← moments_iff D.card' D.bound (Nat.le_sub_one_of_lt (D.phi_lt f)), InHull,
    and_iff_right hf]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  rw [← test_frob, map_eq_zero_iff D.frob D.frob.injective]

theorem omitted [DecidableEq F] (f : F[X]) : Lagrange.nodal (univ \ D.S) id ∣ D.phi f := by
  by_cases h : D.phi f = 0
  · rw [h]; exact dvd_zero _
  apply (Multiset.prod_X_sub_C_dvd_iff_le_roots h (univ \ D.S).val).mpr
  apply (Multiset.le_iff_subset (univ \ D.S).nodup).mpr
  intro x hx
  have hw : D.w x = 0 := by
    by_contra he
    exact (mem_sdiff.mp (show x ∈ univ \ D.S from hx)).2 ((D.support x).mp he)
  rw [mem_roots h, IsRoot, phi_eval, hw, zero_mul]



def Witness (f g : F[X]) : Prop :=
  g.natDegree ≤ q*q-1-t ∧ (∀ x, g.eval x = D.w x * f.eval x ^ q) ∧
  g.coeff (q*q-1-t) = D.a * f.coeff t ^ q

theorem unique {f g : F[X]} (hg : D.Witness f g) : g = D.phi f := by
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := id) Function.injective_id
  · intro x; exact (hg.2.1 x).trans (D.phi_eval f x).symm
  · rw [D.card]
    have h := hg.1
    have := Nat.mul_pos D.pos D.pos
    exact max_lt (by omega) (D.phi_lt _)

theorem characterization {f : F[X]} (hf : f.natDegree ≤ t) :
    D.InHull f ↔ ∃! g, D.Witness f g := by
  rw [D.hull_iff hf]
  constructor
  · rintro ⟨hd, he⟩
    exact ⟨D.phi f, ⟨hd, D.phi_eval f, he⟩, fun _ h => D.unique h⟩
  · rintro ⟨g, hg, _⟩
    rw [← D.unique hg]
    exact ⟨hg.1, hg.2.2⟩

theorem subfull {f : F[X]} (h : D.InHull f) (hn : f ≠ 0)
    (ha : D.a = 0) (hs : t+1 ≤ D.S.card-1) :
    q*q-D.S.card ≤ (D.phi f).natDegree ∧ (D.phi f).natDegree ≤ q*q-1-(t+1) := by
  classical
  have hs' := card_le_univ D.S
  rw [D.card] at hs'
  constructor
  · have he := natDegree_le_of_dvd (D.omitted f) (D.phi_ne h.1 hn)
    rw [Lagrange.natDegree_nodal, card_sdiff_of_subset (subset_univ _), card_univ, D.card] at he
    exact he
  · obtain ⟨hd, he⟩ := (D.hull_iff h.1).mp h
    rw [ha, zero_mul] at he
    rw [← Nat.sub_sub]
    exact drop_degree (by omega) hd he

theorem product_lt {f g : F[X]} (hf : D.InHull f) (hg : D.InHull g) :
    (f * D.phi g).natDegree < q*q := by
  have he := ((D.hull_iff hg.1).mp hg).1
  have hd := hf.1
  have := D.bound
  have := Nat.mul_pos D.pos D.pos
  exact natDegree_mul_le.trans_lt (by omega)

theorem conjugate {f g : F[X]} (hf : D.InHull f) (hg : D.InHull g) :
    twisted q (f * D.phi g) = g * D.phi f :=
  product_conjugate D.pos D.card D.frob D.power _ _ _ _ D.w D.fixed
    (D.phi_eval f) (D.phi_eval g) (D.product_lt hf hg) (D.product_lt hg hf)

theorem digit_coeff {f g : F[X]} (hf : D.InHull f) (hg : D.InHull g)
    {u v : ℕ} (hu : u < q) (hv : v < q) :
    (g * D.phi f).coeff (v*q+u) = (f * D.phi g).coeff (u*q+v) ^ q := by
  have hn : u*q+v < q*q := by
    have h := Nat.mul_le_mul_right q hu
    rw [Nat.succ_mul] at h
    omega
  have hs : swap q (u*q+v) = v*q+u := by
    rw [swap, Nat.add_comm (u*q), Nat.add_mul_div_right _ _ D.pos,
      Nat.div_eq_of_lt hv, zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv,
      Nat.mul_comm q, Nat.add_comm]
  rw [← D.conjugate hf hg, ← hs, coeff_swap D.pos hn]

theorem digit_degree {f g : F[X]} (hf : D.InHull f) (hg : D.InHull g)
    (hf' : f ≠ 0) (hg' : g ≠ 0) :
    swap q (f.natDegree + (D.phi g).natDegree) ≤ g.natDegree + (D.phi f).natDegree := by
  have hn := D.phi_ne hg.1 hg'
  have h := degree_swap D.pos (D.product_lt hf hg) (mul_ne_zero hf' hn) (D.conjugate hf hg)
  rw [natDegree_mul hf' hn] at h
  exact h.trans natDegree_mul_le

end Data
end InfoTheory.PaperProofs.MaximalHermitianHullMds

module
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Range

@[expose] public section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Finset
variable {q L u x a : ℕ}

def cap (q L u : ℕ) := L/q*u + min u (L%q)

def psi (q L x : ℕ) :=
  if x ≤ (L/q+1)*(L%q) then x ⌈/⌉ (L/q+1)
  else L%q + ((x - (L/q+1)*(L%q)) ⌈/⌉ (L/q))

theorem psi_le (hq : 0 < q) (hl : q ≤ L) (hx : x ≤ cap q L u) :
    psi q L x ≤ u := by
  have hm : 0 < L/q := Nat.div_pos hl hq
  unfold cap at hx
  unfold psi
  split
  · rw [ceilDiv_le_iff_le_mul (by omega : 0 < L/q+1), Nat.add_mul, one_mul]
    omega
  · rename_i he
    rw [Nat.add_mul, one_mul] at he
    have hr : L%q ≤ u := by
      by_contra! h
      have := Nat.mul_le_mul_left (L/q) h.le
      omega
    rw [Nat.add_mul, one_mul, Nat.add_comm (L%q), ← Nat.le_sub_iff_add_le hr,
      ceilDiv_le_iff_le_mul hm, Nat.mul_sub]
    omega

theorem occupancy {α : Type*} (A : Finset α) (f : α → ℕ)
    (hi : Set.InjOn f ↑A)
    (hb : ∀ i ∈ A, a ≤ f i ∧ f i < a+L) :
    A.card ≤ cap q L (A.image fun i => f i % q).card := by
  let R := A.image fun i => f i % q
  let d := fun i => (f i-a)/q
  let B := A.filter fun i => d i < L/q
  let C := A.filter fun i => ¬ d i < L/q
  have hsum : B.card + C.card = A.card := card_filter_add_card_filter_not (s := A) (fun i => d i < L/q)
  have hd : ∀ i ∈ C, d i = L/q := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    exact le_antisymm (Nat.div_le_div_right (show f i-a ≤ L by
      have := hb i h1; omega)) (le_of_not_gt h2)
  have hinj : ∀ i ∈ A, ∀ j ∈ A, d i = d j → f i % q = f j % q → i = j := by
    intro i hi' j hj' h1 h2
    have hai := (hb i hi').1
    have haj := (hb j hj').1
    have h3 : (f i-a)%q = (f j-a)%q := Nat.ModEq.sub_right hai haj h2
    have h4 := Nat.mod_add_div (f i-a) q
    have h5 := Nat.mod_add_div (f j-a) q
    change (f i-a)/q = (f j-a)/q at h1
    rw [h1,h3] at h4
    apply hi hi' hj'
    omega
  have hB : B.card ≤ L/q*R.card := by
    rw [← card_range (L/q), ← card_product]
    apply card_le_card_of_injOn (fun i => (d i, f i % q))
    · intro i hi'
      obtain ⟨h1,h2⟩ := mem_filter.mp hi'
      exact mem_product.mpr ⟨mem_range.mpr h2, mem_image_of_mem _ h1⟩
    · intro i hi' j hj' he
      exact hinj i (mem_filter.mp hi').1 j (mem_filter.mp hj').1
        (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hC : C.card ≤ R.card := by
    apply card_le_card_of_injOn (fun i => f i % q)
    · exact fun i hi' => mem_image_of_mem _ (mem_filter.mp hi').1
    · intro i hi' j hj' he
      exact hinj i (mem_filter.mp hi').1 j (mem_filter.mp hj').1
        ((hd i hi').trans (hd j hj').symm) he
  have hD : C.card ≤ L%q := by
    rw [← card_range (L%q)]
    apply card_le_card_of_injOn (fun i => (f i-a)%q)
    · intro i hi'
      have h := Nat.mod_add_div (f i-a) q
      rw [show (f i-a)/q = L/q from hd i hi'] at h
      have := hb i (mem_filter.mp hi').1
      have := Nat.mod_add_div L q
      apply mem_range.mpr
      change (f i-a)%q < L%q
      omega
    · intro i hi' j hj' he
      have h := Nat.mod_add_div (f i-a) q
      have h' := Nat.mod_add_div (f j-a) q
      change (f i-a)%q = (f j-a)%q at he
      rw [show (f i-a)/q = L/q from hd i hi', he] at h
      rw [show (f j-a)/q = L/q from hd j hj'] at h'
      have := hb i (mem_filter.mp hi').1
      have := hb j (mem_filter.mp hj').1
      apply hi (mem_filter.mp hi').1 (mem_filter.mp hj').1
      omega
  rw [← hsum]
  exact Nat.add_le_add hB (le_min hC hD)
end InfoTheory.PaperProofs.MaximalHermitianHullMds

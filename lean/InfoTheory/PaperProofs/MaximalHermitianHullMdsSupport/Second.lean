module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.First

@[expose] public section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Finset
variable {q t m e : ℕ} {B : Finset (ℕ × ℕ)}

theorem small_digit (hq : 2 ≤ q) (he : e < 2*q) (hs : swap q e ≤ e) :
    e = 0 ∨ e = q ∨ e = q+1 := by
  have h0 := Nat.zero_le (e/q)
  have hu : e/q < 2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr he
  unfold swap at hs
  have hv : e%q < 2 := by
    by_contra! hv
    have := Nat.mul_le_mul_left q hv
    omega
  have hh := Nat.mod_add_div e q
  rcases show e/q = 0 ∨ e/q = 1 by omega with h|h <;>
    rcases show e%q = 0 ∨ e%q = 1 by omega with h'|h' <;>
    simp only [h,h',Nat.mul_zero,Nat.mul_one] at hh hs <;> omega

theorem Clique.second (h : Clique q (t+1) t (q*q) false B)
    (hq : 4 ≤ q) (hm : 1 ≤ m) (hm' : 2*m < q)
    (ht : t+m+2 = m*q+q) (hc : t ≤ B.card + m*m)
    (hs : ∀ p ∈ B, swap q (e+p.1) ≤ q*q-2-t)
    (he : swap q e ≤ e) (he' : e ≤ q*q-2-t) :
    e = 0 ∨ e = q ∨ e = q+1 := by
  apply small_digit (by omega) _ he
  by_contra! hn
  have hq' : 0 < q := by omega
  have h1 : 2 ≤ e/q := (Nat.le_div_iff_mul_le hq').mpr hn
  have h2 := Nat.mul_le_mul_right q hm
  rw [one_mul] at h2
  have h3 := Nat.mul_le_mul_right q (show m+1 ≤ q by omega)
  rw [Nat.succ_mul] at h3
  have hv : ∀ z, swap q z ≤ q*q-2-t → z%q < q-m := by
    intro z hz
    by_contra! h'
    have := Nat.mul_le_mul_left q h'
    rw [Nat.mul_sub, Nat.mul_comm q m] at this
    unfold swap at hz
    have h0 := Nat.zero_le (z/q)
    omega
  let u := e/q+(m-1)
  let y := q-m-1+q*u
  have hy : e ≤ y ∧ y < e+t := by
    have hh := hv e (he.trans he')
    have := Nat.mod_add_div e q
    unfold y u
    rw [Nat.mul_add,Nat.mul_sub q m 1,Nat.mul_one,Nat.mul_comm q m]
    omega
  have hyy : y%q = q-m-1 := by
    unfold y
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have hy' : q*q-2-t < swap q y := by
    have hu : y/q = u := by
      unfold y
      rw [Nat.add_mul_div_left _ _ hq',Nat.div_eq_of_lt (by omega),zero_add]
    rw [swap,hyy,hu,Nat.mul_sub,Nat.mul_one,Nat.mul_sub,Nat.mul_comm q m]
    unfold u
    omega
  let Z := B.image (fun p => e+p.1)
  have hZ : Z.card = B.card := card_image_of_injOn fun _ hp _ hr he' =>
    h.fst hp hr (Nat.add_left_cancel he')
  have hnZ : y ∉ Z := by
    intro h'
    obtain ⟨p,hp,he⟩ := mem_image.mp h'
    exact hy'.not_ge (he ▸ hs p hp)
  have hz : ∀ i ∈ insert y Z, e ≤ i ∧ i < e+t := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    have := h.range_of hp
    omega
  have hh := occupancy (q := q) (insert y Z) id (Set.injOn_id _) hz
  rw [card_insert_of_notMem hnZ,hZ] at hh
  let R := (insert y Z).image fun i => id i % q
  have hr : R.card ≤ q-m := by
    rw [← card_range (q-m)]
    apply card_le_card
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    apply mem_range.mpr
    rcases mem_insert.mp hj with rfl|hj
    · change y%q < _
      omega
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact hv _ (hs p hp)
  have hh' := cap_le (u := R.card) hq' (show t ≤ m*q+(q-m-2) by omega) (by omega)
  have hmul := Nat.mul_le_mul_left m hr
  rw [Nat.mul_sub] at hmul
  have := Nat.mul_le_mul_left m (show m ≤ q by omega)
  change B.card+1 ≤ cap q t R.card at hh
  omega

end InfoTheory.PaperProofs.MaximalHermitianHullMds

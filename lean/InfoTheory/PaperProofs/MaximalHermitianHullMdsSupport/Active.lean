module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Universal

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Polynomial Finset
variable {q m i : ℕ}

def peak (q m : ℕ) := m*q + (q-1-m)

def active (q m : ℕ) :=
  ((range m) ×ˢ (range m)).image (fun p => p.1*q+(q-m+p.2))

theorem active_size : (active q m).card ≤ m*m := by
  unfold active
  exact card_image_le.trans (by simp)

theorem peak_lt (hm : m < q) : peak q m < q*q := by
  have := Nat.mul_le_mul_right q hm
  rw [Nat.succ_mul] at this
  unfold peak
  omega

theorem peak_swap (hm : m < q) : swap q (peak q m) = q*q-1-peak q m := by
  have hq : 0 < q := by omega
  have hd : q-1-m < q := by omega
  unfold peak swap
  rw [Nat.add_comm (m*q), Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hd,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
  have he := congrArg (q * ·) (show q-1-m+m+1 = q by omega)
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_comm q m] at he
  omega

theorem active_of_lt (hm : m < q) (hi : i ≤ peak q m)
    (hs : q*q-1-peak q m < swap q i) : i ∈ active q m := by
  have hq : 0 < q := by omega
  have hlow := Nat.mod_lt i hq
  have he := Nat.mod_add_div i q
  rw [Nat.mul_comm q] at he
  have hd : i/q ≤ m := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hq, Nat.succ_mul]
    unfold peak at hi
    omega
  have hs' := peak_swap hm
  rw [← hs'] at hs
  have hp : swap q (peak q m) = m+q*(q-1-m) := by
    unfold peak swap
    rw [Nat.add_comm (m*q), Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt (by omega : q-1-m < q),
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : q-1-m < q), zero_add]
  rw [hp,swap] at hs
  have hmin : q-m ≤ i%q := by
    by_contra! h
    have := Nat.mul_le_mul_left q (show i%q ≤ q-1-m by omega)
    omega
  have hmax : i/q < m := by
    by_contra! h
    rw [le_antisymm hd h] at he
    unfold peak at hi
    omega
  exact mem_image.mpr ⟨(i/q,i%q-(q-m)), mem_product.mpr ⟨mem_range.mpr hmax,
    mem_range.mpr (by change i%q-(q-m) < m; omega)⟩, by dsimp; omega⟩

variable {F : Type*} [Field F]

theorem active_drop (hm : m < q) {P : F[X]} (hd : P.natDegree ≤ peak q m)
    (hz : ∀ i ∈ active q m, P.coeff i = 0) :
    (twisted q P).natDegree ≤ q*q-1-peak q m ∧
      (twisted q P).coeff (q*q-1-peak q m) = P.coeff (peak q m)^q := by
  have hq : 0 < q := by omega
  constructor
  · by_contra! h
    let j := (twisted q P).natDegree
    have hj : j < q*q := twisted_degree hq _
    have hj' : twisted q P ≠ 0 := ne_zero_of_natDegree_gt (show 0 < j by unfold j; omega)
    have hne : P.coeff (swap q j) ≠ 0 := by
      intro he
      have h0 := coeff_swap hq (swap_lt hq hj) P
      rw [he, swap_swap hq hj, zero_pow hq.ne'] at h0
      exact leadingCoeff_ne_zero.mpr hj' h0
    have hle : swap q j ≤ peak q m :=
      le_of_not_gt fun hgt => hne (coeff_eq_zero_of_natDegree_lt (hd.trans_lt hgt))
    exact hne (hz _ (active_of_lt hm hle (by rw [swap_swap hq hj]; exact h)))
  · rw [← peak_swap hm, coeff_swap hq (peak_lt hm)]
end InfoTheory.PaperProofs.MaximalHermitianHullMds

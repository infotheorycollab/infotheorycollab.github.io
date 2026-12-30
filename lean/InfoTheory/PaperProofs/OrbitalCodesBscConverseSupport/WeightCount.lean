import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Defs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.IntervalCases

/-! Weight conservation and counting for Proposition 1.

* `wt_comp_of_maps`: a permutation mapping a finite set `β` into itself preserves the Hamming
  weight of every word on `β`.
* `card_le_prod_choose`: a code all of whose words have prescribed weights `n_j` on the sets
  `β_j` of a cover has at most `∏_j C(|β_j|, n_j)` words.
* `choose_le_two_pow_pred` (parity): `C(b, w) ≤ 2^{b-1}` for `b ≥ 1`.
* `choose_half_le`: `C(s, w) ≤ 2^{s-3}` for `s ≥ 41`.
* `child_block_count`: `4 d^4 C(b, ⌊b/2⌋)^d 2^{⌈d/4⌉} ≤ 2^{d b}` for `b ≤ 40`, `d b > 160`. -/

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open scoped BigOperators

section Weights

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Hamming weight of `w` on the set `β`. -/
def wt (β : Finset α) (w : α → Bool) : ℕ := (β.filter fun y => w y = true).card

theorem wt_comp_of_maps (β : Finset α) (w : α → Bool) (σ : Equiv.Perm α)
    (hσ : ∀ y ∈ β, σ y ∈ β) : wt β (w ∘ σ) = wt β w := by
  have himage : β.image σ = β :=
    Finset.eq_of_subset_of_card_le (fun z hz => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz; exact hσ y hy)
      (by rw [Finset.card_image_of_injective _ σ.injective])
  unfold wt
  refine Finset.card_bij (fun y _ => σ y) (fun y hy => ?_) (fun y _ y' _ h => σ.injective h)
    (fun z hz => ?_)
  · rw [Finset.mem_filter] at hy ⊢
    exact ⟨hσ y hy.1, hy.2⟩
  · rw [Finset.mem_filter] at hz
    rw [← himage] at hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz.1
    exact ⟨y, Finset.mem_filter.mpr ⟨hy, hz.2⟩, rfl⟩

/-- **Weight counting.** -/
theorem card_le_prod_choose {J : Type*} [Fintype J] [DecidableEq J] (β : J → Finset α)
    (hcov : ∀ y, ∃ j, y ∈ β j) (n : J → ℕ) (C : Finset (α → Bool))
    (hC : ∀ w ∈ C, ∀ j, wt (β j) w = n j) :
    C.card ≤ ∏ j, (β j).card.choose (n j) := by
  classical
  let F : (α → Bool) → (J → Finset α) := fun w j => (β j).filter fun y => w y = true
  have hmaps : ∀ w ∈ C, F w ∈ Fintype.piFinset (fun j => (β j).powersetCard (n j)) := by
    intro w hw
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.filter_subset _ _, hC w hw j⟩
  have hinj : Set.InjOn F C := by
    intro w _ w' _ h
    funext y
    obtain ⟨j, hj⟩ := hcov y
    have := congrFun h j
    have hy : (y ∈ (β j).filter fun y => w y = true) ↔ (y ∈ (β j).filter fun y => w' y = true) := by
      simp only [F] at this; rw [this]
    simp only [Finset.mem_filter, hj, true_and] at hy
    cases hw : w y <;> cases hw' : w' y <;> simp_all
  calc C.card ≤ (Fintype.piFinset (fun j => (β j).powersetCard (n j))).card :=
        Finset.card_le_card_of_injOn F hmaps hinj
    _ = ∏ j, (β j).card.choose (n j) := by
        rw [Fintype.card_piFinset]
        exact Finset.prod_congr rfl fun j _ => Finset.card_powersetCard _ _

end Weights

section Binomials

/-- Parity bound: `C(b, w) ≤ 2^{b-1}` for `b ≥ 1`. -/
theorem choose_le_two_pow_pred {b : ℕ} (hb : 1 ≤ b) (w : ℕ) : b.choose w ≤ 2 ^ (b - 1) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases w with _ | w
  · simp [Nat.one_le_two_pow]
  · rw [Nat.choose_succ_succ', ← Nat.sum_range_choose c]
    by_cases hw : w + 1 ≤ c
    · exact Finset.add_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        (Finset.mem_range.mpr (by omega)) (by omega)
    · push_neg at hw
      rw [Nat.choose_eq_zero_of_lt hw, add_zero]
      by_cases hw' : w ≤ c
      · exact Finset.single_le_sum (f := fun j => c.choose j) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
      · push_neg at hw'
        rw [Nat.choose_eq_zero_of_lt hw']
        exact Nat.zero_le _

/-- `C(2k, k)² (3k + 1) ≤ 16^k`. -/
theorem centralBinom_sq_mul_le (k : ℕ) : k.centralBinom ^ 2 * (3 * k + 1) ≤ 16 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec := Nat.succ_mul_centralBinom_succ k
    -- `(k+1) C(k+1) = 2 (2k+1) C(k)`
    have hpos : 0 < (k + 1) ^ 2 * (3 * k + 1) := by positivity
    have key : (k + 1) ^ 2 * (3 * k + 1) * ((k + 1).centralBinom ^ 2 * (3 * (k + 1) + 1)) ≤
        (k + 1) ^ 2 * (3 * k + 1) * 16 ^ (k + 1) := by
      have h2 : (2 * k + 1) ^ 2 * (3 * k + 4) ≤ 4 * (k + 1) ^ 2 * (3 * k + 1) := by nlinarith
      calc (k + 1) ^ 2 * (3 * k + 1) * ((k + 1).centralBinom ^ 2 * (3 * (k + 1) + 1))
          = ((k + 1) * (k + 1).centralBinom) ^ 2 * ((3 * k + 1) * (3 * k + 4)) := by ring
        _ = 4 * ((2 * k + 1) ^ 2 * (3 * k + 4)) * (k.centralBinom ^ 2 * (3 * k + 1)) := by
            rw [hrec]; ring
        _ ≤ 4 * (4 * (k + 1) ^ 2 * (3 * k + 1)) * 16 ^ k :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) ih
        _ = (k + 1) ^ 2 * (3 * k + 1) * 16 ^ (k + 1) := by ring
    exact Nat.le_of_mul_le_mul_left key hpos

/-- `C(s, ⌊s/2⌋)² · 64 ≤ 4^s` for `s ≥ 41`. -/
theorem choose_half_sq_le {s : ℕ} (hs : 41 ≤ s) : (s.choose (s / 2)) ^ 2 * 64 ≤ 4 ^ s := by
  rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h := centralBinom_sq_mul_le k
    rw [show (k + k) / 2 = k by omega, show k + k = 2 * k by ring, ← Nat.centralBinom_eq_two_mul_choose,
      pow_mul, show (4 : ℕ) ^ 2 = 16 by norm_num]
    calc k.centralBinom ^ 2 * 64 ≤ k.centralBinom ^ 2 * (3 * k + 1) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ 16 ^ k := h
  · have h := centralBinom_sq_mul_le (k + 1)
    have hodd : (2 * k + 1).choose k * 2 = (k + 1).centralBinom := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
        Nat.choose_succ_succ', show k + 1 = (2 * k + 1) - k by omega, Nat.choose_symm (by omega)]
      ring
    rw [show (2 * k + 1) / 2 = k by omega]
    have e : (k + 1).centralBinom ^ 2 * (3 * (k + 1) + 1) =
        4 * ((2 * k + 1).choose k ^ 2 * (3 * k + 4)) := by rw [← hodd]; ring
    rw [e, show (16 : ℕ) ^ (k + 1) = 4 * 4 ^ (2 * k + 1) by
      rw [show (16 : ℕ) = 4 ^ 2 by norm_num, ← pow_mul]; ring] at h
    have h' := Nat.le_of_mul_le_mul_left h (by norm_num)
    calc (2 * k + 1).choose k ^ 2 * 64 ≤ (2 * k + 1).choose k ^ 2 * (3 * k + 4) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ 4 ^ (2 * k + 1) := h'

/-- `C(s, w) ≤ 2^{s-3}` for `s ≥ 41`. -/
theorem choose_half_le {s : ℕ} (hs : 41 ≤ s) (w : ℕ) : s.choose w ≤ 2 ^ (s - 3) := by
  refine (Nat.choose_le_middle w s).trans ?_
  have h := choose_half_sq_le (s := s) hs
  have h2 : (s.choose (s / 2)) ^ 2 ≤ (2 ^ (s - 3)) ^ 2 := by
    have e : (4 : ℕ) ^ s = (2 ^ (s - 3)) ^ 2 * 64 := by
      rw [← pow_mul, show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_add,
        show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      congr 1; omega
    rw [e] at h
    exact Nat.le_of_mul_le_mul_right h (by norm_num)
  exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h2

/-- Growth step: `d^16 2^11 ≤ 2^{w d}` for all `d ≥ d₀`, from its value and ratio at `d₀`. -/
theorem pow_sixteen_growth {w d₀ : ℕ} (h0 : 0 < d₀) (hb : d₀ ^ 16 * 2 ^ 11 ≤ 2 ^ (w * d₀))
    (hs : (d₀ + 1) ^ 16 ≤ 2 ^ w * d₀ ^ 16) {d : ℕ} (hd : d₀ ≤ d) :
    d ^ 16 * 2 ^ 11 ≤ 2 ^ (w * d) := by
  induction d, hd using Nat.le_induction with
  | base => exact hb
  | succ d hd ih =>
    have h1 : (d + 1) ^ 16 * d₀ ^ 16 ≤ (2 ^ w * d ^ 16) * d₀ ^ 16 := by
      calc (d + 1) ^ 16 * d₀ ^ 16 = ((d + 1) * d₀) ^ 16 := (mul_pow _ _ _).symm
        _ ≤ ((d₀ + 1) * d) ^ 16 := Nat.pow_le_pow_left (by nlinarith) 16
        _ = (d₀ + 1) ^ 16 * d ^ 16 := mul_pow _ _ _
        _ ≤ (2 ^ w * d₀ ^ 16) * d ^ 16 := Nat.mul_le_mul_right _ hs
        _ = _ := by ring
    have h2 := Nat.le_of_mul_le_mul_right h1 (by positivity)
    calc (d + 1) ^ 16 * 2 ^ 11 ≤ 2 ^ w * d ^ 16 * 2 ^ 11 := Nat.mul_le_mul_right _ h2
      _ = 2 ^ w * (d ^ 16 * 2 ^ 11) := by ring
      _ ≤ 2 ^ w * 2 ^ (w * d) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (w * (d + 1)) := by rw [← pow_add]; congr 1; ring

/-- From a loss of `(w+1)/4` bits per child block and the growth inequality to the count. -/
theorem child_block_count_aux {b d w : ℕ} (hC : (b.choose (b / 2)) ^ 4 * 2 ^ (w + 1) ≤ 2 ^ (4 * b))
    (hg : d ^ 16 * 2 ^ 11 ≤ 2 ^ (w * d)) :
    4 * d ^ 4 * (b.choose (b / 2)) ^ d * 2 ^ ((d + 3) / 4) ≤ 2 ^ (d * b) := by
  set C := b.choose (b / 2)
  refine (Nat.pow_le_pow_iff_left (n := 4) (by norm_num)).mp ?_
  have he : 2 ^ (4 * ((d + 3) / 4)) ≤ 2 ^ (d + 3) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le _ _)
  calc (4 * d ^ 4 * C ^ d * 2 ^ ((d + 3) / 4)) ^ 4
      = 2 ^ 8 * d ^ 16 * (C ^ 4) ^ d * 2 ^ (4 * ((d + 3) / 4)) := by
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
          mul_comm d 4, mul_comm ((d + 3) / 4) 4]
        norm_num
    _ ≤ 2 ^ 8 * d ^ 16 * (C ^ 4) ^ d * 2 ^ (d + 3) := Nat.mul_le_mul_left _ he
    _ = (d ^ 16 * 2 ^ 11) * (2 ^ d * (C ^ 4) ^ d) := by rw [pow_add]; ring
    _ ≤ 2 ^ (w * d) * (2 ^ d * (C ^ 4) ^ d) := Nat.mul_le_mul_right _ hg
    _ = (C ^ 4 * 2 ^ (w + 1)) ^ d := by
        rw [mul_pow, ← pow_mul 2 (w + 1) d, add_mul, one_mul, pow_add]; ring
    _ ≤ (2 ^ (4 * b)) ^ d := Nat.pow_le_pow_left hC d
    _ = (2 ^ (d * b)) ^ 4 := by rw [← pow_mul, ← pow_mul]; congr 1; ring

/-- `4 d^4 C(b, ⌊b/2⌋)^d 2^{⌈d/4⌉} ≤ 2^{d b}` for `1 ≤ b ≤ 40` and `d b > 160`. -/
theorem child_block_count {b d : ℕ} (hb1 : 1 ≤ b) (hb : b ≤ 40) (hs : 160 < d * b) :
    4 * d ^ 4 * (b.choose (b / 2)) ^ d * 2 ^ ((d + 3) / 4) ≤ 2 ^ (d * b) := by
  have hd : ∀ B d₀ : ℕ, b ≤ B → (d₀ - 1) * B ≤ 160 → d₀ ≤ d := by
    intro B d₀ hB h
    by_contra hc
    have h1 : d ≤ d₀ - 1 := by omega
    have := Nat.mul_le_mul h1 hB
    omega
  rcases (by omega : b ≤ 4 ∨ (5 ≤ b ∧ b ≤ 9) ∨ (10 ≤ b ∧ b ≤ 15) ∨ (16 ≤ b ∧ b ≤ 20) ∨
    (21 ≤ b ∧ b ≤ 32) ∨ 33 ≤ b) with h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | h
  · refine child_block_count_aux (w := 3) ?_
      (pow_sixteen_growth (d₀ := 41) (by norm_num) (by norm_num) (by norm_num)
        (hd 4 41 h (by norm_num)))
    interval_cases b <;> decide
  · refine child_block_count_aux (w := 5) ?_
      (pow_sixteen_growth (d₀ := 18) (by norm_num) (by norm_num) (by norm_num)
        (hd 9 18 h' (by norm_num)))
    interval_cases b <;> norm_num [Nat.choose]
  · refine child_block_count_aux (w := 7) ?_
      (pow_sixteen_growth (d₀ := 11) (by norm_num) (by norm_num) (by norm_num)
        (hd 15 11 h' (by norm_num)))
    interval_cases b <;> norm_num [Nat.choose]
  · refine child_block_count_aux (w := 8) ?_
      (pow_sixteen_growth (d₀ := 9) (by norm_num) (by norm_num) (by norm_num)
        (hd 20 9 h' (by norm_num)))
    interval_cases b <;> norm_num [Nat.choose]
  · refine child_block_count_aux (w := 9) ?_
      (pow_sixteen_growth (d₀ := 6) (by norm_num) (by norm_num) (by norm_num)
        (hd 32 6 h' (by norm_num)))
    interval_cases b <;> norm_num [Nat.choose]
  · refine child_block_count_aux (w := 10) ?_
      (pow_sixteen_growth (d₀ := 5) (by norm_num) (by norm_num) (by norm_num)
        (hd 40 5 hb (by norm_num)))
    interval_cases b <;> norm_num [Nat.choose]

end Binomials

end InfoTheory.PaperProofs.OrbitalCodesBscConverse

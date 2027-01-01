module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.SimpRw
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card

@[expose] public section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity

open Finset

namespace Balance

abbrev Word := ℕ → Bool
def bit (v : Bool) : ℤ := if v then 1 else 0
def flip (u : Word) (t i : ℕ) := if i < t then !(u i) else u i
def weight (u : Word) (m : ℕ) := ∑ i ∈ range m, bit (u i)
def walk (u : Word) (t : ℕ) := ∑ i ∈ range t, (1 - 2 * bit (u i))

theorem flip_twice (u : Word) (t : ℕ) : flip (flip u t) t = u := by
  funext i
  by_cases h : i < t <;> simp [flip, h]

theorem weight_step (u : Word) {t m : ℕ} (ht : t < m) :
    weight (flip u (t+1)) m = weight (flip u t) m + (1 - 2 * bit (u t)) := by
  have point (i : ℕ) : bit (flip u (t+1) i) =
      bit (flip u t i) + if i = t then 1 - 2 * bit (u t) else 0 := by
    by_cases hi : i = t
    · subst i
      cases h : u t <;> simp [flip, h, bit]
    · have h : i < t+1 ↔ i < t := by omega
      simp [flip, hi, h]
  unfold weight
  simp_rw [point]
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_range.mpr ht)]

theorem weight_flip (u : Word) {t m : ℕ} (ht : t ≤ m) :
    weight (flip u t) m = weight u m + walk u t := by
  induction t with
  | zero => simp [weight, flip, walk]
  | succ t ih =>
    rw [weight_step u ht, ih (by omega)]
    unfold walk
    rw [sum_range_succ]
    omega

theorem weight_end (u : Word) (m : ℕ) :
    weight (flip u m) m = (m : ℤ) - weight u m := by
  rw [weight_flip u le_rfl]
  simp only [walk, weight, sum_sub_distrib, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul, mul_one]
  omega

theorem reverse_walk (u : Word) {s t : ℕ} (hs : s ≤ t) :
    walk (flip u t) s = -walk u s := by
  unfold walk
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hit := lt_of_lt_of_le (mem_range.mp hi) hs
  cases h : u i <;> simp [flip, hit, bit, h]

theorem discrete_intermediate (f : ℕ → ℤ) (w : ℤ) (m : ℕ)
    (hstep : ∀ i < m, f (i+1) = f i + 1 ∨ f (i+1) = f i - 1)
    (h : (f 0 ≤ w ∧ w ≤ f m) ∨ (f m ≤ w ∧ w ≤ f 0)) :
    ∃ i, i ≤ m ∧ f i = w := by
  induction m with
  | zero => exact ⟨0, le_rfl, by omega⟩
  | succ m ih =>
    by_cases he : f (m + 1) = w
    · exact ⟨m+1, le_rfl, he⟩
    have := hstep m (by omega)
    obtain ⟨i, hi, hfi⟩ := ih (fun i hi => hstep i (by omega)) (by omega)
    exact ⟨i, by omega, hfi⟩

theorem first_hit (u : Word) (m : ℕ) (w : ℤ)
    (hw : (weight u m ≤ w ∧ w ≤ (m:ℤ) - weight u m) ∨
          ((m:ℤ) - weight u m ≤ w ∧ w ≤ weight u m)) :
    ∃ t : ℕ, IsLeast {r | r ≤ m ∧ weight (flip u r) m = w} t ∧
      IsLeast {r | r ≤ m ∧ walk (flip u t) r = weight u m - w} t ∧
      flip (flip u t) t = u := by
  have h0 : weight (flip u 0) m = weight u m := by simp [weight, flip]
  have hit : ∃ r, r ≤ m ∧ weight (flip u r) m = w := by
    refine discrete_intermediate (fun r => weight (flip u r) m) w m ?_ ?_
    · intro i hi
      rw [weight_step u hi]
      cases h : u i <;> simp [bit]; omega
    · rw [h0, weight_end]
      exact hw
  let t := Nat.find hit
  obtain ⟨ht, hw'⟩ : t ≤ m ∧ weight (flip u t) m = w := Nat.find_spec hit
  refine ⟨t, ⟨⟨ht, hw'⟩, fun _ h => Nat.find_min' hit h⟩, ⟨⟨ht, ?_⟩, ?_⟩, flip_twice _ _⟩
  · rw [reverse_walk u le_rfl]
    rw [weight_flip u ht] at hw'
    omega
  · rintro r ⟨hr, h⟩
    by_cases hs : r ≤ t
    · rw [reverse_walk u hs] at h
      exact Nat.find_min' hit ⟨hr, by rw [weight_flip u hr]; omega⟩
    · exact le_of_not_ge hs

theorem weight_bound (u : Word) (m : ℕ) :
    0 ≤ weight u m ∧ weight u m ≤ (m : ℤ) := by
  induction m with
  | zero => simp [weight]
  | succ m ih =>
    unfold weight at *
    rw [sum_range_succ]
    have : bit (u m) = 0 ∨ bit (u m) = 1 := by cases u m <;> simp [bit]
    omega

theorem weight_lipschitz (u : Word) {i j m : ℕ} (h : i ≤ j) (hj : j ≤ m) :
    weight (flip u i) m - ((j : ℤ) - i) ≤ weight (flip u j) m ∧
    weight (flip u j) m ≤ weight (flip u i) m + ((j : ℤ) - i) := by
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            simp
  | succ j ih =>
    by_cases he : i = j + 1
    · rw [he]; omega
    have := ih (by omega) (by omega)
    rw [weight_step u hj]
    cases h : u j <;> simp [bit] <;> omega

/-- The clamped final grid point is used only to prove existence. The
encoder never needs to index the full flip. This includes odd m and L. -/
theorem coarse_knuth (u : Word) {m L : ℕ} (hm : 0 < m) (hL : 0 < L) :
    ∃ j : ℕ, IsLeast {j | j * L < m ∧
      - (L : ℤ) ≤ 2 * weight (flip u (j * L)) m - m ∧
      2 * weight (flip u (j * L)) m - m ≤ L} j ∧
      flip (flip u (j * L)) (j * L) = u := by
  let f (j : ℕ) := 2 * weight (flip u (min (j * L) m)) m - (m : ℤ)
  have h0 : f 0 = 2 * weight u m - m := by simp [f, weight, flip]
  have hend (j : ℕ) (hj : m ≤ j * L) : f j = -f 0 := by
    unfold f at *
    rw [min_eq_right hj, weight_end, h0]
    omega
  have hit : ∃ j : ℕ, j * L < m ∧
      - (L : ℤ) ≤ 2 * weight (flip u (j * L)) m - m ∧
      2 * weight (flip u (j * L)) m - m ≤ L := by
    by_contra! hn
    have far (j : ℕ) (hj : j * L < m) : f j < -(L : ℤ) ∨ L < f j := by
      have := hn j hj
      unfold f
      rw [min_eq_left hj.le]
      omega
    have init := far 0 (by simpa using hm)
    have persist (j : ℕ) :
        (f 0 < -(L : ℤ) ∧ f j < -(L : ℤ)) ∨ (L < f 0 ∧ L < f j) := by
      induction j with
      | zero => omega
      | succ j ih =>
        have hp : j * L ≤ (j+1) * L := Nat.mul_le_mul_right _ (Nat.le_succ _)
        have step : f j - 2 * L ≤ f (j+1) ∧ f (j+1) ≤ f j + 2 * L := by
          have := weight_lipschitz u (min_le_min_right m hp) (min_le_right _ _)
          unfold f
          rw [Nat.succ_mul] at *
          omega
        by_cases hj : (j+1) * L < m
        · have := far _ hj
          omega
        · have := hend _ (by exact Nat.le_of_not_gt hj)
          omega
    have := persist m
    have := hend m (Nat.le_mul_of_pos_right m hL)
    omega
  exact ⟨Nat.find hit, ⟨Nat.find_spec hit, fun _ h => Nat.find_min' hit h⟩, flip_twice _ _⟩

/-- Finite-list data for a weight tag. The central range consists of
balanced tags. Inversion on weights is required only on [0,2a]. -/
structure Tag (a b : ℕ) where
  encode : ℤ → Word
  decode : Word → ℤ
  left : ∀ h : ℤ, -(a : ℤ) ≤ h → h ≤ a → decode (encode h) = h
  centered : ∀ h : ℤ, -(b : ℤ) ≤ h → h ≤ b → weight (encode h) (2*b) = b

def Tag.offset {a b : ℕ} (tag : Tag a b) (h : ℤ) :=
  weight (tag.encode h) (2*b) - (b : ℤ)

theorem Tag.offset_bound {a b : ℕ} (tag : Tag a b) (h : ℤ) :
    (h = 0 ∧ tag.offset h = 0) ∨
    (h < tag.offset h ∧ tag.offset h < -h) ∨
    (-h < tag.offset h ∧ tag.offset h < h) := by
  have := weight_bound (tag.encode h) (2*b)
  have hc := tag.centered h
  unfold offset
  omega

/-- The decoder's stopping rule uses only the transmitted payload and
tag. The full flip is never selected for a positive even payload. -/
theorem tagged_hit {a b : ℕ} (tag : Tag a b) (ha : 0 < a) (u : Word) :
    let h := weight u (2*a) - (a : ℤ)
    let p := tag.encode h
    ∃ t : ℕ, t < 2*a ∧
      IsLeast {r | r ≤ 2*a ∧ weight (flip u r) (2*a) = (a : ℤ) - tag.offset h} t ∧
      weight (flip u t) (2*a) + weight p (2*b) = (a : ℤ) + b ∧
      IsLeast {r | r ≤ 2*a ∧ walk (flip u t) r =
        tag.decode p + (weight p (2*b) - (b : ℤ))} t ∧
      flip (flip u t) t = u := by
  intro h p
  have hb := weight_bound u (2*a)
  have ht := tag.offset_bound h
  have hdecode : tag.decode p = h := tag.left h (by omega) (by omega)
  obtain ⟨t, hu, hy, inv⟩ := first_hit u (2*a) ((a : ℤ) - tag.offset h) (by omega)
  obtain ⟨hle, hw⟩ := hu.1
  refine ⟨t, ?_, hu, ?_, ?_, inv⟩
  · by_contra! hn
    obtain rfl : t = 2*a := by omega
    rw [weight_end] at hw
    have hz : 2*a ≤ 0 := hu.2 (show 0 ≤ 2*a ∧ _ from ⟨Nat.zero_le _, by
      rw [weight_flip _ (Nat.zero_le _)]
      simp [walk]
      omega⟩)
    omega
  · change weight (flip u t) (2*a) + weight (tag.encode h) (2*b) = _
    unfold Tag.offset at hw
    omega
  · rw [hdecode, show h + (weight p (2*b) - (b : ℤ)) =
        weight u (2*a) - ((a : ℤ) - tag.offset h) by
          change h + tag.offset h = _
          omega]
    exact hy

end Balance

namespace Affine
variable {F : Type*} [Field F] [DecidableEq F]
variable (a b : ℕ → F)

def state : ℕ → F
  | 0 => 0
  | r+1 => a (r+1) * state r + b (r+1)

def lastZero : ℕ → ℕ
  | 0 => 0
  | r+1 => if a (r+1) = 0 then r+1 else lastZero r

def prefixProd (r : ℕ) := ∏ i ∈ range r, if a (i+1) = 0 then 1 else a (i+1)
def accum (r : ℕ) := ∑ i ∈ range r, b (i+1) * (prefixProd a (i+1))⁻¹

theorem lastZero_spec (r : ℕ) :
    IsGreatest {j : ℕ | j = 0 ∨ (j ≤ r ∧ a j = 0)} (lastZero a r) := by
  induction r with
  | zero =>
    refine ⟨Or.inl rfl, ?_⟩
    rintro j (hj | ⟨hj, _⟩) <;> simp [lastZero] <;> omega
  | succ r ih =>
    rw [lastZero]
    by_cases h : a (r+1) = 0
    · rw [ite_eq_left h]
      refine ⟨Or.inr ⟨le_rfl,h⟩, ?_⟩
      rintro j (hj | ⟨hj, _⟩) <;> omega
    · rw [ite_eq_right h]
      constructor
      · rcases ih.1 with he | ⟨hl,hz⟩
        · exact Or.inl he
        · exact Or.inr ⟨Nat.le_succ_of_le hl,hz⟩
      · rintro j (hj | ⟨hj, hz⟩)
        · exact ih.2 (Or.inl hj)
        · have hn : j ≠ r+1 := by rintro rfl; contradiction
          exact ih.2 (Or.inr ⟨by omega,hz⟩)

theorem prefix_ne (r : ℕ) : prefixProd a r ≠ 0 := by
  induction r with
  | zero => simp [prefixProd]
  | succ r ih =>
    unfold prefixProd at *
    rw [prod_range_succ]
    exact mul_ne_zero ih (by split <;> simp_all)

theorem segmented (r : ℕ) : state a b r =
    prefixProd a r * (accum a b r - accum a b (max 1 (lastZero a r) - 1)) := by
  induction r with
  | zero => simp [state, prefixProd, accum, lastZero]
  | succ r ih =>
    have hc : accum a b (r+1) = accum a b r + b (r+1) * (prefixProd a (r+1))⁻¹ := by
      unfold accum
      rw [sum_range_succ]
    have hp : prefixProd a (r+1) =
        prefixProd a r * (if a (r+1) = 0 then 1 else a (r+1)) := by
      unfold prefixProd
      rw [prod_range_succ]
    have hb : prefixProd a (r+1) * (b (r+1) * (prefixProd a (r+1))⁻¹) = b (r+1) := by
      rw [mul_left_comm, mul_inv_cancel₀ (prefix_ne a _), mul_one]
    rw [state, hc, lastZero]
    by_cases h : a (r+1) = 0
    · rw [ite_eq_left h, show max 1 (r+1) - 1 = r by omega, add_sub_cancel_left,
        hb, h, zero_mul, zero_add]
    · rw [ite_eq_right h, add_sub_right_comm, mul_add, hb, hp, ite_eq_right h, ih]
      ring

end Affine

theorem route_unique {w i j x y : ℕ} (hw : 0 < w)
    (hgap : x + (j-i) ≤ y) (hij : i ≤ j)
    (hblock : x / w = y / w) (hres : i % w = j % w) : i = j := by
  have hxy : y < x+w := by
    have hy := Nat.mod_add_div y w
    rw [← hblock] at hy
    have hx := Nat.mod_add_div x w
    have := Nat.mod_lt y hw
    omega
  by_contra h
  have hq : i / w < j / w := by
    by_contra! hle
    have hm := Nat.mul_le_mul_left w hle
    have hi := Nat.mod_add_div i w
    have hj := Nat.mod_add_div j w
    omega
  have hm := Nat.mul_le_mul_left w (show i / w + 1 ≤ j / w from hq)
  rw [Nat.mul_succ] at hm
  have hi := Nat.mod_add_div i w
  have hj := Nat.mod_add_div j w
  omega

/-- A stage is collision-free on a finite list of strictly increasing source
positions. For the inverse network, use destination positions as sources. -/
theorem routing {m w : ℕ} (hw : 0 < w) (s : ℕ → ℕ)
    (hs : StrictMonoOn s (Set.Iio m)) :
    Set.InjOn (fun i => (s i / w, i % w)) (Set.Iio m) := by
  have gap (i j : ℕ) (hij : i ≤ j) (hj : j < m) : s i + (j-i) ≤ s j := by
    induction j with
    | zero =>
      have : i = 0 := by omega
      simp [this]
    | succ j ih =>
      by_cases h : i = j+1
      · simp [h]
      have h₀ := ih (by omega) (by omega)
      have h₁ : s j < s (j+1) := hs (show j < m by omega) hj (Nat.lt_succ_self j)
      omega
  intro i hi j hj he
  have h₁ : s i / w = s j / w := congrArg Prod.fst he
  have h₂ : i % w = j % w := congrArg Prod.snd he
  rcases le_total i j with h | h
  · exact route_unique hw (gap i j h hj) h h₁ h₂
  · exact (route_unique hw (gap j i h hi) h h₁.symm h₂.symm).symm

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Balance
open Finset

/-- Last two positions in little-endian notation are the two high bits. -/
def high (k : ℕ) (s : Finset ℕ) : Word :=
  fun i => decide (i ∈ insert (k+1) (insert k s))

def trim (m : ℕ) (u : Word) : Word := fun i => if i < m then u i else false

theorem central_count {b : ℕ} (hb : 4 ≤ b) :
    2*b+1 ≤ (2*b-2).choose (b-2) := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    rw [show 2*(b+1)-2 = (2*b-2+1)+1 by omega, show b+1-2 = b-2+1 by omega,
      Nat.choose_succ_succ']
    have h₁ := Nat.choose_le_succ (2*b-2) (b-2)
    change (2*b-2).choose (b-2) ≤ (2*b-2+1).choose (b-2) at h₁
    have h₂ := Nat.choose_le_succ_of_lt_half_left (r := b-2) (n := 2*b-2+1) (by omega)
    omega

theorem high_spec {b k : ℕ} (hb : 4 ≤ b) (hk : k = 2*b-2)
    {s : Finset ℕ} (hs : s ∈ powersetCard (b-2) (range k)) :
    weight (high k s) (2*b) = b ∧ trim (2*b) (high k s) = high k s := by
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hs
  have hlt : ∀ i ∈ s, i < k := fun i hi => mem_range.mp (hs hi)
  have h₁ : k ∉ s := by intro h; have := hlt k h; omega
  have h₂ : k+1 ∉ insert k s := by
    simp only [mem_insert]
    rintro (h|h)
    · omega
    · have := hlt _ h; omega
  have hsub : insert (k+1) (insert k s) ⊆ range (2*b) := by
    intro i hi
    simp only [mem_insert] at hi
    apply mem_range.mpr
    rcases hi with h|h|h
    · omega
    · omega
    · have := hlt i h; omega
  constructor
  · simp only [weight, high, bit, decide_eq_true_eq, sum_boole, filter_mem_eq_inter,
      inter_eq_right.mpr hsub, card_insert_of_notMem h₂, card_insert_of_notMem h₁, hc]
    omega
  · funext i
    unfold trim
    split
    · rfl
    · rename_i h
      have : i ∉ insert (k+1) (insert k s) := fun hi => h (mem_range.mp (hsub hi))
      simp [high, this]

theorem high_inj {k : ℕ} {s t : Finset ℕ} (hs : s ⊆ range k) (ht : t ⊆ range k)
    (he : high k s = high k t) : s = t := by
  ext i
  by_cases hi : i < k
  · have := congrFun he i
    simpa [high, show i ≠ k by omega, show i ≠ k+1 by omega] using this
  · exact iff_of_false (fun h => hi (mem_range.mp (hs h))) (fun h => hi (mem_range.mp (ht h)))

/-- The low interval contains the binary representations of all indices.
The high family is disjoint and has exactly half its bits set. -/
theorem high_family {a b : ℕ} (hb : 4 ≤ b) (hsize : 2*a < 2^(2*b-2)) :
    ∃ B : Fin (2*b+1) → Word, Function.Injective B ∧
      (∀ j, weight (B j) (2*b) = b) ∧ (∀ j, trim (2*b) (B j) = B j) ∧
      (∀ j (n : ℕ), n ≤ 2*a → B j ≠ Nat.testBit n) := by
  let k := 2*b-2
  let C := powersetCard (b-2) (range k)
  have hcard : Fintype.card (Fin (2*b+1)) ≤ Fintype.card ↥C := by
    simpa [C, k, card_powersetCard] using central_count hb
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun j => high k (e j).val, ?_, fun j => (high_spec hb rfl (e j).property).1,
    fun j => (high_spec hb rfl (e j).property).2, ?_⟩
  · intro i j he
    apply e.injective
    exact Subtype.ext (high_inj (mem_powersetCard.mp (e i).property).1
      (mem_powersetCard.mp (e j).property).1 he)
  · intro j n hn he
    have hi := congrFun he k
    have hn' : n.testBit k = false := Nat.testBit_eq_false_of_lt (hn.trans_lt hsize)
    simp [high, hn'] at hi

def indexOfWeight (a b : ℕ) (h : ℤ) : ℕ :=
  if h < -(b:ℤ) then ((b:ℤ) - h).toNat
  else if h ≤ b then (h + b).toNat else (h + a).toNat

theorem index_spec {a b : ℕ} (hab : b ≤ a) {h : ℤ} (hl : -(a:ℤ) ≤ h) (hu : h ≤ a) :
    indexOfWeight a b h ≤ 2*a ∧
      (indexOfWeight a b h ≤ 2*b ↔ -(b:ℤ) ≤ h ∧ h ≤ b) := by
  unfold indexOfWeight
  split_ifs <;> omega

theorem index_inj {a b : ℕ} {h g : ℤ} (hl : -(a:ℤ) ≤ h) (hu : h ≤ a)
    (gl : -(a:ℤ) ≤ g) (gu : g ≤ a) (he : indexOfWeight a b h = indexOfWeight a b g) :
    h = g := by
  unfold indexOfWeight at he
  split_ifs at he <;> omega

theorem swap_families {ι : Type*} (L H : ι → Word)
    (hl : Function.Injective L) (hh : Function.Injective H)
    (hd : ∀ i j, H i ≠ L j) :
    ∃ π : Word → Word, Function.Involutive π ∧ (∀ i, π (L i) = H i) ∧
      (∀ i, π (H i) = L i) ∧ (∀ x, (∀ i, x ≠ L i) → (∀ i, x ≠ H i) → π x = x) := by
  classical
  let π (x : Word) := if h : ∃ i, L i = x then H h.choose
    else if h' : ∃ i, H i = x then L h'.choose else x
  have hL (i : ι) : π (L i) = H i := by
    have h : ∃ j, L j = L i := ⟨i, rfl⟩
    unfold π
    rw [dite_eq_left h, hl h.choose_spec]
  have hH (i : ι) : π (H i) = L i := by
    have h : ∃ j, H j = H i := ⟨i, rfl⟩
    have hn : ¬ ∃ j, L j = H i := by rintro ⟨j, he⟩; exact hd i j he.symm
    unfold π
    rw [dite_eq_right hn, dite_eq_left h, hh h.choose_spec]
  have fixed (x : Word) (h : ∀ i, x ≠ L i) (h' : ∀ i, x ≠ H i) : π x = x := by
    unfold π
    rw [dite_eq_right (show ¬ ∃ i, L i = x by rintro ⟨i, he⟩; exact h i he.symm),
      dite_eq_right (show ¬ ∃ i, H i = x by rintro ⟨i, he⟩; exact h' i he.symm)]
  refine ⟨π, ?_, hL, hH, fixed⟩
  intro x
  by_cases h : ∃ i, x = L i
  · obtain ⟨i, rfl⟩ := h
    rw [hL, hH]
  by_cases h' : ∃ i, x = H i
  · obtain ⟨i, rfl⟩ := h'
    rw [hH, hL]
  push Not at h h'
  rw [fixed x h h', fixed x h h']

theorem low_trim {a b n : ℕ} (hs : 2*a < 2^(2*b-2)) (hn : n ≤ 2*a) :
    trim (2*b) (Nat.testBit n) = Nat.testBit n := by
  funext i
  unfold trim
  split
  · rfl
  · rename_i hi
    exact (Nat.testBit_eq_false_of_lt ((hn.trans_lt hs).trans_le
      (Nat.pow_le_pow_right (by decide) (show 2*b-2 ≤ i by omega)))).symm

/-- A tag constructed by interchanging the low indices and balanced
words with two high bits set. Outside the central range the indices
already fit in the low bits. Both encoder and decoder are finite. -/
theorem exists_finite_tag {a b : ℕ} (hb : 4 ≤ b) (hab : b ≤ a) (hs : 2*a < 2^(2*b-2)) :
    ∃ tag : Tag a b, (∀ h, -(a:ℤ) ≤ h → h ≤ a → trim (2*b) (tag.encode h) = tag.encode h) ∧
      (∀ p, tag.decode (trim (2*b) p) = tag.decode p) ∧
      ∃ π : Word → Word, Function.Involutive π ∧
        (∀ h, tag.encode h = π (Nat.testBit (indexOfWeight a b h))) := by
  classical
  obtain ⟨B, hB, hw, ht, hd⟩ := high_family hb hs
  let L : Fin (2*b+1) → Word := fun j => Nat.testBit j.val
  have hl : Function.Injective L := by
    intro i j he
    exact Fin.ext (Nat.eq_of_testBit_eq fun k => congrFun he k)
  obtain ⟨π, inv, hL, _, hf⟩ := swap_families L B hl hB (fun i j => hd i j.val (by omega))
  let enc (h : ℤ) := π (Nat.testBit (indexOfWeight a b h))
  have finite (h : ℤ) (lo : -(a:ℤ) ≤ h) (hi : h ≤ a) : trim (2*b) (enc h) = enc h := by
    obtain ⟨hn, _⟩ := index_spec hab lo hi
    unfold enc
    by_cases hcen : indexOfWeight a b h ≤ 2*b
    · rw [show π (Nat.testBit (indexOfWeight a b h)) = B ⟨indexOfWeight a b h, Nat.lt_succ_of_le hcen⟩ from hL ⟨indexOfWeight a b h, Nat.lt_succ_of_le hcen⟩]
      exact ht _
    · rw [hf _ ?_ (fun i => Ne.symm (hd i _ hn))]
      · exact low_trim hs hn
      · intro i he
        have he' : indexOfWeight a b h = i.val := Nat.eq_of_testBit_eq fun k => congrFun he k
        omega
  let dec (p : Word) := if h : ∃ j : ℤ, -(a:ℤ) ≤ j ∧ j ≤ a ∧ enc j = p then h.choose else 0
  have left (h : ℤ) (lo : -(a:ℤ) ≤ h) (hi : h ≤ a) : dec (trim (2*b) (enc h)) = h := by
    have he : ∃ j : ℤ, -(a:ℤ) ≤ j ∧ j ≤ a ∧ enc j = enc h := ⟨h, lo, hi, rfl⟩
    rw [finite h lo hi]
    unfold dec
    rw [dite_eq_left he]
    obtain ⟨lo', hi', hx⟩ := he.choose_spec
    exact index_inj (b := b) lo' hi' lo hi (Nat.eq_of_testBit_eq fun k =>
      congrFun (inv.injective hx) k)
  have center (h : ℤ) (lo : -(b:ℤ) ≤ h) (hi : h ≤ b) : weight (enc h) (2*b) = b := by
    have hc := (index_spec (h := h) hab (by omega) (by omega)).2.mpr ⟨lo, hi⟩
    unfold enc
    rw [show π (Nat.testBit (indexOfWeight a b h)) = B ⟨indexOfWeight a b h, Nat.lt_succ_of_le hc⟩ from hL ⟨indexOfWeight a b h, Nat.lt_succ_of_le hc⟩]
    exact hw _
  refine ⟨⟨enc, fun p => dec (trim (2*b) p), left, center⟩, finite, ?_, π, inv, fun _ => rfl⟩
  intro p
  change dec (trim _ (trim _ p)) = dec (trim _ p)
  congr 1
  funext i
  simp [trim]


abbrev Block (m : ℕ) := Fin m → Bool

def readBlock {m : ℕ} (u : Block m) : Word := fun i => if h : i < m then u ⟨i,h⟩ else false
def writeBlock (m : ℕ) (u : Word) : Block m := fun i => u i.val

theorem roundtrip (m : ℕ) (u : Word) : readBlock (writeBlock m u) = trim m u := by
  funext i
  by_cases hi : i < m <;> simp [readBlock, writeBlock, trim, hi]

theorem trim_weight (u : Word) (m : ℕ) : weight (trim m u) m = weight u m := by
  apply sum_congr rfl
  intro i hi
  simp [trim, mem_range.mp hi]

theorem trim_walk (u : Word) {r m : ℕ} (hr : r ≤ m) :
    walk (trim m u) r = walk u r := by
  apply sum_congr rfl
  intro i hi
  simp [trim, (mem_range.mp hi).trans_le hr]

def recoverTime (m : ℕ) (y : Word) (w : ℤ) : ℕ := by
  classical
  exact if h : ∃ r, r ≤ m ∧ walk y r = w then Nat.find h else 0

theorem recover_eq {y : Word} {m t : ℕ} {w : ℤ}
    (h : IsLeast {r | r ≤ m ∧ walk y r = w} t) : recoverTime m (trim m y) w = t := by
  have hit : ∃ r, r ≤ m ∧ walk (trim m y) r = w :=
    ⟨t, h.1.1, (trim_walk y h.1.1).trans h.1.2⟩
  unfold recoverTime
  rw [dite_eq_left hit]
  obtain ⟨hr, he⟩ := Nat.find_spec hit
  exact le_antisymm (Nat.find_min' hit ⟨h.1.1, (trim_walk y h.1.1).trans h.1.2⟩)
    (h.2 ⟨hr, (trim_walk y hr).symm.trans he⟩)

/-- End-to-end codec with no infinite-stream side information. Both
components of the transmitted pair have fixed finite lengths. -/
theorem balanced_codec {a b : ℕ} (hb : 4 ≤ b) (hab : b ≤ a) (hs : 2*a < 2^(2*b-2)) :
    ∃ (enc : Block (2*a) → Block (2*a) × Block (2*b))
      (dec : Block (2*a) × Block (2*b) → Block (2*a)),
      Function.LeftInverse dec enc ∧
      ∀ u, weight (readBlock (enc u).1) (2*a) + weight (readBlock (enc u).2) (2*b) =
        (a : ℤ) + b := by
  obtain ⟨tag, ht, _, _⟩ := exists_finite_tag hb hab hs
  let dec (z : Block (2*a) × Block (2*b)) :=
    let y := readBlock z.1
    let p := readBlock z.2
    writeBlock (2*a) (flip y (recoverTime (2*a) y (tag.decode p + (weight p (2*b) - b))))
  have hex (u : Block (2*a)) : ∃ z, dec z = u ∧
      weight (readBlock z.1) (2*a) + weight (readBlock z.2) (2*b) = (a : ℤ) + b := by
    let x := readBlock u
    let h := weight x (2*a) - (a : ℤ)
    have := weight_bound x (2*a)
    have hf := ht h (by omega) (by omega)
    obtain ⟨t, _, _, hw, hr, _⟩ := tagged_hit tag (by omega) x
    refine ⟨(writeBlock (2*a) (flip x t), writeBlock (2*b) (tag.encode h)), ?_, ?_⟩
    · dsimp only [dec]
      rw [roundtrip, roundtrip, hf, recover_eq hr]
      funext i
      simp only [writeBlock, flip, trim, i.isLt, ite_true]
      split <;> simp [x, readBlock]
    · dsimp only
      rw [roundtrip, roundtrip, hf, trim_weight]
      exact hw
  choose enc hleft hw using hex
  exact ⟨enc, dec, hleft, hw⟩

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Balance
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Balance
open Finset

variable {d : ℕ}

def χ (i j : Block d) : ℤ := ∏ t, if i t && j t then -1 else 1

theorem signs (i j : Block d) : χ i j = 1 ∨ χ i j = -1 := by
  have h : (χ i j)^2 = 1 := by
    rw [χ,← prod_pow]
    exact prod_eq_one fun _ _ => by split <;> norm_num
  exact sq_eq_one_iff.mp h

theorem orthogonal (i j : Block d) :
    ∑ r, χ i r*χ j r = if i=j then (2:ℤ)^d else 0 := by
  let f (t : Fin d) (b : Bool) : ℤ :=
    (if i t && b then -1 else 1)*(if j t && b then -1 else 1)
  have he (t : Fin d) : ∑ b, f t b = if i t=j t then 2 else 0 := by
    simp only [Fintype.sum_bool,f]
    cases i t <;> cases j t <;> decide
  have hh : ∑ r : Block d, χ i r*χ j r = ∏ t, ∑ b, f t b := by
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro r _
    rw [χ,χ,←prod_mul_distrib]
  rw [hh]
  simp_rw [he]
  by_cases h : i=j
  · simp [h]
  rw [ite_eq_right h]
  obtain ⟨t,ht⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ t) (by simp [ht])

def walsh (v : Block d → ℤ) (r : Block d) := ∑ i, v i*χ i r

theorem parseval (v : Block d → ℤ) (hv : ∀ i, (v i)^2=1) :
    ∑ r, (walsh v r)^2 = (2:ℤ)^d*2^d := by
  have he (r : Block d) : (walsh v r)^2 =
      ∑ i, ∑ j, v i*v j*(χ i r*χ j r) := by
    rw [sq,walsh,sum_mul]
    exact sum_congr rfl fun _ _ => by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
  simp_rw [he]
  rw [sum_comm]
  have ht (i : Block d) : ∑ r, ∑ j, v i*v j*(χ i r*χ j r) = (2:ℤ)^d := by
    rw [sum_comm]
    simp only [←mul_sum,orthogonal]
    rw [sum_eq_single i]
    · rw [ite_eq_left rfl,←sq,hv,one_mul]
    · intro j _ h
      simp [Ne.symm h]
    simp
  simp [ht,Block]

theorem large_row (v : Block d → ℤ) (hv : ∀ i, (v i)^2=1) :
    ∃ r, (2:ℤ)^d ≤ (walsh v r)^2 := by
  obtain ⟨r,_,hr⟩ := univ.exists_max_image (fun i => (walsh v i)^2)
    ⟨fun _ => false,mem_univ _⟩
  have h := sum_le_sum hr
  rw [parseval v hv,sum_const,nsmul_eq_mul] at h
  simp only [Block,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat] at h
  exact ⟨r,le_of_mul_le_mul_left h (by positivity)⟩

def label (d : ℕ) : Block d ≃ Fin (2^d) :=
  Fintype.equivFinOfCardEq (by simp [Block])

def signBit (b : Bool) := 2*bit b-1

def changeBit (r : Block d) (b : Bool) (i : ℕ) :=
  if h : i < 2^d then decide (χ ((label d).symm ⟨i,h⟩) r = -1) else b

def mask (r : Block d) (b : Bool) (u : Word) : Word :=
  fun i => if changeBit r b i then !(u i) else u i

theorem undoMask (r : Block d) (b : Bool) (u : Word) : mask r b (mask r b u) = u := by
  funext i
  unfold mask
  split <;> simp

theorem imbalance (u : Word) (m : ℕ) :
    2*weight u m-(m:ℤ) = ∑ i ∈ range m, signBit (u i) := by
  simp [signBit,weight,sum_sub_distrib,←mul_sum]

theorem main_sum (u : Word) (r : Block d) (b : Bool) :
    ∑ i ∈ range (2^d), signBit (mask r b u i) =
      walsh (fun i => signBit (u (label d i).val)) r := by
  rw [← Fin.sum_univ_eq_sum_range]
  unfold walsh
  rw [← (label d).sum_comp]
  apply sum_congr rfl
  intro i _
  simp only [mask,changeBit,dite_eq_left (label d i).isLt,Fin.eta,Equiv.symm_apply_apply]
  rcases signs i r with h|h <;> cases ht : u (label d i).val <;>
    norm_num [signBit,bit,h,ht]

theorem mask_weight {m : ℕ} (hm : 2^d ≤ m) (u : Word) :
    ∃ (r : Block d) (b : Bool), (2:ℤ)^d ≤ (2*weight (mask r b u) m-(m:ℤ))^2 := by
  let v (i : Block d) := signBit (u (label d i).val)
  have hv (i) : v i^2 = 1 := by
    unfold v
    cases u (label d i).val <;> decide
  obtain ⟨r,hr⟩ := large_row v hv
  let rem := ∑ i ∈ range (m-2^d), signBit (u (2^d+i))
  have he (b : Bool) : 2*weight (mask r b u) m-(m:ℤ) =
      walsh v r + if b then -rem else rem := by
    rw [imbalance]
    conv_lhs => rw [← Nat.add_sub_of_le hm,sum_range_add,main_sum]
    congr 1
    unfold rem
    cases b
    · refine sum_congr rfl (fun i _ => ?_)
      simp [mask,changeBit]
    rw [ite_eq_left rfl,←sum_neg_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    simp [mask,changeBit]
    cases u (2^d+i) <;> decide
  refine ⟨r,?_⟩
  by_cases h : (2:ℤ)^d ≤ (walsh v r+rem)^2
  · exact ⟨false,by rw [he];exact h⟩
  refine ⟨true,?_⟩
  rw [he,ite_eq_left rfl]
  nlinarith [sq_nonneg rem]


theorem near_target {m d s : ℕ} (v : Word) (p : Block s) (w : ℤ)
    (hw : (|2*w-(m:ℤ)-s|+s)^2 ≤ (2:ℤ)^d)
    (hv : (2:ℤ)^d ≤ (2*weight v m-(m:ℤ))^2) :
    (weight v m ≤ w-weight (readBlock p) s ∧ w-weight (readBlock p) s ≤ (m:ℤ)-weight v m) ∨
    ((m:ℤ)-weight v m ≤ w-weight (readBlock p) s ∧ w-weight (readBlock p) s ≤ weight v m) := by
  have h₀ : |2*w-(m:ℤ)-s|+s ≤ |2*weight v m-(m:ℤ)| := by
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (abs_nonneg _)
      (by rw [sq_abs];exact hw.trans hv)
  have := weight_bound (readBlock p) s
  rw [abs_eq_max_neg,abs_eq_max_neg] at h₀
  omega

theorem near_codec {m d s : ℕ} (hm : 2^d ≤ m) (hs : 2^d*(2*(m+1)) ≤ 2^s) (w : ℤ)
    (hw : (|2*w-(m:ℤ)-s|+s)^2 ≤ (2:ℤ)^d) :
    ∃ (enc : Block m → Block m × Block s) (dec : Block m × Block s → Block m),
      Function.LeftInverse dec enc ∧
      ∀ u, weight (readBlock (enc u).1) m + weight (readBlock (enc u).2) s = w := by
  let I := Block d × Bool × Fin (m+1)
  have hcard : Fintype.card I ≤ Fintype.card (Block s) := by
    simpa [I,Block] using hs
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let dec (z : Block m × Block s) :=
    let p := Function.invFun e z.2
    let y := readBlock z.1
    let t := recoverTime m y ((p.2.2.val:ℤ) - (w-weight (readBlock z.2) s))
    writeBlock m (mask p.1 p.2.1 (flip y t))
  have hex (u : Block m) : ∃ z, dec z = u ∧
      weight (readBlock z.1) m + weight (readBlock z.2) s = w := by
    let x := readBlock u
    obtain ⟨r,b,hb⟩ := mask_weight hm x
    let v := mask r b x
    have hv := weight_bound v m
    let j : I := (r,b,⟨(weight v m).toNat,by omega⟩)
    let p := e j
    obtain ⟨t,h₀,h₁,_⟩ := first_hit v m _ (near_target v p w hw hb)
    refine ⟨(writeBlock m (flip v t),p),?_,?_⟩
    · have he : Function.invFun e p = j := Function.leftInverse_invFun e.injective j
      dsimp only [dec]
      rw [he,roundtrip,show (j.2.2.val:ℤ) = weight v m from Int.toNat_of_nonneg hv.1,
        recover_eq h₁]
      have hundo := undoMask r b x
      funext i
      have hu := congrFun hundo i.val
      change mask r b (flip (trim m (flip v t)) t) i.val = u i
      change mask r b v i.val = x i.val at hu
      have hh : flip (trim m (flip v t)) t i.val = v i.val := by
        simp only [flip,trim,i.isLt,ite_true]
        split <;> simp
      unfold mask at hu ⊢
      rw [hh,hu]
      simp [x,readBlock]
    dsimp only
    rw [roundtrip,trim_weight,h₀.1.2]
    ring
  choose enc hdec hweight using hex
  exact ⟨enc,dec,hdec,hweight⟩

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Balance
end

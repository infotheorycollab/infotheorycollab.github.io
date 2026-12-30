import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Defs
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CitedInputs
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.GvOuterCode
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.AsyncShiftCoding
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Theorem 3(1) Part 1: Eligibility, Channel Marginalization, and Shift Averaging

Core building blocks for Theorem 3(1) (`C_async(W) ⊆ C_α(W)`):
1. `isUserElig` & `card_not_userElig_shift_le`: single-user window eligibility and `O(L)` bound
   on ineligible nominal indices.
2. `mac_power_subwindow_sum`: marginalization of `W.power N` onto a contiguous sub-window.
3. `ShiftAlpha`, `shiftZ1`, `shiftZ2`, `shiftProdDist`, `shiftEquiv`, `avg_shift_slice_eq`:
   uniform shift averaging over `(z₁, z₂) ∈ (Fin B → Fin M₁) × (Fin B → Fin M₂)`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.PartiallyAsynchronousMac

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-! ### 1. Single-User Window Eligibility & Count of Ineligible Indices -/

/-- For a single user with long blocklength `n`, short blocklength `m > 0`, `B = n / m`,
    decoder radius `L`, and delay `δ ≤ d < n`, a nominal index `a` (representing the window
    `[(a - L) * m, (a + L + 1) * m)`) is *user-eligible* if the window lies wholly inside
    one unpadded long block (`blk ∈ {-1, 0, +1}`) with a 1-block margin from the left edge. -/
def isUserElig (B m n d L δ a : ℕ) : Prop :=
  L ≤ a ∧ (a + L + 1) * m ≤ n + d ∧
  ( ((a + L + 1) * m ≤ δ ∧ m ≤ n - δ + (a - L) * m ∧ n - δ + (a + L + 1) * m ≤ B * m) ∨
    (δ + m ≤ (a - L) * m ∧ (a + L + 1) * m ≤ δ + B * m) ∨
    (δ + n + m ≤ (a - L) * m ∧ (a + L + 1) * m ≤ δ + n + B * m) )

instance (B m n d L δ a : ℕ) : Decidable (isUserElig B m n d L δ a) := by
  unfold isUserElig; infer_instance

/-- For any fixed `q₀ ≤ d / m` and any delay `δ ≤ d`, the number of `k ∈ Fin B`
    for which `q₀ + k` fails `isUserElig B m n d L δ` is at most `6 * L + 18`. -/
lemma card_not_userElig_shift_le {B m n d L δ q₀ : ℕ} (hm : 0 < m)
    (hBm : B * m ≤ n) (hnBm : n < (B + 1) * m) (hδ : δ ≤ d) (hd : d < n) (hq₀ : q₀ ≤ d / m)
    (hL : 1 ≤ L) (hB : 2 * L + 4 ≤ B) :
    ((Finset.univ : Finset (Fin B)).filter (fun k =>
      ¬ isUserElig B m n d L δ (q₀ + k.val))).card ≤ 6 * L + 18 := by
  let bad1 : Finset (Fin B) := Finset.univ.filter (fun k => q₀ + k.val < L + 2)
  let bad2 : Finset (Fin B) := Finset.univ.filter (fun k => δ / m ≤ q₀ + k.val + L + 2 ∧ q₀ + k.val < δ / m + L + 2)
  let bad3 : Finset (Fin B) := Finset.univ.filter (fun k => δ / m + B ≤ q₀ + k.val + L + 2 ∧ q₀ + k.val < δ / m + B + L + 4)
  let bad4 : Finset (Fin B) := Finset.univ.filter (fun k => (n + d) / m ≤ q₀ + k.val + L + 2)
  have hsub : (Finset.univ : Finset (Fin B)).filter (fun k => ¬ isUserElig B m n d L δ (q₀ + k.val)) ⊆
      bad1 ∪ bad2 ∪ bad3 ∪ bad4 := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, bad1, bad2, bad3, bad4] at hk ⊢
    by_contra h
    push_neg at h
    rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    apply hk
    have hδeq : δ = (δ / m) * m + δ % m := (Nat.div_add_mod' δ m).symm
    have hδr : δ % m < m := Nat.mod_lt δ hm
    have hndeq : n + d = ((n + d) / m) * m + (n + d) % m := (Nat.div_add_mod' (n + d) m).symm
    have hwin : (q₀ + k.val + L + 1) * m ≤ n + d := by
      have : (q₀ + k.val + L + 1) * m ≤ ((n + d) / m) * m := Nat.mul_le_mul_right m (by omega)
      omega
    refine ⟨by omega, hwin, ?_⟩
    by_cases hlt1 : q₀ + k.val + L + 2 ≤ δ / m
    · -- Block -1
      left
      refine ⟨?_, ?_, ?_⟩
      · have : (q₀ + k.val + L + 1) * m ≤ (δ / m) * m := Nat.mul_le_mul_right m (by omega)
        omega
      · have : 1 * m ≤ (q₀ + k.val - L) * m := Nat.mul_le_mul_right m (by omega)
        rw [one_mul] at this; omega
      · have h2m : (q₀ + k.val + L + 2) * m ≤ (δ / m) * m := Nat.mul_le_mul_right m hlt1
        have hadd : (q₀ + k.val + L + 2) * m = (q₀ + k.val + L + 1) * m + m := by
          rw [← Nat.succ_mul]
        have hBm1 : (B + 1) * m = B * m + m := by rw [add_mul, one_mul]
        omega
    · by_cases hlt2 : q₀ + k.val + L + 2 ≤ δ / m + B
      · -- Block 0
        have hge : δ / m + L + 2 ≤ q₀ + k.val := h2 (by omega)
        right; left
        refine ⟨?_, ?_⟩
        · have : (δ / m + 2) * m ≤ (q₀ + k.val - L) * m := Nat.mul_le_mul_right m (by omega)
          have h2m : (δ / m + 2) * m = (δ / m) * m + m + m := by ring
          omega
        · have : (q₀ + k.val + L + 1) * m ≤ (δ / m + B) * m := Nat.mul_le_mul_right m (by omega)
          rw [add_mul (δ / m) B m] at this; omega
      · -- Block +1
        have hge : δ / m + B + L + 4 ≤ q₀ + k.val := h3 (by omega)
        right; right
        refine ⟨?_, ?_⟩
        · have : (δ / m + B + 3) * m ≤ (q₀ + k.val - L) * m := Nat.mul_le_mul_right m (by omega)
          have h1m : (δ / m + B + 3) * m = (δ / m) * m + (B + 1) * m + m + m := by ring
          omega
        · have h1m : (q₀ + k.val + L + 2) * m ≤ n + d := by
            have := Nat.mul_le_mul_right m (show q₀ + k.val + L + 2 ≤ (n + d) / m by omega)
            omega
          have h2m : (q₀ + k.val + L + 2) * m = (q₀ + k.val + L + 1) * m + m := by rw [← Nat.succ_mul]
          have hBm1 : (B + 1) * m = B * m + m := by rw [add_mul, one_mul]
          omega
  have hb1 : bad1.card ≤ L + 2 := by
    have hcard := Finset.card_le_card_of_injOn (f := fun k : Fin B => q₀ + k.val)
      (s := bad1) (t := Finset.range (L + 2))
      (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2)
      (fun a _ b _ hab => by dsimp only at hab; exact Fin.ext (by omega))
    simpa [Finset.card_range] using hcard
  have hb2 : bad2.card ≤ 2 * L + 4 := by
    have hcard := Finset.card_le_card_of_injOn (f := fun k : Fin B => q₀ + k.val + L + 2 - δ / m)
      (s := bad2) (t := Finset.range (2 * L + 4))
      (fun k hk => by
        have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
        exact Finset.mem_range.mpr (by dsimp only; omega))
      (fun a ha b hb hab => by
        have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        dsimp only at ha' hb' hab; exact Fin.ext (by omega))
    simpa [Finset.card_range] using hcard
  have hb3 : bad3.card ≤ 2 * L + 6 := by
    have hcard := Finset.card_le_card_of_injOn (f := fun k : Fin B => q₀ + k.val + L + 2 - (δ / m + B))
      (s := bad3) (t := Finset.range (2 * L + 6))
      (fun k hk => by
        have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
        exact Finset.mem_range.mpr (by dsimp only; omega))
      (fun a ha b hb hab => by
        have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        dsimp only at ha' hb' hab; exact Fin.ext (by omega))
    simpa [Finset.card_range] using hcard
  have hb4 : bad4.card ≤ L + 6 := by
    have hupper : ∀ k : Fin B, q₀ + k.val ≤ (n + d) / m + 2 := fun k => by
      have h1 : (q₀ + k.val) * m < (n + d) + 2 * m := by
        have hq : q₀ * m ≤ d := le_trans (Nat.mul_le_mul_right m hq₀) (Nat.div_mul_le_self d m)
        have hk : k.val * m < B * m := Nat.mul_lt_mul_of_pos_right k.isLt hm
        rw [add_mul]; omega
      have hnd : n + d < ((n + d) / m + 1) * m := by
        have := Nat.div_add_mod' (n + d) m
        have := Nat.mod_lt (n + d) hm
        rw [add_mul, one_mul]; omega
      have h2 : (q₀ + k.val) * m < ((n + d) / m + 3) * m := by
        have : ((n + d) / m + 3) * m = ((n + d) / m + 1) * m + 2 * m := by ring
        omega
      have := Nat.lt_of_mul_lt_mul_right h2
      omega
    have hcard := Finset.card_le_card_of_injOn (f := fun k : Fin B => q₀ + k.val + L + 2 - (n + d) / m)
      (s := bad4) (t := Finset.range (L + 6))
      (fun k hk => by
        have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
        have hu := hupper k
        exact Finset.mem_range.mpr (by dsimp only; omega))
      (fun a ha b hb hab => by
        have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        dsimp only at ha' hb' hab; exact Fin.ext (by omega))
    simpa [Finset.card_range] using hcard
  calc ((Finset.univ : Finset (Fin B)).filter _).card
      ≤ (bad1 ∪ bad2 ∪ bad3 ∪ bad4).card := Finset.card_le_card hsub
    _ ≤ bad1.card + bad2.card + bad3.card + bad4.card := by
        have := Finset.card_union_le (bad1 ∪ bad2 ∪ bad3) bad4
        have := Finset.card_union_le (bad1 ∪ bad2) bad3
        have := Finset.card_union_le bad1 bad2
        omega
    _ ≤ 6 * L + 18 := by omega

/-! ### 2. Channel Marginalization onto a Contiguous Sub-Window -/

/-- Marginalization of `W.power N` onto a contiguous sub-window `[start, start + K)`:
    summing over all outputs outside `[start, start + K)` leaves `W.power K`. -/
lemma mac_power_subwindow_sum {N K : ℕ} (W : MACChannel X₁ X₂ Y)
    (start : ℕ) (hK : start + K ≤ N)
    (x : Fin N → X₁ × X₂) (f : (Fin K → Y) → ℝ) :
    ∑ y : Fin N → Y, (W.power N).trans x y *
        f (fun t : Fin K => y ⟨start + t.val, by have := t.isLt; omega⟩) =
      ∑ y' : Fin K → Y, (W.power K).trans
        (fun t : Fin K => x ⟨start + t.val, by have := t.isLt; omega⟩) y' * f y' := by
  let Compl := {i : Fin N // ¬ (start ≤ i.val ∧ i.val < start + K)}
  let e : (Fin N → Y) ≃ (Fin K → Y) × (Compl → Y) :=
    { toFun := fun y =>
        (fun t => y ⟨start + t.val, by have := t.isLt; omega⟩, fun c => y c.val)
      invFun := fun p i =>
        if h : start ≤ i.val ∧ i.val < start + K then
          p.1 ⟨i.val - start, by omega⟩
        else p.2 ⟨i, h⟩
      left_inv := fun y => by
        funext i; dsimp only
        split_ifs with h
        · congr 1; apply Fin.ext; dsimp only; omega
        · rfl
      right_inv := fun ⟨y₁, y₂⟩ => by
        apply Prod.ext
        · funext t; dsimp only
          have h : start ≤ start + t.val ∧ start + t.val < start + K := ⟨Nat.le_add_right _ _, by have := t.isLt; omega⟩
          rw [dif_pos h]
          congr 1; apply Fin.ext; dsimp only; omega
        · funext c; dsimp only
          rw [dif_neg c.property] }
  let eIdx : Fin N ≃ Fin K ⊕ Compl :=
    { toFun := fun i =>
        if h : start ≤ i.val ∧ i.val < start + K then
          Sum.inl ⟨i.val - start, by omega⟩
        else Sum.inr ⟨i, h⟩
      invFun := fun s => match s with
        | Sum.inl t => ⟨start + t.val, by have := t.isLt; omega⟩
        | Sum.inr c => c.val
      left_inv := fun i => by
        dsimp only; split_ifs with h
        · apply Fin.ext; dsimp only; omega
        · rfl
      right_inv := fun s => by
        cases s with
        | inl t =>
          have h : start ≤ start + t.val ∧ start + t.val < start + K := ⟨Nat.le_add_right _ _, by have := t.isLt; omega⟩
          dsimp only; rw [dif_pos h]
          congr 1; apply Fin.ext; dsimp only; omega
        | inr c =>
          dsimp only; rw [dif_neg c.property] }
  have hprod_split : ∀ y : Fin N → Y,
      (W.power N).trans x y =
        (W.power K).trans (fun t => x ⟨start + t.val, by have := t.isLt; omega⟩) (e y).1 *
        ∏ c : Compl, W.trans (x c.val) ((e y).2 c) := fun y => by
    simp only [DMC.power]
    rw [Fintype.prod_equiv eIdx _ (fun s => match s with
        | Sum.inl t => W.trans (x ⟨start + t.val, by have := t.isLt; omega⟩) (y ⟨start + t.val, by have := t.isLt; omega⟩)
        | Sum.inr c => W.trans (x c.val) (y c.val))]
    · rw [Fintype.prod_sum_type]; rfl
    · intro i
      by_cases h : start ≤ i.val ∧ i.val < start + K
      · have he : eIdx i = Sum.inl ⟨i.val - start, by omega⟩ := by simp only [eIdx, Equiv.coe_fn_mk, dif_pos h]
        rw [he]; dsimp only
        have heq : (⟨start + (i.val - start), by omega⟩ : Fin N) = i := Fin.ext (by dsimp only; omega)
        rw [heq]
      · have he : eIdx i = Sum.inr ⟨i, h⟩ := by simp only [eIdx, Equiv.coe_fn_mk, dif_neg h]
        rw [he]
  rw [Fintype.sum_equiv e _ (fun p =>
      (W.power K).trans (fun t => x ⟨start + t.val, by have := t.isLt; omega⟩) p.1 *
      (∏ c : Compl, W.trans (x c.val) (p.2 c)) * f p.1)]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y' _ => ?_
    calc ∑ y₂ : Compl → Y, (W.power K).trans (fun t => x ⟨start + t.val, by have := t.isLt; omega⟩) y' *
            (∏ c : Compl, W.trans (x c.val) (y₂ c)) * f y'
        = (W.power K).trans (fun t => x ⟨start + t.val, by have := t.isLt; omega⟩) y' * f y' *
            ∑ y₂ : Compl → Y, ∏ c : Compl, W.trans (x c.val) (y₂ c) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = (W.power K).trans (fun t => x ⟨start + t.val, by have := t.isLt; omega⟩) y' * f y' := by
          rw [← Fintype.prod_sum]
          have h1 : (∏ c : Compl, ∑ y_c : Y, W.trans (x c.val) y_c) = 1 :=
            Finset.prod_eq_one fun c _ => W.sum_one (x c.val)
          rw [h1, mul_one]
  · intro y; rw [hprod_split y]; rfl

/-! ### 3. Uniform Shift Averaging -/

/-- Dependent alphabet for the combined shift vector `z : Fin (B + B) → ...`
    (`i < B` is user 1's shift in `Fin M₁`, `i ≥ B` is user 2's shift in `Fin M₂`). -/
def ShiftAlpha (B M₁ M₂ : ℕ) (i : Fin (B + B)) : Type :=
  if i.val < B then Fin M₁ else Fin M₂

instance (B M₁ M₂ : ℕ) (i : Fin (B + B)) : Fintype (ShiftAlpha B M₁ M₂ i) := by
  unfold ShiftAlpha; split_ifs <;> infer_instance

instance (B M₁ M₂ : ℕ) (i : Fin (B + B)) : DecidableEq (ShiftAlpha B M₁ M₂ i) := by
  unfold ShiftAlpha; split_ifs <;> infer_instance

/-- Extract user 1's shift vector `z₁ : Fin B → Fin M₁` from a combined shift vector `z`. -/
def shiftZ1 {B M₁ M₂ : ℕ} (z : ∀ i : Fin (B + B), ShiftAlpha B M₁ M₂ i) (j : Fin B) : Fin M₁ :=
  cast (by unfold ShiftAlpha; rw [if_pos j.isLt]) (z ⟨j.val, by omega⟩)

/-- Extract user 2's shift vector `z₂ : Fin B → Fin M₂` from a combined shift vector `z`. -/
def shiftZ2 {B M₁ M₂ : ℕ} (z : ∀ i : Fin (B + B), ShiftAlpha B M₁ M₂ i) (j : Fin B) : Fin M₂ :=
  cast (by unfold ShiftAlpha; rw [if_neg (show ¬ B + j.val < B by omega)]) (z ⟨B + j.val, by omega⟩)

/-- Uniform product distribution on combined shift vectors `(z₁, z₂)`. -/
noncomputable def shiftProdDist {B M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    ProbDist (∀ i : Fin (B + B), ShiftAlpha B M₁ M₂ i) :=
  piProdDist (fun i =>
    @ProbDist.uniform (ShiftAlpha B M₁ M₂ i) _ (by
      unfold ShiftAlpha; split_ifs
      · exact ⟨⟨0, hM₁⟩⟩
      · exact ⟨⟨0, hM₂⟩⟩))

/-- Equivalence between `∀ i : Fin (B + B), ShiftAlpha B M₁ M₂ i` and `(Fin B → Fin M₁) × (Fin B → Fin M₂)`. -/
def shiftEquiv (B M₁ M₂ : ℕ) :
    (∀ i : Fin (B + B), ShiftAlpha B M₁ M₂ i) ≃ (Fin B → Fin M₁) × (Fin B → Fin M₂) where
  toFun z := (shiftZ1 z, shiftZ2 z)
  invFun p i :=
    if h : i.val < B then
      cast (by unfold ShiftAlpha; rw [if_pos h]) (p.1 ⟨i.val, h⟩)
    else
      cast (by unfold ShiftAlpha; rw [if_neg h]) (p.2 ⟨i.val - B, by omega⟩)
  left_inv z := by
    funext i; dsimp only [shiftZ1, shiftZ2]
    split_ifs with h
    · simp only [cast_cast, cast_eq]
    · have hi : (⟨B + (i.val - B), by omega⟩ : Fin (B + B)) = i := Fin.ext (by dsimp only; omega)
      have hcast : ∀ (j : Fin (B + B)) (hj : j = i) (h1 : ShiftAlpha B M₁ M₂ j = Fin M₂)
          (h2 : Fin M₂ = ShiftAlpha B M₁ M₂ i),
          cast h2 (cast h1 (z j)) = z i := by
        rintro j rfl h1 h2; simp
      exact hcast ⟨B + (i.val - B), by omega⟩ hi _ _
  right_inv p := by
    rcases p with ⟨z₁, z₂⟩
    apply Prod.ext
    · funext j; dsimp only [shiftZ1]
      rw [dif_pos j.isLt]; simp only [cast_cast, cast_eq]
    · funext j; dsimp only [shiftZ2]
      have hnot : ¬ B + j.val < B := by omega
      rw [dif_neg hnot]; simp only [cast_cast, cast_eq]
      congr 1; apply Fin.ext; dsimp only; omega

/-- Uniformity of `shiftProdDist`: every `z` has pmf `1 / (M₁^B * M₂^B)`. -/
lemma shiftProdDist_pmf {B M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (z : ∀ i : Fin (B + B), ShiftAlpha B M₁ M₂ i) :
    (shiftProdDist hM₁ hM₂).pmf z = 1 / ((M₁ : ℝ) ^ B * (M₂ : ℝ) ^ B) := by
  unfold shiftProdDist piProdDist ProbDist.uniform
  dsimp only
  have hcard : ∀ i : Fin (B + B), (Fintype.card (ShiftAlpha B M₁ M₂ i) : ℝ) =
      if i.val < B then (M₁ : ℝ) else (M₂ : ℝ) := fun i => by
    unfold ShiftAlpha; split_ifs <;> simp
  simp_rw [hcard]
  rw [Finset.prod_div_distrib, Finset.prod_const_one]
  congr 1
  let e : Fin (B + B) ≃ Fin B ⊕ Fin B := finSumFinEquiv.symm
  rw [Fintype.prod_equiv e _ (fun s => match s with | Sum.inl _ => (M₁ : ℝ) | Sum.inr _ => (M₂ : ℝ))]
  · rw [Fintype.prod_sum_type, Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro i
    rcases hi : e i with j | j
    · have hij : i = finSumFinEquiv (Sum.inl j) := by
        simpa [e] using congrArg finSumFinEquiv hi
      subst hij
      simp [finSumFinEquiv, Fin.castAdd]
    · have hij : i = finSumFinEquiv (Sum.inr j) := by
        simpa [e] using congrArg finSumFinEquiv hi
      subst hij
      simp [finSumFinEquiv, Fin.natAdd]

/-- Averaging any function of a contiguous `(2*L+2)`-slice of shifted labels over uniform `z₁, z₂`
    reduces to the uniform average over `(Fin (2*L+2) → Fin M₁) × (Fin (2*L+2) → Fin M₂)`. -/
lemma avg_shift_slice_eq {B L M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (base₁ base₂ : ℕ) (hb₁ : base₁ + (2 * L + 1) < B) (hb₂ : base₂ + (2 * L + 1) < B)
    (w₁ : Fin B → Fin M₁) (w₂ : Fin B → Fin M₂)
    (g : (Fin (2 * L + 2) → Fin M₁) → (Fin (2 * L + 2) → Fin M₂) → ℝ) :
    distExpect (shiftProdDist (B := B) hM₁ hM₂) (fun z =>
      g (fun blk : Fin (2 * L + 2) => shiftAdd hM₁ (w₁ ⟨base₁ + blk.val, by have := blk.isLt; omega⟩)
            (shiftZ1 z ⟨base₁ + blk.val, by have := blk.isLt; omega⟩))
        (fun blk : Fin (2 * L + 2) => shiftAdd hM₂ (w₂ ⟨base₂ + blk.val, by have := blk.isLt; omega⟩)
            (shiftZ2 z ⟨base₂ + blk.val, by have := blk.isLt; omega⟩))) =
    (1 / (((M₁ * M₂ : ℕ) ^ (2 * L + 2) : ℕ) : ℝ)) *
      ∑ m₁s : Fin (2 * L + 2) → Fin M₁, ∑ m₂s : Fin (2 * L + 2) → Fin M₂, g m₁s m₂s := by
  have hsingle : ∀ {M : ℕ} (hM : 0 < M) (base : ℕ) (hb : base + (2 * L + 1) < B)
      (w : Fin B → Fin M) (h : (Fin (2 * L + 2) → Fin M) → ℝ),
      ∑ z : Fin B → Fin M, h (fun blk : Fin (2 * L + 2) =>
        shiftAdd hM (w ⟨base + blk.val, by have := blk.isLt; omega⟩)
          (z ⟨base + blk.val, by have := blk.isLt; omega⟩)) =
      ((M : ℝ) ^ (B - (2 * L + 2))) * ∑ ms : Fin (2 * L + 2) → Fin M, h ms := by
    intro M hM base hb w h
    let Compl := {j : Fin B // ¬ (base ≤ j.val ∧ j.val < base + (2 * L + 2))}
    let e : (Fin B → Fin M) ≃ (Fin (2 * L + 2) → Fin M) × (Compl → Fin M) :=
      { toFun := fun z =>
          (fun blk => shiftAdd hM (w ⟨base + blk.val, by have := blk.isLt; omega⟩)
              (z ⟨base + blk.val, by have := blk.isLt; omega⟩),
           fun c => z c.val)
        invFun := fun p j =>
          if hj : base ≤ j.val ∧ j.val < base + (2 * L + 2) then
            (shiftAddEquiv hM (w j)).symm (p.1 ⟨j.val - base, by omega⟩)
          else p.2 ⟨j, hj⟩
        left_inv := fun z => by
          funext j; dsimp only
          split_ifs with hj
          · have heq : (⟨base + (j.val - base), by omega⟩ : Fin B) = j := Fin.ext (by dsimp only; omega)
            rw [heq]; exact (shiftAddEquiv hM (w j)).left_inv (z j)
          · rfl
        right_inv := fun ⟨ms, r⟩ => by
          apply Prod.ext
          · funext blk; dsimp only
            have hj : base ≤ base + blk.val ∧ base + blk.val < base + (2 * L + 2) :=
              ⟨Nat.le_add_right _ _, by have := blk.isLt; omega⟩
            rw [dif_pos hj]
            have heq : (⟨base + blk.val - base, by omega⟩ : Fin (2 * L + 2)) = blk := Fin.ext (by dsimp only; omega)
            rw [heq]; exact (shiftAddEquiv hM _).right_inv (ms blk)
          · funext c; dsimp only; rw [dif_neg c.property] }
    rw [Fintype.sum_equiv e (fun z => h (fun blk : Fin (2 * L + 2) =>
        shiftAdd hM (w ⟨base + blk.val, by have := blk.isLt; omega⟩)
          (z ⟨base + blk.val, by have := blk.isLt; omega⟩))) (fun p => h p.1) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hcardC : Fintype.card Compl = B - (2 * L + 2) := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have hsub : Fintype.card {j : Fin B // base ≤ j.val ∧ j.val < base + (2 * L + 2)} = 2 * L + 2 := by
        let eS : Fin (2 * L + 2) ≃ {j : Fin B // base ≤ j.val ∧ j.val < base + (2 * L + 2)} :=
          { toFun := fun blk => ⟨⟨base + blk.val, by have := blk.isLt; omega⟩,
              ⟨Nat.le_add_right _ _, by dsimp only; have := blk.isLt; omega⟩⟩
            invFun := fun j => ⟨j.val.val - base, by have := j.property; omega⟩
            left_inv := fun blk => Fin.ext (by dsimp only; omega)
            right_inv := fun j => Subtype.ext (Fin.ext (by dsimp only; have := j.property; omega)) }
        rw [← Fintype.card_congr eS, Fintype.card_fin]
      rw [hsub]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcardC, nsmul_eq_mul]
    rw [← Finset.mul_sum]; push_cast; rfl
  unfold distExpect
  simp_rw [shiftProdDist_pmf hM₁ hM₂]
  rw [← Finset.mul_sum]
  rw [Fintype.sum_equiv (shiftEquiv B M₁ M₂)
      (fun z => g (fun blk => shiftAdd hM₁ (w₁ ⟨base₁ + blk.val, by have := blk.isLt; omega⟩)
          (shiftZ1 z ⟨base₁ + blk.val, by have := blk.isLt; omega⟩))
        (fun blk => shiftAdd hM₂ (w₂ ⟨base₂ + blk.val, by have := blk.isLt; omega⟩)
          (shiftZ2 z ⟨base₂ + blk.val, by have := blk.isLt; omega⟩)))
      (fun p => g (fun blk => shiftAdd hM₁ (w₁ ⟨base₁ + blk.val, by have := blk.isLt; omega⟩)
          (p.1 ⟨base₁ + blk.val, by have := blk.isLt; omega⟩))
        (fun blk => shiftAdd hM₂ (w₂ ⟨base₂ + blk.val, by have := blk.isLt; omega⟩)
          (p.2 ⟨base₂ + blk.val, by have := blk.isLt; omega⟩))) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp_rw [hsingle hM₂ base₂ hb₂ w₂]
  rw [← Finset.mul_sum]
  rw [hsingle hM₁ base₁ hb₁ w₁ (fun m₁s => ∑ m₂s, g m₁s m₂s)]
  have hM₁_ne : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM₁.ne'
  have hM₂_ne : (M₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM₂.ne'
  have hB1 : 2 * L + 2 ≤ B := by omega
  have hpow1 : (M₁ : ℝ) ^ (B - (2 * L + 2)) * (M₁ : ℝ) ^ (2 * L + 2) = (M₁ : ℝ) ^ B := by
    rw [← pow_add, Nat.sub_add_cancel hB1]
  have hpow2 : (M₂ : ℝ) ^ (B - (2 * L + 2)) * (M₂ : ℝ) ^ (2 * L + 2) = (M₂ : ℝ) ^ B := by
    rw [← pow_add, Nat.sub_add_cancel hB1]
  have hden : (((M₁ * M₂ : ℕ) ^ (2 * L + 2) : ℕ) : ℝ) = (M₁ : ℝ) ^ (2 * L + 2) * (M₂ : ℝ) ^ (2 * L + 2) := by
    push_cast; rw [mul_pow]
  rw [hden]
  have hfact : 1 / ((M₁ : ℝ) ^ B * (M₂ : ℝ) ^ B) * ((M₂ : ℝ) ^ (B - (2 * L + 2)) * (M₁ : ℝ) ^ (B - (2 * L + 2))) =
      1 / ((M₁ : ℝ) ^ (2 * L + 2) * (M₂ : ℝ) ^ (2 * L + 2)) := by
    rw [← hpow1, ← hpow2]
    field_simp
  calc 1 / ((M₁ : ℝ) ^ B * (M₂ : ℝ) ^ B) *
        ((M₂ : ℝ) ^ (B - (2 * L + 2)) * ((M₁ : ℝ) ^ (B - (2 * L + 2)) *
          ∑ m₁s, ∑ m₂s, g m₁s m₂s))
      = (1 / ((M₁ : ℝ) ^ B * (M₂ : ℝ) ^ B) * ((M₂ : ℝ) ^ (B - (2 * L + 2)) * (M₁ : ℝ) ^ (B - (2 * L + 2)))) *
          ∑ m₁s, ∑ m₂s, g m₁s m₂s := by ring
    _ = 1 / ((M₁ : ℝ) ^ (2 * L + 2) * (M₂ : ℝ) ^ (2 * L + 2)) * ∑ m₁s, ∑ m₂s, g m₁s m₂s := by
          rw [hfact]

end InfoTheory.PaperProofs.PartiallyAsynchronousMac

import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.BucketLaw
import InfoTheory.Core.Entropy
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

/-- The label of the single letter that retains multiple jets. -/
def largeBucket {q : ℕ} (hq : 0 < q) : Fin q := ⟨q - 1, by omega⟩

/-- The actual order-two alphabet restriction. The first `q-1`
second digits with zero first digit are the singleton letters. -/
def retainedLetter {q : ℕ} (hq : 0 < q) (x : Fin 49 × Fin 49) : Fin q :=
  if h : x.1 = 0 ∧ x.2.val < q - 1 then ⟨x.2.val, by omega⟩ else largeBucket hq

def zeroTier (q : ℕ) : Finset (Fin 49 × Fin 49) :=
  ({0} : Finset (Fin 49)) ×ˢ univ.filter (fun b : Fin 49 => q - 1 ≤ b.val)

def nonzeroTier : Finset (Fin 49 × Fin 49) :=
  ((univ : Finset (Fin 49)).erase 0) ×ˢ univ

theorem zeroTier_card {q : ℕ} (hq₁ : 1 ≤ q) (hq₂ : q ≤ 49) :
    (zeroTier q).card = 50 - q := by
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin 49)))
    (fun b : Fin 49 => b.val < q - 1)
  rw [Fin.card_filter_val_lt, Nat.min_eq_right (by omega), card_univ, Fintype.card_fin] at hc
  rw [zeroTier, card_product, card_singleton, one_mul]
  simp only [not_lt] at hc
  omega

theorem nonzeroTier_card : nonzeroTier.card = 2352 := by
  norm_num [nonzeroTier, card_product, card_erase_of_mem]

theorem jetTiers_disjoint (q : ℕ) : Disjoint (zeroTier q) nonzeroTier := by
  apply disjoint_left.mpr
  rintro ⟨a, b⟩ ha hb
  simp only [zeroTier, nonzeroTier, mem_product, mem_singleton, mem_filter, mem_univ, true_and,
    mem_erase, and_true] at ha hb
  exact hb ha.1

theorem retainedLetter_largeBucket_iff {q : ℕ} (hq : 0 < q) (x : Fin 49 × Fin 49) :
    retainedLetter hq x = largeBucket hq ↔ x ∈ zeroTier q ∨ x ∈ nonzeroTier := by
  by_cases h : x.1 = 0 ∧ x.2.val < q - 1
  · have hne : retainedLetter hq x ≠ largeBucket hq := by
      intro he
      have hv := congrArg Fin.val he
      rw [retainedLetter, dif_pos h] at hv
      exact h.2.ne hv
    simp only [hne, false_iff, zeroTier, nonzeroTier, mem_product, mem_filter, mem_singleton,
      mem_univ, true_and, mem_erase, and_true]
    rintro (hz | hn)
    · exact (not_le.mpr h.2) hz.2
    · exact hn h.1
  · rw [retainedLetter, dif_neg h, eq_self_iff_true]
    simp only [zeroTier, nonzeroTier, mem_product, mem_singleton, mem_filter, mem_univ,
      true_and, mem_erase, and_true, true_iff]
    by_cases h₁ : x.1 = 0
    · exact Or.inl ⟨h₁, le_of_not_gt (fun h₂ => h ⟨h₁, h₂⟩)⟩
    · exact Or.inr h₁

theorem retainedLetter_singleton_iff {q : ℕ} (hq : 0 < q) (hq₂ : q ≤ 49)
    {a : Fin q} (ha : a ≠ largeBucket hq) (x : Fin 49 × Fin 49) :
    retainedLetter hq x = a ↔ x = (0, ⟨a.val, by omega⟩) := by
  have ha' : a.val < q - 1 := by
    have hne : a.val ≠ q - 1 := fun h => ha (Fin.ext h)
    omega
  by_cases h : x.1 = 0 ∧ x.2.val < q - 1
  · rw [retainedLetter, dif_pos h]
    constructor
    · intro he
      have hv : x.2.val = a.val := congrArg (fun b : Fin q => b.val) he
      exact Prod.ext h.1 (Fin.ext hv)
    · intro he
      exact Fin.ext (congrArg (fun p : Fin 49 × Fin 49 => p.2.val) he)
  · rw [retainedLetter, dif_neg h]
    constructor
    · exact fun he => (ha he.symm).elim
    · rintro rfl
      exact (h ⟨rfl, ha'⟩).elim

/-- Conditional jet law of a letter in the actual partition. -/
noncomputable def orderTwoConditionalMass {q : ℕ} (hq : 0 < q) (t : ℝ)
    (a : Fin q) (x : Fin 49 × Fin 49) : ℝ :=
  if a = largeBucket hq then twoTierMass (zeroTier q) nonzeroTier t x
  else if retainedLetter hq x = a then 1 else 0

theorem orderTwoConditionalMass_zero {q : ℕ} (hq : 0 < q) (t : ℝ) (a : Fin q)
    (x : Fin 49 × Fin 49) (hx : retainedLetter hq x ≠ a) :
    orderTwoConditionalMass hq t a x = 0 := by
  by_cases ha : a = largeBucket hq
  · subst a
    have hnot := mt (retainedLetter_largeBucket_iff hq x).mpr hx
    simp [orderTwoConditionalMass, twoTierMass, not_or.mp hnot]
  · simp [orderTwoConditionalMass, ha, hx]

theorem orderTwoConditionalMass_sum {q : ℕ} (hq : 0 < q) (hq₂ : q ≤ 49) (t : ℝ) (a : Fin q) :
    ∑ x, orderTwoConditionalMass hq t a x = 1 := by
  by_cases ha : a = largeBucket hq
  · have hZ : (zeroTier q).Nonempty := card_pos.mp (by rw [zeroTier_card (by omega) hq₂]; omega)
    have hN : nonzeroTier.Nonempty := card_pos.mp (by rw [nonzeroTier_card]; decide)
    simpa only [orderTwoConditionalMass, if_pos ha] using twoTierMass_sum hZ hN t
  · simp only [orderTwoConditionalMass, if_neg ha, retainedLetter_singleton_iff hq hq₂ ha,
      sum_ite_eq', mem_univ, if_true]

theorem orderTwoConditionalMass_sq {q : ℕ} (hq : 0 < q) (hq₂ : q ≤ 49) (t : ℝ) (a : Fin q) :
    ∑ x, orderTwoConditionalMass hq t a x ^ 2 =
      if a = largeBucket hq then (1 - t)^2 / ((50 - q : ℕ) : ℝ) + t^2 / 2352 else 1 := by
  by_cases ha : a = largeBucket hq
  · have hZ : (zeroTier q).Nonempty := card_pos.mp (by rw [zeroTier_card (by omega) hq₂]; omega)
    have hN : nonzeroTier.Nonempty := card_pos.mp (by rw [nonzeroTier_card]; decide)
    simpa only [orderTwoConditionalMass, if_pos ha, zeroTier_card (by omega) hq₂, nonzeroTier_card,
      Nat.cast_ofNat] using twoTierMass_sq (jetTiers_disjoint q) hZ hN t
  · simp [orderTwoConditionalMass, ha, retainedLetter_singleton_iff hq hq₂ ha, ite_pow]

/-- The first-digit marginal of the actual order-two conditional law. -/
theorem orderTwoConditionalMass_prefix {q : ℕ} (hq : 0 < q) (hq₂ : q ≤ 49) (t : ℝ)
    (a : Fin q) (j : Fin 49) :
    (∑ b : Fin 49, orderTwoConditionalMass hq t a (j, b)) =
      if j = 0 then (if a = largeBucket hq then 1 - t else 1)
      else if a = largeBucket hq then t / 48 else 0 := by
  by_cases ha : a = largeBucket hq
  · simp only [orderTwoConditionalMass, if_pos ha]
    rw [twoTierMass_on (zeroTier q) nonzeroTier t (fun b : Fin 49 => (j, b))]
    rw [zeroTier_card (by omega) hq₂, nonzeroTier_card]
    by_cases hj : j = 0
    · subst j
      have hZ : (univ.filter (fun b : Fin 49 => (0, b) ∈ zeroTier q)).card = 50 - q := by
        simpa [zeroTier, card_product] using zeroTier_card (by omega : 1 ≤ q) hq₂
      have hk : ((50 - q : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 50 - q ≠ 0 by omega)
      simp only [hZ, nonzeroTier, mem_product, mem_erase, ne_eq, eq_self_iff_true, not_true_eq_false,
        false_and, filter_false, card_empty, Nat.cast_zero, zero_mul, add_zero, if_true]
      field_simp [hk]
      <;> ring
    · have hj' : (0 : Fin 49) ≠ j := Ne.symm hj
      simp [zeroTier, nonzeroTier, hj, hj'] <;> ring
  · by_cases hj : j = 0 <;>
      simp [orderTwoConditionalMass, ha, retainedLetter_singleton_iff hq hq₂ ha, Prod.ext_iff, hj]

theorem orderTwoConditionalMass_nonneg {q : ℕ} (hq : 0 < q) {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (a : Fin q) (x : Fin 49 × Fin 49) :
    0 ≤ orderTwoConditionalMass hq t a x := by
  have hZ : 0 ≤ (1 - t) / ((zeroTier q).card : ℝ) :=
    div_nonneg (sub_nonneg.mpr ht₁) (Nat.cast_nonneg _)
  have hN : 0 ≤ t / (nonzeroTier.card : ℝ) := div_nonneg ht₀ (Nat.cast_nonneg _)
  unfold orderTwoConditionalMass twoTierMass
  split_ifs <;> linarith

/-- The retained distribution chooses the letter uniformly and then
chooses a jet from its actual bucket law. -/
noncomputable def orderTwoJetLaw {q : ℕ} (hq : 0 < q) (hq₂ : q ≤ 49)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : InfoTheory.ProbDist (Fin 49 × Fin 49) where
  pmf x := orderTwoConditionalMass hq t (retainedLetter hq x) x / (q : ℝ)
  nonneg x := div_nonneg (orderTwoConditionalMass_nonneg hq ht₀ ht₁ _ _) (Nat.cast_nonneg q)
  sum_one := by
    have hsingle (x : Fin 49 × Fin 49) : (∑ a, orderTwoConditionalMass hq t a x) =
        orderTwoConditionalMass hq t (retainedLetter hq x) x := by
      apply sum_eq_single
      · exact fun a _ ha => orderTwoConditionalMass_zero hq t a x ha.symm
      · simp
    rw [← sum_div, ← show (q : ℝ) = ∑ x : Fin 49 × Fin 49,
      orderTwoConditionalMass hq t (retainedLetter hq x) x from by
        symm
        calc
          _ = ∑ x : Fin 49 × Fin 49, ∑ a, orderTwoConditionalMass hq t a x :=
            sum_congr rfl (fun x _ => (hsingle x).symm)
          _ = ∑ a, ∑ x, orderTwoConditionalMass hq t a x := sum_comm
          _ = _ := by simp [orderTwoConditionalMass_sum hq hq₂, nsmul_eq_mul]]
    exact div_self (Nat.cast_pos.mpr hq).ne'

theorem orderTwoConditionalMass_entropy {q : ℕ} (hq : 0 < q) (hq₂ : q ≤ 49) (t : ℝ) (a : Fin q) :
    (∑ x, orderTwoConditionalMass hq t a x * Real.log (1 / orderTwoConditionalMass hq t a x)) =
      if a = largeBucket hq then
        (1 - t) * Real.log (((50 - q : ℕ) : ℝ) / (1 - t)) + t * Real.log (2352 / t)
      else 0 := by
  by_cases ha : a = largeBucket hq
  · have hZ : (zeroTier q).Nonempty := card_pos.mp (by rw [zeroTier_card (by omega) hq₂]; omega)
    have hN : nonzeroTier.Nonempty := card_pos.mp (by rw [nonzeroTier_card]; decide)
    simpa only [orderTwoConditionalMass, if_pos ha, zeroTier_card (by omega) hq₂, nonzeroTier_card,
      Nat.cast_ofNat] using twoTierMass_entropy (jetTiers_disjoint q) hZ hN t
  · simp only [if_neg ha]
    apply sum_eq_zero
    intro x _
    by_cases hx : retainedLetter hq x = a <;> simp [orderTwoConditionalMass, ha, hx]

/-- The conditional entropy `h(q,t)` computed from the actual jet law. -/
theorem orderTwoJetLaw_conditionalEntropy {q : ℕ} (hq : 0 < q) (hq₂ : q ≤ 49)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    let P := orderTwoJetLaw hq hq₂ ht₀ ht₁
    let u (x : Fin 49 × Fin 49) := orderTwoConditionalMass hq t (retainedLetter hq x) x
    (-(∑ x, P.pmf x * Real.log (u x))) =
      ((1 - t) * Real.log (((50 - q : ℕ) : ℝ) / (1 - t)) + t * Real.log (2352 / t)) / q := by
  dsimp only
  let p := orderTwoConditionalMass hq t
  let u (x : Fin 49 × Fin 49) := p (retainedLetter hq x) x
  let h := (1 - t) * Real.log (((50 - q : ℕ) : ℝ) / (1 - t)) + t * Real.log (2352 / t)
  let entropyTerm (m : ℝ) := m * Real.log (1 / m)
  have hcol (x : Fin 49 × Fin 49) : (∑ a, entropyTerm (p a x)) = entropyTerm (u x) := by
    apply sum_eq_single (retainedLetter hq x)
    · intro a _ ha
      change entropyTerm (orderTwoConditionalMass hq t a x) = 0
      rw [orderTwoConditionalMass_zero hq t a x ha.symm]
      simp [entropyTerm]
    · simp
  have hsum : (∑ x, entropyTerm (u x)) = h := by
    calc
      _ = ∑ x, ∑ a, entropyTerm (p a x) := sum_congr rfl fun x _ => (hcol x).symm
      _ = ∑ a, ∑ x, entropyTerm (p a x) := sum_comm
      _ = _ := by
        simp only [entropyTerm, p, orderTwoConditionalMass_entropy hq hq₂ t, sum_ite_eq',
          mem_univ, if_true, h]
  change -(∑ x, (u x / (q : ℝ)) * Real.log (u x)) = h / q
  rw [← hsum, sum_div, ← sum_neg_distrib]
  exact sum_congr rfl fun x _ => by
    simp only [entropyTerm, one_div, Real.log_inv]
    ring

/-- The joint jet law obtained by drawing a letter pair and then
conditionally independent jets from the two selected letters. -/
noncomputable def liftedPairLaw {A X : Type*} [Fintype A]
    (letterWeight : A × A → ℝ) (conditionalMass : A → X → ℝ) (x y : X) : ℝ :=
  ∑ a : A × A, letterWeight a * conditionalMass a.1 x * conditionalMass a.2 y

/-- Prefix and full agreement both follow by collapsing the conditional
laws to their masses on cells of the relevant coordinate map. -/
theorem liftedPairLaw_agreement {A X Y : Type*} [Fintype A] [Fintype X] [Fintype Y]
    [DecidableEq Y] (w : A × A → ℝ) (p : A → X → ℝ) (g : X → Y) :
    (∑ x, ∑ y, if g x = g y then liftedPairLaw w p x y else 0) =
      ∑ j : Y, ∑ a : A × A, w a *
        (∑ x ∈ univ.filter (fun x => g x = j), p a.1 x) *
        (∑ y ∈ univ.filter (fun y => g y = j), p a.2 y) := by
  let cell (j : Y) := univ.filter (fun x => g x = j)
  have hgroup : (∑ x, ∑ y, if g x = g y then liftedPairLaw w p x y else 0) =
      ∑ j, ∑ x ∈ cell j, ∑ y ∈ cell j, liftedPairLaw w p x y := by
    calc
      _ = ∑ x, ∑ y ∈ cell (g x), liftedPairLaw w p x y := by
        apply sum_congr rfl
        intro x _
        dsimp only [cell]
        rw [sum_filter]
        apply sum_congr rfl
        intro y _
        by_cases h : g x = g y <;> simp [h, Ne.symm]
      _ = ∑ j, ∑ x ∈ cell j, ∑ y ∈ cell (g x), liftedPairLaw w p x y :=
        (sum_fiberwise univ g (fun x => ∑ y ∈ cell (g x), liftedPairLaw w p x y)).symm
      _ = _ := by
        apply sum_congr rfl
        intro j _
        apply sum_congr rfl
        intro x hx
        have hj : g x = j := (mem_filter.mp hx).2
        rw [hj]
  rw [hgroup]
  apply sum_congr rfl
  intro j _
  calc
    _ = ∑ xy ∈ cell j ×ˢ cell j, ∑ a : A × A, w a * p a.1 xy.1 * p a.2 xy.2 := by
      rw [sum_product]
      rfl
    _ = ∑ a : A × A, ∑ xy ∈ cell j ×ˢ cell j, w a * p a.1 xy.1 * p a.2 xy.2 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro a _
      rw [sum_product]
      simp_rw [← mul_sum]
      rw [← sum_mul, ← mul_sum]

/-- The lifted law has unit mass when the letter-pair law and all
conditional distributions do. -/
theorem liftedPairLaw_sum {A X : Type*} [Fintype A] [Fintype X]
    (w : A × A → ℝ) (p : A → X → ℝ) (hw : ∑ a, w a = 1)
    (hp : ∀ a, ∑ x, p a x = 1) : ∑ x : X, ∑ y : X, liftedPairLaw w p x y = 1 := by
  classical
  have he := liftedPairLaw_agreement w p (fun _ => ())
  simpa [hp, hw] using he

theorem liftedPairLaw_eq_of_function {A X : Type*} [Fintype A]
    (w : A × A → ℝ) (p : A → X → ℝ) (φ : X → A)
    (hp : ∀ a x, φ x ≠ a → p a x = 0) (x y : X) :
    liftedPairLaw w p x y = w (φ x, φ y) * p (φ x) x * p (φ y) y := by
  classical
  unfold liftedPairLaw
  apply sum_eq_single (φ x, φ y)
  · intro a _ ha
    by_cases hx : φ x = a.1
    · have hy : φ y ≠ a.2 := fun he => ha (Prod.ext hx.symm he.symm)
      rw [hp a.2 y hy, mul_zero]
    · rw [hp a.1 x hx, mul_zero, zero_mul]
  · simp

theorem orderTwoConditionalMass_prefixCell {q : ℕ} (hq : 0 < q) (hq₂ : q ≤ 49)
    (t : ℝ) (a : Fin q) (j : Fin 49) :
    (∑ x ∈ univ.filter (fun x : Fin 49 × Fin 49 => x.1 = j), orderTwoConditionalMass hq t a x) =
      if j = 0 then (if a = largeBucket hq then 1 - t else 1)
      else if a = largeBucket hq then t / 48 else 0 := by
  let e : Fin 49 ↪ Fin 49 × Fin 49 := ⟨fun b => (j, b), fun _ _ h => congrArg Prod.snd h⟩
  have he : univ.filter (fun x : Fin 49 × Fin 49 => x.1 = j) = univ.map e := by
    ext ⟨x, y⟩
    constructor
    · intro h
      have heq : x = j := (mem_filter.mp h).2
      exact mem_map.mpr ⟨y, mem_univ _, Prod.ext heq.symm rfl⟩
    · intro h
      obtain ⟨z, _, hz⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨mem_univ _, (congrArg Prod.fst hz).symm⟩
  rw [he, sum_map]
  exact orderTwoConditionalMass_prefix hq hq₂ t a j

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41

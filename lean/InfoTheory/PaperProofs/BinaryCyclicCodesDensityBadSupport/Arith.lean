import InfoTheory.PaperProofs.BinaryCyclicCodesDensityBadSupport.Spectrum

/-!
# Arithmetic and counting helpers

* `ordTwo n = ord_n(2)` (multiplicative order of `2` in `ℤ/n`, equal to `1` for `n = 1`);
* `tildeB b a = b / gcd(a, b)` and the doubling-period criterion `2^n a = a ↔ ord_{b̃}(2) ∣ n`;
* subfield counting `#{x ∈ F : x^{2^d} = x} = 2^d` for `d ∣ [F : 𝔽₂]`, `d ≥ 1`;
* the fibre counting principle behind Plotkin averaging.
-/

open Finset

namespace InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad

noncomputable section
open Classical

/-- Multiplicative order of `2` modulo `n` (`ord_1(2) = 1`). -/
def ordTwo (n : ℕ) : ℕ := orderOf (2 : ZMod n)

/-- `b̃ = b / gcd(a, b)`. -/
def tildeB (b : ℕ) (a : ZMod b) : ℕ := b / Nat.gcd a.val b

lemma dvd_mul_iff_div_gcd {b k x : ℕ} (hb : 0 < b) :
    b ∣ k * x ↔ b / Nat.gcd x b ∣ k := by
  set g := Nat.gcd x b with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right x hb
  have hb' : b = g * (b / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x b)).symm
  have hx' : x = g * (x / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x b)).symm
  have hcop : Nat.Coprime (x / g) (b / g) := Nat.coprime_div_gcd_div_gcd hgpos
  constructor
  · intro h
    have h2 : g * (b / g) ∣ g * (k * (x / g)) := by
      rw [← hb']; calc b ∣ k * x := h
        _ = g * (k * (x / g)) := by
          rw [show k * x = k * (g * (x / g)) from by rw [← hx']]; ring
    have h3 := (Nat.mul_dvd_mul_iff_left hgpos).mp h2
    exact (Nat.Coprime.dvd_of_dvd_mul_right hcop.symm h3)
  · intro h
    rw [hb', hx']
    calc g * (b / g) ∣ g * (b / g) * (x / g) := Dvd.intro _ rfl
      _ ∣ k * (g * (x / g)) := by
        have := Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left g h) (x / g)
        calc g * (b / g) * (x / g) ∣ g * k * (x / g) := this
          _ = k * (g * (x / g)) := by ring

lemma tildeB_pos {b : ℕ} [NeZero b] (a : ZMod b) : 0 < tildeB b a := by
  unfold tildeB
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  exact Nat.div_pos (Nat.gcd_le_right _ hb) (Nat.gcd_pos_of_pos_right _ hb)

lemma tildeB_dvd (b : ℕ) (a : ZMod b) : tildeB b a ∣ b :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)

/-- Doubling-period criterion. -/
lemma two_pow_mul_eq_self_iff {b : ℕ} [NeZero b] (a : ZMod b) (n : ℕ) :
    (2 : ZMod b) ^ n * a = a ↔ ordTwo (tildeB b a) ∣ n := by
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [ordTwo, orderOf_dvd_iff_pow_eq_one]
  have e1 : (2 : ZMod b) ^ n * a = a ↔ (((2 ^ n - 1) * a.val : ℕ) : ZMod b) = 0 := by
    rw [Nat.cast_mul, Nat.cast_sub h1, ZMod.natCast_zmod_val]
    push_cast
    constructor
    · intro h; rw [sub_mul, one_mul, h, sub_self]
    · intro h; rw [sub_mul, one_mul, sub_eq_zero] at h; exact h
  rw [e1, CharP.cast_eq_zero_iff (ZMod b) b, dvd_mul_iff_div_gcd hb]
  have e2 : ((2 : ZMod (tildeB b a)) ^ n = 1) ↔
      (((2 ^ n - 1 : ℕ) : ZMod (tildeB b a)) = 0) := by
    rw [Nat.cast_sub h1]; push_cast; exact sub_eq_zero.symm
  rw [e2, CharP.cast_eq_zero_iff (ZMod (tildeB b a)) (tildeB b a)]
  rfl

lemma isUnit_two_zmod {b : ℕ} (hb : Odd b) : IsUnit (2 : ZMod b) := by
  have hc : Nat.Coprime 2 b := Nat.coprime_two_left.mpr hb
  have := (ZMod.unitOfCoprime 2 hc).isUnit
  simpa [ZMod.coe_unitOfCoprime] using this

lemma ordTwo_pos {n : ℕ} [NeZero n] (hn : Odd n) : 0 < ordTwo n := by
  obtain ⟨u, hu⟩ := isUnit_two_zmod hn
  unfold ordTwo
  rw [← hu, orderOf_units]
  exact orderOf_pos u

lemma ordTwo_le {n : ℕ} [NeZero n] (hn : Odd n) : ordTwo n ≤ n := by
  obtain ⟨u, hu⟩ := isUnit_two_zmod hn
  unfold ordTwo
  rw [← hu, orderOf_units]
  calc orderOf u ≤ Fintype.card (ZMod n)ˣ := orderOf_le_card_univ
    _ ≤ Fintype.card (ZMod n) := Fintype.card_le_of_injective Units.val Units.val_injective
    _ = n := ZMod.card n

lemma ordTwo_tildeB_two_pow_mul {b : ℕ} [NeZero b] (hb : Odd b) (a : ZMod b) (k : ℕ) :
    ordTwo (tildeB b ((2 : ZMod b) ^ k * a)) = ordTwo (tildeB b a) := by
  apply Nat.dvd_antisymm
  · rw [← two_pow_mul_eq_self_iff]
    have h := (two_pow_mul_eq_self_iff a _).mpr (dvd_refl (ordTwo (tildeB b a)))
    calc (2 : ZMod b) ^ ordTwo (tildeB b a) * (2 ^ k * a)
        = 2 ^ k * (2 ^ ordTwo (tildeB b a) * a) := by ring
      _ = 2 ^ k * a := by rw [h]
  · rw [← two_pow_mul_eq_self_iff]
    have h := (two_pow_mul_eq_self_iff ((2 : ZMod b) ^ k * a) _).mpr
      (dvd_refl (ordTwo (tildeB b ((2 : ZMod b) ^ k * a))))
    have hu : IsUnit ((2 : ZMod b) ^ k) := (isUnit_two_zmod hb).pow k
    apply hu.mul_left_cancel
    calc (2 : ZMod b) ^ k * (2 ^ ordTwo (tildeB b ((2 : ZMod b) ^ k * a)) * a)
        = 2 ^ ordTwo (tildeB b ((2 : ZMod b) ^ k * a)) * (2 ^ k * a) := by ring
      _ = 2 ^ k * a := h

/-- Fibre counting: a function additive on a subtraction-closed finite set has fibres no larger
than its kernel. -/
lemma card_fiber_le_card_ker {α β : Type*} [AddCommGroup α] [AddCommGroup β] (H : Finset α)
    (hH : ∀ x ∈ H, ∀ y ∈ H, x - y ∈ H) (f : α → β) (hf : ∀ x y, f (x - y) = f x - f y)
    (v : β) : (H.filter fun x => f x = v).card ≤ (H.filter fun x => f x = 0).card := by
  by_cases hne : (H.filter fun x => f x = v).Nonempty
  · obtain ⟨x0, hx0⟩ := hne
    simp only [mem_filter] at hx0
    refine Finset.card_le_card_of_injOn (fun x => x - x0) ?_ ?_
    · intro x hx
      simp only [coe_filter, Set.mem_ofPred_eq] at hx ⊢
      exact ⟨hH x hx.1 x0 hx0.1, by rw [hf, hx.2, hx0.2, sub_self]⟩
    · intro x _ y _ h; simpa using h
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Plotkin principle: if an additive function on a finite additive subgroup takes at most `q`
values, it is nonzero on at most a `(1 - 1/q)` fraction. -/
lemma card_ne_zero_mul_le {α β : Type*} [AddCommGroup α] [AddCommGroup β] (H : Finset α)
    (hH : ∀ x ∈ H, ∀ y ∈ H, x - y ∈ H) (f : α → β) (hf : ∀ x y, f (x - y) = f x - f y)
    (S : Finset β) (hS : ∀ x ∈ H, f x ∈ S) (q : ℕ) (hq : S.card ≤ q) :
    q * (H.filter fun x => f x ≠ 0).card ≤ (q - 1) * H.card := by
  set K := (H.filter fun x => f x = 0).card
  have h1 : H.card ≤ K * (H.image f).card :=
    Finset.card_le_mul_card_image H K fun v _ => card_fiber_le_card_ker H hH f hf v
  have h2 : (H.image f).card ≤ q :=
    (Finset.card_le_card (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact hS x hx)).trans hq
  have h3 : H.card ≤ K * q := h1.trans (Nat.mul_le_mul_left _ h2)
  have h4 : (H.filter fun x => f x ≠ 0).card + K = H.card := by
    rw [add_comm]; exact Finset.card_filter_add_card_filter_not (s := H) (fun x => f x = 0)
  rcases Nat.eq_zero_or_pos q with hq0 | hqpos
  · subst hq0; simp at h3 ⊢
  · have : q * (H.filter fun x => f x ≠ 0).card + q * K = q * H.card := by rw [← mul_add, h4]
    have h5 : (q - 1) * H.card + H.card = q * H.card := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hqpos]
    nlinarith [h3]

end

end InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad

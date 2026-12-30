import InfoTheory.PaperProofs.BinaryCyclicCodesDensityBadSupport.Local

/-!
# Local trace words

`wd ω a h r μ y = ∑_{k<r} (μ ω^{a y})^{2^{h k}}` on `ℤ/b`.
-/

open Finset

namespace InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad

noncomputable section
open Classical

attribute [local instance] charTwo_of_algebra

variable {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {b : ℕ} [NeZero b] {ω : F}

/-- Local trace word. -/
def wd (ω : F) (a : ZMod b) (h r : ℕ) (μ : F) (y : ZMod b) : F :=
  ∑ k ∈ range r, (μ * ch ω (a * y)) ^ (2 ^ (h * k))

lemma dft_single {ω : F} (hω : IsPrimitiveRoot ω b) (hb : Odd b) (y0 : ZMod b) (β : F)
    (x : ZMod b) : dft ω (fun j => β * ch ω (y0 * j)) x = if x = y0 then β else 0 := by
  have := dft_charComb hω hb {y0} (fun _ => β) x
  simp only [Finset.sum_singleton, Finset.mem_singleton] at this
  exact this

lemma wd_eq (hω1 : ω ^ b = 1) (a : ZMod b) (h r : ℕ) (μ : F) :
    wd ω a h r μ = fun y => ∑ k ∈ range r,
      μ ^ (2 ^ (h * k)) * ch ω (((2 : ZMod b) ^ (h * k) * a) * y) := by
  funext y
  unfold wd
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, ch_pow hω1]
  congr 2; push_cast; ring

lemma dft_wd {ω : F} (hω : IsPrimitiveRoot ω b) (hb : Odd b) (a : ZMod b) (h r : ℕ) (μ : F)
    (x : ZMod b) :
    dft ω (wd ω a h r μ) x =
      ∑ k ∈ range r, if x = (2 : ZMod b) ^ (h * k) * a then μ ^ (2 ^ (h * k)) else 0 := by
  rw [wd_eq hω.pow_eq_one]
  have : (fun y => ∑ k ∈ range r, μ ^ (2 ^ (h * k)) * ch ω (((2 : ZMod b) ^ (h * k) * a) * y))
      = ∑ k ∈ range r, (fun y => μ ^ (2 ^ (h * k)) * ch ω (((2 : ZMod b) ^ (h * k) * a) * y)) := by
    funext y; simp [Finset.sum_apply]
  rw [this, dft_sum]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dft_single hω hb]

/-- The local frequencies `{2^{hk} a : k < r}`. -/
def locFreq (a : ZMod b) (h r : ℕ) : Set (ZMod b) := {x | ∃ k < r, x = (2 : ZMod b) ^ (h * k) * a}

lemma freqIn_wd {ω : F} (hω : IsPrimitiveRoot ω b) (hb : Odd b) (a : ZMod b) (h r : ℕ) (μ : F) :
    FreqIn ω (wd ω a h r μ) (locFreq a h r) := by
  intro x hx
  rw [dft_wd hω hb]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [if_neg]
  intro hxk; exact hx ⟨k, mem_range.mp hk, hxk⟩

/-- Distinctness of the local conjugates. -/
lemma pow_mul_inj (hb : Odd b) (a : ZMod b) {h r : ℕ} (hh : 0 < h)
    (hhr : h * r = ordTwo (tildeB b a)) {k k' : ℕ} (hk : k < r) (hk' : k' < r)
    (he : (2 : ZMod b) ^ (h * k) * a = 2 ^ (h * k') * a) : k = k' := by
  wlog hle : k' ≤ k generalizing k k'
  · exact (this hk' hk he.symm (by omega)).symm
  have hu : IsUnit ((2 : ZMod b) ^ (h * k')) := (isUnit_two_zmod hb).pow _
  have h1 : (2 : ZMod b) ^ (h * (k - k')) * a = a := by
    apply hu.mul_left_cancel
    calc (2 : ZMod b) ^ (h * k') * (2 ^ (h * (k - k')) * a)
        = 2 ^ (h * k' + h * (k - k')) * a := by rw [pow_add]; ring
      _ = 2 ^ (h * k) * a := by congr 2; rw [← mul_add]; congr 1; omega
      _ = 2 ^ (h * k') * a := he
  rw [two_pow_mul_eq_self_iff, ← hhr] at h1
  have h2 : r ∣ k - k' := (Nat.mul_dvd_mul_iff_left hh).mp h1
  have h3 : k - k' < r := by omega
  have := Nat.eq_zero_of_dvd_of_lt h2 h3
  omega

lemma dft_wd_self {ω : F} (hω : IsPrimitiveRoot ω b) (hb : Odd b) (a : ZMod b) {h r : ℕ}
    (hh : 0 < h) (hhr : h * r = ordTwo (tildeB b a)) (hr : 0 < r) (μ : F) :
    dft ω (wd ω a h r μ) a = μ := by
  rw [dft_wd hω hb]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k hk hk0
    rw [if_neg]
    intro hak
    have := pow_mul_inj hb a hh hhr hr (mem_range.mp hk) (by simpa using hak)
    exact hk0 this.symm
  · intro h0; exact absurd (mem_range.mpr hr) h0

lemma wd_ne_zero {ω : F} (hω : IsPrimitiveRoot ω b) (hb : Odd b) (a : ZMod b) {h r : ℕ}
    (hh : 0 < h) (hhr : h * r = ordTwo (tildeB b a)) (hr : 0 < r) {μ : F} (hμ : μ ≠ 0) :
    wd ω a h r μ ≠ 0 := by
  intro h0
  apply hμ
  rw [← dft_wd_self hω hb a hh hhr hr μ, h0]
  simp [dft]

lemma ch_two_pow_ord (hω1 : ω ^ b = 1) (a y : ZMod b) :
    ch ω (a * y) ^ (2 ^ ordTwo (tildeB b a)) = ch ω (a * y) := by
  rw [ch_pow hω1]
  congr 1
  have := (two_pow_mul_eq_self_iff a (ordTwo (tildeB b a))).mpr dvd_rfl
  push_cast
  calc (2 : ZMod b) ^ ordTwo (tildeB b a) * (a * y) = (2 ^ ordTwo (tildeB b a) * a) * y := by ring
    _ = a * y := by rw [this]

/-- Values of local words lie in `𝔽_{2^h}`. -/
lemma wd_frob (hω1 : ω ^ b = 1) (a : ZMod b) {h r : ℕ} (hhr : h * r = ordTwo (tildeB b a))
    {μ : F} (hμ : μ ^ (2 ^ ordTwo (tildeB b a)) = μ) (y : ZMod b) :
    (wd ω a h r μ y) ^ (2 ^ h) = wd ω a h r μ y := by
  unfold wd
  set z := μ * ch ω (a * y) with hz
  have hzu : z ^ (2 ^ (h * r)) = z := by
    rw [hhr, hz, mul_pow, hμ, ch_two_pow_ord hω1]
  rw [frob_sum]
  have : ∀ k, (z ^ (2 ^ (h * k))) ^ (2 ^ h) = z ^ (2 ^ (h * (k + 1))) := by
    intro k; rw [← pow_mul, ← pow_add, mul_add, mul_one]
  simp_rw [this]
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · subst hr0; simp
  · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun k => z ^ (2 ^ (h * k)))]
    rw [hzu]; simp [add_comm]

lemma wd_sub (ω : F) (a : ZMod b) (h r : ℕ) (μ μ' : F) (y : ZMod b) :
    wd ω a h r (μ - μ') y = wd ω a h r μ y - wd ω a h r μ' y := by
  unfold wd
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sub_mul, frob_sub]

lemma wd_smul (ω : F) (a : ZMod b) (h r : ℕ) {c : F} (hc : c ^ (2 ^ h) = c) (μ : F)
    (y : ZMod b) : wd ω a h r (c * μ) y = c * wd ω a h r μ y := by
  unfold wd
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, mul_pow, frob_iter hc]

lemma wd_zero (ω : F) (a : ZMod b) (h r : ℕ) (y : ZMod b) : wd ω a h r 0 y = 0 := by
  unfold wd; simp

/-- Periodicity with period `b̃`. -/
lemma mul_tildeB_eq_zero (a : ZMod b) : a * (tildeB b a : ZMod b) = 0 := by
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have key : b ∣ a.val * tildeB b a := by
    unfold tildeB
    obtain ⟨t, ht⟩ := Nat.gcd_dvd_left a.val b
    refine ⟨t, ?_⟩
    calc a.val * (b / Nat.gcd a.val b) = Nat.gcd a.val b * t * (b / Nat.gcd a.val b) := by
          rw [← ht]
      _ = b * t := by
          rw [mul_comm (Nat.gcd a.val b) t, mul_assoc,
            Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]; ring
  calc a * (tildeB b a : ZMod b) = ((a.val * tildeB b a : ℕ) : ZMod b) := by
        push_cast; rw [ZMod.natCast_zmod_val]
    _ = 0 := (CharP.cast_eq_zero_iff (ZMod b) b _).mpr key

lemma wd_periodic (hω1 : ω ^ b = 1) (a : ZMod b) (h r : ℕ) (μ : F) (y : ZMod b) (n : ℕ) :
    wd ω a h r μ (y + (n * tildeB b a : ℕ)) = wd ω a h r μ y := by
  unfold wd
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  rw [mul_add, ch_add hω1]
  have : a * ((n * tildeB b a : ℕ) : ZMod b) = 0 := by
    push_cast
    rw [mul_comm (n : ZMod b), ← mul_assoc, mul_tildeB_eq_zero, zero_mul]
  rw [this, ch_zero, mul_one]

end

end InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad

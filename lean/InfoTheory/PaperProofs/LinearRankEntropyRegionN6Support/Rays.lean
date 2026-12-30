import InfoTheory.PaperProofs.LinearRankEntropyRegionN6Support.Cyclic

/-!
# The other generating configurations of the cone `𝒦`

All of them live on the same cycle `ℤ/(2^{n+1}-1)` as `p_n` and satisfy `b = c = e = 0` exactly.
-/

open Module

namespace InfoTheory.PaperProofs.LinearRankEntropyRegionN6

universe u v

variable (K : Type u) [Field K]

/-- The cycle configuration `p_n` with its seed replaced by the sum-zero space on `J`. -/
def zc (n : ℕ) (J : Finset (ZMod (Lm n))) : Config K (Zsum K (ZMod (Lm n))) :=
  { cyc K n with seed := zsupp K J }

theorem zc_values (n : ℕ) (hn : 1 ≤ n) (J : Finset (ZMod (Lm n))) :
    (finrank K (Zsum K (ZMod (Lm n))) : ℝ) = 2 ^ (n + 1) - 2 ∧ (zc K n J).pdim = 2 ^ n - 1 ∧
      (zc K n J).defB = 0 ∧ (zc K n J).defD = 1 ∧ (zc K n J).defE = 0 := by
  obtain ⟨h1, h2, -, -, -, h6, h7⟩ := cyc_values K n hn
  exact ⟨h1, h2, cyc_defB K n, h6, h7⟩

theorem zc_defC {n : ℕ} {J : Finset (ZMod (Lm n))} (hJ : J ⊆ intv n (2 ^ n)) :
    (zc K n J).defC = 0 := by
  change rdim (zsupp K J ⊔ zsupp K (intv n (2 ^ n))) - rdim (zsupp K (intv n (2 ^ n))) = 0
  rw [sup_eq_right.2 (zsupp_mono hJ), sub_self]

theorem zsupp_empty {ι : Type} [Fintype ι] [DecidableEq ι] : zsupp K (∅ : Finset ι) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => Subtype.ext (funext fun j => ?_)
  exact mem_zsupp.1 hx j (by simp)

/-- Empty seed: `(2^{n+1}-2, 2^n-1, 0, 0, 1)`. -/
theorem zc_empty (n : ℕ) : (zc K n ∅).sdim = 0 ∧ (zc K n ∅).defA = 0 := by
  have h : (zc K n ∅).seed = ⊥ := zsupp_empty K
  constructor
  · rw [Config.sdim, h, rdim_bot]
  · rw [Config.defA, h]; simp [Config.mu]

/-! ### The corner `r₁₁` -/

/-- `p_1` with seed `𝒮 = 𝒫` and multiplier `T² M`. -/
def rc : Config K (Zsum K (ZMod (Lm 1))) where
  T := permZ K (tauP 1)
  M := permZ K (tauP 1) * permZ K (tauP 1) * permZ K (muP 1)
  seed := zsupp K (intv 1 (2 ^ 1))
  parity := zsupp K (intv 1 (2 ^ 1))

theorem rc_values : (rc K).pdim = 1 ∧ (rc K).sdim = 1 ∧ (rc K).defA = 1 ∧ (rc K).defB = 0 ∧
    (rc K).defC = 0 ∧ (rc K).defD = 1 ∧ (rc K).defE = 0 := by
  obtain ⟨-, h2, -, -, -, h6, h7⟩ := cyc_values K 1 le_rfl
  have hP : (rc K).pdim = 1 := h2.trans (by norm_num)
  refine ⟨hP, hP, ?_, ?_, ?_, h6, h7⟩
  · change rdim (zsupp K (intv 1 (2 ^ 1)) ⊔ (zsupp K (intv 1 (2 ^ 1))).map
      (permZ K (tauP 1) * permZ K (tauP 1) * permZ K (muP 1)).toLinearMap) - (rc K).pdim = 1
    have h : (permZ K (tauP 1) * permZ K (tauP 1) * permZ K (muP 1)).toLinearMap =
        (permZ K (tauP 1)).toLinearMap ∘ₗ (permZ K (tauP 1)).toLinearMap ∘ₗ
          (permZ K (muP 1)).toLinearMap := rfl
    rw [h, Submodule.map_comp, Submodule.map_comp, map_permZ, map_permZ, map_permZ, hP]
    have n1 : (intv 1 (2 ^ 1) ∩
        (((intv 1 (2 ^ 1)).image (muP 1)).image (tauP 1)).image (tauP 1)).Nonempty := by decide
    have n2 : (intv 1 (2 ^ 1) ∪
        (((intv 1 (2 ^ 1)).image (muP 1)).image (tauP 1)).image (tauP 1)).card = 3 := by decide
    rw [rdim_zsupp_sup n1, n2]; norm_num
  · have h0 := cyc_defB K 1
    have h1 : LinearMap.range (cyc K 1).bsOp = ⊥ := by
      apply Submodule.finrank_eq_zero.1
      have : (finrank K (LinearMap.range (cyc K 1).bsOp) : ℝ) = 0 := h0
      exact_mod_cast this
    have h2 : (cyc K 1).bsOp = 0 := LinearMap.range_eq_bot.1 h1
    have h3 : (rc K).bsOp = (permZ K (tauP 1)).toLinearMap ∘ₗ (permZ K (tauP 1)).toLinearMap ∘ₗ
        (cyc K 1).bsOp := by
      refine LinearMap.ext fun x => ?_
      simp only [Config.bsOp, rc, cyc, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
      rfl
    rw [Config.defB, h3, h2, LinearMap.comp_zero, LinearMap.comp_zero, LinearMap.range_zero,
      rdim_bot]
  · change rdim (zsupp K _ ⊔ zsupp K _) - rdim (zsupp K _) = 0
    rw [sup_idem, sub_self]

/-! ### The corners `q_m`, `m ≥ 2` -/

/-- `{2^j c : 0 ≤ j ≤ i, 1 ≤ c ≤ 2q}`, built one dyadic block at a time. -/
def dy (q : ℕ) : ℕ → Finset ℕ
  | 0 => Finset.Icc 1 (2 * q)
  | i + 1 => dy q i ∪ (Finset.Ioc q (2 * q)).image (2 ^ (i + 1) * ·)

theorem dy_bounds (q i : ℕ) : ∀ x ∈ dy q i, 1 ≤ x ∧ x ≤ 2 ^ i * (2 * q) := by
  induction i with
  | zero => intro x hx; simpa [dy] using hx
  | succ i ih =>
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · obtain ⟨h1, h2⟩ := ih x h
      exact ⟨h1, h2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega)))⟩
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hc
      exact ⟨Nat.mul_pos (by positivity) (by omega), Nat.mul_le_mul_left _ h2⟩

theorem card_dy (q i : ℕ) : (dy q i).card = (i + 2) * q := by
  induction i with
  | zero => simp [dy]
  | succ i ih =>
    rw [dy, Finset.card_union_of_disjoint, ih, Finset.card_image_of_injective, Nat.card_Ioc]
    · rw [show 2 * q - q = q by omega]; ring
    · exact fun a b h => Nat.eq_of_mul_eq_mul_left (by positivity) h
    · rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx'
      have h1 := (dy_bounds q i _ hx).2
      have h2 := (Finset.mem_Ioc.1 hc).1
      have h3 : 2 ^ i * (2 * q) < 2 ^ (i + 1) * c := by
        rw [pow_succ, mul_assoc]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      omega

theorem two_mul_mem_dy (q i : ℕ) : ∀ x ∈ dy q i, 2 * x ∈ dy q (i + 1) := by
  induction i with
  | zero =>
    intro x hx
    have hx' : 1 ≤ x ∧ x ≤ 2 * q := by simpa [dy] using hx
    by_cases h : x ≤ q
    · exact Finset.mem_union_left _ (by simp [dy]; omega)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨x, by simp; omega, by simp⟩)
  | succ i ih =>
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact Finset.mem_union_left _ (ih x h)
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨c, hc, by simp only [pow_succ]; ring⟩)

/-- The seed support for `q_{i+2}` on the cycle with `n = i + 1 + t`. -/
def dyJ (i t : ℕ) : Finset (ZMod (Lm (i + 1 + t))) := (dy (2 ^ t) i).image fun k : ℕ => (k : ZMod (Lm (i + 1 + t)))

theorem dy_le (i t : ℕ) : ∀ x ∈ dy (2 ^ t) i, 1 ≤ x ∧ x ≤ 2 ^ (i + 1 + t) := by
  intro x hx
  obtain ⟨h1, h2⟩ := dy_bounds _ _ x hx
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  rw [pow_add, pow_succ]; ring

theorem two_le_pow {n : ℕ} (hn : 1 ≤ n) : 2 ≤ 2 ^ n := by
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn

theorem card_dyJ (i t : ℕ) : (dyJ i t).card = (i + 2) * 2 ^ t := by
  have h2 := two_le_pow (show 1 ≤ i + 1 + t by omega)
  rw [dyJ, Finset.card_image_of_injOn, card_dy]
  intro a ha b hb h
  have ha' := dy_le i t a ha
  have hb' := dy_le i t b hb
  exact cast_inj_of_lt (by unfold Lm; omega) (by unfold Lm; omega) h

theorem dyJ_subset (i t : ℕ) : dyJ i t ⊆ intv (i + 1 + t) (2 ^ (i + 1 + t)) := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨h1, h2⟩ := dy_le i t k hk
  exact Finset.mem_image.2 ⟨k - 1, by simp; omega, by rw [Nat.sub_add_cancel h1]⟩

theorem dyJ_union (i t : ℕ) :
    dyJ i t ∪ (dyJ i t).image (muP (i + 1 + t)) ⊆ (dy (2 ^ t) (i + 1)).image fun k : ℕ => (k : ZMod (Lm (i + 1 + t))) := by
  intro x hx
  rcases Finset.mem_union.1 hx with h | h
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h
    exact Finset.mem_image.2 ⟨k, Finset.mem_union_left _ hk, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    refine Finset.mem_image.2 ⟨2 * k, two_mul_mem_dy _ _ k hk, ?_⟩
    change ((2 * k : ℕ) : ZMod (Lm (i + 1 + t))) = 2 * (k : ZMod (Lm (i + 1 + t)))
    push_cast; ring

/-- The configurations behind `q_m` (`m = i + 2`): `S = m 2^t - 1` and `a ≤ 2^t`. -/
theorem zc_dyJ (i t : ℕ) : (zc K (i + 1 + t) (dyJ i t)).sdim = (i + 2) * 2 ^ t - 1 ∧
    (zc K (i + 1 + t) (dyJ i t)).defA ≤ 2 ^ t := by
  have hq : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have hne : (dyJ i t).Nonempty := Finset.card_pos.1 (by rw [card_dyJ]; positivity)
  have hS : rdim (zsupp K (dyJ i t)) = (i + 2) * 2 ^ t - 1 := by
    rw [rdim_zsupp hne, card_dyJ]; push_cast; ring
  refine ⟨hS, ?_⟩
  have hint : (dyJ i t ∩ (dyJ i t).image (muP (i + 1 + t))).Nonempty := by
    have h0 (j : ℕ) : 1 ∈ dy (2 ^ t) j ∧ 2 ∈ dy (2 ^ t) j := by
      induction j with
      | zero => simp [dy]; omega
      | succ j ih => exact ⟨Finset.mem_union_left _ ih.1, Finset.mem_union_left _ ih.2⟩
    refine ⟨((2 : ℕ) : ZMod (Lm (i + 1 + t))), Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨2, (h0 i).2, rfl⟩,
      Finset.mem_image.2 ⟨((1 : ℕ) : ZMod (Lm (i + 1 + t))), Finset.mem_image.2 ⟨1, (h0 i).1, rfl⟩, ?_⟩⟩⟩
    change 2 * ((1 : ℕ) : ZMod (Lm (i + 1 + t))) = _
    push_cast; ring
  change rdim (zsupp K (dyJ i t) ⊔ (zsupp K (dyJ i t)).map (permZ K (muP (i + 1 + t))).toLinearMap)
    - rdim (zsupp K (dyJ i t)) ≤ _
  rw [map_permZ, rdim_zsupp_sup hint, hS]
  have h1 := (Finset.card_le_card (dyJ_union i t)).trans Finset.card_image_le
  rw [card_dy] at h1
  have h2 : ((dyJ i t ∪ (dyJ i t).image (muP (i + 1 + t))).card : ℝ) ≤ (i + 1 + 2) * 2 ^ t := by
    exact_mod_cast h1
  linarith

end InfoTheory.PaperProofs.LinearRankEntropyRegionN6

import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.IsoRegimes
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.IsoAsymp
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.StepCosts

/-! **Theorem 5** (isolated full-wreath rate bound), combinatorial form.

Let `Q = N ≀ S_m` act on `[m] × [B]` with `1 ≤ B < (log₂ m)²`, on `BSC(p)` with
`2^{-ℓ} ≤ p ≤ 1/2`, `ℓ ≥ 1`. If `P_c(wQ) ≥ c / (2 B!)`, then
`log₂ |wQ| + log₂(2 B!) ≤ m B (1 - 1 / (2^{10} ℓ))` for all `m ≥ m₀(p, c)`. The proof splits at
`x = log₂ m / B = 2^{-10}`:

* *Regime 3* (`2^{10} log₂ m < B`): all but `O(√m (log m)³)` blocks have error at most
  `m^{-1/2}`; on those blocks the pair bound forces distance at least `log₂ m / (2 ℓ)`, so
  Theorem 2 (the hypothesis `LargeDistBound a N₁`, rate at most `1 - a` with `a ≥ 1/400`)
  applies.
* *Regime 1* (`B ≤ 2^{10} log₂ m`): the matching dichotomy, with distance cap
  `D = 2 ⌊B/(2^{13} ℓ)⌋` and ball packing when `B ≥ 2^{16} ℓ`, or `D = B` when `B < 2^{16} ℓ`.

Theorem 2 enters only as the hypothesis `LargeDistBound`; it is proved separately. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open InfoTheory Real
open scoped BigOperators

/-- **Theorem 2 in the form used by Theorem 5** (Regime 3): orbit codes of length
`B ≥ N₁` with success at least `1/2` whose nontrivial moves all have displacement more than
`2 (log₂ B)²` have rate at most `1 - a`. -/
def LargeDistBound (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : ℝ) (N₁ : ℕ) : Prop :=
  ∀ B : ℕ, N₁ ≤ B → ∀ (N : Subgroup (Equiv.Perm (Fin B))) (u : Fin B → Bool),
    1 / 2 ≤ succ p hp0 hp1 (Fin B) (orb u N) →
    (∀ h ∈ N, u ∘ h ≠ u → 2 * (logb 2 (B : ℝ)) ^ 2 < (hammingDist u (u ∘ h) : ℝ)) →
    logb 2 ((orb u N).card : ℝ) ≤ B * (1 - a)

/-- The rate bound for full wreath products at success floor `c / (2 B!)` (Theorem 5). -/
def IsoRate (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c θ : ℝ) (m₀ : ℕ) : Prop :=
  ∀ m : ℕ, m₀ ≤ m → ∀ B : ℕ, 1 ≤ B → (B : ℝ) < (logb 2 (m : ℝ)) ^ 2 →
    ∀ (N : Subgroup (Equiv.Perm (Fin B))) (w : Fin m × Fin B → Bool),
      c / (2 * (B.factorial : ℝ)) ≤ succ p hp0 hp1 (Fin m × Fin B) (orb w (wreath N)) →
      logb 2 ((orb w (wreath N)).card : ℝ) + logb 2 (2 * (B.factorial : ℝ)) ≤
        m * B * (1 - θ)

theorem two_rpow_le_pow {p : ℝ} {ℓ : ℕ} (hℓp : (1 / 2 : ℝ) ^ ℓ ≤ p) (d : ℕ) :
    (2 : ℝ) ^ (-((ℓ : ℝ) * d)) ≤ p ^ d := by
  have h : (2 : ℝ) ^ (-((ℓ : ℝ) * d)) = ((1 / 2 : ℝ) ^ ℓ) ^ d := by
    rw [Real.rpow_neg (by norm_num), show ((ℓ : ℝ) * d) = ((ℓ * d : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, ← pow_mul, one_div, inv_pow]
  rw [h]
  exact pow_le_pow_left₀ (by positivity) hℓp d

/-- The data shared by the regimes of Theorem 5. -/
structure IsoData (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ℓ : ℕ) (K lam : ℝ) (N₁ m B : ℕ)
    (N : Subgroup (Equiv.Perm (Fin B))) (w : Fin m × Fin B → Bool) : Prop where
  hℓ : 1 ≤ ℓ
  hℓp : (1 / 2 : ℝ) ^ ℓ ≤ p
  hp2 : p ≤ 1 / 2
  hc : Iso5Cond N₁ ℓ K (logb 2 (m : ℝ))
  hB1 : 1 ≤ B
  hBL : (B : ℝ) < (logb 2 (m : ℝ)) ^ 2
  hl : 0 < lam
  hs : lam ≤ succ p hp0 hp1 (Fin m × Fin B) (orb w (wreath N))
  hm : (0 : ℝ) < m
  hmL : (m : ℝ) = 2 ^ logb 2 (m : ℝ)
  hΛ : Real.log (1 / lam) ≤ K + 2 * (logb 2 (m : ℝ)) ^ 3
  hfac2 : logb 2 (2 * (B.factorial : ℝ)) ≤ m * B / ℓ / 2 ^ 41

section Regimes

variable {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1} {ℓ : ℕ} {K lam : ℝ} {N₁ m B : ℕ}
  {N : Subgroup (Equiv.Perm (Fin B))} {w : Fin m × Fin B → Bool}

/-- Theorem 5, Regime 3. -/
theorem isolated_rate_R3 {a : ℝ} (ha : 1 / 400 ≤ a) (ha1 : a ≤ 1)
    (hT2 : LargeDistBound p hp0 hp1 a N₁) (h : IsoData p hp0 hp1 ℓ K lam N₁ m B N w)
    (hR3 : (2 : ℝ) ^ 10 * logb 2 (m : ℝ) < B) :
    logb 2 ((orb w (wreath N)).card : ℝ) + logb 2 (2 * (B.factorial : ℝ)) ≤
      m * B - m * B / ℓ / 2 ^ 10 := by
  obtain ⟨hℓ, hℓp, hp2, hc, hB1, hBL, hl, hs, hm, hmL, hΛ, hfac2⟩ := h
  set L := logb 2 (m : ℝ) with hLdef
  have hL128 := hc.h128
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hB0 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hBpos : (0 : ℝ) < B := by linarith
  have hP : (0 : ℝ) ≤ m * B := by positivity
  have hPℓ : (m : ℝ) * B / ℓ ≤ m * B := div_le_self hP hℓ1
  have hlogL0 : 0 ≤ logb 2 L := Real.logb_nonneg (by norm_num) (by linarith)
  have hlogB0 : 0 ≤ logb 2 (B : ℝ) := Real.logb_nonneg (by norm_num) hB0
  have hlogB : logb 2 (B : ℝ) ≤ 2 * logb 2 L := by
    have : logb 2 (B : ℝ) ≤ logb 2 (L ^ 2) := Real.logb_le_logb_of_le (by norm_num) hBpos hBL.le
    rwa [Real.logb_pow, Nat.cast_ofNat] at this
  set τ : ℝ := (2 : ℝ) ^ (-(L / 2)) with hτdef
  have hτ : 0 < τ := by positivity
  have hτhalf : τ ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) by rw [Real.rpow_neg_one]; norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hN₁B : N₁ ≤ B := by
    have : (N₁ : ℝ) < B := by nlinarith [hc.hN]
    exact_mod_cast this.le
  have hreg := regime3 p hp0 hp1 N w (r := 1 - a) hl hτ (by linarith) hs
    (fun i hi => by
      have hsucc : 1 / 2 ≤ succ p hp0 hp1 (Fin B) (orb (blockWord w i) N) := by
        linarith
      refine hT2 B hN₁B N (blockWord w i) hsucc fun h hh hne => ?_
      have hp := (two_rpow_le_pow hℓp _).trans
        (pow_le_one_sub_succ_of_move p hp0 hp1 hp2 hh hne)
      have hexp : -((ℓ : ℝ) * (hammingDist (blockWord w i) (blockWord w i ∘ h) : ℝ)) ≤ -(L / 2) :=
        (Real.rpow_le_rpow_left_iff (by norm_num)).mp (hp.trans hi)
      have hsq : (logb 2 (B : ℝ)) ^ 2 ≤ (2 * logb 2 L) ^ 2 := pow_le_pow_left₀ hlogB0 hlogB 2
      set d := (hammingDist (blockWord w i) (blockWord w i ∘ h) : ℝ)
      by_contra hcon
      push_neg at hcon
      have h1 : (ℓ : ℝ) * d ≤ ℓ * (2 * (2 * logb 2 L) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h2 := hc.hlog
      nlinarith)
  have hmfac : logb 2 (m.factorial : ℝ) ≤ m * L := logb_factorial_le m
  have h1 : (m : ℝ) * L ≤ m * B / 2 ^ 10 := by
    have := mul_le_mul_of_nonneg_left hR3.le hm.le
    nlinarith
  have hinvτ : Real.log (1 / lam) / τ ≤ m / 2 ^ 41 := by
    rw [hτdef, Real.rpow_neg (by norm_num), div_inv_eq_mul, hmL]
    have hsq : (2 : ℝ) ^ L = (2 : ℝ) ^ (L / 2) * (2 : ℝ) ^ (L / 2) := by
      rw [← Real.rpow_add (by norm_num)]; ring_nf
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (L / 2) := by positivity
    have := hc.hA3
    calc Real.log (1 / lam) * (2 : ℝ) ^ (L / 2) ≤ (K + 2 * L ^ 3) * (2 : ℝ) ^ (L / 2) :=
          mul_le_mul_of_nonneg_right hΛ hpos.le
      _ ≤ ((2 : ℝ) ^ (L / 2) / 2 ^ 41) * (2 : ℝ) ^ (L / 2) :=
          mul_le_mul_of_nonneg_right this hpos.le
      _ = (2 : ℝ) ^ L / 2 ^ 41 := by rw [hsq]; ring
  have h2 : Real.log (1 / lam) / τ * B ≤ m * B / 2 ^ 41 := by
    have := mul_le_mul_of_nonneg_right hinvτ hBpos.le
    calc _ ≤ (m : ℝ) / 2 ^ 41 * B := this
      _ = _ := by ring
  have h3 : (m : ℝ) * B * (1 - a) ≤ m * B * (1 - 1 / 400) :=
    mul_le_mul_of_nonneg_left (by linarith) hP
  linarith

/-- Theorem 5, Regime 1 with `B ≥ 2^{16} ℓ`. -/
theorem isolated_rate_R1a (h : IsoData p hp0 hp1 ℓ K lam N₁ m B N w)
    (hR3 : (B : ℝ) ≤ 2 ^ 10 * logb 2 (m : ℝ)) (hB16 : 2 ^ 16 * ℓ ≤ B) :
    logb 2 ((orb w (wreath N)).card : ℝ) + logb 2 (2 * (B.factorial : ℝ)) ≤
      m * B - m * B / ℓ / 2 ^ 10 := by
  obtain ⟨hℓ, hℓp, hp2, hc, hB1, hBL, hl, hs, hm, hmL, hΛ, hfac2⟩ := h
  set L := logb 2 (m : ℝ) with hLdef
  have hL128 := hc.h128
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  have hB0 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hBpos : (0 : ℝ) < B := by linarith
  have hP : (0 : ℝ) ≤ m * B := by positivity
  set r := B / (2 ^ 13 * ℓ) with hrdef
  have hr' : 2 ^ 13 * ℓ * r ≤ B := Nat.mul_div_le B (2 ^ 13 * ℓ)
  have hr13 : 2 ^ 13 * r ≤ B := by
    refine le_trans ?_ hr'
    calc 2 ^ 13 * r = 2 ^ 13 * 1 * r := by ring
      _ ≤ 2 ^ 13 * ℓ * r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hℓ)
  have hrup : (2 : ℝ) ^ 13 * (ℓ * r) ≤ B := by
    have : ((2 ^ 13 * ℓ * r : ℕ) : ℝ) ≤ B := by exact_mod_cast hr'
    push_cast at this; linarith
  have hrlow : (B : ℝ) / ℓ / 2 ^ 13 - 1 ≤ r := by
    have h := Nat.lt_mul_div_succ B (show 0 < 2 ^ 13 * ℓ by positivity)
    have h' : (B : ℝ) < 2 ^ 13 * ℓ * ((r : ℝ) + 1) := by exact_mod_cast h
    rw [div_div, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith
  set t := m / (2 ^ 14 * ℓ) with htdef
  have htup : (t : ℝ) ≤ m / (2 ^ 14 * ℓ) := by
    have : ((m / (2 ^ 14 * ℓ) : ℕ) : ℝ) ≤ (m : ℝ) / ((2 ^ 14 * ℓ : ℕ) : ℝ) := Nat.cast_div_le
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
    exact this
  have htlow : (m : ℝ) / (2 ^ 14 * ℓ) - 1 ≤ t := by
    have h := Nat.lt_mul_div_succ m (show 0 < 2 ^ 14 * ℓ by positivity)
    have h' : (m : ℝ) < 2 ^ 14 * ℓ * ((t : ℝ) + 1) := by exact_mod_cast h
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith
  have h12 : (12 : ℝ) * r ≤ B := by
    have : ((2 ^ 13 * r : ℕ) : ℝ) ≤ B := by exact_mod_cast hr13
    push_cast at this
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    linarith
  have hpack : ∀ Dc : Finset (Fin B → Bool),
      (∀ u ∈ Dc, ∀ u' ∈ Dc, u ≠ u' → 2 * r < hammingDist u u') →
      (Dc.card : ℝ) ≤ 2 ^ ((B : ℝ) - 12 * r) := by
    intro Dc hDc
    have h := card_le_of_dist_gt_two_mul Dc r hr13 hDc
    have h' : (Dc.card : ℝ) * 2 ^ (12 * r) ≤ 2 ^ B := by exact_mod_cast h
    rw [Real.rpow_sub (by norm_num), le_div_iff₀ (by positivity)]
    have e1 : (2 : ℝ) ^ ((B : ℝ)) = 2 ^ B := Real.rpow_natCast 2 B
    have e2 : (2 : ℝ) ^ ((12 : ℝ) * r) = 2 ^ (12 * r) := by
      rw [show (12 : ℝ) * r = ((12 * r : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [e1, e2]; exact h'
  have hcase : Real.log (1 / lam) < t * p ^ (2 * (2 * r)) := by
    have hexp : (2 : ℝ) ^ (-(L / 2)) ≤ p ^ (2 * (2 * r)) := by
      refine le_trans ?_ (two_rpow_le_pow hℓp _)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      have : (2 : ℝ) ^ 13 * (ℓ * r) ≤ 2 ^ 10 * L := hrup.trans hR3
      linarith
    have hy0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(L / 2)) := by positivity
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    rw [hmL] at htlow
    calc Real.log (1 / lam) ≤ K + 2 * L ^ 3 := hΛ
      _ < ((2 : ℝ) ^ L / (2 ^ 14 * ℓ) - 1) * (2 : ℝ) ^ (-(L / 2)) := hc.hA5
      _ ≤ t * (2 : ℝ) ^ (-(L / 2)) := mul_le_mul_of_nonneg_right htlow hy0
      _ ≤ t * p ^ (2 * (2 * r)) := mul_le_mul_of_nonneg_left hexp ht0
  set δ : ℝ := 1 / (2 ^ 13 * ℓ) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by
    rw [hδ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have ht2 : 2 * (t : ℝ) ≤ δ * m := by
    have : (2 : ℝ) * (m / (2 ^ 14 * ℓ)) = δ * m := by rw [hδ]; field_simp <;> ring
    linarith
  have hreg := regime1 p hp0 hp1 hp2 N w (2 * r) t hl
    (δ := δ) (ℓ := (B : ℝ) - 12 * r) hδ0 hδ1 ht2 (by linarith) hs hcase hpack
  -- the entropy term
  have hlogδ : logb 2 (1 / δ) ≤ 13 + ℓ := by
    rw [hδ, one_div_one_div, Real.logb_mul (by norm_num) hℓ0.ne', Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    have h1 : logb 2 (ℓ : ℝ) ≤ ℓ := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) hℓ0, Real.rpow_natCast]
      exact_mod_cast Nat.lt_two_pow_self.le
    norm_num
    exact h1
  have hent : δ * (logb 2 (1 / δ) + 2) ≤ 1 := by
    calc δ * (logb 2 (1 / δ) + 2) ≤ δ * (2 ^ 13 * ℓ) :=
          mul_le_mul_of_nonneg_left (by linarith) hδ0.le
      _ = 1 := by rw [hδ]; field_simp
  have hB16' : (2 : ℝ) ^ 16 * ℓ ≤ B := by exact_mod_cast hB16
  have hmB : (m : ℝ) ≤ m * B / ℓ / 2 ^ 16 := by
    rw [div_div, le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hB16' hm.le
    linarith
  have e1 : (m : ℝ) * (δ * (logb 2 (1 / δ) + 2)) ≤ m := by
    have := mul_le_mul_of_nonneg_left hent hm.le
    linarith
  have e2 : δ * m * B = m * B / ℓ / 2 ^ 13 := by rw [hδ]; field_simp
  have e3 : (m : ℝ) * (B - 12 * r) ≤ m * B - 12 * (m * B / ℓ / 2 ^ 13) + 12 * m := by
    have h1 := mul_le_mul_of_nonneg_left hrlow hm.le
    have h2 : (m : ℝ) * (B / ℓ / 2 ^ 13 - 1) = m * B / ℓ / 2 ^ 13 - m := by ring
    rw [h2] at h1
    linarith
  have hQ : 0 ≤ (m : ℝ) * B / ℓ := by positivity
  rw [e2] at hreg
  linarith

/-- Theorem 5, Regime 1 with `B < 2^{16} ℓ`. -/
theorem isolated_rate_R1b (h : IsoData p hp0 hp1 ℓ K lam N₁ m B N w)
    (hB16 : B < 2 ^ 16 * ℓ) :
    logb 2 ((orb w (wreath N)).card : ℝ) + logb 2 (2 * (B.factorial : ℝ)) ≤
      m * B - m * B / ℓ / 2 ^ 10 := by
  obtain ⟨hℓ, hℓp, hp2, hc, hB1, hBL, hl, hs, hm, hmL, hΛ, hfac2⟩ := h
  set L := logb 2 (m : ℝ) with hLdef
  have hL128 := hc.h128
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hB0 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hBpos : (0 : ℝ) < B := by linarith
  have hP : (0 : ℝ) ≤ m * B := by positivity
  have hPℓ : (m : ℝ) * B / ℓ ≤ m * B := div_le_self hP hℓ1
  set t := m / 32 with htdef
  have htup : (t : ℝ) ≤ m / 32 := by
    have := (Nat.cast_div_le (α := ℝ) (m := m) (n := 32))
    push_cast at this; exact this
  have htlow : (m : ℝ) / 32 - 1 ≤ t := by
    have h := Nat.lt_mul_div_succ m (show 0 < 32 by norm_num)
    have : (m : ℝ) < 32 * ((t : ℝ) + 1) := by exact_mod_cast h
    rw [div_sub_one (by norm_num), div_le_iff₀ (by norm_num)]
    linarith
  have hpack : ∀ Dc : Finset (Fin B → Bool),
      (∀ u ∈ Dc, ∀ u' ∈ Dc, u ≠ u' → B < hammingDist u u') →
      (Dc.card : ℝ) ≤ 2 ^ (0 : ℝ) := by
    intro Dc hDc
    rw [Real.rpow_zero]
    exact_mod_cast card_le_one_of_dist_gt Dc hDc
  have hcase : Real.log (1 / lam) < t * p ^ (2 * B) := by
    have hB16' : (B : ℝ) < 2 ^ 16 * ℓ := by exact_mod_cast hB16
    have hexp : (2 : ℝ) ^ (-((2 : ℝ) ^ 17 * ℓ ^ 2)) ≤ p ^ (2 * B) := by
      refine le_trans ?_ (two_rpow_le_pow hℓp _)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      have := mul_le_mul_of_nonneg_left hB16'.le (show (0 : ℝ) ≤ 2 * ℓ by linarith)
      nlinarith
    have hy0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-((2 : ℝ) ^ 17 * ℓ ^ 2)) := by positivity
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    rw [hmL] at htlow
    calc Real.log (1 / lam) ≤ K + 2 * L ^ 3 := hΛ
      _ < ((2 : ℝ) ^ L / 32 - 1) * (2 : ℝ) ^ (-((2 : ℝ) ^ 17 * ℓ ^ 2)) := hc.hA6
      _ ≤ t * (2 : ℝ) ^ (-((2 : ℝ) ^ 17 * ℓ ^ 2)) := mul_le_mul_of_nonneg_right htlow hy0
      _ ≤ t * p ^ (2 * B) := mul_le_mul_of_nonneg_left hexp ht0
  have ht2 : 2 * (t : ℝ) ≤ 1 / 16 * m := by linarith
  have hreg := regime1 p hp0 hp1 hp2 N w B t hl
    (δ := 1 / 16) (ℓ := 0) (by norm_num) (by norm_num) ht2 le_rfl hs hcase hpack
  have hlogδ : logb 2 (1 / (1 / 16 : ℝ)) = 4 := by
    rw [one_div_one_div, show (16 : ℝ) = 2 ^ 4 by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]; norm_num
  rw [hlogδ] at hreg
  have hmB : (m : ℝ) ≤ m * B := le_mul_of_one_le_right hm.le hB0
  nlinarith

end Regimes

/-- **Theorem 5 (combinatorial form).** Let `2^{-ℓ} ≤ p ≤ 1/2` with `ℓ ≥ 1`, and `c > 0`. Given
Theorem 2 in the form `LargeDistBound p a N₁` with `a ≥ 1/400`, there is `m₀` such that for
every `m ≥ m₀`, every `1 ≤ B < (log₂ m)²`, every `N ≤ S_B` and every seed `w`,
`P_c(w (N ≀ S_m)) ≥ c/(2 B!)` implies
`log₂ |w (N ≀ S_m)| + log₂(2 B!) ≤ m B (1 - 1/(2^{10} ℓ))`. -/
theorem isolated_rate {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp2 : p ≤ 1 / 2) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓp : (1 / 2 : ℝ) ^ ℓ ≤ p) {c : ℝ} (hc0 : 0 < c) {a : ℝ} (ha : 1 / 400 ≤ a) (ha1 : a ≤ 1)
    {N₁ : ℕ} (hT2 : LargeDistBound p hp0 hp1 a N₁) :
    ∃ m₀ : ℕ, IsoRate p hp0 hp1 c (1 / (2 ^ 10 * ℓ)) m₀ := by
  set K : ℝ := max 0 (Real.log (2 / c)) with hK
  obtain ⟨m₀, hm₀⟩ := exists_nat_of_eventually (ev_iso5cond N₁ hℓ (le_max_left 0 _ : 0 ≤ K))
  refine ⟨m₀, fun m hmm B hB1 hBL N w hs => ?_⟩
  have hc := hm₀ m hmm
  set L := logb 2 (m : ℝ) with hLdef
  have hL128 := hc.h128
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  have hm : (0 : ℝ) < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      rw [h, Nat.cast_zero, Real.logb_zero] at hLdef
      linarith
    · exact_mod_cast h
  have hmL : (m : ℝ) = 2 ^ L := (Real.rpow_logb (by norm_num) (by norm_num) hm).symm
  have hB0 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hBpos : (0 : ℝ) < B := by linarith
  have hlogL0 : 0 ≤ logb 2 L := Real.logb_nonneg (by norm_num) (by linarith)
  have hlogL : logb 2 L ≤ L := by
    by_contra hcon
    push_neg at hcon
    have h1 : L ^ 2 < (logb 2 L) ^ 2 := pow_lt_pow_left₀ hcon (by linarith) two_ne_zero
    have h2 : (logb 2 L) ^ 2 ≤ 64 * ℓ * (logb 2 L) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (by linarith)
    nlinarith [hc.hlog]
  have hlogB0 : 0 ≤ logb 2 (B : ℝ) := Real.logb_nonneg (by norm_num) hB0
  have hlogB : logb 2 (B : ℝ) ≤ 2 * logb 2 L := by
    have : logb 2 (B : ℝ) ≤ logb 2 (L ^ 2) := Real.logb_le_logb_of_le (by norm_num) hBpos hBL.le
    rwa [Real.logb_pow, Nat.cast_ofNat] at this
  have hfacpos : (0 : ℝ) < B.factorial := by exact_mod_cast B.factorial_pos
  set lam : ℝ := c / (2 * (B.factorial : ℝ)) with hlam
  have hl : 0 < lam := by positivity
  have hΛ : Real.log (1 / lam) ≤ K + 2 * L ^ 3 := by
    have h1 : 1 / lam = 2 / c * (B.factorial : ℝ) := by rw [hlam]; field_simp
    have hBB : (B.factorial : ℝ) ≤ (B : ℝ) ^ B := by exact_mod_cast Nat.factorial_le_pow B
    have hlogBn : Real.log B ≤ 2 * L := by
      have hl2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have : Real.log B = logb 2 B * Real.log 2 := by
        rw [logb, div_mul_cancel₀ _ hl2'.ne']
      rw [this]
      nlinarith
    have hlogB' : 0 ≤ Real.log B := Real.log_nonneg hB0
    rw [h1, Real.log_mul (by positivity) hfacpos.ne']
    have h2 : Real.log (B.factorial : ℝ) ≤ B * Real.log B := by
      rw [← Real.log_pow]
      exact Real.log_le_log hfacpos hBB
    have h3 : (B : ℝ) * Real.log B ≤ L ^ 2 * (2 * L) :=
      mul_le_mul hBL.le hlogBn hlogB' (by positivity)
    have h4 : Real.log (2 / c) ≤ K := le_max_right _ _
    nlinarith
  have hfac2 : logb 2 (2 * (B.factorial : ℝ)) ≤ m * B / ℓ / 2 ^ 41 := by
    rw [Real.logb_mul (by norm_num) hfacpos.ne', Real.logb_self_eq_one (by norm_num)]
    have h1 := logb_factorial_le B
    have h2 : (B : ℝ) * logb 2 B ≤ B * (2 * logb 2 L) := mul_le_mul_of_nonneg_left hlogB hBpos.le
    have h3 : (B : ℝ) * (1 + 2 * logb 2 L) ≤ B * ((2 : ℝ) ^ L / (2 ^ 41 * ℓ)) :=
      mul_le_mul_of_nonneg_left hc.hA2 hBpos.le
    rw [← hmL] at h3
    have h4 : (B : ℝ) * ((m : ℝ) / (2 ^ 41 * ℓ)) = m * B / ℓ / 2 ^ 41 := by field_simp
    nlinarith
  have hdata : IsoData p hp0 hp1 ℓ K lam N₁ m B N w :=
    ⟨hℓ, hℓp, hp2, hc, hB1, hBL, hl, hs, hm, hmL, hΛ, hfac2⟩
  have hgoal : (m : ℝ) * B * (1 - 1 / (2 ^ 10 * ℓ)) = m * B - m * B / ℓ / 2 ^ 10 := by
    field_simp
  rw [hgoal]
  by_cases hR3 : (2 : ℝ) ^ 10 * L < B
  · exact isolated_rate_R3 ha ha1 hT2 hdata hR3
  · push_neg at hR3
    by_cases hB16 : 2 ^ 16 * ℓ ≤ B
    · exact isolated_rate_R1a hdata hR3 hB16
    · exact isolated_rate_R1b hdata (by omega)

end InfoTheory.PaperProofs.OrbitalCodesBscConverse

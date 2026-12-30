import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.Thm3Reductions
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Theorem 3: Explicit Asymptotic Bounds, Boundary `a = r - h`, and Complete Dichotomy

Completes the asymptotic and boundary statements of Theorem 3(a)–(d) in
`paper/mr-lrc-field-size-bounds/main.tex`:
- Theorem 3(a): `Ω(r^{3/2})` bound for `(3r, r, 4, 1)` (`thm3a_cor_3r_4_1_asymp`).
- Theorem 3(b): Real-exponent Eq. (15) `Ω_{a,h}(r^{2 - 1 / min(a + 1, h - 1)})` (`thm3b_g3_bound_asymp`).
- Theorem 3(c): Uniform real-exponent Eq. (17) (`thm3c_g2_uniform_asymp`) and `Θ(r)` at the
  boundary `a = r - h` for `h ≥ 2` (`thm3c_g2_boundary_lb`, `thm3c_g2_boundary_ub`,
  `thm3c_g2_boundary_theta`).
- Theorem 3(d): `h ∈ {1, 2}` linear line `Θ_g(n)` (`thm3d_dichotomy_h_le_2`) and the full
  dichotomy with explicit exponent `epsDichotomy g h a > 0` (`thm3d_complete_dichotomy`).
-/

namespace InfoTheory.PaperProofs.MrLrcFieldSizeBounds

open scoped BigOperators Matrix Classical

section HelperPow2

/-- For any `m ≥ 2`, there exists a prime power `q` (specifically a power of `2`)
with `m ≤ q` and `q < 2 * m`. -/
lemma exists_primePow_between {m : ℕ} (hm : 2 ≤ m) :
    ∃ q : ℕ, IsPrimePow q ∧ m ≤ q ∧ q < 2 * m := by
  have hex : ∃ k : ℕ, m ≤ 2 ^ k := ⟨m, (Nat.lt_two_pow_self (n := m)).le⟩
  let k := Nat.find hex
  have hk_ge : m ≤ 2 ^ k := Nat.find_spec hex
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    rw [this, pow_zero] at hk_ge; omega
  have hk_prev : 2 ^ (k - 1) < m := lt_of_not_ge (Nat.find_min hex (by omega))
  refine ⟨2 ^ k, (Nat.prime_two.isPrimePow).pow (by omega), hk_ge, ?_⟩
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  omega

end HelperPow2

section Thm3Asymptotics

/-- The middle term of Theorem 3(a), before dropping a group. -/
theorem thm3a_cor_2r_3_1_asymp :
    ∃ c : ℝ, 0 < c ∧ ∀ (q r : ℕ), 4 ≤ r → ExistsMRLRC q 2 r 3 1 →
      c * (r : ℝ) ^ ((3 : ℝ) / 2) ≤ (q : ℝ) := by
  rcases thm2a_double_cs_asymp (h := 3) le_rfl with ⟨c₀, hc₀, hbound⟩
  refine ⟨c₀ * (3 / 4 : ℝ) ^ ((3 : ℝ) / 2), by positivity, fun q r hr hex => ?_⟩
  have hlb := hbound 2 r 1 q le_rfl le_rfl hr hex
  have hexp : (1 : ℝ) + ((min 1 (3 - 2) : ℕ) : ℝ) / ((3 - 1 : ℕ) : ℝ) = (3 : ℝ) / 2 := by
    norm_num
  rw [hexp] at hlb
  have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / (2 * ((3 - 1 : ℕ) : ℝ))) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hr_ge : (3 / 4 : ℝ) * (r : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
    have : 3 * r ≤ 4 * (r - 1) := by omega
    have hR : (3 : ℝ) * (r : ℝ) ≤ 4 * ((r - 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hrpow : ((3 / 4 : ℝ) * (r : ℝ)) ^ ((3 : ℝ) / 2) ≤ ((r - 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity) hr_ge (by positivity)
  rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg r)] at hrpow
  calc c₀ * (3 / 4 : ℝ) ^ ((3 : ℝ) / 2) * (r : ℝ) ^ ((3 : ℝ) / 2)
      = c₀ * 1 * ((3 / 4 : ℝ) ^ ((3 : ℝ) / 2) * (r : ℝ) ^ ((3 : ℝ) / 2)) := by ring
    _ ≤ c₀ * (2 : ℝ) ^ ((1 : ℝ) / (2 * ((3 - 1 : ℕ) : ℝ))) * ((r - 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h2pow hc₀.le) hrpow (by positivity) (by positivity)
    _ ≤ (q : ℝ) := by simpa using hlb

/-- **Theorem 3(a)** real-exponent `Ω(r^{3/2})` bound for `(3r, r, 4, 1)`. -/
theorem thm3a_cor_3r_4_1_asymp :
    ∃ c : ℝ, 0 < c ∧ ∀ (q r : ℕ), 4 ≤ r → ExistsMRLRC q 3 r 4 1 →
      c * (r : ℝ) ^ ((3 : ℝ) / 2) ≤ (q : ℝ) := by
  obtain ⟨c, hc, hb⟩ := thm3a_cor_2r_3_1_asymp
  refine ⟨c, hc, fun q r hr hex => ?_⟩
  have hdrop := thm3a_group_dropping (g := 3) (r := r) (h := 4) (a := 1) (t := 1)
    (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) (by omega) hex
  exact hb q r hr hdrop

/-- **Theorem 3(b)** real-exponent `Ω_{a,h}` bound (Eq. (15)):
For fixed `a ≥ 1, h ≥ 4`, there exists `c = c(a, h) > 0` such that for all `r ≥ a + h`,
every `(3r, r, h, a)` MR-LRC over `F_q` satisfies `c * r^{2 - 1 / min(a + 1, h - 1)} ≤ q`. -/
theorem thm3b_g3_bound_asymp {a h : ℕ} (ha : 1 ≤ a) (hh : 4 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q r : ℕ), a + h ≤ r → ExistsMRLRC q 3 r h a →
      c * (r : ℝ) ^ (2 - (1 : ℝ) / ((min (a + 1) (h - 1) : ℕ) : ℝ)) ≤ (q : ℝ) := by
  by_cases hle : h ≤ a + 2
  · rcases thm2a_double_cs_asymp (h := h) (by omega) with ⟨c₀, hc₀, hbound⟩
    let α : ℝ := 2 - (1 : ℝ) / ((min (a + 1) (h - 1) : ℕ) : ℝ)
    have hα_nn : 0 ≤ α := by
      dsimp only [α]
      have h1 : (1 : ℝ) ≤ ((min (a + 1) (h - 1) : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ min (a + 1) (h - 1) by omega)
      have hdiv : (1 : ℝ) / ((min (a + 1) (h - 1) : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact h1
      linarith
    refine ⟨c₀ * (1 / ((a + 1 : ℕ) : ℝ)) ^ α, by positivity, fun q r hr hex => ?_⟩
    have hlb := hbound 3 r a q (by omega) ha hr hex
    have hmin1 : min a (h - 2) = h - 2 := min_eq_right (by omega)
    have hmin2 : min (a + 1) (h - 1) = h - 1 := min_eq_right (by omega)
    have hexp : (1 : ℝ) + ((min a (h - 2) : ℕ) : ℝ) / ((h - 1 : ℕ) : ℝ) = α := by
      dsimp only [α]
      rw [hmin1, hmin2]
      have hh1 : ((h - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsub : ((h - 2 : ℕ) : ℝ) = ((h - 1 : ℕ) : ℝ) - 1 := by
        have : h - 2 + 1 = h - 1 := by omega
        have hR : ((h - 2 : ℕ) : ℝ) + 1 = ((h - 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      rw [hsub]; field_simp [hh1]; ring
    rw [hexp] at hlb
    have h3pow : (1 : ℝ) ≤ ((3 : ℕ) : ℝ) ^ ((1 : ℝ) / (2 * ((h - 1 : ℕ) : ℝ))) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hra : (1 / ((a + 1 : ℕ) : ℝ)) * (r : ℝ) ≤ ((r - a : ℕ) : ℝ) := by
      have hnat : r ≤ (a + 1) * (r - a) := by
        zify [show a ≤ r by omega]; nlinarith
      have hR : (r : ℝ) ≤ ((a + 1 : ℕ) : ℝ) * ((r - a : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [one_div_mul_eq_div, div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
      linarith
    have hrpow : ((1 / ((a + 1 : ℕ) : ℝ)) * (r : ℝ)) ^ α ≤ ((r - a : ℕ) : ℝ) ^ α :=
      Real.rpow_le_rpow (by positivity) hra hα_nn
    rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg r)] at hrpow
    calc c₀ * (1 / ((a + 1 : ℕ) : ℝ)) ^ α * (r : ℝ) ^ α
        = c₀ * 1 * ((1 / ((a + 1 : ℕ) : ℝ)) ^ α * (r : ℝ) ^ α) := by ring
      _ ≤ c₀ * ((3 : ℕ) : ℝ) ^ ((1 : ℝ) / (2 * ((h - 1 : ℕ) : ℝ))) * ((r - a : ℕ) : ℝ) ^ α := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h3pow hc₀.le) hrpow (by positivity) (by positivity)
      _ ≤ (q : ℝ) := hlb
  · push Not at hle
    rcases thm2a_double_cs_asymp (h := a + 2) (by omega) with ⟨c₀, hc₀, hbound⟩
    let α : ℝ := 2 - (1 : ℝ) / ((min (a + 1) (h - 1) : ℕ) : ℝ)
    have hα_nn : 0 ≤ α := by
      dsimp only [α]
      have h1 : (1 : ℝ) ≤ ((min (a + 1) (h - 1) : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ min (a + 1) (h - 1) by omega)
      have hdiv : (1 : ℝ) / ((min (a + 1) (h - 1) : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact h1
      linarith
    refine ⟨c₀ * (1 / ((a + 1 : ℕ) : ℝ)) ^ α, by positivity, fun q r hr hex => ?_⟩
    have hdrop := thm3a_group_dropping (g := 3) (r := r) (h := h) (a := a) (t := h - (a + 2))
      (by omega) (by omega) ha (by omega) (by omega) (by omega) (by omega) hex
    have hsubh : h - (h - (a + 2)) = a + 2 := by omega
    rw [hsubh] at hdrop
    have hlb := hbound 2 r a q le_rfl ha (by omega) hdrop
    have hmin1 : min a (a + 2 - 2) = a := by simp
    have hmin2 : min (a + 1) (h - 1) = a + 1 := min_eq_left (by omega)
    have hexp : (1 : ℝ) + ((min a (a + 2 - 2) : ℕ) : ℝ) / ((a + 2 - 1 : ℕ) : ℝ) = α := by
      dsimp only [α]
      rw [hmin1, hmin2, show a + 2 - 1 = a + 1 by omega]
      have ha1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [ha1]; ring
    rw [hexp] at hlb
    have h2pow : (1 : ℝ) ≤ ((2 : ℕ) : ℝ) ^ ((1 : ℝ) / (2 * ((a + 2 - 1 : ℕ) : ℝ))) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hra : (1 / ((a + 1 : ℕ) : ℝ)) * (r : ℝ) ≤ ((r - a : ℕ) : ℝ) := by
      have hnat : r ≤ (a + 1) * (r - a) := by
        zify [show a ≤ r by omega]; nlinarith
      have hR : (r : ℝ) ≤ ((a + 1 : ℕ) : ℝ) * ((r - a : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [one_div_mul_eq_div, div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
      linarith
    have hrpow : ((1 / ((a + 1 : ℕ) : ℝ)) * (r : ℝ)) ^ α ≤ ((r - a : ℕ) : ℝ) ^ α :=
      Real.rpow_le_rpow (by positivity) hra hα_nn
    rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg r)] at hrpow
    calc c₀ * (1 / ((a + 1 : ℕ) : ℝ)) ^ α * (r : ℝ) ^ α
        = c₀ * 1 * ((1 / ((a + 1 : ℕ) : ℝ)) ^ α * (r : ℝ) ^ α) := by ring
      _ ≤ c₀ * ((2 : ℕ) : ℝ) ^ ((1 : ℝ) / (2 * ((a + 2 - 1 : ℕ) : ℝ))) * ((r - a : ℕ) : ℝ) ^ α := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h2pow hc₀.le) hrpow (by positivity) (by positivity)
      _ ≤ (q : ℝ) := hlb

/-- **Theorem 3(c)** uniform real-exponent bound (Eq. (17)):
For every fixed `h ≥ 3`, there exists `c_h > 0` (depending solely on `h`) such that for every
`1 ≤ a ≤ r - h - 1`, setting `c = min(a, r - a - h)` and `m = min(c, h - 2)`,
every `(2r, r, h, a)` MR-LRC over `F_q` satisfies
`c_h * r^{1 + max(m / (h - 1), m / (m + 2))} ≤ q` and in particular `c_h * r^{4/3} ≤ q`. -/
theorem thm3c_g2_uniform_asymp {h : ℕ} (hh : 3 ≤ h) :
    ∃ c_h : ℝ, 0 < c_h ∧ ∀ (q r a : ℕ), 1 ≤ a → a + h < r →
      ExistsMRLRC q 2 r h a →
      let c := min a (r - a - h)
      let m := min c (h - 2)
      c_h * (r : ℝ) ^ (1 + max ((m : ℝ) / ((h - 1 : ℕ) : ℝ)) ((m : ℝ) / ((m + 2 : ℕ) : ℝ))) ≤ (q : ℝ) ∧
      c_h * (r : ℝ) ^ ((4 : ℝ) / 3) ≤ (q : ℝ) := by
  rcases thm2a_double_cs_asymp (h := h) hh with ⟨c₁, hc₁, hbound1⟩
  -- For `h ≥ 4`, also obtain a uniform-in-`a'` constant `c₂(h) > 0` for `thm2b_quotient_opt_asymp` over `1 ≤ a' ≤ h - 3`
  have hex_c2 : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ (a' : ℕ), 1 ≤ a' → a' + 3 ≤ h →
      ∀ (r q : ℕ), a' + h ≤ r → ExistsMRLRC q 2 r h a' →
        c₂ * (r : ℝ) ^ (2 - (2 : ℝ) / ((a' + 2 : ℕ) : ℝ)) ≤ (q : ℝ) := by
    by_cases hh4 : 4 ≤ h
    · let S : Finset ℕ := Finset.Icc 1 (h - 3)
      have hSne : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      let f : ℕ → ℝ := fun a' =>
        if hcond : 1 ≤ a' ∧ a' + 3 ≤ h then
          Classical.choose (thm2b_quotient_opt_asymp hcond.1 hcond.2)
        else 1
      have hf_pos : ∀ a' ∈ S, 0 < f a' := by
        intro a' ha'
        have hcond : 1 ≤ a' ∧ a' + 3 ≤ h := by
          rcases Finset.mem_Icc.mp ha' with ⟨h1, h2⟩; omega
        simp only [f, dif_pos hcond]
        exact (Classical.choose_spec (thm2b_quotient_opt_asymp hcond.1 hcond.2)).1
      let c₂ := S.inf' hSne f
      have hc₂_pos : 0 < c₂ := (Finset.lt_inf'_iff hSne).mpr hf_pos
      refine ⟨c₂, hc₂_pos, fun a' ha' hha' r q hr hex => ?_⟩
      have ha'S : a' ∈ S := Finset.mem_Icc.mpr ⟨ha', by omega⟩
      have hc₂_le : c₂ ≤ f a' := Finset.inf'_le f ha'S
      have hcond : 1 ≤ a' ∧ a' + 3 ≤ h := ⟨ha', hha'⟩
      have hspec := (Classical.choose_spec (thm2b_quotient_opt_asymp hcond.1 hcond.2)).2 2 r q le_rfl hr hex
      simp only [Nat.reduceSub, Nat.cast_one, Real.one_rpow, mul_one] at hspec
      have hf_eq : f a' = Classical.choose (thm2b_quotient_opt_asymp hcond.1 hcond.2) := dif_pos hcond
      rw [hf_eq] at hc₂_le
      exact le_trans (mul_le_mul_of_nonneg_right hc₂_le (by positivity)) hspec
    · refine ⟨1, zero_lt_one, fun a' ha' hha' => by omega⟩
  rcases hex_c2 with ⟨c₂, hc₂, hbound2⟩
  let c_h : ℝ := min (c₁ / 4) c₂
  have hch_pos : 0 < c_h := lt_min (by positivity) hc₂
  refine ⟨c_h, hch_pos, fun q r a ha hr hex => ?_⟩
  intro c m
  have hc_ge1 : 1 ≤ c := le_min ha (by omega)
  have hm_ge1 : 1 ≤ m := le_min hc_ge1 (by omega)
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  -- By `thm3c_g2_duality`, we have `ExistsMRLRC q 2 r h c`
  have hex_c : ExistsMRLRC q 2 r h c := by
    by_cases hle : a ≤ r - a - h
    · have : c = a := min_eq_left hle
      rwa [this]
    · have : c = r - a - h := min_eq_right (by omega)
      rw [this]
      exact (thm3c_g2_duality ha (by omega) hr).mp hex
  -- Bound 1: `c_h * r^{1 + m / (h - 1)} ≤ q` from `thm2a_double_cs_asymp` (since `r - c ≥ r / 2`)
  have hrc_ge_half : (r : ℝ) / 2 ≤ ((r - c : ℕ) : ℝ) := by
    have h2c : 2 * c ≤ r - h := by
      have h1 : c ≤ a := min_le_left _ _
      have h2 : c ≤ r - a - h := min_le_right _ _
      omega
    have hnat : r ≤ 2 * (r - c) := by omega
    have hR : (r : ℝ) ≤ 2 * ((r - c : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hlb1 : c_h * (r : ℝ) ^ (1 + (m : ℝ) / ((h - 1 : ℕ) : ℝ)) ≤ (q : ℝ) := by
    have hcs := hbound1 2 r c q le_rfl hc_ge1 (by omega) hex_c
    have h2pow : (1 : ℝ) ≤ ((2 : ℕ) : ℝ) ^ ((1 : ℝ) / (2 * ((h - 1 : ℕ) : ℝ))) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    set e1 : ℝ := 1 + (m : ℝ) / ((h - 1 : ℕ) : ℝ)
    have he1_nn : 0 ≤ e1 := by dsimp [e1]; positivity
    have he1_le2 : e1 ≤ 2 := by
      dsimp [e1]
      have hm_le : (m : ℝ) ≤ ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ h - 1 by omega)
      have hdiv : (m : ℝ) / ((h - 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr (by omega))]; exact hm_le
      linarith
    have hhalf_pow : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ e1 := by
      calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (1 / 2 : ℝ) ^ e1 := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) he1_le2
    have hrpow : ((1 / 2 : ℝ) * (r : ℝ)) ^ e1 ≤ ((r - c : ℕ) : ℝ) ^ e1 :=
      Real.rpow_le_rpow (by positivity) (by linarith) he1_nn
    rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg r)] at hrpow
    have hch_le : c_h ≤ c₁ / 4 := min_le_left _ _
    calc c_h * (r : ℝ) ^ e1
        ≤ (c₁ / 4) * (r : ℝ) ^ e1 := mul_le_mul_of_nonneg_right hch_le (by positivity)
      _ = c₁ * 1 * ((1 / 4 : ℝ) * (r : ℝ) ^ e1) := by ring
      _ ≤ c₁ * ((2 : ℕ) : ℝ) ^ ((1 : ℝ) / (2 * ((h - 1 : ℕ) : ℝ))) * ((r - c : ℕ) : ℝ) ^ e1 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h2pow hc₁.le)
            (le_trans (mul_le_mul_of_nonneg_right hhalf_pow (by positivity)) hrpow)
            (by positivity) (by positivity)
      _ ≤ (q : ℝ) := hcs
  -- Bound 2: `c_h * r^{1 + max(m / (h - 1), m / (m + 2))} ≤ q`
  have hmax_bound :
      c_h * (r : ℝ) ^ (1 + max ((m : ℝ) / ((h - 1 : ℕ) : ℝ)) ((m : ℝ) / ((m + 2 : ℕ) : ℝ))) ≤ (q : ℝ) := by
    by_cases hcm : c ≤ h - 3
    · have hm_eq : m = c := min_eq_left (by omega)
      have hlb2 : c_h * (r : ℝ) ^ (1 + (m : ℝ) / ((m + 2 : ℕ) : ℝ)) ≤ (q : ℝ) := by
        have h2 := hbound2 c hc_ge1 (by omega) r q (by omega) hex_c
        have hexp2 : 2 - (2 : ℝ) / ((c + 2 : ℕ) : ℝ) = 1 + (m : ℝ) / ((m + 2 : ℕ) : ℝ) := by
          rw [hm_eq]
          have hc2_ne : ((c + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp [hc2_ne]; ring
        rw [hexp2] at h2
        exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) h2
      rcases le_total ((m : ℝ) / ((h - 1 : ℕ) : ℝ)) ((m : ℝ) / ((m + 2 : ℕ) : ℝ)) with hle | hle
      · rw [max_eq_right hle]; exact hlb2
      · rw [max_eq_left hle]; exact hlb1
    · -- `c ≥ h - 2`, so `m = h - 2`, hence `m / (m + 2) = (h - 2) / h ≤ (h - 2) / (h - 1) = m / (h - 1)`
      have hm_eq : m = h - 2 := min_eq_right (by omega)
      have hle_max : (m : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ (m : ℝ) / ((h - 1 : ℕ) : ℝ) := by
        apply div_le_div_of_nonneg_left (Nat.cast_nonneg m) (Nat.cast_pos.mpr (by omega))
        exact_mod_cast (show h - 1 ≤ m + 2 by omega)
      rw [max_eq_left hle_max]
      exact hlb1
  -- Finally, `4 / 3 ≤ 1 + m / (m + 2) ≤ 1 + max(...)`
  have h43_le : (4 : ℝ) / 3 ≤ 1 + max ((m : ℝ) / ((h - 1 : ℕ) : ℝ)) ((m : ℝ) / ((m + 2 : ℕ) : ℝ)) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
    have h13 : (1 : ℝ) / 3 ≤ (m : ℝ) / ((m + 2 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr (by omega))]
      push_cast; linarith
    have hle_m := le_max_right ((m : ℝ) / ((h - 1 : ℕ) : ℝ)) ((m : ℝ) / ((m + 2 : ℕ) : ℝ))
    linarith
  refine ⟨hmax_bound, le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hr_ge1 h43_le) hch_pos.le) hmax_bound⟩

end Thm3Asymptotics

section Thm3Boundary

/-- **Theorem 3(c)** boundary lower bound at `a = r - h` (`h ≥ 2, r > h`):
Any `(2r, r, h, r - h)` MR-LRC over `F_q` satisfies `q ≥ 2r - h + 1`. -/
theorem thm3c_g2_boundary_lb {q r h : ℕ} (hh : 2 ≤ h) (hr : h < r)
    (hex : ExistsMRLRC q 2 r h (r - h)) :
    2 * r - h + 1 ≤ q := by
  rcases hex with ⟨F, hF, hFin, rfl, L, G, hMR⟩
  let H := parityCheckMatrix L G
  let C : Submodule F (Fin 2 × Fin r → F) := LinearMap.ker H.mulVecLin
  -- `H` is surjective (any admissible pattern has size `2*(r-h) + h = 2r - h`)
  have hH_surj : Function.Surjective H.mulVecLin := by
    rcases exists_finset_card (r := r) (k := r) le_rfl with ⟨Q0, hQ0⟩
    rcases exists_finset_card (r := r) (k := r - h) (by omega) with ⟨S1, hS1⟩
    let E := ofSlices (fun i : Fin 2 => if i = 0 then Q0 else S1)
    have hEadm : IsAdmissible 2 r h (r - h) E := by
      refine ⟨fun i => if i = 0 then h else 0, ?_, ?_, ?_⟩
      · intro i; dsimp; split_ifs <;> omega
      · simp [Fin.sum_univ_two]
      · intro i; rw [groupSlice_ofSlices]; dsimp; split_ifs <;> simp [hQ0, hS1]; omega
    have hcardE : Fintype.card ((Fin 2 × Fin (r - h)) ⊕ Fin h) = E.card := by
      rw [card_of_isAdmissible hEadm]; simp
    have he : Nonempty (((Fin 2 × Fin (r - h)) ⊕ Fin h) ≃ E) := by
      rw [← Fintype.card_eq]; simpa [Fintype.card_coe] using hcardE
    rcases he with ⟨e⟩
    have hdet := (colsNonsingular_iff_isUnit_det H E e).mp (hMR E hEadm)
    let A := H.submatrix id (fun i => (e i).1)
    rcases (Matrix.isUnit_iff_isUnit_det A).mpr hdet with ⟨U, hU⟩
    intro y
    let v := (U.inv : Matrix _ _ F).mulVec y
    let x : Fin 2 × Fin r → F := fun p => if hp : p ∈ E then v (e.symm ⟨p, hp⟩) else 0
    refine ⟨x, ?_⟩
    ext row
    have hAv : (A.mulVec v) row = y row := by
      dsimp [v]; rw [Matrix.mulVec_mulVec, ← hU, Units.mul_inv, Matrix.one_mulVec]
    rw [← hAv]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, A, Matrix.submatrix_apply, id_eq]
    rw [← Finset.sum_subset (Finset.subset_univ E)]
    · rw [← Finset.sum_coe_sort E]
      refine Fintype.sum_equiv e.symm _ _ fun b => ?_
      have hb : b.1 ∈ E := b.2
      simp [x, hb]
    · intro p _ hp; simp [x, hp]
  have hC_dim : Module.finrank F C = h := by
    have hrn := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
    rw [LinearMap.range_eq_top.mpr hH_surj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card] at hrn
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hrn
    change 2 * (r - h) + h + Module.finrank F C = 2 * r at hrn
    omega
  -- Basis of `C` forms an `h × (2r)` MDS matrix!
  let bC : Module.Basis (Fin h) F C := (Module.finBasis F C).reindex (finCongr hC_dim)
  let e2r : Fin 2 × Fin r ≃ Fin (2 * r) := finProdFinEquiv
  let M : Matrix (Fin h) (Fin (2 * r)) F := Matrix.of fun t j => (bC t).1 (e2r.symm j)
  have hM_mds : IsMDSMatrix M := by
    intro S hScard
    have heS : Nonempty (Fin h ≃ S) := by
      rw [← Fintype.card_eq]; simpa [Fintype.card_coe] using hScard.symm
    rcases heS with ⟨eS⟩
    rw [colsNonsingular_iff_isUnit_det M S eS]
    let A' : Matrix (Fin h) (Fin h) F := M.submatrix id (fun i => (eS i).1)
    -- Show `A'ᵀ` has trivial kernel, hence `det A' = det A'ᵀ` is a unit!
    have hkerT : LinearMap.ker A'ᵀ.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u hu
      rw [LinearMap.mem_ker] at hu
      let x : Fin 2 × Fin r → F := ∑ t : Fin h, u t • (bC t).1
      have hxC : x ∈ C := Submodule.sum_mem C fun t _ => C.smul_mem (u t) (bC t).2
      let E' : Finset (Fin 2 × Fin r) := S.image e2r.symm
      have hE'_card : E'.card = h := by
        rw [Finset.card_image_of_injective _ e2r.symm.injective, hScard]
      let E : Finset (Fin 2 × Fin r) := Finset.univ \ E'
      -- `E` is admissible for `(2r, r, h, r - h)`
      have hEadm : IsAdmissible 2 r h (r - h) E := by
        have hslice_compl : ∀ i : Fin 2, (groupSlice E i).card = r - (groupSlice E' i).card := by
          intro i
          have hdisj : Disjoint (groupSlice E i) (groupSlice E' i) := by
            rw [Finset.disjoint_left]; intro c hc1 hc2
            exact (Finset.mem_sdiff.mp (mem_groupSlice.mp hc1)).2 (mem_groupSlice.mp hc2)
          have hunion : groupSlice E i ∪ groupSlice E' i = Finset.univ := by
            ext c; simp only [Finset.mem_union, mem_groupSlice, E, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
          have htot := Finset.card_union_of_disjoint hdisj
          rw [hunion, Finset.card_univ, Fintype.card_fin] at htot; omega
        have hE'_sum : (groupSlice E' 0).card + (groupSlice E' 1).card = h := by
          have hpart : E'.card = ∑ i : Fin 2, (E'.filter (fun p => p.1 = i)).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext ⟨i, j⟩; simp
            · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
              intro p hp1 hp2; exact hij ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
          rw [hE'_card, Fin.sum_univ_two, ← card_groupSlice, ← card_groupSlice] at hpart
          exact hpart.symm
        refine ⟨fun i => h - (groupSlice E' i).card, ?_, ?_, ?_⟩
        · intro i; dsimp; omega
        · simp only [Fin.sum_univ_two]; omega
        · intro i; rw [hslice_compl i]; dsimp
          fin_cases i
          · change r - (groupSlice E' 0).card = (r - h) + (h - (groupSlice E' 0).card); omega
          · change r - (groupSlice E' 1).card = (r - h) + (h - (groupSlice E' 1).card); omega
      have hx_supp : ∀ p, p ∉ E → x p = 0 := by
        intro p hp
        have hpE' : p ∈ E' := by
          simp only [E, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hp; exact hp
        rcases Finset.mem_image.mp hpE' with ⟨j, hjS, rfl⟩
        have h0 := congrFun hu (eS.symm ⟨j, hjS⟩)
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          A', Matrix.submatrix_apply, id_eq, M, Matrix.of_apply, Pi.zero_apply,
          Equiv.apply_symm_apply] at h0
        simpa [x, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h0
      have hx0 : x = 0 := hMR E hEadm x hx_supp hxC
      have hxC0 : ∑ t : Fin h, u t • bC t = 0 := Subtype.ext (by simpa [x, SetLike.val_smul] using hx0)
      exact funext (Fintype.linearIndependent_iff.mp bC.linearIndependent u hxC0)
    have hdetT : IsUnit A'ᵀ.det := by
      have hinj : Function.Injective A'ᵀ.mulVecLin := LinearMap.ker_eq_bot.mp hkerT
      have hbij : Function.Bijective A'ᵀ.mulVecLin := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      let f := LinearEquiv.ofBijective A'ᵀ.mulVecLin hbij
      let B : Matrix (Fin h) (Fin h) F := LinearMap.toMatrix' f.symm.toLinearMap
      have hAB : A'ᵀ * B = 1 := by
        apply Matrix.toLin'.injective; refine LinearMap.ext fun v => ?_
        simp only [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply,
          B, Matrix.toLin'_toMatrix']; exact f.apply_symm_apply v
      have hBA : B * A'ᵀ = 1 := by
        apply Matrix.toLin'.injective; refine LinearMap.ext fun v => ?_
        simp only [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply,
          B, Matrix.toLin'_toMatrix']; exact f.symm_apply_apply v
      exact (Matrix.isUnit_iff_isUnit_det A'ᵀ).mp ⟨⟨A'ᵀ, B, hAB, hBA⟩, rfl⟩
    rw [Matrix.det_transpose] at hdetT
    exact hdetT
  exact mds_field_size_lb hh (by omega) M hM_mds

/-- **Theorem 3(c)** boundary Reed--Solomon upper bound at `a = r - h`:
For any finite field `F` of size `q ≥ 2r` and `1 ≤ h < r`, there exists a `(2r, r, h, r - h)`
MR-LRC over `F`. -/
theorem thm3c_g2_boundary_ub {F : Type*} [Field F] [Fintype F] {r h : ℕ}
    (hh : 1 ≤ h) (hr : h < r) (hq : 2 * r ≤ Fintype.card F) :
    ∃ (L : Fin 2 → Matrix (Fin (r - h)) (Fin r) F)
      (G : Fin 2 → Matrix (Fin h) (Fin r) F),
      IsMRLRC L G := by
  -- Pick `2r` distinct evaluation points `α : Fin 2 × Fin r → F`
  have hle : 2 * r ≤ (Finset.univ : Finset F).card := by simp [hq]
  rcases Finset.exists_subset_card_eq hle with ⟨Spts, _, hSpts_card⟩
  have hePts : Nonempty ((Fin 2 × Fin r) ≃ Spts) := by
    rw [← Fintype.card_eq]; simp [Fintype.card_coe, hSpts_card]
  rcases hePts with ⟨ePts⟩
  let α : Fin 2 × Fin r → F := fun p => (ePts p).1
  have hα_inj : Function.Injective α := fun p₁ p₂ h => ePts.injective (Subtype.ext h)
  -- `h × (2r)` Vandermonde matrix `V[t, p] = α(p)^t`
  let V : Matrix (Fin h) (Fin 2 × Fin r) F := Matrix.of fun t p => (α p) ^ t.1
  -- Helper: any `h`-subset `E'` of `Fin 2 × Fin r` gives a nonsingular `h × h` Vandermonde submatrix
  have hV_mds : ∀ E' : Finset (Fin 2 × Fin r), E'.card = h →
      ∀ u : Fin h → F, (∀ p ∈ E', (u ᵥ* V) p = 0) → u = 0 := by
    intro E' hE' u hu
    have heE' : Nonempty (Fin h ≃ E') := by
      rw [← Fintype.card_eq]; simpa [Fintype.card_coe] using hE'.symm
    rcases heE' with ⟨eE'⟩
    let β : Fin h → F := fun j => α (eE' j).1
    have hβ_inj : Function.Injective β := fun j₁ j₂ h => eE'.injective (Subtype.ext (hα_inj h))
    have hdet_ne : (Matrix.vandermonde β).det ≠ 0 := by
      rw [Matrix.det_vandermonde]
      apply Finset.prod_ne_zero_iff.mpr; intro i _
      apply Finset.prod_ne_zero_iff.mpr; intro j hj
      rw [Finset.mem_Ioi] at hj
      exact sub_ne_zero.mpr (hβ_inj.ne (ne_of_gt hj))
    have hmul : (Matrix.vandermonde β).mulVec u = 0 := by
      ext j
      have hj := hu (eE' j).1 (eE' j).2
      simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, β, Pi.zero_apply]
      simpa [Matrix.vecMul, dotProduct, V, Matrix.of_apply, mul_comm] using hj
    have hunit : IsUnit (Matrix.vandermonde β) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
    rcases hunit with ⟨U, hU⟩
    have h1 : (U.inv : Matrix (Fin h) (Fin h) F).mulVec ((Matrix.vandermonde β).mulVec u) = 0 := by
      rw [hmul, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, ← hU, U.inv_val, Matrix.one_mulVec] at h1
    exact h1
  -- `D = ker V.mulVecLin` has dimension `2r - h`
  let D : Submodule F (Fin 2 × Fin r → F) := LinearMap.ker V.mulVecLin
  have hV_surj : Function.Surjective V.mulVecLin := by
    have hT_inj : Function.Injective Vᵀ.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      rcases exists_finset_card (r := r) (k := h) (by omega) with ⟨T0, hT0⟩
      let E' : Finset (Fin 2 × Fin r) := T0.image (Prod.mk 0)
      have hE' : E'.card = h := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hT0]
      apply hV_mds E' hE' u
      intro p _
      have hp := congrFun hu p
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
        Matrix.transpose_apply, mul_comm] using hp
    have hrankT : Vᵀ.rank = h := by
      unfold Matrix.rank
      have hrn := LinearMap.finrank_range_add_finrank_ker Vᵀ.mulVecLin
      rw [LinearMap.ker_eq_bot.mpr hT_inj, finrank_bot, add_zero,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
      exact hrn
    have hrank : V.rank = h := by rw [← Matrix.rank_transpose, hrankT]
    have htop : LinearMap.range V.mulVecLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      exact hrank
    exact LinearMap.range_eq_top.mp htop
  have hD_dim : Module.finrank F D = 2 * (r - h) + h := by
    have hrn := LinearMap.finrank_range_add_finrank_ker V.mulVecLin
    rw [LinearMap.range_eq_top.mpr hV_surj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card] at hrn
    simp only [Fintype.card_prod, Fintype.card_fin] at hrn
    change h + Module.finrank F D = 2 * r at hrn
    omega
  -- Local subcodes `localSub i = {x ∈ D | ∀ j ≠ i, x(j, ·) = 0}` have dimension `r - h`
  let localSub : Fin 2 → Submodule F (Fin 2 × Fin r → F) := fun i =>
    { carrier := {x ∈ D | ∀ j c, j ≠ i → x (j, c) = 0}
      add_mem' := fun hx hy => ⟨D.add_mem hx.1 hy.1, fun j c hj => by simp [hx.2 j c hj, hy.2 j c hj]⟩
      zero_mem' := ⟨D.zero_mem, fun _ _ _ => rfl⟩
      smul_mem' := fun s x hx => ⟨D.smul_mem s hx.1, fun j c hj => by simp [hx.2 j c hj]⟩ }
  have hlocal_dim : ∀ i : Fin 2, Module.finrank F (localSub i) = r - h := by
    intro i
    let Vi : Matrix (Fin h) (Fin r) F := Matrix.of fun t c => V t (i, c)
    let e : localSub i ≃ₗ[F] LinearMap.ker Vi.mulVecLin :=
      { toFun := fun x => ⟨fun c => x.1 (i, c), by
          rw [LinearMap.mem_ker]
          ext t
          have ht := congrFun x.2.1 t
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Vi, Matrix.of_apply,
            Pi.zero_apply] at ht ⊢
          rw [Fintype.sum_prod_type, Finset.sum_eq_single i] at ht
          · exact ht
          · intro j _ hji
            apply Finset.sum_eq_zero; intro c _; rw [x.2.2 j c hji, mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨fun p => if p.1 = i then y.1 p.2 else 0, ⟨by
          rw [LinearMap.mem_ker]
          ext t
          have ht := congrFun y.2 t
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Vi, Matrix.of_apply,
            Pi.zero_apply] at ht ⊢
          rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
          · simpa using ht
          · intro j _ hji; apply Finset.sum_eq_zero; intro c _; simp [hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi, fun j c hji => by simp [hji]⟩⟩
        left_inv := fun x => by
          apply Subtype.ext; ext ⟨j, c⟩
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji, x.2.2 j c hji]
        right_inv := fun y => by apply Subtype.ext; ext c; simp }
    rw [e.finrank_eq]
    have hVi_surj : Function.Surjective Vi.mulVecLin := by
      have hTi_inj : Function.Injective Viᵀ.mulVecLin := by
        rw [injective_iff_map_eq_zero]
        intro u hu
        rcases exists_finset_card (r := r) (k := h) (by omega) with ⟨T0, hT0⟩
        let E' : Finset (Fin 2 × Fin r) := T0.image (Prod.mk i)
        have hE' : E'.card = h := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hT0]
        apply hV_mds E' hE' u
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨c, _, rfl⟩
        have hc := congrFun hu c
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
          Matrix.transpose_apply, Vi, Matrix.of_apply, mul_comm] using hc
      have hrankT : Viᵀ.rank = h := by
        unfold Matrix.rank
        have hrn := LinearMap.finrank_range_add_finrank_ker Viᵀ.mulVecLin
        rw [LinearMap.ker_eq_bot.mpr hTi_inj, finrank_bot, add_zero,
          Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
        exact hrn
      have hrank : Vi.rank = h := by rw [← Matrix.rank_transpose, hrankT]
      have htop : LinearMap.range Vi.mulVecLin = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
        exact hrank
      exact LinearMap.range_eq_top.mp htop
    have hrn := LinearMap.finrank_range_add_finrank_ker Vi.mulVecLin
    rw [LinearMap.range_eq_top.mpr hVi_surj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin] at hrn
    omega
  -- Extend bases of `localSub 0` and `localSub 1` by `h` vectors of `D`
  have hdisj01 : Disjoint (localSub 0) (localSub 1) := by
    rw [Submodule.disjoint_def]
    intro x hx0 hx1
    ext ⟨j, c⟩
    fin_cases j
    · exact hx1.2 0 c (by decide)
    · exact hx0.2 1 c (by decide)
  have hlocal_le : ∀ i : Fin 2, localSub i ≤ D := fun _ _ hx => hx.1
  have hsup_le : localSub 0 ⊔ localSub 1 ≤ D := sup_le (hlocal_le 0) (hlocal_le 1)
  have hsup_dim : Module.finrank F (localSub 0 ⊔ localSub 1 : Submodule F _) = 2 * (r - h) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (localSub 0) (localSub 1)
    rw [hdisj01.eq_bot, finrank_bot, add_zero, hlocal_dim 0, hlocal_dim 1] at h
    omega
  let Usub : Submodule F D := (localSub 0 ⊔ localSub 1).comap D.subtype
  have hUsub_dim : Module.finrank F Usub = 2 * (r - h) := by
    have hmap : Usub.map D.subtype = localSub 0 ⊔ localSub 1 :=
      Submodule.map_comap_eq_of_le (by simpa using hsup_le)
    rw [← hsup_dim, ← hmap]
    exact (Submodule.equivMapOfInjective D.subtype (Submodule.injective_subtype D) Usub).finrank_eq
  rcases Submodule.exists_isCompl Usub with ⟨Wsub, hcompl⟩
  have hWsub_dim : Module.finrank F Wsub = h := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq Usub Wsub
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      hUsub_dim, hD_dim] at h
    omega
  let b0 : Module.Basis (Fin (r - h)) F (localSub 0) :=
    (Module.finBasis F (localSub 0)).reindex (finCongr (hlocal_dim 0))
  let b1 : Module.Basis (Fin (r - h)) F (localSub 1) :=
    (Module.finBasis F (localSub 1)).reindex (finCongr (hlocal_dim 1))
  let Wamb : Submodule F (Fin 2 × Fin r → F) := Wsub.map D.subtype
  have hWamb_dim : Module.finrank F Wamb = h := by
    rw [← hWsub_dim]
    exact (Submodule.equivMapOfInjective D.subtype (Submodule.injective_subtype D) Wsub).symm.finrank_eq
  let bW : Module.Basis (Fin h) F Wamb := (Module.finBasis F Wamb).reindex (finCongr hWamb_dim)
  let L : Fin 2 → Matrix (Fin (r - h)) (Fin r) F := fun i =>
    Matrix.of fun s c => if i = 0 then (b0 s).1 (0, c) else (b1 s).1 (1, c)
  let G : Fin 2 → Matrix (Fin h) (Fin r) F := fun i =>
    Matrix.of fun t c => (bW t).1 (i, c)
  refine ⟨L, G, ?_⟩
  let H := parityCheckMatrix L G
  -- Every vector in `D` is a linear combination of rows of `H`
  have hD_eq_rows : ∀ y ∈ D, ∃ u : (Fin 2 × Fin (r - h)) ⊕ Fin h → F, u ᵥ* H = y := by
    intro y hy
    have hmem_top : (⟨y, hy⟩ : D) ∈ Usub ⊔ Wsub := by rw [hcompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem_top with ⟨⟨u_vec, huD⟩, hu_mem, ⟨w_vec, hwD⟩, hw_mem, hy_eq⟩
    have hy_split : y = u_vec + w_vec := (congrArg Subtype.val hy_eq).symm
    rcases Submodule.mem_sup.mp (show u_vec ∈ localSub 0 ⊔ localSub 1 from hu_mem) with
      ⟨v0, hv0, v1, hv1, rfl⟩
    let c0 := b0.repr ⟨v0, hv0⟩
    let c1 := b1.repr ⟨v1, hv1⟩
    let cW := bW.repr ⟨w_vec, Submodule.mem_map_of_mem hw_mem⟩
    let u : (Fin 2 × Fin (r - h)) ⊕ Fin h → F := fun row =>
      match row with
      | Sum.inl (i, s) => if i = 0 then c0 s else c1 s
      | Sum.inr t => cW t
    refine ⟨u, ?_⟩
    rw [hy_split]
    ext ⟨j, c⟩
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fin.sum_univ_two, u, H, parityCheckMatrix, Matrix.of_apply, L, G, Pi.add_apply]
    have hv0_eq : v0 = ∑ s : Fin (r - h), c0 s • (b0 s).1 := by
      have h' : (∑ s : Fin (r - h), c0 s • b0 s).1 = v0 := congrArg Subtype.val (b0.sum_repr ⟨v0, hv0⟩)
      rw [← h']; simp [SetLike.val_smul]
    have hv1_eq : v1 = ∑ s : Fin (r - h), c1 s • (b1 s).1 := by
      have h' : (∑ s : Fin (r - h), c1 s • b1 s).1 = v1 := congrArg Subtype.val (b1.sum_repr ⟨v1, hv1⟩)
      rw [← h']; simp [SetLike.val_smul]
    have hw_eq : w_vec = ∑ t : Fin h, cW t • (bW t).1 := by
      have h' : (∑ t : Fin h, cW t • bW t).1 = w_vec :=
        congrArg Subtype.val (bW.sum_repr ⟨w_vec, Submodule.mem_map_of_mem hw_mem⟩)
      rw [← h']; simp [SetLike.val_smul]
    fin_cases j
    · have h0 : v0 (0, c) = ∑ s : Fin (r - h), c0 s * (b0 s).1 (0, c) := by
        conv_lhs => rw [hv0_eq]; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : v1 (0, c) = 0 := hv1.2 0 c (by decide)
      have hw : w_vec (0, c) = ∑ t : Fin h, cW t * (bW t).1 (0, c) := by
        conv_lhs => rw [hw_eq]; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp [h0, h1, hw]
    · have h0 : v0 (1, c) = 0 := hv0.2 1 c (by decide)
      have h1 : v1 (1, c) = ∑ s : Fin (r - h), c1 s * (b1 s).1 (1, c) := by
        conv_lhs => rw [hv1_eq]; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hw : w_vec (1, c) = ∑ t : Fin h, cW t * (bW t).1 (1, c) := by
        conv_lhs => rw [hw_eq]; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp [h0, h1, hw]
  -- `dualCode D = range Vᵀ.mulVecLin` via `dualCode (range Vᵀ.mulVecLin) = D` and `dualCode_dualCode`
  have hdual_eq_rowspan : dualCode D = LinearMap.range Vᵀ.mulVecLin := by
    have hdual_range : dualCode (LinearMap.range Vᵀ.mulVecLin) = D := by
      ext y
      simp only [dualCode, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
        Set.mem_setOf_eq, D, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      constructor
      · intro hy
        ext t
        have ht := hy (Vᵀ.mulVec (Pi.single t 1)) ⟨Pi.single t 1, rfl⟩
        have hvec : Vᵀ.mulVec (Pi.single t 1) = (Pi.single t 1) ᵥ* V := by
          ext p; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
        rw [hvec, ← Matrix.dotProduct_mulVec] at ht
        simpa [dotProduct, Pi.single_apply] using ht
      · rintro hy x ⟨u, rfl⟩
        rw [Matrix.mulVecLin_apply]
        have hvec : Vᵀ.mulVec u = u ᵥ* V := by
          ext p; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
        rw [hvec, ← Matrix.dotProduct_mulVec, hy, dotProduct_zero]
    rw [← hdual_range, dualCode_dualCode]
  -- Verify `IsMRLRC L G`!
  intro E hE x hx_supp hx_mul
  have hx_dual : x ∈ dualCode D := by
    intro y hyD
    rcases hD_eq_rows y hyD with ⟨u, rfl⟩
    rw [← Matrix.dotProduct_mulVec, hx_mul, dotProduct_zero]
  rw [hdual_eq_rowspan] at hx_dual
  rcases hx_dual with ⟨u, rfl⟩
  let E' : Finset (Fin 2 × Fin r) := Finset.univ \ E
  have hE'_card : E'.card = h := by
    have hcardE := card_of_isAdmissible hE
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, hcardE]
    omega
  have hu0 : u = 0 := by
    apply hV_mds E' hE'_card u
    intro p hp
    have hpNotE : p ∉ E := (Finset.mem_sdiff.mp hp).2
    have h0 := hx_supp p hpNotE
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
      Matrix.transpose_apply, mul_comm] using h0
  simp [hu0]

/-- **Theorem 3(c)** boundary `Θ(r)` characterization at `a = r - h` for fixed `h ≥ 2`. -/
theorem thm3c_g2_boundary_theta {h : ℕ} (hh : 2 ≤ h) :
    ∃ (c₁ c₂ : ℝ) (r₀ : ℕ), 0 < c₁ ∧ 0 < c₂ ∧ ∀ r : ℕ, r₀ ≤ r →
      c₁ * (r : ℝ) ≤ (qStar 2 r h (r - h) : ℝ) ∧
      (qStar 2 r h (r - h) : ℝ) ≤ c₂ * (r : ℝ) := by
  refine ⟨1, 4, h + 1, by norm_num, by norm_num, fun r hr => ?_⟩
  rcases exists_primePow_between (m := 2 * r) (by omega) with ⟨q₀, hpp, hq_ge, hq_lt⟩
  rcases hpp with ⟨p, k, hp_prime, hk_pos, rfl⟩
  haveI : Fact p.Prime := ⟨Nat.prime_iff.mpr hp_prime⟩
  let F := GaloisField p k
  letI : Fintype F := Fintype.ofFinite F
  have hFcard : Fintype.card F = p ^ k := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p k hk_pos.ne'
  rcases thm3c_g2_boundary_ub (F := F) (r := r) (h := h) (by omega) (by omega) (by rw [hFcard]; omega) with ⟨L, G, hMR⟩
  have hex : ExistsMRLRC (p ^ k) 2 r h (r - h) := ⟨F, inferInstance, inferInstance, hFcard, L, G, hMR⟩
  constructor
  · have hlb := le_qStar_of_forall ⟨p ^ k, hex⟩ (fun q hq => thm3c_g2_boundary_lb hh (by omega) hq)
    have h1 : r ≤ 2 * r - h + 1 := by omega
    have h2 : r ≤ qStar 2 r h (r - h) := h1.trans hlb
    have hR : (r : ℝ) ≤ (qStar 2 r h (r - h) : ℝ) := by exact_mod_cast h2
    linarith
  · have hub : qStar 2 r h (r - h) ≤ p ^ k := qStar_le_of_exists hex
    have hR : (qStar 2 r h (r - h) : ℝ) ≤ (4 * r : ℕ) := by exact_mod_cast (hub.trans (by omega))
    push_cast at hR
    exact hR

end Thm3Boundary

section Thm3Dichotomy

/-- General MDS linear lower bound for any `(gr, r, h, a)` MR-LRC with `g ≥ 2, a ≥ 1, h ≥ 1, r ≥ a + h + 1`:
`q ≥ r - (a + h) + 1`. -/
theorem mrlrc_linear_lb {q g r h a : ℕ} (hg : 2 ≤ g) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (hr : a + h + 1 ≤ r) (hex : ExistsMRLRC q g r h a) :
    r - (a + h) + 1 ≤ q := by
  rcases hex with ⟨F, hF, hFin, rfl, L, G, hMR⟩
  have hJoint := (prop1b_joint_mds hg ha hh (by omega) hMR).2 ⟨0, by omega⟩
  exact mds_field_size_lb (by omega : 2 ≤ a + h) hr _ hJoint

/-- **Theorem 3(d)** `h ∈ {1, 2}` linear line of the dichotomy:
For fixed `g ≥ 2`, `a ≥ 1`, and `h ∈ {1, 2}`, `q*(gr, r, h, a) = Θ_g(gr)` as `r → ∞`
(using `thm3d_h1_vandermonde_ub` for `h = 1`, `CITED` `GGY20_H2_UpperBound` for `h = 2`,
and `mrlrc_linear_lb` for the lower bound). -/
theorem thm3d_dichotomy_h_le_2_uniform (hH2 : GGY20_H2_UpperBound)
    {g : ℕ} (hg : 2 ≤ g) :
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ ∀ h a r : ℕ,
      1 ≤ h → h ≤ 2 → 1 ≤ a → 2 * (a + 2) ≤ r →
      c₁ * ((g * r : ℕ) : ℝ) ≤ (qStar g r h a : ℝ) ∧
      (qStar g r h a : ℝ) ≤ c₂ * ((g * r : ℕ) : ℝ) := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases hH2.exists_const with ⟨C₂, hC₂⟩
  refine ⟨1 / (2 * (g : ℝ)), (max C₂ 2 : ℕ), by positivity, by positivity, fun h a r hh1 hh2 ha hr => ?_⟩
  -- Existence witness & upper bound
  have hex_ub : ∃ q ≤ max C₂ 2 * g * r, ExistsMRLRC q g r h a := by
    have hh_cases : h = 1 ∨ h = 2 := by omega
    rcases hh_cases with rfl | rfl
    · rcases exists_primePow_between (m := r) (by omega) with ⟨q₀, hpp, hq_ge, hq_lt⟩
      rcases hpp with ⟨p, k, hp_prime, hk_pos, rfl⟩
      haveI : Fact p.Prime := ⟨Nat.prime_iff.mpr hp_prime⟩
      let F := GaloisField p k
      letI : Fintype F := Fintype.ofFinite F
      have hFcard : Fintype.card F = p ^ k := by
        rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p k hk_pos.ne'
      rcases thm3d_h1_vandermonde_ub (F := F) (g := g) (r := r) (a := a) (by rw [hFcard]; omega) (by omega) with ⟨L, G, hMR⟩
      refine ⟨p ^ k, ?_, F, inferInstance, inferInstance, hFcard, L, G, hMR⟩
      have h1 : 2 * r ≤ max C₂ 2 * g * r := by
        have hle1 : 2 ≤ max C₂ 2 * g := by
          have : 2 ≤ max C₂ 2 := le_max_right _ _
          nlinarith
        exact Nat.mul_le_mul_right r hle1
      omega
    · rcases hC₂ g r a hg ha (by omega) with ⟨q₀, hq_le, hex⟩
      refine ⟨q₀, hq_le.trans ?_, hex⟩
      exact Nat.mul_le_mul_right r (Nat.mul_le_mul_right g (le_max_left C₂ 2))
  rcases hex_ub with ⟨q₀, hq₀_le, hex₀⟩
  constructor
  · have hlb := le_qStar_of_forall ⟨q₀, hex₀⟩ (fun q hq => mrlrc_linear_lb hg ha hh1 (by omega) hq)
    have hhalf : r ≤ 2 * (r - (a + h) + 1) := by omega
    have hnat : r ≤ 2 * qStar g r h a := hhalf.trans (Nat.mul_le_mul_left 2 hlb)
    have hR : (r : ℝ) ≤ 2 * (qStar g r h a : ℝ) := by exact_mod_cast hnat
    push_cast
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith
  · have hub : qStar g r h a ≤ max C₂ 2 * g * r := (qStar_le_of_exists hex₀).trans hq₀_le
    have hR : (qStar g r h a : ℝ) ≤ ((max C₂ 2 * (g * r) : ℕ) : ℝ) := by
      exact_mod_cast (show qStar g r h a ≤ max C₂ 2 * (g * r) by rw [← mul_assoc]; exact hub)
    push_cast at hR ⊢
    exact hR

theorem thm3d_dichotomy_h_le_2 (hH2 : GGY20_H2_UpperBound)
    {g h a : ℕ} (hg : 2 ≤ g) (hh1 : 1 ≤ h) (hh2 : h ≤ 2) (ha : 1 ≤ a) :
    ∃ (c₁ c₂ : ℝ) (r₀ : ℕ), 0 < c₁ ∧ 0 < c₂ ∧ ∀ r : ℕ, r₀ ≤ r →
      c₁ * ((g * r : ℕ) : ℝ) ≤ (qStar g r h a : ℝ) ∧
      (qStar g r h a : ℝ) ≤ c₂ * ((g * r : ℕ) : ℝ) := by
  obtain ⟨c₁, c₂, h₁, h₂, hb⟩ := thm3d_dichotomy_h_le_2_uniform hH2 hg
  exact ⟨c₁, c₂, 2 * (a + 2), h₁, h₂, fun r => hb h a r hh1 hh2 ha⟩

/-- Explicit positive superlinearity excess exponent `ε(g, h, a)` for `h ≥ 3` in Theorem 3(d). -/
noncomputable def epsDichotomy (g h a : ℕ) : ℝ :=
  if g = 2 then
    if h ≤ a + 2 then ((h - 2 : ℕ) : ℝ) / ((h - 1 : ℕ) : ℝ)
    else (a : ℝ) / ((a + 2 : ℕ) : ℝ)
  else if g = 3 ∧ h = 4 then
    1 / 2
  else
    let ceilHG := (h + g - 1) / g
    (min (a : ℝ) ((h : ℝ) - 2 * (ceilHG : ℝ))) / (ceilHG : ℝ)

lemma epsDichotomy_pos {g h a : ℕ} (hg : 2 ≤ g) (hh : 3 ≤ h) (ha : 1 ≤ a) :
    0 < epsDichotomy g h a := by
  unfold epsDichotomy
  by_cases hg2 : g = 2
  · simp only [hg2, ↓reduceIte]
    split_ifs
    · exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    · exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  · simp only [hg2, ↓reduceIte]
    by_cases h34 : g = 3 ∧ h = 4
    · simp only [h34, and_self, ↓reduceIte]; norm_num
    · simp only [h34, ↓reduceIte]
      have hlt := (thm3d_ggy_exponent_classification hg hh).mpr (by tauto)
      have hnum : (0 : ℝ) < min (a : ℝ) ((h : ℝ) - 2 * (((h + g - 1) / g : ℕ) : ℝ)) := by
        refine lt_min (Nat.cast_pos.mpr (by omega)) ?_
        have hltR : (2 : ℝ) * (((h + g - 1) / g : ℕ) : ℝ) < (h : ℝ) := by exact_mod_cast hlt
        linarith
      have hden : (0 : ℝ) < (((h + g - 1) / g : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.div_pos (by omega) (by omega))
      exact div_pos hnum hden

/-- **Theorem 3(d)** complete linear-versus-superlinear dichotomy (Eq. (18)):
For every fixed `g ≥ 2, a ≥ 1, h ≥ 1` as `r → ∞` (`n = gr`):
- If `h ∈ {1, 2}`, `q*(gr, r, h, a) = Θ_g(n)` (using `GGY20_H2_UpperBound` for `h = 2`);
- If `h ≥ 3`, `q ≥ c * n^{1 + epsDichotomy g h a}` with explicit `epsDichotomy g h a > 0`
  (using `GGY20_Thm1_1` when `2⌈h/g⌉ < h`, and our Theorems 2 and 3(a) for `g = 2` and `(g, h) = (3, 4)`). -/
theorem thm3d_complete_dichotomy (hH2 : GGY20_H2_UpperBound) (hGGY : GGY20_Thm1_1)
    {g h a : ℕ} (hg : 2 ≤ g) (hh : 1 ≤ h) (ha : 1 ≤ a) :
    (h ≤ 2 → ∃ (c₁ c₂ : ℝ) (r₀ : ℕ), 0 < c₁ ∧ 0 < c₂ ∧ ∀ r : ℕ, r₀ ≤ r →
      c₁ * ((g * r : ℕ) : ℝ) ≤ (qStar g r h a : ℝ) ∧
      (qStar g r h a : ℝ) ≤ c₂ * ((g * r : ℕ) : ℝ)) ∧
    (3 ≤ h → 0 < epsDichotomy g h a ∧
      ∃ (c : ℝ) (r₀ : ℕ), 0 < c ∧ ∀ (q r : ℕ), r₀ ≤ r → ExistsMRLRC q g r h a →
        c * ((g * r : ℕ) : ℝ) ^ (1 + epsDichotomy g h a) ≤ (q : ℝ)) := by
  constructor
  · intro hh2
    exact thm3d_dichotomy_h_le_2 hH2 hg hh hh2 ha
  · intro hh3
    refine ⟨epsDichotomy_pos hg hh3 ha, ?_⟩
    -- First obtain `c_r * r^{1 + epsDichotomy g h a} ≤ q`, then divide by `g^{1 + eps}` to convert `r` to `n = gr`!
    have hr_bound : ∃ (c_r : ℝ) (r₀ : ℕ), 0 < c_r ∧ ∀ (q r : ℕ), r₀ ≤ r →
        ExistsMRLRC q g r h a → c_r * (r : ℝ) ^ (1 + epsDichotomy g h a) ≤ (q : ℝ) := by
      by_cases hg2 : g = 2
      · subst hg2
        by_cases hle : h ≤ a + 2
        · rcases thm2a_double_cs_asymp (h := h) hh3 with ⟨c₀, hc₀, hbound⟩
          have heps : epsDichotomy 2 h a = ((h - 2 : ℕ) : ℝ) / ((h - 1 : ℕ) : ℝ) := by
            simp [epsDichotomy, hle]
          rw [heps]
          set α : ℝ := 1 + ((h - 2 : ℕ) : ℝ) / ((h - 1 : ℕ) : ℝ)
          refine ⟨c₀ * (1 / 2 : ℝ) ^ α, 2 * (a + h), by positivity, fun q r hr hex => ?_⟩
          have hlb := hbound 2 r a q le_rfl ha (by omega) hex
          have hmin : min a (h - 2) = h - 2 := min_eq_right (by omega)
          rw [hmin] at hlb
          have h2pow : (1 : ℝ) ≤ ((2 : ℕ) : ℝ) ^ ((1 : ℝ) / (2 * ((h - 1 : ℕ) : ℝ))) :=
            Real.one_le_rpow (by norm_num) (by positivity)
          have hhalf : (1 / 2 : ℝ) * (r : ℝ) ≤ ((r - a : ℕ) : ℝ) := by
            have : (r : ℝ) ≤ 2 * ((r - a : ℕ) : ℝ) := by exact_mod_cast (show r ≤ 2 * (r - a) by omega)
            linarith
          have hrpow : ((1 / 2 : ℝ) * (r : ℝ)) ^ α ≤ ((r - a : ℕ) : ℝ) ^ α :=
            Real.rpow_le_rpow (by positivity) hhalf (by dsimp [α]; positivity)
          rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg r)] at hrpow
          calc c₀ * (1 / 2 : ℝ) ^ α * (r : ℝ) ^ α
              = c₀ * 1 * ((1 / 2 : ℝ) ^ α * (r : ℝ) ^ α) := by ring
            _ ≤ c₀ * ((2 : ℕ) : ℝ) ^ ((1 : ℝ) / (2 * ((h - 1 : ℕ) : ℝ))) * ((r - a : ℕ) : ℝ) ^ α :=
                mul_le_mul (mul_le_mul_of_nonneg_left h2pow hc₀.le) hrpow (by positivity) (by positivity)
            _ ≤ (q : ℝ) := hlb
        · rcases thm2b_quotient_opt_asymp ha (by omega : a + 3 ≤ h) with ⟨c₀, hc₀, hbound⟩
          have heps : epsDichotomy 2 h a = (a : ℝ) / ((a + 2 : ℕ) : ℝ) := by
            simp [epsDichotomy, hle]
          rw [heps]
          refine ⟨c₀, a + h, hc₀, fun q r hr hex => ?_⟩
          have hlb := hbound 2 r q le_rfl hr hex
          simp only [Nat.reduceSub, Nat.cast_one, Real.one_rpow, mul_one] at hlb
          have hexp : 2 - (2 : ℝ) / ((a + 2 : ℕ) : ℝ) = 1 + (a : ℝ) / ((a + 2 : ℕ) : ℝ) := by
            have ha2 : ((a + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            push_cast; field_simp [ha2]; ring
          rwa [hexp] at hlb
      · by_cases h34 : g = 3 ∧ h = 4
        · rcases h34 with ⟨rfl, rfl⟩
          have heps : epsDichotomy 3 4 a = 1 / 2 := by simp [epsDichotomy]
          rw [heps]
          rcases thm2a_double_cs_asymp (h := 3) le_rfl with ⟨c₀, hc₀, hbound⟩
          refine ⟨c₀ * (1 / 2 : ℝ) ^ ((3 : ℝ) / 2), 2 * (a + 4), by positivity, fun q r hr hex => ?_⟩
          have hdrop := thm3a_group_dropping (g := 3) (r := r) (h := 4) (a := a) (t := 1)
            (by omega) (by omega) ha (by omega) (by omega) (by omega) (by omega) hex
          have hlb := hbound 2 r a q le_rfl ha (by omega) hdrop
          have hmin : min a (3 - 2) = 1 := min_eq_right ha
          rw [hmin] at hlb
          have h2pow : (1 : ℝ) ≤ ((2 : ℕ) : ℝ) ^ ((1 : ℝ) / (2 * ((3 - 1 : ℕ) : ℝ))) :=
            Real.one_le_rpow (by norm_num) (by positivity)
          have hexp : (1 : ℝ) + ((1 : ℕ) : ℝ) / ((3 - 1 : ℕ) : ℝ) = 1 + 1 / 2 := by norm_num
          rw [hexp] at hlb
          have hhalf : (1 / 2 : ℝ) * (r : ℝ) ≤ ((r - a : ℕ) : ℝ) := by
            have : (r : ℝ) ≤ 2 * ((r - a : ℕ) : ℝ) := by exact_mod_cast (show r ≤ 2 * (r - a) by omega)
            linarith
          have hrpow : ((1 / 2 : ℝ) * (r : ℝ)) ^ ((3 : ℝ) / 2) ≤ ((r - a : ℕ) : ℝ) ^ ((3 : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hhalf (by norm_num)
          rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg r)] at hrpow
          have h32 : (1 : ℝ) + 1 / 2 = (3 : ℝ) / 2 := by norm_num
          rw [h32] at hlb ⊢
          calc c₀ * (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) * (r : ℝ) ^ ((3 : ℝ) / 2)
              = c₀ * 1 * ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2) * (r : ℝ) ^ ((3 : ℝ) / 2)) := by ring
            _ ≤ c₀ * ((2 : ℕ) : ℝ) ^ ((1 : ℝ) / (2 * ((3 - 1 : ℕ) : ℝ))) * ((r - a : ℕ) : ℝ) ^ ((3 : ℝ) / 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_left h2pow hc₀.le) hrpow (by positivity) (by positivity)
            _ ≤ (q : ℝ) := hlb
        · have hlt := (thm3d_ggy_exponent_classification hg hh3).mpr (by tauto)
          rcases hGGY.lower_bound g h a hg hh3 ha hlt with ⟨c₀, hc₀, hlb⟩
          have heps : epsDichotomy g h a =
              (min (a : ℝ) ((h : ℝ) - 2 * (((h + g - 1) / g : ℕ) : ℝ))) / (((h + g - 1) / g : ℕ) : ℝ) := by
            simp [epsDichotomy, hg2, h34]
          rw [heps]
          refine ⟨c₀, a + h, hc₀, fun q r hr hex => ?_⟩
          have h_lb := hlb q r hr hex
          have hcast : ((min a (h - 2 * ((h + g - 1) / g)) : ℕ) : ℝ) =
              min (a : ℝ) ((h : ℝ) - 2 * (((h + g - 1) / g : ℕ) : ℝ)) := by
            rw [Nat.cast_min, Nat.cast_sub (by omega : 2 * ((h + g - 1) / g) ≤ h)]
            push_cast; rfl
          simpa only [hcast] using h_lb
    rcases hr_bound with ⟨c_r, r₀, hc_r, hlb_r⟩
    have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨c_r / (g : ℝ) ^ (1 + epsDichotomy g h a), r₀, by positivity, fun q r hr hex => ?_⟩
    have h_lb := hlb_r q r hr hex
    push_cast
    rw [Real.mul_rpow hg_pos.le (Nat.cast_nonneg r)]
    have hpow_ne : (g : ℝ) ^ (1 + epsDichotomy g h a) ≠ 0 := (Real.rpow_pos_of_pos hg_pos _).ne'
    calc c_r / (g : ℝ) ^ (1 + epsDichotomy g h a) *
          ((g : ℝ) ^ (1 + epsDichotomy g h a) * (r : ℝ) ^ (1 + epsDichotomy g h a))
        = c_r * (r : ℝ) ^ (1 + epsDichotomy g h a) := by field_simp [hpow_ne]
      _ ≤ (q : ℝ) := h_lb

end Thm3Dichotomy

end InfoTheory.PaperProofs.MrLrcFieldSizeBounds

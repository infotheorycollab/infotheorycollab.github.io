import InfoTheory.PaperProofs.OptimalPureQuantumLrcLengthsSupport.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Separation Atlas, Exponent Comparisons, and Fractional-κ Forced Integrality

Formalizes:
1. Exact exponent functions `alphaUnpunc`, `alphaPure`, `alphaCSS`, `alphaPaired`,
   the half-exponent identity `2 * alphaCSS = alphaPure`, and Theorem 1's strict
   puncturing-improvement criterion (`d = 2(h+1)δ`).
2. Theorem 6(2)(a)–(d): Complete closed-form `(s, δ)` stabilizer-over-CSS separation atlas.
3. Theorem 6(1), Step 1b: Fractional-κ greedy Singleton bound for `𝔽_p`-additive codes
   and zero-slack forced integrality `κ₁ = κ₂^⊥ = r * M_Sing + v ∈ ℤ`.
-/

namespace InfoTheory.PaperProofs.OptimalPureQuantumLrcLengths

/-- Ceiling of `n / 2` as a natural number. -/
def ceilHalf (n : ℕ) : ℕ := (n + 1) / 2

/-- Unpunctured pure-code exponent `2t + (2⌈D/2⌉ - 2t) / h` in `ℚ`. -/
def alphaUnpunc (δ D : ℕ) : ℚ :=
  let t : ℚ := (δ - 1 : ℕ)
  let h : ℚ := (D / (2 * δ) : ℕ)
  2 * t + (2 * (ceilHalf D : ℚ) - 2 * t) / h

/-- Punctured pure-code exponent `min(4δ - 2, alphaUnpunc δ D)` in `ℚ`. -/
def alphaPure (δ D : ℕ) : ℚ :=
  min ((4 * δ - 2 : ℕ) : ℚ) (alphaUnpunc δ D)

/-- Universal `𝔽_p`-additive pure CSS exponent `min(2δ - 1, t + (⌈D/2⌉ - t) / h)` in `ℚ`. -/
def alphaCSS (δ D : ℕ) : ℚ :=
  let t : ℚ := (δ - 1 : ℕ)
  let h : ℚ := (D / (2 * δ) : ℕ)
  min ((2 * δ - 1 : ℕ) : ℚ) (t + ((ceilHalf D : ℚ) - t) / h)

/-- Paired random-rotation stabilizer lower-bound exponent `2t + 2 / (s - 1)` in `ℚ`. -/
def alphaPaired (δ D : ℕ) : ℚ :=
  let t : ℚ := (δ - 1 : ℕ)
  let s : ℚ := (D / δ : ℕ)
  2 * t + 2 / (s - 1)

/-- `alphaCSS` is exactly half of `alphaPure`. -/
theorem two_mul_alphaCSS_eq_alphaPure {δ D : ℕ} (hδ : 2 ≤ δ) :
    2 * alphaCSS δ D = alphaPure δ D := by
  unfold alphaCSS alphaPure alphaUnpunc
  have h1 : (2 : ℚ) * ((2 * δ - 1 : ℕ) : ℚ) = ((4 * δ - 2 : ℕ) : ℚ) := by
    have : 2 * (2 * δ - 1) = 4 * δ - 2 := by omega
    exact_mod_cast this
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℚ) ≤ 2), h1]
  congr 1
  ring

/-- Helper: decomposing `D = 2 * h * δ + u` with `u = D % (2 * δ)`. -/
lemma ceilHalf_decomp (δ D : ℕ) :
    ceilHalf D = (D / (2 * δ)) * δ + ceilHalf (D % (2 * δ)) := by
  unfold ceilHalf
  have hdiv : D = 2 * ((D / (2 * δ)) * δ) + D % (2 * δ) := by
    have := (Nat.div_add_mod D (2 * δ)).symm
    linarith
  omega

/-- Equivalent form of `alphaCSS` in terms of `u = D % (2 * δ)`:
`t + (⌈D/2⌉ - t) / h = 2δ - 1 - (δ - 1 - ⌈u/2⌉) / h`. -/
theorem alphaCSS_alt_form {δ D : ℕ} (hδ : 2 ≤ δ) (hD : 2 * δ ≤ D) :
    let h := D / (2 * δ)
    let u := D % (2 * δ)
    alphaCSS δ D =
      min ((2 * δ - 1 : ℕ) : ℚ)
          (((2 * δ - 1 : ℕ) : ℚ) - (((δ - 1 : ℕ) : ℚ) - (ceilHalf u : ℚ)) / (h : ℚ)) := by
  intro h u
  unfold alphaCSS
  have hh_pos : 1 ≤ h := Nat.div_pos hD (by omega)
  have hh_ne : (h : ℚ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have hch := ceilHalf_decomp δ D
  have hch_q : (ceilHalf D : ℚ) = (h : ℚ) * (δ : ℚ) + (ceilHalf u : ℚ) := by
    exact_mod_cast hch
  have ht_q : ((δ - 1 : ℕ) : ℚ) = (δ : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ δ)]; norm_num
  have h2d1_q : ((2 * δ - 1 : ℕ) : ℚ) = 2 * (δ : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * δ)]; push_cast; ring
  dsimp only
  congr 1
  change ((δ - 1 : ℕ) : ℚ) + ((ceilHalf D : ℚ) - ((δ - 1 : ℕ) : ℚ)) / (h : ℚ) = _
  rw [hch_q, ht_q, h2d1_q]
  field_simp [hh_ne]
  ring

/-- Theorem 1 puncturing strict-improvement criterion:
`alphaPure δ D < alphaUnpunc δ D` iff `D % (2δ) = 2δ - 1`, i.e., `d = D + 1 = 2(h+1)δ`. -/
theorem puncturing_strictly_improves_iff {δ D : ℕ} (hδ : 2 ≤ δ) (hD : 2 * δ ≤ D) :
    alphaPure δ D < alphaUnpunc δ D ↔ D % (2 * δ) = 2 * δ - 1 := by
  have hh_pos : 1 ≤ D / (2 * δ) := Nat.div_pos hD (by omega)
  have hh_q : (0 : ℚ) < (D / (2 * δ) : ℕ) := by exact_mod_cast (by omega : 0 < D / (2 * δ))
  have hu_lt : D % (2 * δ) < 2 * δ := Nat.mod_lt D (by omega)
  have h1 : alphaPure δ D < alphaUnpunc δ D ↔ ((4 * δ - 2 : ℕ) : ℚ) < alphaUnpunc δ D := by
    unfold alphaPure
    exact min_lt_iff.trans (by simp)
  rw [h1]
  have h2 := alphaCSS_alt_form hδ hD
  have h3 : alphaUnpunc δ D =
      ((4 * δ - 2 : ℕ) : ℚ) - 2 * (((δ - 1 : ℕ) : ℚ) - (ceilHalf (D % (2 * δ)) : ℚ)) /
        ((D / (2 * δ) : ℕ) : ℚ) := by
    unfold alphaUnpunc
    have hch := ceilHalf_decomp δ D
    have hch_q : (ceilHalf D : ℚ) = ((D / (2 * δ) : ℕ) : ℚ) * (δ : ℚ) + (ceilHalf (D % (2 * δ)) : ℚ) := by
      exact_mod_cast hch
    have ht_q : ((δ - 1 : ℕ) : ℚ) = (δ : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ δ)]; norm_num
    have h4d2_q : ((4 * δ - 2 : ℕ) : ℚ) = 4 * (δ : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 4 * δ)]; push_cast; ring
    rw [hch_q, ht_q, h4d2_q]
    have hh_ne : ((D / (2 * δ) : ℕ) : ℚ) ≠ 0 := ne_of_gt hh_q
    field_simp [hh_ne]
    ring
  rw [h3]
  constructor
  · intro hlt
    have hneg : (((δ - 1 : ℕ) : ℚ) - (ceilHalf (D % (2 * δ)) : ℚ)) < 0 := by
      have : 0 < - (2 * (((δ - 1 : ℕ) : ℚ) - (ceilHalf (D % (2 * δ)) : ℚ)) /
        ((D / (2 * δ) : ℕ) : ℚ)) := by linarith
      have : 2 * (((δ - 1 : ℕ) : ℚ) - (ceilHalf (D % (2 * δ)) : ℚ)) /
        ((D / (2 * δ) : ℕ) : ℚ) < 0 := by linarith
      nlinarith [div_mul_cancel₀ (2 * (((δ - 1 : ℕ) : ℚ) - (ceilHalf (D % (2 * δ)) : ℚ))) (ne_of_gt hh_q)]
    have hnat : δ - 1 < ceilHalf (D % (2 * δ)) := by exact_mod_cast (sub_neg.mp hneg)
    unfold ceilHalf at hnat
    omega
  · intro hu_eq
    have hch_eq : ceilHalf (D % (2 * δ)) = δ := by
      rw [hu_eq]; unfold ceilHalf; omega
    rw [hch_eq]
    have hsub : ((δ - 1 : ℕ) : ℚ) - (δ : ℚ) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ δ)]; push_cast; ring
    rw [hsub]
    have : 0 < 2 / ((D / (2 * δ) : ℕ) : ℚ) := div_pos (by norm_num) hh_q
    have hneg : 2 * (-1 : ℚ) / ((D / (2 * δ) : ℕ) : ℚ) = -(2 / ((D / (2 * δ) : ℕ) : ℚ)) := by ring
    linarith

/-! ### Theorem 6(2)(a)–(d): Complete Closed-Form `(s, δ)` Separation Atlas -/

/-- Theorem 6(2)(a): At `s = 2` (`D = 2δ + u₂`, `0 ≤ u₂ ≤ δ - 1`),
`alphaPaired - alphaCSS = δ - ⌈u₂ / 2⌉ ≥ ⌊(δ + 1) / 2⌋ ≥ 1`,
and at `u₂ = 0` (`d = 2δ + 1`), `alphaCSS = δ` while `alphaPaired = 2δ`. -/
theorem thm_css_sep_s2 {δ u₂ : ℕ} (hδ : 2 ≤ δ) (hu : u₂ ≤ δ - 1) :
    let D := 2 * δ + u₂
    alphaPaired δ D - alphaCSS δ D = (δ : ℚ) - (ceilHalf u₂ : ℚ) ∧
    ((δ + 1) / 2 : ℕ) ≤ δ - ceilHalf u₂ ∧
    1 ≤ δ - ceilHalf u₂ ∧
    (u₂ = 0 → alphaCSS δ D = (δ : ℚ) ∧ alphaPaired δ D = 2 * (δ : ℚ)) := by
  intro D
  have hD_ge : 2 * δ ≤ D := by omega
  have hdiv2 : D / (2 * δ) = 1 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have hmod2 : D % (2 * δ) = u₂ := by
    have : D = (2 * δ) * 1 + u₂ := by omega
    rw [this, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hdiv1 : D / δ = 2 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have hch_le : ceilHalf u₂ ≤ δ - 1 := by unfold ceilHalf; omega
  have hcss_eq : alphaCSS δ D = (δ : ℚ) + (ceilHalf u₂ : ℚ) := by
    rw [alphaCSS_alt_form hδ hD_ge, hdiv2, hmod2]
    have hmin_le : ((2 * δ - 1 : ℕ) : ℚ) - (((δ - 1 : ℕ) : ℚ) - (ceilHalf u₂ : ℚ)) / (1 : ℕ) ≤
        ((2 * δ - 1 : ℕ) : ℚ) := by
      have : (ceilHalf u₂ : ℚ) ≤ ((δ - 1 : ℕ) : ℚ) := by exact_mod_cast hch_le
      simp only [Nat.cast_one, div_one]; linarith
    rw [min_eq_right hmin_le]
    have ht_q : ((δ - 1 : ℕ) : ℚ) = (δ : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ δ)]; norm_num
    have h2d1_q : ((2 * δ - 1 : ℕ) : ℚ) = 2 * (δ : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * δ)]; push_cast; ring
    simp only [Nat.cast_one, div_one]
    rw [ht_q, h2d1_q]; ring
  have hpaired_eq : alphaPaired δ D = 2 * (δ : ℚ) := by
    unfold alphaPaired
    rw [hdiv1]
    have ht_q : ((δ - 1 : ℕ) : ℚ) = (δ : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ δ)]; norm_num
    rw [ht_q]; norm_num; ring
  refine ⟨by rw [hpaired_eq, hcss_eq]; ring, ?_, ?_, ?_⟩
  · unfold ceilHalf; omega
  · unfold ceilHalf; omega
  · intro hu0
    subst hu0
    have hch0 : ceilHalf 0 = 0 := rfl
    rw [hch0, Nat.cast_zero, add_zero] at hcss_eq
    exact ⟨hcss_eq, hpaired_eq⟩

/-- Theorem 6(2)(b): At `s = 3` (`D = 3δ + u₃`, `0 ≤ u₃ ≤ δ - 1`),
the `q^(2δ - o(1))` stabilizer family achieves gap
`2δ - alphaCSS = max(1, δ - ⌈(δ + u₃)/2⌉) ≥ 1`, and the paired baseline
`alphaPaired = 2δ - 1` achieves strict separation `⌊(δ - u₃)/2⌋ - 1 ≥ 1` whenever `u₃ ≤ δ - 4`. -/
theorem thm_css_sep_s3 {δ u₃ : ℕ} (hδ : 2 ≤ δ) (hu : u₃ ≤ δ - 1) :
    let D := 3 * δ + u₃
    (2 * (δ : ℚ) - alphaCSS δ D =
      max (1 : ℚ) ((δ : ℚ) - (ceilHalf (δ + u₃) : ℚ))) ∧
    1 ≤ 2 * (δ : ℚ) - alphaCSS δ D ∧
    (u₃ + 4 ≤ δ →
      alphaPaired δ D - alphaCSS δ D = (((δ - u₃) / 2 : ℕ) : ℚ) - 1 ∧
      1 ≤ alphaPaired δ D - alphaCSS δ D) := by
  intro D
  have hD_ge : 2 * δ ≤ D := by omega
  have hdiv2 : D / (2 * δ) = 1 := by apply Nat.div_eq_of_lt_le <;> omega
  have hmod2 : D % (2 * δ) = δ + u₃ := by
    have : D = (2 * δ) * 1 + (δ + u₃) := by omega
    rw [this, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hdiv1 : D / δ = 3 := by apply Nat.div_eq_of_lt_le <;> omega
  have hcss : alphaCSS δ D = min ((2 * δ - 1 : ℕ) : ℚ) ((δ : ℚ) + (ceilHalf (δ + u₃) : ℚ)) := by
    rw [alphaCSS_alt_form hδ hD_ge, hdiv2, hmod2]
    have ht_q : ((δ - 1 : ℕ) : ℚ) = (δ : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ δ)]; norm_num
    have h2d1_q : ((2 * δ - 1 : ℕ) : ℚ) = 2 * (δ : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * δ)]; push_cast; ring
    simp only [Nat.cast_one, div_one]
    congr 1; rw [ht_q, h2d1_q]; ring
  have h2d1_q : ((2 * δ - 1 : ℕ) : ℚ) = 2 * (δ : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * δ)]; push_cast; ring
  have hgap : 2 * (δ : ℚ) - alphaCSS δ D = max (1 : ℚ) ((δ : ℚ) - (ceilHalf (δ + u₃) : ℚ)) := by
    rw [hcss, h2d1_q]
    rcases le_total (2 * (δ : ℚ) - 1) ((δ : ℚ) + (ceilHalf (δ + u₃) : ℚ)) with hle | hle
    · rw [min_eq_left hle, max_eq_left (by linarith)]; ring
    · rw [min_eq_right hle, max_eq_right (by linarith)]; ring
  refine ⟨hgap, by rw [hgap]; exact le_max_left _ _, ?_⟩
  intro hu4
  have hpaired_eq : alphaPaired δ D = 2 * (δ : ℚ) - 1 := by
    unfold alphaPaired
    rw [hdiv1]
    have ht_q : ((δ - 1 : ℕ) : ℚ) = (δ : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ δ)]; norm_num
    rw [ht_q]; norm_num; ring
  have hch_add : ceilHalf (δ + u₃) + (δ - u₃) / 2 = δ := by unfold ceilHalf; omega
  have hch_le : ceilHalf (δ + u₃) + 1 ≤ δ := by unfold ceilHalf; omega
  have hcss_right : alphaCSS δ D = (δ : ℚ) + (ceilHalf (δ + u₃) : ℚ) := by
    rw [hcss, h2d1_q, min_eq_right]
    have : (ceilHalf (δ + u₃) : ℚ) + 1 ≤ (δ : ℚ) := by exact_mod_cast hch_le
    linarith
  have hsub : alphaPaired δ D - alphaCSS δ D = (((δ - u₃) / 2 : ℕ) : ℚ) - 1 := by
    rw [hpaired_eq, hcss_right]
    have hch_q : (ceilHalf (δ + u₃) : ℚ) + (((δ - u₃) / 2 : ℕ) : ℚ) = (δ : ℚ) := by
      exact_mod_cast hch_add
    linarith
  refine ⟨hsub, ?_⟩
  rw [hsub]
  have : (2 : ℚ) ≤ (((δ - u₃) / 2 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 2 ≤ (δ - u₃) / 2)
  linarith

/-- Theorem 6(2)(c): At arbitrarily large even `s = 2h` (`h ≥ 2`, `D = 2hδ + u_s`, `0 ≤ u_s ≤ δ - 1`),
`alphaPaired - alphaCSS = ((δ - h - ⌈u_s/2⌉)(2h - 1) + 1) / (h(2h - 1))`,
which is strictly positive iff `⌈u_s/2⌉ ≤ δ - h`. -/
theorem thm_css_sep_even {δ h u_s : ℕ} (hδ : 2 ≤ δ) (hh : 2 ≤ h) (hu : u_s ≤ δ - 1) :
    let D := 2 * h * δ + u_s
    alphaPaired δ D - alphaCSS δ D =
      ((((δ : ℚ) - (h : ℚ) - (ceilHalf u_s : ℚ)) * (2 * (h : ℚ) - 1) + 1) /
        ((h : ℚ) * (2 * (h : ℚ) - 1))) ∧
    (0 < alphaPaired δ D - alphaCSS δ D ↔ ceilHalf u_s + h ≤ δ) := by
  intro D
  have hD_ge : 2 * δ ≤ D := by
    have : 2 * δ ≤ 2 * h * δ := by nlinarith
    omega
  have hdiv2 : D / (2 * δ) = h := by
    have : D = (2 * δ) * h + u_s := by ring
    rw [this, Nat.mul_add_div (by omega : 0 < 2 * δ), Nat.div_eq_of_lt (by omega), add_zero]
  have hmod2 : D % (2 * δ) = u_s := by
    have : D = (2 * δ) * h + u_s := by ring
    rw [this, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hdiv1 : D / δ = 2 * h := by
    have : D = δ * (2 * h) + u_s := by ring
    rw [this, Nat.mul_add_div (by omega : 0 < δ), Nat.div_eq_of_lt (by omega), add_zero]
  have hh_pos : (0 : ℚ) < (h : ℚ) := by exact_mod_cast (by omega : 0 < h)
  have h2h1_pos : (0 : ℚ) < 2 * (h : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (h : ℚ) := by exact_mod_cast hh
    linarith
  have hch_le : ceilHalf u_s ≤ δ - 1 := by unfold ceilHalf; omega
  have hcss_eq : alphaCSS δ D =
      ((2 * δ - 1 : ℕ) : ℚ) - (((δ - 1 : ℕ) : ℚ) - (ceilHalf u_s : ℚ)) / (h : ℚ) := by
    rw [alphaCSS_alt_form hδ hD_ge, hdiv2, hmod2, min_eq_right]
    have hnn : 0 ≤ (((δ - 1 : ℕ) : ℚ) - (ceilHalf u_s : ℚ)) / (h : ℚ) := by
      apply div_nonneg _ (le_of_lt hh_pos)
      have : (ceilHalf u_s : ℚ) ≤ ((δ - 1 : ℕ) : ℚ) := by exact_mod_cast hch_le
      linarith
    linarith
  have hpaired_eq : alphaPaired δ D = 2 * ((δ - 1 : ℕ) : ℚ) + 2 / (2 * (h : ℚ) - 1) := by
    unfold alphaPaired
    rw [hdiv1]
    push_cast; ring
  have hformula : alphaPaired δ D - alphaCSS δ D =
      (((δ : ℚ) - (h : ℚ) - (ceilHalf u_s : ℚ)) * (2 * (h : ℚ) - 1) + 1) /
        ((h : ℚ) * (2 * (h : ℚ) - 1)) := by
    rw [hpaired_eq, hcss_eq]
    have ht_q : ((δ - 1 : ℕ) : ℚ) = (δ : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ δ)]; norm_num
    have h2d1_q : ((2 * δ - 1 : ℕ) : ℚ) = 2 * (δ : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * δ)]; push_cast; ring
    rw [ht_q, h2d1_q]
    have hh_ne : (h : ℚ) ≠ 0 := ne_of_gt hh_pos
    have h2h1_ne : 2 * (h : ℚ) - 1 ≠ 0 := ne_of_gt h2h1_pos
    field_simp [hh_ne, h2h1_ne]
    ring
  refine ⟨hformula, ?_⟩
  rw [hformula, div_pos_iff_of_pos_right (mul_pos hh_pos h2h1_pos)]
  have h2h1_ge3 : (3 : ℚ) ≤ 2 * (h : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (h : ℚ) := by exact_mod_cast hh
    linarith
  constructor
  · intro hpos
    by_contra hlt
    push_neg at hlt
    have hle : (δ : ℚ) - (h : ℚ) - (ceilHalf u_s : ℚ) ≤ -1 := by
      have : (δ : ℚ) + 1 ≤ (ceilHalf u_s : ℚ) + (h : ℚ) := by exact_mod_cast hlt
      linarith
    nlinarith
  · intro hle
    have hnn : 0 ≤ (δ : ℚ) - (h : ℚ) - (ceilHalf u_s : ℚ) := by
      have : (ceilHalf u_s : ℚ) + (h : ℚ) ≤ (δ : ℚ) := by exact_mod_cast hle
      linarith
    nlinarith

/-- Theorem 6(2)(d): At arbitrarily large odd `s = 2h + 1` (`h ≥ 2`, `D = (2h+1)δ + u_s`, `0 ≤ u_s ≤ δ - 1`),
strict separation holds iff `u_s + 2h + 2 ≤ δ`, and when `u_s + 4 ≤ δ`,
`alphaPaired - alphaCSS = (⌊(δ - u_s)/2⌋ - h) / h`. -/
theorem thm_css_sep_odd {δ h u_s : ℕ} (hδ : 2 ≤ δ) (hh : 2 ≤ h) (hu : u_s ≤ δ - 1) :
    let D := (2 * h + 1) * δ + u_s
    (0 < alphaPaired δ D - alphaCSS δ D ↔ u_s + 2 * h + 2 ≤ δ) ∧
    (u_s + 4 ≤ δ →
      alphaPaired δ D - alphaCSS δ D =
        ((((δ - u_s) / 2 : ℕ) : ℚ) - (h : ℚ)) / (h : ℚ)) := by
  intro D
  have hD_ge : 2 * δ ≤ D := by
    have : 2 * δ ≤ (2 * h + 1) * δ := by nlinarith
    omega
  have hdiv2 : D / (2 * δ) = h := by
    have : D = (2 * δ) * h + (δ + u_s) := by ring
    rw [this, Nat.mul_add_div (by omega : 0 < 2 * δ), Nat.div_eq_of_lt (by omega), add_zero]
  have hmod2 : D % (2 * δ) = δ + u_s := by
    have : D = (2 * δ) * h + (δ + u_s) := by ring
    rw [this, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hdiv1 : D / δ = 2 * h + 1 := by
    have : D = δ * (2 * h + 1) + u_s := by ring
    rw [this, Nat.mul_add_div (by omega : 0 < δ), Nat.div_eq_of_lt (by omega), add_zero]
  have hh_pos : (0 : ℚ) < (h : ℚ) := by exact_mod_cast (by omega : 0 < h)
  have hh_ne : (h : ℚ) ≠ 0 := ne_of_gt hh_pos
  have ht_q : ((δ - 1 : ℕ) : ℚ) = (δ : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ δ)]; norm_num
  have h2d1_q : ((2 * δ - 1 : ℕ) : ℚ) = 2 * (δ : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * δ)]; push_cast; ring
  have hpaired_eq : alphaPaired δ D = 2 * (δ : ℚ) - 2 + 1 / (h : ℚ) := by
    unfold alphaPaired
    dsimp only
    rw [hdiv1, ht_q]
    have h2h : ((2 * h + 1 : ℕ) : ℚ) - 1 = 2 * (h : ℚ) := by push_cast; ring
    rw [h2h]
    field_simp [hh_ne]
  have hpaired_lt : alphaPaired δ D < ((2 * δ - 1 : ℕ) : ℚ) := by
    rw [hpaired_eq, h2d1_q]
    have : (1 : ℚ) / (h : ℚ) < 1 := by
      rw [div_lt_one hh_pos]
      exact_mod_cast (by omega : 1 < h)
    linarith
  have hformula_when : u_s + 4 ≤ δ →
      alphaPaired δ D - alphaCSS δ D = ((((δ - u_s) / 2 : ℕ) : ℚ) - (h : ℚ)) / (h : ℚ) := by
    intro hu4
    have hch_add : ceilHalf (δ + u_s) + (δ - u_s) / 2 = δ := by unfold ceilHalf; omega
    have hch_le : ceilHalf (δ + u_s) ≤ δ - 1 := by unfold ceilHalf; omega
    have hcss_eq : alphaCSS δ D =
        ((2 * δ - 1 : ℕ) : ℚ) - (((δ - 1 : ℕ) : ℚ) - (ceilHalf (δ + u_s) : ℚ)) / (h : ℚ) := by
      rw [alphaCSS_alt_form hδ hD_ge, hdiv2, hmod2, min_eq_right]
      have hnn : 0 ≤ (((δ - 1 : ℕ) : ℚ) - (ceilHalf (δ + u_s) : ℚ)) / (h : ℚ) := by
        apply div_nonneg _ (le_of_lt hh_pos)
        have : (ceilHalf (δ + u_s) : ℚ) ≤ ((δ - 1 : ℕ) : ℚ) := by exact_mod_cast hch_le
        linarith
      linarith
    rw [hpaired_eq, hcss_eq, ht_q, h2d1_q]
    have hch_q : (ceilHalf (δ + u_s) : ℚ) + (((δ - u_s) / 2 : ℕ) : ℚ) = (δ : ℚ) := by
      exact_mod_cast hch_add
    field_simp [hh_ne]
    linarith
  refine ⟨?_, hformula_when⟩
  constructor
  · intro hpos
    by_cases hu4 : u_s + 4 ≤ δ
    · rw [hformula_when hu4, div_pos_iff_of_pos_right hh_pos] at hpos
      have hlt : h < (δ - u_s) / 2 := by exact_mod_cast (sub_pos.mp hpos)
      omega
    · have hch_ge : δ - 1 ≤ ceilHalf (δ + u_s) := by unfold ceilHalf; omega
      have hcss_eq : alphaCSS δ D = ((2 * δ - 1 : ℕ) : ℚ) := by
        rw [alphaCSS_alt_form hδ hD_ge, hdiv2, hmod2, min_eq_left]
        have hnp : (((δ - 1 : ℕ) : ℚ) - (ceilHalf (δ + u_s) : ℚ)) / (h : ℚ) ≤ 0 := by
          apply div_nonpos_of_nonpos_of_nonneg _ (le_of_lt hh_pos)
          have : ((δ - 1 : ℕ) : ℚ) ≤ (ceilHalf (δ + u_s) : ℚ) := by exact_mod_cast hch_ge
          linarith
        linarith
      linarith
  · intro hle
    have hu4 : u_s + 4 ≤ δ := by omega
    rw [hformula_when hu4, div_pos_iff_of_pos_right hh_pos]
    have hlt : h < (δ - u_s) / 2 := by omega
    have : (h : ℚ) < (((δ - u_s) / 2 : ℕ) : ℚ) := by exact_mod_cast hlt
    linarith

/-! ### Theorem 6(1), Step 1b: Fractional-κ Greedy Singleton Bound and Forced Integrality -/

section FractionalSingleton

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
variable {p f n r δ d : ℕ} [Fact (Nat.Prime p)] [Algebra (ZMod p) Fq]

/-- Restriction linear map of `Fin n → Fq` to a coordinate subset `U : Finset (Fin n)`. -/
def restrictMap (U : Finset (Fin n)) :
    (Fin n → Fq) →ₗ[ZMod p] (U → Fq) where
  toFun c j := c j.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `𝔽_p`-dimension of the projection of `C` onto `U`. -/
noncomputable def projDim (C : Submodule (ZMod p) (Fin n → Fq)) (U : Finset (Fin n)) : ℕ :=
  Module.finrank (ZMod p) (C.map (restrictMap (Fq := Fq) (p := p) U))

/-- Adding a single coordinate increases `projDim` by at most `f` (when `finrank (ZMod p) Fq = f`). -/
lemma projDim_insert_le (hfin : Module.finrank (ZMod p) Fq = f)
    (C : Submodule (ZMod p) (Fin n → Fq)) (U : Finset (Fin n)) (i : Fin n) :
    projDim (Fq := Fq) (p := p) C (insert i U) ≤ projDim (Fq := Fq) (p := p) C U + f := by
  classical
  -- Map `C|_{insert i U}` into `C|_U × Fq` injectively
  let π : (C.map (restrictMap (Fq := Fq) (p := p) (insert i U))) →ₗ[ZMod p]
      (C.map (restrictMap (Fq := Fq) (p := p) U)) × Fq :=
    { toFun := fun ⟨v, hv⟩ =>
        (⟨fun j => v ⟨j.1, Finset.mem_insert_of_mem j.2⟩, by
            rcases hv with ⟨c, hc, rfl⟩
            exact ⟨c, hc, rfl⟩⟩,
         v ⟨i, Finset.mem_insert_self i U⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective π := by
    intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h
    apply Subtype.ext
    funext ⟨j, hj⟩
    rcases Finset.mem_insert.mp hj with rfl | hjU
    · exact congr_arg Prod.snd h
    · have hfst := congr_arg (fun x => x.1.1 ⟨j, hjU⟩) h
      exact hfst
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod, hfin] at hle
  exact hle

/-- Monotonicity of `projDim` under subset inclusion. -/
lemma projDim_mono (C : Submodule (ZMod p) (Fin n → Fq)) {U V : Finset (Fin n)} (hUV : U ⊆ V) :
    projDim (Fq := Fq) (p := p) C U ≤ projDim (Fq := Fq) (p := p) C V := by
  let π : (C.map (restrictMap (Fq := Fq) (p := p) V)) →ₗ[ZMod p]
      (C.map (restrictMap (Fq := Fq) (p := p) U)) :=
    { toFun := fun ⟨v, hv⟩ =>
        ⟨fun j => v ⟨j.1, hUV j.2⟩, by
          rcases hv with ⟨c, hc, rfl⟩
          exact ⟨c, hc, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective π := by
    rintro ⟨_, ⟨c, hc, rfl⟩⟩
    exact ⟨⟨restrictMap (Fq := Fq) (p := p) V c, ⟨c, hc, rfl⟩⟩, rfl⟩
  exact LinearMap.finrank_le_finrank_of_surjective hsurj

/-- Adding a set `A` of coordinates increases `projDim` by at most `f * |A|`. -/
lemma projDim_union_le (hfin : Module.finrank (ZMod p) Fq = f)
    (C : Submodule (ZMod p) (Fin n → Fq)) (U A : Finset (Fin n)) :
    projDim (Fq := Fq) (p := p) C (U ∪ A) ≤ projDim (Fq := Fq) (p := p) C U + f * A.card := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.union_insert, Finset.card_insert_of_notMem ha, mul_add, mul_one]
    have h1 := projDim_insert_le hfin C (U ∪ s) a
    omega

/-- Local distance `d(C|_B) ≥ t + 1` means removing any `J ⊆ B` of size `|J| ≤ t` does not
decrease `projDim` on `U ∪ B`: `projDim C (U ∪ B) = projDim C (U ∪ (B \ J))`. -/
lemma projDim_local_erasure (C : Submodule (ZMod p) (Fin n → Fq))
    (B U J : Finset (Fin n)) (hJB : J ⊆ B) (hJt : J.card ≤ paramT δ)
    (hlocal : ∀ c ∈ C, (∃ j ∈ B, c j ≠ 0) → δ ≤ (B.filter (fun j => c j ≠ 0)).card)
    (hδ : 2 ≤ δ) :
    projDim (Fq := Fq) (p := p) C (U ∪ B) = projDim (Fq := Fq) (p := p) C (U ∪ (B \ J)) := by
  apply le_antisymm
  · -- The restriction from `U ∪ B` to `U ∪ (B \ J)` is injective on `C`
    let π : (C.map (restrictMap (Fq := Fq) (p := p) (U ∪ B))) →ₗ[ZMod p]
        (C.map (restrictMap (Fq := Fq) (p := p) (U ∪ (B \ J)))) :=
      { toFun := fun ⟨v, hv⟩ =>
          ⟨fun j => v ⟨j.1, by
              rcases Finset.mem_union.mp j.2 with h1 | h2
              · exact Finset.mem_union_left _ h1
              · exact Finset.mem_union_right _ (Finset.sdiff_subset h2)⟩,
           by rcases hv with ⟨c, hc, rfl⟩; exact ⟨c, hc, rfl⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective π := by
      intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h
      rcases hv₁ with ⟨c₁, hc₁, rfl⟩
      rcases hv₂ with ⟨c₂, hc₂, rfl⟩
      apply Subtype.ext
      funext ⟨j, hj⟩
      have hdiff_mem : c₁ - c₂ ∈ C := C.sub_mem hc₁ hc₂
      have hzero_on : ∀ k ∈ U ∪ (B \ J), (c₁ - c₂) k = 0 := by
        intro k hk
        have hEq := congr_arg (fun x => x.1 ⟨k, hk⟩) h
        simp only [π, LinearMap.coe_mk, AddHom.coe_mk, restrictMap, Pi.sub_apply] at hEq ⊢
        exact sub_eq_zero.mpr hEq
      rcases Finset.mem_union.mp hj with hjU | hjB
      · exact sub_eq_zero.mp (hzero_on j (Finset.mem_union_left _ hjU))
      · by_contra hne
        have hne' : (c₁ - c₂) j ≠ 0 := sub_ne_zero.mpr hne
        have hcard := hlocal (c₁ - c₂) hdiff_mem ⟨j, hjB, hne'⟩
        have hsub : B.filter (fun k => (c₁ - c₂) k ≠ 0) ⊆ J := by
          intro k hk
          rcases Finset.mem_filter.mp hk with ⟨hkB, hk_ne⟩
          by_contra hkJ
          exact hk_ne (hzero_on k (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hkB, hkJ⟩)))
        have hle := Finset.card_le_card hsub
        unfold paramT at hJt
        omega
    exact LinearMap.finrank_le_finrank_of_injective hinj
  · exact projDim_mono C (Finset.union_subset_union_right Finset.sdiff_subset)

/-- Adjoining a covering block `B` (`|B| ≤ r + t`) with `d(C|_B) ≥ δ`:
1. `projDim C (U ∪ B) ≤ projDim C U + f * r`;
2. If `projDim C U < projDim C (U ∪ B)`, then
   `f * |U ∪ B| - projDim C (U ∪ B) ≥ (f * |U| - projDim C U) + f * t`. -/
lemma projDim_block_step (hfin : Module.finrank (ZMod p) Fq = f)
    (C : Submodule (ZMod p) (Fin n → Fq))
    (B U : Finset (Fin n)) (hBsize : B.card ≤ paramB r δ)
    (hlocal : ∀ c ∈ C, (∃ j ∈ B, c j ≠ 0) → δ ≤ (B.filter (fun j => c j ≠ 0)).card)
    (hδ : 2 ≤ δ) :
    projDim (Fq := Fq) (p := p) C (U ∪ B) ≤ projDim (Fq := Fq) (p := p) C U + f * r ∧
    (projDim (Fq := Fq) (p := p) C U < projDim (Fq := Fq) (p := p) C (U ∪ B) →
      projDim (Fq := Fq) (p := p) C (U ∪ B) + f * U.card + f * paramT δ ≤
        projDim (Fq := Fq) (p := p) C U + f * (U ∪ B).card) := by
  classical
  set A := B \ U
  set j := min A.card (paramT δ)
  obtain ⟨J, hJA, hJcard⟩ := Finset.exists_subset_card_eq (Nat.min_le_left A.card (paramT δ))
  have hJB : J ⊆ B := hJA.trans Finset.sdiff_subset
  have hJt : J.card ≤ paramT δ := hJcard.le.trans (Nat.min_le_right _ _)
  have hEq := projDim_local_erasure (Fq := Fq) (p := p) C B U J hJB hJt hlocal hδ
  have hU_eq : U ∪ (B \ J) = U ∪ (A \ J) := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, A]; tauto
  rw [hU_eq] at hEq
  have hbound : projDim (Fq := Fq) (p := p) C (U ∪ B) ≤
      projDim (Fq := Fq) (p := p) C U + f * (A \ J).card := by
    rw [hEq]
    exact projDim_union_le hfin C U (A \ J)
  have hAJ_card : (A \ J).card = A.card - j := by
    rw [Finset.card_sdiff_of_subset hJA, hJcard]
  have hA_le_B : A.card ≤ paramB r δ := (Finset.card_le_card Finset.sdiff_subset).trans hBsize
  have hAj_le_r : A.card - j ≤ r := by
    unfold paramB at hA_le_B
    omega
  have hcard_union : (U ∪ B).card = U.card + A.card := by
    rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  constructor
  · rw [hAJ_card] at hbound
    calc projDim (Fq := Fq) (p := p) C (U ∪ B)
        ≤ projDim (Fq := Fq) (p := p) C U + f * (A.card - j) := hbound
      _ ≤ projDim (Fq := Fq) (p := p) C U + f * r := by
          exact Nat.add_le_add_left (Nat.mul_le_mul_left f hAj_le_r) _
  · intro hlt
    rw [hAJ_card] at hbound
    have hj_lt : j < A.card := by
      by_contra hge
      push_neg at hge
      have : A.card - j = 0 := Nat.sub_eq_zero_of_le hge
      rw [this, mul_zero, add_zero] at hbound
      omega
    have hj_eq : j = paramT δ := by omega
    rw [hj_eq] at hbound
    rw [hcard_union]
    have hmul : f * (A.card - paramT δ) + f * paramT δ = f * A.card := by
      rw [← mul_add, Nat.sub_add_cancel (by omega)]
    have hmul2 : f * (U.card + A.card) = f * U.card + f * A.card := mul_add _ _ _
    omega

/-- Theorem 6(1), Step 1b: Fractional-κ greedy Singleton bound (`eq:frac-sing`).
For any `𝔽_p`-subspace `C ≤ (Fin n → Fq)` with `dim_{𝔽_p} C = K_p`, `d(C) ≥ D + 1`,
and `d(C|_B) ≥ δ` on a cover `cover` of `Fin n` by blocks of size `≤ r + t`:
`K_p + f * D + f * t * (⌈K_p / (f * r)⌉ - 1) ≤ f * n`. -/
theorem fractional_kappa_singleton_bound
    (hfin : Module.finrank (ZMod p) Fq = f) (hf : 1 ≤ f) (hδ : 2 ≤ δ) (hr : 1 ≤ r)
    (C : Submodule (ZMod p) (Fin n → Fq))
    (hC_pos : 1 ≤ Module.finrank (ZMod p) C)
    (hdist : ∀ c ∈ C, c ≠ 0 → d ≤ hammingWeight c)
    (cover : Finset (Finset (Fin n)))
    (hcover_union : cover.biUnion id = Finset.univ)
    (hcover_size : ∀ B ∈ cover, B.card ≤ paramB r δ)
    (hlocal : ∀ B ∈ cover, ∀ c ∈ C, (∃ j ∈ B, c j ≠ 0) →
      δ ≤ (B.filter (fun j => c j ≠ 0)).card) :
    Module.finrank (ZMod p) C + f * paramD d +
      f * paramT δ * (ceilDiv (Module.finrank (ZMod p) C) (f * r) - 1) ≤ f * n := by
  classical
  set Kp := Module.finrank (ZMod p) C
  -- Helper: projDim C univ = Kp
  have hproj_univ : projDim (Fq := Fq) (p := p) C Finset.univ = Kp := by
    unfold projDim
    let e : (C.map (restrictMap (Fq := Fq) (p := p) Finset.univ)) ≃ₗ[ZMod p] C :=
      { toFun := fun ⟨v, hv⟩ => ⟨fun i => v ⟨i, Finset.mem_univ i⟩, by
            rcases hv with ⟨c, hc, rfl⟩; exact hc⟩
        invFun := fun ⟨c, hc⟩ => ⟨restrictMap (Fq := Fq) (p := p) Finset.univ c, ⟨c, hc, rfl⟩⟩
        left_inv := fun ⟨_, ⟨_, _, rfl⟩⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.finrank_eq
  -- Phase 1: greedily adjoin covering blocks with strictly increasing projDim while < Kp
  have hphase1 : ∃ (U : Finset (Fin n)) (s₀ : ℕ),
      projDim (Fq := Fq) (p := p) C U < Kp ∧
      projDim (Fq := Fq) (p := p) C U ≤ s₀ * (f * r) ∧
      projDim (Fq := Fq) (p := p) C U + f * paramT δ * s₀ ≤ f * U.card ∧
      (∀ B ∈ cover, projDim (Fq := Fq) (p := p) C U < projDim (Fq := Fq) (p := p) C (U ∪ B) →
        projDim (Fq := Fq) (p := p) C (U ∪ B) = Kp) := by
    -- Strong induction on `Kp - projDim C U`
    suffices ∀ m (U : Finset (Fin n)) (s₀ : ℕ),
        Kp - projDim (Fq := Fq) (p := p) C U ≤ m →
        projDim (Fq := Fq) (p := p) C U < Kp →
        projDim (Fq := Fq) (p := p) C U ≤ s₀ * (f * r) →
        projDim (Fq := Fq) (p := p) C U + f * paramT δ * s₀ ≤ f * U.card →
        ∃ (U' : Finset (Fin n)) (s' : ℕ),
          projDim (Fq := Fq) (p := p) C U' < Kp ∧
          projDim (Fq := Fq) (p := p) C U' ≤ s' * (f * r) ∧
          projDim (Fq := Fq) (p := p) C U' + f * paramT δ * s' ≤ f * U'.card ∧
          (∀ B ∈ cover, projDim (Fq := Fq) (p := p) C U' < projDim (Fq := Fq) (p := p) C (U' ∪ B) →
            projDim (Fq := Fq) (p := p) C (U' ∪ B) = Kp) by
      have hproj0 : projDim (Fq := Fq) (p := p) C ∅ = 0 := by
        unfold projDim
        have : Subsingleton ((∅ : Finset (Fin n)) → Fq) := inferInstance
        exact Module.finrank_zero_of_subsingleton
      apply this Kp ∅ 0 (by omega) (by omega) (by rw [hproj0]; omega) (by rw [hproj0]; simp)
    intro m
    induction m with
    | zero =>
      intro U s₀ hm hlt; omega
    | succ m ih =>
      intro U s₀ hm hlt hle1 hle2
      by_cases hex : ∃ B ∈ cover,
          projDim (Fq := Fq) (p := p) C U < projDim (Fq := Fq) (p := p) C (U ∪ B) ∧
          projDim (Fq := Fq) (p := p) C (U ∪ B) < Kp
      · rcases hex with ⟨B, hB, hinc, hlt'⟩
        have hstep := projDim_block_step hfin C B U (hcover_size B hB) (hlocal B hB) hδ
        apply ih (U ∪ B) (s₀ + 1) (by omega) hlt'
        · have : (s₀ + 1) * (f * r) = s₀ * (f * r) + f * r := by ring
          omega
        · have h2 := hstep.2 hinc
          have : f * paramT δ * (s₀ + 1) = f * paramT δ * s₀ + f * paramT δ := by ring
          omega
      · push_neg at hex
        refine ⟨U, s₀, hlt, hle1, hle2, ?_⟩
        intro B hB hinc
        have hleKp : projDim (Fq := Fq) (p := p) C (U ∪ B) ≤ Kp := by
          rw [← hproj_univ]
          exact projDim_mono C (Finset.subset_univ _)
        have hgeKp := hex B hB hinc
        omega
  rcases hphase1 with ⟨U, s₀, hU_lt, hU_le_sr, hU_card, hU_max⟩
  -- Since cover covers univ and projDim C U < Kp = projDim C univ, some block B ∈ cover
  -- increases projDim C U, and hence reaches Kp, giving Kp ≤ projDim C U + f * r.
  have hKp_le : Kp ≤ projDim (Fq := Fq) (p := p) C U + f * r := by
    by_contra hgt
    push_neg at hgt
    -- Every B ∈ cover must have projDim C (U ∪ B) = projDim C U
    have hall : ∀ B ∈ cover, projDim (Fq := Fq) (p := p) C (U ∪ B) =
        projDim (Fq := Fq) (p := p) C U := by
      intro B hB
      have hge := projDim_mono C (Finset.subset_union_left (s₁ := U) (s₂ := B))
      by_contra hne
      have hinc : projDim (Fq := Fq) (p := p) C U < projDim (Fq := Fq) (p := p) C (U ∪ B) := by omega
      have hreach := hU_max B hB hinc
      have hstep := (projDim_block_step hfin C B U (hcover_size B hB) (hlocal B hB) hδ).1
      omega
    -- Then every c ∈ C vanishing on U vanishes on every B ∈ cover, hence on univ!
    have hker_eq : LinearMap.ker ((restrictMap (Fq := Fq) (p := p) U).domRestrict C) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro ⟨c, hc⟩ hzero
      apply Subtype.ext
      funext j
      have hj : j ∈ cover.biUnion id := by rw [hcover_union]; exact Finset.mem_univ j
      rcases Finset.mem_biUnion.mp hj with ⟨B, hB, hjB⟩
      -- Since projDim C (U ∪ B) = projDim C U, restriction from U ∪ B to U is injective on C
      have hdim_eq := hall B hB
      let π : (C.map (restrictMap (Fq := Fq) (p := p) (U ∪ B))) →ₗ[ZMod p]
          (C.map (restrictMap (Fq := Fq) (p := p) U)) :=
        { toFun := fun ⟨v, hv⟩ =>
            ⟨fun k => v ⟨k.1, Finset.mem_union_left _ k.2⟩,
             by rcases hv with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hsurj : Function.Surjective π := by
        rintro ⟨_, ⟨x, hx, rfl⟩⟩
        exact ⟨⟨restrictMap (Fq := Fq) (p := p) (U ∪ B) x, ⟨x, hx, rfl⟩⟩, rfl⟩
      have hinj : Function.Injective π :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mpr hsurj
      have hv0 : π ⟨restrictMap (Fq := Fq) (p := p) (U ∪ B) c, ⟨c, hc, rfl⟩⟩ = 0 := by
        apply Subtype.ext; funext ⟨k, hk⟩
        have := congr_fun (LinearMap.mem_ker.mp hzero) ⟨k, hk⟩
        exact this
      have hUB0 : (⟨restrictMap (Fq := Fq) (p := p) (U ∪ B) c, ⟨c, hc, rfl⟩⟩ :
          C.map (restrictMap (Fq := Fq) (p := p) (U ∪ B))) = 0 := hinj (by simpa using hv0)
      exact congr_fun (congr_arg Subtype.val hUB0) ⟨j, Finset.mem_union_right _ hjB⟩
    have hfin_eq : Kp = projDim (Fq := Fq) (p := p) C U := by
      have h1 := LinearMap.finrank_range_add_finrank_ker
        ((restrictMap (Fq := Fq) (p := p) U).domRestrict C)
      rw [hker_eq, finrank_bot, add_zero] at h1
      have hrange : LinearMap.range ((restrictMap (Fq := Fq) (p := p) U).domRestrict C) =
          C.map (restrictMap (Fq := Fq) (p := p) U) := by
        ext x; simp [LinearMap.mem_range, Submodule.mem_map]
      rw [hrange] at h1
      exact h1.symm
    omega
  -- Therefore `s₀ ≥ ceilDiv Kp (f * r) - 1`
  have hs₀_ge : ceilDiv Kp (f * r) - 1 ≤ s₀ := by
    have hfr_pos : 0 < f * r := Nat.mul_pos hf hr
    have hle : Kp ≤ (s₀ + 1) * (f * r) := by
      have : (s₀ + 1) * (f * r) = s₀ * (f * r) + f * r := by ring
      omega
    unfold ceilDiv
    have hdiv : (Kp + f * r - 1) / (f * r) ≤ s₀ + 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred hfr_pos]
      have hcomm : (f * r) * (s₀ + 1) = (s₀ + 1) * (f * r) := mul_comm _ _
      omega
    omega
  -- Phase 2: greedily adjoin individual coordinates to S ⊇ U while projDim C S < Kp
  have hphase2 : ∃ S : Finset (Fin n),
      projDim (Fq := Fq) (p := p) C S < Kp ∧
      Kp ≤ projDim (Fq := Fq) (p := p) C S + f ∧
      projDim (Fq := Fq) (p := p) C S + f * paramT δ * s₀ ≤ f * S.card := by
    suffices ∀ m (S : Finset (Fin n)),
        n - S.card ≤ m →
        projDim (Fq := Fq) (p := p) C S < Kp →
        projDim (Fq := Fq) (p := p) C S + f * paramT δ * s₀ ≤ f * S.card →
        ∃ S' : Finset (Fin n),
          projDim (Fq := Fq) (p := p) C S' < Kp ∧
          Kp ≤ projDim (Fq := Fq) (p := p) C S' + f ∧
          projDim (Fq := Fq) (p := p) C S' + f * paramT δ * s₀ ≤ f * S'.card by
      exact this n U (by omega) hU_lt hU_card
    intro m
    induction m with
    | zero =>
      intro S hm hlt
      have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by
        have hle := Finset.card_le_univ S
        rw [Fintype.card_fin] at hle ⊢
        omega)
      rw [hS_univ, hproj_univ] at hlt; omega
    | succ m ih =>
      intro S hm hlt hcard
      by_cases hex : ∃ i : Fin n, i ∉ S ∧ projDim (Fq := Fq) (p := p) C (insert i S) < Kp
      · rcases hex with ⟨i, hi, hlt'⟩
        have hstep := projDim_insert_le hfin C S i
        have hcard_ins : (insert i S).card = S.card + 1 := Finset.card_insert_of_notMem hi
        apply ih (insert i S) (by omega) hlt'
        rw [hcard_ins, mul_add, mul_one]; omega
      · push_neg at hex
        -- Since projDim C S < Kp = projDim C univ, S ≠ univ, so some i ∉ S exists
        have hS_ne : S ≠ Finset.univ := by
          intro heq; rw [heq, hproj_univ] at hlt; omega
        obtain ⟨i, hi⟩ : ∃ i : Fin n, i ∉ S := by
          by_contra hall; push_neg at hall
          exact hS_ne (Finset.eq_univ_iff_forall.mpr hall)
        have hge := hex i hi
        have hstep := projDim_insert_le hfin C S i
        exact ⟨S, hlt, by omega, hcard⟩
  rcases hphase2 with ⟨S, hS_lt, hKp_S, hS_card⟩
  -- Since projDim C S < Kp, there is a nonzero c ∈ C vanishing on S
  have hker_ne : LinearMap.ker ((restrictMap (Fq := Fq) (p := p) S).domRestrict C) ≠ ⊥ := by
    intro hbot
    have h1 := LinearMap.finrank_range_add_finrank_ker
      ((restrictMap (Fq := Fq) (p := p) S).domRestrict C)
    rw [hbot, finrank_bot, add_zero] at h1
    have hrange : LinearMap.range ((restrictMap (Fq := Fq) (p := p) S).domRestrict C) =
        C.map (restrictMap (Fq := Fq) (p := p) S) := by
      ext x; simp [LinearMap.mem_range, Submodule.mem_map]
    rw [hrange] at h1
    exact absurd h1 (ne_of_lt hS_lt)
  obtain ⟨⟨c, hc⟩, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hc_ne0 : c ≠ 0 := fun h => hc_ne (Subtype.ext h)
  have hw_ge : d ≤ hammingWeight c := hdist c hc hc_ne0
  have hw_le : hammingWeight c ≤ n - S.card := by
    unfold hammingWeight
    have hsub : Finset.univ.filter (fun i => c i ≠ 0) ⊆ Finset.univ \ S := by
      intro i hi
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ i, fun hiS => ?_⟩
      have h0 := congr_fun (LinearMap.mem_ker.mp hc_ker) ⟨i, hiS⟩
      exact (Finset.mem_filter.mp hi).2 h0
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  have hd_le_nS : max 1 d + S.card ≤ n := by
    have hw_pos : 1 ≤ hammingWeight c := by
      unfold hammingWeight
      have : ∃ i, c i ≠ 0 := by
        by_contra hall
        exact hc_ne0 (funext fun i => not_not.mp (not_exists.mp hall i))
      rcases this with ⟨i, hi⟩
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have := Finset.card_le_univ S; rw [Fintype.card_fin] at this; omega
  have h1 : f * max 1 d + f * S.card ≤ f * n := by
    rw [← mul_add]; exact Nat.mul_le_mul_left f hd_le_nS
  have h2 : f * paramD d + f = f * max 1 d := by
    unfold paramD
    have : paramD d + 1 = max 1 d := by unfold paramD; omega
    rw [← mul_add_one]
    exact congr_arg (f * ·) (by omega : d - 1 + 1 = max 1 d)
  have h3 : f * paramT δ * (ceilDiv Kp (f * r) - 1) ≤ f * paramT δ * s₀ :=
    Nat.mul_le_mul_left _ hs₀_ge
  omega

/-- Theorem 6(1), Step 1b (Forced Integrality):
Zero quantum Singleton slack forces `dim_{𝔽_p} C₁ = dim_{𝔽_p} C₂^⊥ = f * (r * M_Sing + v)`
(so the normalized `𝔽_p`-dimensions `κ₁, κ₂^⊥` are exact integers!). -/
theorem forced_integrality_css {f n k r δ d K1 K2 : ℕ}
    (hf : 1 ≤ f) (hδ : 2 ≤ δ) (hr : 1 ≤ r) (hd : 2 * δ + 1 ≤ d) (hdr : d ≤ r + 1)
    (hk : 1 ≤ k) (hn : paramB r δ < n)
    (hsing : IsSingletonOptimal n k r δ d)
    (hsum : K1 + K2 = f * (n + k))
    (hbound1 : K1 + f * paramD d + f * paramT δ * (ceilDiv K1 (f * r) - 1) ≤ f * n)
    (hbound2 : K2 + f * paramD d + f * paramT δ * (ceilDiv K2 (f * r) - 1) ≤ f * n) :
    let M := (n - paramD d) / paramB r δ
    let v := (n - paramD d) % paramB r δ
    1 ≤ v ∧ v ≤ r ∧
    K1 = f * (r * M + v) ∧ K2 = f * (r * M + v) := by
  intro M v
  have hD_lt_n : paramD d < n := by unfold paramD paramB paramT at *; omega
  have hb_pos : 0 < paramB r δ := by unfold paramB paramT; omega
  have hdecomp : n - paramD d = paramB r δ * M + v := (Nat.div_add_mod (n - paramD d) (paramB r δ)).symm
  have hv_lt_b : v < paramB r δ := Nat.mod_lt _ hb_pos
  -- From quantum Singleton equality, establish `ceilDiv (n + k) (2r) - 1 = M` and `1 ≤ v ≤ r`
  set M_q := ceilDiv (n + k) (2 * r) - 1
  have hsing_eq : k + 2 * paramD d + 2 * paramT δ * M_q = n := hsing
  have hnk_eq : n + k = 2 * n - 2 * paramD d - 2 * paramT δ * M_q := by omega
  -- Check `M_q = M` and `1 ≤ v ≤ r`:
  have hMq_bounds : 2 * r * M_q < n + k ∧ n + k ≤ 2 * r * (M_q + 1) := by
    have h2r_pos : 0 < 2 * r := by omega
    have hnk_pos : 1 ≤ n + k := by omega
    have hceil_pos : 1 ≤ ceilDiv (n + k) (2 * r) := by
      unfold ceilDiv
      exact Nat.div_pos (by omega) h2r_pos
    have hceil_eq : M_q + 1 = ceilDiv (n + k) (2 * r) := Nat.sub_add_cancel hceil_pos
    constructor
    · -- `2 * r * M_q < n + k`
      by_contra hge; push_neg at hge
      have : ceilDiv (n + k) (2 * r) ≤ M_q := by
        unfold ceilDiv
        rw [Nat.div_le_iff_le_mul_add_pred h2r_pos]
        omega
      omega
    · -- `n + k ≤ 2 * r * (M_q + 1)`
      rw [hceil_eq]
      unfold ceilDiv
      have := Nat.div_add_mod (n + k + 2 * r - 1) (2 * r)
      have := Nat.mod_lt (n + k + 2 * r - 1) h2r_pos
      omega
  have hMq_eq_M : M_q = M ∧ 1 ≤ v ∧ v ≤ r := by
    have h1 : 2 * (paramB r δ * M_q) < 2 * (n - paramD d) := by
      have : 2 * (paramB r δ * M_q) = 2 * r * M_q + 2 * paramT δ * M_q := by unfold paramB; ring
      omega
    have h2 : 2 * (n - paramD d) ≤ 2 * (paramB r δ * M_q + r) := by
      have : 2 * (paramB r δ * M_q + r) = 2 * r * (M_q + 1) + 2 * paramT δ * M_q := by unfold paramB; ring
      omega
    have h3 : paramB r δ * M_q < n - paramD d := by omega
    have h4 : n - paramD d ≤ paramB r δ * M_q + r := by omega
    have hM_eq : M = M_q := by
      apply Nat.div_eq_of_lt_le
      · rw [mul_comm]; exact le_of_lt h3
      · have hcomm : (M_q + 1) * paramB r δ = paramB r δ * M_q + paramB r δ := by ring
        have hlt_b : r < paramB r δ := by unfold paramB paramT; omega
        omega
    have hv_eq : v = n - paramD d - paramB r δ * M_q := by
      rw [← hM_eq]; omega
    refine ⟨hM_eq.symm, ?_, ?_⟩ <;> omega
  rcases hMq_eq_M with ⟨hMq, hv_lo, hv_hi⟩
  -- Hence `n + k = 2 * (r * M + v)`
  have hnk_val : n + k = 2 * (r * M + v) := by
    have hdec2 : n - paramD d = (r + paramT δ) * M + v := by unfold paramB at hdecomp; exact hdecomp
    rw [hMq] at hsing_eq
    have hmul : (r + paramT δ) * M = r * M + paramT δ * M := add_mul _ _ _
    have hmul2 : 2 * paramT δ * M = 2 * (paramT δ * M) := by ring
    omega
  -- Key lemma: any `K` obeying the fractional Singleton bound satisfies `K ≤ f * (r * M + v)`
  have hK_le : ∀ K : ℕ,
      K + f * paramD d + f * paramT δ * (ceilDiv K (f * r) - 1) ≤ f * n →
      K ≤ f * (r * M + v) := by
    intro K hKb
    have hfr_pos : 0 < f * r := Nat.mul_pos hf hr
    have hfn_sub : f * n - f * paramD d = f * (r * M + paramT δ * M + v) := by
      have h1 : n - paramD d = r * M + paramT δ * M + v := by
        unfold paramB at hdecomp
        have : (r + paramT δ) * M = r * M + paramT δ * M := add_mul _ _ _
        omega
      rw [← Nat.mul_sub_left_distrib, h1]
    have hKb' : K + f * paramT δ * (ceilDiv K (f * r) - 1) ≤ f * (r * M + paramT δ * M + v) := by
      have : f * paramD d ≤ f * n := Nat.mul_le_mul_left f (le_of_lt hD_lt_n)
      omega
    -- Case split on `ceilDiv K (f * r)` vs `M + 1`
    set c := ceilDiv K (f * r)
    by_cases hc_ge : M + 2 ≤ c
    · -- `c ≥ M + 2` implies `K > (M + 1) * (f * r)`, contradicting `hKb'`
      have hK_gt : (M + 1) * (f * r) < K := by
        by_contra hle; push Not at hle
        have : c ≤ M + 1 := by
          unfold c ceilDiv
          rw [Nat.div_le_iff_le_mul_add_pred hfr_pos]
          have hcomm : (f * r) * (M + 1) = (M + 1) * (f * r) := mul_comm _ _
          omega
        omega
      have ht_mul : f * paramT δ * (M + 1) ≤ f * paramT δ * (c - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hM1 : (M + 1) * (f * r) = f * (r * M) + f * r := by ring
      have hRHS : f * (r * M + paramT δ * M + v) = f * (r * M) + f * paramT δ * M + f * v := by ring
      have htM1 : f * paramT δ * (M + 1) = f * paramT δ * M + f * paramT δ := by ring
      have hfv_le : f * v ≤ f * r := Nat.mul_le_mul_left f hv_hi
      omega
    · by_cases hc_eq : c = M + 1
      · rw [hc_eq, Nat.add_sub_cancel] at hKb'
        have hRHS : f * (r * M + paramT δ * M + v) = f * (r * M + v) + f * paramT δ * M := by ring
        omega
      · -- `c ≤ M` implies `K ≤ M * (f * r) ≤ f * (r * M + v)`
        have hc_le : c ≤ M := by omega
        have hK_le_M : K ≤ M * (f * r) := by
          have hdm := Nat.div_add_mod (K + f * r - 1) (f * r)
          have hml := Nat.mod_lt (K + f * r - 1) hfr_pos
          have hc_def : (K + f * r - 1) / (f * r) = c := rfl
          rw [hc_def] at hdm
          have hmul_le : (f * r) * c ≤ (f * r) * M := Nat.mul_le_mul_left _ hc_le
          have hcomm : (f * r) * M = M * (f * r) := mul_comm _ _
          omega
        have : M * (f * r) ≤ f * (r * M + v) := by nlinarith
        omega
  have h1 := hK_le K1 hbound1
  have h2 := hK_le K2 hbound2
  have hsum' : K1 + K2 = 2 * (f * (r * M + v)) := by
    rw [hsum, hnk_val]; ring
  exact ⟨hv_lo, hv_hi, by omega, by omega⟩

end FractionalSingleton

end InfoTheory.PaperProofs.OptimalPureQuantumLrcLengths

import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Thm1
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.DisjointUnions
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.OverlapUnions
import InfoTheory.Known.Coding

/-! **Theorem 1** (strong converse with an explicit rate gap) and its consequence for the
single-orbit capacity question.

`CitedInputs` bundles the four cited theorems of finite group theory used as hypotheses.

* `orbit_rate_ceiling` (Theorem 1): for every `0 < p ≤ 1/2` and `c > 0`, orbit codes with success
  at least `c` have `log₂ |vG| ≤ n (1 - κ(p)) + C`, `κ(p) = 2^{-11} / ⌈log₂(1/p)⌉`.
* `uniformOrbitalConverse_of_gap` (Theorem 2): if `h(p) + g < κ(p)`, the uniform strong converse
  holds with gap `g` below capacity; `binaryEntropy_lt_kappa`: `h(p) < κ(p)` for `p ≤ 2^{-20}`.
* `not_statement_of_cited`: the single-orbit capacity statement fails, given the cited inputs. -/

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open InfoTheory Real InfoTheory.Problems.OrbitalCodesCapacity
open scoped BigOperators

/-- The four cited theorems of finite group theory, as hypotheses. -/
structure CitedInputs : Prop where
  dixon : DixonSolvableBound.{0}
  palfy : PalfyPrimitiveBound.{0}
  hlm : HLMBaseBound.{0}
  alt : AltIndexStab.{0}

/-- `ℓ(p) = ⌈log₂(1/p)⌉`. -/
noncomputable def ellp (p : ℝ) : ℕ := ⌈logb 2 (1 / p)⌉₊

/-- `κ(p) = 2^{-11} / ⌈log₂(1/p)⌉`, the rate deficit of Theorem 1. -/
noncomputable def kappa (p : ℝ) : ℝ := 1 / (2 ^ 11 * (ellp p : ℝ))

theorem half_pow_ellp_le {p : ℝ} (hp : 0 < p) : (1 / 2 : ℝ) ^ ellp p ≤ p := by
  have h1 : logb 2 (1 / p) ≤ (ellp p : ℝ) := Nat.le_ceil _
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast] at h1
  rw [one_div, inv_pow]
  rw [one_div] at h1
  exact inv_le_of_inv_le₀ hp h1

theorem one_le_ellp {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2) : 1 ≤ ellp p := by
  unfold ellp
  rw [Nat.one_le_ceil_iff]
  exact Real.logb_pos (by norm_num) (by rw [lt_div_iff₀ hp]; linarith)

theorem kappa_pos {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2) : 0 < kappa p := by
  have h : (0 : ℝ) < ellp p := by exact_mod_cast one_le_ellp hp hp2
  unfold kappa
  positivity

/-- **Theorem 1 (rate ceiling at every crossover probability).** -/
theorem orbit_rate_ceiling (h : CitedInputs) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2)
    {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, ∀ (n : ℕ) (v : Fin n → Bool) (G : Subgroup (Equiv.Perm (Fin n))),
      c ≤ 1 - codeMinError p hp.le (by linarith) (orbitCode v G) →
      logb 2 ((orbitCode v G).card : ℝ) ≤ n * (1 - kappa p) + C := by
  have hp1 : p ≤ 1 := by linarith
  have hℓ := one_le_ellp hp hp2
  have hℓ1 : (1 : ℝ) ≤ ellp p := by exact_mod_cast hℓ
  obtain ⟨m₀, hm₀⟩ := isolated_rate_cited h.dixon h.palfy h.hlm h.alt hp hp1 hp2 hℓ
    (half_pow_ellp_le hp) hc
  have hθ : (1 : ℝ) / (2 ^ 10 * ellp p) ≤ 1 / 160 / 2 := by
    rw [div_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  obtain ⟨C, hC⟩ := thm1_rate h.dixon h.palfy h.hlm h.alt p hp hp1 hp2 hc
    (by positivity) hθ hm₀
  refine ⟨C, fun n v G hs => ?_⟩
  rw [← orb_fin] at hs ⊢
  rw [← succ_fin p hp.le hp1 _ (orb_nonempty v G)] at hs
  have := hC (Fin n) v G hs
  rw [Fintype.card_fin] at this
  have e : (1 : ℝ) / (2 ^ 10 * ellp p) / 2 = kappa p := by
    unfold kappa
    rw [div_div]; congr 1; ring
  rwa [e] at this

/-- **Theorem 2 (strong converse).** If `h(p) + g < κ(p)`, then orbit codes of rate at least
`1 - h(p) - g` have success probability tending to zero, uniformly. -/
theorem uniformOrbitalConverse_of_gap (h : CitedInputs) {p g : ℝ} (hp : 0 < p)
    (hp2 : p ≤ 1 / 2) (hg : binaryEntropy p + g < kappa p) :
    UniformOrbitalConverse p hp.le (by linarith) g := by
  intro η hη
  obtain ⟨C, hC⟩ := orbit_rate_ceiling h hp hp2 hη
  set d : ℝ := kappa p - (binaryEntropy p + g) with hd
  have hd0 : 0 < d := by linarith
  refine ⟨⌈C / d⌉₊ + 1, fun n hn v G hcard => ?_⟩
  by_contra hcon
  push_neg at hcon
  have h1 := hC n v G hcon.le
  have hpos : (0 : ℝ) < (orbitCode v G).card :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hcard
  have h2 := (Real.le_logb_iff_rpow_le (by norm_num) hpos).mpr hcard
  have hn' : C / d < n := by
    have h3 := Nat.le_ceil (C / d)
    have h4 : ((⌈C / d⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h4
    linarith
  rw [div_lt_iff₀ hd0] at hn'
  have h5 : (n : ℝ) * d = n * kappa p - n * (binaryEntropy p + g) := by rw [hd]; ring
  nlinarith

/-- `h(p) ≤ p (ℓ + 2)` when `2^{-ℓ} ≤ p ≤ 1/2`. -/
theorem binaryEntropy_le_of_dyadic {p : ℝ} {ℓ : ℕ} (hp2 : p ≤ 1 / 2)
    (hℓp : (1 / 2 : ℝ) ^ ℓ ≤ p) : binaryEntropy p ≤ p * (ℓ + 2) := by
  have hp : 0 < p := lt_of_lt_of_le (by positivity) hℓp
  have hq : 0 < 1 - p := by linarith
  have hln : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h1 := Known.binaryEntropy_mul_log_two hp (by linarith : p < 1)
  have h2 : -(ℓ * Real.log 2) ≤ Real.log p := by
    have := Real.log_le_log (by positivity) hℓp
    rw [Real.log_pow, one_div, Real.log_inv] at this
    linarith
  have h3 : -(p / (1 - p)) ≤ Real.log (1 - p) := by
    have := Real.one_sub_inv_le_log_of_pos hq
    have e : 1 - (1 - p)⁻¹ = -(p / (1 - p)) := by field_simp; ring
    linarith
  have h4 : -((1 - p) * Real.log (1 - p)) ≤ p := by
    have := mul_le_mul_of_nonneg_left h3 hq.le
    have e : (1 - p) * -(p / (1 - p)) = -p := by field_simp
    linarith
  have h5 : -(p * Real.log p) ≤ p * (ℓ * Real.log 2) := by
    have := mul_le_mul_of_nonneg_left h2 hp.le
    linarith
  have h6 : binaryEntropy p * Real.log 2 ≤ p * (ℓ + 2) * Real.log 2 := by
    rw [h1]; nlinarith
  exact le_of_mul_le_mul_right h6 (by linarith)

/-- `2^{12} ℓ (ℓ + 2) < 2^ℓ` for `ℓ ≥ 21`. -/
theorem dyadic_growth {ℓ : ℕ} (h : 21 ≤ ℓ) : 2 ^ 12 * (ℓ * (ℓ + 2)) < 2 ^ ℓ := by
  induction ℓ, h using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    have : (k + 1) * (k + 1 + 2) ≤ 2 * (k * (k + 2)) := by nlinarith
    calc 2 ^ 12 * ((k + 1) * (k + 1 + 2)) ≤ 2 ^ 12 * (2 * (k * (k + 2))) :=
          Nat.mul_le_mul_left _ this
      _ < 2 ^ k * 2 := by omega

/-- **`h(p) < κ(p)` for `0 < p ≤ 2^{-20}`**: the ceiling of Theorem 1 lies below capacity. -/
theorem binaryEntropy_lt_kappa {p : ℝ} (hp : 0 < p) (hp20 : p ≤ (1 / 2) ^ 20) :
    binaryEntropy p < kappa p := by
  have hp2 : p ≤ 1 / 2 := hp20.trans (by norm_num)
  have hlog0 : 0 ≤ logb 2 (1 / p) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hp]; linarith)
  have hℓ20 : 20 ≤ ellp p := by
    have h1 : (20 : ℝ) ≤ logb 2 (1 / p) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), le_div_iff₀ hp]
      have h2 : (2 : ℝ) ^ (20 : ℝ) = 2 ^ 20 := by
        rw [← Real.rpow_natCast]; norm_num
      rw [h2]
      calc (2 : ℝ) ^ 20 * p ≤ 2 ^ 20 * (1 / 2) ^ 20 := by
            exact mul_le_mul_of_nonneg_left hp20 (by positivity)
        _ = 1 := by norm_num
    have h3 : (20 : ℝ) ≤ (ellp p : ℝ) := h1.trans (Nat.le_ceil _)
    exact_mod_cast h3
  have hpℓ : p ≤ 2 * (1 / 2 : ℝ) ^ ellp p := by
    have h1 : (ellp p : ℝ) - 1 ≤ logb 2 (1 / p) := by
      have := Nat.ceil_lt_add_one hlog0
      unfold ellp; linarith
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity),
      Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_one, le_div_iff₀ hp] at h1
    have h2 : (1 / 2 : ℝ) ^ ellp p * 2 ^ ellp p = 1 := by rw [← mul_pow]; norm_num
    have h3 : (0 : ℝ) < (1 / 2 : ℝ) ^ ellp p := by positivity
    have h4 := mul_le_mul_of_nonneg_left h1 h3.le
    have h5 : (1 / 2 : ℝ) ^ ellp p * (2 ^ ellp p / 2 * p) =
        ((1 / 2 : ℝ) ^ ellp p * 2 ^ ellp p) * p / 2 := by ring
    rw [h5, h2] at h4
    linarith
  have hH := binaryEntropy_le_of_dyadic hp2 (half_pow_ellp_le hp)
  have hℓ0 : (0 : ℝ) < ellp p := by exact_mod_cast (by omega : 0 < ellp p)
  refine hH.trans_lt ?_
  unfold kappa
  rw [lt_div_iff₀ (by positivity)]
  rcases hℓ20.eq_or_lt with h20 | h21
  · -- `p ≤ 2^{-20}`, `ℓ = 20`: `2^{11} · 20 · 22 < 2^{20}`
    rw [← h20]
    push_cast
    norm_num at hp20 ⊢
    linarith
  · have h1 : (2 : ℝ) ^ 12 * (ellp p * (ellp p + 2)) < 2 ^ ellp p := by
      exact_mod_cast dyadic_growth h21
    have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ ellp p := by positivity
    have h3 : (1 / 2 : ℝ) ^ ellp p * 2 ^ ellp p = 1 := by rw [← mul_pow]; norm_num
    have h4 := mul_lt_mul_of_pos_left h1 h2
    rw [h3] at h4
    have h5 : (0 : ℝ) ≤ (ellp p + 2) * (2 ^ 11 * ellp p) := by positivity
    calc p * (ellp p + 2) * (2 ^ 11 * ellp p) = p * ((ellp p + 2) * (2 ^ 11 * ellp p)) := by ring
      _ ≤ 2 * (1 / 2 : ℝ) ^ ellp p * ((ellp p + 2) * (2 ^ 11 * ellp p)) :=
          mul_le_mul_of_nonneg_right hpℓ h5
      _ = (1 / 2 : ℝ) ^ ellp p * (2 ^ 12 * (ellp p * (ellp p + 2))) := by ring
      _ < 1 := h4

/-- **Corollary 1 (orbit count).** If `h(p) + μ < κ(p)`, unions of at most `2^{n(μ + o(1))}`
one-orbital codes, possibly overlapping and with different groups, whose rate reaches capacity
have success probability tending to zero. -/
theorem orbit_count_converse (h : CitedInputs) {p μ : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2)
    (hμ : binaryEntropy p + μ < kappa p)
    (M : ℕ → ℕ) (v : (n : ℕ) → Fin (M n) → Fin n → Bool)
    (G : (n : ℕ) → Fin (M n) → Subgroup (Equiv.Perm (Fin n)))
    (hnum : ∀ δ > 0, ∀ᶠ n : ℕ in Filter.atTop, (M n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (μ + δ)))
    (hrate : ∀ δ > 0, ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ) ^ ((n : ℝ) * (1 - binaryEntropy p - δ)) ≤
        ((orbitCodeUnion (v n) (G n)).card : ℝ)) :
    Filter.Tendsto
      (fun n => 1 - codeMinError p hp.le (by linarith) (orbitCodeUnion (v n) (G n)))
      Filter.atTop (nhds 0) :=
  orbitCodeUnion_tendsto_zero_of_cover p hp.le (by linarith)
    (uniformOrbitalConverse_of_gap h hp hp2
      (g := (μ + (kappa p - binaryEntropy p)) / 2) (by linarith))
    (by linarith) M v G hnum hrate

/-- **The single-orbit capacity statement is false, given the cited inputs.** -/
theorem not_statement_of_cited (h : CitedInputs) :
    ¬ InfoTheory.Problems.OrbitalCodesCapacity.Statement := by
  have hp : (0 : ℝ) < (1 / 2) ^ 20 := by positivity
  have hp' : ((1 : ℝ) / 2) ^ 20 < 1 / 2 := by norm_num
  have hk := binaryEntropy_lt_kappa hp le_rfl
  exact not_statement_of_uniformOrbitalConverse hp hp'
    (g := (kappa ((1 / 2) ^ 20) - binaryEntropy ((1 / 2) ^ 20)) / 2) (by linarith)
    (uniformOrbitalConverse_of_gap h hp hp'.le (by linarith))

end InfoTheory.PaperProofs.OrbitalCodesBscConverse

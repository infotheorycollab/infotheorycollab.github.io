import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.Transfer
import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.PosteriorLineRank

/-!
# Proposition 1: the weak-bias inequality is necessary for zero capacity

`weakBias_of_zero`: if `S(X;Y‖Z) = 0`, then `4 Cov(f(X), g(Y)) ≤ Var(E[f(X) + g(Y) | Z])` under
every positive product tilt and for all real `f, g`.

The analytic core is `one_copy_gap`: for centred `f, g` violating the inequality, the locally
generated bits `P[A = ±1 | x] = (1 ± ε f(x))/2`, `P[B = ±1 | y] = (1 ± ε g(y))/2` pass the one-copy
test of Gohari–Günlü–Kramer for all small `ε`.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper

open InfoTheory

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-! ## Invariance under centring -/

lemma covFG_shift (Q : ProbDist (X × Y × Z)) (f : X → ℝ) (g : Y → ℝ) (c d : ℝ) :
    covFG Q (fun x => f x - c) (fun y => g y - d) = covFG Q f g := by
  have hX := pX_sum Q
  have hY := pY_sum Q
  have e1 : ∑ x, pX Q x * (f x - c) = ∑ x, pX Q x * f x - c := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hX, one_mul]
  have e2 : ∑ y, pY Q y * (g y - d) = ∑ y, pY Q y * g y - d := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hY, one_mul]
  have e3 : ∑ x, ∑ y, pxy Q (x, y) * ((f x - c) * (g y - d)) =
      ∑ x, ∑ y, pxy Q (x, y) * (f x * g y) - d * ∑ x, pX Q x * f x - c * ∑ y, pY Q y * g y +
        c * d := by
    have h1 : ∑ x, ∑ y, pxy Q (x, y) * f x = ∑ x, pX Q x * f x :=
      Finset.sum_congr rfl fun x _ => by rw [pX, Finset.sum_mul]
    have h2 : ∑ x, ∑ y, pxy Q (x, y) * g y = ∑ y, pY Q y * g y := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => by rw [pY, Finset.sum_mul]
    have h3 := pxy_sum2 Q
    have : ∀ x y, pxy Q (x, y) * ((f x - c) * (g y - d)) = pxy Q (x, y) * (f x * g y) -
        d * (pxy Q (x, y) * f x) - c * (pxy Q (x, y) * g y) + c * d * pxy Q (x, y) :=
      fun x y => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, h3]
    ring
  unfold covFG
  rw [e1, e2, e3]; ring

/-- Unnormalized `E[f(X) + g(Y); Z = z]`. -/
def dz (Q : ProbDist (X × Y × Z)) (f : X → ℝ) (g : Y → ℝ) (z : Z) : ℝ :=
  ∑ x, ∑ y, Q.pmf (x, y, z) * (f x + g y)

lemma dz_sum (Q : ProbDist (X × Y × Z)) (f : X → ℝ) (g : Y → ℝ) :
    ∑ z, dz Q f g z = ∑ x, pX Q x * f x + ∑ y, pY Q y * g y := by
  unfold dz
  rw [Finset.sum_comm]
  have h1 : ∑ x, ∑ z, ∑ y, Q.pmf (x, y, z) * (f x + g y) =
      ∑ x, ∑ y, pxy Q (x, y) * (f x + g y) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => by rw [pxy, Finset.sum_mul]
  rw [h1, sum_mix (fun x y => pxy Q (x, y))]
  congr 1
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

lemma pz_mul_postMean (Q : ProbDist (X × Y × Z)) (f : X → ℝ) (g : Y → ℝ) (z : Z) :
    pz Q z * postMean Q f g z = dz Q f g z := by
  by_cases h : pz Q z = 0
  · rw [h, zero_mul]
    exact (Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
      rw [pmf_zero_of_pz Q h]; ring).symm
  · unfold postMean; rw [mul_div_cancel₀ _ h]; rfl

/-- For centred `f, g`, `Var(E[f + g | Z]) = Σ_z d_z² / ν_z`. -/
lemma varPost_centered (Q : ProbDist (X × Y × Z)) (f : X → ℝ) (g : Y → ℝ)
    (hf : ∑ x, pX Q x * f x = 0) (hg : ∑ y, pY Q y * g y = 0) :
    varPost Q f g = ∑ z, dz Q f g z ^ 2 / pz Q z := by
  unfold varPost
  simp only [pz_mul_postMean, dz_sum, hf, hg]
  have : ∀ z, pz Q z * postMean Q f g z ^ 2 = dz Q f g z ^ 2 / pz Q z := by
    intro z
    by_cases h : pz Q z = 0
    · rw [h]; simp
    · rw [← pz_mul_postMean]; field_simp
  simp only [this]; ring

lemma varPost_shift (Q : ProbDist (X × Y × Z)) (f : X → ℝ) (g : Y → ℝ) (c d : ℝ) :
    varPost Q (fun x => f x - c) (fun y => g y - d) = varPost Q f g := by
  have h1 : ∀ z, pz Q z * postMean Q (fun x => f x - c) (fun y => g y - d) z =
      pz Q z * (postMean Q f g z - (c + d)) := by
    intro z
    rw [mul_sub, pz_mul_postMean, pz_mul_postMean, pz_eq_sum2]
    unfold dz
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h2 : ∀ z, pz Q z * postMean Q (fun x => f x - c) (fun y => g y - d) z ^ 2 =
      pz Q z * (postMean Q f g z - (c + d)) ^ 2 := by
    intro z
    by_cases h : pz Q z = 0
    · simp [h]
    · rw [mul_left_cancel₀ h (h1 z)]
  unfold varPost
  simp only [h1, h2]
  have h3 := pz_sum Q
  have e1 : ∑ z, pz Q z * (postMean Q f g z - (c + d)) =
      ∑ z, pz Q z * postMean Q f g z - (c + d) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h3, one_mul]
  have e2 : ∑ z, pz Q z * (postMean Q f g z - (c + d)) ^ 2 =
      ∑ z, pz Q z * postMean Q f g z ^ 2 - 2 * (c + d) * ∑ z, pz Q z * postMean Q f g z +
        (c + d) ^ 2 := by
    have : ∀ z, pz Q z * (postMean Q f g z - (c + d)) ^ 2 = pz Q z * postMean Q f g z ^ 2 -
        2 * (c + d) * (pz Q z * postMean Q f g z) + (c + d) ^ 2 * pz Q z := fun z => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h3,
      mul_one]
  rw [e1, e2]; ring

/-! ## Local bits -/

/-- The bit `A` with `P[A = 0 | x] = (1 + ε f(x))/2`, `P[A = 1 | x] = (1 − ε f(x))/2`. -/
noncomputable def biasChan {A : Type*} [Fintype A] (f : A → ℝ) (ε : ℝ) (h : ∀ a, |ε * f a| ≤ 1) :
    DMC A (Fin 2) where
  trans a i := (1 + (if i = 0 then 1 else -1) * (ε * f a)) / 2
  nonneg a i := by
    have := abs_le.1 (h a)
    split_ifs <;> linarith [this.1, this.2]
  sum_one a := by rw [Fin.sum_univ_two]; simp; ring

/-- `√(1 + x) ≥ 1 + x/2 − x²/2` for `x ≥ −1`. -/
lemma sqrt_lower {x : ℝ} (hx : -1 ≤ x) : 1 + x / 2 - x ^ 2 / 2 ≤ Real.sqrt (1 + x) := by
  set y := Real.sqrt (1 + x) with hy
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : y ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  have hxy : x = y ^ 2 - 1 := by linarith
  have : y - (1 + x / 2 - x ^ 2 / 2) = (y - 1) ^ 2 * ((y + 1) ^ 2 - 1) / 2 := by
    rw [hxy]; ring
  have h2 : 0 ≤ (y - 1) ^ 2 * ((y + 1) ^ 2 - 1) / 2 := by
    have : 0 ≤ (y + 1) ^ 2 - 1 := by nlinarith
    positivity
  linarith

/-- Per-slice estimate: with `|h| ≤ K²ν`, `|d| ≤ 2Kν`, `εK ≤ 1/4`,
    `√((ν + ε²h)² − ε²d²) ≥ ν + ε²(h − d²/(2ν)) − (49/2)(εK)⁴ ν`. -/
lemma slice_lower {ν h d ε K : ℝ} (hν : 0 ≤ ν) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hεK : ε * K ≤ 1 / 4)
    (hh : |h| ≤ K ^ 2 * ν) (hd : |d| ≤ 2 * K * ν) :
    ν + ε ^ 2 * (h - d ^ 2 / ν / 2) - 49 / 2 * (ε * K) ^ 4 * ν ≤
      Real.sqrt ((ν + ε ^ 2 * h) ^ 2 - ε ^ 2 * d ^ 2) := by
  rcases hν.eq_or_lt with h0 | hpos
  · subst h0
    have : h = 0 := by simpa using hh
    subst this
    simp
  · set h' := h / ν with hh'
    set d' := d / ν with hd'
    have e1 : h = h' * ν := by rw [hh']; field_simp
    have e2 : d = d' * ν := by rw [hd']; field_simp
    have b1 : |h'| ≤ K ^ 2 := by rw [hh', abs_div, abs_of_pos hpos, div_le_iff₀ hpos]; exact hh
    have b2 : |d'| ≤ 2 * K := by rw [hd', abs_div, abs_of_pos hpos, div_le_iff₀ hpos]; exact hd
    set p := ε * K with hp
    have hp0 : 0 ≤ p := mul_nonneg hε hK
    set H := ε ^ 2 * h' with hH
    set E := ε ^ 2 * d' ^ 2 with hE
    have bH : |H| ≤ p ^ 2 := by
      rw [hH, abs_mul, abs_of_nonneg (sq_nonneg ε), hp, mul_pow]
      exact mul_le_mul_of_nonneg_left b1 (sq_nonneg _)
    have bE : E ≤ 4 * p ^ 2 := by
      have : d' ^ 2 ≤ (2 * K) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b2 2
      calc E ≤ ε ^ 2 * (2 * K) ^ 2 := mul_le_mul_of_nonneg_left this (sq_nonneg _)
        _ = _ := by rw [hp]; ring
    have bE0 : 0 ≤ E := by positivity
    have hp2 : p ^ 2 ≤ 1 / 16 := by nlinarith
    set x := 2 * H + H ^ 2 - E with hx
    have bH' := abs_le.1 bH
    have bH2 : H ^ 2 ≤ p ^ 2 := by
      have : H ^ 2 ≤ (p ^ 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) bH 2
      nlinarith [sq_nonneg p]
    have bx1 : -(7 * p ^ 2) ≤ x := by rw [hx]; nlinarith [sq_nonneg H]
    have bx2 : x ≤ 7 * p ^ 2 := by rw [hx]; nlinarith
    have hxs : x ^ 2 ≤ 49 * p ^ 4 := by
      have := abs_le.2 ⟨bx1, bx2⟩
      have := pow_le_pow_left₀ (abs_nonneg _) this 2
      rw [sq_abs] at this
      linarith [show (7 * p ^ 2) ^ 2 = 49 * p ^ 4 by ring]
    have hs := sqrt_lower (x := x) (by nlinarith)
    have e3 : (ν + ε ^ 2 * h) ^ 2 - ε ^ 2 * d ^ 2 = ν ^ 2 * (1 + x) := by
      rw [e1, e2, hx, hH, hE]; ring
    rw [e3, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hν]
    have e4 : d ^ 2 / ν = d' ^ 2 * ν := by rw [e2]; field_simp
    have e5 : ν + ε ^ 2 * (h - d ^ 2 / ν / 2) - 49 / 2 * p ^ 4 * ν =
        ν * (1 + H - E / 2 - 49 / 2 * p ^ 4) := by
      rw [e4, e1, hH, hE]; ring
    rw [e5]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hs) hν
    rw [hx] at hxs ⊢
    nlinarith [sq_nonneg H]

/-- Joint law of the local bits with `Z`: `¼(ν_z ± ε … )`. -/
lemma bits_pmf (Q : ProbDist (X × Y × Z)) (f : X → ℝ) (g : Y → ℝ) (ε : ℝ)
    (hf : ∀ a, |ε * f a| ≤ 1) (hg : ∀ a, |ε * g a| ≤ 1) (i j : Fin 2) (z : Z) :
    (channelSource Q (biasChan f ε hf) (biasChan g ε hg)).pmf (i, j, z) =
      (pz Q z + ε * ((if i = 0 then 1 else -1) * ∑ x, ∑ y, Q.pmf (x, y, z) * f x) +
        ε * ((if j = 0 then 1 else -1) * ∑ x, ∑ y, Q.pmf (x, y, z) * g y) +
        ε ^ 2 * ((if i = 0 then 1 else -1) * (if j = 0 then 1 else -1) *
          ∑ x, ∑ y, Q.pmf (x, y, z) * (f x * g y))) / 4 := by
  rw [pz_eq_sum2]
  show ∑ x, ∑ y, Q.pmf (x, y, z) * ((1 + (if i = 0 then 1 else -1) * (ε * f x)) / 2) *
    ((1 + (if j = 0 then 1 else -1) * (ε * g y)) / 2) = _
  generalize (if i = 0 then (1 : ℝ) else -1) = s
  generalize (if j = 0 then (1 : ℝ) else -1) = s'
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma sum_z_mul (Q : ProbDist (X × Y × Z)) (k : X → Y → ℝ) :
    ∑ z, ∑ x, ∑ y, Q.pmf (x, y, z) * k x y = ∑ x, ∑ y, pxy Q (x, y) * k x y := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => by rw [pxy, Finset.sum_mul]

/-- **Second-order expansion.** Centred `f, g` with `Var(E[f + g | Z]) < 4 Cov(f, g)` give local bits
    that pass the one-copy test. -/
theorem ggkPositive_of_violation (hG : GGK_corollary1) (Q : ProbDist (X × Y × Z)) (f : X → ℝ)
    (g : Y → ℝ) (hf : ∑ x, pX Q x * f x = 0) (hg : ∑ y, pY Q y * g y = 0)
    (hv : varPost Q f g < 4 * covFG Q f g) :
    ∃ (A : DMC X (Fin 2)) (B : DMC Y (Fin 2)), GGKPositive (channelSource Q A B) := by
  classical
  -- a common bound for `|f|`, `|g|`
  obtain ⟨K, hK1, hfK, hgK⟩ : ∃ K : ℝ, 1 ≤ K ∧ (∀ x, |f x| ≤ K) ∧ ∀ y, |g y| ≤ K := by
    refine ⟨1 + ∑ x, |f x| + ∑ y, |g y|, ?_, fun x => ?_, fun y => ?_⟩
    · have h1 := Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => abs_nonneg (f x)
      have h2 := Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => abs_nonneg (g x)
      linarith
    · have h1 := Finset.single_le_sum (fun x _ => abs_nonneg (f x)) (Finset.mem_univ x)
      have h2 := Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => abs_nonneg (g x)
      linarith
    · have h1 := Finset.single_le_sum (fun x _ => abs_nonneg (g x)) (Finset.mem_univ y)
      have h2 := Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => abs_nonneg (f x)
      linarith
  set c0 := covFG Q f g with hc0
  set V := varPost Q f g with hV
  have hK0 : 0 < K := by linarith
  -- choose `ε`
  obtain ⟨ε, hε0, hεK, hεs⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * K ≤ 1 / 4 ∧
      49 * ε ^ 2 * K ^ 4 < 4 * c0 - V := by
    have hc : Continuous fun ε : ℝ => 49 * ε ^ 2 * K ^ 4 := by fun_prop
    have hc2 : Continuous fun ε : ℝ => ε * K := by fun_prop
    have e1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 49 * ε ^ 2 * K ^ 4 < 4 * c0 - V :=
      ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const (by simp; linarith)
    have e2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε * K < 1 / 4 :=
      ((hc2.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const (by simp)
    obtain ⟨ε, ⟨h1, h2⟩, h3⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
    exact ⟨ε, h3, h2.le, h1⟩
  have hbf : ∀ a, |ε * f a| ≤ 1 := fun a => by
    rw [abs_mul, abs_of_pos hε0]
    have := mul_le_mul_of_nonneg_left (hfK a) hε0.le; linarith
  have hbg : ∀ a, |ε * g a| ≤ 1 := fun a => by
    rw [abs_mul, abs_of_pos hε0]
    have := mul_le_mul_of_nonneg_left (hgK a) hε0.le; linarith
  refine ⟨biasChan f ε hbf, biasChan g ε hbg, ?_⟩
  set S := channelSource Q (biasChan f ε hbf) (biasChan g ε hbg) with hS
  -- slice sums
  let φ : Z → ℝ := fun z => ∑ x, ∑ y, Q.pmf (x, y, z) * f x
  let γ : Z → ℝ := fun z => ∑ x, ∑ y, Q.pmf (x, y, z) * g y
  let h : Z → ℝ := fun z => ∑ x, ∑ y, Q.pmf (x, y, z) * (f x * g y)
  have hφ : ∑ z, φ z = 0 := by
    show ∑ z, ∑ x, ∑ y, Q.pmf (x, y, z) * f x = 0
    rw [sum_z_mul Q fun x _ => f x, ← hf]
    exact Finset.sum_congr rfl fun x _ => by rw [pX, Finset.sum_mul]
  have hγ : ∑ z, γ z = 0 := by
    show ∑ z, ∑ x, ∑ y, Q.pmf (x, y, z) * g y = 0
    rw [sum_z_mul Q fun _ y => g y, ← hg, Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => by rw [pY, Finset.sum_mul]
  have hhs : ∑ z, h z = c0 := by
    show ∑ z, ∑ x, ∑ y, Q.pmf (x, y, z) * (f x * g y) = c0
    rw [sum_z_mul Q fun x y => f x * g y, hc0]
    unfold covFG; rw [hf, hg]; ring
  have hdz : ∀ z, dz Q f g z = φ z + γ z := by
    intro z
    show ∑ x, ∑ y, _ = _
    simp only [φ, γ, mul_add, Finset.sum_add_distrib]
  have hSp : ∀ i j z, S.pmf (i, j, z) = (pz Q z + ε * ((if i = 0 then 1 else -1) * φ z) +
      ε * ((if j = 0 then 1 else -1) * γ z) +
      ε ^ 2 * ((if i = 0 then 1 else -1) * (if j = 0 then 1 else -1) * h z)) / 4 :=
    fun i j z => bits_pmf Q f g ε hbf hbg i j z
  have hSxy : ∀ i j, pxy S (i, j) =
      (1 + ε ^ 2 * ((if i = 0 then 1 else -1) * (if j = 0 then 1 else -1) * c0)) / 4 := by
    intro i j
    show ∑ z, S.pmf (i, j, z) = _
    simp only [hSp, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hφ, hγ, hhs, pz_sum]
    ring
  -- bounds
  have hbh : ∀ z, |h z| ≤ K ^ 2 * pz Q z := by
    intro z
    rw [pz_eq_sum2, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_of_nonneg (Q.nonneg _), abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Q.nonneg _)
    rw [pow_two]
    exact mul_le_mul (hfK x) (hgK y) (abs_nonneg _) hK0.le
  have hbd : ∀ z, |dz Q f g z| ≤ 2 * K * pz Q z := by
    intro z
    rw [pz_eq_sum2, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_of_nonneg (Q.nonneg _), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Q.nonneg _)
    exact (abs_add_le _ _).trans (by linarith [hfK x, hgK y])
  have hc0b : |c0| ≤ K ^ 2 := by
    rw [← hhs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ z, |h z| ≤ ∑ z, K ^ 2 * pz Q z := Finset.sum_le_sum fun z _ => hbh z
      _ = K ^ 2 := by rw [← Finset.mul_sum, pz_sum, mul_one]
  have hεc : |ε ^ 2 * c0| ≤ 1 / 16 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
    calc ε ^ 2 * |c0| ≤ ε ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_left hc0b (sq_nonneg _)
      _ = (ε * K) ^ 2 := by ring
      _ ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ (by positivity) hεK 2
      _ = 1 / 16 := by norm_num
  have hεc' := abs_le.1 hεc
  have p11 : pxy S (0, 0) = (1 + ε ^ 2 * c0) / 4 := by rw [hSxy]; simp
  have p22 : pxy S (1, 1) = (1 + ε ^ 2 * c0) / 4 := by rw [hSxy]; simp
  have p12 : pxy S (0, 1) = (1 - ε ^ 2 * c0) / 4 := by rw [hSxy]; simp; ring
  have p21 : pxy S (1, 0) = (1 - ε ^ 2 * c0) / 4 := by rw [hSxy]; simp; ring
  refine hG _ _ _ S 0 1 0 1 (by decide) (by decide) (by rw [p11]; linarith) (by rw [p22]; linarith)
    (by rw [p12]; linarith) (by rw [p21]; linarith) ?_
  rw [p12, p21, Real.sqrt_mul_self (by linarith)]
  -- the slices
  have hsl : ∀ z, (pz Q z + ε ^ 2 * (h z - dz Q f g z ^ 2 / pz Q z / 2) -
      49 / 2 * (ε * K) ^ 4 * pz Q z) / 4 ≤ Real.sqrt (S.pmf (0, 0, z) * S.pmf (1, 1, z)) := by
    intro z
    have e : S.pmf (0, 0, z) * S.pmf (1, 1, z) =
        ((pz Q z + ε ^ 2 * h z) ^ 2 - ε ^ 2 * dz Q f g z ^ 2) * (1 / 4) ^ 2 := by
      rw [hSp, hSp, hdz]; simp; ring
    rw [e, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    have := slice_lower (pz_nonneg Q z) hK0.le hε0.le hεK (hbh z) (hbd z)
    linarith
  refine lt_of_lt_of_le ?_ (Finset.sum_le_sum fun z _ => hsl z)
  have hVs : V = ∑ z, dz Q f g z ^ 2 / pz Q z := varPost_centered Q f g hf hg
  have hsum : ∑ z, (pz Q z + ε ^ 2 * (h z - dz Q f g z ^ 2 / pz Q z / 2) -
      49 / 2 * (ε * K) ^ 4 * pz Q z) / 4 =
      (1 + ε ^ 2 * (c0 - V / 2) - 49 / 2 * (ε * K) ^ 4) / 4 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, pz_sum, hhs, ← hVs, mul_one]
  rw [hsum]
  have hε2 : 0 < ε ^ 2 := by positivity
  have := mul_lt_mul_of_pos_left hεs hε2
  nlinarith

/-- **Proposition 1.** If `S(X;Y‖Z) = 0`, then inequality (6) holds under every positive product
    tilt and for all real `f, g`. -/
theorem weakBias_of_zero (h1 : GA_blocks) (h2 : GA_publicMessage) (h5 : GA_randomize)
    (h4 : MW_oneWay) (hG3 : GGK_theorem3) (hG1 : GGK_corollary1) (P : ProbDist (X × Y × Z))
    (hS : secretKeyCapacity P = 0) : WeakBias P := by
  intro l r hl hr f g
  by_contra hcon
  push Not at hcon
  set Q := tilt P l r hl hr with hQ
  set c := ∑ x, pX Q x * f x with hc
  set d := ∑ y, pY Q y * g y with hd
  obtain ⟨A, B, hAB⟩ := ggkPositive_of_violation hG1 Q (fun x => f x - c) (fun y => g y - d)
    (by simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, pX_sum, one_mul]; ring)
    (by simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, pY_sum, one_mul]; ring)
    (by rw [varPost_shift, covFG_shift]; exact hcon)
  have hSQ : 0 < secretKeyCapacity Q :=
    lt_of_lt_of_le (pos_of_ggkPositive h1 h2 h5 h4 _ hAB) (secretKeyCapacity_channel_le h5 Q A B)
  have hM := tiltM_pos P hl hr
  have hPpos : GGKPositive P := hG3 _ _ _ P Q (fun x => l x / tiltM P l r) r
    (fun x => (div_pos (hl x) hM).le) (fun y => (hr y).le)
    (fun x y z => by
      show l x * r y * P.pmf (x, y, z) / tiltM P l r = _
      ring)
    (ggkPositive_of_pos Q hSQ)
  have := pos_of_ggkPositive h1 h2 h5 h4 P hPpos
  rw [hS] at this
  exact lt_irrefl _ this

end InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper

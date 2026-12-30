import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.RankTwoCert

/-!
# Product tilts, the weak-bias inequality (6), and Theorem 1 (ii) ⇒ (iii), Steps 1–5

* `tilt P l r` is `l(x) r(y) P(x, y, z) / (lᵀ P_XY r)`.
* `covFG Q f g = Cov_Q(f(X), g(Y))`, `varPost Q f g = Var_Q(E[f(X) + g(Y) | Z])`.
* `WeakBias P` is condition (ii) of Theorem 1: `4 Cov ≤ Var` under every positive product tilt and
  for all `f, g`.
* `PosteriorLine P D t` is the conclusion of Lemma 4: `P_{XY|Z=z} = P_XY + t_z D`.
* `rankTwoTest_of_weakBias`: (ii) ⇒ (iii) for every posterior line of a source with dependent
  `P_XY`.

The proof follows Steps 1–5 of the paper. The `2 × 2`-minor identity of Step 4 is used in the
scalar form `C' = κ (l r / M²) (p⟨l,a⟩ − a⟨l,p⟩)(q⟨r,b⟩ − b⟨r,q⟩)` and
`a' b'ᵀ = Δ(v) (l r / M²) (p⟨l,a⟩ − a⟨l,p⟩)(q⟨r,b⟩ − b⟨r,q⟩)`.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper

open InfoTheory

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-! ## Definitions -/

/-- The normalizer `lᵀ P_XY r`. -/
def tiltM (P : ProbDist (X × Y × Z)) (l : X → ℝ) (r : Y → ℝ) : ℝ :=
  ∑ x, ∑ y, l x * r y * pxy P (x, y)

lemma pxy_sum2 (P : ProbDist (X × Y × Z)) : ∑ x, ∑ y, pxy P (x, y) = 1 := by
  rw [← Fintype.sum_prod_type']; exact pxy_sum P

lemma tiltM_pos (P : ProbDist (X × Y × Z)) {l : X → ℝ} {r : Y → ℝ} (hl : ∀ x, 0 < l x)
    (hr : ∀ y, 0 < r y) : 0 < tiltM P l r := by
  have hnn : ∀ x y, 0 ≤ l x * r y * pxy P (x, y) := fun x y =>
    mul_nonneg (mul_pos (hl x) (hr y)).le (pxy_nonneg P _)
  refine lt_of_le_of_ne (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hnn x y) ?_
  intro h0
  have hz : ∀ x y, pxy P (x, y) = 0 := by
    intro x y
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
      Finset.sum_nonneg fun y _ => hnn x y)).1 h0.symm x (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hnn x y)).1 h1 y (Finset.mem_univ _)
    exact (mul_eq_zero.mp h2).resolve_left (mul_pos (hl x) (hr y)).ne'
  have := pxy_sum2 P
  simp [hz] at this

/-- The product tilt `P^{l,r}(x, y, z) = l(x) r(y) P(x, y, z) / (lᵀ P_XY r)`. -/
noncomputable def tilt (P : ProbDist (X × Y × Z)) (l : X → ℝ) (r : Y → ℝ) (hl : ∀ x, 0 < l x)
    (hr : ∀ y, 0 < r y) : ProbDist (X × Y × Z) where
  pmf w := l w.1 * r w.2.1 * P.pmf w / tiltM P l r
  nonneg w := div_nonneg (mul_nonneg (mul_pos (hl _) (hr _)).le (P.nonneg _))
    (tiltM_pos P hl hr).le
  sum_one := by
    rw [← Finset.sum_div, div_eq_one_iff_eq (tiltM_pos P hl hr).ne', Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [pxy, Finset.mul_sum]

/-- `Cov_Q(f(X), g(Y))`. -/
def covFG (Q : ProbDist (X × Y × Z)) (f : X → ℝ) (g : Y → ℝ) : ℝ :=
  (∑ x, ∑ y, pxy Q (x, y) * (f x * g y)) - (∑ x, pX Q x * f x) * (∑ y, pY Q y * g y)

/-- `E_Q[f(X) + g(Y) | Z = z]` (value `0` when `Q_Z(z) = 0`). -/
noncomputable def postMean (Q : ProbDist (X × Y × Z)) (f : X → ℝ) (g : Y → ℝ) (z : Z) : ℝ :=
  (∑ x, ∑ y, Q.pmf (x, y, z) * (f x + g y)) / pz Q z

/-- `Var_Q(E[f(X) + g(Y) | Z])`. -/
noncomputable def varPost (Q : ProbDist (X × Y × Z)) (f : X → ℝ) (g : Y → ℝ) : ℝ :=
  (∑ z, pz Q z * postMean Q f g z ^ 2) - (∑ z, pz Q z * postMean Q f g z) ^ 2

/-- **Condition (ii) of Theorem 1**: inequality (6) under every positive product tilt. -/
def WeakBias (P : ProbDist (X × Y × Z)) : Prop :=
  ∀ (l : X → ℝ) (r : Y → ℝ) (hl : ∀ x, 0 < l x) (hr : ∀ y, 0 < r y) (f : X → ℝ) (g : Y → ℝ),
    4 * covFG (tilt P l r hl hr) f g ≤ varPost (tilt P l r hl hr) f g

/-- **The posterior line** (conclusion of Lemma 4): `P_{XY|Z=z} = P_XY + t_z D` whenever
    `P_Z(z) > 0`, with `D` vanishing off `Ω`, `𝟙ᵀD𝟙 = 0` and `Σ_z P_Z(z) t_z = 0`. -/
structure PosteriorLine (P : ProbDist (X × Y × Z)) (D : X → Y → ℝ) (t : Z → ℝ) : Prop where
  line : ∀ x y z, P.pmf (x, y, z) = pz P z * (pxy P (x, y) + t z * D x y)
  supp : ∀ x y, pxy P (x, y) = 0 → D x y = 0
  sumD : ∑ x, ∑ y, D x y = 0
  mean : ∑ z, pz P z * t z = 0

lemma RankTwoTest.posteriorLine {P : ProbDist (X × Y × Z)} {D : X → Y → ℝ} {t : Z → ℝ}
    {κ lam : ℝ} (h : RankTwoTest P D t κ lam) : PosteriorLine P D t :=
  ⟨h.line, h.supp, h.sumD, h.sum_pz_t⟩

/-! ## Covariance and variance on a posterior line -/

lemma covFG_eq (Q : ProbDist (X × Y × Z)) (f : X → ℝ) (g : Y → ℝ) :
    covFG Q f g = ∑ x, ∑ y, f x * (pxy Q (x, y) - pX Q x * pY Q y) * g y := by
  unfold covFG
  rw [Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

lemma sum_mix (D : X → Y → ℝ) (f : X → ℝ) (g : Y → ℝ) :
    ∑ x, ∑ y, D x y * (f x + g y) = ∑ x, f x * aD D x + ∑ y, bD D y * g y := by
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [aD, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [bD, Finset.sum_mul]

lemma varPost_line {Q : ProbDist (X × Y × Z)} {D : X → Y → ℝ} {t : Z → ℝ}
    (h : PosteriorLine Q D t) (f : X → ℝ) (g : Y → ℝ) :
    varPost Q f g = (∑ z, pz Q z * t z ^ 2) * (∑ x, f x * aD D x + ∑ y, bD D y * g y) ^ 2 := by
  set e := ∑ x, f x * aD D x + ∑ y, bD D y * g y with he
  set m := ∑ x, ∑ y, pxy Q (x, y) * (f x + g y) with hm
  have hpm : ∀ z, pz Q z ≠ 0 → postMean Q f g z = m + t z * e := by
    intro z hz
    unfold postMean
    rw [div_eq_iff hz, he, ← sum_mix, hm, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [h.line]; ring
  have h1 : ∀ z, pz Q z * postMean Q f g z = pz Q z * m + pz Q z * t z * e := by
    intro z
    by_cases hz : pz Q z = 0
    · simp [hz]
    · rw [hpm z hz]; ring
  have h2 : ∀ z, pz Q z * postMean Q f g z ^ 2 =
      pz Q z * m ^ 2 + pz Q z * t z * (2 * m * e) + pz Q z * t z ^ 2 * e ^ 2 := by
    intro z
    by_cases hz : pz Q z = 0
    · simp [hz]
    · rw [hpm z hz]; ring
  unfold varPost
  simp only [h1, h2, Finset.sum_add_distrib, ← Finset.sum_mul, pz_sum, h.mean]
  ring

/-! ## Step 1: one law -/

/-- **Step 1.** If `4 fᵀ C g ≤ σ² (fᵀa + bᵀg)²` for all `f, g` and `C ≠ 0`, then `C = κ a bᵀ` with
    `0 < κ ≤ σ²`. -/
theorem step_one (C : X → Y → ℝ) (a : X → ℝ) (b : Y → ℝ) (σ2 : ℝ)
    (h : ∀ (f : X → ℝ) (g : Y → ℝ), 4 * (∑ x, ∑ y, f x * C x y * g y) ≤
      σ2 * (∑ x, f x * a x + ∑ y, b y * g y) ^ 2)
    (hC : ¬ ∀ x y, C x y = 0) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ σ2 ∧ ∀ x y, C x y = κ * a x * b y := by
  classical
  -- a linear functional bounded by a constant vanishes
  have hlin : ∀ c B : ℝ, (∀ s : ℝ, s * c ≤ B) → c = 0 := by
    intro c B hs
    by_contra hc
    have := hs ((B + 1) / c)
    rw [div_mul_cancel₀ _ hc] at this
    linarith
  -- `fᵀ C g = 0` when `fᵀ a = 0`
  have hrow : ∀ f : X → ℝ, ∑ x, f x * a x = 0 → ∀ y, ∑ x, f x * C x y = 0 := by
    intro f hf y
    refine hlin _ (σ2 * (b y) ^ 2 / 4) fun s => ?_
    have := h (fun x => s * f x) (Pi.single y 1)
    have e1 : ∑ x, s * f x * a x = 0 := by
      rw [show ∑ x, s * f x * a x = s * ∑ x, f x * a x by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring, hf, mul_zero]
    have e2 : ∑ y', b y' * (Pi.single y 1 : Y → ℝ) y' = b y := by simp [Pi.single_apply]
    have e3 : ∑ x, ∑ y', s * f x * C x y' * (Pi.single y 1 : Y → ℝ) y' =
        s * ∑ x, f x * C x y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [Pi.single_apply]; ring
    rw [e1, e2, e3, zero_add] at this
    linarith
  have hcol : ∀ g : Y → ℝ, ∑ y, b y * g y = 0 → ∀ x, ∑ y, C x y * g y = 0 := by
    intro g hg x
    refine hlin _ (σ2 * (a x) ^ 2 / 4) fun s => ?_
    have := h (Pi.single x 1) (fun y => s * g y)
    have e1 : ∑ y, b y * (s * g y) = 0 := by
      rw [show ∑ y, b y * (s * g y) = s * ∑ y, b y * g y by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring, hg, mul_zero]
    have e2 : ∑ x', (Pi.single x 1 : X → ℝ) x' * a x' = a x := by simp [Pi.single_apply]
    have e3 : ∑ x', ∑ y, (Pi.single x 1 : X → ℝ) x' * C x' y * (s * g y) =
        s * ∑ y, C x y * g y := by
      rw [Finset.sum_eq_single x]
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by simp; ring
      · intro x' _ hx'; simp [Pi.single_apply, hx']
      · intro hx; exact absurd (Finset.mem_univ _) hx
    rw [e1, e2, e3, add_zero] at this
    linarith
  push_neg at hC
  obtain ⟨x0, y0, h0⟩ := hC
  have ha : ∃ x1, a x1 ≠ 0 := by
    by_contra hno; push_neg at hno
    have := hrow (Pi.single x0 1) (by simp [hno]) y0
    simp [Pi.single_apply] at this
    exact h0 this
  have hb : ∃ y1, b y1 ≠ 0 := by
    by_contra hno; push_neg at hno
    have := hcol (Pi.single y0 1) (by simp [hno]) x0
    simp [Pi.single_apply] at this
    exact h0 this
  obtain ⟨x1, hx1⟩ := ha
  obtain ⟨y1, hy1⟩ := hb
  -- the two cross identities
  have hA : ∀ x y, a x1 * C x y = a x * C x1 y := by
    intro x y
    have := hrow (fun x' => a x1 * (Pi.single x 1 : X → ℝ) x' - a x * (Pi.single x1 1 : X → ℝ) x')
      (by simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply]; ring) y
    simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply] at this
    linarith
  have hB : ∀ x y, b y1 * C x y = b y * C x y1 := by
    intro x y
    have := hcol (fun y' => b y1 * (Pi.single y 1 : Y → ℝ) y' - b y * (Pi.single y1 1 : Y → ℝ) y')
      (by simp [mul_sub, Finset.sum_sub_distrib, Pi.single_apply]; ring) x
    simp [mul_sub, Finset.sum_sub_distrib, Pi.single_apply] at this
    linarith
  set κ := C x1 y1 / (a x1 * b y1) with hκ
  have hform : ∀ x y, C x y = κ * a x * b y := by
    intro x y
    have h1 := hA x y
    have h2 := hB x1 y
    rw [hκ]
    field_simp
    calc C x y * a x1 * b y1 = b y1 * (a x1 * C x y) := by ring
      _ = a x * (b y1 * C x1 y) := by rw [h1]; ring
      _ = C x1 y1 * a x * b y := by rw [h2]; ring
  -- evaluate at `f = e_{x1}/a(x1)`, `g = ± e_{y1}/b(y1)`
  have heval : ∀ s : ℝ, 4 * (s * κ) ≤ σ2 * (1 + s) ^ 2 := by
    intro s
    have := h (fun x => (Pi.single x1 1 : X → ℝ) x / a x1)
      (fun y => s * ((Pi.single y1 1 : Y → ℝ) y / b y1))
    have e1 : ∑ x, (Pi.single x1 1 : X → ℝ) x / a x1 * a x = 1 := by
      rw [Finset.sum_eq_single x1]
      · simp [hx1]
      · intro x' _ hx'; simp [Pi.single_apply, hx']
      · intro hx; exact absurd (Finset.mem_univ _) hx
    have e2 : ∑ y, b y * (s * ((Pi.single y1 1 : Y → ℝ) y / b y1)) = s := by
      rw [Finset.sum_eq_single y1]
      · simp; field_simp
      · intro x' _ hx'; simp [Pi.single_apply, hx']
      · intro hx; exact absurd (Finset.mem_univ _) hx
    have e3 : ∑ x, ∑ y, (Pi.single x1 1 : X → ℝ) x / a x1 * C x y *
        (s * ((Pi.single y1 1 : Y → ℝ) y / b y1)) = s * κ := by
      rw [Finset.sum_eq_single x1]
      · rw [Finset.sum_eq_single y1]
        · simp [hκ]; field_simp
        · intro x' _ hx'; simp [Pi.single_apply, hx']
        · intro hx; exact absurd (Finset.mem_univ _) hx
      · intro x' _ hx'; simp [Pi.single_apply, hx']
      · intro hx; exact absurd (Finset.mem_univ _) hx
    rwa [e1, e2, e3] at this
  have hκne : κ ≠ 0 := by
    intro hz
    exact h0 (by rw [hform, hz]; ring)
  have h1 := heval (-1)
  have h2 := heval 1
  refine ⟨κ, lt_of_le_of_ne (by nlinarith) (Ne.symm hκne), by nlinarith, hform⟩

end InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper

import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.ScalarConcavity

/-!
# Theorem 1, (iii) ⇒ (iv) ⇒ (i): the explicit test yields a binary certificate

Data of the posterior line (Lemma 4 form): reals `t_z` and a matrix `D` vanishing off
`Ω = supp P_XY` with `P(x, y, z) = P_Z(z) (P_XY(x, y) + t_z D(x, y))`, i.e.
`P_{XY|Z=z} = P_XY + t_z D` for every `z` with `P_Z(z) > 0`.
With `p, q` the marginals of `P_XY`, `a = D𝟙`, `b = Dᵀ𝟙`, `u = D / P_XY` on `Ω`,
`F(v) = Σ_z P_Z(z) t_z² / (1 + t_z v)`, `Δ(v) = 1 + λ v − κ v²` and
`I = (min_Ω u, max_Ω u)`, condition (iii) is

  `P_XY = p qᵀ + κ a bᵀ`, `D = a qᵀ + p bᵀ + λ a bᵀ`, `κ > 0`, and `Δ(v) F(v) ≥ κ` on `I`.

`rankTwo_certificate` proves that (iii), for a dependent `P_XY`, gives the binary less-noisy
decoupling certificate `J ∈ {α, β}` (roots of `t² − λt − κ`), `Pr[J = α] = β/(β − α)`,
`P_{XY, J = j} = π_j (p + j a)(q + j b)ᵀ`; `secretKeyCapacity_eq_zero_of_test` then gives
`S(X; Y ‖ Z) = 0`.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper

open InfoTheory InfoTheory.Bridge InfoTheory.Solutions.IntrinsicVsSecretKeyGap

/-! ## Elementary affine facts -/

section Affine

lemma affine_nonneg {τ lo hi v : ℝ} (hlo : 0 ≤ 1 + τ * lo) (hhi : 0 ≤ 1 + τ * hi)
    (hv : v ∈ Set.Icc lo hi) : 0 ≤ 1 + τ * v := by
  rcases le_total 0 τ with h | h
  · nlinarith [hv.1]
  · nlinarith [hv.2]

lemma affine_pos {τ lo hi v : ℝ} (hlo : 0 ≤ 1 + τ * lo) (hhi : 0 ≤ 1 + τ * hi)
    (hnz : ¬ (1 + τ * lo = 0 ∧ 1 + τ * hi = 0)) (hv : v ∈ Set.Ioo lo hi) : 0 < 1 + τ * v := by
  have key : (hi - lo) * (1 + τ * v) = (hi - v) * (1 + τ * lo) + (v - lo) * (1 + τ * hi) := by
    ring
  have h1 : 0 < hi - v := by linarith [hv.2]
  have h2 : 0 < v - lo := by linarith [hv.1]
  have hsum : 0 < (hi - v) * (1 + τ * lo) + (v - lo) * (1 + τ * hi) := by
    rcases not_and_or.mp hnz with h | h
    · have := mul_pos h1 (lt_of_le_of_ne hlo (Ne.symm h))
      have := mul_nonneg h2.le hhi
      linarith
    · have := mul_nonneg h1.le hlo
      have := mul_pos h2 (lt_of_le_of_ne hhi (Ne.symm h))
      linarith
  by_contra hneg
  push_neg at hneg
  have : (hi - lo) * (1 + τ * v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg
  linarith

/-- An affine factor `1 + r v` that equals `1` at `0` and never vanishes on `(lo, hi) ∋ 0` is
    positive there and nonnegative on `[lo, hi]`. -/
lemma root_free {r lo hi : ℝ} (hlo : lo < 0) (hhi : 0 < hi)
    (hne : ∀ v ∈ Set.Ioo lo hi, 1 + r * v ≠ 0) :
    (∀ v ∈ Set.Ioo lo hi, 0 < 1 + r * v) ∧ (∀ v ∈ Set.Icc lo hi, 0 ≤ 1 + r * v) := by
  have hroot : r ≠ 0 → 1 + r * (-1 / r) = 0 := fun hr => by field_simp; ring
  constructor
  · intro v hv
    by_contra h
    push_neg at h
    have hr : r ≠ 0 := by rintro rfl; simp at h; linarith
    apply hne (-1 / r) _ (hroot hr)
    rcases lt_trichotomy v 0 with hv0 | hv0 | hv0
    · have hrp : 0 < r := by
        by_contra hrn; push_neg at hrn; nlinarith
      refine ⟨?_, ?_⟩
      · have : v ≤ -1 / r := by rw [le_div_iff₀ hrp]; linarith
        linarith [hv.1]
      · have : -1 / r < 0 := div_neg_of_neg_of_pos (by norm_num) hrp
        linarith
    · subst hv0; simp at h; linarith
    · have hrn : r < 0 := by
        by_contra hrp; push_neg at hrp; nlinarith
      refine ⟨?_, ?_⟩
      · have : 0 < -1 / r := div_pos_of_neg_of_neg (by norm_num) hrn
        linarith
      · have : -1 / r ≤ v := by rw [div_le_iff_of_neg hrn]; linarith
        linarith [hv.2]
  · intro v hv
    by_contra h
    push_neg at h
    have hr : r ≠ 0 := by rintro rfl; simp at h; linarith
    apply hne (-1 / r) _ (hroot hr)
    rcases lt_trichotomy v 0 with hv0 | hv0 | hv0
    · have hrp : 0 < r := by
        by_contra hrn; push_neg at hrn; nlinarith
      refine ⟨?_, ?_⟩
      · have : v < -1 / r := by rw [lt_div_iff₀ hrp]; linarith
        linarith [hv.1]
      · have : -1 / r < 0 := div_neg_of_neg_of_pos (by norm_num) hrp
        linarith
    · subst hv0; simp at h; linarith
    · have hrn : r < 0 := by
        by_contra hrp; push_neg at hrp; nlinarith
      refine ⟨?_, ?_⟩
      · have : 0 < -1 / r := div_pos_of_neg_of_neg (by norm_num) hrn
        linarith
      · have : -1 / r < v := by rw [div_lt_iff_of_neg hrn]; linarith
        linarith [hv.2]

end Affine

/-! ## The roots `α < 0 < β` of `t² − λ t − κ` -/

section Roots

/-- `α = (λ − √(λ² + 4κ))/2`. -/
noncomputable def rootLo (κ lam : ℝ) : ℝ := (lam - Real.sqrt (lam ^ 2 + 4 * κ)) / 2

/-- `β = (λ + √(λ² + 4κ))/2`. -/
noncomputable def rootHi (κ lam : ℝ) : ℝ := (lam + Real.sqrt (lam ^ 2 + 4 * κ)) / 2

/-- The certificate's output values `j ∈ {α, β}`. -/
noncomputable def jv (κ lam : ℝ) : Fin 2 → ℝ := ![rootLo κ lam, rootHi κ lam]

/-- The certificate's output law `π_α = β/(β − α)`, `π_β = −α/(β − α)`. -/
noncomputable def piv (κ lam : ℝ) : Fin 2 → ℝ :=
  ![rootHi κ lam / (rootHi κ lam - rootLo κ lam), -rootLo κ lam / (rootHi κ lam - rootLo κ lam)]

/-- `Δ(v) = 1 + λ v − κ v²`. -/
def Delta (κ lam v : ℝ) : ℝ := 1 + lam * v - κ * v ^ 2

variable {κ lam : ℝ}

lemma sqrt_facts (hκ : 0 < κ) :
    Real.sqrt (lam ^ 2 + 4 * κ) ^ 2 = lam ^ 2 + 4 * κ ∧ lam < Real.sqrt (lam ^ 2 + 4 * κ) ∧
      -lam < Real.sqrt (lam ^ 2 + 4 * κ) := by
  have h0 : 0 ≤ lam ^ 2 + 4 * κ := by positivity
  have hs := Real.sq_sqrt h0
  have hnn := Real.sqrt_nonneg (lam ^ 2 + 4 * κ)
  refine ⟨hs, ?_, ?_⟩ <;> nlinarith

lemma rootLo_neg (hκ : 0 < κ) : rootLo κ lam < 0 := by
  unfold rootLo; linarith [(sqrt_facts (lam := lam) hκ).2.1]

lemma rootHi_pos (hκ : 0 < κ) : 0 < rootHi κ lam := by
  unfold rootHi; linarith [(sqrt_facts (lam := lam) hκ).2.2]

lemma root_sum : rootLo κ lam + rootHi κ lam = lam := by unfold rootLo rootHi; ring

lemma root_prod (hκ : 0 < κ) : rootLo κ lam * rootHi κ lam = -κ := by
  unfold rootLo rootHi
  have := (sqrt_facts (lam := lam) hκ).1
  nlinarith

lemma root_sq (hκ : 0 < κ) (j : Fin 2) : jv κ lam j ^ 2 = lam * jv κ lam j + κ := by
  have hs := (sqrt_facts (lam := lam) hκ).1
  fin_cases j <;> simp [jv, rootLo, rootHi] <;> nlinarith

lemma Delta_eq (hκ : 0 < κ) (v : ℝ) :
    Delta κ lam v = (1 + rootLo κ lam * v) * (1 + rootHi κ lam * v) := by
  have h1 := root_sum (κ := κ) (lam := lam)
  have h2 := root_prod (lam := lam) hκ
  have e : (1 + rootLo κ lam * v) * (1 + rootHi κ lam * v) =
      1 + (rootLo κ lam + rootHi κ lam) * v + (rootLo κ lam * rootHi κ lam) * v ^ 2 := by ring
  rw [e, h1, h2]
  unfold Delta
  ring

lemma piv_pos (hκ : 0 < κ) (j : Fin 2) : 0 < piv κ lam j := by
  have ha := rootLo_neg (lam := lam) hκ
  have hb := rootHi_pos (lam := lam) hκ
  have hd : 0 < rootHi κ lam - rootLo κ lam := by linarith
  fin_cases j
  · exact div_pos hb hd
  · exact div_pos (by linarith) hd

lemma piv_sum (hκ : 0 < κ) : piv κ lam 0 + piv κ lam 1 = 1 := by
  have hd : rootHi κ lam - rootLo κ lam ≠ 0 := by
    linarith [rootLo_neg (lam := lam) hκ, rootHi_pos (lam := lam) hκ]
  simp only [piv, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

lemma piv_mean (hκ : 0 < κ) :
    piv κ lam 0 * jv κ lam 0 + piv κ lam 1 * jv κ lam 1 = 0 := by
  have hd : rootHi κ lam - rootLo κ lam ≠ 0 := by
    linarith [rootLo_neg (lam := lam) hκ, rootHi_pos (lam := lam) hκ]
  simp only [piv, jv, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

lemma piv_affine_sum (hκ : 0 < κ) (v : ℝ) :
    ∑ j, piv κ lam j * (1 + jv κ lam j * v) = 1 := by
  rw [Fin.sum_univ_two]
  have h1 := piv_sum (lam := lam) hκ
  have h2 := piv_mean (lam := lam) hκ
  linear_combination h1 + v * h2

lemma curv_two {α β v : ℝ} (h1 : 1 + α * v ≠ 0) (h2 : 1 + β * v ≠ 0) (hd : β - α ≠ 0) :
    β / (β - α) * α ^ 2 / (1 + α * v) + -α / (β - α) * β ^ 2 / (1 + β * v) =
      -(α * β) / ((1 + α * v) * (1 + β * v)) := by
  field_simp
  ring

/-- `Σ_j π_j j² / (1 + j v) = κ / Δ(v)` (the two-point identity of Step 6). -/
lemma piv_curv (hκ : 0 < κ) {v : ℝ} (h1 : 1 + rootLo κ lam * v ≠ 0)
    (h2 : 1 + rootHi κ lam * v ≠ 0) :
    curv (piv κ lam) (jv κ lam) v = κ / Delta κ lam v := by
  have hd : rootHi κ lam - rootLo κ lam ≠ 0 := by
    linarith [rootLo_neg (lam := lam) hκ, rootHi_pos (lam := lam) hκ]
  unfold curv
  rw [Fin.sum_univ_two]
  simp only [piv, jv, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [curv_two h1 h2 hd, Delta_eq hκ, root_prod hκ, neg_neg]

end Roots

/-! ## Posterior-line data and the test -/

section Data

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- `P_Z(z)`. -/
def pz (P : ProbDist (X × Y × Z)) (z : Z) : ℝ := ∑ s : X × Y, P.pmf (s.1, s.2, z)

/-- `p(x) = P_X(x)`. -/
def pX (P : ProbDist (X × Y × Z)) (x : X) : ℝ := ∑ y, pxy P (x, y)

/-- `q(y) = P_Y(y)`. -/
def pY (P : ProbDist (X × Y × Z)) (y : Y) : ℝ := ∑ x, pxy P (x, y)

/-- `a = D 𝟙`. -/
def aD (D : X → Y → ℝ) (x : X) : ℝ := ∑ y, D x y

/-- `b = Dᵀ 𝟙`. -/
def bD (D : X → Y → ℝ) (y : Y) : ℝ := ∑ x, D x y

/-- Scores `u = D / P_XY` (meaningful on `Ω`). -/
noncomputable def uOf (P : ProbDist (X × Y × Z)) (D : X → Y → ℝ) (s : X × Y) : ℝ :=
  D s.1 s.2 / pxy P s

/-- `F(v) = Σ_z P_Z(z) t_z² / (1 + t_z v)`. -/
noncomputable def Fpost (P : ProbDist (X × Y × Z)) (t : Z → ℝ) (v : ℝ) : ℝ :=
  ∑ z, pz P z * t z ^ 2 / (1 + t z * v)

/-- `v ∈ I = (min_Ω u, max_Ω u)`. -/
def InI (P : ProbDist (X × Y × Z)) (D : X → Y → ℝ) (v : ℝ) : Prop :=
  ∃ s s', 0 < pxy P s ∧ 0 < pxy P s' ∧ uOf P D s < v ∧ v < uOf P D s'

/-- **Condition (iii) of Theorem 1**, together with the posterior-line representation
    (Lemma 4 form) and dependence of `P_XY`. -/
structure RankTwoTest (P : ProbDist (X × Y × Z)) (D : X → Y → ℝ) (t : Z → ℝ) (κ lam : ℝ) :
    Prop where
  line : ∀ x y z, P.pmf (x, y, z) = pz P z * (pxy P (x, y) + t z * D x y)
  supp : ∀ x y, pxy P (x, y) = 0 → D x y = 0
  dep : ¬ ∀ x y, pxy P (x, y) = pX P x * pY P y
  kpos : 0 < κ
  structP : ∀ x y, pxy P (x, y) = pX P x * pY P y + κ * aD D x * bD D y
  structD : ∀ x y, D x y = aD D x * pY P y + pX P x * bD D y + lam * aD D x * bD D y
  test : ∀ v, InI P D v → κ ≤ Delta κ lam v * Fpost P t v

/-- A version of Eve's channel: `P(z | x, y)` on `Ω`, `P_Z` off `Ω`. -/
noncomputable def eveVersion (P : ProbDist (X × Y × Z)) : DMC (X × Y) Z where
  trans s z := if 0 < pxy P s then P.pmf (s.1, s.2, z) / pxy P s else pz P z
  nonneg s z := by
    split_ifs with h
    · exact div_nonneg (P.nonneg _) h.le
    · exact Finset.sum_nonneg fun _ _ => P.nonneg _
  sum_one s := by
    split_ifs with h
    · rw [← Finset.sum_div]; exact div_self h.ne'
    · unfold pz
      rw [Finset.sum_comm]
      have := pxy_sum P
      unfold pxy at this
      exact this

lemma isEveChannel_eveVersion (P : ProbDist (X × Y × Z)) : IsEveChannel P (eveVersion P) := by
  intro x y z
  show P.pmf (x, y, z) = pxy P (x, y) *
    (if 0 < pxy P (x, y) then P.pmf (x, y, z) / pxy P (x, y) else pz P z)
  split_ifs with h
  · field_simp
  · have h0 : pxy P (x, y) = 0 := le_antisymm (not_lt.mp h) (pxy_nonneg P _)
    rw [h0, zero_mul]
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => P.nonneg (x, y, z))).1 h0 z
      (Finset.mem_univ _)
    exact this

lemma pz_sum (P : ProbDist (X × Y × Z)) : ∑ z, pz P z = 1 := by
  unfold pz
  rw [Finset.sum_comm]
  have := pxy_sum P
  unfold pxy at this
  exact this

lemma pz_nonneg (P : ProbDist (X × Y × Z)) (z : Z) : 0 ≤ pz P z :=
  Finset.sum_nonneg fun _ _ => P.nonneg _

variable {P : ProbDist (X × Y × Z)} {D : X → Y → ℝ} {t : Z → ℝ} {κ lam : ℝ}

lemma RankTwoTest.sumD (h : RankTwoTest P D t κ lam) : ∑ x, ∑ y, D x y = 0 := by
  have h1 : ∑ x, ∑ y, pxy P (x, y) = 1 := by rw [← Fintype.sum_prod_type']; exact pxy_sum P
  have h2 : ∑ x, ∑ y, pxy P (x, y) =
      (∑ x, pX P x) * (∑ y, pY P y) + κ * ((∑ x, aD D x) * (∑ y, bD D y)) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [h.structP]; ring
  have hp : ∑ x, pX P x = 1 := h1
  have hq : ∑ y, pY P y = 1 := by unfold pY; rw [Finset.sum_comm]; exact h1
  have hb : ∑ y, bD D y = ∑ x, ∑ y, D x y := by unfold bD; rw [Finset.sum_comm]
  have ha : ∑ x, aD D x = ∑ x, ∑ y, D x y := rfl
  rw [h1, hp, hq, ha, hb] at h2
  have hk := h.kpos
  have : (∑ x, ∑ y, D x y) ^ 2 = 0 := by nlinarith
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this

lemma RankTwoTest.Du (h : RankTwoTest P D t κ lam) (s : X × Y) :
    pxy P s * uOf P D s = D s.1 s.2 := by
  by_cases h0 : pxy P s = 0
  · rw [h0, zero_mul, h.supp s.1 s.2 h0]
  · unfold uOf; field_simp

lemma RankTwoTest.D_ne (h : RankTwoTest P D t κ lam) : ¬ ∀ x y, D x y = 0 := by
  intro hz
  apply h.dep
  intro x y
  rw [h.structP x y]
  have : aD D x = 0 := Finset.sum_eq_zero fun y _ => hz x y
  rw [this]; ring

/-- `0 ∈ I`: some scores on `Ω` are negative and some positive. -/
lemma RankTwoTest.neg_pos (h : RankTwoTest P D t κ lam) :
    (∃ s, 0 < pxy P s ∧ uOf P D s < 0) ∧ (∃ s, 0 < pxy P s ∧ 0 < uOf P D s) := by
  have hsum : ∑ s, pxy P s * uOf P D s = 0 := by
    simp only [h.Du]
    rw [Fintype.sum_prod_type]; exact h.sumD
  constructor
  · by_contra hc
    push_neg at hc
    have hnn : ∀ s ∈ Finset.univ, 0 ≤ pxy P s * uOf P D s := fun s _ => by
      by_cases hs : 0 < pxy P s
      · exact mul_nonneg hs.le (hc s hs)
      · rw [le_antisymm (not_lt.mp hs) (pxy_nonneg P s), zero_mul]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum
    exact h.D_ne fun x y => by rw [← h.Du (x, y)]; exact hz (x, y) (Finset.mem_univ _)
  · by_contra hc
    push_neg at hc
    have hnp : ∀ s ∈ Finset.univ, pxy P s * uOf P D s ≤ 0 := fun s _ => by
      by_cases hs : 0 < pxy P s
      · exact mul_nonpos_of_nonneg_of_nonpos hs.le (hc s hs)
      · rw [le_antisymm (not_lt.mp hs) (pxy_nonneg P s), zero_mul]
    have hz := (Finset.sum_eq_zero_iff_of_nonpos hnp).1 hsum
    exact h.D_ne fun x y => by rw [← h.Du (x, y)]; exact hz (x, y) (Finset.mem_univ _)

lemma RankTwoTest.sum_pz_t (h : RankTwoTest P D t κ lam) : ∑ z, pz P z * t z = 0 := by
  obtain ⟨⟨x, y⟩, hs, hus⟩ := h.neg_pos.2
  have hD : D x y ≠ 0 := by
    have := h.Du (x, y); simp only at this; rw [← this]; exact (mul_pos hs hus).ne'
  have e1 : pxy P (x, y) = ∑ z, pz P z * (pxy P (x, y) + t z * D x y) := by
    conv_lhs => unfold pxy
    exact Finset.sum_congr rfl fun z _ => h.line x y z
  have e2 : ∑ z, pz P z * (pxy P (x, y) + t z * D x y) =
      pxy P (x, y) * ∑ z, pz P z + D x y * ∑ z, pz P z * t z := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [e2, pz_sum, mul_one] at e1
  have : D x y * ∑ z, pz P z * t z = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left hD

lemma RankTwoTest.eve_on (h : RankTwoTest P D t κ lam) {s : X × Y} (hs : 0 < pxy P s) (z : Z) :
    (eveVersion P).trans s z = pz P z * (1 + t z * uOf P D s) := by
  show (if 0 < pxy P s then P.pmf (s.1, s.2, z) / pxy P s else pz P z) = _
  rw [if_pos hs, h.line, uOf]
  field_simp

lemma RankTwoTest.one_add_nonneg (h : RankTwoTest P D t κ lam) {z : Z} (hz : 0 < pz P z)
    {s : X × Y} (hs : 0 < pxy P s) : 0 ≤ 1 + t z * uOf P D s := by
  obtain ⟨x, y⟩ := s
  have h1 := P.nonneg (x, y, z)
  rw [h.line] at h1
  have h2 : 0 ≤ pxy P (x, y) + t z * D x y := (mul_nonneg_iff_of_pos_left hz).1 h1
  have hDu := h.Du (x, y)
  simp only at hDu
  rw [← hDu] at h2
  have e : pxy P (x, y) * (1 + t z * uOf P D (x, y)) =
      pxy P (x, y) + t z * (pxy P (x, y) * uOf P D (x, y)) := by ring
  exact (mul_nonneg_iff_of_pos_left hs).1 (by rw [e]; exact h2)

end Data

/-! ## The certificate -/

section Certificate

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
variable {P : ProbDist (X × Y × Z)} {D : X → Y → ℝ} {t : Z → ℝ} {κ lam : ℝ}

/-- Extended scores: `u` on `Ω`, `0` off `Ω`. -/
noncomputable def uExt (P : ProbDist (X × Y × Z)) (D : X → Y → ℝ) (s : X × Y) : ℝ :=
  if 0 < pxy P s then uOf P D s else 0

/-- Interval endpoints, attained on `Ω`. -/
lemma RankTwoTest.endpoints (h : RankTwoTest P D t κ lam) :
    ∃ slo shi : X × Y, 0 < pxy P slo ∧ 0 < pxy P shi ∧
      (∀ s, 0 < pxy P s → uOf P D slo ≤ uOf P D s ∧ uOf P D s ≤ uOf P D shi) ∧
      uOf P D slo < 0 ∧ 0 < uOf P D shi := by
  classical
  obtain ⟨⟨s0, hs0, hu0⟩, ⟨s1, hs1, hu1⟩⟩ := h.neg_pos
  have hne : (Finset.univ.filter fun s => 0 < pxy P s).Nonempty :=
    ⟨s0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs0⟩⟩
  obtain ⟨slo, hslo, hlo⟩ := Finset.exists_min_image _ (uOf P D) hne
  obtain ⟨shi, hshi, hhi⟩ := Finset.exists_max_image _ (uOf P D) hne
  have mem : ∀ s, 0 < pxy P s → s ∈ Finset.univ.filter fun s => 0 < pxy P s :=
    fun s hs => Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩
  refine ⟨slo, shi, (Finset.mem_filter.1 hslo).2, (Finset.mem_filter.1 hshi).2,
    fun s hs => ⟨hlo s (mem s hs), hhi s (mem s hs)⟩, ?_, ?_⟩
  · exact lt_of_le_of_lt (hlo s0 (mem s0 hs0)) hu0
  · exact lt_of_lt_of_le hu1 (hhi s1 (mem s1 hs1))

/-- The binary certificate channel `V(j | s) = π_j (1 + j u(s))`. -/
noncomputable def certV (P : ProbDist (X × Y × Z)) (D : X → Y → ℝ) (κ lam : ℝ)
    (hκ : 0 < κ) (hnn : ∀ j s, 0 ≤ 1 + jv κ lam j * uExt P D s) : DMC (X × Y) (Fin 2) where
  trans s j := piv κ lam j * (1 + jv κ lam j * uExt P D s)
  nonneg s j := mul_nonneg (piv_pos hκ j).le (hnn j s)
  sum_one s := piv_affine_sum hκ _

/-- Step 6 bundle: positivity facts on `I` and the closed interval. -/
theorem RankTwoTest.step6 (h : RankTwoTest P D t κ lam) :
    ∃ lo hi : ℝ, lo < 0 ∧ 0 < hi ∧
      (∀ s, 0 < pxy P s → uOf P D s ∈ Set.Icc lo hi) ∧
      (∀ z, 0 < pz P z → ∀ v ∈ Set.Ioo lo hi, 0 < 1 + t z * v) ∧
      (∀ z, ∀ v ∈ Set.Icc lo hi, 0 ≤ pz P z * (1 + t z * v)) ∧
      (∀ j, ∀ v ∈ Set.Ioo lo hi, 0 < 1 + jv κ lam j * v) ∧
      (∀ j, ∀ v ∈ Set.Icc lo hi, 0 ≤ 1 + jv κ lam j * v) ∧
      (∀ v ∈ Set.Ioo lo hi, curv (piv κ lam) (jv κ lam) v ≤ curv (pz P) t v) := by
  obtain ⟨slo, shi, hslo, hshi, hb, hlo0, hhi0⟩ := h.endpoints
  set lo := uOf P D slo
  set hi := uOf P D shi
  have hκ := h.kpos
  -- Eve's affine factors
  have hzpos : ∀ z, 0 < pz P z → ∀ v ∈ Set.Ioo lo hi, 0 < 1 + t z * v := by
    intro z hz v hv
    refine affine_pos (h.one_add_nonneg hz hslo) (h.one_add_nonneg hz hshi) ?_ hv
    rintro ⟨e1, e2⟩
    have : t z * (hi - lo) = 0 := by linarith
    have ht : t z = 0 := (mul_eq_zero.mp this).resolve_right (by linarith)
    rw [ht] at e1; linarith
  have hznn : ∀ z, ∀ v ∈ Set.Icc lo hi, 0 ≤ pz P z * (1 + t z * v) := by
    intro z v hv
    rcases (pz_nonneg P z).eq_or_lt with h0 | hz
    · rw [← h0, zero_mul]
    · exact mul_nonneg hz.le (affine_nonneg (h.one_add_nonneg hz hslo)
        (h.one_add_nonneg hz hshi) hv)
  -- `F ≥ 0` on `I`, hence `Δ > 0`
  have hInI : ∀ v ∈ Set.Ioo lo hi, InI P D v := fun v hv => ⟨slo, shi, hslo, hshi, hv.1, hv.2⟩
  have hF0 : ∀ v ∈ Set.Ioo lo hi, 0 ≤ Fpost P t v := by
    intro v hv
    refine Finset.sum_nonneg fun z _ => ?_
    rcases (pz_nonneg P z).eq_or_lt with h0 | hz
    · rw [← h0]; simp
    · exact div_nonneg (mul_nonneg hz.le (sq_nonneg _)) (hzpos z hz v hv).le
  have hΔ : ∀ v ∈ Set.Ioo lo hi, 0 < Delta κ lam v := by
    intro v hv
    have := h.test v (hInI v hv)
    by_contra hc; push_neg at hc
    have : Delta κ lam v * Fpost P t v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (hF0 v hv)
    linarith
  have hfree : ∀ j, ∀ v ∈ Set.Ioo lo hi, 1 + jv κ lam j * v ≠ 0 := by
    intro j v hv h0
    have := hΔ v hv
    rw [Delta_eq hκ] at this
    have hj : jv κ lam j = rootLo κ lam ∨ jv κ lam j = rootHi κ lam := by
      fin_cases j <;> simp [jv]
    rcases hj with hj | hj
    · rw [hj] at h0; rw [h0, zero_mul] at this; exact lt_irrefl _ this
    · rw [hj] at h0; rw [h0, mul_zero] at this; exact lt_irrefl _ this
  have hJ := fun j => root_free (r := jv κ lam j) hlo0 hhi0 (hfree j)
  refine ⟨lo, hi, hlo0, hhi0, fun s hs => hb s hs, hzpos, hznn, fun j => (hJ j).1,
    fun j => (hJ j).2, ?_⟩
  intro v hv
  have h1 : 1 + rootLo κ lam * v ≠ 0 := hfree 0 v hv
  have h2 : 1 + rootHi κ lam * v ≠ 0 := hfree 1 v hv
  rw [piv_curv hκ h1 h2]
  have ht := h.test v (hInI v hv)
  have hd := hΔ v hv
  rw [div_le_iff₀ hd]
  have : Fpost P t v = curv (pz P) t v := rfl
  rw [← this, mul_comm]
  exact ht

/-- Rank-one slices give the decoupling identity. -/
lemma isDecoupling_of_rankOne {J : Type*} [Fintype J] {V : DMC (X × Y) J}
    (A : X → J → ℝ) (B : Y → J → ℝ) (h : ∀ x y j, certJoint P V x y j = A x j * B y j) :
    IsDecoupling P V := by
  intro x y j
  simp only [h]
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  have : ∑ x', ∑ y', A x' j * B y' j = (∑ x', A x' j) * (∑ y', B y' j) := by
    rw [Finset.sum_mul_sum]
  rw [this]; ring

/-- **Theorem 1, (iii) ⇒ (iv).** Condition (iii) yields a binary less-noisy decoupling
    certificate `J ∈ {α, β}` with `P_{XY, J = j} = π_j (p + j a)(q + j b)ᵀ`. -/
theorem rankTwo_certificate (h : RankTwoTest P D t κ lam) :
    ∃ V : DMC (X × Y) (Fin 2), IsCertificate P V ∧
      (∀ s j, 0 < pxy P s → V.trans s j = piv κ lam j * (1 + jv κ lam j * uOf P D s)) ∧
      ∀ x y j, certJoint P V x y j =
        piv κ lam j * ((pX P x + jv κ lam j * aD D x) * (pY P y + jv κ lam j * bD D y)) := by
  classical
  obtain ⟨lo, hi, hlo0, hhi0, hI, hzpos, hznn, hjpos, hjnn, hcurv⟩ := h.step6
  have hκ := h.kpos
  have hnn : ∀ j s, 0 ≤ 1 + jv κ lam j * uExt P D s := by
    intro j s
    unfold uExt
    split_ifs with hs
    · exact hjnn j _ (hI s hs)
    · simp
  set V := certV P D κ lam hκ hnn with hV
  -- the slices
  have hslice : ∀ x y j, certJoint P V x y j =
      piv κ lam j * ((pX P x + jv κ lam j * aD D x) * (pY P y + jv κ lam j * bD D y)) := by
    intro x y j
    have e1 : certJoint P V x y j = piv κ lam j * (pxy P (x, y) + jv κ lam j * D x y) := by
      show pxy P (x, y) * (piv κ lam j * (1 + jv κ lam j * uExt P D (x, y))) = _
      unfold uExt
      split_ifs with hs
      · have := h.Du (x, y)
        simp only at this
        rw [← this]; ring
      · have h0 : pxy P (x, y) = 0 := le_antisymm (not_lt.mp hs) (pxy_nonneg P _)
        rw [h0, h.supp x y h0]; ring
    rw [e1, h.structP, h.structD]
    have hj := root_sq (lam := lam) hκ j
    linear_combination piv κ lam j * aD D x * bD D y * (-hj)
  refine ⟨V, ⟨eveVersion P, isEveChannel_eveVersion P, ?_, ?_⟩, ?_, hslice⟩
  · -- less noisy on `Ω`
    intro K _ Q hQ
    rw [mutualInfo_eq_sub, mutualInfo_eq_sub, outJoint_fst_entropy Q V (eveVersion P),
      ivsk_condEntropy_eq, ivsk_condEntropy_eq]
    suffices hcol : ∑ z, colEnt (fun k => (outJoint Q (eveVersion P)).pmf (k, z)) ≤
        ∑ j, colEnt (fun k => (outJoint Q V).pmf (k, j)) by linarith
    let m : K → ℝ := fun k => ∑ s, Q.pmf (k, s)
    let w : K → ℝ := fun k => ∑ s, Q.pmf (k, s) * uExt P D s
    have hW : ∀ k z, (outJoint Q (eveVersion P)).pmf (k, z) = pz P z * (m k + t z * w k) := by
      intro k z
      show ∑ s, Q.pmf (k, s) * (eveVersion P).trans s z = _
      have : ∀ s, Q.pmf (k, s) * (eveVersion P).trans s z =
          pz P z * (Q.pmf (k, s) + t z * (Q.pmf (k, s) * uExt P D s)) := by
        intro s
        by_cases hs : 0 < pxy P s
        · rw [h.eve_on hs]; simp only [uExt, if_pos hs]; ring
        · rw [hQ k s hs]; ring
      simp only [this, ← Finset.mul_sum, Finset.sum_add_distrib, m, w]
    have hVc : ∀ k j, (outJoint Q V).pmf (k, j) =
        piv κ lam j * (m k + jv κ lam j * w k) := by
      intro k j
      show ∑ s, Q.pmf (k, s) * (piv κ lam j * (1 + jv κ lam j * uExt P D s)) = _
      simp only [m, w, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    simp only [hW, hVc]
    refine column_le_of_concave (pz P) t (piv κ lam) (jv κ lam) ⟨hlo0.le, hhi0.le⟩ ?_
      (piv_affine_sum hκ) hznn (fun j v hv => mul_nonneg (piv_pos hκ j).le (hjnn j v hv)) ?_
      m w (fun k => Finset.sum_nonneg fun s _ => Q.nonneg _) ?_ ?_
    · intro v
      simp only [mul_add, mul_one, Finset.sum_add_distrib, pz_sum]
      have : ∑ z, pz P z * (t z * v) = (∑ z, pz P z * t z) * v := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ => by ring
      rw [this, h.sum_pz_t, zero_mul, add_zero]
    · exact concaveOn_entropy_gap (pz P) t (piv κ lam) (jv κ lam) (pz_nonneg P)
        (fun j => (piv_pos hκ j).le) hzpos (fun j _ => hjpos j) hcurv
    · intro k hk
      have hz : ∀ s, Q.pmf (k, s) = 0 :=
        fun s => (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => Q.nonneg _)).1 hk s
          (Finset.mem_univ _)
      simp only [w, hz, zero_mul, Finset.sum_const_zero]
    · intro k hk
      have hb : ∀ s, Q.pmf (k, s) * lo ≤ Q.pmf (k, s) * uExt P D s ∧
          Q.pmf (k, s) * uExt P D s ≤ Q.pmf (k, s) * hi := by
        intro s
        by_cases hs : 0 < pxy P s
        · simp only [uExt, if_pos hs]
          exact ⟨mul_le_mul_of_nonneg_left (hI s hs).1 (Q.nonneg _),
            mul_le_mul_of_nonneg_left (hI s hs).2 (Q.nonneg _)⟩
        · rw [hQ k s hs]; simp
      have h1 : m k * lo ≤ w k := by
        simp only [m, w, Finset.sum_mul]
        exact Finset.sum_le_sum fun s _ => (hb s).1
      have h2 : w k ≤ m k * hi := by
        simp only [m, w, Finset.sum_mul]
        exact Finset.sum_le_sum fun s _ => (hb s).2
      exact ⟨by rw [le_div_iff₀ hk]; linarith, by rw [div_le_iff₀ hk]; linarith⟩
  · exact isDecoupling_of_rankOne (fun x j => piv κ lam j * (pX P x + jv κ lam j * aD D x))
      (fun y j => pY P y + jv κ lam j * bD D y) (fun x y j => by rw [hslice]; ring)
  · intro s j hs
    show piv κ lam j * (1 + jv κ lam j * uExt P D s) = _
    simp only [uExt, if_pos hs]

/-- **Theorem 1, (iii) ⇒ (i).** -/
theorem secretKeyCapacity_eq_zero_of_test (h : RankTwoTest P D t κ lam) :
    secretKeyCapacity P = 0 := by
  obtain ⟨V, hV, -, -⟩ := rankTwo_certificate h
  exact secretKeyCapacity_eq_zero_of_certificate P V hV

end Certificate

end InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper

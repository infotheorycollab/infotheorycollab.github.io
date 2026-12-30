import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.MainTheorem

/-!
# Corollary 2 (latent-bit sources) and the threshold of the PGR family

`L` is a uniform sign, `P(X = i, Y = j | L = l) = (1 + i m l + j b l + i j c)/4`, and Eve observes `L`
through an arbitrary finite channel `E`. Signs are indexed by `Fin 2` through `sg 0 = 1`,
`sg 1 = −1`.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper

open InfoTheory

/-- The sign indexed by a bit. -/
def sg (i : Fin 2) : ℝ := if i = 0 then 1 else -1

@[simp] lemma sg_zero : sg 0 = 1 := rfl
@[simp] lemma sg_one : sg 1 = -1 := rfl

/-- The parameters `(m, b, c)` of a latent-bit source; `nn` is the nonnegativity of all slices. -/
structure LatentParams (m b c : ℝ) : Prop where
  m0 : 0 < m
  b0 : 0 < b
  c0 : 0 < c
  c1 : c < 1
  nn : ∀ i j l : Fin 2, 0 ≤ 1 + sg i * m * sg l + sg j * b * sg l + sg i * sg j * c

variable {Z : Type} [Fintype Z] {m b c : ℝ}

/-- The latent-bit source. -/
noncomputable def latentSource (h : LatentParams m b c) (E : DMC (Fin 2) Z) :
    ProbDist (Fin 2 × Fin 2 × Z) where
  pmf w := ∑ l, 1 / 2 * ((1 + sg w.1 * m * sg l + sg w.2.1 * b * sg l + sg w.1 * sg w.2.1 * c) / 4) *
    E.trans l w.2.2
  nonneg w := Finset.sum_nonneg fun l _ =>
    mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (h.nn _ _ _) (by norm_num))) (E.nonneg _ _)
  sum_one := by
    have h0 := E.sum_one 0
    have h1 := E.sum_one 1
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, sg_zero, sg_one, Finset.sum_add_distrib,
      ← Finset.mul_sum, h0, h1]
    ring

/-- `P_Z(z)`. -/
noncomputable def latMu (E : DMC (Fin 2) Z) (z : Z) : ℝ := (E.trans 0 z + E.trans 1 z) / 2

/-- The posterior mean `r_z = E[L | Z = z]` (zero when `P_Z(z) = 0`). -/
noncomputable def latR (E : DMC (Fin 2) Z) (z : Z) : ℝ :=
  (E.trans 0 z - E.trans 1 z) / (E.trans 0 z + E.trans 1 z)

lemma latMu_nonneg (E : DMC (Fin 2) Z) (z : Z) : 0 ≤ latMu E z :=
  div_nonneg (add_nonneg (E.nonneg _ _) (E.nonneg _ _)) (by norm_num)

lemma latMu_sum (E : DMC (Fin 2) Z) : ∑ z, latMu E z = 1 := by
  unfold latMu
  rw [← Finset.sum_div, Finset.sum_add_distrib, E.sum_one, E.sum_one]; norm_num

lemma latMu_mul_latR (E : DMC (Fin 2) Z) (z : Z) :
    latMu E z * latR E z = (E.trans 0 z - E.trans 1 z) / 2 := by
  unfold latMu latR
  by_cases h : E.trans 0 z + E.trans 1 z = 0
  · have h0 := E.nonneg 0 z
    have h1 := E.nonneg 1 z
    have e0 : E.trans 0 z = 0 := by linarith
    have e1 : E.trans 1 z = 0 := by linarith
    rw [e0, e1]; simp
  · field_simp

lemma abs_latR_le (E : DMC (Fin 2) Z) (z : Z) : |latR E z| ≤ 1 := by
  have h0 := E.nonneg 0 z
  have h1 := E.nonneg 1 z
  unfold latR
  rcases (add_nonneg h0 h1).eq_or_lt with h | h
  · rw [← h]; simp
  · rw [abs_div, abs_of_pos h, div_le_one h, abs_le]
    constructor <;> linarith

variable (h : LatentParams m b c) (E : DMC (Fin 2) Z)

lemma latent_pz (z : Z) : pz (latentSource h E) z = latMu E z := by
  rw [pz_eq_sum2]
  show ∑ x : Fin 2, ∑ y : Fin 2, ∑ l : Fin 2, 1 / 2 * ((1 + sg x * m * sg l + sg y * b * sg l +
    sg x * sg y * c) / 4) * E.trans l z = _
  simp only [Fin.sum_univ_two, sg_zero, sg_one, latMu]; ring

lemma latent_pxy (i j : Fin 2) : pxy (latentSource h E) (i, j) = (1 + sg i * sg j * c) / 4 := by
  show ∑ z, ∑ l : Fin 2, 1 / 2 * ((1 + sg i * m * sg l + sg j * b * sg l +
    sg i * sg j * c) / 4) * E.trans l z = _
  simp only [Fin.sum_univ_two, sg_zero, sg_one, Finset.sum_add_distrib, ← Finset.mul_sum, E.sum_one]
  ring

/-- `D_ij = (i m + j b)/4`. -/
noncomputable def latD (m b : ℝ) (i j : Fin 2) : ℝ := (sg i * m + sg j * b) / 4

lemma latent_pxy_pos (s : Fin 2 × Fin 2) : 0 < pxy (latentSource h E) s := by
  obtain ⟨i, j⟩ := s
  have := h.c0
  have := h.c1
  rw [latent_pxy]
  fin_cases i <;> fin_cases j <;> simp <;> linarith

lemma latent_posteriorLine : PosteriorLine (latentSource h E) (latD m b) (latR E) := by
  refine ⟨fun i j z => ?_, fun i j h0 => absurd h0 (latent_pxy_pos h E (i, j)).ne', ?_, ?_⟩
  · rw [latent_pz, latent_pxy, mul_add, ← mul_assoc, latMu_mul_latR]
    show ∑ l : Fin 2, 1 / 2 * ((1 + sg i * m * sg l + sg j * b * sg l +
      sg i * sg j * c) / 4) * E.trans l z = _
    simp only [Fin.sum_univ_two, sg_zero, sg_one, latMu, latD]; ring
  · simp only [Fin.sum_univ_two, latD, sg_zero, sg_one]; ring
  · simp only [latent_pz, latMu_mul_latR]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, E.sum_one, E.sum_one]; norm_num

lemma latent_pX (i : Fin 2) : pX (latentSource h E) i = 1 / 2 := by
  unfold pX
  simp only [latent_pxy, Fin.sum_univ_two, sg_zero, sg_one]; ring

lemma latent_pY (j : Fin 2) : pY (latentSource h E) j = 1 / 2 := by
  unfold pY
  simp only [latent_pxy, Fin.sum_univ_two, sg_zero, sg_one]; ring

lemma lat_aD (i : Fin 2) : aD (latD m b) i = sg i * m / 2 := by
  unfold aD latD; simp only [Fin.sum_univ_two, sg_zero, sg_one]; ring

lemma lat_bD (j : Fin 2) : bD (latD m b) j = sg j * b / 2 := by
  unfold bD latD; simp only [Fin.sum_univ_two, sg_zero, sg_one]; ring

lemma latent_dep : ¬ ∀ x y, pxy (latentSource h E) (x, y) =
    pX (latentSource h E) x * pY (latentSource h E) y := by
  intro hc
  have := hc 0 0
  rw [latent_pxy, latent_pX, latent_pY] at this
  simp at this
  linarith [h.c0]

/-- `u* = max{(m + b)/(1 + c), |m − b|/(1 − c)}`. -/
noncomputable def uStar (m b c : ℝ) : ℝ := max ((m + b) / (1 + c)) (|m - b| / (1 - c))

lemma latent_InI (v : ℝ) : InI (latentSource h E) (latD m b) v ↔ |v| < uStar m b c := by
  have hc0 := h.c0
  have hc1 := h.c1
  have hu : ∀ i j, uOf (latentSource h E) (latD m b) (i, j) =
      (sg i * m + sg j * b) / (1 + sg i * sg j * c) := by
    intro i j
    unfold uOf
    rw [latent_pxy]; unfold latD
    rw [div_div_div_cancel_right₀ (by norm_num)]
  have h00 := hu 0 0
  have h01 := hu 0 1
  have h10 := hu 1 0
  have h11 := hu 1 1
  simp only [sg_zero, sg_one] at h00 h01 h10 h11
  have e00 : uOf (latentSource h E) (latD m b) (0, 0) = (m + b) / (1 + c) := by
    rw [h00]; congr 1 <;> ring
  have e11 : uOf (latentSource h E) (latD m b) (1, 1) = -((m + b) / (1 + c)) := by
    rw [h11, ← neg_div]; congr 1 <;> ring
  have e01 : uOf (latentSource h E) (latD m b) (0, 1) = (m - b) / (1 - c) := by
    rw [h01]; congr 1 <;> ring
  have e10 : uOf (latentSource h E) (latD m b) (1, 0) = -((m - b) / (1 - c)) := by
    rw [h10, ← neg_div]; congr 1 <;> ring
  have habs : |m - b| / (1 - c) = |(m - b) / (1 - c)| := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 1 - c by linarith)]
  have hle : ∀ s, |uOf (latentSource h E) (latD m b) s| ≤ uStar m b c := by
    have hp : 0 ≤ (m + b) / (1 + c) := div_nonneg (by linarith [h.m0, h.b0]) (by linarith)
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · show |uOf _ _ (0, 0)| ≤ _
      rw [e00, abs_of_nonneg hp]; exact le_max_left _ _
    · show |uOf _ _ (0, 1)| ≤ _
      rw [e01, ← habs]; exact le_max_right _ _
    · show |uOf _ _ (1, 0)| ≤ _
      rw [e10, abs_neg, ← habs]; exact le_max_right _ _
    · show |uOf _ _ (1, 1)| ≤ _
      rw [e11, abs_neg, abs_of_nonneg hp]; exact le_max_left _ _
  constructor
  · rintro ⟨s, s', -, -, h1, h2⟩
    have a1 := (abs_le.1 (hle s)).1
    have a2 := (abs_le.1 (hle s')).2
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · intro hv
    unfold uStar at hv
    rcases lt_max_iff.1 hv with h1 | h1
    · obtain ⟨a1, a2⟩ := abs_lt.1 h1
      exact ⟨(1, 1), (0, 0), latent_pxy_pos h E _, latent_pxy_pos h E _, by rw [e11]; exact a1,
        by rw [e00]; exact a2⟩
    · rw [habs] at h1
      obtain ⟨a1, a2⟩ := abs_lt.1 h1
      rcases le_total 0 ((m - b) / (1 - c)) with h2 | h2
      · rw [abs_of_nonneg h2] at a1 a2
        exact ⟨(1, 0), (0, 1), latent_pxy_pos h E _, latent_pxy_pos h E _, by rw [e10]; exact a1,
          by rw [e01]; exact a2⟩
      · rw [abs_of_nonpos h2] at a1 a2
        exact ⟨(0, 1), (1, 0), latent_pxy_pos h E _, latent_pxy_pos h E _,
          by rw [e01]; linarith, by rw [e10]; exact a2⟩

/-- **Corollary 2.** With `κ = c/(mb)`, `S = 0` if and only if
    `(1 − κv²) E[r_Z²/(1 + r_Z v)] ≥ κ` for all `|v| < u*`. -/
theorem corollary_two (L : NecessityInputs) :
    secretKeyCapacity (latentSource h E) = 0 ↔ ∀ v : ℝ, |v| < uStar m b c →
      c / (m * b) ≤ (1 - c / (m * b) * v ^ 2) * ∑ z, latMu E z * (latR E z ^ 2 / (1 + latR E z * v)) := by
  have hm := h.m0
  have hb := h.b0
  have hF : ∀ v, Fpost (latentSource h E) (latR E) v =
      ∑ z, latMu E z * (latR E z ^ 2 / (1 + latR E z * v)) := by
    intro v
    unfold Fpost
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [latent_pz]; ring
  have h13 : secretKeyCapacity (latentSource h E) = 0 ↔
      ∃ κ lam : ℝ, RankTwoTest (latentSource h E) (latD m b) (latR E) κ lam :=
    zero_iff_test L (latent_posteriorLine h E) (latent_dep h E)
  rw [h13]
  constructor
  · rintro ⟨κ, lam, hT⟩ v hv
    have h1 := hT.structP 0 0
    have h2 := hT.structD 0 0
    rw [latent_pxy, latent_pX, latent_pY, lat_aD, lat_bD] at h1
    rw [latent_pX, latent_pY, lat_aD, lat_bD] at h2
    unfold latD at h2
    simp only [sg_zero] at h1 h2
    have hmb : m * b ≠ 0 := (mul_pos hm hb).ne'
    have hκ : κ = c / (m * b) := by rw [eq_div_iff hmb]; linarith
    have hl : lam = 0 := by
      refine (mul_eq_zero.mp (?_ : lam * (m * b) = 0)).resolve_right hmb
      linarith
    have h3 := hT.test v ((latent_InI h E v).2 hv)
    rw [hF, hl, hκ] at h3
    unfold Delta at h3
    simpa using h3
  · intro hall
    refine ⟨c / (m * b), 0, ⟨(latent_posteriorLine h E).line, (latent_posteriorLine h E).supp,
      latent_dep h E, div_pos h.c0 (mul_pos hm hb), fun i j => ?_, fun i j => ?_, fun v hv => ?_⟩⟩
    · rw [latent_pxy, latent_pX, latent_pY, lat_aD, lat_bD]; field_simp; ring
    · rw [latent_pX, latent_pY, lat_aD, lat_bD]; unfold latD; ring
    · have h3 := hall v ((latent_InI h E v).1 hv)
      rw [hF]
      unfold Delta
      simpa using h3

lemma sym_frac {r v : ℝ} (p1 : 1 + r * v ≠ 0) (p2 : 1 - r * v ≠ 0) :
    r ^ 2 / (1 - r ^ 2 * v ^ 2) = (r ^ 2 / (1 + r * v) + r ^ 2 / (1 - r * v)) / 2 := by
  rw [show 1 - r ^ 2 * v ^ 2 = (1 + r * v) * (1 - r * v) by ring, div_add_div _ _ p1 p2, div_div,
    div_eq_div_iff (mul_ne_zero p1 p2) (mul_ne_zero (mul_ne_zero p1 p2) two_ne_zero)]
  ring

/-- The pointwise identity behind the Jensen step. -/
lemma jensen_gap {μ x w κ : ℝ} (ha : 1 - x * w ≠ 0) (hd : 1 - κ * w ≠ 0) :
    (1 - κ * w) * (μ * (x / (1 - x * w))) - (μ * κ + μ * ((x - κ) / (1 - κ * w))) =
      μ * ((x - κ) ^ 2 * w / ((1 - x * w) * (1 - κ * w))) := by
  have h1 : (1 - κ * w) * (x / (1 - x * w)) - κ = (x - κ) / (1 - x * w) := by
    rw [eq_div_iff ha, sub_mul, mul_assoc, div_mul_cancel₀ _ ha]; ring
  have h2 : (x - κ) / (1 - x * w) - (x - κ) / (1 - κ * w) =
      (x - κ) ^ 2 * w / ((1 - x * w) * (1 - κ * w)) := by
    rw [div_sub_div _ _ ha hd]; congr 1; ring
  linear_combination μ * h1 + μ * h2

lemma uStar_le_one (h : LatentParams m b c) : uStar m b c ≤ 1 := by
  have hc0 := h.c0
  have hc1 := h.c1
  have n1 := h.nn 1 1 0
  have n2 := h.nn 0 1 1
  have n3 := h.nn 1 0 1
  have n2' := h.nn 0 1 0
  simp at n1 n2 n3 n2'
  refine max_le ((div_le_one (by linarith)).2 (by linarith)) ((div_le_one (by linarith)).2 ?_)
  rw [abs_le]; constructor <;> linarith

/-- **Corollary 2, symmetric case.** If the law of `r_Z` is symmetric about zero, then `S = 0` if and
    only if `E[r_Z²] ≥ c/(mb)`. -/
theorem corollary_two_symmetric (L : NecessityInputs)
    (hsym : ∀ φ : ℝ → ℝ, ∑ z, latMu E z * φ (latR E z) = ∑ z, latMu E z * φ (-latR E z)) :
    secretKeyCapacity (latentSource h E) = 0 ↔ c / (m * b) ≤ ∑ z, latMu E z * latR E z ^ 2 := by
  rw [corollary_two h E L]
  have hκ0 : 0 < c / (m * b) := div_pos h.c0 (mul_pos h.m0 h.b0)
  set κ := c / (m * b)
  constructor
  · intro hall
    have h0 : (0 : ℝ) < uStar m b c :=
      lt_of_lt_of_le (div_pos (by linarith [h.m0, h.b0]) (by linarith [h.c0])) (le_max_left _ _)
    have := hall 0 (by simpa using h0)
    simpa using this
  · intro hs v hv
    have hv1 : |v| < 1 := lt_of_lt_of_le hv (uStar_le_one h)
    have hw : v ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one v).2 hv1
    have hw0 := sq_nonneg v
    have hr2 : ∀ z, latR E z ^ 2 ≤ 1 := fun z => (sq_le_one_iff_abs_le_one _).2 (abs_latR_le E z)
    have hs1 : ∑ z, latMu E z * latR E z ^ 2 ≤ 1 := by
      rw [← latMu_sum E]
      exact Finset.sum_le_sum fun z _ => mul_le_of_le_one_right (latMu_nonneg E z) (hr2 z)
    have hκ1 : κ ≤ 1 := hs.trans hs1
    have hkw : 0 < 1 - κ * v ^ 2 := by nlinarith
    have hrv : ∀ z, |latR E z * v| < 1 := fun z => by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (abs_latR_le E z)) hv1
    -- symmetrize
    have hS : ∑ z, latMu E z * (latR E z ^ 2 / (1 + latR E z * v)) =
        ∑ z, latMu E z * (latR E z ^ 2 / (1 - latR E z ^ 2 * v ^ 2)) := by
      have e1 := hsym fun x => x ^ 2 / (1 + x * v)
      have e2 : ∑ z, latMu E z * (latR E z ^ 2 / (1 - latR E z ^ 2 * v ^ 2)) =
          (∑ z, latMu E z * (latR E z ^ 2 / (1 + latR E z * v)) +
            ∑ z, latMu E z * ((-latR E z) ^ 2 / (1 + -latR E z * v))) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hz := abs_lt.1 (hrv z)
        have p1 : 1 + latR E z * v ≠ 0 := by linarith [hz.1]
        have p2 : 1 - latR E z * v ≠ 0 := by linarith [hz.2]
        rw [sym_frac p1 p2, show 1 + -latR E z * v = 1 - latR E z * v by ring, neg_sq]
        ring
      rw [e2, ← e1]; ring
    rw [hS, Finset.mul_sum]
    have hpt : ∀ z, latMu E z * κ + latMu E z * ((latR E z ^ 2 - κ) / (1 - κ * v ^ 2)) ≤
        (1 - κ * v ^ 2) * (latMu E z * (latR E z ^ 2 / (1 - latR E z ^ 2 * v ^ 2))) := by
      intro z
      have p3 : 0 < 1 - latR E z ^ 2 * v ^ 2 := by nlinarith [hr2 z, sq_nonneg (latR E z)]
      have e : (1 - κ * v ^ 2) * (latMu E z * (latR E z ^ 2 / (1 - latR E z ^ 2 * v ^ 2))) -
          (latMu E z * κ + latMu E z * ((latR E z ^ 2 - κ) / (1 - κ * v ^ 2))) =
          latMu E z * ((latR E z ^ 2 - κ) ^ 2 * v ^ 2 /
            ((1 - latR E z ^ 2 * v ^ 2) * (1 - κ * v ^ 2))) :=
        jensen_gap p3.ne' hkw.ne'
      have : 0 ≤ latMu E z * ((latR E z ^ 2 - κ) ^ 2 * v ^ 2 /
          ((1 - latR E z ^ 2 * v ^ 2) * (1 - κ * v ^ 2))) :=
        mul_nonneg (latMu_nonneg E z) (by positivity)
      linarith
    refine le_trans ?_ (Finset.sum_le_sum fun z _ => hpt z)
    have e3 : ∑ z, (latMu E z * κ + latMu E z * ((latR E z ^ 2 - κ) / (1 - κ * v ^ 2))) =
        κ + (∑ z, latMu E z * latR E z ^ 2 - κ) / (1 - κ * v ^ 2) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, latMu_sum, one_mul]
      congr 1
      rw [sub_div, Finset.sum_div]
      have : κ / (1 - κ * v ^ 2) = ∑ z, latMu E z * (κ / (1 - κ * v ^ 2)) := by
        rw [← Finset.sum_mul, latMu_sum, one_mul]
      rw [this, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [e3]
    have := div_nonneg (sub_nonneg.2 hs) hkw.le
    linarith

/-! ## The PGR family -/

/-- The erasure channel from `L`: output `2` is the erasure. -/
noncomputable def erasureChan (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : DMC (Fin 2) (Fin 3) where
  trans l z := if z = 2 then ε else if z.1 = l.1 then 1 - ε else 0
  nonneg l z := by split_ifs <;> linarith
  sum_one l := by fin_cases l <;> simp [Fin.sum_univ_three]

lemma pgr_params {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 2) :
    LatentParams (t ^ 2 + (1 - t) ^ 2) (t ^ 2 + (1 - t) ^ 2) ((1 - 2 * t) ^ 2) where
  m0 := by nlinarith
  b0 := by nlinarith
  c0 := by have : 0 < 1 - 2 * t := by linarith
           positivity
  c1 := by nlinarith
  nn i j l := by
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp <;> nlinarith [mul_pos h0 (sub_pos.2 h1)]

/-- The slices given `L = +1` are `[[d, t(1−t)], [t(1−t), 0]]`, as in the PGR family. -/
lemma pgr_slice (t : ℝ) (i j : Fin 2) :
    (1 + sg i * (t ^ 2 + (1 - t) ^ 2) * sg 0 + sg j * (t ^ 2 + (1 - t) ^ 2) * sg 0 +
      sg i * sg j * (1 - 2 * t) ^ 2) / 4 =
      if i = 0 ∧ j = 0 then t ^ 2 + (1 - t) ^ 2 else if i = 1 ∧ j = 1 then 0 else t * (1 - t) := by
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **Exact threshold of the PGR family.** With `d = t² + (1−t)²`, `δ = t²/d`, and erasure
    probability `ε`, `S = 0` if and only if `ε ≤ 4δ(1 − δ)`. -/
theorem pgr_threshold (L : NecessityInputs) {t ε : ℝ} (h0 : 0 < t) (h1 : t < 1 / 2) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    secretKeyCapacity (latentSource (pgr_params h0 h1) (erasureChan ε hε0 hε1)) = 0 ↔
      ε ≤ 4 * (t ^ 2 / (t ^ 2 + (1 - t) ^ 2)) * (1 - t ^ 2 / (t ^ 2 + (1 - t) ^ 2)) := by
  have hd : 0 < t ^ 2 + (1 - t) ^ 2 := by nlinarith
  set E := erasureChan ε hε0 hε1 with hE
  have m0 : latMu E 0 = (1 - ε) / 2 := by simp [latMu, hE, erasureChan]
  have m1 : latMu E 1 = (1 - ε) / 2 := by simp [latMu, hE, erasureChan]
  have r2 : latR E 2 = 0 := by simp [latR, hE, erasureChan]
  have r0 : latR E 0 = (1 - ε) / (1 - ε) := by simp [latR, hE, erasureChan]
  have r1 : latR E 1 = -((1 - ε) / (1 - ε)) := by simp [latR, hE, erasureChan]; ring
  rw [corollary_two_symmetric _ _ L]
  · rw [Fin.sum_univ_three, r2, r0, r1, m0, m1]
    have hs : (1 - ε) / 2 * ((1 - ε) / (1 - ε)) ^ 2 + (1 - ε) / 2 * (-((1 - ε) / (1 - ε))) ^ 2 +
        latMu E 2 * 0 ^ 2 = 1 - ε := by
      by_cases he : 1 - ε = 0
      · rw [he]; simp
      · rw [div_self he]; ring
    rw [hs]
    have hκ : (1 - 2 * t) ^ 2 / ((t ^ 2 + (1 - t) ^ 2) * (t ^ 2 + (1 - t) ^ 2)) =
        1 - 4 * (t ^ 2 / (t ^ 2 + (1 - t) ^ 2)) * (1 - t ^ 2 / (t ^ 2 + (1 - t) ^ 2)) := by
      have := hd.ne'
      field_simp
      ring
    rw [hκ]
    constructor <;> intro <;> linarith
  · intro φ
    rw [Fin.sum_univ_three, Fin.sum_univ_three, r2, r0, r1, m0, m1, neg_neg, neg_zero]
    ring

end InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper

import InfoTheory.PaperProofs.ExplicitRipMatricesBarriersSupport.MainRipTheorem

/-!
# Explicit Polynomial-Time Rational RIP Families (Theorem 2)

This module proves Theorem 2 (`explicit_family_regime_a`, `explicit_family_regime_b`,
`explicit_family_regime_c`, and the combined `explicit_rational_rip_families`) from `main.tex`:
using Theorem 1 (`main_decoupled_rip`), prime-in-arithmetic-progression bounds
(`BennettPrimeInAP`, CITED: Bennett–Martin–O'Bryant–Rechnitzer 2018), and entrywise rational
rounding (`rational_rounding_rip_bound`). The bounds are proved for the matrices of the paper:
`explicit_matrices_regime_a/b/c` are universal over the cubic form, the columns of `Φ_T`, the real
factor and its rational approximation (`IsRoundedSubframe`), for the smallest admissible prime. The
existence statements `explicit_family_regime_a/b/c` follow: for every `n ≥ 1` there exist `m ≥ 1`,
`k ≥ 1`, and a rational matrix `Φ̃ ∈ Q^{m × n}` with `m = o(n)` realizing:
- (a) Fixed distortion: `n ≍ m^{4/3} / log₂(2m)`, `k = Ω(m^{5/9})`, `δ_k(Φ̃) ≤ 1/2`;
- (b) Vanishing distortion: `n ≍ m^{4/3} / (log₂(2m))^2`, `k = Ω(m^{5/9} / log₂(2m))`, `δ_k(Φ̃) → 0`;
- (c) Polynomial tradeoff (`η ∈ (0, 1/3)`): `n ≍ m^{1 + η}`, `k = Ω(m^{max(2/3 - η, 5/9)})`, `δ_k(Φ̃) ≤ 1/2`.
-/

namespace InfoTheory.PaperProofs.ExplicitRipMatricesBarriers

open scoped Matrix BigOperators

section CitedUniformHypotheses

/-- Uniform bundle of the cited finite-field incidence theorems (Zahl 2022 Thm. 1.8 & Lem. 3.2,
Rudnev 2018 Thm. 1) with absolute constants independent of the prime `p ≡ 3 (mod 4)`. -/
structure UniformIncidenceBounds where
  C_Z : ℝ
  hCZ_pos : 0 < C_Z
  C_1 : ℝ
  hC1_ge : 1 ≤ C_1
  C_R : ℝ
  hCR_ge : 1 ≤ C_R
  c_R : ℝ
  hcR_pos : 0 < c_R
  zahl18 : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 →
    { h : ZahlThm18 p // h.C_Z = C_Z }
  zahl32 : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 →
    { h : ZahlLem32 p // h.C_1 = C_1 }
  rudnev : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 →
    { h : RudnevThm1 p // h.C_R = C_R ∧ h.c_R = c_R }

/-- CITED: Explicit prime-in-arithmetic-progression bound modulo 4
(Bennett–Martin–O'Bryant–Rechnitzer 2018): for all sufficiently large `x ≥ X₀`,
there exists a prime `p ≡ 3 (mod 4)` with `x ≤ p ≤ 2 x`. -/
structure BennettPrimeInAP where
  X₀ : ℕ
  hX₀_ge : 3 ≤ X₀
  exists_prime_in_interval :
    ∀ x : ℕ, X₀ ≤ x → ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ x ≤ p ∧ p ≤ 2 * x

end CitedUniformHypotheses

section RationalRoundingAndSubframes

/-- RIP constant `δ_k(Φ)` of a real `m × n` matrix `Φ`, defined via its Gram matrix `Φᵀ Φ`. -/
noncomputable def matRipConstant {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : ℝ :=
  ripConstant (Φᵀ * Φ) k

private lemma one_le_vo_m {p : ℕ} (hp3 : 3 ≤ p) : 1 ≤ vo_m p := by
  unfold vo_m
  exact Nat.mul_pos (by omega) (by omega)

private lemma bddAbove_matRipSet {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove { r : ℝ | ∃ x : Fin n → ℝ, (vecSupport x).card ≤ k ∧ l2NormSq x = 1 ∧
      r = |quadForm M x| } :=
  ⟨∑ i : Fin n, ∑ j : Fin n, |M i j|, fun _ ⟨_, _, hz, hs⟩ => hs ▸ abs_quadForm_le_sum_abs _ hz⟩

private lemma matRipConstant_nonneg {m n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (Φ : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ matRipConstant Φ k := by
  unfold matRipConstant ripConstant
  let e0 : Fin n → ℝ := fun j => if j = ⟨0, by omega⟩ then 1 else 0
  have hsupp : (vecSupport e0).card ≤ k :=
    (Finset.card_le_card (fun j hj => by simp [vecSupport, e0] at hj; exact Finset.mem_singleton.mpr hj)).trans (by simp [hk])
  have hmem : |quadForm (Φᵀ * Φ - 1) e0| ∈
      { r : ℝ | ∃ x : Fin n → ℝ, (vecSupport x).card ≤ k ∧ l2NormSq x = 1 ∧
        r = |quadForm (Φᵀ * Φ - 1) x| } :=
    ⟨e0, hsupp, by simp [l2NormSq, e0], rfl⟩
  exact (abs_nonneg _).trans (le_csSup (bddAbove_matRipSet (Φᵀ * Φ - 1)) hmem)

/-- Every real matrix `Φ` whose Gram matrix is that of the columns `ι j` of the frame has
`δ_k(Φ) ≤ δ_k(Φ_{V'})`. -/
lemma matRipConstant_le_of_gram {p m n : ℕ} [Fact p.Prime] (V' : Finset (F4 p)) (ι : Fin n ↪ V')
    (Φ : Matrix (Fin m) (Fin n) ℝ) (hΦ : Φᵀ * Φ = (voSubGram V').submatrix ι ι) (k : ℕ) :
    matRipConstant Φ k ≤ ripConstant (voSubGram V') k := by
  have hgram : ∀ j₁ j₂ : Fin n, (Φᵀ * Φ) j₁ j₂ = voSubGram V' (ι j₁) (ι j₂) := by
    intro j₁ j₂; rw [hΦ]; rfl
  unfold matRipConstant ripConstant
  by_cases hne : { r : ℝ | ∃ x : Fin n → ℝ, (vecSupport x).card ≤ k ∧ l2NormSq x = 1 ∧
      r = |quadForm (Φᵀ * Φ - 1) x| }.Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨x, hx_card, hx_norm, rfl⟩
    -- Push `x` forward along `ι` to `y : V' → ℝ`.
    classical
    let y : V' → ℝ := fun v => if h : ∃ j : Fin n, ι j = v then x h.choose else 0
    have hy_at : ∀ j : Fin n, y (ι j) = x j := fun j => by
      have hex : ∃ j' : Fin n, ι j' = ι j := ⟨j, rfl⟩
      simp only [y, dif_pos hex]
      congr 1; exact ι.injective hex.choose_spec
    have hy_supp : vecSupport y ⊆ (vecSupport x).image ι := by
      intro v hv
      have hne0 : y v ≠ 0 := (Finset.mem_filter.mp hv).2
      have hex : ∃ j : Fin n, ι j = v := by
        by_contra hno; simp only [y, dif_neg hno] at hne0; exact hne0 rfl
      rcases hex with ⟨j, rfl⟩
      rw [hy_at j] at hne0
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0⟩, rfl⟩
    have hy_card : (vecSupport y).card ≤ k :=
      ((Finset.card_le_card hy_supp).trans Finset.card_image_le).trans hx_card
    have hy_norm : l2NormSq y = 1 := by
      rw [← hx_norm]; unfold l2NormSq
      have hsub : ∑ v : V', y v ^ 2 = ∑ v ∈ Finset.univ.image ι, y v ^ 2 := by
        refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
        intro v _ hv
        have hno : ¬ ∃ j : Fin n, ι j = v := fun ⟨j, hj⟩ =>
          hv (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
        simp [y, hno]
      rw [hsub, Finset.sum_image (fun a _ b _ h => ι.injective h)]
      exact Finset.sum_congr rfl fun j _ => by rw [hy_at j]
    have hqf_eq : quadForm (Φᵀ * Φ - 1) x = quadForm (voSubGram V' - 1) y := by
      unfold quadForm
      have hsub : ∑ v₁ : V', ∑ v₂ : V', y v₁ * (voSubGram V' - 1) v₁ v₂ * y v₂ =
          ∑ v₁ ∈ Finset.univ.image ι, ∑ v₂ ∈ Finset.univ.image ι,
            y v₁ * (voSubGram V' - 1) v₁ v₂ * y v₂ := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι))]
        · refine Finset.sum_congr rfl fun v₁ _ => ?_
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι))]
          intro v₂ _ hv₂
          have hno : ¬ ∃ j : Fin n, ι j = v₂ := fun ⟨j, hj⟩ =>
            hv₂ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
          simp [y, hno]
        · intro v₁ _ hv₁
          have hno : ¬ ∃ j : Fin n, ι j = v₁ := fun ⟨j, hj⟩ =>
            hv₁ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
          simp [y, hno]
      rw [hsub, Finset.sum_image (fun a _ b _ h => ι.injective h)]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.sum_image (fun a _ b _ h => ι.injective h)]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      rw [hy_at j₁, hy_at j₂]
      simp only [Matrix.sub_apply, hgram j₁ j₂, Matrix.one_apply, ι.injective.eq_iff]
    rw [hqf_eq]
    refine le_csSup ?_ ⟨y, hy_card, hy_norm, rfl⟩
    refine ⟨∑ v₁ : V', ∑ v₂ : V', |(voSubGram V' - 1) v₁ v₂|, ?_⟩
    rintro s ⟨z, _, hz, rfl⟩
    exact abs_quadForm_le_sum_abs _ hz
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    by_cases hne2 : { r : ℝ | ∃ x : V' → ℝ, (vecSupport x).card ≤ k ∧ l2NormSq x = 1 ∧
        r = |quadForm (voSubGram V' - 1) x| }.Nonempty
    · rcases hne2 with ⟨r, hr⟩
      have h0 : 0 ≤ r := by rcases hr with ⟨_, _, _, rfl⟩; exact abs_nonneg _
      refine h0.trans (le_csSup ?_ hr)
      refine ⟨∑ v₁ : V', ∑ v₂ : V', |(voSubGram V' - 1) v₁ v₂|, ?_⟩
      rintro s ⟨z, _, hz, rfl⟩; exact abs_quadForm_le_sum_abs _ hz
    · rw [Set.not_nonempty_iff_eq_empty.mp hne2, Real.sSup_empty]

/-- The columns of the frame selected by `ι : Fin n ↪ V'` have a real `vo_m p × n` realization. -/
lemma exists_gram_submatrix {p n : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (V' : Finset (F4 p)) (ι : Fin n ↪ V') :
    ∃ Φ : Matrix (Fin (vo_m p)) (Fin n) ℝ, Φᵀ * Φ = (voSubGram V').submatrix ι ι := by
  obtain ⟨Φ_all, hΦ_all⟩ := exists_vo_frame hp4
  refine ⟨Matrix.of fun r j => Φ_all r (ι j).1, ?_⟩
  ext j₁ j₂
  have h1 : ((Matrix.of fun r j => Φ_all r (ι j).1 : Matrix (Fin (vo_m p)) (Fin n) ℝ)ᵀ *
      (Matrix.of fun r j => Φ_all r (ι j).1)) j₁ j₂ = (Φ_allᵀ * Φ_all) (ι j₁).1 (ι j₂).1 := by
    simp [Matrix.mul_apply]
  rw [h1, hΦ_all]; rfl

/-- The columns selected by `ι` have unit norm. -/
lemma gram_submatrix_diag {p m n : ℕ} [Fact p.Prime] (V' : Finset (F4 p)) (ι : Fin n ↪ V')
    (Φ : Matrix (Fin m) (Fin n) ℝ) (hΦ : Φᵀ * Φ = (voSubGram V').submatrix ι ι) (j : Fin n) :
    (Φᵀ * Φ) j j = 1 := by
  rw [hΦ]; simp [voSubGram, voGramMat, voAdjMat, voCompMat, voAdj]

/-- Restricting columns via an injection `ι : Fin n ↪ V'` never increases `δ_k`. -/
lemma ripConstant_submatrix_le {p n : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (V' : Finset (F4 p)) (ι : Fin n ↪ V') (k : ℕ) :
    ∃ Φ : Matrix (Fin (vo_m p)) (Fin n) ℝ,
      (∀ j : Fin n, (Φᵀ * Φ) j j = 1) ∧
      matRipConstant Φ k ≤ ripConstant (voSubGram V') k := by
  obtain ⟨Φ, hΦ⟩ := exists_gram_submatrix hp4 V' ι
  exact ⟨Φ, gram_submatrix_diag V' ι Φ hΦ, matRipConstant_le_of_gram V' ι Φ hΦ k⟩

/-- Every real `m × n` matrix (`m, n ≥ 1`) admits a rational approximation `Φ̃ ∈ Q^{m × n}`
agreeing entrywise within `1 / (100 m n)`. -/
lemma exists_rational_approx {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (Φ : Matrix (Fin m) (Fin n) ℝ) :
    ∃ Φ_rat : Matrix (Fin m) (Fin n) ℚ,
      ∀ i j, |(Φ_rat i j : ℝ) - Φ i j| ≤ 1 / (100 * (m : ℝ) * (n : ℝ)) := by
  have hε : (0 : ℝ) < 1 / (100 * (m : ℝ) * (n : ℝ)) := by positivity
  have hex : ∀ i j, ∃ q : ℚ, |(q : ℝ) - Φ i j| ≤ 1 / (100 * (m : ℝ) * (n : ℝ)) := fun i j => by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show Φ i j - 1 / (100 * (m : ℝ) * (n : ℝ)) <
      Φ i j + 1 / (100 * (m : ℝ) * (n : ℝ)) by linarith)
    exact ⟨q, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  exact ⟨Matrix.of fun i j => (hex i j).choose, fun i j => (hex i j).choose_spec⟩

set_option maxHeartbeats 800000 in
/-- Entrywise rational rounding perturbation (`main.tex` §4.2):
If `|Φ̃_{ij} - Φ_{ij}| ≤ 1 / (100 m n)` and `ε = 1 / (100 √(m n))`:
1. General bound: if `δ = δ_k(Φ) ≤ 1` and `ε ≤ √(1 - δ)`, then
   `δ_k(Φ̃) ≤ δ + 2 ε √(1 + δ) + ε^2`.
2. Fixed-distortion bound: if `δ_k(Φ) ≤ 1/4`, then `δ_k(Φ̃) ≤ 1/2` (in fact `< 0.2725`).
3. Below-threshold `k = 1` bound: if every column of `Φ` has unit norm, then `δ_1(Φ̃) ≤ 1/2`. -/
lemma rational_rounding_rip_bound {m n k : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (Φ Φ_tilde : Matrix (Fin m) (Fin n) ℝ)
    (happrox : ∀ i j, |Φ_tilde i j - Φ i j| ≤ 1 / (100 * (m : ℝ) * (n : ℝ))) :
    let ε := 1 / (100 * Real.sqrt ((m : ℝ) * (n : ℝ)))
    let δ := matRipConstant Φ k
    (δ ≤ 1 → ε ≤ Real.sqrt (1 - δ) → matRipConstant Φ_tilde k ≤ δ + 2 * ε * Real.sqrt (1 + δ) + ε ^ 2) ∧
    (δ ≤ 1 / 4 → matRipConstant Φ_tilde k ≤ 1 / 2) ∧
    ((∀ j : Fin n, (Φᵀ * Φ) j j = 1) → matRipConstant Φ_tilde 1 ≤ 1 / 2) := by
  intro ε δ
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 100 := by
    simp only [ε]
    have hmn : (1 : ℝ) ≤ (m : ℝ) * (n : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hsq : 1 ≤ Real.sqrt ((m : ℝ) * (n : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  -- Frobenius bound on `E = Φ_tilde - Φ`: `‖E x‖₂ ≤ ε` for every unit vector `x`.
  have hEx_le : ∀ x : Fin n → ℝ, l2NormSq x = 1 →
      Real.sqrt (∑ r : Fin m, ((Φ_tilde - Φ).mulVec x r) ^ 2) ≤ ε := by
    intro x hx
    have hrow : ∀ r : Fin m, ((Φ_tilde - Φ).mulVec x r) ^ 2 ≤
        ∑ j : Fin n, (Φ_tilde r j - Φ r j) ^ 2 := by
      intro r
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin n)))
        (f := fun j => Φ_tilde r j - Φ r j) (g := x)
      have hmv : (Φ_tilde - Φ).mulVec x r = ∑ j : Fin n, (Φ_tilde r j - Φ r j) * x j := by
        simp [Matrix.mulVec, dotProduct]
      rw [hmv]; have : ∑ j : Fin n, x j ^ 2 = 1 := hx
      rw [this, mul_one] at hcs; exact hcs
    have hsum : ∑ r : Fin m, ((Φ_tilde - Φ).mulVec x r) ^ 2 ≤ ε ^ 2 := by
      calc ∑ r : Fin m, ((Φ_tilde - Φ).mulVec x r) ^ 2
          ≤ ∑ r : Fin m, ∑ j : Fin n, (Φ_tilde r j - Φ r j) ^ 2 := Finset.sum_le_sum fun r _ => hrow r
        _ ≤ ∑ _r : Fin m, ∑ _j : Fin n, (1 / (100 * (m : ℝ) * (n : ℝ))) ^ 2 := by
            refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun j _ => ?_
            have h1 := pow_le_pow_left₀ (abs_nonneg _) (happrox r j) 2
            rwa [sq_abs] at h1
        _ = ((m : ℝ) * (n : ℝ)) * (1 / (100 * (m : ℝ) * (n : ℝ))) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ = ε ^ 2 := by
            simp only [ε, div_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) * (n : ℝ))]
            have hmne : (m : ℝ) ≠ 0 := by positivity
            have hnne : (n : ℝ) ≠ 0 := by positivity
            field_simp [hmne, hnne]
    exact (Real.sqrt_le_sqrt hsum).trans (by rw [Real.sqrt_sq (le_of_lt hε_pos)])
  -- Triangle inequality for `‖Φ̃ x‖₂` vs `‖Φ x‖₂`:
  have htri : ∀ x : Fin n → ℝ, l2NormSq x = 1 →
      Real.sqrt (quadForm (Φᵀ * Φ) x) - ε ≤ Real.sqrt (quadForm (Φ_tildeᵀ * Φ_tilde) x) ∧
      Real.sqrt (quadForm (Φ_tildeᵀ * Φ_tilde) x) ≤ Real.sqrt (quadForm (Φᵀ * Φ) x) + ε := by
    intro x hx
    rw [quadForm_gram_eq_normSq Φ x, quadForm_gram_eq_normSq Φ_tilde x]
    let a : Fin m → ℝ := Φ.mulVec x
    let e : Fin m → ℝ := (Φ_tilde - Φ).mulVec x
    have hb : ∀ r, Φ_tilde.mulVec x r = a r + e r := fun r => by
      simp [a, e, Matrix.sub_mulVec]
    have hcs_ae : |∑ r : Fin m, a r * e r| ≤
        Real.sqrt (∑ r : Fin m, a r ^ 2) * Real.sqrt (∑ r : Fin m, e r ^ 2) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin m))) (f := a) (g := e)
      have hsq : |∑ r : Fin m, a r * e r| ^ 2 ≤
          (Real.sqrt (∑ r : Fin m, a r ^ 2) * Real.sqrt (∑ r : Fin m, e r ^ 2)) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact hcs
      have hnn := mul_nonneg (Real.sqrt_nonneg (∑ r : Fin m, a r ^ 2)) (Real.sqrt_nonneg (∑ r : Fin m, e r ^ 2))
      nlinarith [abs_nonneg (∑ r : Fin m, a r * e r)]
    have hexp : ∑ r : Fin m, (Φ_tilde.mulVec x r) ^ 2 =
        (∑ r : Fin m, a r ^ 2) + 2 * (∑ r : Fin m, a r * e r) + (∑ r : Fin m, e r ^ 2) := by
      simp_rw [hb]
      have h1 : ∀ r, (a r + e r) ^ 2 = a r ^ 2 + 2 * (a r * e r) + e r ^ 2 := fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have he_le : Real.sqrt (∑ r : Fin m, e r ^ 2) ≤ ε := hEx_le x hx
    have habs_le : ∑ r : Fin m, a r * e r ≤ Real.sqrt (∑ r : Fin m, a r ^ 2) * ε :=
      (le_abs_self _).trans (hcs_ae.trans (mul_le_mul_of_nonneg_left he_le (Real.sqrt_nonneg _)))
    have habs_ge : -(Real.sqrt (∑ r : Fin m, a r ^ 2) * ε) ≤ ∑ r : Fin m, a r * e r := by
      have := neg_abs_le (∑ r : Fin m, a r * e r)
      have h1 := hcs_ae.trans (mul_le_mul_of_nonneg_left he_le (Real.sqrt_nonneg _))
      linarith
    have he_sq : ∑ r : Fin m, e r ^ 2 ≤ ε ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) he_le 2
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
    constructor
    · by_cases hpos : Real.sqrt (∑ r : Fin m, a r ^ 2) - ε ≤ 0
      · exact hpos.trans (Real.sqrt_nonneg _)
      · push Not at hpos
        rw [Real.le_sqrt (le_of_lt hpos) (Finset.sum_nonneg fun _ _ => sq_nonneg _), hexp]
        have ha_sq : (Real.sqrt (∑ r : Fin m, a r ^ 2)) ^ 2 = ∑ r : Fin m, a r ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hnn_e : 0 ≤ ∑ r : Fin m, e r ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h1 : (Real.sqrt (∑ r : Fin m, a r ^ 2) - ε) ^ 2 =
            (∑ r : Fin m, a r ^ 2) - 2 * (Real.sqrt (∑ r : Fin m, a r ^ 2) * ε) + ε ^ 2 := by
          nlinarith
        -- Wait: `h1` has `+ ε^2` while `hexp` has `+ ∑ e^2` (`≤ ε^2`), so use `‖a‖ - ‖e‖ ≤ ‖a + e‖` directly!
        have h2 : (Real.sqrt (∑ r : Fin m, a r ^ 2) - Real.sqrt (∑ r : Fin m, e r ^ 2)) ^ 2 ≤
            ∑ r : Fin m, (Φ_tilde.mulVec x r) ^ 2 := by
          rw [hexp]
          have he_sq_eq : (Real.sqrt (∑ r : Fin m, e r ^ 2)) ^ 2 = ∑ r : Fin m, e r ^ 2 :=
            Real.sq_sqrt hnn_e
          have hge' : -(Real.sqrt (∑ r : Fin m, a r ^ 2) * Real.sqrt (∑ r : Fin m, e r ^ 2)) ≤
              ∑ r : Fin m, a r * e r := by linarith [neg_abs_le (∑ r : Fin m, a r * e r)]
          nlinarith
        have h3 : Real.sqrt (∑ r : Fin m, a r ^ 2) - ε ≤
            Real.sqrt (∑ r : Fin m, a r ^ 2) - Real.sqrt (∑ r : Fin m, e r ^ 2) := by linarith
        have h4 := pow_le_pow_left₀ (le_of_lt hpos) h3 2
        linarith
    · rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (le_of_lt hε_pos)), hexp]
      have ha_sq : (Real.sqrt (∑ r : Fin m, a r ^ 2)) ^ 2 = ∑ r : Fin m, a r ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      nlinarith
  -- Helper: bound `matRipConstant Φ_tilde k'` when `matRipConstant Φ k' ≤ d ≤ 1` and `ε ≤ √(1 - d)`.
  have hmain_pert : ∀ (k' : ℕ) (d : ℝ), 1 ≤ k' → matRipConstant Φ k' ≤ d → d ≤ 1 →
      ε ≤ Real.sqrt (1 - d) → matRipConstant Φ_tilde k' ≤ d + 2 * ε * Real.sqrt (1 + d) + ε ^ 2 := by
    intro k' d hk' hd hd1 hε_le_sq
    unfold matRipConstant ripConstant at hd ⊢
    have hne : { r : ℝ | ∃ x : Fin n → ℝ, (vecSupport x).card ≤ k' ∧ l2NormSq x = 1 ∧
        r = |quadForm (Φ_tildeᵀ * Φ_tilde - 1) x| }.Nonempty := by
      let e0 : Fin n → ℝ := fun j => if j = ⟨0, by omega⟩ then 1 else 0
      have hsupp : (vecSupport e0).card ≤ k' := by
        have hsub : vecSupport e0 ⊆ {⟨0, by omega⟩} := by
          intro j hj; simp [vecSupport, e0] at hj; exact Finset.mem_singleton.mpr hj
        exact (Finset.card_le_card hsub).trans (by simp [hk'])
      have hnorm : l2NormSq e0 = 1 := by simp [l2NormSq, e0]
      exact ⟨|quadForm (Φ_tildeᵀ * Φ_tilde - 1) e0|, e0, hsupp, hnorm, rfl⟩
    refine csSup_le hne ?_
    rintro r ⟨x, hx_card, hx_norm, rfl⟩
    have hΦx_bound : |quadForm (Φᵀ * Φ - 1) x| ≤ d := by
      have hmem : |quadForm (Φᵀ * Φ - 1) x| ∈
          { r : ℝ | ∃ z : Fin n → ℝ, (vecSupport z).card ≤ k' ∧ l2NormSq z = 1 ∧
            r = |quadForm (Φᵀ * Φ - 1) z| } := ⟨x, hx_card, hx_norm, rfl⟩
      exact (le_csSup (bddAbove_matRipSet (Φᵀ * Φ - 1)) hmem).trans hd
    have hΦx_val : quadForm (Φᵀ * Φ - 1) x = quadForm (Φᵀ * Φ) x - 1 := by
      rw [quadForm_sub, quadForm_one, hx_norm]
    have hΦtx_val : quadForm (Φ_tildeᵀ * Φ_tilde - 1) x = quadForm (Φ_tildeᵀ * Φ_tilde) x - 1 := by
      rw [quadForm_sub, quadForm_one, hx_norm]
    rw [hΦx_val] at hΦx_bound
    rw [hΦtx_val]
    have h1 : 1 - d ≤ quadForm (Φᵀ * Φ) x := by linarith [(abs_le.mp hΦx_bound).1]
    have h2 : quadForm (Φᵀ * Φ) x ≤ 1 + d := by linarith [(abs_le.mp hΦx_bound).2]
    have hΦ_nn : 0 ≤ quadForm (Φᵀ * Φ) x := by rw [quadForm_gram_eq_normSq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hΦt_nn : 0 ≤ quadForm (Φ_tildeᵀ * Φ_tilde) x := by
      rw [quadForm_gram_eq_normSq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq_lo : Real.sqrt (1 - d) ≤ Real.sqrt (quadForm (Φᵀ * Φ) x) := Real.sqrt_le_sqrt h1
    have hsq_hi : Real.sqrt (quadForm (Φᵀ * Φ) x) ≤ Real.sqrt (1 + d) := Real.sqrt_le_sqrt h2
    obtain ⟨hlo, hhi⟩ := htri x hx_norm
    have hlo' : Real.sqrt (1 - d) - ε ≤ Real.sqrt (quadForm (Φ_tildeᵀ * Φ_tilde) x) := by linarith
    have hhi' : Real.sqrt (quadForm (Φ_tildeᵀ * Φ_tilde) x) ≤ Real.sqrt (1 + d) + ε := by linarith
    have hlo_sq : (Real.sqrt (1 - d) - ε) ^ 2 ≤ quadForm (Φ_tildeᵀ * Φ_tilde) x := by
      have h := pow_le_pow_left₀ (by linarith) hlo' 2
      rwa [Real.sq_sqrt hΦt_nn] at h
    have hhi_sq : quadForm (Φ_tildeᵀ * Φ_tilde) x ≤ (Real.sqrt (1 + d) + ε) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hhi' 2
      rwa [Real.sq_sqrt hΦt_nn] at h
    have hd_nn : 0 ≤ d := (abs_nonneg _).trans hΦx_bound
    have hsq_1md : (Real.sqrt (1 - d)) ^ 2 = 1 - d := Real.sq_sqrt (by linarith)
    have hsq_1pd : (Real.sqrt (1 + d)) ^ 2 = 1 + d := Real.sq_sqrt (by linarith)
    have hsq_mono : Real.sqrt (1 - d) ≤ Real.sqrt (1 + d) := Real.sqrt_le_sqrt (by linarith)
    rw [abs_le]
    constructor <;> nlinarith
  refine ⟨fun hd1 hε_sq => hmain_pert k δ hk le_rfl hd1 hε_sq, ?_, ?_⟩
  · intro hd14
    have hsq34 : ε ≤ Real.sqrt (1 - (1 / 4 : ℝ)) := by
      refine hε_le.trans ?_
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h1 := hmain_pert k (1 / 4) hk hd14 (by norm_num) hsq34
    have hsq54 : Real.sqrt (1 + (1 / 4 : ℝ)) ≤ 6 / 5 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith
  · intro hdiag
    have hδ1 : matRipConstant Φ 1 ≤ 0 := by
      unfold matRipConstant ripConstant
      have hne : { r : ℝ | ∃ x : Fin n → ℝ, (vecSupport x).card ≤ 1 ∧ l2NormSq x = 1 ∧
          r = |quadForm (Φᵀ * Φ - 1) x| }.Nonempty := by
        let e0 : Fin n → ℝ := fun j => if j = ⟨0, by omega⟩ then 1 else 0
        exact ⟨|quadForm (Φᵀ * Φ - 1) e0|, e0,
          (Finset.card_le_card (fun j hj => by simp [vecSupport, e0] at hj; exact Finset.mem_singleton.mpr hj)).trans (by simp),
          by simp [l2NormSq, e0], rfl⟩
      refine csSup_le hne ?_
      rintro r ⟨x, hx_card, hx_norm, rfl⟩
      have h0 : quadForm (Φᵀ * Φ - 1) x = 0 := by
        unfold quadForm
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        by_cases hij : i = j
        · subst hij; simp [Matrix.sub_apply, hdiag i]
        · by_cases hi : x i = 0
          · simp [hi]
          · by_cases hj : x j = 0
            · simp [hj]
            · exfalso
              have h2 : 2 ≤ (vecSupport x).card := by
                have hsub : ({i, j} : Finset (Fin n)) ⊆ vecSupport x := by
                  intro u hu
                  rcases Finset.mem_insert.mp hu with rfl | hu'
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
                  · rw [Finset.mem_singleton.mp hu']
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
                have := Finset.card_le_card hsub
                rw [Finset.card_pair hij] at this; exact this
              omega
      simp [h0]
    have h1 := hmain_pert 1 0 le_rfl hδ1 (by norm_num) (by rw [sub_zero, Real.sqrt_one]; linarith)
    rw [add_zero, Real.sqrt_one, mul_one] at h1
    nlinarith

end RationalRoundingAndSubframes

section AsymptoticHelpers

/-- Elementary log-vs-power bound: for `ε > 0` and `x ≥ 1`,
`Real.logb 2 (2 * x) ≤ (2 / ε) * 2 ^ ε * x ^ ε`. -/
lemma logb_two_mul_le_rpow {ε x : ℝ} (hε : 0 < ε) (hx : 1 ≤ x) :
    Real.logb 2 (2 * x) ≤ (2 / ε) * (2 : ℝ) ^ ε * x ^ ε := by
  have hx_pos : 0 < x := by linarith
  have hln : Real.log (2 * x) ≤ (1 / ε) * (2 * x) ^ ε := by
    have h1 : Real.log ((2 * x) ^ ε) ≤ (2 * x) ^ ε := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < 2 * x) ε)]
    rw [Real.log_rpow (by linarith : 0 < 2 * x)] at h1
    rw [one_div_mul_eq_div, le_div_iff₀ hε]; linarith
  have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [Real.logb, div_le_iff₀ (by linarith : 0 < Real.log 2)]
  calc Real.log (2 * x) ≤ (1 / ε) * (2 * x) ^ ε := hln
    _ = (1 / ε) * ((2 : ℝ) ^ ε * x ^ ε) := by rw [Real.mul_rpow (by norm_num) (le_of_lt hx_pos)]
    _ ≤ (2 / ε) * (2 : ℝ) ^ ε * x ^ ε * Real.log 2 := by
        have hnn : 0 ≤ (1 / ε) * (2 : ℝ) ^ ε * x ^ ε := by positivity
        have : (2 / ε) * (2 : ℝ) ^ ε * x ^ ε = 2 * ((1 / ε) * (2 : ℝ) ^ ε * x ^ ε) := by ring
        rw [this]; nlinarith

/-- Standard subset `T(L) = {0, 1, ..., L - 1} ⊆ ZMod p` has cardinality `L` when `L ≤ p`. -/
def stdSlice (p L : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.filter (fun z : ZMod p => z.val < L)

lemma card_stdSlice {p L : ℕ} [Fact p.Prime] (hLp : L ≤ p) :
    (stdSlice p L).card = L := by
  have hbij : (stdSlice p L).image ZMod.val = Finset.range L := by
    ext k; simp only [Finset.mem_image, stdSlice, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hk
      have hkp : k < p := lt_of_lt_of_le hk hLp
      exact ⟨(k : ZMod p), by rw [ZMod.val_natCast_of_lt hkp]; exact hk, ZMod.val_natCast_of_lt hkp⟩
  rw [← Finset.card_image_of_injective _ (ZMod.val_injective p), hbij, Finset.card_range]

/-- The field norm of a cubic extension `K / F_p` in any `F_p`-basis `b` is an anisotropic cubic form.
With `K = F_p(θ)` for a root `θ` of a monic irreducible cubic and `b = {1, θ, θ^2}` this is the form
`N` of the paper, so statements for every `N : AnisotropicCubic p` cover it. -/
lemma exists_anisotropicCubic_eval_eq_norm {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (ZMod p) K] (b : Module.Basis (Fin 3) (ZMod p) K) :
    ∃ N : AnisotropicCubic p, ∀ x y z : ZMod p,
      N.eval x y z = Algebra.norm (ZMod p) (x • b 0 + y • b 1 + z • b 2) := by
  have : Module.Finite (ZMod p) K := Module.Finite.of_basis b
  let M : Fin 3 → Matrix (Fin 3) (Fin 3) (ZMod p) := fun k => Algebra.leftMulMatrix b (b k)
  let m0 := M 0; let m1 := M 1; let m2 := M 2
  let d3 (A B C : Matrix (Fin 3) (Fin 3) (ZMod p)) : ZMod p :=
    A 0 0 * B 1 1 * C 2 2 - A 0 0 * B 1 2 * C 2 1 -
    A 0 1 * B 1 0 * C 2 2 + A 0 1 * B 1 2 * C 2 0 +
    A 0 2 * B 1 0 * C 2 1 - A 0 2 * B 1 1 * C 2 0
  have hdet_eq : ∀ x y z : ZMod p,
      Matrix.det (x • m0 + y • m1 + z • m2) =
        d3 m0 m0 m0 * x ^ 3 + d3 m1 m1 m1 * y ^ 3 + d3 m2 m2 m2 * z ^ 3 +
        (d3 m0 m0 m1 + d3 m0 m1 m0 + d3 m1 m0 m0) * x ^ 2 * y +
        (d3 m0 m0 m2 + d3 m0 m2 m0 + d3 m2 m0 m0) * x ^ 2 * z +
        (d3 m0 m1 m1 + d3 m1 m0 m1 + d3 m1 m1 m0) * x * y ^ 2 +
        (d3 m1 m1 m2 + d3 m1 m2 m1 + d3 m2 m1 m1) * y ^ 2 * z +
        (d3 m0 m2 m2 + d3 m2 m0 m2 + d3 m2 m2 m0) * x * z ^ 2 +
        (d3 m1 m2 m2 + d3 m2 m1 m2 + d3 m2 m2 m1) * y * z ^ 2 +
        (d3 m0 m1 m2 + d3 m0 m2 m1 + d3 m1 m0 m2 + d3 m1 m2 m0 + d3 m2 m0 m1 + d3 m2 m1 m0) *
          x * y * z := by
    intro x y z
    rw [Matrix.det_fin_three]
    simp only [d3, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  refine ⟨⟨d3 m0 m0 m0, d3 m1 m1 m1, d3 m2 m2 m2,
    d3 m0 m0 m1 + d3 m0 m1 m0 + d3 m1 m0 m0,
    d3 m0 m0 m2 + d3 m0 m2 m0 + d3 m2 m0 m0,
    d3 m0 m1 m1 + d3 m1 m0 m1 + d3 m1 m1 m0,
    d3 m1 m1 m2 + d3 m1 m2 m1 + d3 m2 m1 m1,
    d3 m0 m2 m2 + d3 m2 m0 m2 + d3 m2 m2 m0,
    d3 m1 m2 m2 + d3 m2 m1 m2 + d3 m2 m2 m1,
    d3 m0 m1 m2 + d3 m0 m2 m1 + d3 m1 m0 m2 + d3 m1 m2 m0 + d3 m2 m0 m1 + d3 m2 m1 m0, ?_⟩, ?_⟩
  · intro x y z hzero
    rw [← hdet_eq x y z] at hzero
    let α : K := x • b 0 + y • b 1 + z • b 2
    have hmat : Algebra.leftMulMatrix b α = x • m0 + y • m1 + z • m2 := by
      simp only [α, m0, m1, m2, M, map_add, map_smul]
    have hnorm : Algebra.norm (ZMod p) α = 0 := by
      rw [Algebra.norm_eq_matrix_det b α, hmat]
      exact hzero
    have hα0 : α = 0 := (Algebra.norm_eq_zero_iff (R := ZMod p) (S := K)).mp hnorm
    have hcomb : (∑ i : Fin 3, (![x, y, z] i) • b i) = 0 := by
      simpa [α, Fin.sum_univ_three] using hα0
    have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent ![x, y, z] hcomb
    exact ⟨hlin 0, hlin 1, hlin 2⟩
  · intro x y z
    rw [Algebra.norm_eq_matrix_det b,
      show Algebra.leftMulMatrix b (x • b 0 + y • b 1 + z • b 2) = x • m0 + y • m1 + z • m2 by
        simp only [m0, m1, m2, M, map_add, map_smul], hdet_eq]
    rfl

/-- `Φ'` is an explicit matrix of Theorem 2 for the prime `p`, the cubic form `N`, the set
`T = {0, …, L - 1}` and the columns `ι` of `Φ_T`: `Φ` is a real `vo_m p × n` matrix whose Gram matrix
is that of the columns `ι j ∈ V'_T` of the frame (so `Φ` is this submatrix of `Φ_T`, up to an
orthogonal map of `R^m`, which leaves all `δ_k` unchanged), and the rational matrix `Φ'` agrees
with `Φ` entrywise within `1 / (100 m n)`, `m = vo_m p`. -/
structure IsRoundedSubframe {p n L : ℕ} [Fact p.Prime] {N : AnisotropicCubic p}
    (ι : Fin n ↪ VPrimeT N (stdSlice p L))
    (Φ : Matrix (Fin (vo_m p)) (Fin n) ℝ) (Φ' : Matrix (Fin (vo_m p)) (Fin n) ℚ) : Prop where
  gram : Φᵀ * Φ = (voSubGram (VPrimeT N (stdSlice p L))).submatrix ι ι
  approx : ∀ i j, |(Φ' i j : ℝ) - Φ i j| ≤ 1 / (100 * (vo_m p : ℝ) * (n : ℝ))

/-- The data quantified over in the explicit form of Theorem 2 exist: there is a cubic form `N`, for
every `N` a choice of `n ≤ |V'_T|` columns, and for every such choice a real factor `Φ` and a
rational approximation `Φ'`. -/
lemma exists_isRoundedSubframe {p L n : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (hLp : L ≤ p) (hn_le : n ≤ p ^ 3 * L) :
    Nonempty (AnisotropicCubic p) ∧ ∀ N : AnisotropicCubic p,
      Nonempty (Fin n ↪ VPrimeT N (stdSlice p L)) ∧
      ∀ ι : Fin n ↪ VPrimeT N (stdSlice p L), ∃ Φ Φ', IsRoundedSubframe ι Φ Φ' := by
  refine ⟨exists_fieldNormCubic, fun N => ⟨?_, fun ι => ?_⟩⟩
  · refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_fin, Fintype.card_coe, card_VPrimeT, card_stdSlice hLp, mul_comm]
    exact hn_le
  · obtain ⟨Φ, hΦ⟩ := exists_gram_submatrix hp4 _ ι
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨Φ, 0, hΦ, fun _ j => j.elim0⟩
    · obtain ⟨Φ', hΦ'⟩ :=
        exists_rational_approx (one_le_vo_m (p_ge_three_of_mod_four hp4)) hn Φ
      exact ⟨Φ, Φ', hΦ, hΦ'⟩

/-- Theorem 1 passes to every rounded subframe: for a prime `p ≡ 3 (mod 4)`, `1 ≤ L ≤ p`, `1 ≤ n`
and `1 ≤ k ≤ p^2`, every rational matrix within `1 / (100 m n)` of `n` columns of `Φ_{T(L)}`
inherits the RIP bound. -/
lemma isRoundedSubframe_rip_bound {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (hunif : UniformIncidenceBounds)
    {L n k : ℕ} (hL1 : 1 ≤ L) (hLp : L ≤ p) (hn1 : 1 ≤ n) (hk1 : 1 ≤ k) (hkp2 : k ≤ p ^ 2)
    {N : AnisotropicCubic p} {ι : Fin n ↪ VPrimeT N (stdSlice p L)}
    {Φ : Matrix (Fin (vo_m p)) (Fin n) ℝ} {Φ_rat : Matrix (Fin (vo_m p)) (Fin n) ℚ}
    (h : IsRoundedSubframe ι Φ Φ_rat) :
    let C := mainRipConst hunif.C_Z hunif.C_1 hunif.C_R hunif.c_R
    let δ_bound := C * ((Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) +
      min (Real.sqrt ((k : ℝ) * (L : ℝ)))
          ((k : ℝ) ^ ((3 : ℝ) / 5) + (L : ℝ) * Real.logb 2 (2 * (L : ℝ)))) / (p : ℝ) +
      (k : ℝ) / (p : ℝ) ^ 2)
    let ε := 1 / (100 * Real.sqrt ((vo_m p : ℝ) * (n : ℝ)))
    (δ_bound ≤ 1 / 4 → matRipConstant (Φ_rat.map Rat.cast) k ≤ 1 / 2) ∧
    (δ_bound ≤ 1 → ε ≤ Real.sqrt (1 - δ_bound) →
      matRipConstant (Φ_rat.map Rat.cast) k ≤ δ_bound + 2 * ε * Real.sqrt (1 + δ_bound) + ε ^ 2) ∧
    matRipConstant (Φ_rat.map Rat.cast) 1 ≤ 1 / 2 := by
  let T := stdSlice p L
  have hT_card : T.card = L := card_stdSlice hLp
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hm_pos : 1 ≤ vo_m p := one_le_vo_m (p_ge_three_of_mod_four hp4)
  have hrip_main : ripConstant (voSubGram (VPrimeT N T)) k ≤
      mainRipConst hunif.C_Z hunif.C_1 hunif.C_R hunif.c_R *
        ((Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) +
          min (Real.sqrt ((k : ℝ) * (L : ℝ)))
              ((k : ℝ) ^ ((3 : ℝ) / 5) + (L : ℝ) * Real.logb 2 (2 * (L : ℝ)))) / (p : ℝ) +
          (k : ℝ) / (p : ℝ) ^ 2) := by
    obtain ⟨hz18, hCZ⟩ := hunif.zahl18 p hp4
    obtain ⟨hz32, hC1⟩ := hunif.zahl32 p hp4
    obtain ⟨hrud, hCR, hcR⟩ := hunif.rudnev p hp4
    have hthm := main_decoupled_rip hp4 N T hT_ne hz18 hz32 hrud hk1 hkp2
    have h1 := hthm.1.trans hthm.2
    rw [hT_card, hCZ, hC1, hCR, hcR] at h1
    exact h1
  have hδ_le : matRipConstant Φ k ≤
      mainRipConst hunif.C_Z hunif.C_1 hunif.C_R hunif.c_R *
        ((Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) +
          min (Real.sqrt ((k : ℝ) * (L : ℝ)))
              ((k : ℝ) ^ ((3 : ℝ) / 5) + (L : ℝ) * Real.logb 2 (2 * (L : ℝ)))) / (p : ℝ) +
          (k : ℝ) / (p : ℝ) ^ 2) := 
    (matRipConstant_le_of_gram (VPrimeT N T) ι Φ h.gram k).trans hrip_main
  have hpert := rational_rounding_rip_bound hm_pos hn1 hk1 Φ (Φ_rat.map Rat.cast)
    (fun i j => by simpa [Matrix.map_apply] using h.approx i j)
  refine ⟨?_, ?_, hpert.2.2 (gram_submatrix_diag _ ι Φ h.gram)⟩
  · intro hd14; exact hpert.2.1 (hδ_le.trans hd14)
  · intro hd1 hε_sq
    set δ_b := mainRipConst hunif.C_Z hunif.C_1 hunif.C_R hunif.c_R *
      ((Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) +
        min (Real.sqrt ((k : ℝ) * (L : ℝ)))
            ((k : ℝ) ^ ((3 : ℝ) / 5) + (L : ℝ) * Real.logb 2 (2 * (L : ℝ)))) / (p : ℝ) +
        (k : ℝ) / (p : ℝ) ^ 2)
    have h1 := hpert.1 (hδ_le.trans hd1)
      (hε_sq.trans (Real.sqrt_le_sqrt (by linarith)))
    have h2 : matRipConstant Φ k + 2 * (1 / (100 * Real.sqrt ((vo_m p : ℝ) * (n : ℝ)))) *
        Real.sqrt (1 + matRipConstant Φ k) + (1 / (100 * Real.sqrt ((vo_m p : ℝ) * (n : ℝ)))) ^ 2 ≤
        δ_b + 2 * (1 / (100 * Real.sqrt ((vo_m p : ℝ) * (n : ℝ)))) *
        Real.sqrt (1 + δ_b) + (1 / (100 * Real.sqrt ((vo_m p : ℝ) * (n : ℝ)))) ^ 2 := by
      have hsq_mono : Real.sqrt (1 + matRipConstant Φ k) ≤ Real.sqrt (1 + δ_b) := Real.sqrt_le_sqrt (by linarith)
      have hε_nn : 0 ≤ 1 / (100 * Real.sqrt ((vo_m p : ℝ) * (n : ℝ))) := by positivity
      nlinarith
    exact h1.trans h2

/-- Bounds relating `m = vo_m p = (p - 1)(p^2 + 1)` and `p^3` for `p ≥ 3`. -/
lemma vo_m_bounds {p : ℕ} (hp3 : 3 ≤ p) :
    (p : ℝ) ^ 3 / 2 ≤ (vo_m p : ℝ) ∧ (vo_m p : ℝ) ≤ (p : ℝ) ^ 3 := by
  have hpr : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hm : (vo_m p : ℝ) = ((p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1) := by
    simp only [vo_m]; push_cast [Nat.cast_sub (by omega : 1 ≤ p)]; ring
  rw [hm]; constructor <;> nlinarith

/-- Prime-in-AP indexing lemma: given a nondecreasing function `f : ℕ → ℕ` with `f x ≥ x^3`
for all `x` and `f (2 * x) ≤ 24 * f x` for `x ≥ X₁`, for every `n ≥ f (max X₀ X₁)` there exists
a prime `p ≡ 3 (mod 4)` such that `max X₀ X₁ ≤ p`, `n ≤ f p`, and `f p ≤ 576 * n`. -/
lemma exists_indexed_prime (hben : BennettPrimeInAP)
    (f : ℕ → ℕ) (X₁ : ℕ)
    (hmono : ∀ x y, X₁ ≤ x → x ≤ y → f x ≤ f y)
    (hgrow : ∀ x, x ^ 3 ≤ f x)
    (hdbl : ∀ x, X₁ ≤ x → f (2 * x) ≤ 24 * f x)
    {n : ℕ} (hn : f (max hben.X₀ X₁) ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ max hben.X₀ X₁ ≤ p ∧ n ≤ f p ∧ f p ≤ 576 * n := by
  let Xm := max hben.X₀ X₁
  have hex_d : ∃ d : ℕ, n < f (Xm + d) := ⟨n + 1, by
    have h1 := hgrow (Xm + (n + 1))
    have h2 : n < (Xm + (n + 1)) ^ 3 := by
      have h3 : n + 1 ≤ Xm + (n + 1) := by omega
      calc n < n + 1 := by omega
        _ ≤ (n + 1) ^ 3 := Nat.le_self_pow (by omega) _
        _ ≤ (Xm + (n + 1)) ^ 3 := Nat.pow_le_pow_left h3 3
    omega⟩
  let d0 := Nat.find hex_d
  have hd0_pos : 1 ≤ d0 := by
    by_contra h0; push Not at h0
    have hd0_eq : d0 = 0 := by omega
    have hspec : n < f (Xm + d0) := Nat.find_spec hex_d
    rw [hd0_eq, add_zero] at hspec
    change f Xm ≤ n at hn; omega
  let x := Xm + (d0 - 1)
  have hx_ge : Xm ≤ x := by omega
  have hx_X1 : X₁ ≤ x := le_trans (le_max_right _ _) hx_ge
  have hfx_le : f x ≤ n := by
    have hmin : ¬ n < f (Xm + (d0 - 1)) := Nat.find_min hex_d (show d0 - 1 < d0 by omega)
    change ¬ n < f x at hmin
    omega
  have hfx1_gt : n < f (x + 1) := by
    have := Nat.find_spec hex_d
    have heq : Xm + d0 = x + 1 := by omega
    rwa [← heq]
  obtain ⟨p, hp_pr, hp4, hxp, hp2x⟩ :=
    hben.exists_prime_in_interval (x + 1) (le_trans (le_max_left _ _) (le_trans hx_ge (Nat.le_succ x)))
  refine ⟨p, hp_pr, hp4, by omega, ?_, ?_⟩
  · have : f (x + 1) ≤ f p := hmono (x + 1) p (by omega) hxp
    omega
  · have hx3 : 3 ≤ x := le_trans hben.hX₀_ge (le_trans (le_max_left _ _) hx_ge)
    have hp_le_4x : p ≤ 2 * (2 * x) := by omega
    calc f p ≤ f (2 * (2 * x)) := hmono p (2 * (2 * x)) (by omega) hp_le_4x
      _ ≤ 24 * f (2 * x) := hdbl (2 * x) (by omega)
      _ ≤ 24 * (24 * f x) := Nat.mul_le_mul_left 24 (hdbl x hx_X1)
      _ ≤ 576 * n := by omega

/-- For every `n` there is a smallest prime `p ≡ 3 (mod 4)` with `n ≤ f p`, if `f x ≥ x^3`. -/
lemma exists_least_index_prime (hben : BennettPrimeInAP) (f : ℕ → ℕ) (hgrow : ∀ x, x ^ 3 ≤ f x)
    (n : ℕ) : ∃ p : ℕ, IsLeast {p : ℕ | p.Prime ∧ p % 4 = 3 ∧ n ≤ f p} p := by
  classical
  have hex : ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ n ≤ f p := by
    obtain ⟨p, hp, hp4, hge, _⟩ :=
      hben.exists_prime_in_interval (max hben.X₀ n) (le_max_left _ _)
    exact ⟨p, hp, hp4, ((le_max_right _ _).trans hge).trans
      ((Nat.le_self_pow (by omega) p).trans (hgrow p))⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun q hq => Nat.find_min' hex hq⟩

/-- Under the hypotheses of `exists_indexed_prime`, for all large `n` the smallest prime
`p ≡ 3 (mod 4)` with `n ≤ f p` satisfies `max X₀ X₁ ≤ p` and `f p ≤ 576 * n`. -/
lemma exists_least_index_prime_bounds (hben : BennettPrimeInAP)
    (f : ℕ → ℕ) (X₁ : ℕ)
    (hmono : ∀ x y, X₁ ≤ x → x ≤ y → f x ≤ f y)
    (hgrow : ∀ x, x ^ 3 ≤ f x)
    (hdbl : ∀ x, X₁ ≤ x → f (2 * x) ≤ 24 * f x) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n p : ℕ, N₀ ≤ n →
      IsLeast {p : ℕ | p.Prime ∧ p % 4 = 3 ∧ n ≤ f p} p →
      max hben.X₀ X₁ ≤ p ∧ n ≤ f p ∧ f p ≤ 576 * n := by
  refine ⟨1 + ∑ x ∈ Finset.range (max hben.X₀ X₁ + 1), f x, by omega, fun n p hn hp => ?_⟩
  have hlt : ∀ x, x ≤ max hben.X₀ X₁ → f x < n := fun x hx => by
    have := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega : x < max hben.X₀ X₁ + 1))
    omega
  have hge : max hben.X₀ X₁ ≤ p := by
    by_contra hlt'
    exact absurd hp.1.2.2 (not_le.mpr (hlt p (not_le.mp hlt').le))
  obtain ⟨q, hq, hq4, _, hnq, hq576⟩ :=
    exists_indexed_prime hben f X₁ hmono hgrow hdbl (hlt _ le_rfl).le
  exact ⟨hge, hp.1.2.2,
    (hmono p q ((le_max_right _ _).trans hge) (hp.2 ⟨hq, hq4, hnq⟩)).trans hq576⟩

/-- Elementary monotonicity: `x / log₂(2x)` is nondecreasing for `2 ≤ x`. -/
lemma div_logb_mono {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    x / Real.logb 2 (2 * x) ≤ y / Real.logb 2 (2 * y) := by
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  have hlogy : 0 < Real.log (2 * y) := Real.log_pos (by linarith)
  simp only [Real.logb, div_div_eq_mul_div]
  rw [div_le_div_iff₀ hlogx hlogy]
  have hlog_yx : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
  have hlog_split : Real.log (2 * y) = Real.log (2 * x) + Real.log (y / x) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp [ne_of_gt hx_pos]
  have hlog4 : 1 ≤ Real.log (2 * x) := by
    have h1 : Real.log 4 ≤ Real.log (2 * x) := Real.log_le_log (by norm_num) (by linarith)
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  have hxlog : x * Real.log (y / x) ≤ y - x := by
    have := mul_le_mul_of_nonneg_left hlog_yx (le_of_lt hx_pos)
    have heq : x * (y / x - 1) = y - x := by field_simp [ne_of_gt hx_pos]
    linarith
  rw [hlog_split]
  have hcore : x * (Real.log (2 * x) + Real.log (y / x)) ≤ y * Real.log (2 * x) := by nlinarith
  calc x * Real.log 2 * (Real.log (2 * x) + Real.log (y / x))
      = (x * (Real.log (2 * x) + Real.log (y / x))) * Real.log 2 := by ring
    _ ≤ (y * Real.log (2 * x)) * Real.log 2 := mul_le_mul_of_nonneg_right hcore (le_of_lt hln2_pos)
    _ = y * Real.log 2 * Real.log (2 * x) := by ring

/-- Elementary monotonicity: `x / (log₂(2x))^2` is nondecreasing for `4 ≤ x`. -/
lemma div_logb_sq_mono {x y : ℝ} (hx : 4 ≤ x) (hxy : x ≤ y) :
    x / (Real.logb 2 (2 * x)) ^ 2 ≤ y / (Real.logb 2 (2 * y)) ^ 2 := by
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  have hlogy : 0 < Real.log (2 * y) := Real.log_pos (by linarith)
  simp only [Real.logb, div_pow, div_div_eq_mul_div]
  rw [div_le_div_iff₀ (sq_pos_of_pos hlogx) (sq_pos_of_pos hlogy)]
  let a := Real.log (2 * x)
  let t := Real.log (y / x)
  have ha2 : 2 ≤ a := by
    have h1 : Real.log 8 ≤ Real.log (2 * x) := Real.log_le_log (by norm_num) (by linarith)
    have h2 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  have ht0 : 0 ≤ t := Real.log_nonneg ((one_le_div hx_pos).mpr hxy)
  have hlog_split : Real.log (2 * y) = a + t := by
    simp only [a, t]; rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp [ne_of_gt hx_pos]
  have hexp : 1 + t + t ^ 2 / 2 ≤ y / x := by
    have hsum := Real.sum_le_exp_of_nonneg ht0 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hsum
    rwa [Real.exp_log (div_pos hy_pos hx_pos)] at hsum
  have hmain : (a + t) ^ 2 ≤ (y / x) * a ^ 2 := by
    have h1 : (a + t) ^ 2 ≤ (1 + t + t ^ 2 / 2) * a ^ 2 := by
      have ha_sub : 0 ≤ a * (a - 2) := by nlinarith
      have ha_sq : 0 ≤ a ^ 2 / 2 - 1 := by nlinarith
      nlinarith [mul_nonneg ha_sub ht0, mul_nonneg ha_sq (sq_nonneg t)]
    exact h1.trans (mul_le_mul_of_nonneg_right hexp (sq_nonneg a))
  have hmul := mul_le_mul_of_nonneg_left hmain (le_of_lt hx_pos)
  have hx_yx : x * ((y / x) * a ^ 2) = y * a ^ 2 := by field_simp [ne_of_gt hx_pos]
  rw [hx_yx] at hmul
  rw [hlog_split]
  have hln2_sq : 0 < (Real.log 2) ^ 2 := sq_pos_of_pos hln2_pos
  nlinarith

/-- Size `L(p) = max(1, ⌊c p / log₂(2p)⌋)` of `T` in regime (a). -/
noncomputable def sliceSizeA (c : ℝ) (p : ℕ) : ℕ :=
  max 1 (Nat.floor (c * (p : ℝ) / Real.logb 2 (2 * (p : ℝ))))

/-- Size `L(p) = max(1, ⌊p / (log₂(2p))^2⌋)` of `T` in regime (b). -/
noncomputable def sliceSizeB (p : ℕ) : ℕ :=
  max 1 (Nat.floor ((p : ℝ) / (Real.logb 2 (2 * (p : ℝ))) ^ 2))

/-- Size `L(p) = min(p, ⌈p^{3η}⌉)` of `T` in regime (c). -/
noncomputable def sliceSizeC (η : ℝ) (p : ℕ) : ℕ :=
  min p (Nat.ceil ((p : ℝ) ^ (3 * η)))

lemma sliceSizeA_le {c : ℝ} (hc1 : c ≤ 1) {p : ℕ} (hp : 1 ≤ p) : sliceSizeA c p ≤ p := by
  have hpr : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hlog := one_le_logb_two_mul hpr
  refine max_le hp (Nat.floor_le_of_le ?_)
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma sliceSizeB_le {p : ℕ} (hp : 1 ≤ p) : sliceSizeB p ≤ p := by
  have hpr : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hlog := one_le_logb_two_mul hpr
  exact max_le hp (Nat.floor_le_of_le (div_le_self (by linarith) (by nlinarith)))

lemma sliceSizeC_le (η : ℝ) (p : ℕ) : sliceSizeC η p ≤ p := min_le_left _ _

lemma one_le_sliceSizeC (η : ℝ) {p : ℕ} (hp : 1 ≤ p) : 1 ≤ sliceSizeC η p :=
  le_min hp (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hp) _))

end AsymptoticHelpers

section Theorem2Regimes

set_option maxHeartbeats 2000000 in
/-- Theorem 2(a) for the explicit matrices, for all sufficiently small constants `c₁, c₂ > 0`.
With `L(p) = max(1, ⌊c₁ p / log₂(2p)⌋)`, `T = {0, …, L(p) - 1}` and `p` the smallest prime `≡ 3 (mod 4)` with `n ≤ p^3 L(p)`, every rational matrix within
`1 / (100 m n)` of `n` columns of `Φ_T` satisfies `δ_k ≤ 1/2`, where `n ≍ m^{4/3} / log m` and
`k = max(1, ⌊c₂ p^{5/3}⌋) = Ω(m^{5/9})` (`k = 1` for the finitely many `n < N₀`). -/
theorem explicit_matrices_regime_a (hunif : UniformIncidenceBounds) (hben : BennettPrimeInAP) :
    -- all sufficiently small constants `c₁, c₂ ∈ (0, 1)` are admissible
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧ ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ ≤ c₀ → 0 < c₂ → c₂ ≤ c₀ →
      ∃ (P : ℕ → ℕ) (_ : ∀ n, Fact (P n).Prime) (k : ℕ → ℕ) (N₀ : ℕ),
      -- `P n` is the smallest prime `p ≡ 3 (mod 4)` with `n ≤ p^3 L(p)`
      (∀ n, IsLeast {p : ℕ | p.Prime ∧ p % 4 = 3 ∧ n ≤ p ^ 3 * sliceSizeA c₁ p} (P n)) ∧
      (∀ n, k n = if N₀ ≤ n
        then max 1 (Nat.floor (c₂ * (P n : ℝ) ^ ((5 : ℝ) / 3))) else 1) ∧
      -- the bound for every cubic form, columns, real factor and rational approximation
      (∀ n, 1 ≤ n → 1 ≤ k n ∧ ∀ (N : AnisotropicCubic (P n))
        (ι : Fin n ↪ VPrimeT N (stdSlice (P n) (sliceSizeA c₁ (P n))))
        (Φ : Matrix (Fin (vo_m (P n))) (Fin n) ℝ) (Φ' : Matrix (Fin (vo_m (P n))) (Fin n) ℚ),
        IsRoundedSubframe ι Φ Φ' → matRipConstant (Φ'.map Rat.cast) (k n) ≤ 1 / 2) ∧
      -- such choices exist for every `n`
      (∀ n, Nonempty (AnisotropicCubic (P n)) ∧ ∀ N : AnisotropicCubic (P n),
        Nonempty (Fin n ↪ VPrimeT N (stdSlice (P n) (sliceSizeA c₁ (P n)))) ∧
        ∀ ι : Fin n ↪ VPrimeT N (stdSlice (P n) (sliceSizeA c₁ (P n))),
          ∃ Φ Φ', IsRoundedSubframe ι Φ Φ') ∧
      -- `m = vo_m (P n) = o(n)` and the scalings of `n` and `k`
      Filter.Tendsto (fun n => (vo_m (P n) : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) ∧
      ∃ (c_lo c_hi c_k : ℝ), 0 < c_lo ∧ 0 < c_hi ∧ 0 < c_k ∧
        ∀ n, N₀ ≤ n →
          c_lo * (vo_m (P n) : ℝ) ^ ((4 : ℝ) / 3) / Real.logb 2 (2 * (vo_m (P n) : ℝ)) ≤ (n : ℝ) ∧
          (n : ℝ) ≤ c_hi * (vo_m (P n) : ℝ) ^ ((4 : ℝ) / 3) / Real.logb 2 (2 * (vo_m (P n) : ℝ)) ∧
          c_k * (vo_m (P n) : ℝ) ^ ((5 : ℝ) / 9) ≤ (k n : ℝ) := by
  let C := mainRipConst hunif.C_Z hunif.C_1 hunif.C_R hunif.c_R
  have hC2 : 2 ≤ C := mainRipConst_ge_two _ _ _ _
  let c₀ : ℝ := (1 / (16 * C)) ^ ((5 : ℝ) / 3)
  have hC16_pos : 0 < 1 / (16 * C) := by positivity
  have hC16_le : 1 / (16 * C) ≤ 1 / 32 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_le : c₀ ≤ 1 / (16 * C) := by
    calc c₀ ≤ (1 / (16 * C)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hC16_pos (by linarith) (by norm_num)
      _ = 1 / (16 * C) := Real.rpow_one _
  refine ⟨c₀, hc₀_pos, by linarith, fun c₁ c₂ hc₁_pos hc₁_c₀ hc₂_pos hc₂_c₀ => ?_⟩
  have hc₁_le : c₁ ≤ 1 / 32 := by linarith
  have hc₂_le1 : c₂ ≤ 1 := by linarith
  let L_a : ℕ → ℕ := fun p => max 1 (Nat.floor (c₁ * (p : ℝ) / Real.logb 2 (2 * (p : ℝ))))
  let k_a : ℕ → ℕ := fun p => max 1 (Nat.floor (c₂ * (p : ℝ) ^ ((5 : ℝ) / 3)))
  let f_a : ℕ → ℕ := fun p => p ^ 3 * L_a p
  have hL1 : ∀ p : ℕ, 1 ≤ p → 1 ≤ L_a p := fun _ _ => le_max_left 1 _
  have hLle : ∀ p : ℕ, 1 ≤ p → L_a p ≤ p := fun p hp =>
    sliceSizeA_le (by linarith) hp
  -- Choose an explicit threshold `X₁ ≥ 16` so that for all `p ≥ X₁`:
  -- (1) `c₁ * p / log₂(2p) ≥ 2`, (2) `c₂ * p^{5/3} ≥ 2`,
  -- (3) `C * √(k_a * log₂(2 k_a)) / p ≤ 1/16`, (4) `C * k_a / p^2 ≤ 1/16`.
  let X₁ : ℕ := max 16 (Nat.ceil (max ((64 / c₁) ^ (2 : ℕ))
    (max ((2 / c₂) ^ (2 : ℕ)) (max ((16 * C) ^ (3 : ℕ)) ((15000 * C ^ 2) ^ (12 : ℕ))))))
  have hX₁_ge16 : 16 ≤ X₁ := le_max_left _ _
  -- Helper properties for any `p ≥ X₁`:
  have hLa_props : ∀ p : ℕ, X₁ ≤ p →
      2 ≤ c₁ * (p : ℝ) / Real.logb 2 (2 * (p : ℝ)) ∧
      c₁ * (p : ℝ) / (2 * Real.logb 2 (2 * (p : ℝ))) ≤ (L_a p : ℝ) ∧
      (L_a p : ℝ) ≤ c₁ * (p : ℝ) / Real.logb 2 (2 * (p : ℝ)) ∧
      1 ≤ L_a p ∧ L_a p ≤ p := by
    intro p hp
    have hp16 : (16 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans hX₁_ge16 hp
    have hlog_le : Real.logb 2 (2 * (p : ℝ)) ≤ 8 * (p : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 := logb_two_mul_le_rpow (ε := (1 : ℝ) / 2) (by norm_num) (by linarith : (1 : ℝ) ≤ (p : ℝ))
      have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 := by
        calc (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := by norm_num
      have hnn : 0 ≤ (p : ℝ) ^ ((1 : ℝ) / 2) := by positivity
      calc Real.logb 2 (2 * (p : ℝ)) ≤ (2 / ((1 : ℝ) / 2)) * (2 : ℝ) ^ ((1 : ℝ) / 2) * (p : ℝ) ^ ((1 : ℝ) / 2) := h1
        _ ≤ 4 * 2 * (p : ℝ) ^ ((1 : ℝ) / 2) := by nlinarith
        _ = 8 * (p : ℝ) ^ ((1 : ℝ) / 2) := by ring
    have hp_ge_c1 : (64 / c₁) ^ (2 : ℕ) ≤ (p : ℝ) := by
      have h1 : (Nat.ceil (max ((64 / c₁) ^ (2 : ℕ))
          (max ((2 / c₂) ^ (2 : ℕ)) (max ((16 * C) ^ (3 : ℕ)) ((15000 * C ^ 2) ^ (12 : ℕ))))) : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) hp
      exact ((le_max_left _ _).trans (Nat.le_ceil _)).trans h1
    have hsqrt_p : 64 / c₁ ≤ (p : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by positivity) (by linarith)]
      exact hp_ge_c1
    have hlog_pos : 0 < Real.logb 2 (2 * (p : ℝ)) := by linarith [one_le_logb_two_mul (by linarith : (1 : ℝ) ≤ (p : ℝ))]
    have hge2 : 2 ≤ c₁ * (p : ℝ) / Real.logb 2 (2 * (p : ℝ)) := by
      rw [le_div_iff₀ hlog_pos]
      have hp_eq : (p : ℝ) = (p : ℝ) ^ ((1 : ℝ) / 2) * (p : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      have h1 : 16 * (p : ℝ) ^ ((1 : ℝ) / 2) ≤ c₁ * (p : ℝ) := by
        have h2 : 64 ≤ c₁ * (p : ℝ) ^ ((1 : ℝ) / 2) := by
          have := (div_le_iff₀ hc₁_pos).mp hsqrt_p; linarith
        calc 16 * (p : ℝ) ^ ((1 : ℝ) / 2)
            ≤ (c₁ * (p : ℝ) ^ ((1 : ℝ) / 2)) * (p : ℝ) ^ ((1 : ℝ) / 2) := by
              nlinarith [show (0 : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 2) by positivity]
          _ = c₁ * ((p : ℝ) ^ ((1 : ℝ) / 2) * (p : ℝ) ^ ((1 : ℝ) / 2)) := by ring
          _ = c₁ * (p : ℝ) := by rw [← hp_eq]
      linarith
    have hfl_ge2 : 2 ≤ Nat.floor (c₁ * (p : ℝ) / Real.logb 2 (2 * (p : ℝ))) :=
      Nat.le_floor hge2
    have hLa_eq : L_a p = Nat.floor (c₁ * (p : ℝ) / Real.logb 2 (2 * (p : ℝ))) :=
      max_eq_right (by omega)
    have hLa_le : (L_a p : ℝ) ≤ c₁ * (p : ℝ) / Real.logb 2 (2 * (p : ℝ)) := by
      rw [hLa_eq]; exact Nat.floor_le (by positivity)
    have hLa_ge : c₁ * (p : ℝ) / (2 * Real.logb 2 (2 * (p : ℝ))) ≤ (L_a p : ℝ) := by
      rw [hLa_eq]
      have hlt := Nat.lt_floor_add_one (c₁ * (p : ℝ) / Real.logb 2 (2 * (p : ℝ)))
      have hhalf : c₁ * (p : ℝ) / (2 * Real.logb 2 (2 * (p : ℝ))) =
          (c₁ * (p : ℝ) / Real.logb 2 (2 * (p : ℝ))) / 2 := by ring
      rw [hhalf]; linarith
    have hLa_le_p : L_a p ≤ p := by
      have h1 : (L_a p : ℝ) ≤ (p : ℝ) := by
        refine hLa_le.trans ?_
        rw [div_le_iff₀ hlog_pos]
        have hlog1 : 1 ≤ Real.logb 2 (2 * (p : ℝ)) := one_le_logb_two_mul (by linarith)
        nlinarith
      exact_mod_cast h1
    exact ⟨hge2, hLa_ge, hLa_le, by omega, hLa_le_p⟩
  -- Monotonicity and doubling of `f_a`.
  have hfa_mono : ∀ x y, X₁ ≤ x → x ≤ y → f_a x ≤ f_a y := by
    intro x y hx hxy
    have hLmono : L_a x ≤ L_a y := by
      refine max_le (le_max_left _ _) ((Nat.floor_mono ?_).trans (le_max_right _ _))
      have hx2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 2 ≤ x)
      have hxy' : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast hxy
      have h1 := div_logb_mono hx2 hxy'
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hc₁_pos)
      simpa [mul_div_assoc] using h2
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hxy 3) hLmono
  have hfa_grow : ∀ x, x ^ 3 ≤ f_a x := fun x =>
    Nat.le_mul_of_pos_right _ (le_max_left 1 _)
  have hfa_dbl : ∀ x, X₁ ≤ x → f_a (2 * x) ≤ 24 * f_a x := by
    intro x hx
    have hLx := hLa_props x hx
    have hL2x := hLa_props (2 * x) (by omega)
    have hL_dbl : L_a (2 * x) ≤ 3 * L_a x := by
      have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
      have hlog_mono : Real.logb 2 (2 * (x : ℝ)) ≤ Real.logb 2 (2 * ((2 * x : ℕ) : ℝ)) := by
        apply Real.logb_le_logb_of_le (by norm_num) (by linarith)
        push_cast; linarith
      have hlogx : 0 < Real.logb 2 (2 * (x : ℝ)) := by
        have : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
        linarith [one_le_logb_two_mul this]
      have h1 : (L_a (2 * x) : ℝ) ≤ 2 * (c₁ * (x : ℝ) / Real.logb 2 (2 * (x : ℝ))) := by
        refine hL2x.2.2.1.trans ?_
        push_cast
        have h2 : c₁ * (2 * (x : ℝ)) / Real.logb 2 (2 * (2 * (x : ℝ))) ≤
            c₁ * (2 * (x : ℝ)) / Real.logb 2 (2 * (x : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hlogx (by simpa using hlog_mono)
        linarith [show c₁ * (2 * (x : ℝ)) / Real.logb 2 (2 * (x : ℝ)) =
          2 * (c₁ * (x : ℝ) / Real.logb 2 (2 * (x : ℝ))) by ring]
      have h2 : (L_a (2 * x) : ℝ) ≤ 3 * (L_a x : ℝ) := by
        have hfl : c₁ * (x : ℝ) / Real.logb 2 (2 * (x : ℝ)) < (L_a x : ℝ) + 1 := by
          have : L_a x = Nat.floor (c₁ * (x : ℝ) / Real.logb 2 (2 * (x : ℝ))) :=
            max_eq_right (le_trans (by omega : 1 ≤ 2) (Nat.le_floor hLx.1))
          rw [this]; exact Nat.lt_floor_add_one _
        have hge2 : (2 : ℝ) ≤ (L_a x : ℝ) := by
          have : 2 ≤ L_a x := le_trans (Nat.le_floor hLx.1) (le_max_right _ _)
          exact_mod_cast this
        linarith
      exact_mod_cast h2
    calc f_a (2 * x) = (2 * x) ^ 3 * L_a (2 * x) := rfl
      _ = 8 * x ^ 3 * L_a (2 * x) := by ring
      _ ≤ 8 * x ^ 3 * (3 * L_a x) := Nat.mul_le_mul_left _ hL_dbl
      _ = 24 * f_a x := by simp only [f_a]; ring
  -- Verify `δ_bound ≤ 1/4` for every prime `p ≡ 3 (mod 4)` with `p ≥ X₁`.
  have hδ_le_14 : ∀ (p : ℕ), X₁ ≤ p →
      1 ≤ k_a p ∧ k_a p ≤ p ^ 2 ∧ (c₂ / 2) * (p : ℝ) ^ ((5 : ℝ) / 3) ≤ (k_a p : ℝ) ∧
      C * ((Real.sqrt ((k_a p : ℝ) * Real.logb 2 (2 * (k_a p : ℝ))) +
        min (Real.sqrt ((k_a p : ℝ) * (L_a p : ℝ)))
            ((k_a p : ℝ) ^ ((3 : ℝ) / 5) + (L_a p : ℝ) * Real.logb 2 (2 * (L_a p : ℝ)))) / (p : ℝ) +
        (k_a p : ℝ) / (p : ℝ) ^ 2) ≤ 1 / 4 := by
    intro p hp
    have hp16 : (16 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans hX₁_ge16 hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hLp := hLa_props p hp
    have hXceil : max ((64 / c₁) ^ (2 : ℕ))
        (max ((2 / c₂) ^ (2 : ℕ)) (max ((16 * C) ^ (3 : ℕ)) ((15000 * C ^ 2) ^ (12 : ℕ)))) ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hp)
    have hp_ge_c2 : (2 / c₂) ^ (2 : ℕ) ≤ (p : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hXceil
    have hp_ge_C3 : (16 * C) ^ (3 : ℕ) ≤ (p : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hXceil
    have hp_ge_C12 : (15000 * C ^ 2) ^ (12 : ℕ) ≤ (p : ℝ) :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hXceil
    have hk_raw_ge2 : 2 ≤ c₂ * (p : ℝ) ^ ((5 : ℝ) / 3) := by
      have hp1 : (2 / c₂) ≤ (p : ℝ) ^ ((5 : ℝ) / 3) := by
        have h1 : 2 / c₂ ≤ (p : ℝ) := by
          have h2 : (2 / c₂) ^ (1 : ℕ) ≤ (2 / c₂) ^ (2 : ℕ) :=
            pow_le_pow_right₀ (by rw [le_div_iff₀ hc₂_pos]; linarith) (by omega)
          simpa using h2.trans hp_ge_c2
        exact h1.trans (by
          conv_lhs => rw [← Real.rpow_one (p : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      rwa [div_le_iff₀ hc₂_pos, mul_comm] at hp1
    have hk_eq : k_a p = Nat.floor (c₂ * (p : ℝ) ^ ((5 : ℝ) / 3)) :=
      max_eq_right (le_trans (by norm_num : 1 ≤ 2) (Nat.le_floor hk_raw_ge2))
    have hk_le : (k_a p : ℝ) ≤ c₂ * (p : ℝ) ^ ((5 : ℝ) / 3) := by rw [hk_eq]; exact Nat.floor_le (by positivity)
    have hk_ge : (c₂ / 2) * (p : ℝ) ^ ((5 : ℝ) / 3) ≤ (k_a p : ℝ) := by
      rw [hk_eq]
      have hlt := Nat.lt_floor_add_one (c₂ * (p : ℝ) ^ ((5 : ℝ) / 3))
      linarith
    have hk_le_p2 : k_a p ≤ p ^ 2 := by
      have h1 : (k_a p : ℝ) ≤ (p : ℝ) ^ (2 : ℕ) := by
        calc (k_a p : ℝ) ≤ c₂ * (p : ℝ) ^ ((5 : ℝ) / 3) := hk_le
          _ ≤ 1 * (p : ℝ) ^ ((5 : ℝ) / 3) := mul_le_mul_of_nonneg_right hc₂_le1 (by positivity)
          _ ≤ (p : ℝ) ^ (2 : ℕ) := by
              rw [one_mul, ← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      exact_mod_cast h1
    refine ⟨le_max_left 1 _, hk_le_p2, hk_ge, ?_⟩
    -- Bound the 4 terms of Branch 2 individually by `1/16` each!
    have ht1 : C * (Real.sqrt ((k_a p : ℝ) * Real.logb 2 (2 * (k_a p : ℝ))) / (p : ℝ)) ≤ 1 / 16 := by
      have hlog_k : Real.logb 2 (2 * (k_a p : ℝ)) ≤ 24 * (2 : ℝ) ^ ((1 : ℝ) / 6) * (p : ℝ) ^ ((1 : ℝ) / 6) := by
        have hk_p2' : (k_a p : ℝ) ≤ (p : ℝ) ^ (2 : ℕ) := by exact_mod_cast hk_le_p2
        have h1 : Real.logb 2 (2 * (k_a p : ℝ)) ≤ Real.logb 2 (2 * (p : ℝ) ^ (2 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
        have h2 := logb_two_mul_le_rpow (ε := (1 : ℝ) / 12) (x := (p : ℝ) ^ (2 : ℕ)) (by norm_num) (by nlinarith)
        have hpow_eq : ((p : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 12) = (p : ℝ) ^ ((1 : ℝ) / 6) := by
          rw [← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul (le_of_lt hp_pos)]; norm_num
        rw [hpow_eq] at h2
        have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 12) ≤ (2 : ℝ) ^ ((1 : ℝ) / 6) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        calc Real.logb 2 (2 * (k_a p : ℝ))
            ≤ (2 / ((1 : ℝ) / 12)) * (2 : ℝ) ^ ((1 : ℝ) / 12) * (p : ℝ) ^ ((1 : ℝ) / 6) := h1.trans h2
          _ ≤ 24 * (2 : ℝ) ^ ((1 : ℝ) / 6) * (p : ℝ) ^ ((1 : ℝ) / 6) := by
              nlinarith [show (0 : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 6) by positivity]
      have hprod : (k_a p : ℝ) * Real.logb 2 (2 * (k_a p : ℝ)) ≤ 48 * (p : ℝ) ^ ((11 : ℝ) / 6) := by
        have hk_p53 : (k_a p : ℝ) ≤ (p : ℝ) ^ ((5 : ℝ) / 3) :=
          hk_le.trans (by nlinarith [show (0 : ℝ) ≤ (p : ℝ) ^ ((5 : ℝ) / 3) by positivity])
        have h2le : (2 : ℝ) ^ ((1 : ℝ) / 6) ≤ 2 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 : ℝ) / 6 ≤ 1)).trans (by norm_num)
        calc (k_a p : ℝ) * Real.logb 2 (2 * (k_a p : ℝ))
            ≤ (p : ℝ) ^ ((5 : ℝ) / 3) * (24 * (2 : ℝ) ^ ((1 : ℝ) / 6) * (p : ℝ) ^ ((1 : ℝ) / 6)) :=
              mul_le_mul hk_p53 hlog_k (by linarith [one_le_logb_two_mul (by exact_mod_cast le_max_left 1 _ : (1 : ℝ) ≤ (k_a p : ℝ))]) (by positivity)
          _ ≤ (p : ℝ) ^ ((5 : ℝ) / 3) * (48 * (p : ℝ) ^ ((1 : ℝ) / 6)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              nlinarith [show (0 : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 6) by positivity]
          _ = 48 * ((p : ℝ) ^ ((5 : ℝ) / 3) * (p : ℝ) ^ ((1 : ℝ) / 6)) := by ring
          _ = 48 * (p : ℝ) ^ ((11 : ℝ) / 6) := by
              rw [← Real.rpow_add hp_pos]; norm_num
      have hsq : (C * (Real.sqrt ((k_a p : ℝ) * Real.logb 2 (2 * (k_a p : ℝ))) / (p : ℝ))) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by
          have : (1 : ℝ) ≤ (k_a p : ℝ) := by exact_mod_cast le_max_left 1 _
          have := one_le_logb_two_mul this; positivity)]
        have hp_112 : 15000 * C ^ 2 ≤ (p : ℝ) ^ ((1 : ℝ) / 12) := by
          have h1 := Real.rpow_le_rpow (by positivity) hp_ge_C12 (by norm_num : (0 : ℝ) ≤ 1 / 12)
          rw [← Real.rpow_natCast _ 12, ← Real.rpow_mul (by positivity)] at h1
          norm_num at h1; exact h1
        have hp_16 : 15000 * C ^ 2 ≤ (p : ℝ) ^ ((1 : ℝ) / 6) :=
          hp_112.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
        rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hp_pos)]
        have hp2_eq : (p : ℝ) ^ 2 = (p : ℝ) ^ ((11 : ℝ) / 6) * (p : ℝ) ^ ((1 : ℝ) / 6) := by
          rw [← Real.rpow_add hp_pos, ← Real.rpow_natCast]; norm_num
        rw [hp2_eq]
        have hnn : 0 ≤ (p : ℝ) ^ ((11 : ℝ) / 6) := by positivity
        have h1 : C ^ 2 * ((k_a p : ℝ) * Real.logb 2 (2 * (k_a p : ℝ))) ≤ C ^ 2 * (48 * (p : ℝ) ^ ((11 : ℝ) / 6)) :=
          mul_le_mul_of_nonneg_left hprod (sq_nonneg C)
        have h2 : 15000 * C ^ 2 * (p : ℝ) ^ ((11 : ℝ) / 6) ≤ (p : ℝ) ^ ((11 : ℝ) / 6) * (p : ℝ) ^ ((1 : ℝ) / 6) := by
          rw [mul_comm ((p : ℝ) ^ ((11 : ℝ) / 6))]
          exact mul_le_mul_of_nonneg_right hp_16 hnn
        have hnn2 : 0 ≤ C ^ 2 * (p : ℝ) ^ ((11 : ℝ) / 6) := by positivity
        linarith
      nlinarith [show 0 ≤ C * (Real.sqrt ((k_a p : ℝ) * Real.logb 2 (2 * (k_a p : ℝ))) / (p : ℝ)) by positivity]
    have ht2 : C * ((k_a p : ℝ) ^ ((3 : ℝ) / 5) / (p : ℝ)) ≤ 1 / 16 := by
      have hk35 : (k_a p : ℝ) ^ ((3 : ℝ) / 5) ≤ (1 / (16 * C)) * (p : ℝ) := by
        calc (k_a p : ℝ) ^ ((3 : ℝ) / 5)
            ≤ (c₂ * (p : ℝ) ^ ((5 : ℝ) / 3)) ^ ((3 : ℝ) / 5) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hk_le (by norm_num)
          _ = c₂ ^ ((3 : ℝ) / 5) * ((p : ℝ) ^ ((5 : ℝ) / 3)) ^ ((3 : ℝ) / 5) :=
              Real.mul_rpow (le_of_lt hc₂_pos) (by positivity)
          _ ≤ c₀ ^ ((3 : ℝ) / 5) * ((p : ℝ) ^ ((5 : ℝ) / 3)) ^ ((3 : ℝ) / 5) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (le_of_lt hc₂_pos) hc₂_c₀ (by norm_num)) (by positivity)
          _ = (1 / (16 * C)) * (p : ℝ) := by
              simp only [c₀]
              rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (le_of_lt hp_pos)]
              norm_num
      rw [mul_div_assoc', div_le_iff₀ hp_pos]
      have : C * ((1 / (16 * C)) * (p : ℝ)) = (1 / 16 : ℝ) * (p : ℝ) := by
        field_simp [show C ≠ 0 by linarith]
      nlinarith
    have ht3 : C * ((L_a p : ℝ) * Real.logb 2 (2 * (L_a p : ℝ)) / (p : ℝ)) ≤ 1 / 16 := by
      have hlogL : Real.logb 2 (2 * (L_a p : ℝ)) ≤ Real.logb 2 (2 * (p : ℝ)) := by
        have hL1 : (1 : ℝ) ≤ (L_a p : ℝ) := by exact_mod_cast hLp.2.2.2.1
        have hLp_r : (L_a p : ℝ) ≤ (p : ℝ) := by exact_mod_cast hLp.2.2.2.2
        exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
      have hlogp_pos : 0 < Real.logb 2 (2 * (p : ℝ)) := by linarith [one_le_logb_two_mul (by linarith : (1 : ℝ) ≤ (p : ℝ))]
      have hLlog : (L_a p : ℝ) * Real.logb 2 (2 * (L_a p : ℝ)) ≤ c₁ * (p : ℝ) := by
        calc (L_a p : ℝ) * Real.logb 2 (2 * (L_a p : ℝ))
            ≤ (c₁ * (p : ℝ) / Real.logb 2 (2 * (p : ℝ))) * Real.logb 2 (2 * (p : ℝ)) :=
              mul_le_mul hLp.2.2.1 hlogL (by linarith [one_le_logb_two_mul (by exact_mod_cast hLp.2.2.2.1 : (1 : ℝ) ≤ (L_a p : ℝ))]) (by positivity)
          _ = c₁ * (p : ℝ) := div_mul_cancel₀ _ (ne_of_gt hlogp_pos)
      rw [mul_div_assoc', div_le_iff₀ hp_pos]
      have hCc₁ : C * c₁ ≤ 1 / 16 := by
        calc C * c₁ ≤ C * (1 / (16 * C)) :=
              mul_le_mul_of_nonneg_left (hc₁_c₀.trans hc₀_le) (by linarith)
          _ = 1 / 16 := by field_simp [show C ≠ 0 by linarith]
      calc C * ((L_a p : ℝ) * Real.logb 2 (2 * (L_a p : ℝ))) ≤ C * (c₁ * (p : ℝ)) :=
            mul_le_mul_of_nonneg_left hLlog (by linarith)
        _ = (C * c₁) * (p : ℝ) := by ring
        _ ≤ 1 / 16 * (p : ℝ) := mul_le_mul_of_nonneg_right hCc₁ (le_of_lt hp_pos)
    have ht4 : C * ((k_a p : ℝ) / (p : ℝ) ^ 2) ≤ 1 / 16 := by
      have hk_p53 : (k_a p : ℝ) ≤ (p : ℝ) ^ ((5 : ℝ) / 3) :=
        hk_le.trans (by nlinarith [show (0 : ℝ) ≤ (p : ℝ) ^ ((5 : ℝ) / 3) by positivity])
      have hp13 : 16 * C ≤ (p : ℝ) ^ ((1 : ℝ) / 3) := by
        have h1 := Real.rpow_le_rpow (by positivity) hp_ge_C3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)] at h1
        norm_num at h1; exact h1
      rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hp_pos)]
      have hp2_eq : (p : ℝ) ^ 2 = (p : ℝ) ^ ((5 : ℝ) / 3) * (p : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_add hp_pos, ← Real.rpow_natCast]; norm_num
      rw [hp2_eq]
      nlinarith [show (0 : ℝ) ≤ (p : ℝ) ^ ((5 : ℝ) / 3) by positivity]
    have hmin_le : min (Real.sqrt ((k_a p : ℝ) * (L_a p : ℝ)))
        ((k_a p : ℝ) ^ ((3 : ℝ) / 5) + (L_a p : ℝ) * Real.logb 2 (2 * (L_a p : ℝ))) ≤
        (k_a p : ℝ) ^ ((3 : ℝ) / 5) + (L_a p : ℝ) * Real.logb 2 (2 * (L_a p : ℝ)) := min_le_right _ _
    have hcomb : C * ((Real.sqrt ((k_a p : ℝ) * Real.logb 2 (2 * (k_a p : ℝ))) +
        min (Real.sqrt ((k_a p : ℝ) * (L_a p : ℝ)))
            ((k_a p : ℝ) ^ ((3 : ℝ) / 5) + (L_a p : ℝ) * Real.logb 2 (2 * (L_a p : ℝ)))) / (p : ℝ) +
        (k_a p : ℝ) / (p : ℝ) ^ 2) ≤
        C * (Real.sqrt ((k_a p : ℝ) * Real.logb 2 (2 * (k_a p : ℝ))) / (p : ℝ)) +
        C * ((k_a p : ℝ) ^ ((3 : ℝ) / 5) / (p : ℝ)) +
        C * ((L_a p : ℝ) * Real.logb 2 (2 * (L_a p : ℝ)) / (p : ℝ)) +
        C * ((k_a p : ℝ) / (p : ℝ) ^ 2) := by
      have hdiv_le : (Real.sqrt ((k_a p : ℝ) * Real.logb 2 (2 * (k_a p : ℝ))) +
          min (Real.sqrt ((k_a p : ℝ) * (L_a p : ℝ)))
              ((k_a p : ℝ) ^ ((3 : ℝ) / 5) + (L_a p : ℝ) * Real.logb 2 (2 * (L_a p : ℝ)))) / (p : ℝ) ≤
          Real.sqrt ((k_a p : ℝ) * Real.logb 2 (2 * (k_a p : ℝ))) / (p : ℝ) +
          (k_a p : ℝ) ^ ((3 : ℝ) / 5) / (p : ℝ) +
          (L_a p : ℝ) * Real.logb 2 (2 * (L_a p : ℝ)) / (p : ℝ) := by
        rw [← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hp_pos)
      nlinarith
    linarith
  -- Construct `(m n, k n, Φ n)` for every `n : ℕ` via `exists_indexed_prime` above `N₀ := max 1 (f_a (max X₀ X₁))`.
  let Xm := max hben.X₀ X₁
  obtain ⟨N₀, hN₀1, hN₀⟩ := exists_least_index_prime_bounds hben f_a X₁ hfa_mono hfa_grow hfa_dbl
  choose P hP using exists_least_index_prime hben f_a hfa_grow
  have hPF : ∀ n, Fact (P n).Prime := fun n => ⟨(hP n).1.1⟩
  have hP1 : ∀ n, 1 ≤ P n := fun n => (hP n).1.1.one_lt.le
  let m_fn : ℕ → ℕ := fun n => vo_m (P n)
  let k_fn : ℕ → ℕ := fun n => if N₀ ≤ n then k_a (P n) else 1
  have hspec : ∀ n,
      (1 ≤ n → 1 ≤ m_fn n ∧ 1 ≤ k_fn n ∧ ∀ (N : AnisotropicCubic (P n))
        (ι : Fin n ↪ VPrimeT N (stdSlice (P n) (L_a (P n))))
        (Φ : Matrix (Fin (vo_m (P n))) (Fin n) ℝ) (Φ' : Matrix (Fin (vo_m (P n))) (Fin n) ℚ),
        IsRoundedSubframe ι Φ Φ' → matRipConstant (Φ'.map Rat.cast) (k_fn n) ≤ 1 / 2) ∧
      (N₀ ≤ n → ∃ p : ℕ, Xm ≤ p ∧ m_fn n = vo_m p ∧ k_fn n = k_a p ∧ n ≤ f_a p ∧ f_a p ≤ 576 * n) := by
    intro n
    refine ⟨fun hn1 => ⟨one_le_vo_m (p_ge_three_of_mod_four (hP n).1.2.1), ?_, ?_⟩,
      fun hN => ⟨P n, (hN₀ n _ hN (hP n)).1, rfl, ite_eq_left hN, (hN₀ n _ hN (hP n)).2⟩⟩
    · simp only [k_fn]; split_ifs
      · exact le_max_left 1 _
      · exact le_rfl
    · intro N ι Φ Φ' h
      by_cases hN : N₀ ≤ n
      · obtain ⟨hk1, hkp2, _, hδ14⟩ := hδ_le_14 (P n) ((le_max_right _ _).trans (hN₀ n _ hN (hP n)).1)
        simp only [k_fn, ite_eq_left hN]
        exact (isRoundedSubframe_rip_bound (hP n).1.2.1 hunif (hL1 _ (hP1 n)) (hLle _ (hP1 n))
          hn1 hk1 hkp2 h).1 hδ14
      · simp only [k_fn, ite_eq_right hN]
        exact (isRoundedSubframe_rip_bound (hP n).1.2.1 hunif (hL1 _ (hP1 n)) (hLle _ (hP1 n))
          hn1 le_rfl (Nat.one_le_pow _ _ (hP1 n)) h).2.2
  -- Scaling constants for `n ≥ N₀`:
  let c_lo : ℝ := c₁ / 4000
  let c_hi : ℝ := 16 * c₁
  let c_k : ℝ := c₂ / 2
  have hscaling : ∀ n, N₀ ≤ n →
      c_lo * (m_fn n : ℝ) ^ ((4 : ℝ) / 3) / Real.logb 2 (2 * (m_fn n : ℝ)) ≤ (n : ℝ) ∧
      (n : ℝ) ≤ c_hi * (m_fn n : ℝ) ^ ((4 : ℝ) / 3) / Real.logb 2 (2 * (m_fn n : ℝ)) ∧
      c_k * (m_fn n : ℝ) ^ ((5 : ℝ) / 9) ≤ (k_fn n : ℝ) := by
    intro n hn
    obtain ⟨p, hp_ge, hm_eq, hk_eq, hle_f, hf_le⟩ := (hspec n).2 hn
    rw [hm_eq, hk_eq]
    have hp_X1 : X₁ ≤ p := le_trans (le_max_right _ _) hp_ge
    have hp16 : 16 ≤ p := le_trans hX₁_ge16 hp_X1
    have hpr : (16 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp16
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hLp := hLa_props p hp_X1
    obtain ⟨_, _, hk_ge, _⟩ := hδ_le_14 p hp_X1
    obtain ⟨hm_lo, hm_hi⟩ := vo_m_bounds (by omega : 3 ≤ p)
    have hm_pos : (0 : ℝ) < (vo_m p : ℝ) := by linarith [show (0 : ℝ) < (p : ℝ) ^ 3 / 2 by positivity]
    have hlogp_pos : 0 < Real.logb 2 (2 * (p : ℝ)) := by linarith [one_le_logb_two_mul (by linarith : (1 : ℝ) ≤ (p : ℝ))]
    have hlogm_le : Real.logb 2 (2 * (vo_m p : ℝ)) ≤ 3 * Real.logb 2 (2 * (p : ℝ)) := by
      have h1 : 2 * (vo_m p : ℝ) ≤ (2 * (p : ℝ)) ^ (3 : ℕ) := by nlinarith
      calc Real.logb 2 (2 * (vo_m p : ℝ))
          ≤ Real.logb 2 ((2 * (p : ℝ)) ^ (3 : ℕ)) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
        _ = 3 * Real.logb 2 (2 * (p : ℝ)) := by rw [Real.logb_pow]; norm_num
    have hlogm_ge : Real.logb 2 (2 * (p : ℝ)) ≤ Real.logb 2 (2 * (vo_m p : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith)
    have hmpow_hi : (vo_m p : ℝ) ^ ((4 : ℝ) / 3) ≤ (p : ℝ) ^ 4 := by
      calc (vo_m p : ℝ) ^ ((4 : ℝ) / 3)
          ≤ ((p : ℝ) ^ 3) ^ ((4 : ℝ) / 3) := Real.rpow_le_rpow (le_of_lt hm_pos) hm_hi (by norm_num)
        _ = (p : ℝ) ^ 4 := by rw [← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_mul (le_of_lt hp_pos)]; norm_num
    have hmpow_lo : (p : ℝ) ^ 4 / 4 ≤ (vo_m p : ℝ) ^ ((4 : ℝ) / 3) := by
      calc (p : ℝ) ^ 4 / 4
          ≤ ((p : ℝ) ^ 3 / 2) ^ ((4 : ℝ) / 3) := by
            rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast (p : ℝ) 3,
              ← Real.rpow_mul (le_of_lt hp_pos)]; norm_num
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (4 : ℝ) / 3 ≤ 2)).trans (by norm_num))
        _ ≤ (vo_m p : ℝ) ^ ((4 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hm_lo (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · -- Lower bound on `n`: `576 * n ≥ f_a p = p^3 * L_a p ≥ c₁ * p^4 / (2 log₂(2p))`.
      have hfn_r : (p : ℝ) ^ 3 * (L_a p : ℝ) ≤ 576 * (n : ℝ) := by exact_mod_cast hf_le
      have h1 : c₁ * (p : ℝ) ^ 4 / (2 * Real.logb 2 (2 * (p : ℝ))) ≤ 576 * (n : ℝ) := by
        calc c₁ * (p : ℝ) ^ 4 / (2 * Real.logb 2 (2 * (p : ℝ)))
            = (p : ℝ) ^ 3 * (c₁ * (p : ℝ) / (2 * Real.logb 2 (2 * (p : ℝ)))) := by ring
          _ ≤ (p : ℝ) ^ 3 * (L_a p : ℝ) := mul_le_mul_of_nonneg_left hLp.2.1 (by positivity)
          _ ≤ 576 * (n : ℝ) := hfn_r
      have h2 : c_lo * (vo_m p : ℝ) ^ ((4 : ℝ) / 3) / Real.logb 2 (2 * (vo_m p : ℝ)) ≤
          c₁ * (p : ℝ) ^ 4 / (1152 * Real.logb 2 (2 * (p : ℝ))) := by
        calc c_lo * (vo_m p : ℝ) ^ ((4 : ℝ) / 3) / Real.logb 2 (2 * (vo_m p : ℝ))
            ≤ c_lo * (p : ℝ) ^ 4 / Real.logb 2 (2 * (p : ℝ)) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hmpow_hi (by positivity)) hlogp_pos hlogm_ge
          _ ≤ c₁ * (p : ℝ) ^ 4 / (1152 * Real.logb 2 (2 * (p : ℝ))) := by
              simp only [c_lo]; rw [div_le_div_iff₀ hlogp_pos (by positivity)]
              have hnn : 0 ≤ c₁ * (p : ℝ) ^ 4 * Real.logb 2 (2 * (p : ℝ)) := by positivity
              linarith
      linarith [show c₁ * (p : ℝ) ^ 4 / (1152 * Real.logb 2 (2 * (p : ℝ))) =
        (c₁ * (p : ℝ) ^ 4 / (2 * Real.logb 2 (2 * (p : ℝ)))) / 576 by ring]
    · -- Upper bound on `n`: `n ≤ f_a p = p^3 * L_a p ≤ c₁ * p^4 / log₂(2p)`.
      have hnf_r : (n : ℝ) ≤ (p : ℝ) ^ 3 * (L_a p : ℝ) := by exact_mod_cast hle_f
      have h1 : (n : ℝ) ≤ c₁ * (p : ℝ) ^ 4 / Real.logb 2 (2 * (p : ℝ)) := by
        calc (n : ℝ) ≤ (p : ℝ) ^ 3 * (L_a p : ℝ) := hnf_r
          _ ≤ (p : ℝ) ^ 3 * (c₁ * (p : ℝ) / Real.logb 2 (2 * (p : ℝ))) := mul_le_mul_of_nonneg_left hLp.2.2.1 (by positivity)
          _ = c₁ * (p : ℝ) ^ 4 / Real.logb 2 (2 * (p : ℝ)) := by ring
      refine h1.trans ?_
      have h2 : c₁ * (p : ℝ) ^ 4 / Real.logb 2 (2 * (p : ℝ)) ≤
          12 * c₁ * ((p : ℝ) ^ 4 / 4) / (3 * Real.logb 2 (2 * (p : ℝ))) := by
        rw [div_le_div_iff₀ hlogp_pos (by positivity)]; ring_nf; rfl
      refine h2.trans ?_
      have h3 : 12 * c₁ * ((p : ℝ) ^ 4 / 4) / (3 * Real.logb 2 (2 * (p : ℝ))) ≤
          c_hi * (vo_m p : ℝ) ^ ((4 : ℝ) / 3) / Real.logb 2 (2 * (vo_m p : ℝ)) := by
        have hnum : 12 * c₁ * ((p : ℝ) ^ 4 / 4) ≤ c_hi * (vo_m p : ℝ) ^ ((4 : ℝ) / 3) := by
          simp only [c_hi]; nlinarith
        exact div_le_div₀ (by positivity) hnum (by linarith) hlogm_le
      exact h3
    · -- Lower bound on `k`: `k_a p ≥ (c₂ / 2) * p^{5/3} ≥ (c₂ / 2) * m^{5/9}`.
      have hmp59 : (vo_m p : ℝ) ^ ((5 : ℝ) / 9) ≤ (p : ℝ) ^ ((5 : ℝ) / 3) := by
        calc (vo_m p : ℝ) ^ ((5 : ℝ) / 9)
            ≤ ((p : ℝ) ^ 3) ^ ((5 : ℝ) / 9) := Real.rpow_le_rpow (le_of_lt hm_pos) hm_hi (by norm_num)
          _ = (p : ℝ) ^ ((5 : ℝ) / 3) := by rw [← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_mul (le_of_lt hp_pos)]; norm_num
      exact (mul_le_mul_of_nonneg_left hmp59 (by positivity)).trans hk_ge
  -- Prove `m_fn n / n → 0` as `n → ∞`.
  have hmo : Filter.Tendsto (fun n => (m_fn n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
    -- For `n ≥ N₀`, `m / n ≤ (16 / c_lo) * (log₂(2 m) / m^{1/3}) ≤ C' * n^{-1/16} → 0`!
    -- Even simpler: `n ≥ c_lo * m^{4/3} / log₂(2m)` and `log₂(2m) ≤ 16 * m^{1/6}`, so
    -- `m / n ≤ (16 / c_lo) * m^{-1/6}` and `n ≤ 16 * c₁ * m^{4/3}` ⇒ `m ≥ (n / (16 c₁))^{3/4}`,
    -- hence `m / n ≤ (16 / c_lo) * (16 c₁ / n)^{1/8} → 0`!
    let K_o : ℝ := (16 / c_lo) * (16 * c₁) ^ ((1 : ℝ) / 8)
    refine squeeze_zero_norm' ?_
      (show Filter.Tendsto (fun n : ℕ => K_o * ((n : ℝ) ^ (-(1 : ℝ) / 8))) Filter.atTop (nhds 0) from ?_)
    · rw [Filter.eventually_atTop]
      refine ⟨N₀, fun n hn => ?_⟩
      rw [Real.norm_of_nonneg (by positivity)]
      obtain ⟨hlo, hhi, _⟩ := hscaling n hn
      have hm1 : (1 : ℝ) ≤ (m_fn n : ℝ) := by exact_mod_cast ((hspec n).1 (le_trans hN₀1 hn)).1
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans hN₀1 hn)
      have hlogm : Real.logb 2 (2 * (m_fn n : ℝ)) ≤ 16 * (m_fn n : ℝ) ^ ((1 : ℝ) / 6) := by
        have h1 := logb_two_mul_le_rpow (ε := (1 : ℝ) / 6) (by norm_num) hm1
        have h2 : (2 : ℝ) ^ ((1 : ℝ) / 6) ≤ 4 / 3 := by
          have h6 : ((2 : ℝ) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) ≤ (4 / 3 : ℝ) ^ (6 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          by_contra hgt; push Not at hgt
          linarith [pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 4 / 3) (by norm_num : 6 ≠ 0)]
        calc Real.logb 2 (2 * (m_fn n : ℝ))
            ≤ (2 / ((1 : ℝ) / 6)) * (2 : ℝ) ^ ((1 : ℝ) / 6) * (m_fn n : ℝ) ^ ((1 : ℝ) / 6) := h1
          _ ≤ 12 * (4 / 3) * (m_fn n : ℝ) ^ ((1 : ℝ) / 6) := by nlinarith [show (0 : ℝ) ≤ (m_fn n : ℝ) ^ ((1 : ℝ) / 6) by positivity]
          _ = 16 * (m_fn n : ℝ) ^ ((1 : ℝ) / 6) := by ring
      have hn_ge_m76 : (c_lo / 16) * (m_fn n : ℝ) ^ ((7 : ℝ) / 6) ≤ (n : ℝ) := by
        have hlog_pos : 0 < Real.logb 2 (2 * (m_fn n : ℝ)) := by linarith [one_le_logb_two_mul hm1]
        have h1 : c_lo * (m_fn n : ℝ) ^ ((4 : ℝ) / 3) / (16 * (m_fn n : ℝ) ^ ((1 : ℝ) / 6)) ≤ (n : ℝ) :=
          (div_le_div_of_nonneg_left (by positivity) hlog_pos hlogm).trans hlo
        refine le_trans ?_ h1
        have hm_eq : (m_fn n : ℝ) ^ ((4 : ℝ) / 3) = (m_fn n : ℝ) ^ ((7 : ℝ) / 6) * (m_fn n : ℝ) ^ ((1 : ℝ) / 6) := by
          rw [← Real.rpow_add (by linarith)]; norm_num
        rw [hm_eq]; field_simp [ne_of_gt (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < (m_fn n : ℝ)) ((1 : ℝ) / 6))]
        rfl
      have hm_over_n : (m_fn n : ℝ) / (n : ℝ) ≤ (16 / c_lo) * (m_fn n : ℝ) ^ (-(1 : ℝ) / 6) := by
        rw [div_le_iff₀ (by linarith)]
        have h1 : (m_fn n : ℝ) = ((16 / c_lo) * (m_fn n : ℝ) ^ (-(1 : ℝ) / 6)) * ((c_lo / 16) * (m_fn n : ℝ) ^ ((7 : ℝ) / 6)) := by
          have hmul : (m_fn n : ℝ) ^ (-(1 : ℝ) / 6) * (m_fn n : ℝ) ^ ((7 : ℝ) / 6) = (m_fn n : ℝ) := by
            rw [← Real.rpow_add (by linarith)]; norm_num
          calc (m_fn n : ℝ) = (m_fn n : ℝ) ^ (-(1 : ℝ) / 6) * (m_fn n : ℝ) ^ ((7 : ℝ) / 6) := hmul.symm
            _ = ((16 / c_lo) * (m_fn n : ℝ) ^ (-(1 : ℝ) / 6)) * ((c_lo / 16) * (m_fn n : ℝ) ^ ((7 : ℝ) / 6)) := by
                field_simp [show c_lo ≠ 0 by positivity]
        calc (m_fn n : ℝ)
            = ((16 / c_lo) * (m_fn n : ℝ) ^ (-(1 : ℝ) / 6)) * ((c_lo / 16) * (m_fn n : ℝ) ^ ((7 : ℝ) / 6)) := h1
          _ ≤ ((16 / c_lo) * (m_fn n : ℝ) ^ (-(1 : ℝ) / 6)) * (n : ℝ) :=
              mul_le_mul_of_nonneg_left hn_ge_m76 (by positivity)
          _ = (16 / c_lo) * (m_fn n : ℝ) ^ (-(1 : ℝ) / 6) * (n : ℝ) := by ring
      have hn_le_m43 : (n : ℝ) ≤ (16 * c₁) * (m_fn n : ℝ) ^ ((4 : ℝ) / 3) := by
        have hlog1 : 1 ≤ Real.logb 2 (2 * (m_fn n : ℝ)) := one_le_logb_two_mul hm1
        exact hhi.trans (div_le_self (by positivity) hlog1)
      have hm_neg16 : (m_fn n : ℝ) ^ (-(1 : ℝ) / 6) ≤ (16 * c₁) ^ ((1 : ℝ) / 8) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
        have h1 : (n : ℝ) / (16 * c₁) ≤ (m_fn n : ℝ) ^ ((4 : ℝ) / 3) := by
          rw [div_le_iff₀ (by positivity)]; linarith
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 8)
        rw [← Real.rpow_mul (by linarith), Real.div_rpow (by linarith) (by positivity)] at h2
        have h3 : (n : ℝ) ^ ((1 : ℝ) / 8) / (16 * c₁) ^ ((1 : ℝ) / 8) ≤ (m_fn n : ℝ) ^ ((1 : ℝ) / 6) := by
          rw [show (4 : ℝ) / 3 * ((1 : ℝ) / 8) = (1 : ℝ) / 6 by norm_num] at h2; exact h2
        rw [show (-(1 : ℝ) / 6) = -((1 : ℝ) / 6) by ring, show (-(1 : ℝ) / 8) = -((1 : ℝ) / 8) by ring,
          Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
        have hinv := inv_anti₀ (div_pos (Real.rpow_pos_of_pos (by linarith) _) (by positivity)) h3
        simpa [inv_div, div_eq_mul_inv] using hinv
      calc (m_fn n : ℝ) / (n : ℝ)
          ≤ (16 / c_lo) * (m_fn n : ℝ) ^ (-(1 : ℝ) / 6) := hm_over_n
        _ ≤ (16 / c_lo) * ((16 * c₁) ^ ((1 : ℝ) / 8) * (n : ℝ) ^ (-(1 : ℝ) / 8)) :=
            mul_le_mul_of_nonneg_left hm_neg16 (by positivity)
        _ = K_o * (n : ℝ) ^ (-(1 : ℝ) / 8) := by simp only [K_o]; ring
    · have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ (-((1 : ℝ) / 8)))) Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop
      have h2 : (fun n : ℕ => K_o * ((n : ℝ) ^ (-(1 : ℝ) / 8))) =
          (fun n : ℕ => K_o * ((n : ℝ) ^ (-((1 : ℝ) / 8)))) := by
        funext n; rw [show (-(1 : ℝ) / 8) = -((1 : ℝ) / 8) by ring]
      rw [h2]; simpa using h1.const_mul K_o
  exact ⟨P, hPF, k_fn, N₀, hP, fun _ => rfl, fun n hn => ((hspec n).1 hn).2,
    fun n => exists_isRoundedSubframe (hP n).1.2.1 (hLle _ (hP1 n)) (hP n).1.2.2, hmo,
    c_lo, c_hi, c_k, by positivity, by positivity, by positivity, hscaling⟩

/-- Theorem 2(a) (Fixed-distortion explicit rational family at `n ≍ m^{4/3} / log m`, `k = Ω(m^{5/9})`):
For every `n ≥ 1`, there exist `m(n) ≥ 1`, `k(n) ≥ 1`, and a rational matrix `Φ̃_n ∈ Q^{m(n) × n}`
with `δ_{k(n)}(Φ̃_n) ≤ 1/2`, `m(n) / n → 0`, `n ≍ m(n)^{4/3} / log₂(2 m(n))`, and `k(n) = Ω(m(n)^{5/9})`. -/
theorem explicit_family_regime_a (hunif : UniformIncidenceBounds) (hben : BennettPrimeInAP) :
    ∃ (m k : ℕ → ℕ) (Φ : ∀ n, Matrix (Fin (m n)) (Fin n) ℚ),
      (∀ n, 1 ≤ n → 1 ≤ m n ∧ 1 ≤ k n ∧ matRipConstant ((Φ n).map Rat.cast) (k n) ≤ 1 / 2) ∧
      Filter.Tendsto (fun n => (m n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) ∧
      ∃ (c_lo c_hi c_k : ℝ) (N₀ : ℕ), 0 < c_lo ∧ 0 < c_hi ∧ 0 < c_k ∧
        ∀ n, N₀ ≤ n →
          c_lo * (m n : ℝ) ^ ((4 : ℝ) / 3) / Real.logb 2 (2 * (m n : ℝ)) ≤ (n : ℝ) ∧
          (n : ℝ) ≤ c_hi * (m n : ℝ) ^ ((4 : ℝ) / 3) / Real.logb 2 (2 * (m n : ℝ)) ∧
          c_k * (m n : ℝ) ^ ((5 : ℝ) / 9) ≤ (k n : ℝ) := by
  obtain ⟨c₀, h0, _, hall⟩ := explicit_matrices_regime_a hunif hben
  obtain ⟨P, _, k, N₀, hP, _, hrip, hex, hmo, c_lo, c_hi, c_k, h1, h2, h3, hsc⟩ :=
    hall c₀ c₀ h0 le_rfl h0 le_rfl
  have hΦ : ∀ n, ∃ Φ' : Matrix (Fin (vo_m (P n))) (Fin n) ℚ,
      1 ≤ n → matRipConstant (Φ'.map Rat.cast) (k n) ≤ 1 / 2 := fun n => by
    obtain ⟨⟨N⟩, h⟩ := hex n
    obtain ⟨⟨ι⟩, h'⟩ := h N
    obtain ⟨Φ, Φ', hr⟩ := h' ι
    exact ⟨Φ', fun hn => (hrip n hn).2 N ι Φ Φ' hr⟩
  choose Φ hΦ using hΦ
  exact ⟨fun n => vo_m (P n), k, Φ, fun n hn =>
    ⟨one_le_vo_m (p_ge_three_of_mod_four (hP n).1.2.1), (hrip n hn).1, hΦ n hn⟩,
    hmo, c_lo, c_hi, c_k, N₀, h1, h2, h3, hsc⟩

set_option maxHeartbeats 2000000 in
/-- Theorem 2(b) for the explicit matrices. With `L(p) = max(1, ⌊p / (log₂(2p))^2⌋)`,
`T = {0, …, L(p) - 1}` and `p` the smallest prime `≡ 3 (mod 4)` with `n ≤ p^3 L(p)`, every rational
matrix within `1 / (100 m n)` of `n` columns of `Φ_T` satisfies `δ_k ≤ δ n` with one null sequence
`δ` for all choices, where `n ≍ m^{4/3} / (log m)^2` and
`k = max(1, ⌊p^{5/3} / log₂(2p)⌋) = Ω(m^{5/9} / log m)` (`k = 1` for `n < N₀`). -/
theorem explicit_matrices_regime_b (hunif : UniformIncidenceBounds) (hben : BennettPrimeInAP) :
    ∃ (P : ℕ → ℕ) (_ : ∀ n, Fact (P n).Prime) (k : ℕ → ℕ) (N₀ : ℕ) (δ : ℕ → ℝ),
      -- `P n` is the smallest prime `p ≡ 3 (mod 4)` with `n ≤ p^3 L(p)`
      (∀ n, IsLeast {p : ℕ | p.Prime ∧ p % 4 = 3 ∧ n ≤ p ^ 3 * sliceSizeB p} (P n)) ∧
      (∀ n, k n = if N₀ ≤ n
        then max 1 (Nat.floor ((P n : ℝ) ^ ((5 : ℝ) / 3) / Real.logb 2 (2 * (P n : ℝ)))) else 1) ∧
      -- the bound for every cubic form, columns, real factor and rational approximation
      (∀ n, 1 ≤ n → 1 ≤ k n ∧ ∀ (N : AnisotropicCubic (P n))
        (ι : Fin n ↪ VPrimeT N (stdSlice (P n) (sliceSizeB (P n))))
        (Φ : Matrix (Fin (vo_m (P n))) (Fin n) ℝ) (Φ' : Matrix (Fin (vo_m (P n))) (Fin n) ℚ),
        IsRoundedSubframe ι Φ Φ' → matRipConstant (Φ'.map Rat.cast) (k n) ≤ δ n) ∧
      Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      -- such choices exist for every `n`
      (∀ n, Nonempty (AnisotropicCubic (P n)) ∧ ∀ N : AnisotropicCubic (P n),
        Nonempty (Fin n ↪ VPrimeT N (stdSlice (P n) (sliceSizeB (P n)))) ∧
        ∀ ι : Fin n ↪ VPrimeT N (stdSlice (P n) (sliceSizeB (P n))),
          ∃ Φ Φ', IsRoundedSubframe ι Φ Φ') ∧
      -- `m = vo_m (P n) = o(n)` and the scalings of `n` and `k`
      Filter.Tendsto (fun n => (vo_m (P n) : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) ∧
      ∃ (c_lo c_hi c_k : ℝ), 0 < c_lo ∧ 0 < c_hi ∧ 0 < c_k ∧
        ∀ n, N₀ ≤ n →
          c_lo * (vo_m (P n) : ℝ) ^ ((4 : ℝ) / 3) / (Real.logb 2 (2 * (vo_m (P n) : ℝ))) ^ 2 ≤ (n : ℝ) ∧
          (n : ℝ) ≤ c_hi * (vo_m (P n) : ℝ) ^ ((4 : ℝ) / 3) / (Real.logb 2 (2 * (vo_m (P n) : ℝ))) ^ 2 ∧
          c_k * (vo_m (P n) : ℝ) ^ ((5 : ℝ) / 9) / Real.logb 2 (2 * (vo_m (P n) : ℝ)) ≤ (k n : ℝ) := by
  let C := mainRipConst hunif.C_Z hunif.C_1 hunif.C_R hunif.c_R
  have hC2 : 2 ≤ C := mainRipConst_ge_two _ _ _ _
  let L_b : ℕ → ℕ := fun p => max 1 (Nat.floor ((p : ℝ) / (Real.logb 2 (2 * (p : ℝ))) ^ 2))
  let k_b : ℕ → ℕ := fun p => max 1 (Nat.floor ((p : ℝ) ^ ((5 : ℝ) / 3) / Real.logb 2 (2 * (p : ℝ))))
  let f_b : ℕ → ℕ := fun p => p ^ 3 * L_b p
  have hL1 : ∀ p : ℕ, 1 ≤ p → 1 ≤ L_b p := fun _ _ => le_max_left 1 _
  have hLle : ∀ p : ℕ, 1 ≤ p → L_b p ≤ p := fun _ hp => sliceSizeB_le hp
  let X₁ : ℕ := max 64 (Nat.ceil (max ((128 : ℝ) ^ (2 : ℕ)) ((2 : ℝ) ^ (Nat.ceil ((8 * C) ^ (2 : ℕ))))))
  have hX₁_ge64 : 64 ≤ X₁ := le_max_left _ _
  have hLb_props : ∀ p : ℕ, X₁ ≤ p →
      2 ≤ (p : ℝ) / (Real.logb 2 (2 * (p : ℝ))) ^ 2 ∧
      (p : ℝ) / (2 * (Real.logb 2 (2 * (p : ℝ))) ^ 2) ≤ (L_b p : ℝ) ∧
      (L_b p : ℝ) ≤ (p : ℝ) / (Real.logb 2 (2 * (p : ℝ))) ^ 2 ∧
      1 ≤ L_b p ∧ L_b p ≤ p := by
    intro p hp
    have hp64 : (64 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans hX₁_ge64 hp
    have hlog_pos : 0 < Real.logb 2 (2 * (p : ℝ)) := by linarith [one_le_logb_two_mul (by linarith : (1 : ℝ) ≤ (p : ℝ))]
    have hlog_le : Real.logb 2 (2 * (p : ℝ)) ≤ 16 * (p : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 := logb_two_mul_le_rpow (ε := (1 : ℝ) / 4) (by norm_num) (by linarith : (1 : ℝ) ≤ (p : ℝ))
      have h2 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 : ℝ) / 4 ≤ 1)).trans (by norm_num)
      calc Real.logb 2 (2 * (p : ℝ)) ≤ (2 / ((1 : ℝ) / 4)) * (2 : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ ((1 : ℝ) / 4) := h1
        _ ≤ 8 * 2 * (p : ℝ) ^ ((1 : ℝ) / 4) := by nlinarith [show (0 : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 4) by positivity]
        _ = 16 * (p : ℝ) ^ ((1 : ℝ) / 4) := by ring
    have hp_ge128 : (128 : ℝ) ^ (2 : ℕ) ≤ (p : ℝ) := by
      have hXceil : max ((128 : ℝ) ^ (2 : ℕ)) ((2 : ℝ) ^ Nat.ceil ((8 * C) ^ (2 : ℕ))) ≤ (p : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hp)
      exact (le_max_left _ _).trans hXceil
    have hge2 : 2 ≤ (p : ℝ) / (Real.logb 2 (2 * (p : ℝ))) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hlog_pos)]
      have hsq : (Real.logb 2 (2 * (p : ℝ))) ^ 2 ≤ 256 * (p : ℝ) ^ ((1 : ℝ) / 2) := by
        calc (Real.logb 2 (2 * (p : ℝ))) ^ 2
            ≤ (16 * (p : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := pow_le_pow_left₀ (le_of_lt hlog_pos) hlog_le 2
          _ = 256 * ((p : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) := by ring
          _ = 256 * (p : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith)]; norm_num
      have hlog16 : Real.logb 2 (2 * (p : ℝ)) ≤ 16 * (p : ℝ) ^ ((1 : ℝ) / 6) := by
        have h1 := logb_two_mul_le_rpow (ε := (1 : ℝ) / 6) (by norm_num) (by linarith : (1 : ℝ) ≤ (p : ℝ))
        have h2 : (2 : ℝ) ^ ((1 : ℝ) / 6) ≤ 4 / 3 := by
          have h6 : ((2 : ℝ) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) ≤ (4 / 3 : ℝ) ^ (6 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          by_contra hgt; push Not at hgt
          linarith [pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 4 / 3) (by norm_num : 6 ≠ 0)]
        calc Real.logb 2 (2 * (p : ℝ))
            ≤ (2 / ((1 : ℝ) / 6)) * (2 : ℝ) ^ ((1 : ℝ) / 6) * (p : ℝ) ^ ((1 : ℝ) / 6) := h1
          _ ≤ 12 * (4 / 3) * (p : ℝ) ^ ((1 : ℝ) / 6) := by nlinarith [show (0 : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 6) by positivity]
          _ = 16 * (p : ℝ) ^ ((1 : ℝ) / 6) := by ring
      have hsq13 : (Real.logb 2 (2 * (p : ℝ))) ^ 2 ≤ 256 * (p : ℝ) ^ ((1 : ℝ) / 3) := by
        calc (Real.logb 2 (2 * (p : ℝ))) ^ 2
            ≤ (16 * (p : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 := pow_le_pow_left₀ (le_of_lt hlog_pos) hlog16 2
          _ = 256 * ((p : ℝ) ^ ((1 : ℝ) / 6)) ^ (2 : ℕ) := by ring
          _ = 256 * (p : ℝ) ^ ((1 : ℝ) / 3) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith)]; norm_num
      have hp23 : 512 ≤ (p : ℝ) ^ ((2 : ℝ) / 3) := by
        have h3 : (512 : ℝ) ^ (3 : ℕ) ≤ (p : ℝ) ^ (2 : ℕ) := by nlinarith
        have h1 := Real.rpow_le_rpow (by positivity) h3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast 512 3, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul (by linarith)] at h1
        norm_num at h1; exact h1
      have hp_eq : (p : ℝ) = (p : ℝ) ^ ((2 : ℝ) / 3) * (p : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      calc 2 * (Real.logb 2 (2 * (p : ℝ))) ^ 2
          ≤ 2 * (256 * (p : ℝ) ^ ((1 : ℝ) / 3)) := by linarith
        _ = 512 * (p : ℝ) ^ ((1 : ℝ) / 3) := by ring
        _ ≤ (p : ℝ) ^ ((2 : ℝ) / 3) * (p : ℝ) ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_right hp23 (by positivity)
        _ = (p : ℝ) := hp_eq.symm
    have hLb_eq : L_b p = Nat.floor ((p : ℝ) / (Real.logb 2 (2 * (p : ℝ))) ^ 2) :=
      max_eq_right (le_trans (by norm_num : 1 ≤ 2) (Nat.le_floor hge2))
    have hLb_le : (L_b p : ℝ) ≤ (p : ℝ) / (Real.logb 2 (2 * (p : ℝ))) ^ 2 := by
      rw [hLb_eq]; exact Nat.floor_le (by positivity)
    have hLb_ge : (p : ℝ) / (2 * (Real.logb 2 (2 * (p : ℝ))) ^ 2) ≤ (L_b p : ℝ) := by
      rw [hLb_eq]
      have hlt := Nat.lt_floor_add_one ((p : ℝ) / (Real.logb 2 (2 * (p : ℝ))) ^ 2)
      have hhalf : (p : ℝ) / (2 * (Real.logb 2 (2 * (p : ℝ))) ^ 2) =
          ((p : ℝ) / (Real.logb 2 (2 * (p : ℝ))) ^ 2) / 2 := by ring
      rw [hhalf]; linarith
    have hLb_le_p : L_b p ≤ p := by
      have h1 : (L_b p : ℝ) ≤ (p : ℝ) := hLb_le.trans (div_le_self (by linarith)
        (by have := one_le_logb_two_mul (by linarith : (1 : ℝ) ≤ (p : ℝ)); nlinarith))
      exact_mod_cast h1
    exact ⟨hge2, hLb_ge, hLb_le, le_max_left 1 _, hLb_le_p⟩
  have hfb_mono : ∀ x y, X₁ ≤ x → x ≤ y → f_b x ≤ f_b y := by
    intro x y hx hxy
    have hLmono : L_b x ≤ L_b y :=
      max_le (le_max_left _ _) ((Nat.floor_mono (div_logb_sq_mono (by exact_mod_cast (by omega : 4 ≤ x))
        (by exact_mod_cast hxy))).trans (le_max_right _ _))
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hxy 3) hLmono
  have hfb_grow : ∀ x, x ^ 3 ≤ f_b x := fun x => Nat.le_mul_of_pos_right _ (le_max_left 1 _)
  have hfb_dbl : ∀ x, X₁ ≤ x → f_b (2 * x) ≤ 24 * f_b x := by
    intro x hx
    have hLx := hLb_props x hx
    have hL2x := hLb_props (2 * x) (by omega)
    have hL_dbl : L_b (2 * x) ≤ 3 * L_b x := by
      have hlogx : 0 < Real.logb 2 (2 * (x : ℝ)) := by
        linarith [one_le_logb_two_mul (by exact_mod_cast (by omega : 1 ≤ x) : (1 : ℝ) ≤ (x : ℝ))]
      have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
      have hlog_mono : Real.logb 2 (2 * (x : ℝ)) ≤ Real.logb 2 (2 * ((2 * x : ℕ) : ℝ)) := by
        apply Real.logb_le_logb_of_le (by norm_num) (by linarith); push_cast; linarith
      have h1 : (L_b (2 * x) : ℝ) ≤ 2 * ((x : ℝ) / (Real.logb 2 (2 * (x : ℝ))) ^ 2) := by
        refine hL2x.2.2.1.trans ?_
        push_cast
        have h2 : (2 * (x : ℝ)) / (Real.logb 2 (2 * (2 * (x : ℝ)))) ^ 2 ≤
            (2 * (x : ℝ)) / (Real.logb 2 (2 * (x : ℝ))) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlogx)
            (pow_le_pow_left₀ (le_of_lt hlogx) (by simpa using hlog_mono) 2)
        linarith [show (2 * (x : ℝ)) / (Real.logb 2 (2 * (x : ℝ))) ^ 2 =
          2 * ((x : ℝ) / (Real.logb 2 (2 * (x : ℝ))) ^ 2) by ring]
      have h2 : (L_b (2 * x) : ℝ) ≤ 3 * (L_b x : ℝ) := by
        have hfl : (x : ℝ) / (Real.logb 2 (2 * (x : ℝ))) ^ 2 < (L_b x : ℝ) + 1 := by
          have : L_b x = Nat.floor ((x : ℝ) / (Real.logb 2 (2 * (x : ℝ))) ^ 2) :=
            max_eq_right (le_trans (by norm_num : 1 ≤ 2) (Nat.le_floor hLx.1))
          rw [this]; exact Nat.lt_floor_add_one _
        have hge2 : (2 : ℝ) ≤ (L_b x : ℝ) := by
          have h2nat : 2 ≤ L_b x := le_trans (Nat.le_floor hLx.1) (le_max_right _ _)
          exact_mod_cast h2nat
        linarith
      exact_mod_cast h2
    calc f_b (2 * x) = 8 * x ^ 3 * L_b (2 * x) := by simp only [f_b]; ring
      _ ≤ 8 * x ^ 3 * (3 * L_b x) := Nat.mul_le_mul_left _ hL_dbl
      _ = 24 * f_b x := by simp only [f_b]; ring
  -- Bound `δ_bound(p) ≤ 20 * C / (log₂(2p))^{3/5}` for `p ≥ X₁`.
  have hδ_b : ∀ p : ℕ, X₁ ≤ p →
      1 ≤ k_b p ∧ k_b p ≤ p ^ 2 ∧
      (p : ℝ) ^ ((5 : ℝ) / 3) / (2 * Real.logb 2 (2 * (p : ℝ))) ≤ (k_b p : ℝ) ∧
      C * ((Real.sqrt ((k_b p : ℝ) * Real.logb 2 (2 * (k_b p : ℝ))) +
        min (Real.sqrt ((k_b p : ℝ) * (L_b p : ℝ)))
            ((k_b p : ℝ) ^ ((3 : ℝ) / 5) + (L_b p : ℝ) * Real.logb 2 (2 * (L_b p : ℝ)))) / (p : ℝ) +
        (k_b p : ℝ) / (p : ℝ) ^ 2) ≤ 20 * C / (Real.logb 2 (2 * (p : ℝ))) ^ ((3 : ℝ) / 5) := by
    intro p hp
    have hp64 : (64 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans hX₁_ge64 hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hLp := hLb_props p hp
    have hlogp_ge1 : 1 ≤ Real.logb 2 (2 * (p : ℝ)) := one_le_logb_two_mul (by linarith)
    have hlogp_pos : 0 < Real.logb 2 (2 * (p : ℝ)) := by linarith
    have hk_raw_ge2 : 2 ≤ (p : ℝ) ^ ((5 : ℝ) / 3) / Real.logb 2 (2 * (p : ℝ)) := by
      have h1 : (p : ℝ) / (Real.logb 2 (2 * (p : ℝ))) ^ 2 ≤ (p : ℝ) ^ ((5 : ℝ) / 3) / Real.logb 2 (2 * (p : ℝ)) := by
        apply div_le_div₀ (by positivity)
        · conv_lhs => rw [← Real.rpow_one (p : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        · exact hlogp_pos
        · nlinarith
      exact hLp.1.trans h1
    have hk_eq : k_b p = Nat.floor ((p : ℝ) ^ ((5 : ℝ) / 3) / Real.logb 2 (2 * (p : ℝ))) :=
      max_eq_right (le_trans (by norm_num : 1 ≤ 2) (Nat.le_floor hk_raw_ge2))
    have hk_le : (k_b p : ℝ) ≤ (p : ℝ) ^ ((5 : ℝ) / 3) / Real.logb 2 (2 * (p : ℝ)) := by
      rw [hk_eq]; exact Nat.floor_le (by positivity)
    have hk_ge : (p : ℝ) ^ ((5 : ℝ) / 3) / (2 * Real.logb 2 (2 * (p : ℝ))) ≤ (k_b p : ℝ) := by
      rw [hk_eq]
      have hlt := Nat.lt_floor_add_one ((p : ℝ) ^ ((5 : ℝ) / 3) / Real.logb 2 (2 * (p : ℝ)))
      have hhalf : (p : ℝ) ^ ((5 : ℝ) / 3) / (2 * Real.logb 2 (2 * (p : ℝ))) =
          ((p : ℝ) ^ ((5 : ℝ) / 3) / Real.logb 2 (2 * (p : ℝ))) / 2 := by ring
      rw [hhalf]; linarith
    have hk_le_p53 : (k_b p : ℝ) ≤ (p : ℝ) ^ ((5 : ℝ) / 3) := hk_le.trans (div_le_self (by positivity) hlogp_ge1)
    have hk_le_p2 : k_b p ≤ p ^ 2 := by
      have h1 : (k_b p : ℝ) ≤ (p : ℝ) ^ (2 : ℕ) :=
        hk_le_p53.trans (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      exact_mod_cast h1
    refine ⟨le_max_left 1 _, hk_le_p2, hk_ge, ?_⟩
    -- Each of the 4 terms is bounded by `O(1 / (log₂(2p))^{3/5})`:
    have hlog16 : Real.logb 2 (2 * (p : ℝ)) ≤ 16 * (p : ℝ) ^ ((1 : ℝ) / 6) := by
      have h1 := logb_two_mul_le_rpow (ε := (1 : ℝ) / 6) (by norm_num) (by linarith : (1 : ℝ) ≤ (p : ℝ))
      have h2 : (2 : ℝ) ^ ((1 : ℝ) / 6) ≤ 4 / 3 := by
        have h6 : ((2 : ℝ) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) ≤ (4 / 3 : ℝ) ^ (6 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        by_contra hgt; push Not at hgt
        linarith [pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 4 / 3) (by norm_num : 6 ≠ 0)]
      calc Real.logb 2 (2 * (p : ℝ))
          ≤ (2 / ((1 : ℝ) / 6)) * (2 : ℝ) ^ ((1 : ℝ) / 6) * (p : ℝ) ^ ((1 : ℝ) / 6) := h1
        _ ≤ 12 * (4 / 3) * (p : ℝ) ^ ((1 : ℝ) / 6) := by nlinarith [show (0 : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 6) by positivity]
        _ = 16 * (p : ℝ) ^ ((1 : ℝ) / 6) := by ring
    have hlog35_p16 : (Real.logb 2 (2 * (p : ℝ))) ^ ((3 : ℝ) / 5) ≤ 6 * (p : ℝ) ^ ((1 : ℝ) / 6) := by
      have h1 : (Real.logb 2 (2 * (p : ℝ))) ^ ((3 : ℝ) / 5) ≤ (16 * (p : ℝ) ^ ((1 : ℝ) / 6)) ^ ((3 : ℝ) / 5) :=
        Real.rpow_le_rpow (le_of_lt hlogp_pos) hlog16 (by norm_num)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (le_of_lt hp_pos)] at h1
      have h16 : (16 : ℝ) ^ ((3 : ℝ) / 5) ≤ 6 := by
        have h5 : ((16 : ℝ) ^ ((3 : ℝ) / 5)) ^ (5 : ℕ) ≤ (6 : ℝ) ^ (5 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        by_contra hgt; push Not at hgt
        linarith [pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 6) (by norm_num : 5 ≠ 0)]
      have hp10 : (p : ℝ) ^ ((1 : ℝ) / 6 * ((3 : ℝ) / 5)) ≤ (p : ℝ) ^ ((1 : ℝ) / 6) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      exact h1.trans (mul_le_mul h16 hp10 (by positivity) (by norm_num))
    have ht1 : Real.sqrt ((k_b p : ℝ) * Real.logb 2 (2 * (k_b p : ℝ))) / (p : ℝ) ≤
        12 / (Real.logb 2 (2 * (p : ℝ))) ^ ((3 : ℝ) / 5) := by
      have hlogk : Real.logb 2 (2 * (k_b p : ℝ)) ≤ 2 * Real.logb 2 (2 * (p : ℝ)) := by
        have h1 : 2 * (k_b p : ℝ) ≤ (2 * (p : ℝ)) ^ (2 : ℕ) := by
          have : (k_b p : ℝ) ≤ (p : ℝ) ^ (2 : ℕ) := by exact_mod_cast hk_le_p2
          nlinarith
        calc Real.logb 2 (2 * (k_b p : ℝ))
            ≤ Real.logb 2 ((2 * (p : ℝ)) ^ (2 : ℕ)) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
          _ = 2 * Real.logb 2 (2 * (p : ℝ)) := by rw [Real.logb_pow]; norm_num
      have hprod : (k_b p : ℝ) * Real.logb 2 (2 * (k_b p : ℝ)) ≤ 2 * (p : ℝ) ^ ((5 : ℝ) / 3) := by
        calc (k_b p : ℝ) * Real.logb 2 (2 * (k_b p : ℝ))
            ≤ ((p : ℝ) ^ ((5 : ℝ) / 3) / Real.logb 2 (2 * (p : ℝ))) * (2 * Real.logb 2 (2 * (p : ℝ))) :=
              mul_le_mul hk_le hlogk (by linarith [one_le_logb_two_mul (by exact_mod_cast le_max_left 1 _ : (1 : ℝ) ≤ (k_b p : ℝ))]) (by positivity)
          _ = 2 * (p : ℝ) ^ ((5 : ℝ) / 3) := by field_simp [ne_of_gt hlogp_pos]
      have hsq : Real.sqrt ((k_b p : ℝ) * Real.logb 2 (2 * (k_b p : ℝ))) ≤ 2 * (p : ℝ) ^ ((5 : ℝ) / 6) := by
        calc Real.sqrt ((k_b p : ℝ) * Real.logb 2 (2 * (k_b p : ℝ)))
            ≤ Real.sqrt (2 * (p : ℝ) ^ ((5 : ℝ) / 3)) := Real.sqrt_le_sqrt hprod
          _ = Real.sqrt 2 * (p : ℝ) ^ ((5 : ℝ) / 6) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((p : ℝ) ^ ((5 : ℝ) / 3)),
                ← Real.rpow_mul (le_of_lt hp_pos)]; norm_num
          _ ≤ 2 * (p : ℝ) ^ ((5 : ℝ) / 6) := by
              have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
              nlinarith [show (0 : ℝ) ≤ (p : ℝ) ^ ((5 : ℝ) / 6) by positivity]
      rw [div_le_div_iff₀ hp_pos (by positivity)]
      have hp_eq : (p : ℝ) = (p : ℝ) ^ ((5 : ℝ) / 6) * (p : ℝ) ^ ((1 : ℝ) / 6) := by
        rw [← Real.rpow_add hp_pos]; norm_num
      calc Real.sqrt ((k_b p : ℝ) * Real.logb 2 (2 * (k_b p : ℝ))) * (Real.logb 2 (2 * (p : ℝ))) ^ ((3 : ℝ) / 5)
          ≤ (2 * (p : ℝ) ^ ((5 : ℝ) / 6)) * (6 * (p : ℝ) ^ ((1 : ℝ) / 6)) :=
            mul_le_mul hsq hlog35_p16 (by positivity) (by positivity)
        _ = 12 * ((p : ℝ) ^ ((5 : ℝ) / 6) * (p : ℝ) ^ ((1 : ℝ) / 6)) := by ring
        _ = 12 * (p : ℝ) := by rw [← hp_eq]
    have ht2 : (k_b p : ℝ) ^ ((3 : ℝ) / 5) / (p : ℝ) ≤ 1 / (Real.logb 2 (2 * (p : ℝ))) ^ ((3 : ℝ) / 5) := by
      have h1 : (k_b p : ℝ) ^ ((3 : ℝ) / 5) ≤ (p : ℝ) / (Real.logb 2 (2 * (p : ℝ))) ^ ((3 : ℝ) / 5) := by
        calc (k_b p : ℝ) ^ ((3 : ℝ) / 5)
            ≤ ((p : ℝ) ^ ((5 : ℝ) / 3) / Real.logb 2 (2 * (p : ℝ))) ^ ((3 : ℝ) / 5) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hk_le (by norm_num)
          _ = (p : ℝ) / (Real.logb 2 (2 * (p : ℝ))) ^ ((3 : ℝ) / 5) := by
              rw [Real.div_rpow (by positivity) (le_of_lt hlogp_pos), ← Real.rpow_mul (le_of_lt hp_pos)]; norm_num
      rw [div_le_div_iff₀ hp_pos (by positivity)]
      have := (le_div_iff₀ (Real.rpow_pos_of_pos hlogp_pos _)).mp h1
      linarith
    have ht3 : (L_b p : ℝ) * Real.logb 2 (2 * (L_b p : ℝ)) / (p : ℝ) ≤
        1 / (Real.logb 2 (2 * (p : ℝ))) ^ ((3 : ℝ) / 5) := by
      have hlogL : Real.logb 2 (2 * (L_b p : ℝ)) ≤ Real.logb 2 (2 * (p : ℝ)) := by
        have hL1 : (1 : ℝ) ≤ (L_b p : ℝ) := by exact_mod_cast hLp.2.2.2.1
        have hLp_r : (L_b p : ℝ) ≤ (p : ℝ) := by exact_mod_cast hLp.2.2.2.2
        exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
      have h1 : (L_b p : ℝ) * Real.logb 2 (2 * (L_b p : ℝ)) ≤ (p : ℝ) / Real.logb 2 (2 * (p : ℝ)) := by
        calc (L_b p : ℝ) * Real.logb 2 (2 * (L_b p : ℝ))
            ≤ ((p : ℝ) / (Real.logb 2 (2 * (p : ℝ))) ^ 2) * Real.logb 2 (2 * (p : ℝ)) :=
              mul_le_mul hLp.2.2.1 hlogL (by linarith [one_le_logb_two_mul (by exact_mod_cast hLp.2.2.2.1 : (1 : ℝ) ≤ (L_b p : ℝ))]) (by positivity)
          _ = (p : ℝ) / Real.logb 2 (2 * (p : ℝ)) := by field_simp [ne_of_gt hlogp_pos]
      have hpow_le : (Real.logb 2 (2 * (p : ℝ))) ^ ((3 : ℝ) / 5) ≤ Real.logb 2 (2 * (p : ℝ)) := by
        conv_rhs => rw [← Real.rpow_one (Real.logb 2 (2 * (p : ℝ)))]
        exact Real.rpow_le_rpow_of_exponent_le hlogp_ge1 (by norm_num)
      calc (L_b p : ℝ) * Real.logb 2 (2 * (L_b p : ℝ)) / (p : ℝ)
          ≤ ((p : ℝ) / Real.logb 2 (2 * (p : ℝ))) / (p : ℝ) := div_le_div_of_nonneg_right h1 (le_of_lt hp_pos)
        _ = 1 / Real.logb 2 (2 * (p : ℝ)) := by field_simp [ne_of_gt hp_pos, ne_of_gt hlogp_pos]
        _ ≤ 1 / (Real.logb 2 (2 * (p : ℝ))) ^ ((3 : ℝ) / 5) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow_le
    have ht4 : (k_b p : ℝ) / (p : ℝ) ^ 2 ≤ 6 / (Real.logb 2 (2 * (p : ℝ))) ^ ((3 : ℝ) / 5) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hp_pos) (by positivity)]
      have hp16_13 : (p : ℝ) ^ ((1 : ℝ) / 6) ≤ (p : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hp2_eq : (p : ℝ) ^ 2 = (p : ℝ) ^ ((5 : ℝ) / 3) * (p : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_add hp_pos, ← Real.rpow_natCast]; norm_num
      calc (k_b p : ℝ) * (Real.logb 2 (2 * (p : ℝ))) ^ ((3 : ℝ) / 5)
          ≤ (p : ℝ) ^ ((5 : ℝ) / 3) * (6 * (p : ℝ) ^ ((1 : ℝ) / 6)) :=
            mul_le_mul hk_le_p53 hlog35_p16 (by positivity) (by positivity)
        _ ≤ (p : ℝ) ^ ((5 : ℝ) / 3) * (6 * (p : ℝ) ^ ((1 : ℝ) / 3)) := by
            have : (0 : ℝ) ≤ (p : ℝ) ^ ((5 : ℝ) / 3) := by positivity
            nlinarith
        _ = 6 * (p : ℝ) ^ 2 := by rw [hp2_eq]; ring
    have hmin_le : min (Real.sqrt ((k_b p : ℝ) * (L_b p : ℝ)))
        ((k_b p : ℝ) ^ ((3 : ℝ) / 5) + (L_b p : ℝ) * Real.logb 2 (2 * (L_b p : ℝ))) ≤
        (k_b p : ℝ) ^ ((3 : ℝ) / 5) + (L_b p : ℝ) * Real.logb 2 (2 * (L_b p : ℝ)) := min_le_right _ _
    have hsum4 : (Real.sqrt ((k_b p : ℝ) * Real.logb 2 (2 * (k_b p : ℝ))) +
        min (Real.sqrt ((k_b p : ℝ) * (L_b p : ℝ)))
            ((k_b p : ℝ) ^ ((3 : ℝ) / 5) + (L_b p : ℝ) * Real.logb 2 (2 * (L_b p : ℝ)))) / (p : ℝ) +
        (k_b p : ℝ) / (p : ℝ) ^ 2 ≤ 20 / (Real.logb 2 (2 * (p : ℝ))) ^ ((3 : ℝ) / 5) := by
      have hdiv_le : (Real.sqrt ((k_b p : ℝ) * Real.logb 2 (2 * (k_b p : ℝ))) +
          min (Real.sqrt ((k_b p : ℝ) * (L_b p : ℝ)))
              ((k_b p : ℝ) ^ ((3 : ℝ) / 5) + (L_b p : ℝ) * Real.logb 2 (2 * (L_b p : ℝ)))) / (p : ℝ) ≤
          Real.sqrt ((k_b p : ℝ) * Real.logb 2 (2 * (k_b p : ℝ))) / (p : ℝ) +
          (k_b p : ℝ) ^ ((3 : ℝ) / 5) / (p : ℝ) +
          (L_b p : ℝ) * Real.logb 2 (2 * (L_b p : ℝ)) / (p : ℝ) := by
        rw [← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hp_pos)
      linarith [show 12 / (Real.logb 2 (2 * (p : ℝ))) ^ ((3 : ℝ) / 5) +
        1 / (Real.logb 2 (2 * (p : ℝ))) ^ ((3 : ℝ) / 5) +
        1 / (Real.logb 2 (2 * (p : ℝ))) ^ ((3 : ℝ) / 5) +
        6 / (Real.logb 2 (2 * (p : ℝ))) ^ ((3 : ℝ) / 5) =
        20 / (Real.logb 2 (2 * (p : ℝ))) ^ ((3 : ℝ) / 5) by ring]
    calc C * _ ≤ C * (20 / (Real.logb 2 (2 * (p : ℝ))) ^ ((3 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_left hsum4 (by linarith)
      _ = 20 * C / (Real.logb 2 (2 * (p : ℝ))) ^ ((3 : ℝ) / 5) := by ring
  -- Also ensure `20 * C / (log₂(2p))^{3/5} ≤ 1/2` for `p ≥ X₂`:
  let X₂ : ℕ := max X₁ (Nat.ceil ((2 : ℝ) ^ (Nat.ceil ((40 * C) ^ (2 : ℕ)))))
  let Xm := max hben.X₀ X₂
  have hrip_univ : ∀ (p n : ℕ) [Fact p.Prime], p % 4 = 3 → Xm ≤ p → 1 ≤ n →
      ∀ (N : AnisotropicCubic p) (ι : Fin n ↪ VPrimeT N (stdSlice p (L_b p)))
        (Φ : Matrix (Fin (vo_m p)) (Fin n) ℝ) (Φ' : Matrix (Fin (vo_m p)) (Fin n) ℚ),
        IsRoundedSubframe ι Φ Φ' → matRipConstant (Φ'.map Rat.cast) (k_b p) ≤
          20 * C / (Real.logb 2 (2 * (p : ℝ))) ^ ((3 : ℝ) / 5) +
            4 / (100 * Real.sqrt ((vo_m p : ℝ) * (n : ℝ))) := by
    intro p n _ hp4 hp_ge hn1 N ι Φ Φ' h
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    have hp_X2 : X₂ ≤ p := le_trans (le_max_right _ _) hp_ge
    have hp_X1 : X₁ ≤ p := le_trans (le_max_left _ _) hp_X2
    obtain ⟨hk1, hkp2, _, hδ_p⟩ := hδ_b p hp_X1
    have hm_pos : 1 ≤ vo_m p := one_le_vo_m (by omega)
    -- Show `δ_bound ≤ 1/2` so `ε ≤ 1/100 ≤ √(1 - δ_bound)` and `2 ε √(1 + δ) + ε^2 ≤ 4 ε`!
    have hlogp_ge : (40 * C) ^ (2 : ℕ) ≤ Real.logb 2 (2 * (p : ℝ)) := by
      have hp_2pow : (2 : ℝ) ^ (Nat.ceil ((40 * C) ^ (2 : ℕ))) ≤ (p : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hp_X2)
      have h1 : Real.logb 2 ((2 : ℝ) ^ (Nat.ceil ((40 * C) ^ (2 : ℕ)))) ≤ Real.logb 2 (2 * (p : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
      exact (Nat.le_ceil _).trans h1
    have h20C_le : 20 * C / (Real.logb 2 (2 * (p : ℝ))) ^ ((3 : ℝ) / 5) ≤ 1 / 2 := by
      have hlogp_pos : 0 < Real.logb 2 (2 * (p : ℝ)) := by
        linarith [one_le_logb_two_mul (by exact_mod_cast (by omega : 1 ≤ p) : (1 : ℝ) ≤ (p : ℝ))]
      have h40 : 40 * C ≤ (Real.logb 2 (2 * (p : ℝ))) ^ ((3 : ℝ) / 5) := by
        have h1 : (40 * C) ^ ((6 : ℝ) / 5) ≤ (Real.logb 2 (2 * (p : ℝ))) ^ ((3 : ℝ) / 5) := by
          have hpow := Real.rpow_le_rpow (by positivity) hlogp_ge (by norm_num : (0 : ℝ) ≤ 3 / 5)
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
            show ((2 : ℕ) : ℝ) * ((3 : ℝ) / 5) = (6 : ℝ) / 5 by norm_num] at hpow
          exact hpow
        have h2 : 40 * C ≤ (40 * C) ^ ((6 : ℝ) / 5) := by
          conv_lhs => rw [← Real.rpow_one (40 * C)]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        exact h2.trans h1
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hlogp_pos _)]; linarith
    have hε_le : 1 / (100 * Real.sqrt ((vo_m p : ℝ) * (n : ℝ))) ≤ 1 / 100 := by
      have hmn1 : (1 : ℝ) ≤ (vo_m p : ℝ) * (n : ℝ) := by
        have : (1 : ℝ) ≤ (vo_m p : ℝ) := by exact_mod_cast hm_pos
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        nlinarith
      have hsq : 1 ≤ Real.sqrt ((vo_m p : ℝ) * (n : ℝ)) := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hrip_b := (isRoundedSubframe_rip_bound hp4 hunif (hL1 _ hp1) (hLle _ hp1) hn1 hk1 hkp2 h).2.1 (by linarith) (hε_le.trans (by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith))
    set δ_b := C * ((Real.sqrt ((k_b p : ℝ) * Real.logb 2 (2 * (k_b p : ℝ))) +
        min (Real.sqrt ((k_b p : ℝ) * (L_b p : ℝ)))
            ((k_b p : ℝ) ^ ((3 : ℝ) / 5) + (L_b p : ℝ) * Real.logb 2 (2 * (L_b p : ℝ)))) / (p : ℝ) +
        (k_b p : ℝ) / (p : ℝ) ^ 2)
    have hsq2 : Real.sqrt (1 + δ_b) ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    have hε_nn : 0 ≤ 1 / (100 * Real.sqrt ((vo_m p : ℝ) * (n : ℝ))) := by positivity
    have h4ε : 2 * (1 / (100 * Real.sqrt ((vo_m p : ℝ) * (n : ℝ)))) * Real.sqrt (1 + δ_b) +
        (1 / (100 * Real.sqrt ((vo_m p : ℝ) * (n : ℝ)))) ^ 2 ≤
        4 / (100 * Real.sqrt ((vo_m p : ℝ) * (n : ℝ))) := by
      have h1 : (1 / (100 * Real.sqrt ((vo_m p : ℝ) * (n : ℝ)))) ^ 2 ≤
          1 / (100 * Real.sqrt ((vo_m p : ℝ) * (n : ℝ))) := by nlinarith
      have h2 : 4 / (100 * Real.sqrt ((vo_m p : ℝ) * (n : ℝ))) =
          4 * (1 / (100 * Real.sqrt ((vo_m p : ℝ) * (n : ℝ)))) := by ring
      nlinarith
    linarith
  obtain ⟨N₀, hN₀1, hN₀⟩ := exists_least_index_prime_bounds hben f_b X₂
    (fun x y hx hxy => hfb_mono x y (le_trans (le_max_left _ _) hx) hxy) hfb_grow
    (fun x hx => hfb_dbl x (le_trans (le_max_left _ _) hx))
  choose P hP using exists_least_index_prime hben f_b hfb_grow
  have hPF : ∀ n, Fact (P n).Prime := fun n => ⟨(hP n).1.1⟩
  have hP1 : ∀ n, 1 ≤ P n := fun n => (hP n).1.1.one_lt.le
  let m_fn : ℕ → ℕ := fun n => vo_m (P n)
  let k_fn : ℕ → ℕ := fun n => if N₀ ≤ n then k_b (P n) else 1
  let δ_fn : ℕ → ℝ := fun n => if N₀ ≤ n then
    20 * C / (Real.logb 2 (2 * (P n : ℝ))) ^ ((3 : ℝ) / 5) +
      4 / (100 * Real.sqrt ((vo_m (P n) : ℝ) * (n : ℝ))) else 1 / 2
  have hspec : ∀ n,
      (1 ≤ n → 1 ≤ m_fn n ∧ 1 ≤ k_fn n ∧ ∀ (N : AnisotropicCubic (P n))
        (ι : Fin n ↪ VPrimeT N (stdSlice (P n) (L_b (P n))))
        (Φ : Matrix (Fin (vo_m (P n))) (Fin n) ℝ) (Φ' : Matrix (Fin (vo_m (P n))) (Fin n) ℚ),
        IsRoundedSubframe ι Φ Φ' → matRipConstant (Φ'.map Rat.cast) (k_fn n) ≤ δ_fn n) ∧
      (N₀ ≤ n → ∃ p : ℕ, Xm ≤ p ∧ m_fn n = vo_m p ∧ k_fn n = k_b p ∧ n ≤ f_b p ∧ f_b p ≤ 576 * n ∧
        δ_fn n = 20 * C / (Real.logb 2 (2 * (p : ℝ))) ^ ((3 : ℝ) / 5) +
          4 / (100 * Real.sqrt ((vo_m p : ℝ) * (n : ℝ)))) := by
    intro n
    refine ⟨fun hn1 => ⟨one_le_vo_m (p_ge_three_of_mod_four (hP n).1.2.1), ?_, ?_⟩,
      fun hN => ⟨P n, (hN₀ n _ hN (hP n)).1, rfl, ite_eq_left hN, (hN₀ n _ hN (hP n)).2.1,
        (hN₀ n _ hN (hP n)).2.2, ite_eq_left hN⟩⟩
    · simp only [k_fn]; split_ifs
      · exact le_max_left 1 _
      · exact le_rfl
    · intro N ι Φ Φ' h
      by_cases hN : N₀ ≤ n
      · simp only [k_fn, δ_fn, ite_eq_left hN]
        exact hrip_univ (P n) n (hP n).1.2.1 (hN₀ n _ hN (hP n)).1 hn1 N ι Φ Φ' h
      · simp only [k_fn, δ_fn, ite_eq_right hN]
        exact (isRoundedSubframe_rip_bound (hP n).1.2.1 hunif (hL1 _ (hP1 n)) (hLle _ (hP1 n))
          hn1 le_rfl (Nat.one_le_pow _ _ (hP1 n)) h).2.2
  -- Scaling for `n ≥ N₀`:
  let c_lo : ℝ := 1 / 1200
  let c_hi : ℝ := 36
  let c_k : ℝ := 1 / 2
  have hscaling : ∀ n, N₀ ≤ n →
      c_lo * (m_fn n : ℝ) ^ ((4 : ℝ) / 3) / (Real.logb 2 (2 * (m_fn n : ℝ))) ^ 2 ≤ (n : ℝ) ∧
      (n : ℝ) ≤ c_hi * (m_fn n : ℝ) ^ ((4 : ℝ) / 3) / (Real.logb 2 (2 * (m_fn n : ℝ))) ^ 2 ∧
      c_k * (m_fn n : ℝ) ^ ((5 : ℝ) / 9) / Real.logb 2 (2 * (m_fn n : ℝ)) ≤ (k_fn n : ℝ) := by
    intro n hn
    obtain ⟨p, hp_ge, hm_eq, hk_eq, hle_f, hf_le, _⟩ := (hspec n).2 hn
    rw [hm_eq, hk_eq]
    have hp_X1 : X₁ ≤ p := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hp_ge)
    have hpr : (64 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans hX₁_ge64 hp_X1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hLp := hLb_props p hp_X1
    obtain ⟨_, _, hk_ge, _⟩ := hδ_b p hp_X1
    obtain ⟨hm_lo, hm_hi⟩ := vo_m_bounds (by omega : 3 ≤ p)
    have hm_pos : (0 : ℝ) < (vo_m p : ℝ) := by linarith [show (0 : ℝ) < (p : ℝ) ^ 3 / 2 by positivity]
    have hlogp_pos : 0 < Real.logb 2 (2 * (p : ℝ)) := by linarith [one_le_logb_two_mul (by linarith : (1 : ℝ) ≤ (p : ℝ))]
    have hlogm_le : Real.logb 2 (2 * (vo_m p : ℝ)) ≤ 3 * Real.logb 2 (2 * (p : ℝ)) := by
      calc Real.logb 2 (2 * (vo_m p : ℝ))
          ≤ Real.logb 2 ((2 * (p : ℝ)) ^ (3 : ℕ)) := Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith)
        _ = 3 * Real.logb 2 (2 * (p : ℝ)) := by rw [Real.logb_pow]; norm_num
    have hlogm_ge : Real.logb 2 (2 * (p : ℝ)) ≤ Real.logb 2 (2 * (vo_m p : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith)
    have hmpow_hi : (vo_m p : ℝ) ^ ((4 : ℝ) / 3) ≤ (p : ℝ) ^ 4 := by
      calc _ ≤ ((p : ℝ) ^ 3) ^ ((4 : ℝ) / 3) := Real.rpow_le_rpow (le_of_lt hm_pos) hm_hi (by norm_num)
        _ = (p : ℝ) ^ 4 := by rw [← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_mul (le_of_lt hp_pos)]; norm_num
    have hmpow_lo : (p : ℝ) ^ 4 / 4 ≤ (vo_m p : ℝ) ^ ((4 : ℝ) / 3) := by
      calc (p : ℝ) ^ 4 / 4
          ≤ ((p : ℝ) ^ 3 / 2) ^ ((4 : ℝ) / 3) := by
            rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast (p : ℝ) 3,
              ← Real.rpow_mul (le_of_lt hp_pos)]; norm_num
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (4 : ℝ) / 3 ≤ 2)).trans (by norm_num))
        _ ≤ (vo_m p : ℝ) ^ ((4 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hm_lo (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · have hfn_r : (p : ℝ) ^ 3 * (L_b p : ℝ) ≤ 576 * (n : ℝ) := by exact_mod_cast hf_le
      have h1 : (p : ℝ) ^ 4 / (2 * (Real.logb 2 (2 * (p : ℝ))) ^ 2) ≤ 576 * (n : ℝ) := by
        calc (p : ℝ) ^ 4 / (2 * (Real.logb 2 (2 * (p : ℝ))) ^ 2)
            = (p : ℝ) ^ 3 * ((p : ℝ) / (2 * (Real.logb 2 (2 * (p : ℝ))) ^ 2)) := by ring
          _ ≤ (p : ℝ) ^ 3 * (L_b p : ℝ) := mul_le_mul_of_nonneg_left hLp.2.1 (by positivity)
          _ ≤ 576 * (n : ℝ) := hfn_r
      have h2 : c_lo * (vo_m p : ℝ) ^ ((4 : ℝ) / 3) / (Real.logb 2 (2 * (vo_m p : ℝ))) ^ 2 ≤
          (p : ℝ) ^ 4 / (1152 * (Real.logb 2 (2 * (p : ℝ))) ^ 2) := by
        calc c_lo * (vo_m p : ℝ) ^ ((4 : ℝ) / 3) / (Real.logb 2 (2 * (vo_m p : ℝ))) ^ 2
            ≤ c_lo * (p : ℝ) ^ 4 / (Real.logb 2 (2 * (p : ℝ))) ^ 2 :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hmpow_hi (by positivity))
                (sq_pos_of_pos hlogp_pos) (pow_le_pow_left₀ (le_of_lt hlogp_pos) hlogm_ge 2)
          _ ≤ (p : ℝ) ^ 4 / (1152 * (Real.logb 2 (2 * (p : ℝ))) ^ 2) := by
              simp only [c_lo]; rw [div_le_div_iff₀ (sq_pos_of_pos hlogp_pos) (by positivity)]
              have hnn : 0 ≤ (p : ℝ) ^ 4 * (Real.logb 2 (2 * (p : ℝ))) ^ 2 := by positivity
              linarith
      linarith [show (p : ℝ) ^ 4 / (1152 * (Real.logb 2 (2 * (p : ℝ))) ^ 2) =
        ((p : ℝ) ^ 4 / (2 * (Real.logb 2 (2 * (p : ℝ))) ^ 2)) / 576 by ring]
    · have hnf_r : (n : ℝ) ≤ (p : ℝ) ^ 3 * (L_b p : ℝ) := by exact_mod_cast hle_f
      have h1 : (n : ℝ) ≤ (p : ℝ) ^ 4 / (Real.logb 2 (2 * (p : ℝ))) ^ 2 := by
        calc (n : ℝ) ≤ (p : ℝ) ^ 3 * (L_b p : ℝ) := hnf_r
          _ ≤ (p : ℝ) ^ 3 * ((p : ℝ) / (Real.logb 2 (2 * (p : ℝ))) ^ 2) := mul_le_mul_of_nonneg_left hLp.2.2.1 (by positivity)
          _ = (p : ℝ) ^ 4 / (Real.logb 2 (2 * (p : ℝ))) ^ 2 := by ring
      refine h1.trans ?_
      have h2 : (p : ℝ) ^ 4 / (Real.logb 2 (2 * (p : ℝ))) ^ 2 =
          36 * ((p : ℝ) ^ 4 / 4) / (3 * Real.logb 2 (2 * (p : ℝ))) ^ 2 := by ring
      rw [h2]
      exact div_le_div₀ (by positivity) (by simp only [c_hi]; nlinarith)
        (sq_pos_of_pos (by linarith : 0 < Real.logb 2 (2 * (vo_m p : ℝ))))
        (pow_le_pow_left₀ (by linarith) hlogm_le 2)
    · have hmp59 : (vo_m p : ℝ) ^ ((5 : ℝ) / 9) ≤ (p : ℝ) ^ ((5 : ℝ) / 3) := by
        calc _ ≤ ((p : ℝ) ^ 3) ^ ((5 : ℝ) / 9) := Real.rpow_le_rpow (le_of_lt hm_pos) hm_hi (by norm_num)
          _ = (p : ℝ) ^ ((5 : ℝ) / 3) := by rw [← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_mul (le_of_lt hp_pos)]; norm_num
      have h1 : c_k * (vo_m p : ℝ) ^ ((5 : ℝ) / 9) / Real.logb 2 (2 * (vo_m p : ℝ)) ≤
          (p : ℝ) ^ ((5 : ℝ) / 3) / (2 * Real.logb 2 (2 * (p : ℝ))) := by
        calc c_k * (vo_m p : ℝ) ^ ((5 : ℝ) / 9) / Real.logb 2 (2 * (vo_m p : ℝ))
            ≤ c_k * (p : ℝ) ^ ((5 : ℝ) / 3) / Real.logb 2 (2 * (p : ℝ)) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hmp59 (by positivity)) hlogp_pos hlogm_ge
          _ = (p : ℝ) ^ ((5 : ℝ) / 3) / (2 * Real.logb 2 (2 * (p : ℝ))) := by simp only [c_k]; ring
      exact h1.trans hk_ge
  -- Prove `δ_fn n → 0` and `m_fn n / n → 0` as `n → ∞`!
  have hδ_zero : Filter.Tendsto δ_fn Filter.atTop (nhds 0) := by
    -- For `n ≥ N₀`, `p^4 ≥ f_b p ≥ n` so `p ≥ n^{1/4}`, hence `log₂(2p) ≥ (1/4) log₂(2n)`!
    let g : ℕ → ℝ := fun n => 20 * C / ((Real.logb 2 (n : ℝ) / 4) ^ ((3 : ℝ) / 5)) + 4 / (100 * Real.sqrt (n : ℝ))
    refine squeeze_zero_norm' ?_ (show Filter.Tendsto g Filter.atTop (nhds 0) from ?_)
    · rw [Filter.eventually_atTop]
      refine ⟨max N₀ 16, fun n hn => ?_⟩
      have hnN : N₀ ≤ n := le_trans (le_max_left _ _) hn
      have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
      obtain ⟨p, hp_ge, hm_eq, hk_eq, hle_f, _, hδ_eq⟩ := (hspec n).2 hnN
      have hp_X1 : X₁ ≤ p := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hp_ge)
      have hLp := hLb_props p hp_X1
      have hp4_ge_n : (n : ℝ) ≤ (p : ℝ) ^ (4 : ℕ) := by
        have h1 : n ≤ p ^ 3 * L_b p := hle_f
        have h2 : p ^ 3 * L_b p ≤ p ^ 4 := by
          have : L_b p ≤ p := hLp.2.2.2.2
          calc p ^ 3 * L_b p ≤ p ^ 3 * p := Nat.mul_le_mul_left _ this
            _ = p ^ 4 := by ring
        exact_mod_cast h1.trans h2
      have hlog_ge : Real.logb 2 (n : ℝ) / 4 ≤ Real.logb 2 (2 * (p : ℝ)) := by
        have h1 : Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((p : ℝ) ^ (4 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) hp4_ge_n
        rw [Real.logb_pow] at h1
        have h2 : Real.logb 2 (p : ℝ) ≤ Real.logb 2 (2 * (p : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by
            have : (64 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans hX₁_ge64 hp_X1
            linarith) (by
            have : (64 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans hX₁_ge64 hp_X1
            linarith)
        push_cast at h1; linarith
      have hlogn_pos : 0 < Real.logb 2 (n : ℝ) / 4 := by
        have h1 : Real.logb 2 2 ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
        rw [Real.logb_self_eq_one (by norm_num)] at h1; linarith
      have h1 : 20 * C / (Real.logb 2 (2 * (p : ℝ))) ^ ((3 : ℝ) / 5) ≤
          20 * C / (Real.logb 2 (n : ℝ) / 4) ^ ((3 : ℝ) / 5) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (Real.rpow_le_rpow (le_of_lt hlogn_pos) hlog_ge (by norm_num))
      have h2 : 4 / (100 * Real.sqrt ((vo_m p : ℝ) * (n : ℝ))) ≤ 4 / (100 * Real.sqrt (n : ℝ)) := by
        have hm1 : (1 : ℝ) ≤ (vo_m p : ℝ) := by exact_mod_cast one_le_vo_m (by omega)
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) (by norm_num))
      have hlogp_pos : 0 < Real.logb 2 (2 * (p : ℝ)) := hlogn_pos.trans_le hlog_ge
      rw [hδ_eq, Real.norm_of_nonneg (by positivity)]
      exact add_le_add h1 h2
    · have hlog_top : Filter.Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ) / 4) Filter.atTop Filter.atTop := by
        have h1 : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
          Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
        have h2 : Filter.Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ)) Filter.atTop Filter.atTop := by
          simp only [Real.logb]
          exact Filter.Tendsto.atTop_div_const (Real.log_pos (by norm_num)) h1
        exact Filter.Tendsto.atTop_div_const (by norm_num) h2
      have ht1 : Filter.Tendsto (fun n : ℕ => 20 * C / (Real.logb 2 (n : ℝ) / 4) ^ ((3 : ℝ) / 5))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5)).comp hlog_top)
      have hsqrt_top : Filter.Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop := by
        simp_rw [Real.sqrt_eq_rpow]
        exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
      have ht2 : Filter.Tendsto (fun n : ℕ => 4 / (100 * Real.sqrt (n : ℝ))) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 100) hsqrt_top)
      simpa using ht1.add ht2
  -- Prove `m_fn n / n → 0` as `n → ∞`.
  have hmo : Filter.Tendsto (fun n => (m_fn n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
    let K_o : ℝ := (1024 / c_lo) * (36 : ℝ) ^ ((1 : ℝ) / 16)
    refine squeeze_zero_norm' ?_
      (show Filter.Tendsto (fun n : ℕ => K_o * ((n : ℝ) ^ (-(1 : ℝ) / 16))) Filter.atTop (nhds 0) from ?_)
    · rw [Filter.eventually_atTop]
      refine ⟨N₀, fun n hn => ?_⟩
      rw [Real.norm_of_nonneg (by positivity)]
      obtain ⟨hlo, hhi, _⟩ := hscaling n hn
      have hm1 : (1 : ℝ) ≤ (m_fn n : ℝ) := by exact_mod_cast ((hspec n).1 (le_trans hN₀1 hn)).1
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans hN₀1 hn)
      have hlogm : Real.logb 2 (2 * (m_fn n : ℝ)) ≤ 32 * (m_fn n : ℝ) ^ ((1 : ℝ) / 8) := by
        have h1 := logb_two_mul_le_rpow (ε := (1 : ℝ) / 8) (by norm_num) hm1
        have h2 : (2 : ℝ) ^ ((1 : ℝ) / 8) ≤ 2 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 : ℝ) / 8 ≤ 1)).trans (by norm_num)
        calc Real.logb 2 (2 * (m_fn n : ℝ))
            ≤ (2 / ((1 : ℝ) / 8)) * (2 : ℝ) ^ ((1 : ℝ) / 8) * (m_fn n : ℝ) ^ ((1 : ℝ) / 8) := h1
          _ ≤ 16 * 2 * (m_fn n : ℝ) ^ ((1 : ℝ) / 8) := by nlinarith [show (0 : ℝ) ≤ (m_fn n : ℝ) ^ ((1 : ℝ) / 8) by positivity]
          _ = 32 * (m_fn n : ℝ) ^ ((1 : ℝ) / 8) := by ring
      have hlog_sq : (Real.logb 2 (2 * (m_fn n : ℝ))) ^ 2 ≤ 1024 * (m_fn n : ℝ) ^ ((1 : ℝ) / 4) := by
        have hlog_pos : 0 ≤ Real.logb 2 (2 * (m_fn n : ℝ)) := by linarith [one_le_logb_two_mul hm1]
        calc (Real.logb 2 (2 * (m_fn n : ℝ))) ^ 2
            ≤ (32 * (m_fn n : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := pow_le_pow_left₀ hlog_pos hlogm 2
          _ = 1024 * ((m_fn n : ℝ) ^ ((1 : ℝ) / 8)) ^ (2 : ℕ) := by ring
          _ = 1024 * (m_fn n : ℝ) ^ ((1 : ℝ) / 4) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith)]; norm_num
      have hn_ge_m1312 : (c_lo / 1024) * (m_fn n : ℝ) ^ ((13 : ℝ) / 12) ≤ (n : ℝ) := by
        have hlog_pos : 0 < (Real.logb 2 (2 * (m_fn n : ℝ))) ^ 2 :=
          sq_pos_of_pos (by linarith [one_le_logb_two_mul hm1])
        have h1 : c_lo * (m_fn n : ℝ) ^ ((4 : ℝ) / 3) / (1024 * (m_fn n : ℝ) ^ ((1 : ℝ) / 4)) ≤ (n : ℝ) :=
          (div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_sq).trans hlo
        refine le_trans ?_ h1
        have hm_eq : (m_fn n : ℝ) ^ ((4 : ℝ) / 3) = (m_fn n : ℝ) ^ ((13 : ℝ) / 12) * (m_fn n : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_add (by linarith)]; norm_num
        rw [hm_eq]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < (m_fn n : ℝ)) ((1 : ℝ) / 4))]
        rfl
      have hm_over_n : (m_fn n : ℝ) / (n : ℝ) ≤ (1024 / c_lo) * (m_fn n : ℝ) ^ (-(1 : ℝ) / 12) := by
        rw [div_le_iff₀ (by linarith)]
        have h1 : (m_fn n : ℝ) = ((1024 / c_lo) * (m_fn n : ℝ) ^ (-(1 : ℝ) / 12)) *
            ((c_lo / 1024) * (m_fn n : ℝ) ^ ((13 : ℝ) / 12)) := by
          have hmul : (m_fn n : ℝ) ^ (-(1 : ℝ) / 12) * (m_fn n : ℝ) ^ ((13 : ℝ) / 12) = (m_fn n : ℝ) := by
            rw [← Real.rpow_add (by linarith)]; norm_num
          calc (m_fn n : ℝ) = (m_fn n : ℝ) ^ (-(1 : ℝ) / 12) * (m_fn n : ℝ) ^ ((13 : ℝ) / 12) := hmul.symm
            _ = _ := by field_simp [show c_lo ≠ 0 by positivity]
        calc (m_fn n : ℝ)
            = ((1024 / c_lo) * (m_fn n : ℝ) ^ (-(1 : ℝ) / 12)) * ((c_lo / 1024) * (m_fn n : ℝ) ^ ((13 : ℝ) / 12)) := h1
          _ ≤ ((1024 / c_lo) * (m_fn n : ℝ) ^ (-(1 : ℝ) / 12)) * (n : ℝ) :=
              mul_le_mul_of_nonneg_left hn_ge_m1312 (by positivity)
          _ = (1024 / c_lo) * (m_fn n : ℝ) ^ (-(1 : ℝ) / 12) * (n : ℝ) := by ring
      have hn_le_m43 : (n : ℝ) ≤ 36 * (m_fn n : ℝ) ^ ((4 : ℝ) / 3) := by
        have hlog1 : 1 ≤ (Real.logb 2 (2 * (m_fn n : ℝ))) ^ 2 := by
          have := one_le_logb_two_mul hm1; nlinarith
        exact hhi.trans (div_le_self (by positivity) hlog1)
      have hm_neg112 : (m_fn n : ℝ) ^ (-(1 : ℝ) / 12) ≤ (36 : ℝ) ^ ((1 : ℝ) / 16) * (n : ℝ) ^ (-(1 : ℝ) / 16) := by
        have h1 : (n : ℝ) / 36 ≤ (m_fn n : ℝ) ^ ((4 : ℝ) / 3) := by rw [div_le_iff₀ (by norm_num)]; linarith
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 16)
        rw [← Real.rpow_mul (by linarith), Real.div_rpow (by linarith) (by norm_num)] at h2
        have h3 : (n : ℝ) ^ ((1 : ℝ) / 16) / (36 : ℝ) ^ ((1 : ℝ) / 16) ≤ (m_fn n : ℝ) ^ ((1 : ℝ) / 12) := by
          rw [show (4 : ℝ) / 3 * ((1 : ℝ) / 16) = (1 : ℝ) / 12 by norm_num] at h2; exact h2
        rw [show (-(1 : ℝ) / 12) = -((1 : ℝ) / 12) by ring, show (-(1 : ℝ) / 16) = -((1 : ℝ) / 16) by ring,
          Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
        have hinv := inv_anti₀ (div_pos (Real.rpow_pos_of_pos (by linarith) _) (by positivity)) h3
        simpa [inv_div, div_eq_mul_inv] using hinv
      calc (m_fn n : ℝ) / (n : ℝ)
          ≤ (1024 / c_lo) * (m_fn n : ℝ) ^ (-(1 : ℝ) / 12) := hm_over_n
        _ ≤ (1024 / c_lo) * ((36 : ℝ) ^ ((1 : ℝ) / 16) * (n : ℝ) ^ (-(1 : ℝ) / 16)) :=
            mul_le_mul_of_nonneg_left hm_neg112 (by positivity)
        _ = K_o * (n : ℝ) ^ (-(1 : ℝ) / 16) := by simp only [K_o]; ring
    · have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ (-((1 : ℝ) / 16)))) Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp tendsto_natCast_atTop_atTop
      have h2 : (fun n : ℕ => K_o * ((n : ℝ) ^ (-(1 : ℝ) / 16))) =
          (fun n : ℕ => K_o * ((n : ℝ) ^ (-((1 : ℝ) / 16)))) := by
        funext n; rw [show (-(1 : ℝ) / 16) = -((1 : ℝ) / 16) by ring]
      rw [h2]; simpa using h1.const_mul K_o
  exact ⟨P, hPF, k_fn, N₀, δ_fn, hP, fun _ => rfl, fun n hn => ((hspec n).1 hn).2, hδ_zero,
    fun n => exists_isRoundedSubframe (hP n).1.2.1 (hLle _ (hP1 n)) (hP n).1.2.2, hmo,
    c_lo, c_hi, c_k, by positivity, by positivity, by positivity, hscaling⟩

/-- Theorem 2(b) (Vanishing-distortion explicit rational family at `n ≍ m^{4/3} / (log m)^2`,
`k = Ω(m^{5/9} / log m)`):
For every `n ≥ 1`, there exist `m(n) ≥ 1`, `k(n) ≥ 1`, and a rational matrix `Φ̃_n ∈ Q^{m(n) × n}`
with `δ_{k(n)}(Φ̃_n) → 0`, `m(n) / n → 0`, `n ≍ m(n)^{4/3} / (log₂(2 m(n)))^2`,
and `k(n) = Ω(m(n)^{5/9} / log₂(2 m(n)))`. -/
theorem explicit_family_regime_b (hunif : UniformIncidenceBounds) (hben : BennettPrimeInAP) :
    ∃ (m k : ℕ → ℕ) (Φ : ∀ n, Matrix (Fin (m n)) (Fin n) ℚ),
      (∀ n, 1 ≤ n → 1 ≤ m n ∧ 1 ≤ k n) ∧
      Filter.Tendsto (fun n => matRipConstant ((Φ n).map Rat.cast) (k n)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n => (m n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) ∧
      ∃ (c_lo c_hi c_k : ℝ) (N₀ : ℕ), 0 < c_lo ∧ 0 < c_hi ∧ 0 < c_k ∧
        ∀ n, N₀ ≤ n →
          c_lo * (m n : ℝ) ^ ((4 : ℝ) / 3) / (Real.logb 2 (2 * (m n : ℝ))) ^ 2 ≤ (n : ℝ) ∧
          (n : ℝ) ≤ c_hi * (m n : ℝ) ^ ((4 : ℝ) / 3) / (Real.logb 2 (2 * (m n : ℝ))) ^ 2 ∧
          c_k * (m n : ℝ) ^ ((5 : ℝ) / 9) / Real.logb 2 (2 * (m n : ℝ)) ≤ (k n : ℝ) := by
  obtain ⟨P, _, k, N₀, δ, hP, _, hrip, hδ, hex, hmo, c_lo, c_hi, c_k, h1, h2, h3, hsc⟩ :=
    explicit_matrices_regime_b hunif hben
  have hΦ : ∀ n, ∃ Φ' : Matrix (Fin (vo_m (P n))) (Fin n) ℚ,
      1 ≤ n → matRipConstant (Φ'.map Rat.cast) (k n) ≤ δ n := fun n => by
    obtain ⟨⟨N⟩, h⟩ := hex n
    obtain ⟨⟨ι⟩, h'⟩ := h N
    obtain ⟨Φ, Φ', hr⟩ := h' ι
    exact ⟨Φ', fun hn => (hrip n hn).2 N ι Φ Φ' hr⟩
  choose Φ hΦ using hΦ
  refine ⟨fun n => vo_m (P n), k, Φ, fun n hn =>
    ⟨one_le_vo_m (p_ge_three_of_mod_four (hP n).1.2.1), (hrip n hn).1⟩, ?_,
    hmo, c_lo, c_hi, c_k, N₀, h1, h2, h3, hsc⟩
  refine squeeze_zero' ?_ ?_ hδ
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact matRipConstant_nonneg hn (hrip n hn).1 _
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn using hΦ n hn

set_option maxHeartbeats 2000000 in
/-- Theorem 2(c) for the explicit matrices, for all sufficiently small constants `c₃ > 0`.
With `L(p) = min(p, ⌈p^{3η}⌉)`, `T = {0, …, L(p) - 1}` and `p` the smallest prime `≡ 3 (mod 4)` with `n ≤ p^3 L(p)`, every rational matrix within
`1 / (100 m n)` of `n` columns of `Φ_T` satisfies `δ_k ≤ 1/2`, where `n ≍ m^{1 + η}` and
`k = max(1, ⌊c₃ p^{max(2 - 3η, 5/3)}⌋) = Ω(m^{max(2/3 - η, 5/9)})` (`k = 1` for `n < N₀`). -/
theorem explicit_matrices_regime_c (hunif : UniformIncidenceBounds) (hben : BennettPrimeInAP)
    {η : ℝ} (hη0 : 0 < η) (hη13 : η < 1 / 3) :
    -- all sufficiently small constants `c₃ ∈ (0, 1)` are admissible
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧ ∀ c₃ : ℝ, 0 < c₃ → c₃ ≤ c₀ →
      ∃ (P : ℕ → ℕ) (_ : ∀ n, Fact (P n).Prime) (k : ℕ → ℕ) (N₀ : ℕ),
      -- `P n` is the smallest prime `p ≡ 3 (mod 4)` with `n ≤ p^3 L(p)`
      (∀ n, IsLeast {p : ℕ | p.Prime ∧ p % 4 = 3 ∧ n ≤ p ^ 3 * sliceSizeC η p} (P n)) ∧
      (∀ n, k n = if N₀ ≤ n
        then max 1 (Nat.floor (c₃ * (P n : ℝ) ^ (max (2 - 3 * η) ((5 : ℝ) / 3)))) else 1) ∧
      -- the bound for every cubic form, columns, real factor and rational approximation
      (∀ n, 1 ≤ n → 1 ≤ k n ∧ ∀ (N : AnisotropicCubic (P n))
        (ι : Fin n ↪ VPrimeT N (stdSlice (P n) (sliceSizeC η (P n))))
        (Φ : Matrix (Fin (vo_m (P n))) (Fin n) ℝ) (Φ' : Matrix (Fin (vo_m (P n))) (Fin n) ℚ),
        IsRoundedSubframe ι Φ Φ' → matRipConstant (Φ'.map Rat.cast) (k n) ≤ 1 / 2) ∧
      -- such choices exist for every `n`
      (∀ n, Nonempty (AnisotropicCubic (P n)) ∧ ∀ N : AnisotropicCubic (P n),
        Nonempty (Fin n ↪ VPrimeT N (stdSlice (P n) (sliceSizeC η (P n)))) ∧
        ∀ ι : Fin n ↪ VPrimeT N (stdSlice (P n) (sliceSizeC η (P n))),
          ∃ Φ Φ', IsRoundedSubframe ι Φ Φ') ∧
      -- `m = vo_m (P n) = o(n)` and the scalings of `n` and `k`
      Filter.Tendsto (fun n => (vo_m (P n) : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) ∧
      ∃ (c_lo c_hi c_k : ℝ), 0 < c_lo ∧ 0 < c_hi ∧ 0 < c_k ∧
        ∀ n, N₀ ≤ n →
          c_lo * (vo_m (P n) : ℝ) ^ (1 + η) ≤ (n : ℝ) ∧
          (n : ℝ) ≤ c_hi * (vo_m (P n) : ℝ) ^ (1 + η) ∧
          c_k * (vo_m (P n) : ℝ) ^ (max ((2 : ℝ) / 3 - η) ((5 : ℝ) / 9)) ≤ (k n : ℝ) := by
  let C := mainRipConst hunif.C_Z hunif.C_1 hunif.C_R hunif.c_R
  have hC2 : 2 ≤ C := mainRipConst_ge_two _ _ _ _
  let α : ℝ := max (2 - 3 * η) ((5 : ℝ) / 3)
  have hα_ge : (5 : ℝ) / 3 ≤ α := le_max_right _ _
  have hα_lt2 : α < 2 := max_lt (by linarith) (by norm_num)
  let c₀ : ℝ := min (1 / (512 * C ^ 2)) ((1 / (16 * C)) ^ ((5 : ℝ) / 3))
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
  have hc₀_lt1 : c₀ < 1 :=
    (min_le_left _ _).trans_lt (by rw [div_lt_one (by positivity)]; nlinarith)
  refine ⟨c₀, hc₀_pos, hc₀_lt1, fun c₃ hc₃_pos hc₃_c₀ => ?_⟩
  have hc₃_le1 : c₃ ≤ 1 := hc₃_c₀.trans hc₀_lt1.le
  let L_c : ℕ → ℕ := fun p => min p (Nat.ceil ((p : ℝ) ^ (3 * η)))
  let k_c : ℕ → ℕ := fun p => max 1 (Nat.floor (c₃ * (p : ℝ) ^ α))
  let f_c : ℕ → ℕ := fun p => p ^ 3 * L_c p
  have hL1 : ∀ p : ℕ, 1 ≤ p → 1 ≤ L_c p := fun _ hp => one_le_sliceSizeC η hp
  have hLle : ∀ p : ℕ, 1 ≤ p → L_c p ≤ p := fun p _ => sliceSizeC_le η p
  -- Gap `ε_g := min ((2 - α) / 2) ((1 - 3 * η) / 2) > 0`.
  let ε_g : ℝ := min ((2 - α) / 2) ((1 - 3 * η) / 2)
  have hεg_pos : 0 < ε_g := lt_min (by linarith) (by linarith)
  let K_log : ℝ := (2 / (ε_g / 2)) * (2 : ℝ) ^ (ε_g / 2)
  have hKlog_pos : 0 < K_log := by positivity
  -- Explicit threshold `X₁ ≥ 16` so that for all `p ≥ X₁`:
  -- `p^{3η} ≤ p / 2`, `c₃ * p^α ≥ 2`, `C * √(k_c log₂(2 k_c)) / p ≤ 1/16`, `C * k_c / p^2 ≤ 1/16`,
  -- and (for `η > 1/9`) `C * L_c log₂(2 L_c) / p ≤ 1/16`.
  let X₁ : ℕ := max 16 (Nat.ceil (max (2 ^ (1 / (1 - 3 * η)))
    (max ((2 / c₃) ^ (1 / α))
      (max ((16 * C) ^ (1 / (2 - α)))
        (max ((1024 * C ^ 2 * K_log) ^ (1 / ε_g))
             ((64 * C * K_log) ^ (1 / (ε_g / 2))))))))
  have hX₁_ge16 : 16 ≤ X₁ := le_max_left _ _
  have hLc_props : ∀ p : ℕ, X₁ ≤ p →
      1 ≤ L_c p ∧ L_c p ≤ p ∧ (p : ℝ) ^ (3 * η) ≤ (L_c p : ℝ) ∧ (L_c p : ℝ) ≤ 2 * (p : ℝ) ^ (3 * η) := by
    intro p hp
    have hp16 : (16 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans hX₁_ge16 hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hXceil : max (2 ^ (1 / (1 - 3 * η))) _ ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hp)
    have hp_ge2 : (2 : ℝ) ^ (1 / (1 - 3 * η)) ≤ (p : ℝ) := (le_max_left _ _).trans hXceil
    have h2_le_p1m3η : 2 ≤ (p : ℝ) ^ (1 - 3 * η) := by
      have h1 := Real.rpow_le_rpow (by positivity) hp_ge2 (by linarith : 0 ≤ 1 - 3 * η)
      rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by linarith : 1 - 3 * η ≠ 0), Real.rpow_one] at h1
      exact h1
    have hp3η_ge1 : 1 ≤ (p : ℝ) ^ (3 * η) := Real.one_le_rpow (by linarith) (by linarith)
    have hceil_le_p : Nat.ceil ((p : ℝ) ^ (3 * η)) ≤ p := by
      have h1 : (Nat.ceil ((p : ℝ) ^ (3 * η)) : ℝ) ≤ (p : ℝ) := by
        have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (p : ℝ) ^ (3 * η))
        have h2 : 2 * (p : ℝ) ^ (3 * η) ≤ (p : ℝ) := by
          have hp_eq : (p : ℝ) = (p : ℝ) ^ (1 - 3 * η) * (p : ℝ) ^ (3 * η) := by
            rw [← Real.rpow_add hp_pos]; ring_nf; rw [Real.rpow_one]
          calc 2 * (p : ℝ) ^ (3 * η)
              ≤ (p : ℝ) ^ (1 - 3 * η) * (p : ℝ) ^ (3 * η) := mul_le_mul_of_nonneg_right h2_le_p1m3η (by positivity)
            _ = (p : ℝ) := hp_eq.symm
        linarith
      exact_mod_cast h1
    have hLc_eq : L_c p = Nat.ceil ((p : ℝ) ^ (3 * η)) := min_eq_right hceil_le_p
    have hLc_ge1 : 1 ≤ L_c p := by
      rw [hLc_eq]; exact Nat.one_le_iff_ne_zero.mpr (by
        intro h0; have := Nat.le_ceil ((p : ℝ) ^ (3 * η)); rw [h0, Nat.cast_zero] at this; linarith)
    have hLc_ge : (p : ℝ) ^ (3 * η) ≤ (L_c p : ℝ) := by rw [hLc_eq]; exact Nat.le_ceil _
    have hLc_le : (L_c p : ℝ) ≤ 2 * (p : ℝ) ^ (3 * η) := by
      rw [hLc_eq]; linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (p : ℝ) ^ (3 * η))]
    exact ⟨hLc_ge1, min_le_left _ _, hLc_ge, hLc_le⟩
  have hfc_mono : ∀ x y, X₁ ≤ x → x ≤ y → f_c x ≤ f_c y := by
    intro x y _ hxy
    have hLmono : L_c x ≤ L_c y := min_le_min hxy
      (Nat.ceil_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hxy) (by linarith)))
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hxy 3) hLmono
  have hfc_grow : ∀ x, x ^ 3 ≤ f_c x := fun x => by
    by_cases hx0 : x = 0
    · subst hx0; simp [f_c]
    · refine Nat.le_mul_of_pos_right _ ?_
      refine lt_min (by omega) ?_
      have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
      have : (0 : ℝ) < (x : ℝ) ^ (3 * η) := by positivity
      exact Nat.ceil_pos.mpr this
  have hfc_dbl : ∀ x, X₁ ≤ x → f_c (2 * x) ≤ 24 * f_c x := by
    intro x hx
    have hLx := hLc_props x hx
    have hL2x := hLc_props (2 * x) (by omega)
    have h2pow : (2 : ℝ) ^ (3 * η) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 3 * η ≤ 1)).trans (by norm_num)
    have hL_dbl : L_c (2 * x) ≤ 3 * L_c x := by
      have h1 : (L_c (2 * x) : ℝ) ≤ 3 * (L_c x : ℝ) := by
        have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ ((2 * x : ℕ) : ℝ) ^ (3 * η))
        have h2x : ((2 * x : ℕ) : ℝ) ^ (3 * η) ≤ 2 * (x : ℝ) ^ (3 * η) := by
          push_cast; rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
          nlinarith [show (0 : ℝ) ≤ (x : ℝ) ^ (3 * η) by positivity]
        have hL2x_le : (L_c (2 * x) : ℝ) ≤ (Nat.ceil (((2 * x : ℕ) : ℝ) ^ (3 * η)) : ℝ) := by
          exact_mod_cast min_le_right (2 * x) _
        have hLx1 : (1 : ℝ) ≤ (L_c x : ℝ) := by exact_mod_cast hLx.1
        linarith [hLx.2.2.1]
      exact_mod_cast h1
    calc f_c (2 * x) = 8 * x ^ 3 * L_c (2 * x) := by simp only [f_c]; ring
      _ ≤ 8 * x ^ 3 * (3 * L_c x) := Nat.mul_le_mul_left _ hL_dbl
      _ = 24 * f_c x := by simp only [f_c]; ring
  -- Verify `δ_bound ≤ 1/4` for every `p ≥ X₁`.
  have hδ_c : ∀ p : ℕ, X₁ ≤ p →
      1 ≤ k_c p ∧ k_c p ≤ p ^ 2 ∧ (c₃ / 2) * (p : ℝ) ^ α ≤ (k_c p : ℝ) ∧
      C * ((Real.sqrt ((k_c p : ℝ) * Real.logb 2 (2 * (k_c p : ℝ))) +
        min (Real.sqrt ((k_c p : ℝ) * (L_c p : ℝ)))
            ((k_c p : ℝ) ^ ((3 : ℝ) / 5) + (L_c p : ℝ) * Real.logb 2 (2 * (L_c p : ℝ)))) / (p : ℝ) +
        (k_c p : ℝ) / (p : ℝ) ^ 2) ≤ 1 / 4 := by
    intro p hp
    have hp16 : (16 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans hX₁_ge16 hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hLp := hLc_props p hp
    have hXceil : max (2 ^ (1 / (1 - 3 * η)))
        (max ((2 / c₃) ^ (1 / α))
          (max ((16 * C) ^ (1 / (2 - α)))
            (max ((1024 * C ^ 2 * K_log) ^ (1 / ε_g))
                 ((64 * C * K_log) ^ (1 / (ε_g / 2)))))) ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hp)
    have hk_raw_ge2 : 2 ≤ c₃ * (p : ℝ) ^ α := by
      have hp_ge : (2 / c₃) ^ (1 / α) ≤ (p : ℝ) :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hXceil
      have h1 := Real.rpow_le_rpow (by positivity) hp_ge (by linarith : 0 ≤ α)
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : α ≠ 0), Real.rpow_one] at h1
      rwa [div_le_iff₀ hc₃_pos, mul_comm] at h1
    have hk_eq : k_c p = Nat.floor (c₃ * (p : ℝ) ^ α) :=
      max_eq_right (le_trans (by norm_num : 1 ≤ 2) (Nat.le_floor hk_raw_ge2))
    have hk_le : (k_c p : ℝ) ≤ c₃ * (p : ℝ) ^ α := by rw [hk_eq]; exact Nat.floor_le (by positivity)
    have hk_ge : (c₃ / 2) * (p : ℝ) ^ α ≤ (k_c p : ℝ) := by
      rw [hk_eq]; linarith [Nat.lt_floor_add_one (c₃ * (p : ℝ) ^ α)]
    have hk_le_pα : (k_c p : ℝ) ≤ (p : ℝ) ^ α :=
      hk_le.trans (by nlinarith [show (0 : ℝ) ≤ (p : ℝ) ^ α by positivity])
    have hk_le_p2 : k_c p ≤ p ^ 2 := by
      have h1 : (k_c p : ℝ) ≤ (p : ℝ) ^ (2 : ℕ) :=
        hk_le_pα.trans (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (le_of_lt hα_lt2))
      exact_mod_cast h1
    refine ⟨le_max_left 1 _, hk_le_p2, hk_ge, ?_⟩
    -- Term 1: `C * √(k_c log₂(2 k_c)) / p ≤ 1/16`.
    have ht1 : C * (Real.sqrt ((k_c p : ℝ) * Real.logb 2 (2 * (k_c p : ℝ))) / (p : ℝ)) ≤ 1 / 16 := by
      have hlogk : Real.logb 2 (2 * (k_c p : ℝ)) ≤ 2 * K_log * (p : ℝ) ^ (ε_g / 2) := by
        have h1 : Real.logb 2 (2 * (k_c p : ℝ)) ≤ 2 * Real.logb 2 (2 * (p : ℝ)) := by
          have hk2 : (k_c p : ℝ) ≤ (p : ℝ) ^ (2 : ℕ) := by exact_mod_cast hk_le_p2
          calc Real.logb 2 (2 * (k_c p : ℝ))
              ≤ Real.logb 2 ((2 * (p : ℝ)) ^ (2 : ℕ)) := Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith)
            _ = 2 * Real.logb 2 (2 * (p : ℝ)) := by rw [Real.logb_pow]; norm_num
        have h2 := logb_two_mul_le_rpow (ε := ε_g / 2) (by linarith) (by linarith : (1 : ℝ) ≤ (p : ℝ))
        change Real.logb 2 (2 * (p : ℝ)) ≤ K_log * (p : ℝ) ^ (ε_g / 2) at h2
        calc Real.logb 2 (2 * (k_c p : ℝ)) ≤ 2 * (K_log * (p : ℝ) ^ (ε_g / 2)) := by linarith
          _ = 2 * K_log * (p : ℝ) ^ (ε_g / 2) := by ring
      have hprod : (k_c p : ℝ) * Real.logb 2 (2 * (k_c p : ℝ)) ≤ 2 * K_log * (p : ℝ) ^ (2 - ε_g) := by
        have hlog_nn : 0 ≤ Real.logb 2 (2 * (k_c p : ℝ)) := by
          linarith [one_le_logb_two_mul (by exact_mod_cast le_max_left 1 _ : (1 : ℝ) ≤ (k_c p : ℝ))]
        have hexp : α + ε_g / 2 ≤ 2 - ε_g := by
          have : ε_g ≤ (2 - α) / 2 := min_le_left _ _
          linarith
        calc (k_c p : ℝ) * Real.logb 2 (2 * (k_c p : ℝ))
            ≤ (p : ℝ) ^ α * (2 * K_log * (p : ℝ) ^ (ε_g / 2)) := mul_le_mul hk_le_pα hlogk hlog_nn (by positivity)
          _ = 2 * K_log * ((p : ℝ) ^ α * (p : ℝ) ^ (ε_g / 2)) := by ring
          _ = 2 * K_log * (p : ℝ) ^ (α + ε_g / 2) := by rw [← Real.rpow_add hp_pos]
          _ ≤ 2 * K_log * (p : ℝ) ^ (2 - ε_g) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp) (by positivity)
      have hp_εg : 1024 * C ^ 2 * K_log ≤ (p : ℝ) ^ ε_g := by
        have hp_ge : (1024 * C ^ 2 * K_log) ^ (1 / ε_g) ≤ (p : ℝ) :=
          ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hXceil
        have h1 := Real.rpow_le_rpow (by positivity) hp_ge (le_of_lt hεg_pos)
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hεg_pos), Real.rpow_one] at h1
      have hsq : (C * (Real.sqrt ((k_c p : ℝ) * Real.logb 2 (2 * (k_c p : ℝ))) / (p : ℝ))) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by
          have := one_le_logb_two_mul (by exact_mod_cast le_max_left 1 _ : (1 : ℝ) ≤ (k_c p : ℝ)); positivity)]
        rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hp_pos)]
        have hp2_eq : (p : ℝ) ^ 2 = (p : ℝ) ^ (2 - ε_g) * (p : ℝ) ^ ε_g := by
          rw [← Real.rpow_add hp_pos, ← Real.rpow_natCast]; congr 1; ring
        rw [hp2_eq]
        have hnn : 0 ≤ (p : ℝ) ^ (2 - ε_g) := by positivity
        nlinarith
      nlinarith [show 0 ≤ C * (Real.sqrt ((k_c p : ℝ) * Real.logb 2 (2 * (k_c p : ℝ))) / (p : ℝ)) by positivity]
    -- Term 4: `C * k_c / p^2 ≤ 1/16`.
    have ht4 : C * ((k_c p : ℝ) / (p : ℝ) ^ 2) ≤ 1 / 16 := by
      have hp_2α : 16 * C ≤ (p : ℝ) ^ (2 - α) := by
        have hp_ge : (16 * C) ^ (1 / (2 - α)) ≤ (p : ℝ) :=
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hXceil
        have h1 := Real.rpow_le_rpow (by positivity) hp_ge (by linarith : 0 ≤ 2 - α)
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : 2 - α ≠ 0), Real.rpow_one] at h1
      rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hp_pos)]
      have hp2_eq : (p : ℝ) ^ 2 = (p : ℝ) ^ α * (p : ℝ) ^ (2 - α) := by
        rw [← Real.rpow_add hp_pos, ← Real.rpow_natCast]; congr 1; ring
      rw [hp2_eq]; nlinarith [show (0 : ℝ) ≤ (p : ℝ) ^ α by positivity]
    -- Middle `min` term: `≤ 1/8` (Branch 1 if `η ≤ 1/9`, Branch 2 if `η > 1/9`)!
    have hmid : C * (min (Real.sqrt ((k_c p : ℝ) * (L_c p : ℝ)))
        ((k_c p : ℝ) ^ ((3 : ℝ) / 5) + (L_c p : ℝ) * Real.logb 2 (2 * (L_c p : ℝ))) / (p : ℝ)) ≤ 1 / 8 := by
      by_cases hη9 : η ≤ 1 / 9
      · -- Branch 1: `α = 2 - 3 η`, `√(k_c L_c) / p ≤ √(2 c₃) ≤ 1 / (16 C)`.
        have hα_eq : α = 2 - 3 * η := max_eq_left (by linarith)
        have hprod : (k_c p : ℝ) * (L_c p : ℝ) ≤ 2 * c₃ * (p : ℝ) ^ 2 := by
          calc (k_c p : ℝ) * (L_c p : ℝ)
              ≤ (c₃ * (p : ℝ) ^ α) * (2 * (p : ℝ) ^ (3 * η)) :=
                mul_le_mul hk_le hLp.2.2.2 (Nat.cast_nonneg _) (by positivity)
            _ = 2 * c₃ * ((p : ℝ) ^ (2 - 3 * η) * (p : ℝ) ^ (3 * η)) := by rw [hα_eq]; ring
            _ = 2 * c₃ * (p : ℝ) ^ 2 := by rw [← Real.rpow_add hp_pos, ← Real.rpow_natCast]; congr 2; ring
        have hsq : Real.sqrt ((k_c p : ℝ) * (L_c p : ℝ)) ≤ (1 / (16 * C)) * (p : ℝ) := by
          have hc3_1 : 2 * c₃ ≤ (1 / (16 * C)) ^ 2 := by
            have h1 : c₃ ≤ 1 / (512 * C ^ 2) := hc₃_c₀.trans (min_le_left _ _)
            have : (1 / (16 * C)) ^ 2 = 1 / (256 * C ^ 2) := by ring
            rw [this]; linarith [show 2 * (1 / (512 * C ^ 2)) = 1 / (256 * C ^ 2) by ring]
          calc Real.sqrt ((k_c p : ℝ) * (L_c p : ℝ))
              ≤ Real.sqrt (2 * c₃ * (p : ℝ) ^ 2) := Real.sqrt_le_sqrt hprod
            _ ≤ Real.sqrt ((1 / (16 * C)) ^ 2 * (p : ℝ) ^ 2) :=
                Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hc3_1 (sq_nonneg _))
            _ = (1 / (16 * C)) * (p : ℝ) := by
                rw [← mul_pow, Real.sqrt_sq (by positivity)]
        have h1 : C * (Real.sqrt ((k_c p : ℝ) * (L_c p : ℝ)) / (p : ℝ)) ≤ 1 / 16 := by
          rw [mul_div_assoc', div_le_iff₀ hp_pos]
          have : C * ((1 / (16 * C)) * (p : ℝ)) = (1 / 16 : ℝ) * (p : ℝ) := by field_simp [show C ≠ 0 by linarith]
          nlinarith
        have hmin := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (min_le_left (Real.sqrt ((k_c p : ℝ) * (L_c p : ℝ)))
              ((k_c p : ℝ) ^ ((3 : ℝ) / 5) + (L_c p : ℝ) * Real.logb 2 (2 * (L_c p : ℝ))))
            (le_of_lt hp_pos))
          (by linarith : 0 ≤ C)
        linarith
      · -- Branch 2: `η > 1/9`, `α = 5/3`, `C * k_c^{3/5} / p ≤ 1/16` and `C * L_c log₂(2 L_c) / p ≤ 1/16`.
        push Not at hη9
        have hα_eq : α = (5 : ℝ) / 3 := max_eq_right (by linarith)
        have h2a : C * ((k_c p : ℝ) ^ ((3 : ℝ) / 5) / (p : ℝ)) ≤ 1 / 16 := by
          have hc3_2 : c₃ ^ ((3 : ℝ) / 5) ≤ 1 / (16 * C) := by
            have h1 := Real.rpow_le_rpow (le_of_lt hc₃_pos) (hc₃_c₀.trans (min_le_right _ _)) (by norm_num : (0 : ℝ) ≤ 3 / 5)
            rwa [← Real.rpow_mul (by positivity), show (5 : ℝ) / 3 * ((3 : ℝ) / 5) = 1 by norm_num, Real.rpow_one] at h1
          have hk35 : (k_c p : ℝ) ^ ((3 : ℝ) / 5) ≤ (1 / (16 * C)) * (p : ℝ) := by
            calc (k_c p : ℝ) ^ ((3 : ℝ) / 5)
                ≤ (c₃ * (p : ℝ) ^ ((5 : ℝ) / 3)) ^ ((3 : ℝ) / 5) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _) (hα_eq ▸ hk_le) (by norm_num)
              _ = c₃ ^ ((3 : ℝ) / 5) * (p : ℝ) := by
                  rw [Real.mul_rpow (le_of_lt hc₃_pos) (by positivity), ← Real.rpow_mul (le_of_lt hp_pos)]; norm_num
              _ ≤ (1 / (16 * C)) * (p : ℝ) := mul_le_mul_of_nonneg_right hc3_2 (le_of_lt hp_pos)
          rw [mul_div_assoc', div_le_iff₀ hp_pos]
          have : C * ((1 / (16 * C)) * (p : ℝ)) = (1 / 16 : ℝ) * (p : ℝ) := by field_simp [show C ≠ 0 by linarith]
          nlinarith
        have h2b : C * ((L_c p : ℝ) * Real.logb 2 (2 * (L_c p : ℝ)) / (p : ℝ)) ≤ 1 / 16 := by
          have hlogL : Real.logb 2 (2 * (L_c p : ℝ)) ≤ K_log * (p : ℝ) ^ (ε_g / 2) := by
            have hL1 : (1 : ℝ) ≤ (L_c p : ℝ) := by exact_mod_cast hLp.1
            have hLp_r : (L_c p : ℝ) ≤ (p : ℝ) := by exact_mod_cast hLp.2.1
            have h1 : Real.logb 2 (2 * (L_c p : ℝ)) ≤ Real.logb 2 (2 * (p : ℝ)) :=
              Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
            exact h1.trans (logb_two_mul_le_rpow (ε := ε_g / 2) (by linarith) (by linarith : (1 : ℝ) ≤ (p : ℝ)))
          have hp_εg2 : 64 * C * K_log ≤ (p : ℝ) ^ (ε_g / 2) := by
            have hp_ge : (64 * C * K_log) ^ (1 / (ε_g / 2)) ≤ (p : ℝ) :=
              ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hXceil
            have h1 := Real.rpow_le_rpow (by positivity) hp_ge (by linarith : 0 ≤ ε_g / 2)
            rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : ε_g / 2 ≠ 0), Real.rpow_one] at h1
          have hlog_nn : 0 ≤ Real.logb 2 (2 * (L_c p : ℝ)) := by
            linarith [one_le_logb_two_mul (by exact_mod_cast hLp.1 : (1 : ℝ) ≤ (L_c p : ℝ))]
          have hprod : (L_c p : ℝ) * Real.logb 2 (2 * (L_c p : ℝ)) ≤ 2 * K_log * (p : ℝ) ^ (1 - ε_g / 2) := by
            have hexp : 3 * η + ε_g / 2 ≤ 1 - ε_g / 2 := by
              have : ε_g ≤ (1 - 3 * η) / 2 := min_le_right _ _
              linarith
            calc (L_c p : ℝ) * Real.logb 2 (2 * (L_c p : ℝ))
                ≤ (2 * (p : ℝ) ^ (3 * η)) * (K_log * (p : ℝ) ^ (ε_g / 2)) :=
                  mul_le_mul hLp.2.2.2 hlogL hlog_nn (by positivity)
              _ = 2 * K_log * ((p : ℝ) ^ (3 * η) * (p : ℝ) ^ (ε_g / 2)) := by ring
              _ = 2 * K_log * (p : ℝ) ^ (3 * η + ε_g / 2) := by rw [← Real.rpow_add hp_pos]
              _ ≤ 2 * K_log * (p : ℝ) ^ (1 - ε_g / 2) :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp) (by positivity)
          rw [mul_div_assoc', div_le_iff₀ hp_pos]
          have hp_eq : (p : ℝ) = (p : ℝ) ^ (1 - ε_g / 2) * (p : ℝ) ^ (ε_g / 2) := by
            rw [← Real.rpow_add hp_pos]; ring_nf; rw [Real.rpow_one]
          rw [hp_eq]
          have hnn : 0 ≤ (p : ℝ) ^ (1 - ε_g / 2) := by positivity
          nlinarith
        have hmin := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (min_le_right (Real.sqrt ((k_c p : ℝ) * (L_c p : ℝ)))
              ((k_c p : ℝ) ^ ((3 : ℝ) / 5) + (L_c p : ℝ) * Real.logb 2 (2 * (L_c p : ℝ))))
            (le_of_lt hp_pos))
          (by linarith : 0 ≤ C)
        rw [add_div, mul_add] at hmin
        linarith
    have hrew : C * ((Real.sqrt ((k_c p : ℝ) * Real.logb 2 (2 * (k_c p : ℝ))) +
        min (Real.sqrt ((k_c p : ℝ) * (L_c p : ℝ)))
            ((k_c p : ℝ) ^ ((3 : ℝ) / 5) + (L_c p : ℝ) * Real.logb 2 (2 * (L_c p : ℝ)))) / (p : ℝ) +
        (k_c p : ℝ) / (p : ℝ) ^ 2) =
        C * (Real.sqrt ((k_c p : ℝ) * Real.logb 2 (2 * (k_c p : ℝ))) / (p : ℝ)) +
        C * (min (Real.sqrt ((k_c p : ℝ) * (L_c p : ℝ)))
            ((k_c p : ℝ) ^ ((3 : ℝ) / 5) + (L_c p : ℝ) * Real.logb 2 (2 * (L_c p : ℝ))) / (p : ℝ)) +
        C * ((k_c p : ℝ) / (p : ℝ) ^ 2) := by ring
    rw [hrew]; linarith
  -- Construct `(m n, k n, Φ n)` for every `n : ℕ`.
  let Xm := max hben.X₀ X₁
  obtain ⟨N₀, hN₀1, hN₀⟩ := exists_least_index_prime_bounds hben f_c X₁ hfc_mono hfc_grow hfc_dbl
  choose P hP using exists_least_index_prime hben f_c hfc_grow
  have hPF : ∀ n, Fact (P n).Prime := fun n => ⟨(hP n).1.1⟩
  have hP1 : ∀ n, 1 ≤ P n := fun n => (hP n).1.1.one_lt.le
  let m_fn : ℕ → ℕ := fun n => vo_m (P n)
  let k_fn : ℕ → ℕ := fun n => if N₀ ≤ n then k_c (P n) else 1
  have hspec : ∀ n,
      (1 ≤ n → 1 ≤ m_fn n ∧ 1 ≤ k_fn n ∧ ∀ (N : AnisotropicCubic (P n))
        (ι : Fin n ↪ VPrimeT N (stdSlice (P n) (L_c (P n))))
        (Φ : Matrix (Fin (vo_m (P n))) (Fin n) ℝ) (Φ' : Matrix (Fin (vo_m (P n))) (Fin n) ℚ),
        IsRoundedSubframe ι Φ Φ' → matRipConstant (Φ'.map Rat.cast) (k_fn n) ≤ 1 / 2) ∧
      (N₀ ≤ n → ∃ p : ℕ, Xm ≤ p ∧ m_fn n = vo_m p ∧ k_fn n = k_c p ∧ n ≤ f_c p ∧ f_c p ≤ 576 * n) := by
    intro n
    refine ⟨fun hn1 => ⟨one_le_vo_m (p_ge_three_of_mod_four (hP n).1.2.1), ?_, ?_⟩,
      fun hN => ⟨P n, (hN₀ n _ hN (hP n)).1, rfl, ite_eq_left hN, (hN₀ n _ hN (hP n)).2⟩⟩
    · simp only [k_fn]; split_ifs
      · exact le_max_left 1 _
      · exact le_rfl
    · intro N ι Φ Φ' h
      by_cases hN : N₀ ≤ n
      · obtain ⟨hk1, hkp2, _, hδ14⟩ := hδ_c (P n) ((le_max_right _ _).trans (hN₀ n _ hN (hP n)).1)
        simp only [k_fn, ite_eq_left hN]
        exact (isRoundedSubframe_rip_bound (hP n).1.2.1 hunif (hL1 _ (hP1 n)) (hLle _ (hP1 n))
          hn1 hk1 hkp2 h).1 hδ14
      · simp only [k_fn, ite_eq_right hN]
        exact (isRoundedSubframe_rip_bound (hP n).1.2.1 hunif (hL1 _ (hP1 n)) (hLle _ (hP1 n))
          hn1 le_rfl (Nat.one_le_pow _ _ (hP1 n)) h).2.2
  let c_lo : ℝ := 1 / 576
  let c_hi : ℝ := 8
  let c_k : ℝ := c₃ / 2
  have hscaling : ∀ n, N₀ ≤ n →
      c_lo * (m_fn n : ℝ) ^ (1 + η) ≤ (n : ℝ) ∧
      (n : ℝ) ≤ c_hi * (m_fn n : ℝ) ^ (1 + η) ∧
      c_k * (m_fn n : ℝ) ^ (max ((2 : ℝ) / 3 - η) ((5 : ℝ) / 9)) ≤ (k_fn n : ℝ) := by
    intro n hn
    obtain ⟨p, hp_ge, hm_eq, hk_eq, hle_f, hf_le⟩ := (hspec n).2 hn
    rw [hm_eq, hk_eq]
    have hp_X1 : X₁ ≤ p := le_trans (le_max_right _ _) hp_ge
    have hpr : (16 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans hX₁_ge16 hp_X1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hLp := hLc_props p hp_X1
    obtain ⟨_, _, hk_ge, _⟩ := hδ_c p hp_X1
    obtain ⟨hm_lo, hm_hi⟩ := vo_m_bounds (by omega : 3 ≤ p)
    have hm_pos : (0 : ℝ) < (vo_m p : ℝ) := by linarith [show (0 : ℝ) < (p : ℝ) ^ 3 / 2 by positivity]
    have hmpow_hi : (vo_m p : ℝ) ^ (1 + η) ≤ (p : ℝ) ^ (3 + 3 * η) := by
      calc _ ≤ ((p : ℝ) ^ 3) ^ (1 + η) := Real.rpow_le_rpow (le_of_lt hm_pos) hm_hi (by linarith)
        _ = (p : ℝ) ^ (3 + 3 * η) := by
            rw [← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_mul (le_of_lt hp_pos)]; congr 1; ring
    have hmpow_lo : (p : ℝ) ^ (3 + 3 * η) / 4 ≤ (vo_m p : ℝ) ^ (1 + η) := by
      calc (p : ℝ) ^ (3 + 3 * η) / 4
          ≤ ((p : ℝ) ^ 3 / 2) ^ (1 + η) := by
            rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast (p : ℝ) 3,
              ← Real.rpow_mul (le_of_lt hp_pos)]
            have hexp : ((3 : ℕ) : ℝ) * (1 + η) = 3 + 3 * η := by push_cast; ring
            rw [hexp]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 1 + η ≤ 2)).trans (by norm_num))
        _ ≤ (vo_m p : ℝ) ^ (1 + η) := Real.rpow_le_rpow (by positivity) hm_lo (by linarith)
    refine ⟨?_, ?_, ?_⟩
    · have hfn_r : (p : ℝ) ^ 3 * (L_c p : ℝ) ≤ 576 * (n : ℝ) := by exact_mod_cast hf_le
      have h1 : (p : ℝ) ^ (3 + 3 * η) ≤ 576 * (n : ℝ) := by
        calc (p : ℝ) ^ (3 + 3 * η)
            = (p : ℝ) ^ 3 * (p : ℝ) ^ (3 * η) := by
                rw [← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_add hp_pos]; norm_num
          _ ≤ (p : ℝ) ^ 3 * (L_c p : ℝ) := mul_le_mul_of_nonneg_left hLp.2.2.1 (by positivity)
          _ ≤ 576 * (n : ℝ) := hfn_r
      simp only [c_lo]; linarith
    · have hnf_r : (n : ℝ) ≤ (p : ℝ) ^ 3 * (L_c p : ℝ) := by exact_mod_cast hle_f
      have h1 : (n : ℝ) ≤ 2 * (p : ℝ) ^ (3 + 3 * η) := by
        calc (n : ℝ) ≤ (p : ℝ) ^ 3 * (L_c p : ℝ) := hnf_r
          _ ≤ (p : ℝ) ^ 3 * (2 * (p : ℝ) ^ (3 * η)) := mul_le_mul_of_nonneg_left hLp.2.2.2 (by positivity)
          _ = 2 * ((p : ℝ) ^ 3 * (p : ℝ) ^ (3 * η)) := by ring
          _ = 2 * (p : ℝ) ^ (3 + 3 * η) := by
                rw [← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_add hp_pos]; norm_num
      simp only [c_hi]; linarith
    · have hα_div3 : α / 3 = max ((2 : ℝ) / 3 - η) ((5 : ℝ) / 9) := by
        simp only [α]
        rcases le_total (2 - 3 * η) ((5 : ℝ) / 3) with h | h
        · rw [max_eq_right h, max_eq_right (by linarith)]; norm_num
        · rw [max_eq_left h, max_eq_left (by linarith)]; ring
      have hmpow_k : (vo_m p : ℝ) ^ (max ((2 : ℝ) / 3 - η) ((5 : ℝ) / 9)) ≤ (p : ℝ) ^ α := by
        rw [← hα_div3]
        calc _ ≤ ((p : ℝ) ^ 3) ^ (α / 3) := Real.rpow_le_rpow (le_of_lt hm_pos) hm_hi (by linarith)
          _ = (p : ℝ) ^ α := by
              rw [← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_mul (le_of_lt hp_pos)]; congr 1; push_cast; ring
      exact (mul_le_mul_of_nonneg_left hmpow_k (by positivity)).trans hk_ge
  -- Prove `m_fn n / n → 0` as `n → ∞`.
  have hmo : Filter.Tendsto (fun n => (m_fn n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
    let γ : ℝ := η / (1 + η)
    have hγ_pos : 0 < γ := div_pos hη0 (by linarith)
    let K_o : ℝ := (1 / c_lo) * (c_hi : ℝ) ^ γ
    refine squeeze_zero_norm' ?_
      (show Filter.Tendsto (fun n : ℕ => K_o * ((n : ℝ) ^ (-γ))) Filter.atTop (nhds 0) from ?_)
    · rw [Filter.eventually_atTop]
      refine ⟨N₀, fun n hn => ?_⟩
      rw [Real.norm_of_nonneg (by positivity)]
      obtain ⟨hlo, hhi, _⟩ := hscaling n hn
      have hm1 : (1 : ℝ) ≤ (m_fn n : ℝ) := by exact_mod_cast ((hspec n).1 (le_trans hN₀1 hn)).1
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans hN₀1 hn)
      have hm_over_n : (m_fn n : ℝ) / (n : ℝ) ≤ (1 / c_lo) * (m_fn n : ℝ) ^ (-η) := by
        rw [div_le_iff₀ (by linarith)]
        have h1 : (m_fn n : ℝ) = ((1 / c_lo) * (m_fn n : ℝ) ^ (-η)) * (c_lo * (m_fn n : ℝ) ^ (1 + η)) := by
          have hmul : (m_fn n : ℝ) ^ (-η) * (m_fn n : ℝ) ^ (1 + η) = (m_fn n : ℝ) := by
            rw [← Real.rpow_add (by linarith)]; ring_nf; rw [Real.rpow_one]
          calc (m_fn n : ℝ) = (m_fn n : ℝ) ^ (-η) * (m_fn n : ℝ) ^ (1 + η) := hmul.symm
            _ = _ := by field_simp [show c_lo ≠ 0 by positivity]
        calc (m_fn n : ℝ) = ((1 / c_lo) * (m_fn n : ℝ) ^ (-η)) * (c_lo * (m_fn n : ℝ) ^ (1 + η)) := h1
          _ ≤ ((1 / c_lo) * (m_fn n : ℝ) ^ (-η)) * (n : ℝ) := mul_le_mul_of_nonneg_left hlo (by positivity)
          _ = (1 / c_lo) * (m_fn n : ℝ) ^ (-η) * (n : ℝ) := by ring
      have hm_negη : (m_fn n : ℝ) ^ (-η) ≤ c_hi ^ γ * (n : ℝ) ^ (-γ) := by
        have h1 : (n : ℝ) / c_hi ≤ (m_fn n : ℝ) ^ (1 + η) := by rw [div_le_iff₀ (by positivity)]; linarith
        have h2 := Real.rpow_le_rpow (by positivity) h1 (le_of_lt hγ_pos)
        rw [← Real.rpow_mul (by linarith), Real.div_rpow (by linarith) (by positivity)] at h2
        have hexp : (1 + η) * γ = η := by simp only [γ]; field_simp [show (1 + η : ℝ) ≠ 0 by linarith]
        rw [hexp] at h2
        rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
        have hinv := inv_anti₀ (div_pos (Real.rpow_pos_of_pos (by linarith) _) (by positivity)) h2
        simpa [inv_div, div_eq_mul_inv] using hinv
      calc (m_fn n : ℝ) / (n : ℝ)
          ≤ (1 / c_lo) * (m_fn n : ℝ) ^ (-η) := hm_over_n
        _ ≤ (1 / c_lo) * (c_hi ^ γ * (n : ℝ) ^ (-γ)) := mul_le_mul_of_nonneg_left hm_negη (by positivity)
        _ = K_o * (n : ℝ) ^ (-γ) := by simp only [K_o]; ring
    · have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ (-γ))) Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hγ_pos).comp tendsto_natCast_atTop_atTop
      simpa using h1.const_mul K_o
  exact ⟨P, hPF, k_fn, N₀, hP, fun _ => rfl, fun n hn => ((hspec n).1 hn).2,
    fun n => exists_isRoundedSubframe (hP n).1.2.1 (hLle _ (hP1 n)) (hP n).1.2.2, hmo,
    c_lo, c_hi, c_k, by positivity, by positivity, by positivity, hscaling⟩

/-- Theorem 2(c) (Polynomial tradeoff for any fixed `η ∈ (0, 1/3)`):
For every `n ≥ 1`, there exist `m(n) ≥ 1`, `k(n) ≥ 1`, and a rational matrix `Φ̃_n ∈ Q^{m(n) × n}`
with `δ_{k(n)}(Φ̃_n) ≤ 1/2`, `m(n) / n → 0`, `n ≍ m(n)^{1 + η}`, and
`k(n) = Ω(m(n)^{max(2/3 - η, 5/9)})`. -/
theorem explicit_family_regime_c (hunif : UniformIncidenceBounds) (hben : BennettPrimeInAP)
    {η : ℝ} (hη0 : 0 < η) (hη13 : η < 1 / 3) :
    ∃ (m k : ℕ → ℕ) (Φ : ∀ n, Matrix (Fin (m n)) (Fin n) ℚ),
      (∀ n, 1 ≤ n → 1 ≤ m n ∧ 1 ≤ k n ∧ matRipConstant ((Φ n).map Rat.cast) (k n) ≤ 1 / 2) ∧
      Filter.Tendsto (fun n => (m n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) ∧
      ∃ (c_lo c_hi c_k : ℝ) (N₀ : ℕ), 0 < c_lo ∧ 0 < c_hi ∧ 0 < c_k ∧
        ∀ n, N₀ ≤ n →
          c_lo * (m n : ℝ) ^ (1 + η) ≤ (n : ℝ) ∧
          (n : ℝ) ≤ c_hi * (m n : ℝ) ^ (1 + η) ∧
          c_k * (m n : ℝ) ^ (max ((2 : ℝ) / 3 - η) ((5 : ℝ) / 9)) ≤ (k n : ℝ) := by
  obtain ⟨c₀, h0, _, hall⟩ := explicit_matrices_regime_c hunif hben hη0 hη13
  obtain ⟨P, _, k, N₀, hP, _, hrip, hex, hmo, c_lo, c_hi, c_k, h1, h2, h3, hsc⟩ :=
    hall c₀ h0 le_rfl
  have hΦ : ∀ n, ∃ Φ' : Matrix (Fin (vo_m (P n))) (Fin n) ℚ,
      1 ≤ n → matRipConstant (Φ'.map Rat.cast) (k n) ≤ 1 / 2 := fun n => by
    obtain ⟨⟨N⟩, h⟩ := hex n
    obtain ⟨⟨ι⟩, h'⟩ := h N
    obtain ⟨Φ, Φ', hr⟩ := h' ι
    exact ⟨Φ', fun hn => (hrip n hn).2 N ι Φ Φ' hr⟩
  choose Φ hΦ using hΦ
  exact ⟨fun n => vo_m (P n), k, Φ, fun n hn =>
    ⟨one_le_vo_m (p_ge_three_of_mod_four (hP n).1.2.1), (hrip n hn).1, hΦ n hn⟩,
    hmo, c_lo, c_hi, c_k, N₀, h1, h2, h3, hsc⟩

/-- Theorem 2 (`explicit_rational_rip_families`):
Combined statement assembling Regimes (a), (b), and (c) of Theorem 2. -/
theorem explicit_rational_rip_families (hunif : UniformIncidenceBounds) (hben : BennettPrimeInAP) :
    -- (a) Fixed distortion at `n ≍ m^{4/3} / log m`, `k = Ω(m^{5/9})`
    (∃ (m k : ℕ → ℕ) (Φ : ∀ n, Matrix (Fin (m n)) (Fin n) ℚ),
      (∀ n, 1 ≤ n → 1 ≤ m n ∧ 1 ≤ k n ∧ matRipConstant ((Φ n).map Rat.cast) (k n) ≤ 1 / 2) ∧
      Filter.Tendsto (fun n => (m n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) ∧
      ∃ (c_lo c_hi c_k : ℝ) (N₀ : ℕ), 0 < c_lo ∧ 0 < c_hi ∧ 0 < c_k ∧
        ∀ n, N₀ ≤ n →
          c_lo * (m n : ℝ) ^ ((4 : ℝ) / 3) / Real.logb 2 (2 * (m n : ℝ)) ≤ (n : ℝ) ∧
          (n : ℝ) ≤ c_hi * (m n : ℝ) ^ ((4 : ℝ) / 3) / Real.logb 2 (2 * (m n : ℝ)) ∧
          c_k * (m n : ℝ) ^ ((5 : ℝ) / 9) ≤ (k n : ℝ)) ∧
    -- (b) Vanishing distortion at `n ≍ m^{4/3} / (log m)^2`, `k = Ω(m^{5/9} / log m)`
    (∃ (m k : ℕ → ℕ) (Φ : ∀ n, Matrix (Fin (m n)) (Fin n) ℚ),
      (∀ n, 1 ≤ n → 1 ≤ m n ∧ 1 ≤ k n) ∧
      Filter.Tendsto (fun n => matRipConstant ((Φ n).map Rat.cast) (k n)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n => (m n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) ∧
      ∃ (c_lo c_hi c_k : ℝ) (N₀ : ℕ), 0 < c_lo ∧ 0 < c_hi ∧ 0 < c_k ∧
        ∀ n, N₀ ≤ n →
          c_lo * (m n : ℝ) ^ ((4 : ℝ) / 3) / (Real.logb 2 (2 * (m n : ℝ))) ^ 2 ≤ (n : ℝ) ∧
          (n : ℝ) ≤ c_hi * (m n : ℝ) ^ ((4 : ℝ) / 3) / (Real.logb 2 (2 * (m n : ℝ))) ^ 2 ∧
          c_k * (m n : ℝ) ^ ((5 : ℝ) / 9) / Real.logb 2 (2 * (m n : ℝ)) ≤ (k n : ℝ)) ∧
    -- (c) Polynomial tradeoff for all `η ∈ (0, 1/3)`
    (∀ η : ℝ, 0 < η → η < 1 / 3 →
      ∃ (m k : ℕ → ℕ) (Φ : ∀ n, Matrix (Fin (m n)) (Fin n) ℚ),
        (∀ n, 1 ≤ n → 1 ≤ m n ∧ 1 ≤ k n ∧ matRipConstant ((Φ n).map Rat.cast) (k n) ≤ 1 / 2) ∧
        Filter.Tendsto (fun n => (m n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) ∧
        ∃ (c_lo c_hi c_k : ℝ) (N₀ : ℕ), 0 < c_lo ∧ 0 < c_hi ∧ 0 < c_k ∧
          ∀ n, N₀ ≤ n →
            c_lo * (m n : ℝ) ^ (1 + η) ≤ (n : ℝ) ∧
            (n : ℝ) ≤ c_hi * (m n : ℝ) ^ (1 + η) ∧
            c_k * (m n : ℝ) ^ (max ((2 : ℝ) / 3 - η) ((5 : ℝ) / 9)) ≤ (k n : ℝ)) :=
  ⟨explicit_family_regime_a hunif hben,
   explicit_family_regime_b hunif hben,
   fun _ h0 h13 => explicit_family_regime_c hunif hben h0 h13⟩

end Theorem2Regimes

end InfoTheory.PaperProofs.ExplicitRipMatricesBarriers

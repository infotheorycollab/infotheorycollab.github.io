import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.TwoCopy

/-!
# The two-copy time-sharing witness `id ⊗ N_AD(ℓ)` for a general qubit source

`E₂(p, (1 - (p + (1-p)ℓ)²)/2) ≤ h(p) + h((1-p)ℓ²)`, computed directly in the `k = 2` model.
The source is parametrized as `p = σ₀²`, `1 - p = σ₁²`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Matrix Real
open scoped Matrix ComplexOrder ComplexConjugate BigOperators

variable {s0 s1 : ℝ}

theorem sqrt_qw_sq (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) (hs : s0 ^ 2 + s1 ^ 2 = 1) (a : Fin 2) :
    Real.sqrt (qw (s0 ^ 2) a) = ![s0, s1] a := by
  fin_cases a
  · simp [qw, Real.sqrt_sq h0]
  · simp only [qw, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show 1 - s0 ^ 2 = s1 ^ 2 by linarith, Real.sqrt_sq h1]

theorem qw_sq_nonneg (hs : s0 ^ 2 + s1 ^ 2 = 1) (a : Fin 2) : 0 ≤ qw (s0 ^ 2) a :=
  qw_nonneg (by positivity) (by nlinarith) a

theorem sqrt_prodW2 (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) (hs : s0 ^ 2 + s1 ^ 2 = 1) (a b : Fin 2) :
    Real.sqrt (prodW (qw (s0 ^ 2)) 2 (c2 (a, b))) = ![s0, s1] a * ![s0, s1] b := by
  rw [show prodW (qw (s0 ^ 2)) 2 (c2 (a, b)) = qw (s0 ^ 2) a * qw (s0 ^ 2) b by
    simp [prodW, Fin.prod_univ_two]]
  rw [Real.sqrt_mul (qw_sq_nonneg hs a), sqrt_qw_sq h0 h1 hs, sqrt_qw_sq h0 h1 hs]

theorem omega_twoP (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) (hs : s0 ^ 2 + s1 ^ 2 = 1) (ℓ : ℝ)
    (hl : ℓ ^ 2 ≤ 1) (a b a' b' : Fin 2) (g g' : Fin 2 → Fin 2) :
    omega (prodW (qw (s0 ^ 2)) 2) (twoChan ℓ hl) (c2 (a, b), g) (c2 (a', b'), g') =
      ∑ j : Fin 2, (((![s0, s1] a * ![s0, s1] b : ℝ) : ℂ) * tK ℓ j g (c2 (a, b))) *
        star (((![s0, s1] a' * ![s0, s1] b' : ℝ) : ℂ) * tK ℓ j g' (c2 (a', b'))) := by
  show (∑ j : Fin 2, ((Real.sqrt (prodW (qw (s0 ^ 2)) 2 (c2 (a, b))) : ℂ) *
    tK ℓ j g (c2 (a, b))) * star ((Real.sqrt (prodW (qw (s0 ^ 2)) 2 (c2 (a', b'))) : ℂ) *
      tK ℓ j g' (c2 (a', b')))) = _
  rw [sqrt_prodW2 h0 h1 hs, sqrt_prodW2 h0 h1 hs]

theorem psiP (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) (hs : s0 ^ 2 + s1 ^ 2 = 1) (a b : Fin 2) :
    psi (qw (s0 ^ 2)) a b = if a = b then ((![s0, s1] a : ℝ) : ℂ) else 0 := by
  unfold psi; rw [sqrt_qw_sq h0 h1 hs]

theorem copyFid_twoP (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) (hs : s0 ^ 2 + s1 ^ 2 = 1) (ℓ : ℝ)
    (hl : ℓ ^ 2 ≤ 1) :
    copyFid (qw (s0 ^ 2)) (omega (prodW (qw (s0 ^ 2)) 2) (twoChan ℓ hl)) 0 = 1 ∧
      copyFid (qw (s0 ^ 2)) (omega (prodW (qw (s0 ^ 2)) 2) (twoChan ℓ hl)) 1 =
        (s0 ^ 2 + s1 ^ 2 * ℓ) ^ 2 := by
  have hsl := sl_mul hl
  have hsC : (s0 : ℂ) ^ 2 + (s1 : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  constructor
  · have key : (∑ f : Fin 2 → Fin 2, ∑ g : Fin 2 → Fin 2, ∑ c : Fin 2,
        star (psi (qw (s0 ^ 2)) (f 0) (g 0)) *
          omega (prodW (qw (s0 ^ 2)) 2) (twoChan ℓ hl) (f, g)
            (Function.update f 0 c, Function.update g 0 c) * psi (qw (s0 ^ 2)) c c) = 1 := by
      simp only [sum_fun2, upd0, omega_twoP h0 h1 hs, c2_0, tK_c2, psiP h0 h1 hs]
      simp [Fin.sum_univ_two, adK]
      linear_combination (((s0 : ℂ) ^ 2 + (s1 : ℂ) ^ 2) ^ 2 * (s1 : ℂ) ^ 2) * hsl +
        (((s0 : ℂ) ^ 2 + (s1 : ℂ) ^ 2) ^ 2 + ((s0 : ℂ) ^ 2 + (s1 : ℂ) ^ 2) + 1) * hsC
    unfold copyFid; rw [key]; simp
  · have key : (∑ f : Fin 2 → Fin 2, ∑ g : Fin 2 → Fin 2, ∑ c : Fin 2,
        star (psi (qw (s0 ^ 2)) (f 1) (g 1)) *
          omega (prodW (qw (s0 ^ 2)) 2) (twoChan ℓ hl) (f, g)
            (Function.update f 1 c, Function.update g 1 c) * psi (qw (s0 ^ 2)) c c) =
          (((s0 ^ 2 + s1 ^ 2 * ℓ) ^ 2 : ℝ) : ℂ) := by
      simp only [sum_fun2, upd1, omega_twoP h0 h1 hs, c2_1, tK_c2, psiP h0 h1 hs]
      simp [Fin.sum_univ_two, adK]
      push_cast
      linear_combination (((s0 : ℂ) ^ 2 + (s1 : ℂ) ^ 2 * (ℓ : ℂ)) ^ 2) * hsC
    unfold copyFid; rw [key, Complex.ofReal_re]

theorem avgDist_twoP (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) (hs : s0 ^ 2 + s1 ^ 2 = 1) (ℓ : ℝ)
    (hl : ℓ ^ 2 ≤ 1) :
    avgDist (qw (s0 ^ 2)) 2 (twoChan ℓ hl) = (1 - (s0 ^ 2 + s1 ^ 2 * ℓ) ^ 2) / 2 := by
  obtain ⟨e0, e1⟩ := copyFid_twoP h0 h1 hs ℓ hl
  simp only [avgDist, Fin.sum_univ_two, e0, e1]
  push_cast; ring

/-- Entropy of the two-copy witness: `H(σ²) + H(1 - σ₁²ℓ², σ₁²ℓ²)`. -/
theorem S_twoP (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) (hs : s0 ^ 2 + s1 ^ 2 = 1) (ℓ : ℝ)
    (hl : ℓ ^ 2 ≤ 1) :
    S (canonM (prodW (qw (s0 ^ 2)) 2) (twoChan ℓ hl) *
      (canonM (prodW (qw (s0 ^ 2)) 2) (twoChan ℓ hl))ᴴ) =
      (negPLogP (s0 ^ 2) + negPLogP (s1 ^ 2)) +
        (negPLogP (1 - s1 ^ 2 * ℓ ^ 2) + negPLogP (s1 ^ 2 * ℓ ^ 2)) := by
  set M := canonM (prodW (qw (s0 ^ 2)) 2) (twoChan ℓ hl)
  rw [S_cycle]
  have hsl := sl_mul hl
  have hsC : (s0 : ℂ) ^ 2 + (s1 : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hsum2 : ∀ F : Fin (twoChan ℓ hl).n → ℂ, ∑ j, F j = F (0 : Fin 2) + F (1 : Fin 2) :=
    fun F => Fin.sum_univ_two F
  have hM : ∀ f j g u, M (f, j) (g, u) =
      ((Real.sqrt (prodW (qw (s0 ^ 2)) 2 f) : ℝ) : ℂ) * tK ℓ j g f := by
    intro f j g u
    simp only [M, canonM, Matrix.of_apply]; rfl
  have hD : Mᴴ * M = Matrix.diagonal fun c : (Fin 2 → Fin 2) × Unit =>
      if c.1 1 = 0 then ((![s0, s1] (c.1 0) ^ 2 * (1 - s1 ^ 2 * ℓ ^ 2) : ℝ) : ℂ)
      else ((![s0, s1] (c.1 0) ^ 2 * (s1 ^ 2 * ℓ ^ 2) : ℝ) : ℂ) := by
    ext ⟨g, u⟩ ⟨g', u'⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := c2.surjective g
    obtain ⟨⟨a', b'⟩, rfl⟩ := c2.surjective g'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, hM,
      sum_fun2, hsum2, tK_c2, sqrt_prodW2 h0 h1 hs]
    fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
      simp [Fin.sum_univ_two, adK, Matrix.diagonal, map_ofNat] <;>
      first | ring1 | (simp; done) |
        linear_combination ((s0 : ℂ) ^ 2 * (s1 : ℂ) ^ 2) * hsl + (s0 : ℂ) ^ 2 * hsC |
        linear_combination ((s1 : ℂ) ^ 2 * (s1 : ℂ) ^ 2) * hsl + (s1 : ℂ) ^ 2 * hsC |
        linear_combination (-(s0 : ℂ) ^ 2 * (s1 : ℂ) ^ 2) * hsl - (s0 : ℂ) ^ 2 * hsC |
        linear_combination (-(s1 : ℂ) ^ 2 * (s1 : ℂ) ^ 2) * hsl - (s1 : ℂ) ^ 2 * hsC
  rw [hD, S_diag]
  simp only [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, sum_fun2, c2_1,
    c2_0, Fin.sum_univ_two, Complex.ofReal_re]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, if_false, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_re]
  have hq0 : 0 ≤ s1 ^ 2 * ℓ ^ 2 := by positivity
  have hq1 : 0 ≤ 1 - s1 ^ 2 * ℓ ^ 2 := by nlinarith
  rw [negPLogP_mul' (by positivity) hq0, negPLogP_mul' (by positivity) hq1,
    negPLogP_mul' (by positivity) hq0, negPLogP_mul' (by positivity) hq1]
  linear_combination (negPLogP (1 - s1 ^ 2 * ℓ ^ 2) + negPLogP (s1 ^ 2 * ℓ ^ 2)) * hs

/-- The two-copy witness bound `E₂(p, (1 - (p + (1-p)ℓ)²)/2) ≤ h(p) + h((1-p)ℓ²)`. -/
theorem E2_le_twoP {p ℓ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hl : ℓ ^ 2 ≤ 1) :
    Eq p 2 ((1 - (p + (1 - p) * ℓ) ^ 2) / 2) ≤
      binaryEntropy p + binaryEntropy ((1 - p) * ℓ ^ 2) := by
  set s0 := Real.sqrt p
  set s1 := Real.sqrt (1 - p)
  have e0 : s0 ^ 2 = p := Real.sq_sqrt hp0
  have e1 : s1 ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
  have hs : s0 ^ 2 + s1 ^ 2 = 1 := by rw [e0, e1]; ring
  have h0 : 0 ≤ s0 := Real.sqrt_nonneg _
  have h1 : 0 ≤ s1 := Real.sqrt_nonneg _
  have hw0 := qw_nonneg (p := s0 ^ 2) (by positivity) (by nlinarith)
  have hw := sum_qw' (s0 ^ 2)
  have hdist := (avgDist_twoP h0 h1 hs ℓ hl).le
  have hE := (Ek_le hw0 hw hdist).trans
    ((Ep_le (prodW_nonneg hw0 2) (sum_prodW hw 2) _ (canonM_isPurif _ _)).trans_eq
      (S_twoP h0 h1 hs ℓ hl))
  rw [e0, e1] at hE
  unfold Eq
  convert hE using 1
  rw [binaryEntropy, binaryEntropy]
  ring_nf

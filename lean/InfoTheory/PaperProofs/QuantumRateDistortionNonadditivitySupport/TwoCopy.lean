import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.OneCopy

/-!
# The two-copy time-sharing witness `id ⊗ N_AD(ℓ)` for the maximally mixed qubit

`E₂(1/2, (1 - ((1+ℓ)/2)²)/2) ≤ 1 + h(ℓ²/2)`, computed directly in the `k = 2` model.
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Matrix Real
open scoped Matrix ComplexOrder ComplexConjugate BigOperators

/-- `Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2)`. -/
def c2 : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) where
  toFun q := ![q.1, q.2]
  invFun f := (f 0, f 1)
  left_inv _ := rfl
  right_inv f := funext fun i => by fin_cases i <;> rfl

theorem sum_fun2 {M : Type} [AddCommMonoid M] (F : (Fin 2 → Fin 2) → M) :
    ∑ f, F f = ∑ a, ∑ b, F (c2 (a, b)) := by
  rw [← c2.sum_comp, Fintype.sum_prod_type]

@[simp] theorem c2_0 (a b : Fin 2) : c2 (a, b) 0 = a := rfl
@[simp] theorem c2_1 (a b : Fin 2) : c2 (a, b) 1 = b := rfl

theorem upd0 (a b c : Fin 2) : Function.update (c2 (a, b)) 0 c = c2 (c, b) := by
  funext i; fin_cases i <;> rfl

theorem upd1 (a b c : Fin 2) : Function.update (c2 (a, b)) 1 c = c2 (a, c) := by
  funext i; fin_cases i <;> rfl

/-- Kraus operators of `id ⊗ N_AD(ℓ)`. -/
def tK (ℓ : ℝ) (j : Fin 2) : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  Matrix.of fun g f => if f 0 = g 0 then adK ℓ j (g 1) (f 1) else 0

theorem tK_c2 (ℓ : ℝ) (j a b a' b' : Fin 2) :
    tK ℓ j (c2 (a', b')) (c2 (a, b)) = if a = a' then adK ℓ j b' b else 0 := rfl

/-- The channel `id ⊗ N_AD(ℓ)` on two qubits. -/
def twoChan (ℓ : ℝ) (h1 : ℓ ^ 2 ≤ 1) : KChan (Fin 2 → Fin 2) (Fin 2 → Fin 2) where
  n := 2
  K := tK ℓ
  tp := by
    have hs := sl_mul h1
    ext f f'
    obtain ⟨⟨a, b⟩, rfl⟩ := c2.surjective f
    obtain ⟨⟨a', b'⟩, rfl⟩ := c2.surjective f'
    rw [Matrix.sum_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      EmbeddingLike.apply_eq_iff_eq, sum_fun2, tK_c2]
    fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
      simp [Fin.sum_univ_two, adK] <;> linear_combination hs

/-- `√(1/2)` as a complex number. -/
def uh : ℂ := (Real.sqrt (1 / 2) : ℂ)

@[simp] theorem star_uh : star uh = uh := Complex.conj_ofReal _
@[simp] theorem conj_uh : (starRingEnd ℂ) uh = uh := Complex.conj_ofReal _

theorem uh_mul : uh * uh = 1 / 2 := by
  rw [uh, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring

/-- The weights of `ρ_{1/2}^{⊗2}`. -/
theorem prodW_half (f : Fin 2 → Fin 2) : prodW (qw (1 / 2)) 2 f = 1 / 4 := by
  simp only [prodW, Fin.prod_univ_two]
  have h : ∀ a : Fin 2, qw (1 / 2) a = 1 / 2 := by intro a; fin_cases a <;> simp [qw] <;> norm_num
  rw [h, h]; norm_num

theorem sqrt_quarter : Real.sqrt (1 / 4) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem omega_two (ℓ : ℝ) (h1 : ℓ ^ 2 ≤ 1) (f g f' g' : Fin 2 → Fin 2) :
    omega (prodW (qw (1 / 2)) 2) (twoChan ℓ h1) (f, g) (f', g') =
      ∑ j : Fin 2, (1 / 4 : ℂ) * (tK ℓ j g f * star (tK ℓ j g' f')) := by
  show (∑ j : Fin 2, ((Real.sqrt (prodW (qw (1 / 2)) 2 f) : ℂ) * tK ℓ j g f) *
    star ((Real.sqrt (prodW (qw (1 / 2)) 2 f') : ℂ) * tK ℓ j g' f')) = _
  simp only [prodW_half, sqrt_quarter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
  push_cast; ring

theorem psi_half (a b : Fin 2) : psi (qw (1 / 2)) a b = if a = b then uh else 0 := by
  have h : ∀ a : Fin 2, qw (1 / 2) a = 1 / 2 := by intro a; fin_cases a <;> simp [qw] <;> norm_num
  unfold psi; rw [h a]; rfl

theorem copyFid_two (ℓ : ℝ) (h1 : ℓ ^ 2 ≤ 1) :
    copyFid (qw (1 / 2)) (omega (prodW (qw (1 / 2)) 2) (twoChan ℓ h1)) 0 = 1 ∧
      copyFid (qw (1 / 2)) (omega (prodW (qw (1 / 2)) 2) (twoChan ℓ h1)) 1 =
        ((1 + ℓ) / 2) ^ 2 := by
  have hs := sl_mul h1
  have hh := uh_mul
  constructor
  · have key : (∑ f : Fin 2 → Fin 2, ∑ g : Fin 2 → Fin 2, ∑ c : Fin 2,
        star (psi (qw (1 / 2)) (f 0) (g 0)) *
          omega (prodW (qw (1 / 2)) 2) (twoChan ℓ h1) (f, g)
            (Function.update f 0 c, Function.update g 0 c) * psi (qw (1 / 2)) c c) = 1 := by
      simp only [sum_fun2, upd0, omega_two, c2_0, tK_c2, psi_half]
      simp [Fin.sum_univ_two, adK]
      linear_combination (1 + (ℓ : ℂ) ^ 2 + sl ℓ * sl ℓ) * hh + (1 / 2 : ℂ) * hs
    unfold copyFid; rw [key]; simp
  · have key : (∑ f : Fin 2 → Fin 2, ∑ g : Fin 2 → Fin 2, ∑ c : Fin 2,
        star (psi (qw (1 / 2)) (f 1) (g 1)) *
          omega (prodW (qw (1 / 2)) 2) (twoChan ℓ h1) (f, g)
            (Function.update f 1 c, Function.update g 1 c) * psi (qw (1 / 2)) c c) =
          (((1 + ℓ) / 2) ^ 2 : ℝ) := by
      simp only [sum_fun2, upd1, omega_two, c2_1, tK_c2, psi_half]
      simp [Fin.sum_univ_two, adK]
      push_cast
      linear_combination ((1 + (ℓ : ℂ)) ^ 2 / 2) * hh
    unfold copyFid; rw [key, Complex.ofReal_re]

theorem avgDist_two (ℓ : ℝ) (h1 : ℓ ^ 2 ≤ 1) :
    avgDist (qw (1 / 2)) 2 (twoChan ℓ h1) = (1 - ((1 + ℓ) / 2) ^ 2) / 2 := by
  obtain ⟨h0, h1'⟩ := copyFid_two ℓ h1
  simp only [avgDist, Fin.sum_univ_two, h0, h1']
  push_cast; ring

theorem negPLogP_half : negPLogP (1 / 2) = 1 / 2 := by
  rw [negPLogP, if_neg (by norm_num), log2, one_div, Real.log_inv]
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

/-- Entropy of the two-copy witness: `1 + h(ℓ²/2)`. -/
theorem S_two (ℓ : ℝ) (h1 : ℓ ^ 2 ≤ 1) :
    S (canonM (prodW (qw (1 / 2)) 2) (twoChan ℓ h1) *
      (canonM (prodW (qw (1 / 2)) 2) (twoChan ℓ h1))ᴴ) = 1 + binaryEntropy (ℓ ^ 2 / 2) := by
  set M := canonM (prodW (qw (1 / 2)) 2) (twoChan ℓ h1)
  rw [S_cycle]
  have hs := sl_mul h1
  have hsum2 : ∀ F : Fin (twoChan ℓ h1).n → ℂ, ∑ j, F j = F (0 : Fin 2) + F (1 : Fin 2) :=
    fun F => Fin.sum_univ_two F
  have hM : ∀ f j g u, M (f, j) (g, u) = (1 / 2 : ℂ) * tK ℓ j g f := by
    intro f j g u
    simp only [M, canonM, Matrix.of_apply, prodW_half, sqrt_quarter]
    push_cast; rfl
  have hD : Mᴴ * M = Matrix.diagonal fun c : (Fin 2 → Fin 2) × Unit =>
      if c.1 1 = 0 then (((1 / 2) * (1 - ℓ ^ 2 / 2) : ℝ) : ℂ)
      else (((1 / 2) * (ℓ ^ 2 / 2) : ℝ) : ℂ) := by
    ext ⟨g, u⟩ ⟨g', u'⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := c2.surjective g
    obtain ⟨⟨a', b'⟩, rfl⟩ := c2.surjective g'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, hM,
      sum_fun2, hsum2, tK_c2]
    fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
      simp [Fin.sum_univ_two, adK, Matrix.diagonal, map_ofNat] <;>
      first | ring1 | (simp; done) | linear_combination (1 / 4 : ℂ) * hs |
        linear_combination (-1 / 4 : ℂ) * hs
  rw [hD, S_diag]
  simp only [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, sum_fun2, c2_1,
    Fin.sum_univ_two, Complex.ofReal_re]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, if_false]
  simp only [Complex.ofReal_re]
  have hq0 : 0 ≤ ℓ ^ 2 / 2 := by positivity
  have hq1 : 0 ≤ 1 - ℓ ^ 2 / 2 := by nlinarith
  rw [negPLogP_mul' (by norm_num) hq0, negPLogP_mul' (by norm_num) hq1, negPLogP_half,
    binaryEntropy]
  ring

/-- The two-copy witness bound `E₂(1/2, D) ≤ 1 + h(ℓ²/2)`. -/
theorem E2_half_le (ℓ : ℝ) (h1 : ℓ ^ 2 ≤ 1) :
    Eq (1 / 2) 2 ((1 - ((1 + ℓ) / 2) ^ 2) / 2) ≤ 1 + binaryEntropy (ℓ ^ 2 / 2) := by
  have hw0 := qw_nonneg (p := 1 / 2) (by norm_num) (by norm_num)
  have hw := sum_qw' (1 / 2)
  have hdist := (avgDist_two ℓ h1).le
  refine (Ek_le hw0 hw hdist).trans ?_
  refine (Ep_le (prodW_nonneg hw0 2) (sum_prodW hw 2) _ (canonM_isPurif _ _)).trans ?_
  rw [S_two]

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

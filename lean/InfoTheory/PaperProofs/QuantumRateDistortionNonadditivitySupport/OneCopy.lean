import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.Bridge
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.AmplitudeCurvature

/-!
# The exact one-copy curve (Theorem 2) and the one-copy side of Theorem 1

* `adChan ℓ` : the amplitude-damping channel `K₀ = diag(1, ℓ)`, `K₁ = √(1-ℓ²) |0⟩⟨1|`.
* `E1_le_dampingCurve` : `E₁(p, D) ≤ A(p, D)` (Proposition 3(1)).
* `dampingCurve_le_E1` : the converse on the regions of Theorem 2.
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Matrix Real
open scoped Matrix ComplexOrder ComplexConjugate BigOperators

/-- `√(1 - ℓ²)` as a complex number. -/
def sl (ℓ : ℝ) : ℂ := (Real.sqrt (1 - ℓ ^ 2) : ℂ)

@[simp] theorem conj_sl (ℓ : ℝ) : (starRingEnd ℂ) (sl ℓ) = sl ℓ := Complex.conj_ofReal _
@[simp] theorem star_sl (ℓ : ℝ) : star (sl ℓ) = sl ℓ := Complex.conj_ofReal _

theorem sl_mul {ℓ : ℝ} (h1 : ℓ ^ 2 ≤ 1) : sl ℓ * sl ℓ = 1 - (ℓ : ℂ) ^ 2 := by
  rw [sl, ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]; push_cast; ring

/-- Kraus operators of the amplitude-damping channel. -/
def adK (ℓ : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, (ℓ : ℂ)], !![0, sl ℓ; 0, 0]]

theorem sqrt_mul_self_c {x : ℝ} (hx : 0 ≤ x) : (Real.sqrt x : ℂ) * Real.sqrt x = x := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]

/-- The amplitude-damping channel on a qubit. -/
def adChan (ℓ : ℝ) (h1 : ℓ ^ 2 ≤ 1) : KChan (Fin 2) (Fin 2) where
  n := 2
  K := adK ℓ
  tp := by
    have hs := sl_mul h1
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [adK, Fin.sum_univ_two, Matrix.mul_apply, Matrix.one_apply, Complex.conj_ofReal] <;>
      linear_combination hs

/-- A qubit channel as a channel on the one-copy alphabet `Fin 1 → Fin 2`. -/
def lift (N : KChan (Fin 2) (Fin 2)) : KChan (Fin 1 → Fin 2) (Fin 1 → Fin 2) where
  n := N.n
  K j := (N.K j).submatrix c1.symm c1.symm
  tp := by
    have e : ∀ j, ((N.K j).submatrix c1.symm c1.symm)ᴴ * (N.K j).submatrix c1.symm c1.symm =
        ((N.K j)ᴴ * N.K j).submatrix c1.symm c1.symm := fun j => by
      rw [conjTranspose_submatrix, submatrix_mul_equiv]
    simp only [e]
    ext f g
    rw [Matrix.sum_apply]
    simp only [submatrix_apply]
    rw [← Matrix.sum_apply, N.tp]
    simp [Matrix.one_apply]

theorem Ek_nonneg' {α : Type} [Fintype α] [DecidableEq α] {w : α → ℝ} (hw0 : ∀ a, 0 ≤ w a)
    (hw : ∑ a, w a = 1) {k : ℕ} {D : ℝ} : 0 ≤ Ek w k D := by
  apply Real.sInf_nonneg
  rintro e ⟨N, -, rfl⟩
  exact Ep_nonneg (prodW_nonneg hw0 k) (sum_prodW hw k) N

theorem qw_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : Fin 2) : 0 ≤ qw p a := by
  fin_cases a <;> simp [qw] <;> linarith

theorem sum_qw' (p : ℝ) : ∑ a, qw p a = 1 := by simp [qw, Fin.sum_univ_two]

/-- Entries of the transported canonical purification. -/
theorem red_canonM (p : ℝ) (N : KChan (Fin 2) (Fin 2)) (a : Fin 2) (j : Fin (lift N).n)
    (b : Fin 2) (u : Unit) :
    red (canonM (prodW (qw p) 1) (lift N)) (a, j) (b, u) =
      (Real.sqrt (qw p a) : ℂ) * N.K j b a := by
  show (Real.sqrt (prodW (qw p) 1 (c1 a)) : ℂ) * N.K j (c1.symm (c1 b)) (c1.symm (c1 a)) = _
  rw [prodW_one, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Fidelity of the amplitude-damping channel. -/
theorem avgDist_ad {p ℓ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h1 : ℓ ^ 2 ≤ 1) :
    avgDist (qw p) 1 (lift (adChan ℓ h1)) = 1 - (p + (1 - p) * ℓ) ^ 2 := by
  rw [avgDist_one, copyFid_eq_frob hp0 hp1 (canonM_isPurif _ _)]
  congr 1
  have hp := sqrt_mul_self_c hp0
  have hq := sqrt_mul_self_c (show 0 ≤ 1 - p by linarith)
  have hG : ∀ j u, Gmat p (red (canonM (prodW (qw p) 1) (lift (adChan ℓ h1)))) j u =
      (Real.sqrt p : ℂ) * Real.sqrt p * adK ℓ j 0 0 +
        (Real.sqrt (1 - p) : ℂ) * Real.sqrt (1 - p) * adK ℓ j 1 1 := by
    intro j u
    simp only [Gmat, Matrix.of_apply, red_canonM]
    simp [qw, adChan, mul_assoc]
  unfold frob
  simp only [hG, hp, hq]
  change ∑ j : Fin 2, ∑ u : Unit, _ = _
  simp [Fin.sum_univ_two, adK]
  rw [show (p : ℂ) + (1 - p) * ℓ = ((p + (1 - p) * ℓ : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Gram matrix of the transported canonical purification: the (transposed) output state. -/
theorem gram_red {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : KChan (Fin 2) (Fin 2)) (b b' : Fin 2)
    (u u' : Unit) :
    ((red (canonM (prodW (qw p) 1) (lift N)))ᴴ * red (canonM (prodW (qw p) 1) (lift N)))
        (b, u) (b', u') =
      ∑ a, (qw p a : ℂ) * ∑ j : Fin (lift N).n, star (N.K j b a) * N.K j b' a := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, red_canonM,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
  have := sqrt_mul_self_c (qw_nonneg hp0 hp1 a)
  linear_combination (star (N.K j b a) * N.K j b' a) * this

/-- Output entropy of the amplitude-damping witness. -/
theorem S_ad {p ℓ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h1 : ℓ ^ 2 ≤ 1) :
    S (canonM (prodW (qw p) 1) (lift (adChan ℓ h1)) *
      (canonM (prodW (qw p) 1) (lift (adChan ℓ h1)))ᴴ) = binaryEntropy ((1 - p) * ℓ ^ 2) := by
  set M := canonM (prodW (qw p) 1) (lift (adChan ℓ h1))
  rw [← S_red, S_cycle]
  have hs := sl_mul h1
  have hD : (red M)ᴴ * red M = Matrix.diagonal fun c : Fin 2 × Unit =>
      (((if c.1 = 0 then 1 - (1 - p) * ℓ ^ 2 else (1 - p) * ℓ ^ 2) : ℝ) : ℂ) := by
    ext ⟨b, u⟩ ⟨b', u'⟩
    have hg : ((red M)ᴴ * red M) (b, u) (b', u') =
        ∑ a, (qw p a : ℂ) * ∑ j : Fin 2, star (adK ℓ j b a) * adK ℓ j b' a :=
      gram_red hp0 hp1 (adChan ℓ h1) b b' u u'
    rw [hg]
    fin_cases b <;> fin_cases b' <;>
      simp [Fin.sum_univ_two, adK, adChan, qw, Matrix.diagonal] <;>
      first | ring1 | linear_combination ((1 : ℂ) - p) * hs | exact Or.inl trivial | exact Or.inl (by ring)
  rw [hD, S_diag, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton, Complex.ofReal_re]
  simp [binaryEntropy, add_comm]

/-- Proposition 3(1): `E₁(p, D) ≤ A(p, D)`. -/
theorem E1_le_dampingCurve {p D : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p < 1) (hD : 0 ≤ D) :
    E1 p D ≤ dampingCurve p D := by
  have hp0 : 0 ≤ p := by linarith
  have hw0 := qw_nonneg hp0 hp1.le
  have hw : ∑ a, qw p a = 1 := sum_qw' p
  have hW0 := prodW_nonneg hw0 1
  have hW := sum_prodW hw 1
  have hr : 0 < 1 - p := by linarith
  by_cases hDm : D ≤ 1 - p ^ 2
  · set z := Real.sqrt (1 - D)
    have hz2 : z ^ 2 = 1 - D := Real.sq_sqrt (by nlinarith)
    have hz0 : 0 ≤ z := Real.sqrt_nonneg _
    have hpz : p ≤ z := Real.le_sqrt_of_sq_le (by linarith)
    have hz1 : z ≤ 1 := by nlinarith
    set ℓ := (z - p) / (1 - p)
    have hℓ0 : 0 ≤ ℓ := div_nonneg (by linarith) hr.le
    have hℓ1 : ℓ ≤ 1 := (div_le_one hr).2 (by linarith)
    have h1 : ℓ ^ 2 ≤ 1 := by nlinarith
    have hl : p + (1 - p) * ℓ = z := by simp only [ℓ]; field_simp; ring
    have hdist : avgDist (qw p) 1 (lift (adChan ℓ h1)) ≤ D := by
      rw [avgDist_ad hp0 hp1.le, hl, hz2]; linarith
    refine (Ek_le hw0 hw hdist).trans ((Ep_le hW0 hW _ (canonM_isPurif _ _)).trans ?_)
    rw [S_ad hp0 hp1.le, dampingCurve, if_pos hDm, dampingPopulation]
    apply le_of_eq; congr 1; simp only [ℓ]; field_simp <;> rfl
  · push Not at hDm
    have h1 : (0 : ℝ) ^ 2 ≤ 1 := by norm_num
    have hdist : avgDist (qw p) 1 (lift (adChan 0 h1)) ≤ D := by
      rw [avgDist_ad hp0 hp1.le]; nlinarith
    refine (Ek_le hw0 hw hdist).trans ((Ep_le hW0 hW _ (canonM_isPurif _ _)).trans ?_)
    rw [S_ad hp0 hp1.le, dampingCurve, if_neg (not_le.2 hDm)]
    simp [binaryEntropy, negPLogP, log2]

/-- The matrix converse for one purification of one feasible channel. -/
theorem converse_purif {p D : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p < 1) (hD : 0 ≤ D)
    (hDm : D ≤ 1 - p ^ 2)
    (hreg : 3 / 5 ≤ p ∨ (p < 3 / 5 ∧ Qp p ≤ dampingPopulation p D))
    {N : KChan (Fin 1 → Fin 2) (Fin 1 → Fin 2)} (hN : avgDist (qw p) 1 N ≤ D)
    {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {M : Matrix ((Fin 1 → Fin 2) × X) ((Fin 1 → Fin 2) × Y) ℂ}
    (hM : IsPurif (omega (prodW (qw p) 1) N) M) :
    binaryEntropy (dampingPopulation p D) ≤ S (M * Mᴴ) := by
  have hp0 : 0 ≤ p := by linarith
  set z := Real.sqrt (1 - D)
  have hz2 : z ^ 2 = 1 - D := Real.sq_sqrt (by nlinarith)
  have hpz : p ≤ z := Real.le_sqrt_of_sq_le (by linarith)
  have hz1 : z ≤ 1 := by nlinarith [Real.sqrt_nonneg (1 - D)]
  have hG : z ^ 2 ≤ frob (Gmat p (red M)) := by
    rw [← copyFid_eq_frob hp0 hp1.le hM, hz2]
    rw [avgDist_one] at hN; linarith
  obtain ⟨s, m, F⟩ := conv_facts hp hp1 (refMarg_red hp0 hp1.le hM) hpz hG
  rw [S_red] at F
  have hr : 0 < 1 - p := by linarith
  have hq0 : 0 ≤ (z - p) ^ 2 / (1 - p) := div_nonneg (sq_nonneg _) hr.le
  have hq : (z - p) ^ 2 / (1 - p) ≤ 1 - p := by
    rw [div_le_iff₀ hr]; nlinarith
  change binaryEntropy ((z - p) ^ 2 / (1 - p)) ≤ _
  rcases hreg with h | ⟨h, hQ⟩
  · exact part1 F h hq0 hq
  · exact part2 F hp h hq hQ

/-- The converse `A(p, D) ≤ E₁(p, D)` on the regions of Theorem 2. -/
theorem dampingCurve_le_E1 {p D : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p < 1) (hD : 0 ≤ D)
    (hreg : 3 / 5 ≤ p ∨ (p < 3 / 5 ∧ (D ≤ 1 - p ^ 2 → Qp p ≤ dampingPopulation p D))) :
    dampingCurve p D ≤ E1 p D := by
  have hp0 : 0 ≤ p := by linarith
  have hw0 := qw_nonneg hp0 hp1.le
  have hw : ∑ a, qw p a = 1 := sum_qw' p
  have hW0 := prodW_nonneg hw0 1
  have hW := sum_prodW hw 1
  by_cases hDm : D ≤ 1 - p ^ 2
  · rw [dampingCurve, if_pos hDm]
    have h1 : (1 : ℝ) ^ 2 ≤ 1 := by norm_num
    have hne : ∃ N : KChan (Fin 1 → Fin 2) (Fin 1 → Fin 2), avgDist (qw p) 1 N ≤ D :=
      ⟨lift (adChan 1 h1), by rw [avgDist_ad hp0 hp1.le]; nlinarith⟩
    refine le_Ek hne fun N hN => le_Ep N fun X Y _ _ _ _ M hM => ?_
    refine converse_purif hp hp1 hD hDm ?_ hN hM
    rcases hreg with h | ⟨h, hQ⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, hQ hDm⟩
  · rw [dampingCurve, if_neg hDm]
    exact Ek_nonneg' hw0 hw

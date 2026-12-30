import InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCyclesSupport.Definitions
import InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCyclesSupport.HierarchyDuality
import InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCyclesSupport.LinearPovmBetaStar

/-!
# Lemma 2: Hamming-Distance Lovász Slack and Halved Clique Defect

Formalizes:
- `oddCycleH`, `oddCycleTheta`, and `lovaszTheta_cycleGraph`:
  `\vartheta(C_n) = n \cos(\pi/n) / (1 + \cos(\pi/n)) = n / (1 + 2 h)` for odd `n ≥ 3`.
- Direct-sum translation symmetrization and `Tr(H^2) = 1` normalization for EA codes on
  `C_n^{⊠ k}` and `C_{m_1} ⊠ C_{n_1}`.
- `lemma_slack_sym` (Lemma 2(a)) and `lemma_slack_asym` (Lemma 2(b)):
  Hamming-distance Lovász slack and halved clique defect bounds.
-/

open scoped BigOperators Matrix ComplexOrder Classical

namespace InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCycles

open InfoTheory

/-- `h(n) := (2 cos(π / n))^{-1}`. -/
noncomputable def oddCycleH (n : ℕ) : ℝ :=
  1 / (2 * Real.cos (Real.pi / (n : ℝ)))

/-- `t(n) := n * cos(π / n) / (1 + cos(π / n)) = n / (1 + 2 h(n))`. -/
noncomputable def oddCycleTheta (n : ℕ) : ℝ :=
  (n : ℝ) * Real.cos (Real.pi / (n : ℝ)) / (1 + Real.cos (Real.pi / (n : ℝ)))

lemma cos_pi_div_odd_pos {n : ℕ} (hn : 3 ≤ n) : 0 < Real.cos (Real.pi / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · linarith [Real.pi_pos, div_pos Real.pi_pos hn_pos]
  · have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
    exact (div_lt_div_iff_of_pos_left Real.pi_pos hn_pos (by norm_num)).mpr this

lemma cos_pi_div_odd_lt_one {n : ℕ} (hn : 3 ≤ n) : Real.cos (Real.pi / (n : ℝ)) < 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpi_n_pos : 0 < Real.pi / (n : ℝ) := div_pos Real.pi_pos hn_pos
  have hpi_n_lt : Real.pi / (n : ℝ) < Real.pi :=
    div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n))
  have h1 := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
    ⟨le_of_lt hpi_n_pos, le_of_lt hpi_n_lt⟩ hpi_n_pos
  simpa [Real.cos_zero] using h1

lemma oddCycleH_gt_half {n : ℕ} (hn : 3 ≤ n) : (1 / 2 : ℝ) < oddCycleH n := by
  unfold oddCycleH
  have hc_pos := cos_pi_div_odd_pos hn
  have hc_lt := cos_pi_div_odd_lt_one hn
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  linarith

lemma oddCycleH_lt_one {n : ℕ} (hn : 5 ≤ n) : oddCycleH n < 1 := by
  unfold oddCycleH
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc_gt_half : (1 / 2 : ℝ) < Real.cos (Real.pi / (n : ℝ)) := by
    rw [← Real.cos_pi_div_three]
    apply Real.strictAntiOn_cos
    · exact ⟨by positivity, by linarith [div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)]⟩
    · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
    · exact (div_lt_div_iff_of_pos_left Real.pi_pos hn_pos (by norm_num)).mpr (by exact_mod_cast (by omega : 3 < n))
  rw [div_lt_one (by linarith)]
  linarith

lemma oddCycleTheta_eq_div_h {n : ℕ} (hn : 3 ≤ n) :
    oddCycleTheta n = (n : ℝ) / (1 + 2 * oddCycleH n) := by
  unfold oddCycleTheta oddCycleH
  have hc_pos := cos_pi_div_odd_pos hn
  field_simp [ne_of_gt hc_pos, (by linarith : 1 + Real.cos (Real.pi / (n : ℝ)) ≠ 0)]
  ring

lemma oddCycleTheta_pos {n : ℕ} (hn : 3 ≤ n) : 0 < oddCycleTheta n := by
  unfold oddCycleTheta
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc_pos := cos_pi_div_odd_pos hn
  positivity

lemma two_mul_oddCycleTheta_div_n_lt_one {n : ℕ} (hn : 3 ≤ n) :
    2 * oddCycleTheta n / (n : ℝ) < 1 := by
  unfold oddCycleTheta
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc_pos := cos_pi_div_odd_pos hn
  have hc_lt := cos_pi_div_odd_lt_one hn
  have h1 : 2 * ((n : ℝ) * Real.cos (Real.pi / (n : ℝ)) / (1 + Real.cos (Real.pi / (n : ℝ)))) / (n : ℝ) =
      2 * Real.cos (Real.pi / (n : ℝ)) / (1 + Real.cos (Real.pi / (n : ℝ))) := by
    field_simp [ne_of_gt hn_pos, (by linarith : 1 + Real.cos (Real.pi / (n : ℝ)) ≠ 0)]
  rw [h1, div_lt_one (by linarith)]
  linarith

/-- Half-angle identity: `2 * t(n) / n = 1 - tan(π / (2n))^2`. -/
lemma two_mul_oddCycleTheta_div_n_eq_one_sub_tan_sq {n : ℕ} (hn : 3 ≤ n) :
    2 * oddCycleTheta n / (n : ℝ) = 1 - (Real.tan (Real.pi / (2 * (n : ℝ)))) ^ 2 := by
  unfold oddCycleTheta
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set x := Real.pi / (2 * (n : ℝ))
  have h2x : 2 * x = Real.pi / (n : ℝ) := by simp only [x]; field_simp [ne_of_gt hn_pos]
  have hcos_x_pos : 0 < Real.cos x := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · linarith [Real.pi_pos, div_pos Real.pi_pos (by positivity : (0 : ℝ) < 2 * n)]
    · have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      simp only [x]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
  rw [← h2x, Real.cos_two_mul, Real.tan_eq_sin_div_cos, div_pow]
  have hsin2 : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
  rw [hsin2]
  have hden : 1 + (2 * Real.cos x ^ 2 - 1) = 2 * Real.cos x ^ 2 := by ring
  rw [hden]
  field_simp [ne_of_gt hn_pos, ne_of_gt hcos_x_pos]
  ring

/-- 1D odd-cycle Fourier mode nonnegativity: `1 + 2 h(n) cos(2π j / n) ≥ 0` for all `j : Fin n`. -/
lemma oddCycle_fourier_mode_nonneg {n : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (j : Fin n) :
    0 ≤ 1 + 2 * oddCycleH n * Real.cos (2 * Real.pi * (j.1 : ℝ) / (n : ℝ)) := by
  obtain ⟨k, rfl⟩ := hn_odd
  have hn_pos : (0 : ℝ) < (2 * k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hc_pos := cos_pi_div_odd_pos hn3
  set c_val := Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ))
  have hcos_ge : -c_val ≤ Real.cos (2 * Real.pi * (j.1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) := by
    by_cases hj : j.1 ≤ k
    · have h1 : 2 * Real.pi * (j.1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ≤
          Real.pi - Real.pi / ((2 * k + 1 : ℕ) : ℝ) := by
        have hjk : 2 * (j.1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) - 1 := by
          have : (j.1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
          push_cast; linarith
        have hdiv : 2 * Real.pi * (j.1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ≤
            (((2 * k + 1 : ℕ) : ℝ) - 1) * Real.pi / ((2 * k + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (le_of_lt hn_pos)
        calc 2 * Real.pi * (j.1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)
            ≤ (((2 * k + 1 : ℕ) : ℝ) - 1) * Real.pi / ((2 * k + 1 : ℕ) : ℝ) := hdiv
          _ = Real.pi - Real.pi / ((2 * k + 1 : ℕ) : ℝ) := by field_simp [ne_of_gt hn_pos]
      have hanti := Real.strictAntiOn_cos.antitoneOn
        ⟨by positivity, by linarith [div_pos Real.pi_pos hn_pos]⟩
        ⟨by linarith [div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < 2 * k + 1) : (1 : ℝ) < (2 * k + 1 : ℕ))],
         by linarith [div_pos Real.pi_pos hn_pos]⟩ h1
      rwa [Real.cos_pi_sub] at hanti
    · have hsym : Real.cos (2 * Real.pi * (j.1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) =
          Real.cos (2 * Real.pi * ((2 * k + 1 - j.1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) := by
        have harg : 2 * Real.pi * ((2 * k + 1 - j.1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) =
            2 * Real.pi - 2 * Real.pi * (j.1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (Nat.le_of_lt j.2)]
          field_simp [ne_of_gt hn_pos]
        rw [harg, Real.cos_two_pi_sub]
      rw [hsym]
      have h1 : 2 * Real.pi * ((2 * k + 1 - j.1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ≤
          Real.pi - Real.pi / ((2 * k + 1 : ℕ) : ℝ) := by
        have hjk : 2 * ((2 * k + 1 - j.1 : ℕ) : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) - 1 := by
          have : 2 * (2 * k + 1 - j.1) ≤ 2 * k := by omega
          have : (2 * ((2 * k + 1 - j.1 : ℕ) : ℝ)) ≤ 2 * (k : ℝ) := by exact_mod_cast this
          push_cast; linarith
        have hdiv : 2 * Real.pi * ((2 * k + 1 - j.1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ≤
            (((2 * k + 1 : ℕ) : ℝ) - 1) * Real.pi / ((2 * k + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (le_of_lt hn_pos)
        calc 2 * Real.pi * ((2 * k + 1 - j.1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)
            ≤ (((2 * k + 1 : ℕ) : ℝ) - 1) * Real.pi / ((2 * k + 1 : ℕ) : ℝ) := hdiv
          _ = Real.pi - Real.pi / ((2 * k + 1 : ℕ) : ℝ) := by field_simp [ne_of_gt hn_pos]
      have hanti := Real.strictAntiOn_cos.antitoneOn
        ⟨by positivity, by linarith [div_pos Real.pi_pos hn_pos]⟩
        ⟨by linarith [div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < 2 * k + 1) : (1 : ℝ) < (2 * k + 1 : ℕ))],
         by linarith [div_pos Real.pi_pos hn_pos]⟩ h1
      rwa [Real.cos_pi_sub] at hanti
  have hmul : 2 * oddCycleH (2 * k + 1) * (-c_val) = -1 := by
    unfold oddCycleH; change 2 * (1 / (2 * c_val)) * (-c_val) = -1
    field_simp [ne_of_gt hc_pos]
  nlinarith [mul_le_mul_of_nonneg_left hcos_ge (by unfold oddCycleH; positivity : 0 ≤ 2 * oddCycleH (2 * k + 1))]

/-- Exact Lovász theta of the odd cycle `C_n` (`n` odd, `n ≥ 3`):
    `\vartheta(C_n) = n \cos(\pi/n) / (1 + \cos(\pi/n))`. -/
theorem lovaszTheta_cycleGraph {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn3 : 3 ≤ n) :
    lovaszTheta (cycleGraph n) = oddCycleTheta n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc_pos := cos_pi_div_odd_pos hn3
  set h := oddCycleH n
  set t := oddCycleTheta n
  apply le_antisymm
  · -- Upper bound via DFT orthonormal representation in `ℝ^(2 * n)`
    -- Coordinate `2*j` is `√((1 + 2h cos(2π j/n)) / n) * cos(2π j x / n)`,
    -- coordinate `2*j+1` is `√((1 + 2h cos(2π j/n)) / n) * sin(2π j x / n)`.
    -- Handle `c = e_0` has `⟨c, u_x⟩ = √((1 + 2h) / n) = 1 / √t`.
    let lam : Fin n → ℝ := fun j => 1 + 2 * h * Real.cos (2 * Real.pi * (j.1 : ℝ) / (n : ℝ))
    have hlam_nn : ∀ j : Fin n, 0 ≤ lam j := fun j => oddCycle_fourier_mode_nonneg hn_odd hn3 j
    let u : ZMod n → Fin (2 * n) → ℝ := fun x idx =>
      let j : Fin n := ⟨idx.1 / 2, by omega⟩
      let amp := Real.sqrt (lam j / (n : ℝ))
      let ang := 2 * Real.pi * (j.1 : ℝ) * (x.val : ℝ) / (n : ℝ)
      if idx.1 % 2 = 0 then amp * Real.cos ang else amp * Real.sin ang
    let c : Fin (2 * n) → ℝ := fun idx => if idx.1 = 0 then 1 else 0
    have hdot : ∀ x y : ZMod n, ∑ idx : Fin (2 * n), u x idx * u y idx =
        (1 / (n : ℝ)) * ∑ j : Fin n, lam j *
          Real.cos (2 * Real.pi * (j.1 : ℝ) * ((x.val : ℝ) - (y.val : ℝ)) / (n : ℝ)) := by
      intro x y
      -- Group `2*j` and `2*j+1`
      let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
        { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
          invFun := fun idx => (⟨idx.1 / 2, by omega⟩, ⟨idx.1 % 2, Nat.mod_lt _ (by norm_num)⟩)
          left_inv := fun p => by ext <;> simp <;> omega
          right_inv := fun idx => by ext; simp; omega }
      rw [← e.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [Fin.sum_univ_two]
      simp only [e, Equiv.coe_fn_mk, u]
      have hdiv0 : (2 * j.1 + 0) / 2 = j.1 := by omega
      have hdiv1 : (2 * j.1 + 1) / 2 = j.1 := by omega
      have hmod0 : (2 * j.1 + 0) % 2 = 0 := by omega
      have hmod1 : (2 * j.1 + 1) % 2 = 1 := by omega
      simp only [Fin.val_zero, Fin.val_one, hdiv0, hdiv1, hmod0, hmod1, ↓reduceIte, one_ne_zero]
      have hsq : Real.sqrt (lam j / (n : ℝ)) * Real.sqrt (lam j / (n : ℝ)) = lam j / (n : ℝ) :=
        Real.mul_self_sqrt (div_nonneg (hlam_nn j) (le_of_lt hn_pos))
      have hang : 2 * Real.pi * (j.1 : ℝ) * (x.val : ℝ) / (n : ℝ) -
          2 * Real.pi * (j.1 : ℝ) * (y.val : ℝ) / (n : ℝ) =
          2 * Real.pi * (j.1 : ℝ) * ((x.val : ℝ) - (y.val : ℝ)) / (n : ℝ) := by ring
      rw [← hang, Real.cos_sub]
      calc Real.sqrt (lam j / (n : ℝ)) * Real.cos (2 * Real.pi * (j.1 : ℝ) * (x.val : ℝ) / (n : ℝ)) *
              (Real.sqrt (lam j / (n : ℝ)) * Real.cos (2 * Real.pi * (j.1 : ℝ) * (y.val : ℝ) / (n : ℝ))) +
            Real.sqrt (lam j / (n : ℝ)) * Real.sin (2 * Real.pi * (j.1 : ℝ) * (x.val : ℝ) / (n : ℝ)) *
              (Real.sqrt (lam j / (n : ℝ)) * Real.sin (2 * Real.pi * (j.1 : ℝ) * (y.val : ℝ) / (n : ℝ)))
          = (Real.sqrt (lam j / (n : ℝ)) * Real.sqrt (lam j / (n : ℝ))) *
              (Real.cos (2 * Real.pi * (j.1 : ℝ) * (x.val : ℝ) / (n : ℝ)) *
                Real.cos (2 * Real.pi * (j.1 : ℝ) * (y.val : ℝ) / (n : ℝ)) +
               Real.sin (2 * Real.pi * (j.1 : ℝ) * (x.val : ℝ) / (n : ℝ)) *
                Real.sin (2 * Real.pi * (j.1 : ℝ) * (y.val : ℝ) / (n : ℝ))) := by ring
        _ = (1 / (n : ℝ)) * (lam j *
              (Real.cos (2 * Real.pi * (j.1 : ℝ) * (x.val : ℝ) / (n : ℝ)) *
                Real.cos (2 * Real.pi * (j.1 : ℝ) * (y.val : ℝ) / (n : ℝ)) +
               Real.sin (2 * Real.pi * (j.1 : ℝ) * (x.val : ℝ) / (n : ℝ)) *
                Real.sin (2 * Real.pi * (j.1 : ℝ) * (y.val : ℝ) / (n : ℝ)))) := by rw [hsq]; ring
    -- Evaluate `∑_j cos(2π j d / n)` for `d : ℤ`: equals `n` if `n ∣ d` else `0`
    have hcos_sum : ∀ d : ℤ,
        ∑ j : Fin n, Real.cos (2 * Real.pi * (j.1 : ℝ) * (d : ℝ) / (n : ℝ)) =
          if (n : ℤ) ∣ d then (n : ℝ) else 0 := by
      intro d
      let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (n : ℂ))
      have hre : ∑ j : Fin n, Real.cos (2 * Real.pi * (j.1 : ℝ) * (d : ℝ) / (n : ℝ)) =
          (∑ j : Fin n, ω ^ j.1).re := by
        rw [Complex.re_sum]
        apply Finset.sum_congr rfl; intro j _
        simp only [ω, ← Complex.exp_nat_mul]
        have h1 : (j.1 : ℂ) * (2 * Real.pi * Complex.I * (d : ℂ) / (n : ℂ)) =
            ((2 * Real.pi * (j.1 : ℝ) * (d : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero]
        ring
      rw [hre]
      by_cases hdvd : (n : ℤ) ∣ d
      · simp only [hdvd, ↓reduceIte]
        obtain ⟨q, rfl⟩ := hdvd
        have hω1 : ω = 1 := by
          simp only [ω]
          rw [Complex.exp_eq_one_iff]
          refine ⟨q, ?_⟩
          have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp [hn_c]
        simp [hω1]
      · simp only [hdvd, ↓reduceIte]
        have hω_ne : ω ≠ 1 := by
          intro h1
          rw [Complex.exp_eq_one_iff] at h1
          obtain ⟨q, hq⟩ := h1
          have hc_eq : (((2 * Real.pi * (d : ℝ) / (n : ℝ) : ℝ) : ℂ)) * Complex.I =
              (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
            have hlhs : 2 * Real.pi * Complex.I * (d : ℂ) / (n : ℂ) =
                (((2 * Real.pi * (d : ℝ) / (n : ℝ) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
            have hrhs : (q : ℂ) * (2 * Real.pi * Complex.I) =
                (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [← hlhs, ← hrhs]; exact hq
          have h2' : 2 * Real.pi * (d : ℝ) / (n : ℝ) = (q : ℝ) * (2 * Real.pi) :=
            Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hc_eq)
          have h2 : (d : ℝ) / (n : ℝ) = (q : ℝ) := by
            have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
            apply mul_left_cancel₀ hpi
            rw [← mul_div_assoc]; linarith
          have h3 : (d : ℝ) = (q : ℝ) * (n : ℝ) := (div_eq_iff (ne_of_gt hn_pos)).mp h2
          have h4 : d = (n : ℤ) * q := by exact_mod_cast (by linarith : (d : ℝ) = (n : ℝ) * (q : ℝ))
          exact hdvd ⟨q, h4⟩
        have hω_pow : ω ^ n = 1 := by
          simp only [ω, ← Complex.exp_nat_mul]
          rw [Complex.exp_eq_one_iff]
          refine ⟨d, ?_⟩
          have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp [hn_c]
        rw [Fin.sum_univ_eq_sum_range (fun j => ω ^ j), geom_sum_eq hω_ne n, hω_pow, sub_self,
          zero_div, Complex.zero_re]
    have hF_eval : ∀ x y : ZMod n, ∑ idx : Fin (2 * n), u x idx * u y idx =
        (if x = y then 1 else 0) + (if (cycleGraph n).Adj x y then h else 0) := by
      intro x y
      rw [hdot x y]
      have hprod_cos : ∀ j : Fin n,
          lam j * Real.cos (2 * Real.pi * (j.1 : ℝ) * ((x.val : ℝ) - (y.val : ℝ)) / (n : ℝ)) =
          Real.cos (2 * Real.pi * (j.1 : ℝ) * (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ℝ) / (n : ℝ)) +
          h * Real.cos (2 * Real.pi * (j.1 : ℝ) * (((x.val : ℤ) - (y.val : ℤ) + 1 : ℤ) : ℝ) / (n : ℝ)) +
          h * Real.cos (2 * Real.pi * (j.1 : ℝ) * (((x.val : ℤ) - (y.val : ℤ) - 1 : ℤ) : ℝ) / (n : ℝ)) := by
        intro j
        simp only [lam, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
        have h1 : 2 * Real.cos (2 * Real.pi * (j.1 : ℝ) / (n : ℝ)) *
            Real.cos (2 * Real.pi * (j.1 : ℝ) * ((x.val : ℝ) - (y.val : ℝ)) / (n : ℝ)) =
            Real.cos (2 * Real.pi * (j.1 : ℝ) * ((x.val : ℝ) - (y.val : ℝ) + 1) / (n : ℝ)) +
            Real.cos (2 * Real.pi * (j.1 : ℝ) * ((x.val : ℝ) - (y.val : ℝ) - 1) / (n : ℝ)) := by
          have ha : 2 * Real.pi * (j.1 : ℝ) * ((x.val : ℝ) - (y.val : ℝ) + 1) / (n : ℝ) =
              2 * Real.pi * (j.1 : ℝ) * ((x.val : ℝ) - (y.val : ℝ)) / (n : ℝ) +
              2 * Real.pi * (j.1 : ℝ) / (n : ℝ) := by ring
          have hb : 2 * Real.pi * (j.1 : ℝ) * ((x.val : ℝ) - (y.val : ℝ) - 1) / (n : ℝ) =
              2 * Real.pi * (j.1 : ℝ) * ((x.val : ℝ) - (y.val : ℝ)) / (n : ℝ) -
              2 * Real.pi * (j.1 : ℝ) / (n : ℝ) := by ring
          rw [ha, hb, Real.cos_add, Real.cos_sub]; ring
        linear_combination h * h1
      simp_rw [hprod_cos, Finset.sum_add_distrib, ← Finset.mul_sum, hcos_sum]
      have hdvd0 : (n : ℤ) ∣ ((x.val : ℤ) - (y.val : ℤ)) ↔ x = y := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp [sub_eq_zero]
      have hdvd1 : (n : ℤ) ∣ ((x.val : ℤ) - (y.val : ℤ) + 1) ↔ y - x = 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one, ZMod.natCast_zmod_val]
        constructor <;> intro h0 <;> linear_combination -h0
      have hdvd2 : (n : ℤ) ∣ ((x.val : ℤ) - (y.val : ℤ) - 1) ↔ x - y = 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one, ZMod.natCast_zmod_val]
        constructor <;> intro h0 <;> linear_combination h0
      by_cases hxy : x = y
      · subst hxy
        have h1 : ¬ (x - x = 1) := by
          simp only [sub_self]
          intro h0
          have hval := congrArg ZMod.val h0
          rw [ZMod.val_zero, ZMod.val_one'' (by omega)] at hval
          omega
        simp only [hdvd0, hdvd1, hdvd2, h1, ↓reduceIte, (cycleGraph n).irrefl, mul_zero, add_zero]
        field_simp [ne_of_gt hn_pos]
      · have hnot0 : ¬ ((n : ℤ) ∣ ((x.val : ℤ) - (y.val : ℤ))) := mt hdvd0.mp hxy
        by_cases hadj : (cycleGraph n).Adj x y
        · rcases hadj.2 with hxm | hym
          · have hnot_ym : ¬ (y - x = 1) := by
              intro hym
              have h2 : ((2 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination -(hxm + hym)
              have h3 := congrArg ZMod.val h2
              rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at h3; omega
            simp only [hnot0, hdvd1, hdvd2, hxm, hnot_ym, hxy, hadj, ↓reduceIte, mul_zero,
              zero_add, add_zero]
            field_simp [ne_of_gt hn_pos]
          · have hnot_xm : ¬ (x - y = 1) := by
              intro hxm
              have h2 : ((2 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination -(hxm + hym)
              have h3 := congrArg ZMod.val h2
              rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at h3; omega
            simp only [hnot0, hdvd1, hdvd2, hym, hnot_xm, hxy, hadj, ↓reduceIte, mul_zero,
              zero_add, add_zero]
            field_simp [ne_of_gt hn_pos]
        · have hnot_xm : ¬ (x - y = 1) := fun h0 => hadj ⟨hxy, Or.inl h0⟩
          have hnot_ym : ¬ (y - x = 1) := fun h0 => hadj ⟨hxy, Or.inr h0⟩
          simp only [hnot0, hdvd1, hdvd2, hnot_xm, hnot_ym, hxy, hadj, ↓reduceIte, mul_zero,
            add_zero]
    have hu_rep : IsOrthonormalRep (cycleGraph n) (2 * n) u := by
      refine ⟨fun x => ?_, fun x y hxy hnadj => ?_⟩
      · have h1 := hF_eval x x
        simp only [sq, (cycleGraph n).irrefl, ↓reduceIte, add_zero] at h1 ⊢
        exact h1
      · have h1 := hF_eval x y
        simp only [hxy, hnadj, ↓reduceIte, add_zero] at h1
        exact h1
    have hc_norm : ∑ idx : Fin (2 * n), (c idx) ^ 2 = 1 := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [c]
      · intro idx _ hne
        have hne0 : idx.1 ≠ 0 := fun h => hne (Fin.ext h)
        simp only [c, hne0, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0)]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hcu : ∀ x : ZMod n, ∑ idx : Fin (2 * n), c idx * u x idx = Real.sqrt ((1 + 2 * h) / (n : ℝ)) := by
      intro x
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [c, u, lam]
      · intro idx _ hne
        have hne0 : idx.1 ≠ 0 := fun h => hne (Fin.ext h)
        simp only [c, hne0, ↓reduceIte, zero_mul]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have h12h_pos : 0 < 1 + 2 * h := by
      have := oddCycleH_gt_half hn3; linarith
    apply csInf_le (Known.lovaszTheta_set_bddBelow (cycleGraph n))
    refine ⟨2 * n, u, c, hu_rep, hc_norm, fun x => ?_⟩
    rw [hcu x]
    refine ⟨ne_of_gt (Real.sqrt_pos.mpr (div_pos h12h_pos hn_pos)), ?_⟩
    rw [Real.sq_sqrt (div_nonneg (le_of_lt h12h_pos) (le_of_lt hn_pos)), one_div_div]
    exact le_of_eq (oddCycleTheta_eq_div_h hn3).symm
  · -- Lower bound via rank-3 PSD matrix `X = α w0 w0^T + β (w1 w1^T + w2 w2^T)`
    apply le_csInf (Known.lovaszTheta_set_nonempty (cycleGraph n))
    rintro T ⟨d, u, c, hu, hc, hT⟩
    obtain ⟨k, rfl⟩ := hn_odd
    set c_val := Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ))
    let α : ℝ := c_val / (((2 * k + 1 : ℕ) : ℝ) * (1 + c_val))
    let β : ℝ := 1 / (((2 * k + 1 : ℕ) : ℝ) * (1 + c_val))
    have hα_pos : 0 < α := by positivity
    have hβ_pos : 0 < β := by positivity
    let θ : ZMod (2 * k + 1) → ℝ := fun x => 2 * Real.pi * (k : ℝ) * (x.val : ℝ) / ((2 * k + 1 : ℕ) : ℝ)
    let X : ZMod (2 * k + 1) → ZMod (2 * k + 1) → ℝ :=
      fun x y => α + β * Real.cos (θ x - θ y)
    -- `X` is PSD: for any `f`, `∑_{x,y} X x y * f x * f y = α (∑ f)^2 + β (∑ cos f)^2 + β (∑ sin f)^2 ≥ 0`
    have hX_psd : ∀ f : ZMod (2 * k + 1) → ℝ, 0 ≤ ∑ x, ∑ y, X x y * f x * f y := by
      intro f
      have heq : ∑ x, ∑ y, X x y * f x * f y =
          α * (∑ x, f x) ^ 2 +
          β * (∑ x, Real.cos (θ x) * f x) ^ 2 +
          β * (∑ x, Real.sin (θ x) * f x) ^ 2 := by
        simp only [X, Real.cos_sub, sq, Finset.sum_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro x _
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro y _; ring
      rw [heq]
      positivity
    have hX_diag : ∀ x, X x x = 1 / ((2 * k + 1 : ℕ) : ℝ) := by
      intro x
      simp only [X, sub_self, Real.cos_zero, mul_one, α, β]
      field_simp [ne_of_gt hn_pos, (by linarith : 1 + c_val ≠ 0)]
      ring
    have hX_adj : ∀ x y, (cycleGraph (2 * k + 1)).Adj x y → X x y = 0 := by
      intro x y hadj
      have hstep : ∀ p q : ZMod (2 * k + 1), p - q = 1 → Real.cos (θ p - θ q) = -c_val := by
        intro p q hpq
        have hval : (p.val : ℤ) - (q.val : ℤ) = 1 ∨ (p.val : ℤ) - (q.val : ℤ) = 1 - ((2 * k + 1 : ℕ) : ℤ) := by
          have h1 : ((p.val : ℤ) : ZMod (2 * k + 1)) - ((q.val : ℤ) : ZMod (2 * k + 1)) = 1 := by
            simpa using hpq
          have h2 : (((p.val : ℤ) - (q.val : ℤ) - 1 : ℤ) : ZMod (2 * k + 1)) = 0 := by
            push_cast; rw [sub_eq_zero]; exact h1
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
          obtain ⟨m, hm⟩ := h2
          have hp_lt : (p.val : ℤ) < ((2 * k + 1 : ℕ) : ℤ) := by exact_mod_cast ZMod.val_lt p
          have hq_lt : (q.val : ℤ) < ((2 * k + 1 : ℕ) : ℤ) := by exact_mod_cast ZMod.val_lt q
          have hm_cases : m = 0 ∨ m = -1 := by
            have hge : -1 ≤ m := by nlinarith
            have hle : m ≤ 0 := by nlinarith
            omega
          rcases hm_cases with rfl | rfl
          · left; omega
          · right; omega
        rcases hval with h1 | h2
        · have hdiff : θ p - θ q = Real.pi - Real.pi / ((2 * k + 1 : ℕ) : ℝ) := by
            have hcast : (p.val : ℝ) - (q.val : ℝ) = 1 := by exact_mod_cast h1
            simp only [θ]
            have h2k : (2 * (k : ℝ)) = ((2 * k + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
            calc 2 * Real.pi * (k : ℝ) * (p.val : ℝ) / ((2 * k + 1 : ℕ) : ℝ) -
                  2 * Real.pi * (k : ℝ) * (q.val : ℝ) / ((2 * k + 1 : ℕ) : ℝ)
                = (2 * (k : ℝ)) * Real.pi * ((p.val : ℝ) - (q.val : ℝ)) / ((2 * k + 1 : ℕ) : ℝ) := by ring
              _ = (((2 * k + 1 : ℕ) : ℝ) - 1) * Real.pi * 1 / ((2 * k + 1 : ℕ) : ℝ) := by rw [h2k, hcast]
              _ = Real.pi - Real.pi / ((2 * k + 1 : ℕ) : ℝ) := by field_simp [ne_of_gt hn_pos]
          rw [hdiff, Real.cos_pi_sub]
        · have hdiff : θ p - θ q = Real.pi - Real.pi / ((2 * k + 1 : ℕ) : ℝ) - 2 * Real.pi * (k : ℝ) := by
            have hcast : (p.val : ℝ) - (q.val : ℝ) = 1 - ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast h2
            simp only [θ]
            have h2k : (2 * (k : ℝ)) = ((2 * k + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
            calc 2 * Real.pi * (k : ℝ) * (p.val : ℝ) / ((2 * k + 1 : ℕ) : ℝ) -
                  2 * Real.pi * (k : ℝ) * (q.val : ℝ) / ((2 * k + 1 : ℕ) : ℝ)
                = 2 * Real.pi * (k : ℝ) * ((p.val : ℝ) - (q.val : ℝ)) / ((2 * k + 1 : ℕ) : ℝ) := by ring
              _ = 2 * Real.pi * (k : ℝ) * (1 - ((2 * k + 1 : ℕ) : ℝ)) / ((2 * k + 1 : ℕ) : ℝ) := by rw [hcast]
              _ = (2 * (k : ℝ)) * Real.pi / ((2 * k + 1 : ℕ) : ℝ) - 2 * Real.pi * (k : ℝ) := by
                  field_simp [ne_of_gt hn_pos]
              _ = (((2 * k + 1 : ℕ) : ℝ) - 1) * Real.pi / ((2 * k + 1 : ℕ) : ℝ) - 2 * Real.pi * (k : ℝ) := by rw [h2k]
              _ = Real.pi - Real.pi / ((2 * k + 1 : ℕ) : ℝ) - 2 * Real.pi * (k : ℝ) := by
                  field_simp [ne_of_gt hn_pos]
          rw [hdiff]
          have hper : Real.cos (Real.pi - Real.pi / ((2 * k + 1 : ℕ) : ℝ) - 2 * Real.pi * (k : ℝ)) =
              Real.cos (Real.pi - Real.pi / ((2 * k + 1 : ℕ) : ℝ)) := by
            have heq : Real.pi - Real.pi / ((2 * k + 1 : ℕ) : ℝ) - 2 * Real.pi * (k : ℝ) =
                (Real.pi - Real.pi / ((2 * k + 1 : ℕ) : ℝ)) + (-(k : ℤ) : ℤ) * (2 * Real.pi) := by
              push_cast; ring
            rw [heq, Real.cos_add_int_mul_two_pi]
          rw [hper, Real.cos_pi_sub]
      have hcos_xy : Real.cos (θ x - θ y) = -c_val := by
        rcases hadj.2 with h1 | h2
        · exact hstep x y h1
        · rw [← Real.cos_neg, neg_sub]; exact hstep y x h2
      simp only [X, hcos_xy, α, β]
      field_simp [ne_of_gt hn_pos, (by linarith : 1 + c_val ≠ 0)]
      ring
    -- `∑_x cos(θ x) = 0` and `∑_x sin(θ x) = 0`, so `∑_{x,y} X x y = α * n^2 = t`
    have hsum_X : ∑ x, ∑ y, X x y = t := by
      have hsum_exp : ∑ x : ZMod (2 * k + 1), Complex.exp (θ x * Complex.I) = 0 := by
        let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((2 * k + 1 : ℕ) : ℂ))
        have hterm : ∀ x : ZMod (2 * k + 1), Complex.exp (θ x * Complex.I) = ω ^ x.val := by
          intro x
          simp only [ω, θ, ← Complex.exp_nat_mul]
          congr 1; push_cast; ring
        simp_rw [hterm]
        have heq : ∑ x : ZMod (2 * k + 1), ω ^ x.val = ∑ j ∈ Finset.range (2 * k + 1), ω ^ j := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_bij (fun (x : ZMod (2 * k + 1)) _ => (⟨x.val, ZMod.val_lt x⟩ : Fin (2 * k + 1)))
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => ZMod.val_injective (2 * k + 1) (congrArg Fin.val h))
            (fun j _ => ⟨(j.1 : ZMod (2 * k + 1)), Finset.mem_univ _, Fin.ext (by
              dsimp; rw [ZMod.val_natCast, Nat.mod_eq_of_lt j.2])⟩)
            (fun _ _ => rfl)
        rw [heq]
        have hω_ne : ω ≠ 1 := by
          intro h1
          rw [Complex.exp_eq_one_iff] at h1
          obtain ⟨q, hq⟩ := h1
          have hc_eq : (((2 * Real.pi * (k : ℝ) / ((2 * k + 1 : ℕ) : ℝ) : ℝ) : ℂ)) * Complex.I =
              (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
            have hlhs : 2 * Real.pi * Complex.I * (k : ℂ) / ((2 * k + 1 : ℕ) : ℂ) =
                (((2 * Real.pi * (k : ℝ) / ((2 * k + 1 : ℕ) : ℝ) : ℝ) : ℂ)) * Complex.I := by
              push_cast; ring
            have hrhs : (q : ℂ) * (2 * Real.pi * Complex.I) =
                (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [← hlhs, ← hrhs]; exact hq
          have h2' : 2 * Real.pi * (k : ℝ) / ((2 * k + 1 : ℕ) : ℝ) = (q : ℝ) * (2 * Real.pi) :=
            Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hc_eq)
          have h2 : (k : ℝ) / ((2 * k + 1 : ℕ) : ℝ) = (q : ℝ) := by
            have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
            apply mul_left_cancel₀ hpi
            rw [← mul_div_assoc]; linarith
          have h3 : (k : ℤ) = q * ((2 * k + 1 : ℕ) : ℤ) := by
            have : (k : ℝ) = (q : ℝ) * ((2 * k + 1 : ℕ) : ℝ) := (div_eq_iff (ne_of_gt hn_pos)).mp h2
            exact_mod_cast this
          have hq0 : q = 0 := by
            have hk_lt : (k : ℤ) < ((2 * k + 1 : ℕ) : ℤ) := by omega
            have hge : 0 ≤ q := by nlinarith
            have hle : q ≤ 0 := by nlinarith
            omega
          subst hq0; omega
        have hω_pow : ω ^ (2 * k + 1) = 1 := by
          simp only [ω, ← Complex.exp_nat_mul]
          rw [Complex.exp_eq_one_iff]
          refine ⟨k, ?_⟩
          have hn_c : ((2 * k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp [hn_c]
        rw [geom_sum_eq hω_ne, hω_pow, sub_self, zero_div]
      have hcos0 : ∑ x : ZMod (2 * k + 1), Real.cos (θ x) = 0 := by
        have h := congrArg Complex.re hsum_exp
        simp only [Complex.re_sum, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_zero, sub_zero, add_zero, Complex.zero_re] at h
        simpa using h
      have hsin0 : ∑ x : ZMod (2 * k + 1), Real.sin (θ x) = 0 := by
        have h := congrArg Complex.im hsum_exp
        simp only [Complex.im_sum, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_zero, mul_one, zero_add, Complex.zero_im] at h
        simpa using h
      have h1 : ∑ x, ∑ y, X x y =
          α * ((2 * k + 1 : ℕ) : ℝ) ^ 2 +
          β * (∑ x, Real.cos (θ x)) ^ 2 +
          β * (∑ x, Real.sin (θ x)) ^ 2 := by
        simp only [X, Real.cos_sub, Finset.sum_add_distrib]
        have hα_s : ∑ _x : ZMod (2 * k + 1), ∑ _y : ZMod (2 * k + 1), α =
            α * ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
          simp [ZMod.card, sq]; ring
        have hβ_c : ∑ x : ZMod (2 * k + 1), ∑ y : ZMod (2 * k + 1), β * (Real.cos (θ x) * Real.cos (θ y)) =
            β * (∑ x, Real.cos (θ x)) ^ 2 := by
          calc ∑ x : ZMod (2 * k + 1), ∑ y : ZMod (2 * k + 1), β * (Real.cos (θ x) * Real.cos (θ y))
              = ∑ x : ZMod (2 * k + 1), β * (Real.cos (θ x) * ∑ y : ZMod (2 * k + 1), Real.cos (θ y)) := by
                apply Finset.sum_congr rfl; intro x _
                rw [Finset.mul_sum, Finset.mul_sum]
            _ = β * (∑ x, Real.cos (θ x)) ^ 2 := by
                rw [sq, Finset.sum_mul, Finset.mul_sum]
        have hβ_s : ∑ x : ZMod (2 * k + 1), ∑ y : ZMod (2 * k + 1), β * (Real.sin (θ x) * Real.sin (θ y)) =
            β * (∑ x, Real.sin (θ x)) ^ 2 := by
          calc ∑ x : ZMod (2 * k + 1), ∑ y : ZMod (2 * k + 1), β * (Real.sin (θ x) * Real.sin (θ y))
              = ∑ x : ZMod (2 * k + 1), β * (Real.sin (θ x) * ∑ y : ZMod (2 * k + 1), Real.sin (θ y)) := by
                apply Finset.sum_congr rfl; intro x _
                rw [Finset.mul_sum, Finset.mul_sum]
            _ = β * (∑ x, Real.sin (θ x)) ^ 2 := by
                rw [sq, Finset.sum_mul, Finset.mul_sum]
        have hsplit : ∑ x : ZMod (2 * k + 1), ∑ y : ZMod (2 * k + 1),
            β * (Real.cos (θ x) * Real.cos (θ y) + Real.sin (θ x) * Real.sin (θ y)) =
            ∑ x : ZMod (2 * k + 1), ∑ y : ZMod (2 * k + 1), β * (Real.cos (θ x) * Real.cos (θ y)) +
            ∑ x : ZMod (2 * k + 1), ∑ y : ZMod (2 * k + 1), β * (Real.sin (θ x) * Real.sin (θ y)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
        rw [hα_s, hsplit, hβ_c, hβ_s]; ring
      rw [h1, hcos0, hsin0]
      simp only [sq, zero_mul, mul_zero, add_zero, α, t, oddCycleTheta]
      change c_val / (((2 * k + 1 : ℕ) : ℝ) * (1 + c_val)) * (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ)) =
        ((2 * k + 1 : ℕ) : ℝ) * c_val / (1 + c_val)
      field_simp [ne_of_gt hn_pos, (by linarith : 1 + c_val ≠ 0)]
    -- Pair `X ⪰ 0` with `w_x = u_x / ⟨c, u_x⟩ - c`
    let w : ZMod (2 * k + 1) → Fin d → ℝ := fun x i => u x i / (∑ j : Fin d, c j * u x j) - c i
    have hpair : 0 ≤ ∑ i : Fin d, ∑ x, ∑ y, X x y * w x i * w y i :=
      Finset.sum_nonneg fun i _ => hX_psd (fun x => w x i)
    have hw_dot : ∀ x y, ∑ i : Fin d, w x i * w y i =
        (∑ i : Fin d, u x i * u y i) / ((∑ j : Fin d, c j * u x j) * (∑ j : Fin d, c j * u y j)) - 1 := by
      intro x y
      set cx := ∑ j : Fin d, c j * u x j
      set cy := ∑ j : Fin d, c j * u y j
      have hcx : cx ≠ 0 := (hT x).1
      have hcy : cy ≠ 0 := (hT y).1
      simp only [w]
      have hexp : ∑ i : Fin d, (u x i / cx - c i) * (u y i / cy - c i) =
          (∑ i : Fin d, u x i * u y i) / (cx * cy) -
          (∑ i : Fin d, c i * u x i) / cx -
          (∑ i : Fin d, c i * u y i) / cy +
          ∑ i : Fin d, (c i) ^ 2 := by
        simp_rw [Finset.sum_div, sq, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; field_simp [hcx, hcy]; ring
      rw [hexp, div_self hcx, div_self hcy, hc]; ring
    have hrearr : ∑ i : Fin d, ∑ x, ∑ y, X x y * w x i * w y i =
        ∑ x, ∑ y, X x y * (∑ i : Fin d, w x i * w y i) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [hrearr] at hpair
    simp_rw [hw_dot, mul_sub, mul_one, Finset.sum_sub_distrib] at hpair
    have hupper : ∑ x, ∑ y, X x y *
        ((∑ i : Fin d, u x i * u y i) / ((∑ j : Fin d, c j * u x j) * (∑ j : Fin d, c j * u y j))) ≤ T := by
      have hdiag : ∑ x, ∑ y, X x y *
          ((∑ i : Fin d, u x i * u y i) / ((∑ j : Fin d, c j * u x j) * (∑ j : Fin d, c j * u y j))) =
          ∑ x, (1 / ((2 * k + 1 : ℕ) : ℝ)) * (1 / (∑ j : Fin d, c j * u x j) ^ 2) := by
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_eq_single x]
        · rw [hX_diag x]
          have hu1 : ∑ i : Fin d, u x i * u x i = 1 := by simpa [sq] using hu.1 x
          rw [hu1, sq]
        · intro y _ hyx
          by_cases hadj : (cycleGraph (2 * k + 1)).Adj x y
          · rw [hX_adj x y hadj, zero_mul]
          · rw [hu.2 x y hyx.symm hadj, zero_div, mul_zero]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      rw [hdiag]
      calc ∑ x : ZMod (2 * k + 1), (1 / ((2 * k + 1 : ℕ) : ℝ)) * (1 / (∑ j : Fin d, c j * u x j) ^ 2)
          ≤ ∑ _x : ZMod (2 * k + 1), (1 / ((2 * k + 1 : ℕ) : ℝ)) * T :=
            Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hT x).2 (by positivity))
        _ = T := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
            field_simp [ne_of_gt hn_pos]
    linarith [hsum_X, hupper, hpair]

/-! ## Multi-Dimensional DFT Gram Bound for `C_n^{⊠ k}` and `C_{m_1} ⊠ C_{n_1}` -/

/-- For any odd `n ≥ 5`, `k ≥ 1`, and Hermitian matrices `W : (Fin k → ZMod n) → M_d(ℂ)` with
    `∑_x W_x = m • H` and `Re Tr(H^2) = 1`:
    `m^2 / t(n)^k ≤ ∑_{x ≃ y} h(n)^{dist_H(x,y)} Re Tr(W_x W_y)`. -/
lemma oddCyclePower_gram_bound {n k d : ℕ} [NeZero n] (hn_odd : Odd n) (hn5 : 5 ≤ n)
    (W : (Fin k → ZMod n) → Matrix (Fin d) (Fin d) ℂ)
    (H : Matrix (Fin d) (Fin d) ℂ) (m : ℝ)
    (hW_herm : ∀ x, (W x).IsHermitian)
    (hH_herm : H.IsHermitian)
    (hH2 : (H * H).trace.re = 1)
    (hsum_W : ∑ x : Fin k → ZMod n, W x = (m : ℂ) • H) :
    let h := oddCycleH n
    let t := oddCycleTheta n
    let F : (Fin k → ZMod n) → (Fin k → ZMod n) → ℝ := fun x y =>
      ∏ s : Fin k, (if x s = y s then (1 : ℝ) else if (cycleGraph n).Adj (x s) (y s) then h else 0)
    m ^ 2 / t ^ k ≤ ∑ x : Fin k → ZMod n, ∑ y : Fin k → ZMod n, F x y * (W x * W y).trace.re := by
  haveI : NeZero n := ⟨by omega⟩
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ht_pos : 0 < oddCycleTheta n := oddCycleTheta_pos hn3
  intro h t F
  -- Define `k`-dimensional DFT characters `ζ ξ x = ∏_s exp(2π i ξ_s x_s / n)`
  let ζ : (Fin k → Fin n) → (Fin k → ZMod n) → ℂ := fun ξ x =>
    ∏ s : Fin k, Complex.exp (2 * Real.pi * Complex.I * ((ξ s).1 : ℂ) * ((x s).val : ℂ) / (n : ℂ))
  let lam : (Fin k → Fin n) → ℝ := fun ξ =>
    ∏ s : Fin k, (1 + 2 * h * Real.cos (2 * Real.pi * ((ξ s).1 : ℝ) / (n : ℝ)))
  have hlam_nn : ∀ ξ, 0 ≤ lam ξ := fun ξ =>
    Finset.prod_nonneg fun s _ => oddCycle_fourier_mode_nonneg hn_odd hn3 (ξ s)
  -- 1D weighted character sum: `∑_j (1 + 2h cos(2π j/n)) exp(2π i j (x - y)/n) = n * F_1(x, y)`
  have h1d : ∀ a b : ZMod n,
      ∑ j : Fin n, ((1 + 2 * h * Real.cos (2 * Real.pi * (j.1 : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (a.val : ℂ) / (n : ℂ)) *
         star (Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (b.val : ℂ) / (n : ℂ)))) =
      (n : ℂ) * ((if a = b then (1 : ℝ) else if (cycleGraph n).Adj a b then h else 0 : ℝ) : ℂ) := by
    intro a b
    -- Helper: `∑_j exp(2π i j d / n) = if n ∣ d then n else 0`
    have hexp_sum : ∀ d : ℤ,
        ∑ j : Fin n, Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (d : ℂ) / (n : ℂ)) =
          if (n : ℤ) ∣ d then (n : ℂ) else 0 := by
      intro d
      let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (n : ℂ))
      have hterm : ∀ j : Fin n,
          Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (d : ℂ) / (n : ℂ)) = ω ^ j.1 := by
        intro j; simp only [ω, ← Complex.exp_nat_mul]; congr 1; ring
      simp_rw [hterm]
      by_cases hdvd : (n : ℤ) ∣ d
      · simp only [hdvd, ↓reduceIte]
        obtain ⟨q, rfl⟩ := hdvd
        have hω1 : ω = 1 := by
          simp only [ω]; rw [Complex.exp_eq_one_iff]; refine ⟨q, ?_⟩
          have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp [hn_c]
        simp [hω1]
      · simp only [hdvd, ↓reduceIte]
        have hω_ne : ω ≠ 1 := by
          intro h1; rw [Complex.exp_eq_one_iff] at h1; obtain ⟨q, hq⟩ := h1
          have hc_eq : (((2 * Real.pi * (d : ℝ) / (n : ℝ) : ℝ) : ℂ)) * Complex.I =
              (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
            have hlhs : 2 * Real.pi * Complex.I * (d : ℂ) / (n : ℂ) =
                (((2 * Real.pi * (d : ℝ) / (n : ℝ) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
            have hrhs : (q : ℂ) * (2 * Real.pi * Complex.I) =
                (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [← hlhs, ← hrhs]; exact hq
          have h2' : 2 * Real.pi * (d : ℝ) / (n : ℝ) = (q : ℝ) * (2 * Real.pi) :=
            Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hc_eq)
          have h2 : (d : ℝ) / (n : ℝ) = (q : ℝ) := by
            have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
            apply mul_left_cancel₀ hpi
            rw [← mul_div_assoc]; linarith
          have h3 : d = (n : ℤ) * q := by
            exact_mod_cast (by linarith [(div_eq_iff (ne_of_gt hn_pos)).mp h2] : (d : ℝ) = (n : ℝ) * (q : ℝ))
          exact hdvd ⟨q, h3⟩
        have hω_pow : ω ^ n = 1 := by
          simp only [ω, ← Complex.exp_nat_mul]; rw [Complex.exp_eq_one_iff]; refine ⟨d, ?_⟩
          have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp [hn_c]
        rw [Fin.sum_univ_eq_sum_range (fun j => ω ^ j), geom_sum_eq hω_ne n, hω_pow, sub_self, zero_div]
    have hterm : ∀ j : Fin n,
        ((1 + 2 * h * Real.cos (2 * Real.pi * (j.1 : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (a.val : ℂ) / (n : ℂ)) *
           star (Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (b.val : ℂ) / (n : ℂ)))) =
        Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) / (n : ℂ)) +
        (h : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (((a.val : ℤ) - (b.val : ℤ) + 1 : ℤ) : ℂ) / (n : ℂ)) +
        (h : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (((a.val : ℤ) - (b.val : ℤ) - 1 : ℤ) : ℂ) / (n : ℂ)) := by
      intro j
      have hconj : star (Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (b.val : ℂ) / (n : ℂ))) =
          Complex.exp (-(2 * Real.pi * Complex.I * (j.1 : ℂ) * (b.val : ℂ) / (n : ℂ))) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1; simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast,
          map_ofNat]; ring
      rw [hconj, ← Complex.exp_add]
      have hcos_exp : ((2 * Real.cos (2 * Real.pi * (j.1 : ℝ) / (n : ℝ)) : ℝ) : ℂ) =
          Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) / (n : ℂ)) +
          Complex.exp (-(2 * Real.pi * Complex.I * (j.1 : ℂ) / (n : ℂ))) := by
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
        have h1 : ((2 * Real.pi * (j.1 : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I =
            2 * Real.pi * Complex.I * (j.1 : ℂ) / (n : ℂ) := by push_cast; ring
        have h2 : -((2 * Real.pi * (j.1 : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I =
            -(2 * Real.pi * Complex.I * (j.1 : ℂ) / (n : ℂ)) := by push_cast; ring
        rw [h1, h2]; ring
      have hsplit : ((1 + 2 * h * Real.cos (2 * Real.pi * (j.1 : ℝ) / (n : ℝ)) : ℝ) : ℂ) =
          1 + (h : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) / (n : ℂ)) +
            Complex.exp (-(2 * Real.pi * Complex.I * (j.1 : ℂ) / (n : ℂ)))) := by
        rw [← hcos_exp]; push_cast; ring
      rw [hsplit, add_mul, one_mul, mul_add, add_mul, mul_assoc (h : ℂ), mul_assoc (h : ℂ)]
      rw [← Complex.exp_add, ← Complex.exp_add, ← add_assoc]
      have ha1 : 2 * Real.pi * Complex.I * (j.1 : ℂ) * (a.val : ℂ) / (n : ℂ) +
          -(2 * Real.pi * Complex.I * (j.1 : ℂ) * (b.val : ℂ) / (n : ℂ)) =
          2 * Real.pi * Complex.I * (j.1 : ℂ) * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) / (n : ℂ) := by
        push_cast; ring
      have ha2 : 2 * Real.pi * Complex.I * (j.1 : ℂ) / (n : ℂ) +
          2 * Real.pi * Complex.I * (j.1 : ℂ) * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) / (n : ℂ) =
          2 * Real.pi * Complex.I * (j.1 : ℂ) * (((a.val : ℤ) - (b.val : ℤ) + 1 : ℤ) : ℂ) / (n : ℂ) := by
        push_cast; ring
      have ha3 : -(2 * Real.pi * Complex.I * (j.1 : ℂ) / (n : ℂ)) +
          2 * Real.pi * Complex.I * (j.1 : ℂ) * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) / (n : ℂ) =
          2 * Real.pi * Complex.I * (j.1 : ℂ) * (((a.val : ℤ) - (b.val : ℤ) - 1 : ℤ) : ℂ) / (n : ℂ) := by
        push_cast; ring
      rw [ha1, ha2, ha3]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hexp_sum]
    have hdvd0 : (n : ℤ) ∣ ((a.val : ℤ) - (b.val : ℤ)) ↔ a = b := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [sub_eq_zero]
    have hdvd1 : (n : ℤ) ∣ ((a.val : ℤ) - (b.val : ℤ) + 1) ↔ b - a = 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one, ZMod.natCast_zmod_val]
      constructor <;> intro h0 <;> linear_combination -h0
    have hdvd2 : (n : ℤ) ∣ ((a.val : ℤ) - (b.val : ℤ) - 1) ↔ a - b = 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one, ZMod.natCast_zmod_val]
      constructor <;> intro h0 <;> linear_combination h0
    by_cases hab : a = b
    · subst hab
      have h1 : ¬ (a - a = 1) := by
        simp only [sub_self]; intro h0
        have hval := congrArg ZMod.val h0
        rw [ZMod.val_zero, ZMod.val_one'' (by omega)] at hval; omega
      simp only [hdvd0, hdvd1, hdvd2, h1, ↓reduceIte, mul_zero, add_zero, Complex.ofReal_one, mul_one]
    · have hnot0 : ¬ ((n : ℤ) ∣ ((a.val : ℤ) - (b.val : ℤ))) := mt hdvd0.mp hab
      by_cases hadj : (cycleGraph n).Adj a b
      · rcases hadj.2 with ham | hbm
        · have hnot_bm : ¬ (b - a = 1) := by
            intro hbm
            have h2 : ((2 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination -(ham + hbm)
            have h3 := congrArg ZMod.val h2
            rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at h3; omega
          simp only [hnot0, hdvd1, hdvd2, ham, hnot_bm, hab, hadj, ↓reduceIte, zero_add,
            mul_comm]; ring
        · have hnot_am : ¬ (a - b = 1) := by
            intro ham
            have h2 : ((2 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination -(ham + hbm)
            have h3 := congrArg ZMod.val h2
            rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at h3; omega
          simp only [hnot0, hdvd1, hdvd2, hbm, hnot_am, hab, hadj, ↓reduceIte, zero_add,
            mul_comm]; ring
      · have hnot_am : ¬ (a - b = 1) := fun h0 => hadj ⟨hab, Or.inl h0⟩
        have hnot_bm : ¬ (b - a = 1) := fun h0 => hadj ⟨hab, Or.inr h0⟩
        simp only [hnot0, hdvd1, hdvd2, hnot_am, hnot_bm, hab, hadj, ↓reduceIte, mul_zero, add_zero,
          Complex.ofReal_zero]
  -- `k`-dimensional character sum: `∑_ξ lam(ξ) ζ(ξ,x) star(ζ(ξ,y)) = n^k * F(x, y)`
  have hkd : ∀ x y : Fin k → ZMod n,
      ∑ ξ : Fin k → Fin n, (lam ξ : ℂ) * (ζ ξ x * star (ζ ξ y)) = ((n : ℝ) ^ k * F x y : ℂ) := by
    intro x y
    have hfactor : ∀ ξ : Fin k → Fin n,
        (lam ξ : ℂ) * (ζ ξ x * star (ζ ξ y)) =
        ∏ s : Fin k, (((1 + 2 * h * Real.cos (2 * Real.pi * ((ξ s).1 : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * ((ξ s).1 : ℂ) * ((x s).val : ℂ) / (n : ℂ)) *
           star (Complex.exp (2 * Real.pi * Complex.I * ((ξ s).1 : ℂ) * ((y s).val : ℂ) / (n : ℂ))))) := by
      intro ξ
      simp only [lam, ζ, Complex.ofReal_prod, star_prod, ← Finset.prod_mul_distrib]
    simp_rw [hfactor]
    rw [(Fintype.prod_sum (fun (s : Fin k) (j : Fin n) =>
      (((1 + 2 * h * Real.cos (2 * Real.pi * (j.1 : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * ((x s).val : ℂ) / (n : ℂ)) *
         star (Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * ((y s).val : ℂ) / (n : ℂ))))))).symm]
    simp_rw [h1d]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [F, Complex.ofReal_prod]
    push_cast; rfl
  -- Define matrix Fourier transform `What ξ := ∑_x ζ(ξ, x) • W x`
  let What : (Fin k → Fin n) → Matrix (Fin d) (Fin d) ℂ :=
    fun ξ => ∑ x : Fin k → ZMod n, ζ ξ x • W x
  have hparseval : ∑ ξ : Fin k → Fin n, lam ξ * ((What ξ)ᴴ * What ξ).trace.re =
      (n : ℝ) ^ k * ∑ x : Fin k → ZMod n, ∑ y : Fin k → ZMod n, F x y * (W x * W y).trace.re := by
    have hterm : ∀ ξ : Fin k → Fin n,
        ((What ξ)ᴴ * What ξ).trace =
        ∑ x : Fin k → ZMod n, ∑ y : Fin k → ZMod n, (ζ ξ y * star (ζ ξ x)) * (W x * W y).trace := by
      intro ξ
      simp only [What, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, Matrix.trace_sum]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      rw [(hW_herm x).eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul]
      ring
    have hsum_c : ∑ ξ : Fin k → Fin n, (lam ξ : ℂ) * ((What ξ)ᴴ * What ξ).trace =
        ((n : ℝ) ^ k : ℂ) * ∑ x : Fin k → ZMod n, ∑ y : Fin k → ZMod n,
          (F x y : ℂ) * (W x * W y).trace := by
      simp_rw [hterm, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext x
        rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      have hfactor : ∑ ξ : Fin k → Fin n, (lam ξ : ℂ) * (ζ ξ y * star (ζ ξ x) * (W x * W y).trace) =
          (∑ ξ : Fin k → Fin n, (lam ξ : ℂ) * (ζ ξ y * star (ζ ξ x))) * (W x * W y).trace := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro ξ _; ring
      rw [hfactor, hkd y x]
      have hF_symm : F y x = F x y := by
        simp only [F]
        apply Finset.prod_congr rfl; intro s _
        by_cases heq : y s = x s
        · simp [heq]
        · have heq' : x s ≠ y s := Ne.symm heq
          by_cases hadj : (cycleGraph n).Adj (y s) (x s)
          · simp [heq, heq', hadj, hadj.symm]
          · have hadj' : ¬ (cycleGraph n).Adj (x s) (y s) := fun h0 => hadj h0.symm
            simp [heq, heq', hadj, hadj']
      rw [hF_symm]; push_cast; ring
    have hsum_c' : ∑ ξ : Fin k → Fin n, (lam ξ : ℂ) * ((What ξ)ᴴ * What ξ).trace =
        (((n : ℝ) ^ k : ℝ) : ℂ) * ∑ x : Fin k → ZMod n, ∑ y : Fin k → ZMod n,
          (F x y : ℂ) * (W x * W y).trace := by
      simpa [Complex.ofReal_pow] using hsum_c
    have hre := congrArg Complex.re hsum_c'
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hre
    exact hre
  -- Drop all terms `ξ ≠ 0` (each is `≥ 0`) and keep only `ξ = 0`!
  let ξ0 : Fin k → Fin n := fun _ => ⟨0, by omega⟩
  have hdrop : lam ξ0 * ((What ξ0)ᴴ * What ξ0).trace.re ≤
      ∑ ξ : Fin k → Fin n, lam ξ * ((What ξ)ᴴ * What ξ).trace.re :=
    Finset.single_le_sum (fun ξ _ => mul_nonneg (hlam_nn ξ) (trace_conjTranspose_mul_self_nonneg (What ξ)))
      (Finset.mem_univ ξ0)
  have hlam0 : lam ξ0 = ((n : ℝ) / t) ^ k := by
    simp only [lam, ξ0, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    congr 1
    have ht_eq : t = (n : ℝ) / (1 + 2 * h) := oddCycleTheta_eq_div_h hn3
    rw [ht_eq, div_div_eq_mul_div, mul_div_cancel_left₀ _ (ne_of_gt hn_pos)]
  have hWhat0 : What ξ0 = (m : ℂ) • H := by
    have hζ0 : ∀ x, ζ ξ0 x = 1 := fun x => by simp [ζ, ξ0]
    simp only [What, hζ0, one_smul]
    exact hsum_W
  have htr0 : ((What ξ0)ᴴ * What ξ0).trace.re = m ^ 2 := by
    rw [hWhat0, Matrix.conjTranspose_smul, hH_herm.eq, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def,
      Complex.conj_ofReal]
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hH2, mul_one, sq]
  rw [hparseval, hlam0, htr0, div_pow] at hdrop
  have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn_pos k
  have hcancel : (n : ℝ) ^ k * (m ^ 2 / t ^ k) = (n : ℝ) ^ k / t ^ k * m ^ 2 := by ring
  nlinarith [hdrop, hcancel, hnk_pos]

/-- Translation-symmetrized and `Tr(H^2) = 1`-normalized EA code on `C_n^{⊠ k}`. -/
structure SymNormalizedCode (n k m d : ℕ) [NeZero n] where
  hm : 0 < m
  hd : 0 < d
  S : Fin m → (Fin k → ZMod n) → Matrix (Fin d) (Fin d) ℂ
  H : Matrix (Fin d) (Fin d) ℂ
  pos : ∀ i x, (S i x).PosSemidef
  sum_eq : ∀ i, ∑ x : Fin k → ZMod n, S i x = H
  trace_H2 : (H * H).trace.re = 1
  ortho : ∀ i j x y, i ≠ j → adjOrEq (strongPower (cycleGraph n) k) x y → S i x * S j y = 0
  trans_H_W : ∀ x τ : Fin k → ZMod n,
    (H * ∑ i : Fin m, S i (x + τ)).trace.re = (H * ∑ i : Fin m, S i x).trace.re
  trans_W_W : ∀ x y τ : Fin k → ZMod n,
    ((∑ i : Fin m, S i (x + τ)) * (∑ i : Fin m, S i (y + τ))).trace.re =
    ((∑ i : Fin m, S i x) * (∑ i : Fin m, S i y)).trace.re

/-- Any `EAZeroErrorCode` on `C_n^{⊠ k}` can be symmetrized by direct sum over `τ ∈ (Fin k → ZMod n)`
    and rescaled to `Re Tr(H^2) = 1`. -/
lemma exists_symNormalizedCode {n k m d : ℕ} [NeZero n]
    (code : EAZeroErrorCode (strongPower (cycleGraph n) k) m d) :
    ∃ (D : ℕ), Nonempty (SymNormalizedCode n k m D) := by
  let e : (Fin k → ZMod n) × Fin d ≃ Fin (n ^ k * d) :=
    (Equiv.prodCongr (Fintype.equivFinOfCardEq (by simp [ZMod.card])) (Equiv.refl (Fin d))).trans
      finProdFinEquiv
  -- Block-diagonal matrix with block `τ` equal to `M τ`
  let blk : ((Fin k → ZMod n) → Matrix (Fin d) (Fin d) ℂ) →
      Matrix (Fin (n ^ k * d)) (Fin (n ^ k * d)) ℂ := fun M =>
    Matrix.of fun a b =>
      let p := e.symm a
      let q := e.symm b
      if p.1 = q.1 then M p.1 p.2 q.2 else 0
  have hblk_mul : ∀ M N, blk M * blk N = blk (fun τ => M τ * N τ) := by
    intro M N; ext a b
    simp only [blk, Matrix.mul_apply, Matrix.of_apply]
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    by_cases hpq : (e.symm a).1 = (e.symm b).1
    · simp only [hpq, ↓reduceIte]
      rw [Finset.sum_eq_single (e.symm b).1]
      · simp
      · intro τ _ hτ; apply Finset.sum_eq_zero; intro r _; simp [Ne.symm hτ]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · simp only [hpq, ↓reduceIte]
      apply Finset.sum_eq_zero; intro τ _
      apply Finset.sum_eq_zero; intro r _
      by_cases h1 : (e.symm a).1 = τ
      · subst h1; simp [hpq]
      · simp [h1]
  have hblk_add : ∀ M N, blk M + blk N = blk (fun τ => M τ + N τ) := by
    intro M N; ext a b; simp only [blk, Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp
  have hblk_sum : ∀ {ι : Type} (s : Finset ι) (M : ι → (Fin k → ZMod n) → Matrix (Fin d) (Fin d) ℂ),
      ∑ i ∈ s, blk (M i) = blk (fun τ => ∑ i ∈ s, M i τ) := by
    intro ι s M
    ext a b
    simp only [blk, Matrix.sum_apply, Matrix.of_apply]
    split_ifs <;> simp
  have hblk_trace : ∀ M, (blk M).trace = ∑ τ : Fin k → ZMod n, (M τ).trace := by
    intro M
    simp only [Matrix.trace, Matrix.diag_apply, blk, Matrix.of_apply]
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, ↓reduceIte]
  have hblk_pos : ∀ M, (∀ τ, (M τ).PosSemidef) → (blk M).PosSemidef := by
    intro M hM
    have hherm : (blk M).IsHermitian := by
      ext a b
      simp only [blk, Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases h : (e.symm b).1 = (e.symm a).1
      · rw [if_pos h, if_pos h.symm, h]
        have := congrFun (congrFun (hM (e.symm a).1).isHermitian.eq (e.symm a).2) (e.symm b).2
        simpa [Matrix.conjTranspose_apply] using this
      · have h' : (e.symm a).1 ≠ (e.symm b).1 := Ne.symm h
        simp [h, h']
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hherm, fun v => ?_⟩
    have hquad : star v ⬝ᵥ (blk M).mulVec v =
        ∑ τ : Fin k → ZMod n, star (fun r => v (e (τ, r))) ⬝ᵥ
          (M τ).mulVec (fun r => v (e (τ, r))) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, blk, Matrix.of_apply]
      rw [← e.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply]
      apply Finset.sum_congr rfl; intro τ _
      apply Finset.sum_congr rfl; intro r _
      congr 1
      rw [← e.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply]
      rw [Finset.sum_eq_single τ]
      · simp
      · intro τ' _ hτ'; apply Finset.sum_eq_zero; intro r' _; simp [Ne.symm hτ']
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hquad]
    exact Finset.sum_nonneg fun τ _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hM τ)).2 _
  -- Check `Re Tr(code.H^2) > 0` (since `Tr(code.H) = 1`, `code.H ≠ 0`)
  have hH_pos : code.H.PosSemidef := by
    have i0 : Fin m := ⟨0, code.hm⟩
    rw [← code.sum_eq i0]
    exact posSemidef_sum Finset.univ _ (fun x _ => code.pos i0 x)
  have hH2_pos : 0 < (code.H * code.H).trace.re := by
    have hEqH : code.H * code.H = code.Hᴴ * code.H := by rw [hH_pos.isHermitian.eq]
    have hnn : 0 ≤ (code.H * code.H).trace.re := by
      rw [hEqH]; exact trace_conjTranspose_mul_self_nonneg code.H
    by_contra h0
    have heq0 : (code.H * code.H).trace.re = 0 := le_antisymm (le_of_not_gt h0) hnn
    have hH0 : code.H = 0 := by
      have h1 : code.Hᴴ * code.H = 0 := by
        rw [← hEqH]
        exact posSemidef_eq_zero_of_trace_re_eq_zero
          (by rw [hEqH]; exact Matrix.posSemidef_conjTranspose_mul_self code.H) heq0
      ext a b
      have hsq : ∑ r : Fin d, ∑ s : Fin d, ‖code.H r s‖ ^ 2 = 0 := by
        rw [← trace_conjTranspose_mul_self_re, h1]; simp
      have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => Finset.sum_nonneg fun s _ => sq_nonneg _)).mp
        hsq a (Finset.mem_univ a)
      have hab := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => sq_nonneg _)).mp ha b (Finset.mem_univ b)
      simpa using hab
    have htr := code.trace_H
    rw [hH0, Matrix.trace_zero] at htr
    exact zero_ne_one htr
  let Hblk := blk (fun _ => code.H)
  have hHblk2_pos : 0 < (Hblk * Hblk).trace.re := by
    simp only [Hblk, hblk_mul, hblk_trace, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card, nsmul_eq_mul]
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    have hnk_pos : (0 : ℝ) < (n ^ k : ℕ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos n) k)
    exact mul_pos hnk_pos hH2_pos
  let α : ℝ := (Real.sqrt (Hblk * Hblk).trace.re)⁻¹
  have hα_pos : 0 < α := inv_pos.mpr (Real.sqrt_pos.mpr hHblk2_pos)
  refine ⟨n ^ k * d, ⟨{
    hm := code.hm
    hd := Nat.mul_pos (pow_pos (NeZero.pos n) k) code.hd
    S := fun i x => (α : ℂ) • blk (fun τ => code.S i (x + τ))
    H := (α : ℂ) • Hblk
    pos := fun i x => posSemidef_smul_real (hblk_pos _ (fun τ => code.pos i (x + τ))) (le_of_lt hα_pos)
    sum_eq := fun i => by
      simp only [Hblk]
      rw [← Finset.smul_sum, hblk_sum Finset.univ (fun x τ => code.S i (x + τ))]
      have hfun : (fun τ => ∑ x : Fin k → ZMod n, code.S i (x + τ)) = fun _ => code.H := by
        funext τ
        exact (Equiv.sum_comp (Equiv.addRight τ) (fun x => code.S i x)).trans (code.sum_eq i)
      rw [hfun]
    trace_H2 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
        smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      simp only [α]
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hHblk2_pos), inv_mul_cancel₀ (ne_of_gt hHblk2_pos)]
    ortho := fun i j x y hij hxy => by
      simp only [Matrix.smul_mul, Matrix.mul_smul, hblk_mul]
      have h0 : (fun τ => code.S i (x + τ) * code.S j (y + τ)) = 0 := by
        funext τ
        apply code.ortho i j (x + τ) (y + τ) hij
        rcases hxy with rfl | ⟨hne, hadj⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨fun h => hne (add_right_cancel h), fun s => ?_⟩
          rcases hadj s with heq | hs
          · exact Or.inl (by simp [heq])
          · refine Or.inr ⟨fun h => hs.1 (add_right_cancel h), ?_⟩
            rcases hs.2 with h1 | h2
            · exact Or.inl (by simp; linear_combination h1)
            · exact Or.inr (by simp; linear_combination h2)
      rw [h0]
      have hblk0 : blk (0 : (Fin k → ZMod n) → Matrix (Fin d) (Fin d) ℂ) = 0 := by
        ext a b; simp [blk]
      rw [hblk0, smul_zero, smul_zero]
    trans_H_W := fun x τ0 => by
      simp only [← Finset.smul_sum, hblk_sum, Hblk, Matrix.smul_mul, Matrix.mul_smul, hblk_mul,
        Matrix.trace_smul, smul_eq_mul, hblk_trace]
      have h1 : ∑ τ : Fin k → ZMod n, (code.H * ∑ i : Fin m, code.S i (x + τ0 + τ)).trace =
          ∑ τ : Fin k → ZMod n, (code.H * ∑ i : Fin m, code.S i (x + τ)).trace := by
        have hcomp := Equiv.sum_comp (Equiv.addLeft τ0)
          (fun τ => (code.H * ∑ i : Fin m, code.S i (x + τ)).trace)
        convert hcomp using 2 with τ
        simp [add_assoc]
      rw [h1]
    trans_W_W := fun x y τ0 => by
      simp only [← Finset.smul_sum, hblk_sum, Matrix.smul_mul, Matrix.mul_smul, hblk_mul,
        Matrix.trace_smul, smul_eq_mul, hblk_trace]
      have h1 : ∑ τ : Fin k → ZMod n, ((∑ i : Fin m, code.S i (x + τ0 + τ)) * (∑ i : Fin m, code.S i (y + τ0 + τ))).trace =
          ∑ τ : Fin k → ZMod n, ((∑ i : Fin m, code.S i (x + τ)) * (∑ i : Fin m, code.S i (y + τ))).trace := by
        have hcomp := Equiv.sum_comp (Equiv.addLeft τ0)
          (fun τ => ((∑ i : Fin m, code.S i (x + τ)) * (∑ i : Fin m, code.S i (y + τ))).trace)
        convert hcomp using 2 with τ
        simp [add_assoc]
      rw [h1]
  }⟩⟩

/-- Lemma 2(a): Hamming-distance Lovász slack and halved clique defect for `C_n^{⊠ k}`. -/
theorem lemma_slack_sym {n k m d : ℕ} [NeZero n] (hn_odd : Odd n) (hn5 : 5 ≤ n) (hk : 2 ≤ k)
    (code : SymNormalizedCode n k m d) (hm_le : (m : ℝ) ≤ (oddCycleTheta n) ^ k) :
    let W : (Fin k → ZMod n) → Matrix (Fin d) (Fin d) ℂ := fun x => ∑ i : Fin m, code.S i x
    let K : Finset (Fin k → ZMod n) := Finset.univ.filter (fun x => ∀ s : Fin k, x s = 0 ∨ x s = 1)
    let K0 : Finset (Fin k → ZMod n) :=
      Finset.univ.filter (fun x => (∀ s : Fin k, x s = 0 ∨ x s = 1) ∧ x ⟨k - 1, by omega⟩ = 0)
    let BK := ∑ x ∈ K, W x
    let BK0 := ∑ x ∈ K0, W x
    let dK := ((code.H - BK) * BK).trace.re
    let dK0 := ((code.H - BK0) * BK0).trace.re
    let Sslack := (m : ℝ) * (1 - (m : ℝ) / (oddCycleTheta n) ^ k)
    (code.H * BK).trace.re = (2 : ℝ) ^ k * (m : ℝ) / (n : ℝ) ^ k ∧
    (code.H * BK0).trace.re = (2 : ℝ) ^ (k - 1) * (m : ℝ) / (n : ℝ) ^ k ∧
    max dK dK0 ≤ (2 : ℝ) ^ k / (n : ℝ) ^ k * (Sslack / (2 * (1 - oddCycleH n))) := by
  haveI : NeZero n := ⟨by omega⟩
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn_pos k
  have hh_gt : (1 / 2 : ℝ) < oddCycleH n := oddCycleH_gt_half hn3
  have hh_lt : oddCycleH n < 1 := oddCycleH_lt_one hn5
  have h1mh_pos : 0 < 1 - oddCycleH n := by linarith
  have ht_pos : 0 < oddCycleTheta n := oddCycleTheta_pos hn3
  intro W K K0 BK BK0 dK dK0 Sslack
  have hW_pos : ∀ x, (W x).PosSemidef := fun x =>
    posSemidef_sum Finset.univ _ (fun i _ => code.pos i x)
  have hH_pos : code.H.PosSemidef := by
    have i0 : Fin m := ⟨0, code.hm⟩
    rw [← code.sum_eq i0]
    exact posSemidef_sum Finset.univ _ (fun x _ => code.pos i0 x)
  have hsum_W : ∑ x : Fin k → ZMod n, W x = (m : ℂ) • code.H := by
    simp only [W]; rw [Finset.sum_comm]
    simp only [code.sum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  -- Translation invariance of `Tr(H W_x)` gives `Tr(H W_x) = m / n^k`
  have hHW_const : ∀ x : Fin k → ZMod n, (code.H * W x).trace.re = (m : ℝ) / (n : ℝ) ^ k := by
    intro x
    have hall : ∀ y : Fin k → ZMod n, (code.H * W y).trace.re = (code.H * W x).trace.re := by
      intro y
      have h := code.trans_H_W x (y - x)
      simpa [W] using h
    have hsum : ∑ y : Fin k → ZMod n, (code.H * W y).trace.re = (m : ℝ) := by
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, hsum_W, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        zero_mul, sub_zero, code.trace_H2, mul_one]
    have hcard : ∑ y : Fin k → ZMod n, (code.H * W y).trace.re = (n : ℝ) ^ k * (code.H * W x).trace.re := by
      simp_rw [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        ZMod.card, nsmul_eq_mul]
      push_cast; rfl
    rw [eq_div_iff (ne_of_gt hnk_pos)]
    linarith
  have h01_ne : (0 : ZMod n) ≠ 1 := by
    intro h0
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_zero, ZMod.val_one'' (by omega)] at hval; omega
  have hK_card : K.card = 2 ^ k := by
    have heq : K = Fintype.piFinset (fun _ : Fin k => ({0, 1} : Finset (ZMod n))) := by
      ext x; simp [K, Fintype.mem_piFinset]
    rw [heq, Fintype.card_piFinset]
    simp [Finset.card_pair h01_ne]
  have hK0_card : K0.card = 2 ^ (k - 1) := by
    let lastIdx : Fin k := ⟨k - 1, by omega⟩
    have heq : K0 = Fintype.piFinset (fun s : Fin k => if s = lastIdx then ({0} : Finset (ZMod n)) else {0, 1}) := by
      ext x
      simp only [K0, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro ⟨h1, h2⟩ s
        split_ifs with hs
        · subst hs; simp [lastIdx, h2]
        · simpa using h1 s
      · intro h1
        refine ⟨fun s => ?_, ?_⟩
        · have hs := h1 s; split_ifs at hs with hEq
          · simp at hs; exact Or.inl hs
          · simpa using hs
        · have hs := h1 lastIdx; simp at hs; exact hs
    rw [heq, Fintype.card_piFinset]
    have hprod : ∏ s : Fin k, (if s = lastIdx then ({0} : Finset (ZMod n)) else {0, 1}).card =
        ∏ s ∈ Finset.univ.erase lastIdx, 2 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ lastIdx)]
      simp only [↓reduceIte, Finset.card_singleton, one_mul]
      apply Finset.prod_congr rfl; intro s hs
      have hne : s ≠ lastIdx := (Finset.mem_erase.mp hs).1
      simp [hne, Finset.card_pair h01_ne]
    rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ lastIdx),
      Finset.card_univ, Fintype.card_fin]
  have hHBK : (code.H * BK).trace.re = (2 : ℝ) ^ k * (m : ℝ) / (n : ℝ) ^ k := by
    simp only [BK, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, hHW_const, Finset.sum_const,
      hK_card, nsmul_eq_mul]
    push_cast; ring
  have hHBK0 : (code.H * BK0).trace.re = (2 : ℝ) ^ (k - 1) * (m : ℝ) / (n : ℝ) ^ k := by
    simp only [BK0, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, hHW_const, Finset.sum_const,
      hK0_card, nsmul_eq_mul]
    push_cast; ring
  refine ⟨hHBK, hHBK0, ?_⟩
  -- Apply the DFT Gram bound `oddCyclePower_gram_bound`
  have hgram := oddCyclePower_gram_bound hn_odd hn5 W code.H (m : ℝ)
    (fun x => (hW_pos x).isHermitian) hH_pos.isHermitian code.trace_H2 hsum_W
  -- For `x ≃ y`, `Tr(W_x W_y) = ∑_i Tr(S_{i,x} S_{i,y}) ≥ 0`
  have hWW_adj : ∀ x y : Fin k → ZMod n, adjOrEq (strongPower (cycleGraph n) k) x y →
      (W x * W y).trace.re = ∑ i : Fin m, (code.S i x * code.S i y).trace.re := by
    intro x y hxy
    simp only [W]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_eq_single i]
    · intro j _ hji; rw [code.ortho i j x y hji.symm hxy]; simp
    · intro h0; exact absurd (Finset.mem_univ _) h0
  -- Define `hammingDist x y := #{s | x s ≠ y s}`
  let hdist : (Fin k → ZMod n) → (Fin k → ZMod n) → ℕ :=
    fun x y => (Finset.univ.filter (fun s : Fin k => x s ≠ y s)).card
  -- Define `D_r` and `D_non`
  let pairTr : (Fin k → ZMod n) → (Fin k → ZMod n) → ℝ :=
    fun x y => ∑ i : Fin m, (code.S i x * code.S i y).trace.re
  have hpairTr_nn : ∀ x y, 0 ≤ pairTr x y := fun x y =>
    Finset.sum_nonneg fun i _ => trace_mul_re_nonneg_of_posSemidef (code.pos i x) (code.pos i y)
  let D : ℝ := (m : ℝ) - ∑ x : Fin k → ZMod n, pairTr x x
  let Dr : ℕ → ℝ := fun r =>
    ∑ x : Fin k → ZMod n, ∑ y ∈ Finset.univ.filter (fun y =>
      (strongPower (cycleGraph n) k).Adj x y ∧ hdist x y = r), pairTr x y
  let Dnon : ℝ :=
    ∑ x : Fin k → ZMod n, ∑ y ∈ Finset.univ.filter (fun y =>
      ¬ adjOrEq (strongPower (cycleGraph n) k) x y), pairTr x y
  have hD_decomp : D = Dnon + ∑ r ∈ Finset.Icc 1 k, Dr r := by
    have htotal : ∑ x : Fin k → ZMod n, ∑ y : Fin k → ZMod n, pairTr x y = (m : ℝ) := by
      simp only [pairTr]
      rw [Finset.sum_comm]
      have hswap : ∑ x : Fin k → ZMod n, ∑ y : Fin k → ZMod n, ∑ i : Fin m,
          (code.S i x * code.S i y).trace.re =
          ∑ i : Fin m, ((∑ x : Fin k → ZMod n, code.S i x) * (∑ y : Fin k → ZMod n, code.S i y)).trace.re := by
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
      rw [Finset.sum_comm] at hswap
      rw [hswap]
      simp only [code.sum_eq, code.trace_H2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    have hsplit : ∑ x : Fin k → ZMod n, ∑ y : Fin k → ZMod n, pairTr x y =
        (∑ x, pairTr x x) + Dnon + ∑ r ∈ Finset.Icc 1 k, Dr r := by
      simp only [Dnon, Dr]
      rw [Finset.sum_comm (s := Finset.Icc 1 k)]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _
      -- Partition `y : Fin k → ZMod n` into `y = x`, `¬ adjOrEq x y`, and `Adj x y ∧ hdist x y = r` (`1 ≤ r ≤ k`)
      have hpart : ∀ y : Fin k → ZMod n,
          pairTr x y = (if y = x then pairTr x y else 0) +
            (if ¬ adjOrEq (strongPower (cycleGraph n) k) x y then pairTr x y else 0) +
            ∑ r ∈ Finset.Icc 1 k, if (strongPower (cycleGraph n) k).Adj x y ∧ hdist x y = r then pairTr x y else 0 := by
        intro y
        by_cases hyx : y = x
        · subst hyx
          have h1 : adjOrEq (strongPower (cycleGraph n) k) y y := Or.inl rfl
          have h2 : ¬ (strongPower (cycleGraph n) k).Adj y y := (strongPower (cycleGraph n) k).irrefl
          simp [h1, h2]
        · by_cases hadj : (strongPower (cycleGraph n) k).Adj x y
          · have h1 : adjOrEq (strongPower (cycleGraph n) k) x y := Or.inr hadj
            have hd_pos : 1 ≤ hdist x y := by
              have hne_s : ∃ s : Fin k, x s ≠ y s := by
                by_contra hall; push_neg at hall; exact hyx (funext hall).symm
              obtain ⟨s, hs⟩ := hne_s
              exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
            have hd_le : hdist x y ≤ k := by
              calc hdist x y ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
                _ = k := Fintype.card_fin k
            have hmem : hdist x y ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩
            have hsum_r : ∑ r ∈ Finset.Icc 1 k,
                (if (strongPower (cycleGraph n) k).Adj x y ∧ hdist x y = r then pairTr x y else 0) =
                pairTr x y := by
              rw [Finset.sum_eq_single (hdist x y)]
              · simp [hadj]
              · intro r _ hne; simp [Ne.symm hne]
              · intro h0; exact absurd hmem h0
            simp [hyx, h1, hsum_r]
          · have h1 : ¬ adjOrEq (strongPower (cycleGraph n) k) x y := by
              rintro (rfl | h); exact hyx rfl; exact hadj h
            simp [hyx, hadj, h1]
      conv_lhs => arg 2; ext y; rw [hpart y]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · rw [Finset.sum_eq_single x]
          · simp
          · intro y _ hyx; simp [hyx]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · rw [Finset.sum_filter]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro r _
        rw [Finset.sum_filter]
    linarith
  -- From `hgram`, deduce `Dnon + ∑_{r=1}^k (1 - h^r) Dr ≤ Sslack`
  have hslack_ineq : Dnon + ∑ r ∈ Finset.Icc 1 k, (1 - (oddCycleH n) ^ r) * Dr r ≤ Sslack := by
    have hF_eval : ∀ x y : Fin k → ZMod n,
        (∏ s : Fin k, (if x s = y s then (1 : ℝ) else if (cycleGraph n).Adj (x s) (y s) then oddCycleH n else 0)) *
          (W x * W y).trace.re =
        (if y = x then pairTr x x else 0) +
        ∑ r ∈ Finset.Icc 1 k, if (strongPower (cycleGraph n) k).Adj x y ∧ hdist x y = r then
          (oddCycleH n) ^ r * pairTr x y else 0 := by
      intro x y
      by_cases hyx : y = x
      · subst hyx
        have h1 : ∏ s : Fin k, (if y s = y s then (1 : ℝ) else if (cycleGraph n).Adj (y s) (y s) then oddCycleH n else 0) = 1 := by
          simp
        rw [h1, one_mul, hWW_adj y y (Or.inl rfl)]
        simp [pairTr]
      · by_cases hadj : (strongPower (cycleGraph n) k).Adj x y
        · have hprod : ∏ s : Fin k, (if x s = y s then (1 : ℝ) else if (cycleGraph n).Adj (x s) (y s) then oddCycleH n else 0) =
              (oddCycleH n) ^ (hdist x y) := by
            have hterm : ∀ s : Fin k,
                (if x s = y s then (1 : ℝ) else if (cycleGraph n).Adj (x s) (y s) then oddCycleH n else 0) =
                if x s ≠ y s then oddCycleH n else 1 := by
              intro s
              by_cases hs : x s = y s
              · simp [hs]
              · have hs_adj : (cycleGraph n).Adj (x s) (y s) := (hadj.2 s).resolve_left hs
                simp [hs, hs_adj]
            simp_rw [hterm]
            rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          rw [hprod, hWW_adj x y (Or.inr hadj)]
          have hd_pos : 1 ≤ hdist x y := by
            have hne_s : ∃ s : Fin k, x s ≠ y s := by
              by_contra hall; push_neg at hall; exact hyx (funext hall).symm
            obtain ⟨s, hs⟩ := hne_s
            exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
          have hd_le : hdist x y ≤ k :=
            (Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin k))
          have hmem : hdist x y ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩
          simp only [hyx, ↓reduceIte, zero_add]
          rw [Finset.sum_eq_single (hdist x y)]
          · simp [hadj, pairTr]
          · intro r _ hne; simp [Ne.symm hne]
          · intro h0; exact absurd hmem h0
        · -- Some coordinate `s` has `x s ≠ y s` and `¬ (cycleGraph n).Adj (x s) (y s)`, so the product is 0
          have hex : ∃ s : Fin k, x s ≠ y s ∧ ¬ (cycleGraph n).Adj (x s) (y s) := by
            by_contra hall; push_neg at hall
            exact hadj ⟨Ne.symm hyx, fun s => by
              by_cases hs : x s = y s; exact Or.inl hs; exact Or.inr (hall s hs)⟩
          obtain ⟨s0, hs0_ne, hs0_nadj⟩ := hex
          have hprod0 : ∏ s : Fin k, (if x s = y s then (1 : ℝ) else if (cycleGraph n).Adj (x s) (y s) then oddCycleH n else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ s0) (by simp [hs0_ne, hs0_nadj])
          simp [hprod0, hyx, hadj]
    simp_rw [hF_eval, Finset.sum_add_distrib] at hgram
    have hdiag_s : ∑ x : Fin k → ZMod n, ∑ y : Fin k → ZMod n, (if y = x then pairTr x x else 0) =
        (m : ℝ) - D := by
      simp [D]
    have hrest_s : ∑ x : Fin k → ZMod n, ∑ y : Fin k → ZMod n,
        ∑ r ∈ Finset.Icc 1 k, (if (strongPower (cycleGraph n) k).Adj x y ∧ hdist x y = r then
          (oddCycleH n) ^ r * pairTr x y else 0) =
        ∑ r ∈ Finset.Icc 1 k, (oddCycleH n) ^ r * Dr r := by
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      simp only [Dr, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_filter]
    rw [hdiag_s, hrest_s] at hgram
    have hrew : D - ∑ r ∈ Finset.Icc 1 k, (oddCycleH n) ^ r * Dr r =
        Dnon + ∑ r ∈ Finset.Icc 1 k, (1 - (oddCycleH n) ^ r) * Dr r := by
      rw [hD_decomp, add_sub_assoc, ← Finset.sum_sub_distrib]
      congr 1; apply Finset.sum_congr rfl; intro r _; ring
    have hSslack_eq : (m : ℝ) - (m : ℝ) ^ 2 / (oddCycleTheta n) ^ k = Sslack := by
      simp only [Sslack]; ring
    linarith [hgram, hrew, hSslack_eq]
  -- Now bound `dK` and `dK0` via translation averaging!
  have hDnon_nn : 0 ≤ Dnon := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hpairTr_nn x y
  have hDr_nn : ∀ r, 0 ≤ Dr r := fun r =>
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hpairTr_nn x y
  -- 1. Bound `dK0` (dropping within-clique cross terms):
  -- `dK0 = Tr(H BK0 - BK0^2) ≤ ∑_{x ∈ K0} (Tr(H W_x) - Tr(W_x^2)) = (2^{k-1}/n^k) * D`
  have hdK0_le : dK0 ≤ (2 : ℝ) ^ k / (n : ℝ) ^ k * (Sslack / (2 * (1 - oddCycleH n))) := by
    have hBK0_sq : (BK0 * BK0).trace.re =
        ∑ x ∈ K0, (W x * W x).trace.re +
        ∑ x ∈ K0, ∑ y ∈ K0.erase x, (W x * W y).trace.re := by
      simp only [BK0]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x hx
      exact (Finset.add_sum_erase K0 (fun y => (W x * W y).trace.re) hx).symm
    have hcross_nn : 0 ≤ ∑ x ∈ K0, ∑ y ∈ K0.erase x, (W x * W y).trace.re :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        trace_mul_re_nonneg_of_posSemidef (hW_pos x) (hW_pos y)
    have hdiag_const : ∀ x : Fin k → ZMod n, (code.H * W x - W x * W x).trace.re = D / (n : ℝ) ^ k := by
      intro x
      have hall : ∀ y, (code.H * W y - W y * W y).trace.re = (code.H * W x - W x * W x).trace.re := by
        intro y
        simp only [Matrix.trace_sub, Complex.sub_re]
        have h1 := code.trans_H_W x (y - x)
        have h2 := code.trans_W_W x x (y - x)
        simp only [add_sub_cancel] at h1 h2
        linarith
      have hsum : ∑ y : Fin k → ZMod n, (code.H * W y - W y * W y).trace.re = D := by
        simp only [Matrix.trace_sub, Complex.sub_re, Finset.sum_sub_distrib]
        have hs1 : ∑ y : Fin k → ZMod n, (code.H * W y).trace.re = (m : ℝ) := by
          simp [hHW_const, Fintype.card_fun, Fintype.card_fin, ZMod.card]
          field_simp [ne_of_gt hnk_pos]
        have hs2 : ∑ y : Fin k → ZMod n, (W y * W y).trace.re = ∑ y : Fin k → ZMod n, pairTr y y :=
          Finset.sum_congr rfl (fun y _ => hWW_adj y y (Or.inl rfl))
        rw [hs1, hs2]
      have hcard : ∑ y : Fin k → ZMod n, (code.H * W y - W y * W y).trace.re =
          (n : ℝ) ^ k * (code.H * W x - W x * W x).trace.re := by
        simp_rw [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          ZMod.card, nsmul_eq_mul]
        push_cast; rfl
      rw [eq_div_iff (ne_of_gt hnk_pos)]; linarith
    have hdK0_step : dK0 ≤ (2 : ℝ) ^ (k - 1) / (n : ℝ) ^ k * D := by
      have h1 : dK0 = ∑ x ∈ K0, (code.H * W x - W x * W x).trace.re -
          ∑ x ∈ K0, ∑ y ∈ K0.erase x, (W x * W y).trace.re := by
        simp only [dK0, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, hBK0_sq]
        have h2 : (code.H * BK0).trace.re = ∑ x ∈ K0, (code.H * W x).trace.re := by
          simp [BK0, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
        rw [h2]
        simp only [Matrix.trace_sub, Complex.sub_re, Finset.sum_sub_distrib]
        ring
      have h2 : ∑ x ∈ K0, (code.H * W x - W x * W x).trace.re = (2 : ℝ) ^ (k - 1) / (n : ℝ) ^ k * D := by
        simp_rw [hdiag_const, Finset.sum_const, hK0_card, nsmul_eq_mul]
        push_cast; ring
      linarith
    have hD_le : D ≤ Sslack / (1 - oddCycleH n) := by
      rw [le_div_iff₀ h1mh_pos, hD_decomp]
      have hstep : (1 - oddCycleH n) * (Dnon + ∑ r ∈ Finset.Icc 1 k, Dr r) ≤
          Dnon + ∑ r ∈ Finset.Icc 1 k, (1 - (oddCycleH n) ^ r) * Dr r := by
        rw [mul_add]
        refine add_le_add (by nlinarith [hh_gt, hDnon_nn]) ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr => ?_
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hpow : (oddCycleH n) ^ r ≤ oddCycleH n := by
          calc (oddCycleH n) ^ r = oddCycleH n * (oddCycleH n) ^ (r - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel hr1]
            _ ≤ oddCycleH n * 1 :=
                mul_le_mul_of_nonneg_left (pow_le_one₀ (by linarith) (le_of_lt hh_lt)) (by linarith)
            _ = oddCycleH n := mul_one _
        nlinarith [hDr_nn r]
      linarith [hstep, hslack_ineq]
    have hpow2 : (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k / 2 := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hk1, pow_succ]
      ring
    calc dK0 ≤ (2 : ℝ) ^ (k - 1) / (n : ℝ) ^ k * D := hdK0_step
      _ ≤ (2 : ℝ) ^ (k - 1) / (n : ℝ) ^ k * (Sslack / (1 - oddCycleH n)) :=
          mul_le_mul_of_nonneg_left hD_le (by positivity)
      _ = (2 : ℝ) ^ k / (n : ℝ) ^ k * (Sslack / (2 * (1 - oddCycleH n))) := by
          rw [hpow2]; field_simp [ne_of_gt hnk_pos, ne_of_gt h1mh_pos]
  -- 2. Bound `dK` (retaining within-clique cross terms via translation averaging):
  -- `dK = (2^k / n^k) * (Dnon + ∑_{r=1}^k (1 - 2^{-r}) D_r)`
  have hdK_le : dK ≤ (2 : ℝ) ^ k / (n : ℝ) ^ k * (Sslack / (2 * (1 - oddCycleH n))) := by
    -- By translation invariance, `n^k * dK = ∑_τ d_{K + τ} = 2^k D - ∑_{r=1}^k 2^{k-r} Dr r`
    have htrans_dK : ∀ τ : Fin k → ZMod n,
        (∑ x ∈ K, (code.H * W (x + τ)).trace.re) -
        (∑ x ∈ K, ∑ y ∈ K, (W (x + τ) * W (y + τ)).trace.re) = dK := by
      intro τ
      have h1 : ∑ x ∈ K, (code.H * W (x + τ)).trace.re = (code.H * BK).trace.re := by
        simp only [BK, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
        apply Finset.sum_congr rfl; intro x _; exact code.trans_H_W x τ
      have h2 : ∑ x ∈ K, ∑ y ∈ K, (W (x + τ) * W (y + τ)).trace.re = (BK * BK).trace.re := by
        simp only [BK]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y _; exact code.trans_W_W x y τ
      simp only [dK, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, h1, h2]
    -- Count translates `τ` such that `x ∈ K + τ` and `y ∈ K + τ`:
    -- For 1D `a, b : ZMod n` (`n ≥ 5`):
    -- `#{τ : ZMod n | (a - τ ∈ {0,1}) ∧ (b - τ ∈ {0,1})}` is `2` if `a = b`, `1` if `C_n.Adj a b`, `0` otherwise.
    have hcount1d : ∀ a b : ZMod n,
        (Finset.univ.filter (fun τ : ZMod n =>
          (a - τ = 0 ∨ a - τ = 1) ∧ (b - τ = 0 ∨ b - τ = 1))).card =
        if a = b then 2 else if (cycleGraph n).Adj a b then 1 else 0 := by
      intro a b
      by_cases hab : a = b
      · subst hab
        have heq : Finset.univ.filter (fun τ : ZMod n =>
            (a - τ = 0 ∨ a - τ = 1) ∧ (a - τ = 0 ∨ a - τ = 1)) = {a, a - 1} := by
          ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_self,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (h1 | h2)
            · exact Or.inl (by linear_combination -h1)
            · exact Or.inr (by linear_combination -h2)
          · rintro (rfl | rfl)
            · exact Or.inl (by ring)
            · exact Or.inr (by ring)
        rw [heq, Finset.card_pair (by intro h; exact h01_ne (by linear_combination -h))]
        simp
      · by_cases hadj : (cycleGraph n).Adj a b
        · simp only [hab, hadj, ↓reduceIte]
          rcases hadj.2 with h1 | h2
          · have heq : Finset.univ.filter (fun τ : ZMod n =>
                (a - τ = 0 ∨ a - τ = 1) ∧ (b - τ = 0 ∨ b - τ = 1)) = {b} := by
              ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨(ha0 | ha1), (hb0 | hb1)⟩
                · exact absurd (by linear_combination ha0 - hb0) hab
                · exfalso
                  have h2 : ((2 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination -(h1 - ha0 + hb1)
                  have h3 := congrArg ZMod.val h2
                  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at h3; omega
                · linear_combination -hb0
                · exact absurd (by linear_combination ha1 - hb1) hab
              · rintro rfl; exact ⟨Or.inr h1, Or.inl (by ring)⟩
            rw [heq, Finset.card_singleton]
          · have heq : Finset.univ.filter (fun τ : ZMod n =>
                (a - τ = 0 ∨ a - τ = 1) ∧ (b - τ = 0 ∨ b - τ = 1)) = {a} := by
              ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨(ha0 | ha1), (hb0 | hb1)⟩
                · exact absurd (by linear_combination ha0 - hb0) hab
                · linear_combination -ha0
                · exfalso
                  have h2 : ((2 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination -(h2 + ha1 - hb0)
                  have h3 := congrArg ZMod.val h2
                  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at h3; omega
                · exact absurd (by linear_combination ha1 - hb1) hab
              · rintro rfl; exact ⟨Or.inl (by ring), Or.inr h2⟩
            rw [heq, Finset.card_singleton]
        · simp only [hab, hadj, ↓reduceIte]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro τ _ ⟨ha, hb⟩
          rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
          · exact hab (by linear_combination ha0 - hb0)
          · exact hadj ⟨hab, Or.inr (by linear_combination hb1 - ha0)⟩
          · exact hadj ⟨hab, Or.inl (by linear_combination ha1 - hb0)⟩
          · exact hab (by linear_combination ha1 - hb1)
    -- Product count in `k` dimensions: `#{τ | x - τ ∈ K ∧ y - τ ∈ K}` is `2^{k - hdist x y}` if `x ≃ y`, else `0`
    have hcount_kd : ∀ x y : Fin k → ZMod n,
        (Finset.univ.filter (fun τ : Fin k → ZMod n => x - τ ∈ K ∧ y - τ ∈ K)).card =
        if adjOrEq (strongPower (cycleGraph n) k) x y then 2 ^ (k - hdist x y) else 0 := by
      intro x y
      have heq : Finset.univ.filter (fun τ : Fin k → ZMod n => x - τ ∈ K ∧ y - τ ∈ K) =
          Fintype.piFinset (fun s : Fin k => Finset.univ.filter (fun τs : ZMod n =>
            (x s - τs = 0 ∨ x s - τs = 1) ∧ (y s - τs = 0 ∨ y s - τs = 1))) := by
        ext τ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, K, Fintype.mem_piFinset, Pi.sub_apply]
        exact ⟨fun ⟨h1, h2⟩ s => ⟨h1 s, h2 s⟩, fun h => ⟨fun s => (h s).1, fun s => (h s).2⟩⟩
      rw [heq, Fintype.card_piFinset]
      simp_rw [hcount1d]
      by_cases hxy : adjOrEq (strongPower (cycleGraph n) k) x y
      · simp only [hxy, ↓reduceIte]
        have hterm : ∀ s : Fin k,
            (if x s = y s then 2 else if (cycleGraph n).Adj (x s) (y s) then 1 else 0) =
            if x s = y s then 2 else 1 := by
          intro s
          by_cases hs : x s = y s
          · simp [hs]
          · have hs_adj : (cycleGraph n).Adj (x s) (y s) := by
              rcases hxy with rfl | hadj
              · exact absurd rfl hs
              · exact (hadj.2 s).resolve_left hs
            simp [hs, hs_adj]
        simp_rw [hterm]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        congr 1
        have hsp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
          (p := fun s => x s = y s)
        rw [Finset.card_univ, Fintype.card_fin] at hsp
        have hnot : (Finset.univ.filter (fun s : Fin k => ¬ x s = y s)).card = hdist x y := rfl
        omega
      · simp only [hxy, ↓reduceIte]
        have hex : ∃ s : Fin k, x s ≠ y s ∧ ¬ (cycleGraph n).Adj (x s) (y s) := by
          by_contra hall; push_neg at hall
          apply hxy
          by_cases heq' : x = y
          · exact Or.inl heq'
          · exact Or.inr ⟨heq', fun s => by
              by_cases hs : x s = y s; exact Or.inl hs; exact Or.inr (hall s hs)⟩
        obtain ⟨s0, hs0_ne, hs0_nadj⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ s0) (by simp [hs0_ne, hs0_nadj])
    -- Average `dK` over `τ ∈ (Fin k → ZMod n)`
    have havg : (n : ℝ) ^ k * dK = (2 : ℝ) ^ k * D - ∑ r ∈ Finset.Icc 1 k, (2 : ℝ) ^ (k - r) * Dr r := by
      have h1 : (n : ℝ) ^ k * dK =
          ∑ τ : Fin k → ZMod n,
            ((∑ x ∈ K, (code.H * W (x + τ)).trace.re) -
             (∑ x ∈ K, ∑ y ∈ K, (W (x + τ) * W (y + τ)).trace.re)) := by
        simp_rw [htrans_dK, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          ZMod.card, nsmul_eq_mul]
        push_cast; rfl
      rw [h1, Finset.sum_sub_distrib]
      have hs1 : ∑ τ : Fin k → ZMod n, ∑ x ∈ K, (code.H * W (x + τ)).trace.re = (2 : ℝ) ^ k * (m : ℝ) := by
        simp_rw [hHW_const, Finset.sum_const, hK_card, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, ZMod.card, nsmul_eq_mul]
        push_cast; field_simp [ne_of_gt hnk_pos]
      have hs2 : ∑ τ : Fin k → ZMod n, ∑ x ∈ K, ∑ y ∈ K, (W (x + τ) * W (y + τ)).trace.re =
          (2 : ℝ) ^ k * (∑ x, pairTr x x) + ∑ r ∈ Finset.Icc 1 k, (2 : ℝ) ^ (k - r) * Dr r := by
        -- Reindex `(x, y)` to `(x' = x + τ, y' = y + τ)`
        have hreidx : ∑ τ : Fin k → ZMod n, ∑ x ∈ K, ∑ y ∈ K, (W (x + τ) * W (y + τ)).trace.re =
            ∑ x' : Fin k → ZMod n, ∑ y' : Fin k → ZMod n,
              ((Finset.univ.filter (fun τ : Fin k → ZMod n => x' - τ ∈ K ∧ y' - τ ∈ K)).card : ℝ) *
              (W x' * W y').trace.re := by
          have hstep : ∀ τ : Fin k → ZMod n,
              ∑ x ∈ K, ∑ y ∈ K, (W (x + τ) * W (y + τ)).trace.re =
              ∑ x' : Fin k → ZMod n, ∑ y' : Fin k → ZMod n,
                if x' - τ ∈ K ∧ y' - τ ∈ K then (W x' * W y').trace.re else 0 := by
            intro τ
            rw [← Equiv.sum_comp (Equiv.addRight τ) (fun x' => ∑ y' : Fin k → ZMod n,
              if x' - τ ∈ K ∧ y' - τ ∈ K then (W x' * W y').trace.re else 0)]
            simp only [Equiv.coe_addRight, add_sub_cancel_right]
            have hinner : ∀ x : Fin k → ZMod n,
                (∑ y' : Fin k → ZMod n, if x ∈ K ∧ y' - τ ∈ K then (W (x + τ) * W y').trace.re else 0) =
                if x ∈ K then ∑ y ∈ K, (W (x + τ) * W (y + τ)).trace.re else 0 := by
              intro x
              by_cases hx : x ∈ K
              · simp only [hx, true_and, ↓reduceIte]
                rw [← Equiv.sum_comp (Equiv.addRight τ) (fun y' =>
                  if y' - τ ∈ K then (W (x + τ) * W y').trace.re else 0)]
                simp [Finset.sum_filter]
              · simp [hx]
            simp_rw [hinner]
            rw [← Finset.sum_filter]
            have hfilt : Finset.univ.filter (fun x : Fin k → ZMod n => x ∈ K) = K := by ext x; simp
            rw [hfilt]
          simp_rw [hstep]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext x'; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x' _
          apply Finset.sum_congr rfl; intro y' _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hreidx]
        simp_rw [hcount_kd]
        -- Split into `y' = x'` and `Adj x' y'` with `hdist = r`
        have hterm_split : ∀ x' y' : Fin k → ZMod n,
            ((if adjOrEq (strongPower (cycleGraph n) k) x' y' then 2 ^ (k - hdist x' y') else 0 : ℕ) : ℝ) *
              (W x' * W y').trace.re =
            (if y' = x' then (2 : ℝ) ^ k * pairTr x' x' else 0) +
            ∑ r ∈ Finset.Icc 1 k, if (strongPower (cycleGraph n) k).Adj x' y' ∧ hdist x' y' = r then
              (2 : ℝ) ^ (k - r) * pairTr x' y' else 0 := by
          intro x' y'
          by_cases hyx : y' = x'
          · subst hyx
            have hd0 : hdist y' y' = 0 := by simp [hdist]
            rw [hWW_adj y' y' (Or.inl rfl)]
            simp [adjOrEq, hd0, pairTr]
          · by_cases hadj : (strongPower (cycleGraph n) k).Adj x' y'
            · have h1 : adjOrEq (strongPower (cycleGraph n) k) x' y' := Or.inr hadj
              have hd_pos : 1 ≤ hdist x' y' := by
                have hne_s : ∃ s : Fin k, x' s ≠ y' s := by
                  by_contra hall; push_neg at hall; exact hyx (funext hall).symm
                obtain ⟨s, hs⟩ := hne_s
                exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
              have hd_le : hdist x' y' ≤ k :=
                (Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin k))
              have hmem : hdist x' y' ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩
              rw [hWW_adj x' y' h1]
              simp only [h1, hyx, ↓reduceIte, zero_add, Nat.cast_pow, Nat.cast_ofNat]
              rw [Finset.sum_eq_single (hdist x' y')]
              · simp [hadj, pairTr]
              · intro r _ hne; simp [Ne.symm hne]
              · intro h0; exact absurd hmem h0
            · have h1 : ¬ adjOrEq (strongPower (cycleGraph n) k) x' y' := by
                rintro (rfl | h); exact hyx rfl; exact hadj h
              simp [h1, hyx, hadj]
        simp_rw [hterm_split, Finset.sum_add_distrib]
        congr 1
        · simp [Finset.mul_sum]
        · rw [Finset.sum_comm]
          conv_lhs => arg 2; ext y'; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro r _
          simp only [Dr, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x' _
          rw [Finset.sum_filter]
      rw [hs1, hs2]
      simp only [D]; ring
    -- Compare term-by-term with `hslack_ineq`: `(1 - 2^{-r}) / (1 - h^r) ≤ 1 / (2 (1 - h))`
    have hcoeff : ∀ r ∈ Finset.Icc 1 k,
        (2 : ℝ) ^ k - (2 : ℝ) ^ (k - r) ≤ (2 : ℝ) ^ k * ((1 - (oddCycleH n) ^ r) / (2 * (1 - oddCycleH n))) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2
      have hgeom : (1 - (oddCycleH n) ^ r) / (1 - oddCycleH n) = ∑ j ∈ Finset.range r, (oddCycleH n) ^ j := by
        rw [geom_sum_eq (ne_of_lt hh_lt)]
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
      have hgeom2 : 2 * (1 - (1 / 2 : ℝ) ^ r) = ∑ j ∈ Finset.range r, (1 / 2 : ℝ) ^ j := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        ring
      have hsum_ge : ∑ j ∈ Finset.range r, (1 / 2 : ℝ) ^ j ≤ ∑ j ∈ Finset.range r, (oddCycleH n) ^ j :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (by positivity) (le_of_lt hh_gt) j
      have hineq : 1 - (1 / 2 : ℝ) ^ r ≤ (1 - (oddCycleH n) ^ r) / (2 * (1 - oddCycleH n)) := by
        have h1 : 2 * (1 - (1 / 2 : ℝ) ^ r) ≤ (1 - (oddCycleH n) ^ r) / (1 - oddCycleH n) := by
          linarith [hgeom, hgeom2, hsum_ge]
        have h2 : (1 - (oddCycleH n) ^ r) / (2 * (1 - oddCycleH n)) =
            ((1 - (oddCycleH n) ^ r) / (1 - oddCycleH n)) / 2 := by
          field_simp [ne_of_gt h1mh_pos]
        linarith
      have hpow_sub : (2 : ℝ) ^ (k - r) = (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ r := by
        rw [one_div, inv_pow, ← div_eq_mul_inv, eq_div_iff (by positivity : (2 : ℝ) ^ r ≠ 0),
          ← pow_add, Nat.sub_add_cancel hrk]
      rw [hpow_sub]
      nlinarith [hineq, pow_pos (by norm_num : (0 : ℝ) < 2) k]
    have hDnon_coeff : (2 : ℝ) ^ k * Dnon ≤ (2 : ℝ) ^ k * (Dnon / (2 * (1 - oddCycleH n))) := by
      have h1 : 1 ≤ 1 / (2 * (1 - oddCycleH n)) := by
        rw [le_div_iff₀ (by positivity)]; linarith [hh_gt]
      have h2 : Dnon ≤ Dnon / (2 * (1 - oddCycleH n)) := by
        calc Dnon = 1 * Dnon := (one_mul _).symm
          _ ≤ (1 / (2 * (1 - oddCycleH n))) * Dnon := mul_le_mul_of_nonneg_right h1 hDnon_nn
          _ = Dnon / (2 * (1 - oddCycleH n)) := by ring
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have hbound_nk : (n : ℝ) ^ k * dK ≤ (2 : ℝ) ^ k * (Sslack / (2 * (1 - oddCycleH n))) := by
      rw [havg, hD_decomp, mul_add, add_sub_assoc]
      have hsub_r : (2 : ℝ) ^ k * ∑ r ∈ Finset.Icc 1 k, Dr r - ∑ r ∈ Finset.Icc 1 k, (2 : ℝ) ^ (k - r) * Dr r =
          ∑ r ∈ Finset.Icc 1 k, ((2 : ℝ) ^ k * Dr r - (2 : ℝ) ^ (k - r) * Dr r) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [hsub_r]
      calc (2 : ℝ) ^ k * Dnon + ∑ r ∈ Finset.Icc 1 k, ((2 : ℝ) ^ k * Dr r - (2 : ℝ) ^ (k - r) * Dr r)
          ≤ (2 : ℝ) ^ k * (Dnon / (2 * (1 - oddCycleH n))) +
            ∑ r ∈ Finset.Icc 1 k, (2 : ℝ) ^ k * ((1 - (oddCycleH n) ^ r) / (2 * (1 - oddCycleH n))) * Dr r := by
            refine add_le_add hDnon_coeff (Finset.sum_le_sum fun r hr => ?_)
            have h1 : (2 : ℝ) ^ k * Dr r - (2 : ℝ) ^ (k - r) * Dr r = ((2 : ℝ) ^ k - (2 : ℝ) ^ (k - r)) * Dr r := by ring
            rw [h1]
            exact mul_le_mul_of_nonneg_right (hcoeff r hr) (hDr_nn r)
        _ = (2 : ℝ) ^ k / (2 * (1 - oddCycleH n)) *
              (Dnon + ∑ r ∈ Finset.Icc 1 k, (1 - (oddCycleH n) ^ r) * Dr r) := by
            rw [mul_add]
            congr 1
            · ring
            · rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro r _; ring
        _ ≤ (2 : ℝ) ^ k / (2 * (1 - oddCycleH n)) * Sslack :=
            mul_le_mul_of_nonneg_left hslack_ineq (by positivity)
        _ = (2 : ℝ) ^ k * (Sslack / (2 * (1 - oddCycleH n))) := by ring
    calc dK = ((n : ℝ) ^ k * dK) / (n : ℝ) ^ k := by field_simp [ne_of_gt hnk_pos]
      _ ≤ ((2 : ℝ) ^ k * (Sslack / (2 * (1 - oddCycleH n)))) / (n : ℝ) ^ k :=
          div_le_div_of_nonneg_right hbound_nk (le_of_lt hnk_pos)
      _ = (2 : ℝ) ^ k / (n : ℝ) ^ k * (Sslack / (2 * (1 - oddCycleH n))) := by ring
  exact max_le hdK_le hdK0_le

end InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCycles

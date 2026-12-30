import InfoTheory.PaperProofs.StabilizerRoofSupport.StabilizerOps
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lemma 1: Weighted Bilinear Pauli Estimate for the Flagged Mixture

Formalizes Section IV of the manuscript:
- single-qubit states `|+⟩` and `|T⟩`, exact Pauli expectations and transition moduli;
- the flagged orthogonal block states
  `u = |0⟩|0⟩^{⊗ m}|0⟩^{⊗ r}`, `v = |1⟩|T⟩^{⊗ m}|+⟩^{⊗ r}`
  and mixed state `ρ_r = (1 - q) u u† + q v v†`;
- the word basis `|b⟩` on `j` blocks (`N = (1 + m + r) * j` qubits), weighted norm
  `W(z) = ∑_b s^{|b|} |z_b|^2`, and error parameter `η(α, m, r)`;
- **Lemma 1** (`lem:weighted`): when `η < 1`, uniformly over `j ≥ 1` and all vectors `z, w`
  in the word span,
    `2^{-N} ∑_P |⟨z|P|w⟩|^{2α} ≤ [W(z) W(w)]^α`,
  strict for `z = w ≠ 0` unless `z` is supported on a single word;
- both parameter regimes where `η < 1`: sufficiently large `r` at fixed `m ≥ 1`, and
  sufficiently large `m` uniformly in `r ≥ 0`.
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

namespace InfoTheory.PaperProofs.StabilizerRoof

/-! ### Small algebraic helpers -/

lemma qInner_vecTensor {n₁ n₂ : ℕ} (u₁ v₁ : QubitVec n₁) (u₂ v₂ : QubitVec n₂) :
    qInner (vecTensor u₁ u₂) (vecTensor v₁ v₂) = qInner u₁ v₁ * qInner u₂ v₂ := by
  unfold qInner vecTensor
  rw [Fintype.sum_equiv (splitEquiv n₁ n₂ Bool) _
    (fun p : QubitIdx n₁ × QubitIdx n₂ =>
      star (u₁ p.1 * u₂ p.2) * (v₁ p.1 * v₂ p.2))
    (fun x => by rfl)]
  rw [Fintype.sum_prod_type]
  dsimp only
  simp only [star_mul', mul_mul_mul_comm, ← Finset.mul_sum, ← Finset.sum_mul]

lemma qInner_smul_left {n : ℕ} (c : ℂ) (u v : QubitVec n) :
    qInner (c • u) v = star c * qInner u v := by
  simp [qInner, star_mul', mul_assoc, Finset.mul_sum]

lemma qInner_smul_right {n : ℕ} (c : ℂ) (u v : QubitVec n) :
    qInner u (c • v) = c * qInner u v := by
  simp only [qInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

lemma qInner_sum_left {n : ℕ} {ι : Type*} (s : Finset ι) (u : ι → QubitVec n) (v : QubitVec n) :
    qInner (∑ i ∈ s, u i) v = ∑ i ∈ s, qInner (u i) v := by
  simp only [qInner, Finset.sum_apply, star_sum, Finset.sum_mul]
  exact Finset.sum_comm

lemma qInner_sum_right {n : ℕ} {ι : Type*} (s : Finset ι) (u : QubitVec n) (v : ι → QubitVec n) :
    qInner u (∑ i ∈ s, v i) = ∑ i ∈ s, qInner u (v i) := by
  simp only [qInner, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

lemma vecTensor_smul_left {n₁ n₂ : ℕ} (c : ℂ) (u₁ : QubitVec n₁) (u₂ : QubitVec n₂) :
    vecTensor (c • u₁) u₂ = c • vecTensor u₁ u₂ := by
  ext x; simp [vecTensor, mul_assoc]

lemma pauliBilinear_add_left {n : ℕ} (P : PauliString n) (u₁ u₂ v : QubitVec n) :
    pauliBilinear P (u₁ + u₂) v = pauliBilinear P u₁ v + pauliBilinear P u₂ v := by
  simp only [pauliBilinear, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

lemma pauliBilinear_add_right {n : ℕ} (P : PauliString n) (u v₁ v₂ : QubitVec n) :
    pauliBilinear P u (v₁ + v₂) = pauliBilinear P u v₁ + pauliBilinear P u v₂ := by
  simp only [pauliBilinear, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma pauliBilinear_smul_left {n : ℕ} (P : PauliString n) (c : ℂ) (u v : QubitVec n) :
    pauliBilinear P (c • u) v = star c * pauliBilinear P u v := by
  simp only [pauliBilinear, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum, mul_assoc]

lemma pauliBilinear_smul_right {n : ℕ} (P : PauliString n) (c : ℂ) (u v : QubitVec n) :
    pauliBilinear P u (c • v) = c * pauliBilinear P u v := by
  simp only [pauliBilinear, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma pauliBilinear_zero_left {n : ℕ} (P : PauliString n) (v : QubitVec n) :
    pauliBilinear P 0 v = 0 := by
  simp [pauliBilinear]

lemma pauliBilinear_zero_right {n : ℕ} (P : PauliString n) (u : QubitVec n) :
    pauliBilinear P u 0 = 0 := by
  simp [pauliBilinear]

lemma pauliBilinear_vecTensor_joinIdx {n₁ n₂ : ℕ} (P₁ : PauliString n₁) (P₂ : PauliString n₂)
    (u₁ v₁ : QubitVec n₁) (u₂ v₂ : QubitVec n₂) :
    pauliBilinear (joinIdx P₁ P₂) (vecTensor u₁ u₂) (vecTensor v₁ v₂) =
      pauliBilinear P₁ u₁ v₁ * pauliBilinear P₂ u₂ v₂ := by
  rw [pauliBilinear_vecTensor]
  have h1 : (splitIdx (joinIdx P₁ P₂)).1 = P₁ := by
    have := (splitEquiv n₁ n₂ Pauli1).apply_symm_apply (P₁, P₂)
    exact congrArg Prod.fst this
  have h2 : (splitIdx (joinIdx P₁ P₂)).2 = P₂ := by
    have := (splitEquiv n₁ n₂ Pauli1).apply_symm_apply (P₁, P₂)
    exact congrArg Prod.snd this
  rw [h1, h2]

lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (p : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) : ∀ n : ℕ, (Real.sqrt x) ^ n = Real.sqrt (x ^ n)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, pow_succ, sqrt_pow_eq hx n, ← Real.sqrt_mul (pow_nonneg hx n)]

lemma le_of_rpow_le_aux {p x y : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ p ≤ y ^ p) : x ≤ y := by
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hx p) h (by positivity : 0 ≤ 1 / p)
  rwa [← Real.rpow_mul hx, ← Real.rpow_mul hy, mul_one_div_cancel hp.ne',
    Real.rpow_one, Real.rpow_one] at h1

/-! ### Single-qubit states `|+⟩` and `|T⟩` -/

/-- The single-qubit state `|+⟩ = (|0⟩ + |1⟩) / √2`. -/
noncomputable def ketPlus : QubitVec 1 :=
  fun _ => (1 / Real.sqrt 2 : ℂ)

/-- The single-qubit magic state `|T⟩ = (|0⟩ + e^{iπ/4}|1⟩) / √2`. -/
noncomputable def ketT : QubitVec 1 :=
  fun x => if x 0 then ⟨1 / 2, 1 / 2⟩ else (1 / Real.sqrt 2 : ℂ)

lemma ketPlus_normSq : qNormSq ketPlus = 1 := by
  have hsq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hsum : ∑ x : QubitIdx 1, Complex.normSq (ketPlus x) =
      2 * Complex.normSq ((1 / Real.sqrt 2 : ℂ)) := by
    simp only [ketPlus, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    norm_num
  rw [qNormSq, hsum]
  have h1 : Complex.normSq ((1 / Real.sqrt 2 : ℂ)) = (1 / Real.sqrt 2) ^ 2 := by
    rw [show (1 / Real.sqrt 2 : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.normSq_ofReal, sq]
  rw [h1, hsq]; norm_num

lemma ketT_normSq : qNormSq ketT = 1 := by
  have hsq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hsum : ∑ x : QubitIdx 1, Complex.normSq (ketT x) =
      Complex.normSq (ketT (fun _ => false)) + Complex.normSq (ketT (fun _ => true)) := by
    let e : QubitIdx 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
    rw [Fintype.sum_equiv e _ (fun b => Complex.normSq (ketT (fun _ => b))) (fun x => by
      have hx : (fun _ : Fin 1 => e x) = x := by funext i; fin_cases i; rfl
      rw [hx])]
    simp [add_comm]
  rw [qNormSq, hsum]
  simp only [ketT, Bool.false_eq_true, ↓reduceIte]
  have h1 : Complex.normSq ((1 / Real.sqrt 2 : ℂ)) = 1 / 2 := by
    rw [show (1 / Real.sqrt 2 : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.normSq_ofReal, ← sq, hsq]
  have h2 : Complex.normSq (⟨1 / 2, 1 / 2⟩ : ℂ) = 1 / 2 := by
    simp [Complex.normSq_apply]; norm_num
  rw [h1, h2]; norm_num

lemma pauliBilinear_one (P : Pauli1) (u v : QubitVec 1) :
    pauliBilinear (fun _ => P) u v =
      star (u (fun _ => false)) * (pauli1Mat P false false * v (fun _ => false) +
        pauli1Mat P false true * v (fun _ => true)) +
      star (u (fun _ => true)) * (pauli1Mat P true false * v (fun _ => false) +
        pauli1Mat P true true * v (fun _ => true)) := by
  unfold pauliBilinear
  let e : QubitIdx 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
  have hinner : ∀ x : QubitIdx 1,
      (∑ y : QubitIdx 1, star (u x) * pauliMat (fun _ : Fin 1 => P) x y * v y) =
      star (u x) * (pauli1Mat P (e x) false * v (fun _ => false) +
        pauli1Mat P (e x) true * v (fun _ => true)) := by
    intro x
    have hx : (fun _ : Fin 1 => e x) = x := by funext i; fin_cases i; rfl
    rw [Fintype.sum_equiv e _ (fun b => star (u x) * pauli1Mat P (e x) b * v (fun _ => b))
      (fun y => by
        have hy : (fun _ : Fin 1 => e y) = y := by funext i; fin_cases i; rfl
        simp only [pauliMat, Matrix.of_apply, Fin.prod_univ_one]
        rw [hy]; rfl)]
    simp [Fintype.sum_bool, add_comm]; ring
  simp_rw [hinner]
  rw [Fintype.sum_equiv e _ (fun a => star (u (fun _ => a)) *
      (pauli1Mat P a false * v (fun _ => false) + pauli1Mat P a true * v (fun _ => true)))
    (fun x => by
      have hx : (fun _ : Fin 1 => e x) = x := by funext i; fin_cases i; rfl
      rw [hx])]
  simp [Fintype.sum_bool, add_comm]

lemma pauliBilinear_ket0_ket0 (P : Pauli1) :
    pauliBilinear (fun _ => P) ket0 ket0 = match P with
      | .I => 1 | .X => 0 | .Y => 0 | .Z => 1 := by
  rw [pauliBilinear_one]
  cases P <;> simp [ket0, pauli1Mat]

lemma pauliBilinear_ketPlus_ketPlus (P : Pauli1) :
    pauliBilinear (fun _ => P) ketPlus ketPlus = match P with
      | .I => 1 | .X => 1 | .Y => 0 | .Z => 0 := by
  rw [pauliBilinear_one]
  cases P <;> simp [ketPlus, pauli1Mat] <;> ring_nf <;>
    simp [show (Real.sqrt 2 : ℂ) ^ 2 = 2 by norm_cast; exact Real.sq_sqrt (by norm_num)] <;>
    ring

lemma pauliBilinear_ketT_ketT (P : Pauli1) :
    pauliBilinear (fun _ => P) ketT ketT = match P with
      | .I => 1 | .X => (1 / Real.sqrt 2 : ℂ) | .Y => (1 / Real.sqrt 2 : ℂ) | .Z => 0 := by
  rw [pauliBilinear_one]
  have hstar_r : star ((1 / Real.sqrt 2 : ℂ)) = (1 / Real.sqrt 2 : ℂ) := by
    rw [show (1 / Real.sqrt 2 : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.star_def, Complex.conj_ofReal]
  have h1' : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := by
    rw [← mul_inv, show (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 by
      norm_cast; exact Real.mul_self_sqrt (by norm_num), one_div]
  have hstar_c : star (⟨1 / 2, 1 / 2⟩ : ℂ) = ⟨1 / 2, -(1 / 2)⟩ := by
    rw [Complex.star_def]; apply Complex.ext <;> simp
  have hcc : (⟨1 / 2, -(1 / 2)⟩ : ℂ) * ⟨1 / 2, 1 / 2⟩ = (1 / 2 : ℂ) := by
    apply Complex.ext <;> simp <;> norm_num
  have hsum_c : (⟨1 / 2, 1 / 2⟩ : ℂ) + ⟨1 / 2, -(1 / 2)⟩ = 1 := by
    apply Complex.ext <;> simp <;> norm_num
  have hdiff_c : (-Complex.I) * (⟨1 / 2, 1 / 2⟩ : ℂ) + (⟨1 / 2, -(1 / 2)⟩ : ℂ) * Complex.I = 1 := by
    apply Complex.ext <;> simp <;> norm_num
  cases P
  · simp only [ketT, Bool.false_eq_true, ↓reduceIte, pauli1Mat, Matrix.of_apply,
      reduceCtorEq, one_mul, zero_mul, add_zero, zero_add, hstar_r, hstar_c, hcc]
    have h1 : (1 / Real.sqrt 2 : ℂ) * (1 / Real.sqrt 2 : ℂ) = 1 / 2 := by
      simpa [one_div] using h1'
    rw [h1]; norm_num
  · simp only [ketT, Bool.false_eq_true, ↓reduceIte, pauli1Mat, Matrix.of_apply,
      ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true, one_mul, zero_mul,
      add_zero, zero_add, hstar_r, hstar_c]
    calc (1 / Real.sqrt 2 : ℂ) * ⟨1 / 2, 1 / 2⟩ + ⟨1 / 2, -(1 / 2)⟩ * (1 / Real.sqrt 2 : ℂ)
        = (1 / Real.sqrt 2 : ℂ) * (⟨1 / 2, 1 / 2⟩ + ⟨1 / 2, -(1 / 2)⟩) := by ring
      _ = (1 / Real.sqrt 2 : ℂ) * 1 := by rw [hsum_c]
      _ = (1 / Real.sqrt 2 : ℂ) := mul_one _
  · simp only [ketT, Bool.false_eq_true, ↓reduceIte, pauli1Mat, Matrix.of_apply,
      Bool.false_eq_true, zero_mul, add_zero, zero_add, hstar_r, hstar_c]
    calc (1 / Real.sqrt 2 : ℂ) * (-Complex.I * ⟨1 / 2, 1 / 2⟩) +
          ⟨1 / 2, -(1 / 2)⟩ * (Complex.I * (1 / Real.sqrt 2 : ℂ))
        = (1 / Real.sqrt 2 : ℂ) * (-Complex.I * ⟨1 / 2, 1 / 2⟩ + ⟨1 / 2, -(1 / 2)⟩ * Complex.I) := by
          ring
      _ = (1 / Real.sqrt 2 : ℂ) * 1 := by rw [hdiff_c]
      _ = (1 / Real.sqrt 2 : ℂ) := mul_one _
  · simp only [ketT, Bool.false_eq_true, ↓reduceIte, pauli1Mat, Matrix.of_apply,
      reduceCtorEq, one_mul, zero_mul, add_zero, zero_add, neg_one_mul, mul_neg,
      hstar_r, hstar_c, hcc]
    have h1 : (1 / Real.sqrt 2 : ℂ) * (1 / Real.sqrt 2 : ℂ) = 1 / 2 := by
      simpa [one_div] using h1'
    rw [h1]; norm_num

lemma norm_pauliBilinear_ket0_ketPlus (P : Pauli1) :
    ‖pauliBilinear (fun _ => P) ket0 ketPlus‖ = 1 / Real.sqrt 2 := by
  rw [pauliBilinear_one]
  have hr : ‖(1 / Real.sqrt 2 : ℂ)‖ = 1 / Real.sqrt 2 := by
    rw [show (1 / Real.sqrt 2 : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  cases P <;> simp [ket0, ketPlus, pauli1Mat, hr]

lemma norm_pauliBilinear_ket0_ketT (P : Pauli1) :
    ‖pauliBilinear (fun _ => P) ket0 ketT‖ = 1 / Real.sqrt 2 := by
  rw [pauliBilinear_one]
  have hr : ‖(1 / Real.sqrt 2 : ℂ)‖ = 1 / Real.sqrt 2 := by
    rw [show (1 / Real.sqrt 2 : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hc : ‖(⟨1 / 2, 1 / 2⟩ : ℂ)‖ = 1 / Real.sqrt 2 := by
    rw [Complex.norm_def, show Complex.normSq (⟨1 / 2, 1 / 2⟩ : ℂ) = 1 / 2 by
      simp [Complex.normSq_apply]; norm_num, Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hc' : ‖(⟨2⁻¹, 2⁻¹⟩ : ℂ)‖ = (Real.sqrt 2)⁻¹ := by simpa [one_div] using hc
  cases P <;> simp [ket0, ketT, pauli1Mat, hr, hc']

lemma pauliBilinear_swap {n : ℕ} (P : PauliString n) (u v : QubitVec n) :
    pauliBilinear P v u = star (pauliBilinear P u v) := by
  unfold pauliBilinear
  rw [star_sum]
  simp_rw [star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hH : star (pauliMat P x y) = pauliMat P y x := by
    have := congrFun (congrFun (pauliMat_isHermitian P) y) x
    simpa [Matrix.conjTranspose_apply] using this
  rw [hH]; ring

lemma norm_pauliBilinear_swap {n : ℕ} (P : PauliString n) (u v : QubitVec n) :
    ‖pauliBilinear P v u‖ = ‖pauliBilinear P u v‖ := by
  rw [pauliBilinear_swap, Complex.star_def, Complex.norm_conj]

lemma pauliPowerSum_ket0 {α : ℝ} (hα : 1 < α) : pauliPowerSum α ket0 = 1 := by
  unfold pauliPowerSum
  let e : PauliString 1 ≃ Pauli1 := Equiv.funUnique (Fin 1) Pauli1
  rw [Fintype.sum_equiv e _ (fun P => ‖pauliBilinear (fun _ => P) ket0 ket0‖ ^ (2 * α)) (fun P => by
    have hP : (fun _ : Fin 1 => e P) = P := by funext i; fin_cases i; rfl
    rw [hP])]
  have h2α : (0 : ℝ) < 2 * α := by linarith
  have hsum : ∑ P : Pauli1, ‖pauliBilinear (fun _ => P) ket0 ket0‖ ^ (2 * α) = 2 := by
    rw [show (Finset.univ : Finset Pauli1) = {.I, .X, .Y, .Z} by decide]
    simp [pauliBilinear_ket0_ket0, Real.zero_rpow h2α.ne']
    norm_num
  rw [hsum]; norm_num

lemma pauliPowerSum_ketPlus {α : ℝ} (hα : 1 < α) : pauliPowerSum α ketPlus = 1 := by
  unfold pauliPowerSum
  let e : PauliString 1 ≃ Pauli1 := Equiv.funUnique (Fin 1) Pauli1
  rw [Fintype.sum_equiv e _ (fun P => ‖pauliBilinear (fun _ => P) ketPlus ketPlus‖ ^ (2 * α))
    (fun P => by
      have hP : (fun _ : Fin 1 => e P) = P := by funext i; fin_cases i; rfl
      rw [hP])]
  have h2α : (0 : ℝ) < 2 * α := by linarith
  have hsum : ∑ P : Pauli1, ‖pauliBilinear (fun _ => P) ketPlus ketPlus‖ ^ (2 * α) = 2 := by
    rw [show (Finset.univ : Finset Pauli1) = {.I, .X, .Y, .Z} by decide]
    simp [pauliBilinear_ketPlus_ketPlus, Real.zero_rpow h2α.ne']
    norm_num
  rw [hsum]; norm_num

lemma pauliPowerSum_ketT {α : ℝ} (hα : 1 < α) :
    pauliPowerSum α ketT = (1 + (2 : ℝ) ^ (1 - α)) / 2 := by
  unfold pauliPowerSum
  let e : PauliString 1 ≃ Pauli1 := Equiv.funUnique (Fin 1) Pauli1
  rw [Fintype.sum_equiv e _ (fun P => ‖pauliBilinear (fun _ => P) ketT ketT‖ ^ (2 * α))
    (fun P => by
      have hP : (fun _ : Fin 1 => e P) = P := by funext i; fin_cases i; rfl
      rw [hP])]
  have h2α : (0 : ℝ) < 2 * α := by linarith
  have hr : ‖(1 / Real.sqrt 2 : ℂ)‖ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [show (1 / Real.sqrt 2 : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div, Real.sqrt_eq_rpow,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have hpow : ‖(1 / Real.sqrt 2 : ℂ)‖ ^ (2 * α) = (2 : ℝ) ^ (-α) := by
    rw [hr, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  have h2pow : (2 : ℝ) * (2 : ℝ) ^ (-α) = (2 : ℝ) ^ (1 - α) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  have hsum : ∑ P : Pauli1, ‖pauliBilinear (fun _ => P) ketT ketT‖ ^ (2 * α) =
      1 + (2 : ℝ) ^ (1 - α) := by
    rw [show (Finset.univ : Finset Pauli1) = {.I, .X, .Y, .Z} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      reduceCtorEq, or_self, not_false_eq_true, pauliBilinear_ketT_ketT,
      norm_one, Real.one_rpow, norm_zero, Real.zero_rpow h2α.ne', add_zero, hpow]
    linarith [h2pow]
  rw [hsum]; ring

/-! ### Tensor powers of a single-qubit state -/

/-- `k`-fold tensor power of a single-qubit vector `ψ`. -/
def vecPow (ψ : QubitVec 1) (k : ℕ) : QubitVec k :=
  fun x => ∏ i : Fin k, ψ (fun _ => x i)

lemma qNormSq_vecPow (ψ : QubitVec 1) (k : ℕ) :
    qNormSq (vecPow ψ k) = (qNormSq ψ) ^ k := by
  unfold qNormSq vecPow
  simp only [map_prod]
  have h := Fintype.prod_sum (fun (_ : Fin k) (b : Bool) => Complex.normSq (ψ (fun _ => b)))
  rw [← h]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  let e : QubitIdx 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
  exact (Fintype.sum_equiv e _ _ (fun x => by
    have hx : (fun _ : Fin 1 => e x) = x := by funext i; fin_cases i; rfl
    rw [hx])).symm

lemma pauliBilinear_vecPow {k : ℕ} (P : PauliString k) (ψ φ : QubitVec 1) :
    pauliBilinear P (vecPow ψ k) (vecPow φ k) =
      ∏ i : Fin k, pauliBilinear (fun _ => P i) ψ φ := by
  unfold pauliBilinear vecPow
  simp only [pauliMat, Matrix.of_apply]
  have hinner : ∀ x : QubitIdx k,
      (∑ y : QubitIdx k, star (∏ i : Fin k, ψ (fun _ => x i)) *
        (∏ i : Fin k, pauli1Mat (P i) (x i) (y i)) * ∏ i : Fin k, φ (fun _ => y i)) =
      ∏ i : Fin k, ∑ b : Bool, star (ψ (fun _ => x i)) * pauli1Mat (P i) (x i) b *
        φ (fun _ => b) := by
    intro x
    rw [star_prod]
    have hprod : ∀ y : QubitIdx k,
        (∏ i : Fin k, star (ψ (fun _ => x i))) *
          (∏ i : Fin k, pauli1Mat (P i) (x i) (y i)) * (∏ i : Fin k, φ (fun _ => y i)) =
        ∏ i : Fin k, (star (ψ (fun _ => x i)) * pauli1Mat (P i) (x i) (y i) * φ (fun _ => y i)) := by
      intro y; simp_rw [← Finset.prod_mul_distrib]
    simp_rw [hprod]
    exact (Fintype.prod_sum (fun i b =>
      star (ψ (fun _ => x i)) * pauli1Mat (P i) (x i) b * φ (fun _ => b))).symm
  simp_rw [hinner]
  rw [← Fintype.prod_sum (fun i a =>
    ∑ b : Bool, star (ψ (fun _ => a)) * pauli1Mat (P i) a b * φ (fun _ => b))]
  refine Finset.prod_congr rfl fun i _ => ?_
  let e : QubitIdx 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [Fintype.sum_equiv e _ (fun a => ∑ b : Bool, star (ψ (fun _ => a)) *
      pauli1Mat (P i) a b * φ (fun _ => b)) (fun x => by
    have hx : (fun _ : Fin 1 => e x) = x := by funext j; fin_cases j; rfl
    rw [Fintype.sum_equiv e _ (fun b => star (ψ x) * pauli1Mat (P i) (e x) b * φ (fun _ => b))
      (fun y => by
        have hy : (fun _ : Fin 1 => e y) = y := by funext j; fin_cases j; rfl
        simp only [Fin.prod_univ_one]
        rw [hy]; rfl)]
    rw [hx])]

lemma pauliPowerSum_vecPow {α : ℝ} (ψ : QubitVec 1) (k : ℕ) :
    pauliPowerSum α (vecPow ψ k) = (pauliPowerSum α ψ) ^ k := by
  unfold pauliPowerSum
  simp_rw [pauliBilinear_vecPow, norm_prod,
    finset_prod_rpow_nonneg _ _ _ (fun _ _ => norm_nonneg _)]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (P : Pauli1) =>
    ‖pauliBilinear (fun _ => P) ψ ψ‖ ^ (2 * α))]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_pow, pow_one]
  have hsum : (∑ P : Pauli1, ‖pauliBilinear (fun _ => P) ψ ψ‖ ^ (2 * α)) =
      ∑ P : PauliString 1, ‖pauliBilinear P ψ ψ‖ ^ (2 * α) := by
    let e : PauliString 1 ≃ Pauli1 := Equiv.funUnique (Fin 1) Pauli1
    exact (Fintype.sum_equiv e _ (fun P => ‖pauliBilinear (fun _ => P) ψ ψ‖ ^ (2 * α)) (fun P => by
      have hP : (fun _ : Fin 1 => e P) = P := by funext j; fin_cases j; rfl
      rw [hP])).symm
  rw [hsum]

/-! ### Flagged block states `u`, `v`, and mixed state `ρ_r` -/

/-- Number of qubits in one flagged block: `1 + (m + r)`. -/
abbrev blockSize (m r : ℕ) : ℕ := 1 + (m + r)

/-- Data+tag register of `u`: `|0⟩^{⊗ m} ⊗ |0⟩^{⊗ r}`. -/
def dataTagU (m r : ℕ) : QubitVec (m + r) :=
  vecTensor (vecPow ket0 m) (vecPow ket0 r)

/-- Data+tag register of `v`: `|T⟩^{⊗ m} ⊗ |+⟩^{⊗ r}`. -/
noncomputable def dataTagV (m r : ℕ) : QubitVec (m + r) :=
  vecTensor (vecPow ketT m) (vecPow ketPlus r)

/-- First orthogonal block vector `u = |0⟩|0⟩^{⊗ m}|0⟩^{⊗ r}`. -/
def blockU (m r : ℕ) : QubitVec (blockSize m r) :=
  vecTensor ket0 (dataTagU m r)

/-- Second orthogonal block vector `v = |1⟩|T⟩^{⊗ m}|+⟩^{⊗ r}`. -/
noncomputable def blockV (m r : ℕ) : QubitVec (blockSize m r) :=
  vecTensor ket1 (dataTagV m r)

lemma dataTagU_normSq (m r : ℕ) : qNormSq (dataTagU m r) = 1 := by
  rw [dataTagU, qNormSq_vecTensor, qNormSq_vecPow, qNormSq_vecPow, ket0_normSq, one_pow, one_pow,
    mul_one]

lemma dataTagV_normSq (m r : ℕ) : qNormSq (dataTagV m r) = 1 := by
  rw [dataTagV, qNormSq_vecTensor, qNormSq_vecPow, qNormSq_vecPow, ketT_normSq, ketPlus_normSq,
    one_pow, one_pow, mul_one]

lemma blockU_normSq (m r : ℕ) : qNormSq (blockU m r) = 1 := by
  rw [blockU, qNormSq_vecTensor, ket0_normSq, dataTagU_normSq, mul_one]

lemma blockV_normSq (m r : ℕ) : qNormSq (blockV m r) = 1 := by
  rw [blockV, qNormSq_vecTensor, ket1_normSq, dataTagV_normSq, mul_one]

lemma qInner_blockU_blockV (m r : ℕ) : qInner (blockU m r) (blockV m r) = 0 := by
  rw [blockU, blockV, qInner_vecTensor]
  have h01 : qInner ket0 ket1 = 0 := by
    let e : QubitIdx 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
    unfold qInner
    rw [Fintype.sum_equiv e _ (fun b => star (ket0 (fun _ => b)) * ket1 (fun _ => b)) (fun x => by
      have hx : (fun _ : Fin 1 => e x) = x := by funext i; fin_cases i; rfl
      rw [hx])]
    simp [Fintype.sum_bool, ket0, ket1]
  rw [h01, zero_mul]

/-- The pure state `u` as a `PureState`. -/
def pureBlockU (m r : ℕ) : PureState (blockSize m r) :=
  ⟨blockU m r, blockU_normSq m r⟩

/-- The pure state `v` as a `PureState`. -/
noncomputable def pureBlockV (m r : ℕ) : PureState (blockSize m r) :=
  ⟨blockV m r, blockV_normSq m r⟩

/-- The flagged mixed state `ρ_r = (1 - q) u u† + q v v†` for `0 ≤ q ≤ 1`. -/
noncomputable def rhoFlag (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m r : ℕ) :
    DensityMatrix (blockSize m r) where
  mat := ((1 - q : ℝ) : ℂ) • proj (blockU m r) + (q : ℂ) • proj (blockV m r)
  posSemidef := by
    refine Matrix.PosSemidef.add ?_ ?_
    · exact (proj_posSemidef (blockU m r)).smul (Complex.zero_le_real.mpr (by linarith))
    · exact (proj_posSemidef (blockV m r)).smul (Complex.zero_le_real.mpr hq0)
  trace_eq_one := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      proj_trace, proj_trace, blockU_normSq, blockV_normSq]
    push_cast; ring

/-- `c(α, m) = ((1 + 2^{1 - α}) / 2)^m = h(v)^{2α}`. -/
noncomputable def cParam (α : ℝ) (m : ℕ) : ℝ :=
  ((1 + (2 : ℝ) ^ (1 - α)) / 2) ^ m

/-- `s(α, m) = c(α, m)^{1 / (2α)} = h(v)`. -/
noncomputable def sParam (α : ℝ) (m : ℕ) : ℝ :=
  (cParam α m) ^ (1 / (2 * α))

lemma cParam_pos {α : ℝ} (m : ℕ) : 0 < cParam α m := by
  unfold cParam; positivity

lemma cParam_le_one {α : ℝ} (hα : 1 < α) (m : ℕ) : cParam α m ≤ 1 := by
  unfold cParam
  refine pow_le_one₀ (by positivity) ?_
  have h1 : (2 : ℝ) ^ (1 - α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  linarith

lemma cParam_lt_one {α : ℝ} (hα : 1 < α) {m : ℕ} (hm : 1 ≤ m) : cParam α m < 1 := by
  unfold cParam
  have h1 : (2 : ℝ) ^ (1 - α) < 1 := by
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  exact pow_lt_one₀ (by positivity) (by linarith) (by omega)

lemma sParam_pos {α : ℝ} (m : ℕ) : 0 < sParam α m :=
  Real.rpow_pos_of_pos (cParam_pos m) _

lemma sParam_le_one {α : ℝ} (hα : 1 < α) (m : ℕ) : sParam α m ≤ 1 :=
  Real.rpow_le_one (cParam_pos m).le (cParam_le_one hα m) (by positivity)

lemma sParam_lt_one {α : ℝ} (hα : 1 < α) {m : ℕ} (hm : 1 ≤ m) : sParam α m < 1 :=
  Real.rpow_lt_one (cParam_pos m).le (cParam_lt_one hα hm) (by positivity)

lemma sParam_rpow_two_mul {α : ℝ} (hα : 1 < α) (m : ℕ) :
    (sParam α m) ^ (2 * α) = cParam α m := by
  unfold sParam
  rw [← Real.rpow_mul (cParam_pos m).le, one_div_mul_cancel (by linarith), Real.rpow_one]

lemma pauliPowerSum_dataTagU {α : ℝ} (hα : 1 < α) (m r : ℕ) :
    pauliPowerSum α (dataTagU m r) = 1 := by
  rw [dataTagU, pauliPowerSum_vecTensor, pauliPowerSum_vecPow, pauliPowerSum_vecPow,
    pauliPowerSum_ket0 hα, one_pow, one_pow, mul_one]

lemma pauliPowerSum_dataTagV {α : ℝ} (hα : 1 < α) (m r : ℕ) :
    pauliPowerSum α (dataTagV m r) = cParam α m := by
  rw [dataTagV, pauliPowerSum_vecTensor, pauliPowerSum_vecPow, pauliPowerSum_vecPow,
    pauliPowerSum_ketT hα, pauliPowerSum_ketPlus hα, one_pow, mul_one, cParam]

lemma pauliPowerSum_blockU {α : ℝ} (hα : 1 < α) (m r : ℕ) :
    pauliPowerSum α (blockU m r) = 1 := by
  rw [blockU, pauliPowerSum_vecTensor, pauliPowerSum_ket0 hα, pauliPowerSum_dataTagU hα, mul_one]

lemma pauliPowerSum_blockV {α : ℝ} (hα : 1 < α) (m r : ℕ) :
    pauliPowerSum α (blockV m r) = cParam α m := by
  have h1 : pauliPowerSum α ket1 = 1 := by
    unfold pauliPowerSum
    let e : PauliString 1 ≃ Pauli1 := Equiv.funUnique (Fin 1) Pauli1
    rw [Fintype.sum_equiv e _ (fun P => ‖pauliBilinear (fun _ => P) ket1 ket1‖ ^ (2 * α))
      (fun P => by
        have hP : (fun _ : Fin 1 => e P) = P := by funext i; fin_cases i; rfl
        rw [hP])]
    have h2α : (0 : ℝ) < 2 * α := by linarith
    have hsum : ∑ P : Pauli1, ‖pauliBilinear (fun _ => P) ket1 ket1‖ ^ (2 * α) = 2 := by
      rw [show (Finset.univ : Finset Pauli1) = {.I, .X, .Y, .Z} by decide]
      simp [pauliBilinear_one, ket1, pauli1Mat, Real.zero_rpow h2α.ne']
      norm_num
    rw [hsum]; norm_num
  rw [blockV, pauliPowerSum_vecTensor, h1, pauliPowerSum_dataTagV hα, one_mul]

lemma pauliNorm_blockU {α : ℝ} (hα : 1 < α) (m r : ℕ) :
    pauliNorm α (blockU m r) = 1 := by
  unfold pauliNorm; rw [pauliPowerSum_blockU hα, Real.one_rpow]

lemma pauliNorm_blockV {α : ℝ} (hα : 1 < α) (m r : ℕ) :
    pauliNorm α (blockV m r) = sParam α m := by
  unfold pauliNorm sParam; rw [pauliPowerSum_blockV hα, one_div]

/-- The Pauli supports of `dataTagU m r` and `dataTagV m r` intersect only at the identity. -/
lemma dataTag_disjoint_support {m r : ℕ} (P : PauliString (m + r)) (hP : P ≠ pauliId (m + r)) :
    pauliBilinear P (dataTagU m r) (dataTagU m r) = 0 ∨
    pauliBilinear P (dataTagV m r) (dataTagV m r) = 0 := by
  have hex : ∃ k : Fin (m + r), P k ≠ .I := by
    by_contra h
    push Not at h
    exact hP (funext h)
  rcases hex with ⟨k, hk⟩
  rw [dataTagU, dataTagV, pauliBilinear_vecTensor, pauliBilinear_vecTensor,
    pauliBilinear_vecPow, pauliBilinear_vecPow, pauliBilinear_vecPow, pauliBilinear_vecPow]
  by_cases hkm : (k : ℕ) < m
  · let i : Fin m := ⟨k, hkm⟩
    have hPi : (splitIdx (n₁ := m) (n₂ := r) P).1 i = P k := by
      simp [splitIdx, i]
    cases hPk : P k
    · exact absurd hPk hk
    · left; rw [mul_eq_zero]; left
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hPi, hPk, pauliBilinear_ket0_ket0])
    · left; rw [mul_eq_zero]; left
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hPi, hPk, pauliBilinear_ket0_ket0])
    · right; rw [mul_eq_zero]; left
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hPi, hPk, pauliBilinear_ketT_ketT])
  · let i : Fin r := ⟨k - m, by omega⟩
    have hPi : (splitIdx (n₁ := m) (n₂ := r) P).2 i = P k := by
      simp only [splitIdx, Fin.natAdd]
      congr 1; apply Fin.ext; dsimp [i]; omega
    cases hPk : P k
    · exact absurd hPk hk
    · left; rw [mul_eq_zero]; right
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hPi, hPk, pauliBilinear_ket0_ket0])
    · left; rw [mul_eq_zero]; right
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hPi, hPk, pauliBilinear_ket0_ket0])
    · right; rw [mul_eq_zero]; right
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hPi, hPk, pauliBilinear_ketPlus_ketPlus])

/-- Every transition matrix element `⟨dataTagU|P|dataTagV⟩` has modulus `2^{-(m+r)/2}`. -/
lemma norm_pauliBilinear_dataTag_cross {m r : ℕ} (P : PauliString (m + r)) :
    ‖pauliBilinear P (dataTagU m r) (dataTagV m r)‖ = (1 / Real.sqrt 2) ^ (m + r) := by
  rw [dataTagU, dataTagV, pauliBilinear_vecTensor, norm_mul,
    pauliBilinear_vecPow, pauliBilinear_vecPow, norm_prod, norm_prod]
  simp_rw [norm_pauliBilinear_ket0_ketT, norm_pauliBilinear_ket0_ketPlus]
  simp [pow_add]

lemma norm_pauliBilinear_dataTag_cross' {m r : ℕ} (P : PauliString (m + r)) :
    ‖pauliBilinear P (dataTagV m r) (dataTagU m r)‖ = (1 / Real.sqrt 2) ^ (m + r) := by
  rw [norm_pauliBilinear_swap, norm_pauliBilinear_dataTag_cross]

lemma pauliBilinear_dataTagU_id (m r : ℕ) :
    pauliBilinear (pauliId (m + r)) (dataTagU m r) (dataTagU m r) = 1 := by
  rw [pauliBilinear_id, qInner_self, dataTagU_normSq]; norm_num

lemma pauliBilinear_dataTagV_id (m r : ℕ) :
    pauliBilinear (pauliId (m + r)) (dataTagV m r) (dataTagV m r) = 1 := by
  rw [pauliBilinear_id, qInner_self, dataTagV_normSq]; norm_num

/-! ### Word basis, weighted norm, and mixed-difference bound -/

/-- Word basis state `|b⟩` on `j` blocks (`blockSize m r * j` qubits), matching `dmPow`. -/
noncomputable def wordVec (m r : ℕ) : (j : ℕ) → (Fin j → Bool) → QubitVec (blockSize m r * j)
  | 0, _ => fun _ => 1
  | j + 1, b =>
    vecTensor (wordVec m r j (fun i => b i.castSucc))
      (if b (Fin.last j) then blockV m r else blockU m r)

/-- Hamming weight `|b|` of a binary word `b : Fin j → Bool`. -/
def wordWeight {j : ℕ} (b : Fin j → Bool) : ℕ :=
  (Finset.univ.filter fun i => b i = true).card

/-- Weighted squared norm `W(z) = ∑_b s^{|b|} |z_b|^2`. -/
noncomputable def wordWeightNorm (α : ℝ) (m : ℕ) {j : ℕ} (z : (Fin j → Bool) → ℂ) : ℝ :=
  ∑ b : Fin j → Bool, (sParam α m) ^ (wordWeight b) * Complex.normSq (z b)

/-- Linear combination `∑_b z_b |b⟩` in the word span. -/
noncomputable def wordCombo (m r j : ℕ) (z : (Fin j → Bool) → ℂ) :
    QubitVec (blockSize m r * j) :=
  ∑ b : Fin j → Bool, z b • wordVec m r j b

lemma wordWeightNorm_nonneg (α : ℝ) (m : ℕ) {j : ℕ} (z : (Fin j → Bool) → ℂ) :
    0 ≤ wordWeightNorm α m z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (sParam_pos m).le _) (Complex.normSq_nonneg _)

lemma wordWeightNorm_eq_zero_iff (α : ℝ) (m : ℕ) {j : ℕ} (z : (Fin j → Bool) → ℂ) :
    wordWeightNorm α m z = 0 ↔ z = 0 := by
  constructor
  · intro h
    funext b
    have hterm : (sParam α m) ^ (wordWeight b) * Complex.normSq (z b) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun c _ =>
        mul_nonneg (pow_nonneg (sParam_pos m).le _) (Complex.normSq_nonneg _))).mp h b
        (Finset.mem_univ b)
    have hns : Complex.normSq (z b) = 0 :=
      (mul_eq_zero.mp hterm).resolve_left (pow_pos (sParam_pos m) _).ne'
    exact Complex.normSq_eq_zero.mp hns
  · intro h; subst h; simp [wordWeightNorm]

lemma wordWeightNorm_pos_of_ne_zero (α : ℝ) (m : ℕ) {j : ℕ} {z : (Fin j → Bool) → ℂ}
    (hz : z ≠ 0) : 0 < wordWeightNorm α m z :=
  lt_of_le_of_ne (wordWeightNorm_nonneg α m z) (Ne.symm (mt (wordWeightNorm_eq_zero_iff α m z).mp hz))

lemma wordWeightNorm_smul (α : ℝ) (m : ℕ) {j : ℕ} (c : ℂ) (z : (Fin j → Bool) → ℂ) :
    wordWeightNorm α m (c • z) = Complex.normSq c * wordWeightNorm α m z := by
  simp only [wordWeightNorm, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

lemma wordCombo_smul (m r j : ℕ) (c : ℂ) (z : (Fin j → Bool) → ℂ) :
    wordCombo m r j (c • z) = c • wordCombo m r j z := by
  simp only [wordCombo, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

/-- Splitting a word `b : Fin (j + 1) → Bool` into prefix and last bit. -/
def splitWordEquiv (j : ℕ) : (Fin (j + 1) → Bool) ≃ (Fin j → Bool) × Bool where
  toFun b := (fun i => b i.castSucc, b (Fin.last j))
  invFun p := Fin.snoc p.1 p.2
  left_inv b := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro k; simp
  right_inv p := by
    ext
    · simp
    · simp

lemma wordWeight_snoc {j : ℕ} (b : Fin j → Bool) (last : Bool) :
    wordWeight (Fin.snoc (α := fun _ => Bool) b last) = wordWeight b + if last then 1 else 0 := by
  unfold wordWeight
  have hcard : (Finset.univ.filter fun i : Fin (j + 1) =>
      Fin.snoc (α := fun _ => Bool) b last i = true).card =
      ∑ i : Fin (j + 1), if Fin.snoc (α := fun _ => Bool) b last i = true then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
  have hcard' : (Finset.univ.filter fun i : Fin j => b i = true).card =
      ∑ i : Fin j, if b i = true then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
  rw [hcard, hcard', Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

lemma wordCombo_succ (m r j : ℕ) (z : (Fin (j + 1) → Bool) → ℂ) :
    wordCombo m r (j + 1) z =
      vecTensor (wordCombo m r j (fun b => z (Fin.snoc (α := fun _ => Bool) b false))) (blockU m r) +
      vecTensor (wordCombo m r j (fun b => z (Fin.snoc (α := fun _ => Bool) b true))) (blockV m r) := by
  unfold wordCombo
  rw [Fintype.sum_equiv (splitWordEquiv j) _
    (fun p : (Fin j → Bool) × Bool =>
      z (Fin.snoc (α := fun _ => Bool) p.1 p.2) •
        vecTensor (wordVec m r j p.1) (if p.2 then blockV m r else blockU m r))
    (fun b => by
      have hb : Fin.snoc (α := fun _ => Bool) (fun i => b i.castSucc) (b (Fin.last j)) = b :=
        (splitWordEquiv j).left_inv b
      dsimp only [splitWordEquiv, wordVec]
      congr 1; exact congrArg z hb.symm)]
  rw [Fintype.sum_prod_type_right]
  ext x
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_bool,
    Bool.false_eq_true, ↓reduceIte, vecTensor, Finset.sum_mul, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun c _ => by ring
  · refine Finset.sum_congr rfl fun c _ => by ring

lemma wordWeightNorm_succ (α : ℝ) (m : ℕ) {j : ℕ} (z : (Fin (j + 1) → Bool) → ℂ) :
    wordWeightNorm α m z =
      wordWeightNorm α m (fun b => z (Fin.snoc (α := fun _ => Bool) b false)) +
      sParam α m * wordWeightNorm α m (fun b => z (Fin.snoc (α := fun _ => Bool) b true)) := by
  unfold wordWeightNorm
  rw [Fintype.sum_equiv (splitWordEquiv j) _
    (fun p : (Fin j → Bool) × Bool =>
      (sParam α m) ^ (wordWeight (Fin.snoc (α := fun _ => Bool) p.1 p.2)) *
        Complex.normSq (z (Fin.snoc (α := fun _ => Bool) p.1 p.2)))
    (fun b => by
      have hb : Fin.snoc (α := fun _ => Bool) (fun i => b i.castSucc) (b (Fin.last j)) = b :=
        (splitWordEquiv j).left_inv b
      dsimp only [splitWordEquiv]
      congr 1
      · congr 1; exact congrArg wordWeight hb.symm
      · exact congrArg (fun u => Complex.normSq (z u)) hb.symm)]
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
  dsimp only
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [wordWeight_snoc]; simp
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [wordWeight_snoc]; simp [pow_succ]; ring

lemma wordVec_orthonormal (m r : ℕ) :
    ∀ (j : ℕ) (b c : Fin j → Bool),
      qInner (wordVec m r j b) (wordVec m r j c) = if b = c then 1 else 0
  | 0, b, c => by
    have hbc : b = c := funext fun i => Fin.elim0 i
    subst hbc
    simp [wordVec, qInner]
  | j + 1, b, c => by
    simp only [wordVec, qInner_vecTensor, wordVec_orthonormal m r j]
    by_cases h1 : (fun i : Fin j => b i.castSucc) = (fun i : Fin j => c i.castSucc)
    · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), one_mul]
      by_cases h2 : b (Fin.last j) = c (Fin.last j)
      · have hbc : b = c := by
          funext i
          refine Fin.lastCases h2 (fun k => congrFun h1 k) i
        rw [ite_eq_left_iff.mpr (fun h => absurd hbc h), h2]
        cases c (Fin.last j)
        · simp [qInner_self, blockU_normSq]
        · simp [qInner_self, blockV_normSq]
      · have hbc : b ≠ c := fun h => h2 (congrFun h (Fin.last j))
        rw [ite_eq_right_iff.mpr (fun h => absurd h hbc)]
        cases hb : b (Fin.last j) <;> cases hc : c (Fin.last j)
        · exact absurd (hb.trans hc.symm) h2
        · simp [qInner_blockU_blockV]
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [← qInner_conj_symm, qInner_blockU_blockV, star_zero]
        · exact absurd (hb.trans hc.symm) h2
    · have hbc : b ≠ c := fun h => h1 (funext fun k => congrFun h k.castSucc)
      rw [ite_eq_right_iff.mpr (fun h => absurd h h1), zero_mul,
        ite_eq_right_iff.mpr (fun h => absurd h hbc)]

lemma qNormSq_wordCombo (m r j : ℕ) (z : (Fin j → Bool) → ℂ) :
    qNormSq (wordCombo m r j z) = ∑ b : Fin j → Bool, Complex.normSq (z b) := by
  have h := qInner_self (wordCombo m r j z)
  have hcomp : qInner (wordCombo m r j z) (wordCombo m r j z) =
      ((∑ b : Fin j → Bool, Complex.normSq (z b) : ℝ) : ℂ) := by
    unfold wordCombo
    simp only [qInner_sum_left, qInner_sum_right, qInner_smul_left, qInner_smul_right,
      wordVec_orthonormal, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    push_cast
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simpa [mul_comm] using complex_mul_star (z b)
  exact Complex.ofReal_injective (h.symm.trans hcomp)

/-! ### Elementary analytic inequalities for Lemma 1 -/

/-- Mixed-difference bound: for `p ≥ 2` and `A, D ≥ 0`,
`(A + D)^p - A^p - D^p ≤ p (p - 1) (A + D)^{p - 2} A D`. -/
lemma mixed_diff_rpow_le {p A D : ℝ} (hp : 2 ≤ p) (hA : 0 ≤ A) (hD : 0 ≤ D) :
    (A + D) ^ p - A ^ p - D ^ p ≤ p * (p - 1) * (A + D) ^ (p - 2) * A * D := by
  by_cases hA0 : A = 0
  · subst hA0; simp [Real.zero_rpow (by linarith : p ≠ 0)]
  by_cases hD0 : D = 0
  · subst hD0; simp [Real.zero_rpow (by linarith : p ≠ 0)]
  have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
  have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hD0)
  -- First MVT on f(t) = (t + D)^p - t^p on [0, A]
  let f : ℝ → ℝ := fun t => (t + D) ^ p - t ^ p
  have hf_cont : ContinuousOn f (Set.Icc 0 A) := by
    refine ContinuousOn.sub ?_ ?_
    · exact (continuous_id.add continuous_const).continuousOn.rpow_const
        (fun x _ => Or.inr (by linarith))
    · exact continuousOn_id.rpow_const (fun x _ => Or.inr (by linarith))
  have hf_deriv : ∀ t ∈ Set.Ioo 0 A,
      HasDerivAt f (p * (t + D) ^ (p - 1) - p * t ^ (p - 1)) t := by
    intro t ht
    have h1 : HasDerivAt (fun x : ℝ => (x + D) ^ p) (p * (t + D) ^ (p - 1)) t := by
      simpa [one_mul] using ((hasDerivAt_id t).add_const D).rpow_const (p := p)
        (Or.inl (ne_of_gt (by dsimp; linarith [ht.1])))
    have h2 : HasDerivAt (fun x : ℝ => x ^ p) (p * t ^ (p - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')
    exact h1.sub h2
  obtain ⟨ξ, hξ, hslope1⟩ := exists_hasDerivAt_eq_slope f _ hApos hf_cont hf_deriv
  have hfA : f A - f 0 = (A + D) ^ p - A ^ p - D ^ p := by
    simp [f, Real.zero_rpow (by linarith : p ≠ 0)]
  have hstep1 : (A + D) ^ p - A ^ p - D ^ p =
      p * ((ξ + D) ^ (p - 1) - ξ ^ (p - 1)) * A := by
    have hdiv : (f A - f 0) / A = p * (ξ + D) ^ (p - 1) - p * ξ ^ (p - 1) := by
      simpa [sub_zero] using hslope1.symm
    have hmul := (div_eq_iff hApos.ne').mp hdiv
    rw [hfA] at hmul
    linarith
  -- Second MVT on g(u) = (ξ + u)^{p - 1} on [0, D]
  let g : ℝ → ℝ := fun u => (ξ + u) ^ (p - 1)
  have hg_cont : ContinuousOn g (Set.Icc 0 D) :=
    (continuous_const.add continuous_id).continuousOn.rpow_const (fun _ _ => Or.inr (by linarith))
  have hg_deriv : ∀ u ∈ Set.Ioo 0 D,
      HasDerivAt g ((p - 1) * (ξ + u) ^ (p - 2)) u := by
    intro u hu
    have h1 := ((hasDerivAt_id u).const_add ξ).rpow_const (p := p - 1)
      (Or.inl (ne_of_gt (by dsimp; linarith [hξ.1, hu.1])))
    simpa [sub_sub, one_mul, show (1 : ℝ) + 1 = 2 by norm_num] using h1
  obtain ⟨η, hη, hslope2⟩ := exists_hasDerivAt_eq_slope g _ hDpos hg_cont hg_deriv
  have hstep2 : (ξ + D) ^ (p - 1) - ξ ^ (p - 1) = (p - 1) * (ξ + η) ^ (p - 2) * D := by
    have hdiv : (g D - g 0) / D = (p - 1) * (ξ + η) ^ (p - 2) := by
      simpa [sub_zero] using hslope2.symm
    have hmul := (div_eq_iff hDpos.ne').mp hdiv
    simp only [g, add_zero] at hmul
    linarith
  rw [hstep1, hstep2]
  have hpow : (ξ + η) ^ (p - 2) ≤ (A + D) ^ (p - 2) :=
    Real.rpow_le_rpow (by linarith [hξ.1, hη.1]) (by linarith [hξ.2, hη.2]) (by linarith)
  have hp1 : 0 ≤ p - 1 := by linarith
  have hcoeff : 0 ≤ p * (p - 1) * A * D := by positivity
  calc p * ((p - 1) * (ξ + η) ^ (p - 2) * D) * A
      = (p * (p - 1) * A * D) * (ξ + η) ^ (p - 2) := by ring
    _ ≤ (p * (p - 1) * A * D) * (A + D) ^ (p - 2) :=
        mul_le_mul_of_nonneg_left hpow hcoeff
    _ = p * (p - 1) * (A + D) ^ (p - 2) * A * D := by ring

/-- Monotonicity of `(A, D) ↦ (A + D)^p - A^p - D^p` for `p ≥ 1`, `A, D ≥ 0`. -/
lemma mixed_diff_rpow_mono {p A₁ A₂ D₁ D₂ : ℝ} (hp : 1 ≤ p)
    (hA₁ : 0 ≤ A₁) (hA : A₁ ≤ A₂) (hD₁ : 0 ≤ D₁) (hD : D₁ ≤ D₂) :
    (A₁ + D₁) ^ p - A₁ ^ p - D₁ ^ p ≤ (A₂ + D₂) ^ p - A₂ ^ p - D₂ ^ p := by
  have hmono1 : ∀ {x y z : ℝ}, 0 ≤ x → x ≤ y → 0 ≤ z →
      (x + z) ^ p - x ^ p ≤ (y + z) ^ p - y ^ p := by
    intro x y z hx hxy hz
    by_cases hxe : x = y
    · subst hxe; rfl
    have hlt : x < y := lt_of_le_of_ne hxy hxe
    let f : ℝ → ℝ := fun t => (t + z) ^ p - t ^ p
    have hf_cont : ContinuousOn f (Set.Icc x y) :=
      ((continuous_id.add continuous_const).continuousOn.rpow_const
          (fun _ _ => Or.inr (by linarith))).sub
        (continuousOn_id.rpow_const (fun _ _ => Or.inr (by linarith)))
    have hf_deriv : ∀ t ∈ Set.Ioo x y,
        HasDerivAt f (p * (t + z) ^ (p - 1) - p * t ^ (p - 1)) t := by
      intro t ht
      have htpos : 0 < t := lt_of_le_of_lt hx ht.1
      have h1 : HasDerivAt (fun u : ℝ => (u + z) ^ p) (p * (t + z) ^ (p - 1)) t := by
        simpa [one_mul] using ((hasDerivAt_id t).add_const z).rpow_const (p := p)
          (Or.inl (ne_of_gt (by dsimp; linarith)))
      have h2 : HasDerivAt (fun u : ℝ => u ^ p) (p * t ^ (p - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl htpos.ne')
      exact h1.sub h2
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt hf_cont hf_deriv
    have hderiv_nn : 0 ≤ p * (ξ + z) ^ (p - 1) - p * ξ ^ (p - 1) := by
      have h1 : ξ ^ (p - 1) ≤ (ξ + z) ^ (p - 1) :=
        Real.rpow_le_rpow (by linarith [hξ.1]) (by linarith) (by linarith)
      nlinarith
    have hnum_nn : 0 ≤ (f y - f x) / (y - x) := by rw [← hslope]; exact hderiv_nn
    have hdiff : 0 ≤ f y - f x := (div_nonneg_iff.mp hnum_nn).elim
      (fun h => h.1) (fun h => absurd h.2 (not_le.mpr (sub_pos.mpr hlt)))
    dsimp [f] at hdiff; linarith
  have h1 := hmono1 hA₁ hA hD₁
  have h2 := hmono1 hD₁ hD (by linarith : 0 ≤ A₂)
  rw [add_comm D₁ A₂, add_comm D₂ A₂] at h2
  linarith

/-- Finite Minkowski inequality for `p > 1`:
`(∑ i, (f i + g i)^p)^{1/p} ≤ (∑ i, (f i)^p)^{1/p} + (∑ i, (g i)^p)^{1/p}`. -/
lemma finset_minkowski_rpow {ι : Type*} (s : Finset ι) {f g : ι → ℝ} {p : ℝ}
    (hp : 1 < p) (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∑ i ∈ s, (f i + g i) ^ p) ^ (1 / p) ≤
      (∑ i ∈ s, (f i) ^ p) ^ (1 / p) + (∑ i ∈ s, (g i) ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  set S : ℝ := ∑ i ∈ s, (f i + g i) ^ p
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i hi =>
    Real.rpow_nonneg (add_nonneg (hf i hi) (hg i hi)) p
  by_cases hS0 : S = 0
  · rw [hS0, Real.zero_rpow (by positivity)]
    exact add_nonneg
      (Real.rpow_nonneg (Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hf i hi) p) _)
      (Real.rpow_nonneg (Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hg i hi) p) _)
  have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
  set q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    dsimp [q]; field_simp; ring
  have hsplit : S = ∑ i ∈ s, f i * (f i + g i) ^ (p - 1) +
      ∑ i ∈ s, g i * (f i + g i) ^ (p - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← add_mul]
    have hnn := add_nonneg (hf i hi) (hg i hi)
    by_cases h0 : f i + g i = 0
    · rw [h0, zero_mul, Real.zero_rpow hp_pos.ne']
    · conv_lhs => rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add (lt_of_le_of_ne hnn (Ne.symm h0)), Real.rpow_one]
  have hhold1 := Real.inner_le_Lp_mul_Lq s f (fun i => (f i + g i) ^ (p - 1)) hpq
  have hhold2 := Real.inner_le_Lp_mul_Lq s g (fun i => (f i + g i) ^ (p - 1)) hpq
  have hq_term : (∑ i ∈ s, |(f i + g i) ^ (p - 1)| ^ q) ^ (1 / q) = S ^ (1 - 1 / p) := by
    have hq_exp : (p - 1) * q = p := by dsimp [q]; field_simp
    have hsum_eq : ∑ i ∈ s, |(f i + g i) ^ (p - 1)| ^ q = S := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hnn := add_nonneg (hf i hi) (hg i hi)
      rw [abs_of_nonneg (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn, hq_exp]
    rw [hsum_eq]
    congr 1; dsimp [q]; field_simp
  have h1 : ∑ i ∈ s, f i * (f i + g i) ^ (p - 1) ≤
      (∑ i ∈ s, (f i) ^ p) ^ (1 / p) * S ^ (1 - 1 / p) := by
    have habs : ∑ i ∈ s, |f i| ^ p = ∑ i ∈ s, (f i) ^ p :=
      Finset.sum_congr rfl fun i hi => by rw [abs_of_nonneg (hf i hi)]
    rw [← hq_term, ← habs]
    exact hhold1
  have h2 : ∑ i ∈ s, g i * (f i + g i) ^ (p - 1) ≤
      (∑ i ∈ s, (g i) ^ p) ^ (1 / p) * S ^ (1 - 1 / p) := by
    have habs : ∑ i ∈ s, |g i| ^ p = ∑ i ∈ s, (g i) ^ p :=
      Finset.sum_congr rfl fun i hi => by rw [abs_of_nonneg (hg i hi)]
    rw [← hq_term, ← habs]
    exact hhold2
  have hcomb : S ^ (1 / p) * S ^ (1 - 1 / p) ≤
      ((∑ i ∈ s, (f i) ^ p) ^ (1 / p) + (∑ i ∈ s, (g i) ^ p) ^ (1 / p)) * S ^ (1 - 1 / p) := by
    rw [← Real.rpow_add hS_pos, show 1 / p + (1 - 1 / p) = 1 by ring, Real.rpow_one, add_mul]
    linarith
  exact le_of_mul_le_mul_right hcomb (Real.rpow_pos_of_pos hS_pos _)

/-! ### Error parameter `η(α, m, r)` and Lemma 1 -/

/-- The constant `H_p = p (p - 1) 2^{p - 2}` with `p = 2α`. -/
noncomputable def hpConst (α : ℝ) : ℝ :=
  (2 * α) * (2 * α - 1) * (2 : ℝ) ^ (2 * α - 2)

/-- The error parameter
`η(α, m, r) = 2^{-(m+r)-1} H_p s^{-p} + 2^{(1-α)(m+r)+p-1} s^{-p/2}`
from the proof of Lemma 1 (`lem:weighted`). -/
noncomputable def etaParam (α : ℝ) (m r : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(m + r : ℝ) - 1) * hpConst α * (sParam α m) ^ (-(2 * α)) +
  (2 : ℝ) ^ ((1 - α) * (m + r : ℝ) + (2 * α) - 1) * (sParam α m) ^ (-α)

lemma hpConst_pos {α : ℝ} (hα : 1 < α) : 0 < hpConst α := by
  unfold hpConst
  have : (0 : ℝ) < 2 * α - 1 := by linarith
  positivity

lemma etaParam_pos {α : ℝ} (hα : 1 < α) (m r : ℕ) : 0 < etaParam α m r := by
  unfold etaParam
  have h1 := hpConst_pos hα
  have h2 := sParam_pos (α := α) m
  positivity

/-- A vector `z : (Fin j → Bool) → ℂ` is supported on at most one word. -/
def SupportedOnSingleWord {j : ℕ} (z : (Fin j → Bool) → ℂ) : Prop :=
  ∃ b₀ : Fin j → Bool, ∀ b : Fin j → Bool, b ≠ b₀ → z b = 0

set_option maxHeartbeats 1200000 in
/-- Core inductive step of **Lemma 1** (`lem:weighted`):
when `η(α, m, r) < 1`, for all `j : ℕ` and all `z, w : (Fin j → Bool) → ℂ`:
1. `2^{-N} ∑_P |⟨z|P|w⟩|^{2α} ≤ (W(z) W(w))^α`,
2. if `z = w`, `z ≠ 0`, and `¬ SupportedOnSingleWord z`, then the inequality is strict. -/
theorem lemma1_weighted_pauli_core {α : ℝ} (hα : 1 < α) {m r : ℕ}
    (heta : etaParam α m r < 1) :
    ∀ (j : ℕ) (z w : (Fin j → Bool) → ℂ),
      (2 : ℝ)⁻¹ ^ (blockSize m r * j) *
        ∑ P : PauliString (blockSize m r * j),
          ‖pauliBilinear P (wordCombo m r j z) (wordCombo m r j w)‖ ^ (2 * α) ≤
        (wordWeightNorm α m z * wordWeightNorm α m w) ^ α ∧
      (z = w → z ≠ 0 → ¬ SupportedOnSingleWord z →
        (2 : ℝ)⁻¹ ^ (blockSize m r * j) *
          ∑ P : PauliString (blockSize m r * j),
            ‖pauliBilinear P (wordCombo m r j z) (wordCombo m r j z)‖ ^ (2 * α) <
          (wordWeightNorm α m z) ^ (2 * α)) := by
  intro j
  induction j with
  | zero =>
    intro z w
    have hz_eq : ∀ b : Fin 0 → Bool, b = Fin.elim0 := fun b => funext fun i => Fin.elim0 i
    have hwc : ∀ u : (Fin 0 → Bool) → ℂ, wordCombo m r 0 u = fun _ => u Fin.elim0 := by
      intro u; ext x
      simp only [wordCombo, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wordVec, mul_one]
      rw [Fintype.sum_unique]
      exact congrArg u (hz_eq _)
    have hwn : ∀ u : (Fin 0 → Bool) → ℂ, wordWeightNorm α m u = Complex.normSq (u Fin.elim0) := by
      intro u
      simp only [wordWeightNorm, wordWeight]
      rw [Fintype.sum_unique]
      simp only [Finset.filter_eq_empty_iff.mpr (fun i _ => Fin.elim0 i), Finset.card_empty,
        pow_zero, one_mul]
      exact congrArg (fun b => Complex.normSq (u b)) (hz_eq _)
    have hbil : ∀ P : PauliString 0,
        pauliBilinear P (wordCombo m r 0 z) (wordCombo m r 0 w) =
          star (z Fin.elim0) * w Fin.elim0 := by
      intro P
      rw [hwc, hwc]
      simp [pauliBilinear, pauliMat, Fintype.sum_unique]
    constructor
    · simp only [Nat.mul_zero, pow_zero, one_mul, hwn]
      rw [Fintype.sum_unique, hbil]
      simp only [norm_mul, Complex.star_def, Complex.norm_conj]
      rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
        Real.rpow_mul (norm_nonneg _), Real.rpow_mul (norm_nonneg _),
        Real.rpow_two, Real.rpow_two, Complex.sq_norm, Complex.sq_norm,
        ← Real.mul_rpow (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)]
    · intro _ _ hns
      exfalso; apply hns
      exact ⟨Fin.elim0, fun b hb => absurd (hz_eq b) hb⟩
  | succ j ih =>
    set p : ℝ := 2 * α
    have hp2 : 2 < p := by dsimp [p]; linarith
    have hp_pos : 0 < p := by linarith
    have hs_pos : 0 < sParam α m := sParam_pos m
    have hs_le : sParam α m ≤ 1 := sParam_le_one hα m
    -- Helper for normalized vectors `W(z) = W(w) = 1`
    have hnorm : ∀ (z w : (Fin (j + 1) → Bool) → ℂ),
        wordWeightNorm α m z = 1 → wordWeightNorm α m w = 1 →
        (2 : ℝ)⁻¹ ^ (blockSize m r * (j + 1)) *
          ∑ P : PauliString (blockSize m r * (j + 1)),
            ‖pauliBilinear P (wordCombo m r (j + 1) z) (wordCombo m r (j + 1) w)‖ ^ p ≤ 1 ∧
        (z = w → ¬ SupportedOnSingleWord z →
          (2 : ℝ)⁻¹ ^ (blockSize m r * (j + 1)) *
            ∑ P : PauliString (blockSize m r * (j + 1)),
              ‖pauliBilinear P (wordCombo m r (j + 1) z) (wordCombo m r (j + 1) z)‖ ^ p < 1) := by
      intro z w hWz hWw
      let z0 : (Fin j → Bool) → ℂ := fun b => z (Fin.snoc (α := fun _ => Bool) b false)
      let z1 : (Fin j → Bool) → ℂ := fun b =>
        (Real.sqrt (sParam α m) : ℂ) * z (Fin.snoc (α := fun _ => Bool) b true)
      let w0 : (Fin j → Bool) → ℂ := fun b => w (Fin.snoc (α := fun _ => Bool) b false)
      let w1 : (Fin j → Bool) → ℂ := fun b =>
        (Real.sqrt (sParam α m) : ℂ) * w (Fin.snoc (α := fun _ => Bool) b true)
      set x : ℝ := wordWeightNorm α m z0
      set y : ℝ := wordWeightNorm α m w0
      have hWz1 : wordWeightNorm α m z1 = 1 - x := by
        have h1 : z1 = ((Real.sqrt (sParam α m) : ℂ)) •
            (fun b => z (Fin.snoc (α := fun _ => Bool) b true)) := rfl
        rw [h1, wordWeightNorm_smul, Complex.normSq_ofReal, ← sq, Real.sq_sqrt hs_pos.le]
        have hsucc := wordWeightNorm_succ α m z
        linarith
      have hWw1 : wordWeightNorm α m w1 = 1 - y := by
        have h1 : w1 = ((Real.sqrt (sParam α m) : ℂ)) •
            (fun b => w (Fin.snoc (α := fun _ => Bool) b true)) := rfl
        rw [h1, wordWeightNorm_smul, Complex.normSq_ofReal, ← sq, Real.sq_sqrt hs_pos.le]
        have hsucc := wordWeightNorm_succ α m w
        linarith
      have hx0 : 0 ≤ x := wordWeightNorm_nonneg α m z0
      have hx1 : x ≤ 1 := by linarith [wordWeightNorm_nonneg α m z1]
      have hy0 : 0 ≤ y := wordWeightNorm_nonneg α m w0
      have hy1 : y ≤ 1 := by linarith [wordWeightNorm_nonneg α m w1]
      set a : ℝ := Real.sqrt (x * y)
      set b : ℝ := Real.sqrt ((1 - x) * (1 - y))
      set d : ℝ := Real.sqrt (x * (1 - y))
      set e : ℝ := Real.sqrt ((1 - x) * y)
      have ha0 : 0 ≤ a := Real.sqrt_nonneg _
      have hb0 : 0 ≤ b := Real.sqrt_nonneg _
      have hd0 : 0 ≤ d := Real.sqrt_nonneg _
      have he0 : 0 ≤ e := Real.sqrt_nonneg _
      have ha_sq : a ^ 2 = x * y := Real.sq_sqrt (mul_nonneg hx0 hy0)
      have hb_sq : b ^ 2 = (1 - x) * (1 - y) := Real.sq_sqrt (by nlinarith)
      have hd_sq : d ^ 2 = x * (1 - y) := Real.sq_sqrt (by nlinarith)
      have he_sq : e ^ 2 = (1 - x) * y := Real.sq_sqrt (by nlinarith)
      have hsum_sq : a ^ 2 + b ^ 2 + d ^ 2 + e ^ 2 = 1 := by
        rw [ha_sq, hb_sq, hd_sq, he_sq]; ring
      have ha_le : a ≤ 1 := by nlinarith [ha0, hb_sq, hd_sq, he_sq]
      have hb_le : b ≤ 1 := by nlinarith [hb0, ha_sq, hd_sq, he_sq]
      have hab_eq_de : a * b = d * e := by
        dsimp [a, b, d, e]
        rw [← Real.sqrt_mul (mul_nonneg hx0 hy0), ← Real.sqrt_mul (by nlinarith : 0 ≤ x * (1 - y))]
        congr 1; ring
      have hab_le_de : a * b ≤ (d ^ 2 + e ^ 2) / 2 := by
        rw [hab_eq_de]; nlinarith [sq_nonneg (d - e)]
      have hsc_inv : ((Real.sqrt (sParam α m))⁻¹ : ℂ) * (Real.sqrt (sParam α m) : ℂ) = 1 := by
        norm_cast; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr hs_pos).ne'
      have hz_split : wordCombo m r (j + 1) z =
          vecTensor (wordCombo m r j z0) (blockU m r) +
          ((Real.sqrt (sParam α m))⁻¹ : ℂ) • vecTensor (wordCombo m r j z1) (blockV m r) := by
        rw [wordCombo_succ]
        congr 1
        have hz1' : wordCombo m r j z1 =
            (Real.sqrt (sParam α m) : ℂ) •
              wordCombo m r j (fun b => z (Fin.snoc (α := fun _ => Bool) b true)) :=
          wordCombo_smul m r j _ _
        rw [hz1', vecTensor_smul_left, smul_smul, hsc_inv, one_smul]
      have hw_split : wordCombo m r (j + 1) w =
          vecTensor (wordCombo m r j w0) (blockU m r) +
          ((Real.sqrt (sParam α m))⁻¹ : ℂ) • vecTensor (wordCombo m r j w1) (blockV m r) := by
        rw [wordCombo_succ]
        congr 1
        have hw1' : wordCombo m r j w1 =
            (Real.sqrt (sParam α m) : ℂ) •
              wordCombo m r j (fun b => w (Fin.snoc (α := fun _ => Bool) b true)) :=
          wordCombo_smul m r j _ _
        rw [hw1', vecTensor_smul_left, smul_smul, hsc_inv, one_smul]
      set N₀ : ℕ := blockSize m r * j
      let tailNorm : ((Fin j → Bool) → ℂ) → ((Fin j → Bool) → ℂ) → ℝ := fun u₁ u₂ =>
        ((2 : ℝ)⁻¹ ^ N₀ * ∑ P₀ : PauliString N₀,
          ‖pauliBilinear P₀ (wordCombo m r j u₁) (wordCombo m r j u₂)‖ ^ p) ^ (1 / p)
      have htail_rpow : ∀ u₁ u₂,
          (tailNorm u₁ u₂) ^ p =
            (2 : ℝ)⁻¹ ^ N₀ * ∑ P₀ : PauliString N₀,
              ‖pauliBilinear P₀ (wordCombo m r j u₁) (wordCombo m r j u₂)‖ ^ p := by
        intro u₁ u₂
        dsimp [tailNorm]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      have htail_nn : ∀ u₁ u₂, 0 ≤ tailNorm u₁ u₂ := fun u₁ u₂ =>
        Real.rpow_nonneg (by positivity) _
      have hA_le : tailNorm z0 w0 ≤ a := by
        have hih := (ih z0 w0).1
        have hpow : (tailNorm z0 w0) ^ p ≤ a ^ p := by
          rw [htail_rpow]
          calc (2 : ℝ)⁻¹ ^ N₀ * ∑ P₀ : PauliString N₀,
                ‖pauliBilinear P₀ (wordCombo m r j z0) (wordCombo m r j w0)‖ ^ p
              ≤ (x * y) ^ α := hih
            _ = (a ^ 2) ^ α := by rw [ha_sq]
            _ = a ^ p := by
                rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha0]; norm_cast
        exact le_of_rpow_le_aux hp_pos (htail_nn z0 w0) ha0 hpow
      have hB_le : tailNorm z1 w1 ≤ b := by
        have hih := (ih z1 w1).1
        rw [hWz1, hWw1] at hih
        have hpow : (tailNorm z1 w1) ^ p ≤ b ^ p := by
          rw [htail_rpow]
          calc (2 : ℝ)⁻¹ ^ N₀ * ∑ P₀ : PauliString N₀,
                ‖pauliBilinear P₀ (wordCombo m r j z1) (wordCombo m r j w1)‖ ^ p
              ≤ ((1 - x) * (1 - y)) ^ α := hih
            _ = (b ^ 2) ^ α := by rw [hb_sq]
            _ = b ^ p := by
                rw [← Real.rpow_natCast b 2, ← Real.rpow_mul hb0]; norm_cast
        exact le_of_rpow_le_aux hp_pos (htail_nn z1 w1) hb0 hpow
      have hD_le : tailNorm z0 w1 ≤ d := by
        have hih := (ih z0 w1).1
        rw [hWw1] at hih
        have hpow : (tailNorm z0 w1) ^ p ≤ d ^ p := by
          rw [htail_rpow]
          calc (2 : ℝ)⁻¹ ^ N₀ * ∑ P₀ : PauliString N₀,
                ‖pauliBilinear P₀ (wordCombo m r j z0) (wordCombo m r j w1)‖ ^ p
              ≤ (x * (1 - y)) ^ α := hih
            _ = (d ^ 2) ^ α := by rw [hd_sq]
            _ = d ^ p := by
                rw [← Real.rpow_natCast d 2, ← Real.rpow_mul hd0]; norm_cast
        exact le_of_rpow_le_aux hp_pos (htail_nn z0 w1) hd0 hpow
      have hE_le : tailNorm z1 w0 ≤ e := by
        have hih := (ih z1 w0).1
        rw [hWz1] at hih
        have hpow : (tailNorm z1 w0) ^ p ≤ e ^ p := by
          rw [htail_rpow]
          calc (2 : ℝ)⁻¹ ^ N₀ * ∑ P₀ : PauliString N₀,
                ‖pauliBilinear P₀ (wordCombo m r j z1) (wordCombo m r j w0)‖ ^ p
              ≤ ((1 - x) * y) ^ α := hih
            _ = (e ^ 2) ^ α := by rw [he_sq]
            _ = e ^ p := by
                rw [← Real.rpow_natCast e 2, ← Real.rpow_mul he0]; norm_cast
        exact le_of_rpow_le_aux hp_pos (htail_nn z1 w0) he0 hpow
      let fullSum : ℝ :=
        (2 : ℝ)⁻¹ ^ (blockSize m r * (j + 1)) *
          ∑ P : PauliString (blockSize m r * (j + 1)),
            ‖pauliBilinear P (wordCombo m r (j + 1) z) (wordCombo m r (j + 1) w)‖ ^ p
      have hfull_split : fullSum =
          (2 : ℝ)⁻¹ ^ (blockSize m r) * ∑ F : Pauli1, ∑ Q : PauliString (m + r),
            ((2 : ℝ)⁻¹ ^ N₀ * ∑ P₀ : PauliString N₀,
              ‖pauliBilinear (joinIdx P₀ (joinIdx (fun _ : Fin 1 => F) Q))
                (wordCombo m r (j + 1) z) (wordCombo m r (j + 1) w)‖ ^ p) := by
        dsimp [fullSum]
        have hpow_split : (2 : ℝ)⁻¹ ^ (blockSize m r * (j + 1)) =
            (2 : ℝ)⁻¹ ^ N₀ * (2 : ℝ)⁻¹ ^ (blockSize m r) := by
          rw [← pow_add]; rfl
        rw [hpow_split]
        have heq1 : ∑ P : PauliString (N₀ + blockSize m r),
            ‖pauliBilinear P (wordCombo m r (j + 1) z) (wordCombo m r (j + 1) w)‖ ^ p =
            ∑ P₀ : PauliString N₀, ∑ P₁ : PauliString (blockSize m r),
              ‖pauliBilinear (joinIdx P₀ P₁) (wordCombo m r (j + 1) z)
                (wordCombo m r (j + 1) w)‖ ^ p := by
          rw [Fintype.sum_equiv (splitEquiv N₀ (blockSize m r) Pauli1) _
            (fun pq => ‖pauliBilinear (joinIdx pq.1 pq.2) (wordCombo m r (j + 1) z)
              (wordCombo m r (j + 1) w)‖ ^ p)
            (fun P => by
              have hP : joinIdx ((splitEquiv N₀ (blockSize m r) Pauli1) P).1
                  ((splitEquiv N₀ (blockSize m r) Pauli1) P).2 = P :=
                (splitEquiv N₀ (blockSize m r) Pauli1).symm_apply_apply P
              rw [hP])]
          rw [Fintype.sum_prod_type]
        change ((2 : ℝ)⁻¹ ^ N₀ * (2 : ℝ)⁻¹ ^ (blockSize m r)) *
          ∑ P : PauliString (N₀ + blockSize m r),
            ‖pauliBilinear P (wordCombo m r (j + 1) z) (wordCombo m r (j + 1) w)‖ ^ p = _
        rw [heq1]
        simp_rw [sum_split_one]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (PauliString N₀)))]
        simp_rw [← Finset.mul_sum]
        ring
      have hbil_eval : ∀ (P₀ : PauliString N₀) (F : Pauli1) (Q : PauliString (m + r)),
          pauliBilinear (joinIdx P₀ (joinIdx (fun _ : Fin 1 => F) Q))
            (wordCombo m r (j + 1) z) (wordCombo m r (j + 1) w) =
          pauliBilinear P₀ (wordCombo m r j z0) (wordCombo m r j w0) *
            (pauliBilinear (fun _ => F) ket0 ket0 * pauliBilinear Q (dataTagU m r) (dataTagU m r)) +
          ((Real.sqrt (sParam α m))⁻¹ : ℂ) *
            pauliBilinear P₀ (wordCombo m r j z0) (wordCombo m r j w1) *
            (pauliBilinear (fun _ => F) ket0 ket1 * pauliBilinear Q (dataTagU m r) (dataTagV m r)) +
          ((Real.sqrt (sParam α m))⁻¹ : ℂ) *
            pauliBilinear P₀ (wordCombo m r j z1) (wordCombo m r j w0) *
            (pauliBilinear (fun _ => F) ket1 ket0 * pauliBilinear Q (dataTagV m r) (dataTagU m r)) +
          ((sParam α m)⁻¹ : ℂ) *
            pauliBilinear P₀ (wordCombo m r j z1) (wordCombo m r j w1) *
            (pauliBilinear (fun _ => F) ket1 ket1 * pauliBilinear Q (dataTagV m r) (dataTagV m r)) := by
        intro P₀ F Q
        rw [hz_split, hw_split, pauliBilinear_add_left, pauliBilinear_add_right,
          pauliBilinear_add_right, pauliBilinear_smul_left, pauliBilinear_smul_left,
          pauliBilinear_smul_right, pauliBilinear_smul_right]
        simp only [pauliBilinear_vecTensor_joinIdx, blockU, blockV]
        have hstar_s : star (((Real.sqrt (sParam α m))⁻¹ : ℂ)) = ((Real.sqrt (sParam α m))⁻¹ : ℂ) := by
          rw [show ((Real.sqrt (sParam α m))⁻¹ : ℂ) = (((Real.sqrt (sParam α m))⁻¹ : ℝ) : ℂ) by
            push_cast; rfl, Complex.star_def, Complex.conj_ofReal]
        have hmul_s : ((Real.sqrt (sParam α m))⁻¹ : ℂ) * ((Real.sqrt (sParam α m))⁻¹ : ℂ) =
            ((sParam α m)⁻¹ : ℂ) := by
          rw [show ((Real.sqrt (sParam α m))⁻¹ : ℂ) = (((Real.sqrt (sParam α m))⁻¹ : ℝ) : ℂ) by
            push_cast; rfl, show ((sParam α m)⁻¹ : ℂ) = (((sParam α m)⁻¹ : ℝ) : ℂ) by
            push_cast; rfl]
          norm_cast
          rw [← mul_inv, Real.mul_self_sqrt hs_pos.le]
        rw [hstar_s]
        linear_combination
          pauliBilinear P₀ (wordCombo m r j z1) (wordCombo m r j w1) *
            (pauliBilinear (fun _ => F) ket1 ket1 * pauliBilinear Q (dataTagV m r) (dataTagV m r)) *
            hmul_s
      have hflag_split : ∀ g : Pauli1 → ℝ,
          ∑ F : Pauli1, g F = (g .I + g .Z) + (g .X + g .Y) := by
        intro g
        rw [show (Finset.univ : Finset Pauli1) = {.I, .Z, .X, .Y} by decide]
        simp [add_assoc]
      let flagTerm : Pauli1 → ℝ := fun F =>
        ∑ Q : PauliString (m + r),
          ((2 : ℝ)⁻¹ ^ N₀ * ∑ P₀ : PauliString N₀,
            ‖pauliBilinear (joinIdx P₀ (joinIdx (fun _ : Fin 1 => F) Q))
              (wordCombo m r (j + 1) z) (wordCombo m r (j + 1) w)‖ ^ p)
      have hdiag_bound : ∀ F : Pauli1, F = .I ∨ F = .Z →
          (2 : ℝ)⁻¹ ^ (m + r) * flagTerm F ≤
            (tailNorm z0 w0) ^ p + (tailNorm z1 w1) ^ p +
            (2 : ℝ) ^ (-(m + r : ℝ)) * hpConst α * (sParam α m) ^ (-p) * a * b := by
        intro F hF
        have hF00 : ‖pauliBilinear (fun _ => F) ket0 ket0‖ = 1 := by
          rcases hF with rfl | rfl <;> simp [pauliBilinear_ket0_ket0]
        have hF11 : ‖pauliBilinear (fun _ => F) ket1 ket1‖ = 1 := by
          rcases hF with rfl | rfl <;> simp [pauliBilinear_one, ket1, pauli1Mat]
        have hF01 : pauliBilinear (fun _ => F) ket0 ket1 = 0 := by
          rcases hF with rfl | rfl <;> simp [pauliBilinear_one, ket0, ket1, pauli1Mat]
        have hF10 : pauliBilinear (fun _ => F) ket1 ket0 = 0 := by
          rcases hF with rfl | rfl <;> simp [pauliBilinear_one, ket0, ket1, pauli1Mat]
        have hQ_ne : ∀ Q : PauliString (m + r), Q ≠ pauliId (m + r) →
            (2 : ℝ)⁻¹ ^ N₀ * ∑ P₀ : PauliString N₀,
              ‖pauliBilinear (joinIdx P₀ (joinIdx (fun _ : Fin 1 => F) Q))
                (wordCombo m r (j + 1) z) (wordCombo m r (j + 1) w)‖ ^ p =
            ‖pauliBilinear Q (dataTagU m r) (dataTagU m r)‖ ^ p * (tailNorm z0 w0) ^ p +
            (sParam α m) ^ (-p) * ‖pauliBilinear Q (dataTagV m r) (dataTagV m r)‖ ^ p *
              (tailNorm z1 w1) ^ p := by
          intro Q hQ
          rcases dataTag_disjoint_support Q hQ with hU0 | hV0
          · have hsnorm : ‖((sParam α m)⁻¹ : ℂ)‖ = (sParam α m)⁻¹ := by
              rw [show ((sParam α m)⁻¹ : ℂ) = (((sParam α m)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
                Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            have hterm : ∀ P₀ : PauliString N₀,
                ‖pauliBilinear (joinIdx P₀ (joinIdx (fun _ : Fin 1 => F) Q))
                  (wordCombo m r (j + 1) z) (wordCombo m r (j + 1) w)‖ ^ p =
                (sParam α m) ^ (-p) * ‖pauliBilinear Q (dataTagV m r) (dataTagV m r)‖ ^ p *
                  ‖pauliBilinear P₀ (wordCombo m r j z1) (wordCombo m r j w1)‖ ^ p := by
              intro P₀
              rw [hbil_eval, hF01, hF10, hU0]
              simp only [zero_mul, mul_zero, add_zero, zero_add, norm_mul, hF11, one_mul, hsnorm]
              rw [Real.mul_rpow (by positivity) (norm_nonneg _),
                Real.mul_rpow (by positivity) (norm_nonneg _),
                Real.inv_rpow hs_pos.le, ← Real.rpow_neg hs_pos.le]
              ring
            simp_rw [hterm, ← Finset.mul_sum]
            rw [hU0, norm_zero, Real.zero_rpow hp_pos.ne', zero_mul, zero_add, htail_rpow]
            ring
          · have hterm : ∀ P₀ : PauliString N₀,
                ‖pauliBilinear (joinIdx P₀ (joinIdx (fun _ : Fin 1 => F) Q))
                  (wordCombo m r (j + 1) z) (wordCombo m r (j + 1) w)‖ ^ p =
                ‖pauliBilinear Q (dataTagU m r) (dataTagU m r)‖ ^ p *
                  ‖pauliBilinear P₀ (wordCombo m r j z0) (wordCombo m r j w0)‖ ^ p := by
              intro P₀
              rw [hbil_eval, hF01, hF10, hV0]
              simp only [zero_mul, mul_zero, add_zero, norm_mul, hF00, one_mul]
              rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]; ring
            simp_rw [hterm, ← Finset.mul_sum]
            rw [hV0, norm_zero, Real.zero_rpow hp_pos.ne', mul_zero, zero_mul, add_zero, htail_rpow]
            ring
        have hQ_id : (2 : ℝ)⁻¹ ^ N₀ * ∑ P₀ : PauliString N₀,
            ‖pauliBilinear (joinIdx P₀ (joinIdx (fun _ : Fin 1 => F) (pauliId (m + r))))
              (wordCombo m r (j + 1) z) (wordCombo m r (j + 1) w)‖ ^ p ≤
            (tailNorm z0 w0 + (sParam α m)⁻¹ * tailNorm z1 w1) ^ p := by
          have hpt : ∀ P₀ : PauliString N₀,
              ‖pauliBilinear (joinIdx P₀ (joinIdx (fun _ : Fin 1 => F) (pauliId (m + r))))
                (wordCombo m r (j + 1) z) (wordCombo m r (j + 1) w)‖ ≤
              ‖pauliBilinear P₀ (wordCombo m r j z0) (wordCombo m r j w0)‖ +
              (sParam α m)⁻¹ * ‖pauliBilinear P₀ (wordCombo m r j z1) (wordCombo m r j w1)‖ := by
            intro P₀
            rw [hbil_eval, hF01, hF10, pauliBilinear_dataTagU_id, pauliBilinear_dataTagV_id]
            simp only [zero_mul, mul_zero, add_zero, mul_one]
            calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
              _ = _ := by
                simp only [norm_mul, hF00, hF11, mul_one,
                  show ‖((sParam α m)⁻¹ : ℂ)‖ = (sParam α m)⁻¹ by
                    rw [show ((sParam α m)⁻¹ : ℂ) = (((sParam α m)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
                      Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
          have h1 : (2 : ℝ)⁻¹ ^ N₀ * ∑ P₀ : PauliString N₀,
              ‖pauliBilinear (joinIdx P₀ (joinIdx (fun _ : Fin 1 => F) (pauliId (m + r))))
                (wordCombo m r (j + 1) z) (wordCombo m r (j + 1) w)‖ ^ p ≤
              (2 : ℝ)⁻¹ ^ N₀ * ∑ P₀ : PauliString N₀,
                (‖pauliBilinear P₀ (wordCombo m r j z0) (wordCombo m r j w0)‖ +
                 (sParam α m)⁻¹ * ‖pauliBilinear P₀ (wordCombo m r j z1) (wordCombo m r j w1)‖) ^ p :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun P₀ _ =>
              Real.rpow_le_rpow (norm_nonneg _) (hpt P₀) hp_pos.le) (by positivity)
          have hmink := finset_minkowski_rpow Finset.univ (p := p) (by linarith)
            (f := fun P₀ => ((2 : ℝ)⁻¹ ^ N₀) ^ (1 / p) *
              ‖pauliBilinear P₀ (wordCombo m r j z0) (wordCombo m r j w0)‖)
            (g := fun P₀ => ((2 : ℝ)⁻¹ ^ N₀) ^ (1 / p) * ((sParam α m)⁻¹ *
              ‖pauliBilinear P₀ (wordCombo m r j z1) (wordCombo m r j w1)‖))
            (fun _ _ => by positivity) (fun _ _ => by positivity)
          have hscale : ∀ u : PauliString N₀ → ℝ, (∀ P₀, 0 ≤ u P₀) →
              ∑ P₀ : PauliString N₀, (((2 : ℝ)⁻¹ ^ N₀) ^ (1 / p) * u P₀) ^ p =
                (2 : ℝ)⁻¹ ^ N₀ * ∑ P₀ : PauliString N₀, (u P₀) ^ p := by
            intro u hu
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun P₀ _ => ?_
            rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (hu P₀),
              ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ N₀),
              one_div_mul_cancel hp_pos.ne', Real.rpow_one]
          have h2 : ((2 : ℝ)⁻¹ ^ N₀ * ∑ P₀ : PauliString N₀,
              (‖pauliBilinear P₀ (wordCombo m r j z0) (wordCombo m r j w0)‖ +
               (sParam α m)⁻¹ * ‖pauliBilinear P₀ (wordCombo m r j z1) (wordCombo m r j w1)‖) ^ p) ^
              (1 / p) ≤ tailNorm z0 w0 + (sParam α m)⁻¹ * tailNorm z1 w1 := by
            have hlhs : ∑ P₀ : PauliString N₀,
                (((2 : ℝ)⁻¹ ^ N₀) ^ (1 / p) *
                  ‖pauliBilinear P₀ (wordCombo m r j z0) (wordCombo m r j w0)‖ +
                 ((2 : ℝ)⁻¹ ^ N₀) ^ (1 / p) * ((sParam α m)⁻¹ *
                  ‖pauliBilinear P₀ (wordCombo m r j z1) (wordCombo m r j w1)‖)) ^ p =
                (2 : ℝ)⁻¹ ^ N₀ * ∑ P₀ : PauliString N₀,
                  (‖pauliBilinear P₀ (wordCombo m r j z0) (wordCombo m r j w0)‖ +
                   (sParam α m)⁻¹ *
                    ‖pauliBilinear P₀ (wordCombo m r j z1) (wordCombo m r j w1)‖) ^ p := by
              rw [← hscale _ (fun P₀ => by positivity)]
              refine Finset.sum_congr rfl fun P₀ _ => by congr 1; ring
            rw [← hlhs]
            refine hmink.trans (le_of_eq ?_)
            congr 1
            · rw [hscale _ (fun _ => norm_nonneg _)]
            · rw [hscale _ (fun _ => by positivity)]
              simp_rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ (sParam α m)⁻¹) (norm_nonneg _),
                ← Finset.mul_sum]
              rw [← mul_assoc, mul_comm ((2 : ℝ)⁻¹ ^ N₀), mul_assoc,
                Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (sParam α m)⁻¹),
                mul_one_div_cancel hp_pos.ne', Real.rpow_one]
          exact h1.trans (by
            have := Real.rpow_le_rpow (by positivity) h2 hp_pos.le
            rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne',
              Real.rpow_one] at this)
        have hexcess : (tailNorm z0 w0 + (sParam α m)⁻¹ * tailNorm z1 w1) ^ p -
            (tailNorm z0 w0) ^ p - ((sParam α m)⁻¹ * tailNorm z1 w1) ^ p ≤
            hpConst α * (sParam α m) ^ (-p) * a * b := by
          have h1 := mixed_diff_rpow_mono (p := p) (A₁ := tailNorm z0 w0) (A₂ := a)
            (D₁ := (sParam α m)⁻¹ * tailNorm z1 w1) (D₂ := (sParam α m)⁻¹ * b) (by linarith)
            (htail_nn z0 w0) hA_le (mul_nonneg (inv_nonneg.mpr hs_pos.le) (htail_nn z1 w1))
            (mul_le_mul_of_nonneg_left hB_le (inv_nonneg.mpr hs_pos.le))
          have h2 := mixed_diff_rpow_le (p := p) (A := a) (D := (sParam α m)⁻¹ * b)
            (by linarith) ha0 (mul_nonneg (inv_nonneg.mpr hs_pos.le) hb0)
          have hsum_le : a + (sParam α m)⁻¹ * b ≤ 2 * (sParam α m)⁻¹ := by
            have hinv1 : (1 : ℝ) ≤ (sParam α m)⁻¹ := one_le_inv₀ hs_pos |>.mpr hs_le
            nlinarith
          have hpow_le : (a + (sParam α m)⁻¹ * b) ^ (p - 2) ≤
              (2 : ℝ) ^ (p - 2) * (sParam α m) ^ (2 - p) := by
            calc (a + (sParam α m)⁻¹ * b) ^ (p - 2)
                ≤ (2 * (sParam α m)⁻¹) ^ (p - 2) :=
                  Real.rpow_le_rpow (by positivity) hsum_le (by linarith)
              _ = (2 : ℝ) ^ (p - 2) * ((sParam α m)⁻¹) ^ (p - 2) :=
                  Real.mul_rpow (by norm_num) (by positivity)
              _ = (2 : ℝ) ^ (p - 2) * (sParam α m) ^ (2 - p) := by
                  rw [Real.inv_rpow hs_pos.le, ← Real.rpow_neg hs_pos.le]; congr 2; ring
          have hs_step : (sParam α m) ^ (2 - p) * (sParam α m)⁻¹ ≤ (sParam α m) ^ (-p) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hs_pos]
            exact Real.rpow_le_rpow_of_exponent_ge hs_pos hs_le (by linarith)
          refine (h1.trans h2).trans ?_
          unfold hpConst
          have hp1 : 0 ≤ p - 1 := by linarith
          calc p * (p - 1) * (a + (sParam α m)⁻¹ * b) ^ (p - 2) * a * ((sParam α m)⁻¹ * b)
              ≤ p * (p - 1) * ((2 : ℝ) ^ (p - 2) * (sParam α m) ^ (2 - p)) * a *
                  ((sParam α m)⁻¹ * b) := by
                have hnn : 0 ≤ p * (p - 1) * a * ((sParam α m)⁻¹ * b) := by positivity
                nlinarith
            _ = (p * (p - 1) * (2 : ℝ) ^ (p - 2) * a * b) *
                  ((sParam α m) ^ (2 - p) * (sParam α m)⁻¹) := by ring
            _ ≤ (p * (p - 1) * (2 : ℝ) ^ (p - 2) * a * b) * (sParam α m) ^ (-p) :=
                mul_le_mul_of_nonneg_left hs_step (by positivity)
            _ = p * (p - 1) * (2 : ℝ) ^ (p - 2) * (sParam α m) ^ (-p) * a * b := by ring
        have hsum_all : flagTerm F ≤
            (∑ Q : PauliString (m + r), ‖pauliBilinear Q (dataTagU m r) (dataTagU m r)‖ ^ p) *
              (tailNorm z0 w0) ^ p +
            (sParam α m) ^ (-p) *
              (∑ Q : PauliString (m + r), ‖pauliBilinear Q (dataTagV m r) (dataTagV m r)‖ ^ p) *
              (tailNorm z1 w1) ^ p +
            hpConst α * (sParam α m) ^ (-p) * a * b := by
          dsimp [flagTerm]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (pauliId (m + r)))]
          have herase : ∑ Q ∈ Finset.univ.erase (pauliId (m + r)),
              ((2 : ℝ)⁻¹ ^ N₀ * ∑ P₀ : PauliString N₀,
                ‖pauliBilinear (joinIdx P₀ (joinIdx (fun _ : Fin 1 => F) Q))
                  (wordCombo m r (j + 1) z) (wordCombo m r (j + 1) w)‖ ^ p) =
              (∑ Q ∈ Finset.univ.erase (pauliId (m + r)),
                ‖pauliBilinear Q (dataTagU m r) (dataTagU m r)‖ ^ p) * (tailNorm z0 w0) ^ p +
              (sParam α m) ^ (-p) *
                (∑ Q ∈ Finset.univ.erase (pauliId (m + r)),
                  ‖pauliBilinear Q (dataTagV m r) (dataTagV m r)‖ ^ p) * (tailNorm z1 w1) ^ p := by
            rw [Finset.sum_congr rfl (fun Q hQ => hQ_ne Q (Finset.ne_of_mem_erase hQ)),
              Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
          rw [herase]
          have hU_split : ∑ Q : PauliString (m + r),
              ‖pauliBilinear Q (dataTagU m r) (dataTagU m r)‖ ^ p =
              1 + ∑ Q ∈ Finset.univ.erase (pauliId (m + r)),
                ‖pauliBilinear Q (dataTagU m r) (dataTagU m r)‖ ^ p := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (pauliId (m + r))),
              pauliBilinear_dataTagU_id, norm_one, Real.one_rpow]
          have hV_split : ∑ Q : PauliString (m + r),
              ‖pauliBilinear Q (dataTagV m r) (dataTagV m r)‖ ^ p =
              1 + ∑ Q ∈ Finset.univ.erase (pauliId (m + r)),
                ‖pauliBilinear Q (dataTagV m r) (dataTagV m r)‖ ^ p := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (pauliId (m + r))),
              pauliBilinear_dataTagV_id, norm_one, Real.one_rpow]
          rw [hU_split, hV_split]
          have hsp : ((sParam α m)⁻¹ * tailNorm z1 w1) ^ p =
              (sParam α m) ^ (-p) * (tailNorm z1 w1) ^ p := by
            rw [Real.mul_rpow (by positivity) (htail_nn z1 w1),
              Real.inv_rpow hs_pos.le, ← Real.rpow_neg hs_pos.le]
          linarith
        have hU_tot : (2 : ℝ)⁻¹ ^ (m + r) *
            ∑ Q : PauliString (m + r), ‖pauliBilinear Q (dataTagU m r) (dataTagU m r)‖ ^ p = 1 :=
          pauliPowerSum_dataTagU hα m r
        have hV_tot : (2 : ℝ)⁻¹ ^ (m + r) *
            ∑ Q : PauliString (m + r), ‖pauliBilinear Q (dataTagV m r) (dataTagV m r)‖ ^ p =
            cParam α m :=
          pauliPowerSum_dataTagV hα m r
        have hsc : (sParam α m) ^ (-p) * cParam α m = 1 := by
          rw [← sParam_rpow_two_mul hα m, ← Real.rpow_add hs_pos, neg_add_cancel, Real.rpow_zero]
        have h2mr : (2 : ℝ)⁻¹ ^ (m + r) = (2 : ℝ) ^ (-(m + r : ℝ)) := by
          rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]; norm_cast
        calc (2 : ℝ)⁻¹ ^ (m + r) * flagTerm F
            ≤ (2 : ℝ)⁻¹ ^ (m + r) * (
                (∑ Q : PauliString (m + r), ‖pauliBilinear Q (dataTagU m r) (dataTagU m r)‖ ^ p) *
                  (tailNorm z0 w0) ^ p +
                (sParam α m) ^ (-p) *
                  (∑ Q : PauliString (m + r), ‖pauliBilinear Q (dataTagV m r) (dataTagV m r)‖ ^ p) *
                  (tailNorm z1 w1) ^ p +
                hpConst α * (sParam α m) ^ (-p) * a * b) :=
              mul_le_mul_of_nonneg_left hsum_all (by positivity)
          _ = ((2 : ℝ)⁻¹ ^ (m + r) *
                ∑ Q : PauliString (m + r), ‖pauliBilinear Q (dataTagU m r) (dataTagU m r)‖ ^ p) *
                (tailNorm z0 w0) ^ p +
              ((sParam α m) ^ (-p) * ((2 : ℝ)⁻¹ ^ (m + r) *
                ∑ Q : PauliString (m + r), ‖pauliBilinear Q (dataTagV m r) (dataTagV m r)‖ ^ p)) *
                (tailNorm z1 w1) ^ p +
              (2 : ℝ)⁻¹ ^ (m + r) * (hpConst α * (sParam α m) ^ (-p) * a * b) := by ring
          _ = (tailNorm z0 w0) ^ p + (tailNorm z1 w1) ^ p +
              (2 : ℝ) ^ (-(m + r : ℝ)) * hpConst α * (sParam α m) ^ (-p) * a * b := by
              rw [hU_tot, hV_tot, hsc, one_mul, one_mul, h2mr]; ring
      have hoff_bound : ∀ F : Pauli1, F = .X ∨ F = .Y →
          (2 : ℝ)⁻¹ ^ (m + r) * flagTerm F ≤
            (2 : ℝ) ^ ((1 - α) * (m + r : ℝ)) * (sParam α m) ^ (-α) * (d + e) ^ p := by
        intro F hF
        have hF00 : pauliBilinear (fun _ => F) ket0 ket0 = 0 := by
          rcases hF with rfl | rfl <;> simp [pauliBilinear_ket0_ket0]
        have hF11 : pauliBilinear (fun _ => F) ket1 ket1 = 0 := by
          rcases hF with rfl | rfl <;> simp [pauliBilinear_one, ket1, pauli1Mat]
        have hF01 : ‖pauliBilinear (fun _ => F) ket0 ket1‖ = 1 := by
          rcases hF with rfl | rfl <;> simp [pauliBilinear_one, ket0, ket1, pauli1Mat]
        have hF10 : ‖pauliBilinear (fun _ => F) ket1 ket0‖ = 1 := by
          rcases hF with rfl | rfl <;> simp [pauliBilinear_one, ket0, ket1, pauli1Mat]
        set μ : ℝ := (1 / Real.sqrt 2) ^ (m + r) * (Real.sqrt (sParam α m))⁻¹
        have hμ_nn : 0 ≤ μ := by positivity
        have hQ_bound : ∀ Q : PauliString (m + r),
            (2 : ℝ)⁻¹ ^ N₀ * ∑ P₀ : PauliString N₀,
              ‖pauliBilinear (joinIdx P₀ (joinIdx (fun _ : Fin 1 => F) Q))
                (wordCombo m r (j + 1) z) (wordCombo m r (j + 1) w)‖ ^ p ≤
            μ ^ p * (d + e) ^ p := by
          intro Q
          have hpt : ∀ P₀ : PauliString N₀,
              ‖pauliBilinear (joinIdx P₀ (joinIdx (fun _ : Fin 1 => F) Q))
                (wordCombo m r (j + 1) z) (wordCombo m r (j + 1) w)‖ ≤
              μ * (‖pauliBilinear P₀ (wordCombo m r j z0) (wordCombo m r j w1)‖ +
                   ‖pauliBilinear P₀ (wordCombo m r j z1) (wordCombo m r j w0)‖) := by
            intro P₀
            rw [hbil_eval, hF00, hF11]
            simp only [zero_mul, mul_zero, add_zero, zero_add]
            have hsr : ‖((Real.sqrt (sParam α m))⁻¹ : ℂ)‖ = (Real.sqrt (sParam α m))⁻¹ := by
              rw [show ((Real.sqrt (sParam α m))⁻¹ : ℂ) = (((Real.sqrt (sParam α m))⁻¹ : ℝ) : ℂ) by
                push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
              _ = _ := by
                simp only [norm_mul, hF01, hF10, one_mul, hsr,
                  norm_pauliBilinear_dataTag_cross, norm_pauliBilinear_dataTag_cross']
                dsimp [μ]; ring
          have h1 : (2 : ℝ)⁻¹ ^ N₀ * ∑ P₀ : PauliString N₀,
              ‖pauliBilinear (joinIdx P₀ (joinIdx (fun _ : Fin 1 => F) Q))
                (wordCombo m r (j + 1) z) (wordCombo m r (j + 1) w)‖ ^ p ≤
              μ ^ p * ((2 : ℝ)⁻¹ ^ N₀ * ∑ P₀ : PauliString N₀,
                (‖pauliBilinear P₀ (wordCombo m r j z0) (wordCombo m r j w1)‖ +
                 ‖pauliBilinear P₀ (wordCombo m r j z1) (wordCombo m r j w0)‖) ^ p) := by
            have hsum_le : ∑ P₀ : PauliString N₀,
                ‖pauliBilinear (joinIdx P₀ (joinIdx (fun _ : Fin 1 => F) Q))
                  (wordCombo m r (j + 1) z) (wordCombo m r (j + 1) w)‖ ^ p ≤
                ∑ P₀ : PauliString N₀,
                  (μ * (‖pauliBilinear P₀ (wordCombo m r j z0) (wordCombo m r j w1)‖ +
                   ‖pauliBilinear P₀ (wordCombo m r j z1) (wordCombo m r j w0)‖)) ^ p :=
              Finset.sum_le_sum fun P₀ _ => Real.rpow_le_rpow (norm_nonneg _) (hpt P₀) hp_pos.le
            have := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ N₀)
            refine this.trans (le_of_eq ?_)
            have hfac : ∀ P₀ : PauliString N₀,
                (μ * (‖pauliBilinear P₀ (wordCombo m r j z0) (wordCombo m r j w1)‖ +
                  ‖pauliBilinear P₀ (wordCombo m r j z1) (wordCombo m r j w0)‖)) ^ p =
                μ ^ p * (‖pauliBilinear P₀ (wordCombo m r j z0) (wordCombo m r j w1)‖ +
                  ‖pauliBilinear P₀ (wordCombo m r j z1) (wordCombo m r j w0)‖) ^ p := fun P₀ =>
              Real.mul_rpow hμ_nn (by positivity)
            simp_rw [hfac, ← Finset.mul_sum]; ring
          have hmink := finset_minkowski_rpow Finset.univ (p := p) (by linarith)
            (f := fun P₀ => ((2 : ℝ)⁻¹ ^ N₀) ^ (1 / p) *
              ‖pauliBilinear P₀ (wordCombo m r j z0) (wordCombo m r j w1)‖)
            (g := fun P₀ => ((2 : ℝ)⁻¹ ^ N₀) ^ (1 / p) *
              ‖pauliBilinear P₀ (wordCombo m r j z1) (wordCombo m r j w0)‖)
            (fun _ _ => by positivity) (fun _ _ => by positivity)
          have hscale : ∀ u : PauliString N₀ → ℝ, (∀ P₀, 0 ≤ u P₀) →
              ∑ P₀ : PauliString N₀, (((2 : ℝ)⁻¹ ^ N₀) ^ (1 / p) * u P₀) ^ p =
                (2 : ℝ)⁻¹ ^ N₀ * ∑ P₀ : PauliString N₀, (u P₀) ^ p := by
            intro u hu
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun P₀ _ => ?_
            rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (hu P₀),
              ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ N₀),
              one_div_mul_cancel hp_pos.ne', Real.rpow_one]
          have h2 : ((2 : ℝ)⁻¹ ^ N₀ * ∑ P₀ : PauliString N₀,
              (‖pauliBilinear P₀ (wordCombo m r j z0) (wordCombo m r j w1)‖ +
               ‖pauliBilinear P₀ (wordCombo m r j z1) (wordCombo m r j w0)‖) ^ p) ^ (1 / p) ≤
              d + e := by
            have hlhs : ∑ P₀ : PauliString N₀,
                (((2 : ℝ)⁻¹ ^ N₀) ^ (1 / p) *
                  ‖pauliBilinear P₀ (wordCombo m r j z0) (wordCombo m r j w1)‖ +
                 ((2 : ℝ)⁻¹ ^ N₀) ^ (1 / p) *
                  ‖pauliBilinear P₀ (wordCombo m r j z1) (wordCombo m r j w0)‖) ^ p =
                (2 : ℝ)⁻¹ ^ N₀ * ∑ P₀ : PauliString N₀,
                  (‖pauliBilinear P₀ (wordCombo m r j z0) (wordCombo m r j w1)‖ +
                   ‖pauliBilinear P₀ (wordCombo m r j z1) (wordCombo m r j w0)‖) ^ p := by
              rw [← hscale _ (fun P₀ => by positivity)]
              refine Finset.sum_congr rfl fun P₀ _ => by congr 1; ring
            rw [← hlhs]
            refine hmink.trans ?_
            rw [hscale _ (fun _ => norm_nonneg _), hscale _ (fun _ => norm_nonneg _)]
            exact add_le_add hD_le hE_le
          have h2p : (2 : ℝ)⁻¹ ^ N₀ * ∑ P₀ : PauliString N₀,
              (‖pauliBilinear P₀ (wordCombo m r j z0) (wordCombo m r j w1)‖ +
               ‖pauliBilinear P₀ (wordCombo m r j z1) (wordCombo m r j w0)‖) ^ p ≤
              (d + e) ^ p := by
            have := Real.rpow_le_rpow (by positivity) h2 hp_pos.le
            rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne',
              Real.rpow_one] at this
          exact h1.trans (mul_le_mul_of_nonneg_left h2p (by positivity))
        have hsumQ : flagTerm F ≤ (4 : ℝ) ^ (m + r) * (μ ^ p * (d + e) ^ p) := by
          dsimp [flagTerm]
          calc ∑ Q : PauliString (m + r), _
              ≤ ∑ _Q : PauliString (m + r), (μ ^ p * (d + e) ^ p) :=
                Finset.sum_le_sum fun Q _ => hQ_bound Q
            _ = (Fintype.card (PauliString (m + r)) : ℝ) * (μ ^ p * (d + e) ^ p) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            _ = (4 : ℝ) ^ (m + r) * (μ ^ p * (d + e) ^ p) := by
                rw [Fintype.card_fun, Fintype.card_fin,
                  show Fintype.card Pauli1 = 4 by decide]; norm_cast
        have hcoeff : (2 : ℝ)⁻¹ ^ (m + r) * ((4 : ℝ) ^ (m + r) * μ ^ p) =
            (2 : ℝ) ^ ((1 - α) * (m + r : ℝ)) * (sParam α m) ^ (-α) := by
          dsimp [μ]
          rw [Real.mul_rpow (by positivity) (by positivity)]
          have h1 : ((1 / Real.sqrt 2) ^ (m + r)) ^ p = (2 : ℝ) ^ (-α * (m + r : ℝ)) := by
            rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; push_cast; dsimp [p]; ring
          have h2 : ((Real.sqrt (sParam α m))⁻¹) ^ p = (sParam α m) ^ (-α) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs_pos.le, ← Real.rpow_mul hs_pos.le]
            congr 1; dsimp [p]; ring
          have h3 : (2 : ℝ)⁻¹ ^ (m + r) * (4 : ℝ) ^ (m + r) = (2 : ℝ) ^ (m + r : ℝ) := by
            rw [← mul_pow, show (2 : ℝ)⁻¹ * 4 = 2 by norm_num, ← Real.rpow_natCast]; norm_cast
          rw [h1, h2, ← mul_assoc, h3, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 2; ring
        calc (2 : ℝ)⁻¹ ^ (m + r) * flagTerm F
            ≤ (2 : ℝ)⁻¹ ^ (m + r) * ((4 : ℝ) ^ (m + r) * (μ ^ p * (d + e) ^ p)) :=
              mul_le_mul_of_nonneg_left hsumQ (by positivity)
          _ = ((2 : ℝ)⁻¹ ^ (m + r) * ((4 : ℝ) ^ (m + r) * μ ^ p)) * (d + e) ^ p := by ring
          _ = (2 : ℝ) ^ ((1 - α) * (m + r : ℝ)) * (sParam α m) ^ (-α) * (d + e) ^ p := by
              rw [hcoeff]
      have hfull_le : fullSum ≤
          (tailNorm z0 w0) ^ p + (tailNorm z1 w1) ^ p +
          etaParam α m r * (d ^ 2 + e ^ 2) := by
        have h1 : fullSum =
            (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ (m + r) * flagTerm .I + (2 : ℝ)⁻¹ ^ (m + r) * flagTerm .Z) +
            (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ (m + r) * flagTerm .X + (2 : ℝ)⁻¹ ^ (m + r) * flagTerm .Y) := by
          rw [hfull_split]
          change (2 : ℝ)⁻¹ ^ (1 + (m + r)) * ∑ F : Pauli1, flagTerm F = _
          rw [pow_add, pow_one, hflag_split]
          ring
        rw [h1]
        have hI := hdiag_bound .I (Or.inl rfl)
        have hZ := hdiag_bound .Z (Or.inr rfl)
        have hX := hoff_bound .X (Or.inl rfl)
        have hY := hoff_bound .Y (Or.inr rfl)
        have hde_p : (d + e) ^ p ≤ (2 : ℝ) ^ (p - 1) * (d ^ 2 + e ^ 2) := by
          have hsq_le : (d + e) ^ 2 ≤ 2 * (d ^ 2 + e ^ 2) := by nlinarith [sq_nonneg (d - e)]
          have hde_le1 : d ^ 2 + e ^ 2 ≤ 1 := by nlinarith [ha_sq, hb_sq]
          have hde_nn : 0 ≤ d ^ 2 + e ^ 2 := by positivity
          calc (d + e) ^ p = ((d + e) ^ 2) ^ α := by
                rw [← Real.rpow_natCast (d + e) 2, ← Real.rpow_mul (by positivity)]; norm_cast
            _ ≤ (2 * (d ^ 2 + e ^ 2)) ^ α := Real.rpow_le_rpow (by positivity) hsq_le (by linarith)
            _ = (2 : ℝ) ^ α * (d ^ 2 + e ^ 2) ^ α := Real.mul_rpow (by norm_num) hde_nn
            _ ≤ (2 : ℝ) ^ (p - 1) * (d ^ 2 + e ^ 2) := by
                have h2α : (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (p - 1) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [p]; linarith)
                have hde_pow : (d ^ 2 + e ^ 2) ^ α ≤ d ^ 2 + e ^ 2 := by
                  conv_rhs => rw [← Real.rpow_one (d ^ 2 + e ^ 2)]
                  exact Real.rpow_le_rpow_of_exponent_ge' hde_nn hde_le1 (by linarith) (by linarith)
                exact mul_le_mul h2α hde_pow (by positivity) (by positivity)
        have hterm1 : (2 : ℝ) ^ (-(m + r : ℝ)) * hpConst α * (sParam α m) ^ (-p) * a * b ≤
            (2 : ℝ) ^ (-(m + r : ℝ) - 1) * hpConst α * (sParam α m) ^ (-p) * (d ^ 2 + e ^ 2) := by
          have h2s : (2 : ℝ) ^ (-(m + r : ℝ) - 1) = (2 : ℝ) ^ (-(m + r : ℝ)) / 2 := by
            rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
          rw [h2s]
          have hnn : 0 ≤ (2 : ℝ) ^ (-(m + r : ℝ)) * hpConst α * (sParam α m) ^ (-p) := by
            have := hpConst_pos hα; positivity
          calc (2 : ℝ) ^ (-(m + r : ℝ)) * hpConst α * (sParam α m) ^ (-p) * a * b
              = ((2 : ℝ) ^ (-(m + r : ℝ)) * hpConst α * (sParam α m) ^ (-p)) * (a * b) := by ring
            _ ≤ ((2 : ℝ) ^ (-(m + r : ℝ)) * hpConst α * (sParam α m) ^ (-p)) *
                  ((d ^ 2 + e ^ 2) / 2) := mul_le_mul_of_nonneg_left hab_le_de hnn
            _ = _ := by ring
        have hterm2 : (2 : ℝ) ^ ((1 - α) * (m + r : ℝ)) * (sParam α m) ^ (-α) * (d + e) ^ p ≤
            (2 : ℝ) ^ ((1 - α) * (m + r : ℝ) + p - 1) * (sParam α m) ^ (-α) * (d ^ 2 + e ^ 2) := by
          have h2s : (2 : ℝ) ^ ((1 - α) * (m + r : ℝ) + p - 1) =
              (2 : ℝ) ^ ((1 - α) * (m + r : ℝ)) * (2 : ℝ) ^ (p - 1) := by
            rw [add_sub_assoc, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          rw [h2s]
          have hnn : 0 ≤ (2 : ℝ) ^ ((1 - α) * (m + r : ℝ)) * (sParam α m) ^ (-α) := by positivity
          calc (2 : ℝ) ^ ((1 - α) * (m + r : ℝ)) * (sParam α m) ^ (-α) * (d + e) ^ p
              ≤ (2 : ℝ) ^ ((1 - α) * (m + r : ℝ)) * (sParam α m) ^ (-α) *
                  ((2 : ℝ) ^ (p - 1) * (d ^ 2 + e ^ 2)) :=
                mul_le_mul_of_nonneg_left hde_p hnn
            _ = _ := by ring
        unfold etaParam
        linarith
      have ha_p_le : a ^ p ≤ a ^ 2 := by
        rw [← Real.rpow_two a]
        exact Real.rpow_le_rpow_of_exponent_ge' ha0 ha_le (by norm_num) hp2.le
      have hb_p_le : b ^ p ≤ b ^ 2 := by
        rw [← Real.rpow_two b]
        exact Real.rpow_le_rpow_of_exponent_ge' hb0 hb_le (by norm_num) hp2.le
      have hA_p_le : (tailNorm z0 w0) ^ p ≤ a ^ p :=
        Real.rpow_le_rpow (htail_nn z0 w0) hA_le hp_pos.le
      have hB_p_le : (tailNorm z1 w1) ^ p ≤ b ^ p :=
        Real.rpow_le_rpow (htail_nn z1 w1) hB_le hp_pos.le
      constructor
      · have hde_nn : 0 ≤ d ^ 2 + e ^ 2 := by positivity
        calc fullSum
            ≤ (tailNorm z0 w0) ^ p + (tailNorm z1 w1) ^ p + etaParam α m r * (d ^ 2 + e ^ 2) :=
              hfull_le
          _ ≤ a ^ 2 + b ^ 2 + 1 * (d ^ 2 + e ^ 2) := by nlinarith
          _ = 1 := by linarith [hsum_sq]
      · intro hzw hns
        subst hzw
        by_cases hde_pos : 0 < d ^ 2 + e ^ 2
        · calc fullSum
              ≤ (tailNorm z0 z0) ^ p + (tailNorm z1 z1) ^ p + etaParam α m r * (d ^ 2 + e ^ 2) :=
                hfull_le
            _ < a ^ 2 + b ^ 2 + 1 * (d ^ 2 + e ^ 2) := by nlinarith
            _ = 1 := by linarith [hsum_sq]
        · have hde_zero : d ^ 2 + e ^ 2 = 0 := le_antisymm (not_lt.mp hde_pos) (by positivity)
          have hxy : x * (1 - x) = 0 := by
            have : x * (1 - x) + (1 - x) * x = 0 := by rw [← hd_sq, ← he_sq]; exact hde_zero
            linarith
          rcases mul_eq_zero.mp hxy with hx_zero | hx_one
          · have hz0_zero : z0 = 0 := (wordWeightNorm_eq_zero_iff α m z0).mp hx_zero
            have hz1_ne : z1 ≠ 0 := by
              intro h
              have := (wordWeightNorm_eq_zero_iff α m z1).mpr h
              linarith [hWz1]
            have hz1_ns : ¬ SupportedOnSingleWord z1 := by
              intro ⟨b₀, hb₀⟩
              apply hns
              refine ⟨Fin.snoc (α := fun _ => Bool) b₀ true, fun c hc => ?_⟩
              by_cases hclast : c (Fin.last j) = true
              · have hc_pref : (fun i : Fin j => c i.castSucc) ≠ b₀ := by
                  intro heq; apply hc
                  funext i
                  refine Fin.lastCases ?_ ?_ i
                  · simp [hclast]
                  · intro k; simp [congrFun heq k]
                have hzero := hb₀ _ hc_pref
                dsimp [z1] at hzero
                have hc_eq : Fin.snoc (α := fun _ => Bool) (fun i : Fin j => c i.castSucc) true = c := by
                  funext i; refine Fin.lastCases (by simp [hclast]) (fun k => by simp) i
                rw [hc_eq] at hzero
                exact (mul_eq_zero.mp hzero).resolve_left (by
                  exact_mod_cast (Real.sqrt_pos.mpr hs_pos).ne')
              · have hcf : c (Fin.last j) = false := Bool.eq_false_iff.mpr hclast
                have hc_eq : Fin.snoc (α := fun _ => Bool) (fun i : Fin j => c i.castSucc) false = c := by
                  funext i; refine Fin.lastCases (by simp [hcf]) (fun k => by simp) i
                have := congrFun hz0_zero (fun i : Fin j => c i.castSucc)
                dsimp [z0] at this; rwa [hc_eq] at this
            have hstrict := (ih z1 z1).2 rfl hz1_ne hz1_ns
            rw [hWz1, hx_zero, sub_zero, Real.one_rpow] at hstrict
            have hA0 : tailNorm z0 z0 = 0 := by
              have hle : tailNorm z0 z0 ≤ 0 := by simpa [a, hx_zero] using hA_le
              exact le_antisymm hle (htail_nn z0 z0)
            calc fullSum
                ≤ (tailNorm z0 z0) ^ p + (tailNorm z1 z1) ^ p + etaParam α m r * (d ^ 2 + e ^ 2) :=
                  hfull_le
              _ = (tailNorm z1 z1) ^ p := by
                  rw [hA0, Real.zero_rpow hp_pos.ne', hde_zero]; ring
              _ < 1 := by rwa [htail_rpow]
          · have hx_eq1 : x = 1 := by linarith
            have hz1_zero : z1 = 0 := (wordWeightNorm_eq_zero_iff α m z1).mp (by linarith [hWz1])
            have hz0_ne : z0 ≠ 0 := by
              intro h
              have := (wordWeightNorm_eq_zero_iff α m z0).mpr h
              linarith
            have hz0_ns : ¬ SupportedOnSingleWord z0 := by
              intro ⟨b₀, hb₀⟩
              apply hns
              refine ⟨Fin.snoc (α := fun _ => Bool) b₀ false, fun c hc => ?_⟩
              by_cases hclast : c (Fin.last j) = false
              · have hc_pref : (fun i : Fin j => c i.castSucc) ≠ b₀ := by
                  intro heq; apply hc
                  funext i
                  refine Fin.lastCases ?_ ?_ i
                  · simp [hclast]
                  · intro k; simp [congrFun heq k]
                have hzero := hb₀ _ hc_pref
                dsimp [z0] at hzero
                have hc_eq : Fin.snoc (α := fun _ => Bool) (fun i : Fin j => c i.castSucc) false = c := by
                  funext i; refine Fin.lastCases (by simp [hclast]) (fun k => by simp) i
                rwa [hc_eq] at hzero
              · have hct : c (Fin.last j) = true := by cases h : c (Fin.last j) <;> simp_all
                have hc_eq : Fin.snoc (α := fun _ => Bool) (fun i : Fin j => c i.castSucc) true = c := by
                  funext i; refine Fin.lastCases (by simp [hct]) (fun k => by simp) i
                have hzero := congrFun hz1_zero (fun i : Fin j => c i.castSucc)
                dsimp [z1] at hzero
                rw [hc_eq] at hzero
                exact (mul_eq_zero.mp hzero).resolve_left (by
                  exact_mod_cast (Real.sqrt_pos.mpr hs_pos).ne')
            have hstrict := (ih z0 z0).2 rfl hz0_ne hz0_ns
            rw [show wordWeightNorm α m z0 = 1 from hx_eq1, Real.one_rpow] at hstrict
            have hB0 : tailNorm z1 z1 = 0 := by
              have hle : tailNorm z1 z1 ≤ 0 := by simpa [b, hx_eq1] using hB_le
              exact le_antisymm hle (htail_nn z1 z1)
            calc fullSum
                ≤ (tailNorm z0 z0) ^ p + (tailNorm z1 z1) ^ p + etaParam α m r * (d ^ 2 + e ^ 2) :=
                  hfull_le
              _ = (tailNorm z0 z0) ^ p := by
                  rw [hB0, Real.zero_rpow hp_pos.ne', hde_zero]; ring
              _ < 1 := by rwa [htail_rpow]
    intro z w
    constructor
    · by_cases hz : z = 0
      · subst hz
        have hwc0 : wordCombo m r (j + 1) 0 = 0 := by simp [wordCombo]
        simp [hwc0, pauliBilinear_zero_left, Real.zero_rpow hp_pos.ne',
          (wordWeightNorm_eq_zero_iff α m 0).mpr rfl, Real.zero_rpow (by linarith : α ≠ 0)]
      by_cases hw : w = 0
      · subst hw
        have hwc0 : wordCombo m r (j + 1) 0 = 0 := by simp [wordCombo]
        simp [hwc0, pauliBilinear_zero_right, Real.zero_rpow hp_pos.ne',
          (wordWeightNorm_eq_zero_iff α m 0).mpr rfl, Real.zero_rpow (by linarith : α ≠ 0)]
      have hWz_pos : 0 < wordWeightNorm α m z := wordWeightNorm_pos_of_ne_zero α m hz
      have hWw_pos : 0 < wordWeightNorm α m w := wordWeightNorm_pos_of_ne_zero α m hw
      let cz : ℂ := ((Real.sqrt (wordWeightNorm α m z))⁻¹ : ℝ)
      let cw : ℂ := ((Real.sqrt (wordWeightNorm α m w))⁻¹ : ℝ)
      have hWz' : wordWeightNorm α m (cz • z) = 1 := by
        rw [wordWeightNorm_smul, Complex.normSq_ofReal, ← sq, inv_pow,
          Real.sq_sqrt hWz_pos.le, inv_mul_cancel₀ hWz_pos.ne']
      have hWw' : wordWeightNorm α m (cw • w) = 1 := by
        rw [wordWeightNorm_smul, Complex.normSq_ofReal, ← sq, inv_pow,
          Real.sq_sqrt hWw_pos.le, inv_mul_cancel₀ hWw_pos.ne']
      have hscaled := (hnorm (cz • z) (cw • w) hWz' hWw').1
      have hfactor : ∀ P : PauliString (blockSize m r * (j + 1)),
          ‖pauliBilinear P (wordCombo m r (j + 1) (cz • z)) (wordCombo m r (j + 1) (cw • w))‖ ^ p =
          ((wordWeightNorm α m z * wordWeightNorm α m w) ^ α)⁻¹ *
            ‖pauliBilinear P (wordCombo m r (j + 1) z) (wordCombo m r (j + 1) w)‖ ^ p := by
        intro P
        rw [wordCombo_smul, wordCombo_smul, pauliBilinear_smul_left, pauliBilinear_smul_right,
          norm_mul, norm_mul, Complex.star_def, Complex.norm_conj]
        have hcz : ‖cz‖ = (Real.sqrt (wordWeightNorm α m z))⁻¹ := by
          dsimp [cz]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hcw : ‖cw‖ = (Real.sqrt (wordWeightNorm α m w))⁻¹ := by
          dsimp [cw]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [hcz, hcw, ← mul_assoc, Real.mul_rpow (by positivity) (norm_nonneg _)]
        congr 1
        rw [← mul_inv, ← Real.sqrt_mul hWz_pos.le, Real.sqrt_eq_rpow,
          Real.inv_rpow (by positivity), ← Real.rpow_mul (by positivity)]
        congr 1; dsimp [p]; ring
      simp_rw [hfactor, ← Finset.mul_sum] at hscaled
      have hpos : 0 < (wordWeightNorm α m z * wordWeightNorm α m w) ^ α := by positivity
      have := mul_le_mul_of_nonneg_left hscaled hpos.le
      rw [mul_one, ← mul_assoc, mul_comm ((wordWeightNorm α m z * wordWeightNorm α m w) ^ α),
        mul_assoc, ← mul_assoc ((wordWeightNorm α m z * wordWeightNorm α m w) ^ α),
        mul_inv_cancel₀ hpos.ne', one_mul] at this
      exact this
    · intro hzw hz hns
      subst hzw
      have hWz_pos : 0 < wordWeightNorm α m z := wordWeightNorm_pos_of_ne_zero α m hz
      let cz : ℂ := ((Real.sqrt (wordWeightNorm α m z))⁻¹ : ℝ)
      have hWz' : wordWeightNorm α m (cz • z) = 1 := by
        rw [wordWeightNorm_smul, Complex.normSq_ofReal, ← sq, inv_pow,
          Real.sq_sqrt hWz_pos.le, inv_mul_cancel₀ hWz_pos.ne']
      have hns' : ¬ SupportedOnSingleWord (cz • z) := by
        intro ⟨b₀, hb₀⟩
        apply hns
        refine ⟨b₀, fun b hb => ?_⟩
        have := hb₀ b hb
        simp only [Pi.smul_apply, smul_eq_mul] at this
        exact (mul_eq_zero.mp this).resolve_left (by
          dsimp [cz]; exact_mod_cast (inv_ne_zero (Real.sqrt_pos.mpr hWz_pos).ne'))
      have hscaled := (hnorm (cz • z) (cz • z) hWz' hWz').2 rfl hns'
      have hfactor : ∀ P : PauliString (blockSize m r * (j + 1)),
          ‖pauliBilinear P (wordCombo m r (j + 1) (cz • z)) (wordCombo m r (j + 1) (cz • z))‖ ^ p =
          ((wordWeightNorm α m z) ^ p)⁻¹ *
            ‖pauliBilinear P (wordCombo m r (j + 1) z) (wordCombo m r (j + 1) z)‖ ^ p := by
        intro P
        rw [wordCombo_smul, pauliBilinear_smul_left, pauliBilinear_smul_right,
          norm_mul, norm_mul, Complex.star_def, Complex.norm_conj]
        have hcz : ‖cz‖ = (Real.sqrt (wordWeightNorm α m z))⁻¹ := by
          dsimp [cz]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [hcz, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hWz_pos.le,
          Real.mul_rpow (by positivity) (norm_nonneg _), Real.inv_rpow hWz_pos.le]
      simp_rw [hfactor, ← Finset.mul_sum] at hscaled
      have hpos : 0 < (wordWeightNorm α m z) ^ p := by positivity
      have := mul_lt_mul_of_pos_left hscaled hpos
      rw [mul_one, ← mul_assoc, mul_comm ((wordWeightNorm α m z) ^ p),
        mul_assoc, ← mul_assoc ((wordWeightNorm α m z) ^ p),
        mul_inv_cancel₀ hpos.ne', one_mul] at this
      exact this

/-! ### Parameter regimes where `η(α, m, r) < 1` -/

/-- Regime 1 of Lemma 1: for fixed `α > 1` and `m ≥ 1`, `η(α, m, r) < 1` for all
sufficiently large `r`. -/
lemma etaParam_lt_one_of_large_r {α : ℝ} (hα : 1 < α) (m : ℕ) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, etaParam α m r < 1 := by
  have h1 : Tendsto (fun r : ℕ =>
      (2 : ℝ) ^ (-(m + r : ℝ) - 1) * hpConst α * (sParam α m) ^ (-(2 * α))) atTop (nhds 0) := by
    have hbase : Tendsto (fun r : ℕ => ((2 : ℝ)⁻¹) ^ r) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have heq : (fun r : ℕ => (2 : ℝ) ^ (-(m + r : ℝ) - 1) * hpConst α * (sParam α m) ^ (-(2 * α))) =
        (fun r : ℕ => ((2 : ℝ) ^ (-(m : ℝ) - 1) * hpConst α * (sParam α m) ^ (-(2 * α))) *
          ((2 : ℝ)⁻¹) ^ r) := by
      funext r
      have : (2 : ℝ) ^ (-(m + r : ℝ) - 1) = (2 : ℝ) ^ (-(m : ℝ) - 1) * ((2 : ℝ)⁻¹) ^ r := by
        rw [show -(m + r : ℝ) - 1 = (-(m : ℝ) - 1) + -(r : ℝ) by ring,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_natCast, inv_pow]
      rw [this]; ring
    rw [heq]
    simpa using hbase.const_mul _
  have h2 : Tendsto (fun r : ℕ =>
      (2 : ℝ) ^ ((1 - α) * (m + r : ℝ) + (2 * α) - 1) * (sParam α m) ^ (-α)) atTop (nhds 0) := by
    have hlt : (2 : ℝ) ^ (1 - α) < 1 := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    have hbase : Tendsto (fun r : ℕ => ((2 : ℝ) ^ (1 - α)) ^ r) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt
    have heq : (fun r : ℕ => (2 : ℝ) ^ ((1 - α) * (m + r : ℝ) + (2 * α) - 1) * (sParam α m) ^ (-α)) =
        (fun r : ℕ => ((2 : ℝ) ^ ((1 - α) * (m : ℝ) + (2 * α) - 1) * (sParam α m) ^ (-α)) *
          ((2 : ℝ) ^ (1 - α)) ^ r) := by
      funext r
      have : (2 : ℝ) ^ ((1 - α) * (m + r : ℝ) + (2 * α) - 1) =
          (2 : ℝ) ^ ((1 - α) * (m : ℝ) + (2 * α) - 1) * ((2 : ℝ) ^ (1 - α)) ^ r := by
        rw [show (1 - α) * (m + r : ℝ) + (2 * α) - 1 =
              ((1 - α) * (m : ℝ) + (2 * α) - 1) + (1 - α) * (r : ℝ) by ring,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      rw [this]; ring
    rw [heq]
    simpa using hbase.const_mul _
  have htot : Tendsto (fun r : ℕ => etaParam α m r) atTop (nhds 0) := by
    simpa [etaParam] using h1.add h2
  have hev := htot.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  exact Filter.eventually_atTop.mp hev

/-- Regime 2 of Lemma 1: for any `α > 1`, `η(α, m, r) < 1` for all sufficiently large `m`,
uniformly in `r ≥ 0`. -/
lemma etaParam_lt_one_of_large_m {α : ℝ} (hα : 1 < α) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ r : ℕ, etaParam α m r < 1 := by
  set t : ℝ := (2 : ℝ) ^ (1 - α)
  set bstar : ℝ := (1 + t) / 2
  have ht_pos : 0 < t := by positivity
  have ht_lt1 : t < 1 := by
    dsimp [t]; rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hb_gt_half : 1 / 2 < bstar := by dsimp [bstar]; linarith
  have hb_gt_t : t < bstar := by dsimp [bstar]; linarith
  have hb_pos : 0 < bstar := by linarith
  have hratio1_lt : (1 / (2 * bstar)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hratio2_lt : t / Real.sqrt bstar < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr hb_pos)]
    have : t ^ 2 < bstar := by nlinarith
    exact (Real.lt_sqrt ht_pos.le).mpr this
  have hub : ∀ (m r : ℕ), etaParam α m r ≤
      (hpConst α / 2) * (1 / (2 * bstar)) ^ m +
      (2 : ℝ) ^ (2 * α - 1) * (t / Real.sqrt bstar) ^ m := by
    intro m r
    have hs_p : (sParam α m) ^ (-(2 * α)) = (bstar ^ m)⁻¹ := by
      rw [Real.rpow_neg (sParam_pos m).le, sParam_rpow_two_mul hα m]; rfl
    have hs_a : (sParam α m) ^ (-α) = ((Real.sqrt bstar) ^ m)⁻¹ := by
      have hsqrt_pow : (Real.sqrt bstar) ^ m = (sParam α m) ^ α := by
        have h1 : (sParam α m) ^ α = (cParam α m) ^ (1 / 2 : ℝ) := by
          unfold sParam
          rw [← Real.rpow_mul (cParam_pos m).le]
          congr 1; field_simp
        rw [h1, cParam, ← Real.sqrt_eq_rpow, sqrt_pow_eq hb_pos.le]
      rw [Real.rpow_neg (sParam_pos m).le, ← hsqrt_pow]
    have h2r1 : (2 : ℝ) ^ (-(m + r : ℝ) - 1) ≤ (2 : ℝ) ^ (-(m : ℝ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
    have h2r2 : (2 : ℝ) ^ ((1 - α) * (m + r : ℝ) + (2 * α) - 1) ≤
        (2 : ℝ) ^ ((1 - α) * (m : ℝ) + (2 * α) - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) r])
    have ht1 : (2 : ℝ) ^ (-(m : ℝ) - 1) * hpConst α * (sParam α m) ^ (-(2 * α)) =
        (hpConst α / 2) * (1 / (2 * bstar)) ^ m := by
      rw [hs_p, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
        one_div, inv_pow, mul_pow]
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      have hbm : bstar ^ m ≠ 0 := by positivity
      field_simp
    have ht2 : (2 : ℝ) ^ ((1 - α) * (m : ℝ) + (2 * α) - 1) * (sParam α m) ^ (-α) =
        (2 : ℝ) ^ (2 * α - 1) * (t / Real.sqrt bstar) ^ m := by
      rw [hs_a, show (1 - α) * (m : ℝ) + (2 * α) - 1 = (2 * α - 1) + (1 - α) * (m : ℝ) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, div_pow]
      dsimp [t]; ring
    unfold etaParam
    have hnn1 : 0 ≤ hpConst α * (sParam α m) ^ (-(2 * α)) := by
      have := hpConst_pos hα; have := sParam_pos (α := α) m; positivity
    have hnn2 : 0 ≤ (sParam α m) ^ (-α) := by
      have := sParam_pos (α := α) m; positivity
    have hA : (2 : ℝ) ^ (-(m + r : ℝ) - 1) * hpConst α * (sParam α m) ^ (-(2 * α)) ≤
        (2 : ℝ) ^ (-(m : ℝ) - 1) * hpConst α * (sParam α m) ^ (-(2 * α)) := by
      calc _ = (2 : ℝ) ^ (-(m + r : ℝ) - 1) * (hpConst α * (sParam α m) ^ (-(2 * α))) := by ring
        _ ≤ (2 : ℝ) ^ (-(m : ℝ) - 1) * (hpConst α * (sParam α m) ^ (-(2 * α))) :=
            mul_le_mul_of_nonneg_right h2r1 hnn1
        _ = _ := by ring
    have hB : (2 : ℝ) ^ ((1 - α) * (m + r : ℝ) + (2 * α) - 1) * (sParam α m) ^ (-α) ≤
        (2 : ℝ) ^ ((1 - α) * (m : ℝ) + (2 * α) - 1) * (sParam α m) ^ (-α) :=
      mul_le_mul_of_nonneg_right h2r2 hnn2
    linarith
  have hlim1 : Tendsto (fun m : ℕ => (hpConst α / 2) * (1 / (2 * bstar)) ^ m) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio1_lt).const_mul _
  have hlim2 : Tendsto (fun m : ℕ => (2 : ℝ) ^ (2 * α - 1) * (t / Real.sqrt bstar) ^ m)
      atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio2_lt).const_mul _
  have htot : Tendsto (fun m : ℕ =>
      (hpConst α / 2) * (1 / (2 * bstar)) ^ m +
      (2 : ℝ) ^ (2 * α - 1) * (t / Real.sqrt bstar) ^ m) atTop (nhds 0) := by
    simpa using hlim1.add hlim2
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (htot.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  exact ⟨m₀, fun m hm r => lt_of_le_of_lt (hub m r) (hm₀ m hm)⟩

/-- **Lemma 1** (`lem:weighted`, main statement):
For fixed `α > 1` and `m ≥ 1`, whenever `η(α, m, r) < 1` (which holds for all sufficiently
large `r` at fixed `m`, or all sufficiently large `m` uniformly in `r ≥ 0`), uniformly over
`j ≥ 1` and all `z, w` in the word span:
  `2^{-N} ∑_P |⟨z|P|w⟩|^{2α} ≤ [W(z) W(w)]^α`,
and for `z = w ≠ 0` the inequality is strict unless `z` is supported on a single word. -/
theorem lemma1_weighted_pauli {α : ℝ} (hα : 1 < α) {m r : ℕ} (heta : etaParam α m r < 1)
    (j : ℕ) (z w : (Fin j → Bool) → ℂ) :
    (2 : ℝ)⁻¹ ^ (blockSize m r * j) *
      ∑ P : PauliString (blockSize m r * j),
        ‖pauliBilinear P (wordCombo m r j z) (wordCombo m r j w)‖ ^ (2 * α) ≤
      (wordWeightNorm α m z * wordWeightNorm α m w) ^ α :=
  (lemma1_weighted_pauli_core hα heta j z w).1

/-- Strictness clause of **Lemma 1** (`lem:weighted`): for `z = w ≠ 0` not supported on a
single word, the weighted bilinear Pauli inequality is strict. -/
theorem lemma1_weighted_pauli_strict {α : ℝ} (hα : 1 < α) {m r : ℕ} (heta : etaParam α m r < 1)
    (j : ℕ) {z : (Fin j → Bool) → ℂ} (hz : z ≠ 0) (hns : ¬ SupportedOnSingleWord z) :
    (2 : ℝ)⁻¹ ^ (blockSize m r * j) *
      ∑ P : PauliString (blockSize m r * j),
        ‖pauliBilinear P (wordCombo m r j z) (wordCombo m r j z)‖ ^ (2 * α) <
      (wordWeightNorm α m z) ^ (2 * α) :=
  (lemma1_weighted_pauli_core hα heta j z z).2 rfl hz hns

end InfoTheory.PaperProofs.StabilizerRoof

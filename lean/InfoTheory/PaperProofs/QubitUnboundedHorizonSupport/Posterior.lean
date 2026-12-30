import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.Purification

/-!
# The posterior ensemble of an input and its identification with Lemma 2

`inputEnsemble` packages the purification data of an arbitrary `k`-qubit input. Its reference
states are the Gram duals of the bit-flip environment blocks, and its overlaps are the entries of
`C = D^{-1/2} X_q^{⊗k}(ρ) D^{-1/2}`.
-/

open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace InfoTheory.PaperProofs.QubitUnboundedHorizon

open QubitRepetition QubitUniformHorizonSharp QubitShortBlock QubitEdgePenalty Bridge

variable {k : ℕ} {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (ρ : DensityMatrix (2 ^ k))

/-- The reference state `τ_x` (the conditional state of `R` given label `x`). -/
noncomputable def tauState (x : Word k) : DensityMatrix (2 ^ k) :=
  mixState ρ (postW q ρ x) (postW_nonneg ρ hq₀.le hq₁.le x) (sum_postW ρ hq₀ hq₁ x)

theorem tauState_mix (x : Word k) :
    (tauState hq₀ hq₁ ρ x).mat = ((1 - postB q ρ x : ℝ) : ℂ) •
      (pureState (unitVec ρ x) (unitVec_norm ρ x)).mat +
        (postB q ρ x : ℂ) • (restState ρ hq₀ hq₁ x).mat := by
  set M : Word k → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
    fun y => (pureState (unitVec ρ y) (unitVec_norm ρ y)).mat with hM
  have hsplit : (tauState hq₀ hq₁ ρ x).mat = (postA q ρ x : ℂ) • M x +
      ∑ y, ((if y = x then 0 else postW q ρ x y : ℝ) : ℂ) • M y := by
    change ∑ y, (postW q ρ x y : ℂ) • M y = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), postW_self,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ x), if_pos rfl]
    simp only [Complex.ofReal_zero, zero_smul, zero_add]
    congr 1
    exact Finset.sum_congr rfl fun y hy => by rw [if_neg (Finset.ne_of_mem_erase hy)]
  rw [hsplit, show 1 - postB q ρ x = postA q ρ x by unfold postB; ring]
  congr 1
  unfold restState
  split_ifs with hb
  · have hzero : ∀ y, (if y = x then 0 else postW q ρ x y) = 0 := by
      have hs := sum_offW ρ hq₀ hq₁ x
      rw [hb] at hs
      intro y
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => by
        split_ifs
        · exact le_rfl
        · exact postW_nonneg ρ hq₀.le hq₁.le x y)).1 hs y (Finset.mem_univ y)
    simp [hzero, hb]
  · change _ = (postB q ρ x : ℂ) • ∑ y, (((if y = x then 0 else postW q ρ x y / postB q ρ x : ℝ)) : ℂ) • M y
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_smul]
    congr 1
    split_ifs
    · simp
    · push_cast
      field_simp

theorem xorW_flipBit (i : Fin k) (x : Word k) :
    xorW x (flipBit i x) = fun j => decide (j = i) := by
  funext j
  by_cases h : j = i
  · subst h; cases hx : x j <;> simp [xorW, flipBit, hx]
  · simp [xorW, flipBit, Function.update_of_ne h, h]

theorem noiseWord_single (q : ℝ) (i : Fin k) :
    noiseWord q (fun j => decide (j = i)) = q * (1 - q) ^ (k - 1) := by
  show ∏ j, noiseBit q (decide (j = i)) = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have h1 : noiseBit q (decide (i = i)) = q := by simp [noiseBit]
  have h2 : ∏ j ∈ Finset.univ.erase i, noiseBit q (decide (j = i)) = (1 - q) ^ (k - 1) := by
    rw [Finset.prod_congr rfl fun j hj => show noiseBit q (decide (j = i)) = 1 - q by
      simp [noiseBit, Finset.ne_of_mem_erase hj]]
    simp [Finset.card_erase_of_mem]
  rw [h1, h2]

/-- The posterior ensemble of an arbitrary input. -/
noncomputable def inputEnsemble : Ensemble k q where
  P := diagP ρ
  d := flipMass q ρ.mat
  b := postB q ρ
  p := postW q ρ
  ψ := unitVec ρ
  τ := tauState hq₀ hq₁ ρ
  ω := restState ρ hq₀ hq₁
  err := errVec q ρ
  hP := diagP_nonneg ρ
  hP1 := sum_diagP ρ
  hd := flipMass_pos ρ hq₀ hq₁
  hd1 := flipMass_sum ρ
  hb := postB_mem ρ hq₀ hq₁
  hp := postW_nonneg ρ hq₀.le hq₁.le
  hψ := unitVec_norm ρ
  hτ := fun _ => rfl
  hmix := tauState_mix hq₀ hq₁ ρ
  herr := errVec_norm ρ hq₀ hq₁
  hzero := fun x => by
    have hd := (flipMass_pos ρ hq₀ hq₁ x).ne'
    unfold postB postA
    field_simp
    ring
  hsingle := fun x i => by
    have hd := (flipMass_pos ρ hq₀ hq₁ x).ne'
    unfold postW
    rw [xorW_flipBit, noiseWord_single]
    field_simp

/-- `τ_x = F_xᴴ F_x`: the reference state is the Gram dual of the environment block. -/
theorem tauState_mat (x : Word k) :
    (tauState hq₀ hq₁ ρ x).mat =
      (envFactor q (flipMass q ρ.mat) (rootFactor ρ) x)ᴴ *
        envFactor q (flipMass q ρ.mat) (rootFactor ρ) x := by
  have hd := flipMass_pos ρ hq₀ hq₁ x
  ext r r'
  change (∑ y, (postW q ρ x y : ℂ) • (pureState (unitVec ρ y) (unitVec_norm ρ y)).mat) r r' = _
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureState, Matrix.of_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, envFactor, sum_fin_eq_sum_word,
    Equiv.symm_apply_apply]
  rw [← sum_xorW_left x]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hpo := diagP_outer ρ (xorW x β) r r'
  unfold postW
  rw [xorW_cancel_left]
  have hsq : Real.sqrt (flipMass q ρ.mat x) * Real.sqrt (flipMass q ρ.mat x) =
      flipMass q ρ.mat x := Real.mul_self_sqrt hd.le
  have hroot := rootWord_mul_self hq₀.le hq₁.le β
  have e1 : ((noiseWord q β * diagP ρ (xorW x β) / flipMass q ρ.mat x : ℝ) : ℂ) *
      (unitVec ρ (xorW x β) r * star (unitVec ρ (xorW x β) r')) =
      ((noiseWord q β / flipMass q ρ.mat x : ℝ) : ℂ) *
        ((diagP ρ (xorW x β) : ℂ) * (unitVec ρ (xorW x β) r * star (unitVec ρ (xorW x β) r'))) := by
    push_cast; ring
  rw [e1, hpo]
  have ha : (rootWord q β / Real.sqrt (flipMass q ρ.mat x)) *
      (rootWord q β / Real.sqrt (flipMass q ρ.mat x)) = noiseWord q β / flipMass q ρ.mat x := by
    rw [div_mul_div_comm, hsq, hroot]
  simp only [refVec, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  rw [← ha]
  push_cast
  ring

/-- The ensemble overlaps are the entries of `C`. -/
theorem overlap_inputEnsemble (x y : Word k) :
    overlap (inputEnsemble hq₀ hq₁ ρ) x y = overlapC q ρ x y := by
  have hdx := flipMass_pos ρ hq₀ hq₁ x
  have hdy := flipMass_pos ρ hq₀ hq₁ y
  set c : Word k → ℝ := fun z => (1 - q) ^ k / flipMass q ρ.mat z with hc
  have hc0 (z : Word k) : 0 ≤ c z :=
    div_nonneg (pow_nonneg (by linarith) _) (flipMass_pos ρ hq₀ hq₁ z).le
  have ha (z : Word k) : 1 - postB q ρ z = c z * diagP ρ z := by
    simp only [postB, postA, hc]; ring
  change (Real.sqrt ((1 - postB q ρ x) * (1 - postB q ρ y)) : ℂ) *
      (∑ j, star (unitVec ρ x j) * unitVec ρ y j) + inner ℂ (errVec q ρ x) (errVec q ρ y) = _
  rw [errVec_inner ρ hq₀.le hq₁.le, ha, ha, Real.sqrt_mul (mul_nonneg (hc0 x) (diagP_nonneg ρ x)),
    Complex.ofReal_mul, Finset.mul_sum]
  have hterm (j : Fin (2 ^ k)) :
      ((Real.sqrt (c x * diagP ρ x) : ℝ) : ℂ) * ((Real.sqrt (c y * diagP ρ y) : ℝ) : ℂ) *
        (star (unitVec ρ x j) * unitVec ρ y j) =
      ((Real.sqrt (c x) * Real.sqrt (c y) : ℝ) : ℂ) * (star (refVec ρ x j) * refVec ρ y j) := by
    have h1 := sqrt_mul_unitVec ρ (hc0 x) x j
    have h2 := sqrt_mul_unitVec ρ (hc0 y) y j
    have h1' : star (((Real.sqrt (c x * diagP ρ x) : ℝ) : ℂ) * unitVec ρ x j) =
        star (((Real.sqrt (c x) : ℝ) : ℂ) * refVec ρ x j) := by rw [h1]
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal] at h1'
    try simp only [Complex.star_def]
    calc _ = (((Real.sqrt (c x * diagP ρ x) : ℝ) : ℂ) * (starRingEnd ℂ) (unitVec ρ x j)) *
          (((Real.sqrt (c y * diagP ρ y) : ℝ) : ℂ) * unitVec ρ y j) := by ring
      _ = (((Real.sqrt (c x) : ℝ) : ℂ) * (starRingEnd ℂ) (refVec ρ x j)) *
          (((Real.sqrt (c y) : ℝ) : ℂ) * refVec ρ y j) := by rw [h1', h2]
      _ = _ := by push_cast; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← rho_eq_inner]
  unfold overlapC
  rw [sum_split_zeroW (fun β => (noiseWord q β : ℂ) *
    ρ.mat (wordIndex k (xorW x β)) (wordIndex k (xorW y β))), xorW_zeroW, xorW_zeroW,
    noiseWord_zeroW, add_div]
  congr 1
  have hsx := Real.sqrt_pos.2 hdx
  have hsy := Real.sqrt_pos.2 hdy
  have hcs : Real.sqrt (c x) * Real.sqrt (c y) =
      (1 - q) ^ k / (Real.sqrt (flipMass q ρ.mat x) * Real.sqrt (flipMass q ρ.mat y)) := by
    simp only [hc]
    rw [Real.sqrt_div' _ hdx.le, Real.sqrt_div' _ hdy.le, div_mul_div_comm,
      ← Real.sqrt_mul (pow_nonneg (by linarith) _), Real.sqrt_mul_self (pow_nonneg (by linarith) _)]
  rw [hcs]
  push_cast
  field_simp

end InfoTheory.PaperProofs.QubitUnboundedHorizon

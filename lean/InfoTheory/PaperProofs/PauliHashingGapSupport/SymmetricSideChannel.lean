import InfoTheory.PaperProofs.PauliHashingGapSupport.Lemma1Inductive
import InfoTheory.PaperProofs.PauliHashingGapSupport.Theorem2Actual

/-!
# Symmetric Side-Channel Capacity `Q_ss` (Remark 2, Handover Item 4)

Formalizes Remark 2 (`rem:ss`) of the manuscript:
- `IsSymmetricSideInput n m ρ`: density matrix on `2^n * (m * m)` invariant under exchanging
  the two `m`-dimensional outputs `F` (receiver) and `F'` (environment) of the `m`-dimensional
  symmetric side channel.
- `ssCoherentInfo p n m ρ`: coherent information per channel use `(S(B^{⊗ n} F) - S(E^{⊗ n} F')) / n`
  (in nats).
- `symmetricSideCapacity p`: `Q_ss(B)` as the supremum of `ssCoherentInfo` over all `n ≥ 1`,
  `m ≥ 1`, and symmetric side-channel inputs `ρ`.
- `symmetricSideCapacity_le_of_local`: `Q_ss ≤ R_hash + U` from any uniform one-site bound `U`.
- `hashingRate_le_symmetricSideCapacity`: `R_hash ≤ Q_ss`.
- `remark2_Qss_witness_ge`: the symmetric witness `(1/2) ∑_x P_x ⊗ |ψ_x⟩⟨ψ_x| ⊗ |ψ_x⟩⟨ψ_x|`
  achieves coherent information `R_hash + (D_E - D_B)` for the witness of Theorem 2.
- `remark2_bb84_bounds`: `R_hash ≤ Q_ss ≤ R_hash + Δ` and `Δ ≤ theorem1U q (4 q + q^2)`.
- `remark2_bb84_strict_gt`: strict inequality `Q_ss > R_hash` for BB84 at every `0 < q < 1/2`.
- `remark2_bb84_exponent`: exact leading exponent `-1/4` for `q ln(Q_ss - R_hash) / ln(1/q)` as `q ↓ 0`.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge Filter Topology

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-! ### Symmetric side-channel definitions -/

/-- Swap the two `m`-dimensional factors `F` and `F'` in `Fin (2^n * (m * m))`. -/
def swapFF' (n m : ℕ) : Fin (2 ^ n * (m * m)) ≃ Fin (2 ^ n * (m * m)) :=
  finProdFinEquiv.symm.trans
    ((Equiv.prodCongr (Equiv.refl (Fin (2 ^ n)))
      (finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin m) (Fin m)).trans finProdFinEquiv))).trans
      finProdFinEquiv)

/-- Admissible input for `n` uses of `B` and one `m`-dimensional symmetric side channel:
a state on `A^n ⊗ F ⊗ F'` invariant under exchanging `F` and `F'`. -/
def IsSymmetricSideInput (n m : ℕ) (ρ : DensityMatrix (2 ^ n * (m * m))) : Prop :=
  permConj (swapFF' n m) ρ.mat = ρ.mat

/-- Trace out `F'` (the second `m`-dimensional factor) from `2^n * (m * m)`, yielding a state
on `A^n ⊗ F` (`2^n * m`). -/
def traceOutF' (n m : ℕ) (M : Matrix (Fin (2 ^ n * (m * m))) (Fin (2 ^ n * (m * m))) ℂ) :
    Matrix (Fin (2 ^ n * m)) (Fin (2 ^ n * m)) ℂ :=
  partialTraceB (dA := 2 ^ n * m) (dB := m)
    (permConj (finCongr (Nat.mul_assoc (2 ^ n) m m).symm) M)

/-- Trace out `F` (the first `m`-dimensional factor) from `2^n * (m * m)`, yielding a state
on `A^n ⊗ F'` (`2^n * m`). -/
def traceOutF (n m : ℕ) (M : Matrix (Fin (2 ^ n * (m * m))) (Fin (2 ^ n * (m * m))) ℂ) :
    Matrix (Fin (2 ^ n * m)) (Fin (2 ^ n * m)) ℂ :=
  traceOutF' n m (permConj (swapFF' n m) M)

/-- For any symmetric side-channel input `ρ`, the marginals on `A^n F` and `A^n F'` are identical. -/
theorem traceOutF_eq_traceOutF' {n m : ℕ} {ρ : DensityMatrix (2 ^ n * (m * m))}
    (hsym : IsSymmetricSideInput n m ρ) :
    traceOutF n m ρ.mat = traceOutF' n m ρ.mat := by
  unfold traceOutF; rw [hsym]

/-- Coherent information per channel use (in nats) of `B^{⊗ n}` assisted by one `m`-dimensional
symmetric side channel on input `ρ`: `(S(B^{⊗ n} F) - S(E^{⊗ n} F')) / n`. -/
def ssCoherentInfo (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin 4, p i = 1)
    (n m : ℕ) (ρ : DensityMatrix (2 ^ n * (m * m))) : ℝ :=
  (vnEntropyNat (channelLeftExt (pauliPowerChannel p hp_nn hp_sum n) m (traceOutF' n m ρ.mat)) -
   vnEntropyNat (channelLeftExt (compPowerChannel p hp_nn hp_sum n) m (traceOutF n m ρ.mat))) /
  (n : ℝ)

/-- Symmetric side-channel-assisted quantum capacity `Q_ss(B)` (in nats per channel use). -/
def symmetricSideCapacity (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) : ℝ :=
  sSup { r : ℝ | ∃ (n m : ℕ), 0 < n ∧ 0 < m ∧
    ∃ ρ : DensityMatrix (2 ^ n * (m * m)),
      IsSymmetricSideInput n m ρ ∧ r = ssCoherentInfo p hp_nn hp_sum n m ρ }

/-! ### General bounds on `Q_ss` -/

private theorem traceOutF'_posSemidef (n m : ℕ) {M : Matrix (Fin (2 ^ n * (m * m))) (Fin (2 ^ n * (m * m))) ℂ}
    (hM : M.PosSemidef) : (traceOutF' n m M).PosSemidef :=
  partialTraceB_posSemidef (permConj_posSemidef _ hM)

private theorem traceOutF'_trace (n m : ℕ) (M : Matrix (Fin (2 ^ n * (m * m))) (Fin (2 ^ n * (m * m))) ℂ) :
    (traceOutF' n m M).trace = M.trace := by
  unfold traceOutF'
  have h1 : (partialTraceB (dA := 2 ^ n * m) (dB := m)
      (permConj (finCongr (Nat.mul_assoc (2 ^ n) m m).symm) M)).trace =
      (permConj (finCongr (Nat.mul_assoc (2 ^ n) m m).symm) M).trace := by
    simp only [partialTraceB, Matrix.trace, Matrix.diag, Matrix.of_apply]
    symm
    rw [← Equiv.sum_comp (finProdFinEquiv (m := 2 ^ n * m) (n := m)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    have he : finProdFinEquiv (a, j) = ⟨a.1 * m + j.1, by nlinarith [a.2, j.2]⟩ := by
      ext; simp [finProdFinEquiv]; ring
    rw [he]
  rw [h1, permConj_trace]

/-- Upper bound on `Q_ss` from any uniform one-site bound `U`:
if `localDivE - localDivB ≤ U` for all `m > 0` and `ρ : DensityMatrix (2 * m)`,
then `Q_ss ≤ hashingRate p + U`. -/
theorem symmetricSideCapacity_le_of_local (hDPI : PartialTraceDPI)
    (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin 4, p i = 1) (U : ℝ)
    (hlocal : ∀ (m : ℕ) (_hm : 0 < m) (ρ : DensityMatrix (2 * m)),
      localDivE p m ρ - localDivB p m ρ ≤ U) :
    symmetricSideCapacity p hp_nn hp_sum ≤ hashingRate p + U := by
  have hne : ({ r : ℝ | ∃ (n m : ℕ), 0 < n ∧ 0 < m ∧
      ∃ ρ : DensityMatrix (2 ^ n * (m * m)),
        IsSymmetricSideInput n m ρ ∧ r = ssCoherentInfo p hp_nn hp_sum n m ρ }).Nonempty := by
    let e : Fin (2 ^ 1) ≃ Fin (2 ^ 1 * (1 * 1)) := finCongr (by norm_num)
    let ρ0 : DensityMatrix (2 ^ 1 * (1 * 1)) :=
      ⟨permConj e (maxMixedN 1).mat, permConj_posSemidef e (maxMixedN 1).posSemidef,
       (permConj_trace e _).trans (maxMixedN 1).trace_one⟩
    refine ⟨ssCoherentInfo p hp_nn hp_sum 1 1 ρ0, 1, 1, Nat.one_pos, Nat.one_pos, ρ0, ?_, rfl⟩
    unfold IsSymmetricSideInput
    ext r c; simp only [permConj, Matrix.of_apply]
    have hsw : swapFF' 1 1 = Equiv.refl _ := by ext x; fin_cases x <;> decide
    rw [hsw]; rfl
  refine csSup_le hne ?_
  rintro r ⟨n, m, hn, hm, ρ, hsym, rfl⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold ssCoherentInfo
  rw [traceOutF_eq_traceOutF' hsym, div_le_iff₀ hn_pos]
  let ρF : DensityMatrix (2 ^ n * m) :=
    ⟨traceOutF' n m ρ.mat, traceOutF'_posSemidef n m ρ.posSemidef,
     (traceOutF'_trace n m ρ.mat).trans ρ.trace_one⟩
  have hind := lemma1_channels_ind hDPI p hp_nn hp_sum (le_refl (0 : ℝ))
    (fun m' hm' ρ' => by simpa using hlocal m' hm' ρ') n m hm ρF
  simp only [zero_mul, add_zero] at hind
  linarith

/-- Lower bound `hashingRate p ≤ Q_ss(B)` whenever `localDivE - localDivB` is uniformly bounded. -/
theorem hashingRate_le_symmetricSideCapacity (hDPI : PartialTraceDPI)
    (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin 4, p i = 1)
    {U : ℝ} (hlocal : ∀ (m : ℕ) (_hm : 0 < m) (ρ : DensityMatrix (2 * m)),
      localDivE p m ρ - localDivB p m ρ ≤ U) :
    hashingRate p ≤ symmetricSideCapacity p hp_nn hp_sum := by
  have hbdd : BddAbove { r : ℝ | ∃ (n m : ℕ), 0 < n ∧ 0 < m ∧
      ∃ ρ : DensityMatrix (2 ^ n * (m * m)),
        IsSymmetricSideInput n m ρ ∧ r = ssCoherentInfo p hp_nn hp_sum n m ρ } := by
    refine ⟨hashingRate p + U, ?_⟩
    rintro r ⟨n, m, hn, hm, ρ, hsym, rfl⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    unfold ssCoherentInfo
    rw [traceOutF_eq_traceOutF' hsym, div_le_iff₀ hn_pos]
    let ρF : DensityMatrix (2 ^ n * m) :=
      ⟨traceOutF' n m ρ.mat, traceOutF'_posSemidef n m ρ.posSemidef,
       (traceOutF'_trace n m ρ.mat).trans ρ.trace_one⟩
    have hind := lemma1_channels_ind hDPI p hp_nn hp_sum (le_refl (0 : ℝ))
      (fun m' hm' ρ' => by simpa using hlocal m' hm' ρ') n m hm ρF
    simp only [zero_mul, add_zero] at hind
    linarith
  let e : Fin (2 ^ 1) ≃ Fin (2 ^ 1 * (1 * 1)) := finCongr (by norm_num)
  let ρ0 : DensityMatrix (2 ^ 1 * (1 * 1)) :=
    ⟨permConj e (maxMixedN 1).mat, permConj_posSemidef e (maxMixedN 1).posSemidef,
     (permConj_trace e _).trans (maxMixedN 1).trace_one⟩
  have hsym0 : IsSymmetricSideInput 1 1 ρ0 := by
    unfold IsSymmetricSideInput
    ext r c; simp only [permConj, Matrix.of_apply]
    have hsw : swapFF' 1 1 = Equiv.refl _ := by ext x; fin_cases x <;> decide
    rw [hsw]; rfl
  have hval : ssCoherentInfo p hp_nn hp_sum 1 1 ρ0 = hashingRate p := by
    unfold ssCoherentInfo
    rw [traceOutF_eq_traceOutF' hsym0, Nat.cast_one, div_one]
    let e1 : Fin 2 ≃ Fin (2 ^ 1 * 1) := finCongr (by norm_num)
    have h1_mat : ∀ a b : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℂ) a b = 1 := fun a b => by
      rw [Subsingleton.elim a b]; simp
    have htr_eq : traceOutF' 1 1 ρ0.mat = permConj e1 maxMixed2 := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [traceOutF', partialTraceB, ρ0, permConj, maxMixedN, maxMixed2, e, e1]
    have hB : channelLeftExt (pauliPowerChannel p hp_nn hp_sum 1) 1 (traceOutF' 1 1 ρ0.mat) =
        permConj e1 maxMixed2 := by
      rw [htr_eq]
      have h1 : channelLeftExt (pauliPowerChannel p hp_nn hp_sum 1) 1 (permConj e1 maxMixed2) =
          permConj e1 (channelPowerApply (pauliQuantumChannel p hp_nn hp_sum) 1 maxMixed2) := by
        rw [← pauliPowerChannel_applyMat p hp_nn hp_sum]
        unfold channelLeftExt QuantumChannel.applyMat
        ext r c; simp only [permConj, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Equiv.sum_comp e1]; refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        · rw [← Equiv.sum_comp e1]; refine Finset.sum_congr rfl fun x _ => ?_
          simp [kronMat, e1, permConj, h1_mat]
        · simp [kronMat, e1, h1_mat]
      have hB1 : channelPowerApply (pauliQuantumChannel p hp_nn hp_sum) 1 maxMixed2 = maxMixed2 := by
        simpa [maxMixedN, maxMixed2] using channelPowerApply_pauli_maxMixedN p hp_nn hp_sum 1
      rw [h1, hB1]
    have hE : vnEntropyNat (channelLeftExt (compPowerChannel p hp_nn hp_sum 1) 1 (traceOutF' 1 1 ρ0.mat)) =
        shannonEntNat p := by
      rw [htr_eq]
      let e4 : Fin 4 ≃ Fin (4 ^ 1 * 1) := finCongr (by norm_num)
      have h1 : channelLeftExt (compPowerChannel p hp_nn hp_sum 1) 1 (permConj e1 maxMixed2) =
          permConj e4 ((compPowerChannel p hp_nn hp_sum 1).applyMat maxMixed2) := by
        unfold channelLeftExt QuantumChannel.applyMat
        ext r c; simp only [permConj, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Equiv.sum_comp e1]; refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        · rw [← Equiv.sum_comp e1]; refine Finset.sum_congr rfl fun x _ => ?_
          simp [kronMat, e1, e4, h1_mat]
        · simp [kronMat, e1, e4, h1_mat]
      rw [h1, vnEntropyNat_permConj, vnEntropyNat_compPowerChannel_eq]
      have hE1 : channelPowerCompApply (pauliQuantumChannel p hp_nn hp_sum) 1 maxMixed2 =
          Matrix.diagonal (fun i : Fin 4 => (p i : ℂ)) := by
        have hm1 : maxMixed2 = (maxMixedN 1).mat := by
          ext a b; fin_cases a <;> fin_cases b <;> simp [maxMixed2, maxMixedN]
        rw [hm1, channelPowerCompApply_pauli_maxMixedN p hp_nn hp_sum 1]
        ext r c
        by_cases hrc : r = c
        · subst hrc
          have h1 : prodProb p 1 r = p r := by
            simp only [prodProb, base4Digit, Fin.prod_univ_one, Fin.val_zero, pow_zero, Nat.div_one]
            congr 1; ext; exact Nat.mod_eq_of_lt r.2
          simp [h1]
        · simp [hrc]
      rw [hE1]; exact vnEntropyNat_diag p hp_nn hp_sum
    rw [hB, vnEntropyNat_permConj, hE]
    have hSmax : vnEntropyNat maxMixed2 = Real.log 2 := by
      have hdiag : maxMixed2 = Matrix.diagonal (fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)) := by
        ext a b; by_cases h : a = b <;> simp [maxMixed2, h]
      rw [hdiag, vnEntropyNat_diag (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ => by norm_num) (by simp)]
      simp [shannonEntNat, one_div, Real.log_inv]
    rw [hSmax]; rfl
  rw [← hval]
  exact le_csSup hbdd ⟨1, 1, Nat.one_pos, Nat.one_pos, ρ0, hsym0, rfl⟩

/-! ### Symmetric witness for `n = 1, m = 2` achieving `R_hash + (D_E - D_B)` -/

/-- The `8 × 8` symmetric side-channel witness state
`(1/2) (P_{k,+} ⊗ |ψ_+⟩⟨ψ_+| ⊗ |ψ_+⟩⟨ψ_+| + P_{k,-} ⊗ |ψ_-⟩⟨ψ_-| ⊗ |ψ_-⟩⟨ψ_-|)`
for `k ∈ {1,2,3}` and `t ∈ [0, 1]`. Its reduced state on `A ⊗ F` is identically `witnessMat k t`. -/
def symWitnessMat (k : Fin 4) (t : ℝ) : Matrix (Fin (2 ^ 1 * (2 * 2))) (Fin (2 ^ 1 * (2 * 2))) ℂ :=
  ((1 / 2 : ℝ) : ℂ) •
    (kronMat (pauliProj k 1) (kronMat (witnessRefPure t 1) (witnessRefPure t 1)) +
     kronMat (pauliProj k (-1)) (kronMat (witnessRefPure t (-1)) (witnessRefPure t (-1))))

theorem symWitnessMat_posSemidef (k : Fin 4) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (symWitnessMat k t).PosSemidef := by
  unfold symWitnessMat
  have h1 := kronMat_posSemidef (pauliProj_posSemidef k (Or.inl rfl))
    (kronMat_posSemidef (witnessRefPure_posSemidef ht0 ht1 (Or.inl rfl))
      (witnessRefPure_posSemidef ht0 ht1 (Or.inl rfl)))
  have h2 := kronMat_posSemidef (pauliProj_posSemidef k (Or.inr rfl))
    (kronMat_posSemidef (witnessRefPure_posSemidef ht0 ht1 (Or.inr rfl))
      (witnessRefPure_posSemidef ht0 ht1 (Or.inr rfl)))
  exact (h1.add h2).smul (by positivity)

theorem symWitnessMat_sym (k : Fin 4) (t : ℝ) :
    permConj (swapFF' 1 2) (symWitnessMat k t) = symWitnessMat k t := by
  ext r c
  let pr := finProdFinEquiv.symm r
  let pr2 := finProdFinEquiv.symm pr.2
  let pc := finProdFinEquiv.symm c
  let pc2 := finProdFinEquiv.symm pc.2
  have hr : r = finProdFinEquiv (pr.1, finProdFinEquiv (pr2.1, pr2.2)) := by
    show r = finProdFinEquiv (pr.1, finProdFinEquiv (finProdFinEquiv.symm pr.2))
    rw [Equiv.apply_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  have hc : c = finProdFinEquiv (pc.1, finProdFinEquiv (pc2.1, pc2.2)) := by
    show c = finProdFinEquiv (pc.1, finProdFinEquiv (finProdFinEquiv.symm pc.2))
    rw [Equiv.apply_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  have hsr : (swapFF' 1 2).symm r = finProdFinEquiv (pr.1, finProdFinEquiv (pr2.2, pr2.1)) := by
    apply (swapFF' 1 2).injective; rw [Equiv.apply_symm_apply, hr]; simp [swapFF']
  have hsc : (swapFF' 1 2).symm c = finProdFinEquiv (pc.1, finProdFinEquiv (pc2.2, pc2.1)) := by
    apply (swapFF' 1 2).injective; rw [Equiv.apply_symm_apply, hc]; simp [swapFF']
  simp only [permConj, Matrix.of_apply, hsr, hsc, symWitnessMat, Matrix.smul_apply, Matrix.add_apply]
  rw [hr, hc]
  simp only [kronMat_finProdFinEquiv (by norm_num : (0 : ℕ) < 2 * 2) (by norm_num : (0 : ℕ) < 2 * 2),
    kronMat_finProdFinEquiv (by norm_num : (0 : ℕ) < 2) (by norm_num : (0 : ℕ) < 2)]
  ring

theorem symWitnessMat_traceOutF' (k : Fin 4) (t : ℝ) :
    traceOutF' 1 2 (symWitnessMat k t) = witnessMat k t := by
  ext r c
  let pr := finProdFinEquiv.symm r
  let pc := finProdFinEquiv.symm c
  have hr : r = finProdFinEquiv (pr.1, pr.2) := by
    rw [Prod.mk.eta]; exact (finProdFinEquiv.apply_symm_apply r).symm
  have hc : c = finProdFinEquiv (pc.1, pc.2) := by
    rw [Prod.mk.eta]; exact (finProdFinEquiv.apply_symm_apply c).symm
  simp only [traceOutF', partialTraceB, permConj, Matrix.of_apply, symWitnessMat, witnessMat,
    Matrix.smul_apply, Matrix.add_apply]
  have hidx : ∀ (x : Fin (2 ^ 1 * 2)) (px : Fin 2 × Fin 2) (_ : x = finProdFinEquiv (px.1, px.2)) (j : Fin 2),
      (finCongr (Nat.mul_assoc (2 ^ 1) 2 2).symm).symm ⟨x.1 * 2 + j.1, by nlinarith [x.2, j.2]⟩ =
      finProdFinEquiv (px.1, finProdFinEquiv (px.2, j)) := by
    intro x px hx j; apply Fin.ext; rw [hx]; simp [finProdFinEquiv]; ring
  simp_rw [hidx r pr hr, hidx c pc hc,
    kronMat_finProdFinEquiv (by norm_num : (0 : ℕ) < 2 * 2) (by norm_num : (0 : ℕ) < 2 * 2),
    kronMat_finProdFinEquiv (by norm_num : (0 : ℕ) < 2) (by norm_num : (0 : ℕ) < 2)]
  rw [hr, hc, kronMat_finProdFinEquiv (by norm_num : (0 : ℕ) < 2) (by norm_num : (0 : ℕ) < 2),
    kronMat_finProdFinEquiv (by norm_num : (0 : ℕ) < 2) (by norm_num : (0 : ℕ) < 2)]
  have htr1 : ∑ j : Fin 2, witnessRefPure t 1 j j = 1 := witnessRefPure_trace t 1
  have htr2 : ∑ j : Fin 2, witnessRefPure t (-1) j j = 1 := witnessRefPure_trace t (-1)
  simp only [smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, htr1, htr2, mul_one]

/-- **Remark 2 (witness lower bound)**: for every `k ≠ 0` and `t ∈ [0, 1]`,
the `8 × 8` symmetric witness achieves `ssCoherentInfo = R_hash + (localDivE - localDivB)`
at `witnessState k hk ht0 ht1`. -/
theorem remark2_Qss_witness_ge (hDPI : PartialTraceDPI)
    (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin 4, p i = 1)
    {U : ℝ} (hlocal : ∀ (m : ℕ) (_hm : 0 < m) (ρ : DensityMatrix (2 * m)),
      localDivE p m ρ - localDivB p m ρ ≤ U)
    (k : Fin 4) (hk : k ≠ 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    hashingRate p + (localDivE p 2 (witnessState k hk ht0 ht1) -
      localDivB p 2 (witnessState k hk ht0 ht1)) ≤
      symmetricSideCapacity p hp_nn hp_sum := by
  have hbdd : BddAbove { r : ℝ | ∃ (n m : ℕ), 0 < n ∧ 0 < m ∧
      ∃ ρ : DensityMatrix (2 ^ n * (m * m)),
        IsSymmetricSideInput n m ρ ∧ r = ssCoherentInfo p hp_nn hp_sum n m ρ } := by
    refine ⟨hashingRate p + U, ?_⟩
    rintro r ⟨n, m, hn, hm, ρ, hsym, rfl⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    unfold ssCoherentInfo
    rw [traceOutF_eq_traceOutF' hsym, div_le_iff₀ hn_pos]
    let ρF : DensityMatrix (2 ^ n * m) :=
      ⟨traceOutF' n m ρ.mat, traceOutF'_posSemidef n m ρ.posSemidef,
       (traceOutF'_trace n m ρ.mat).trans ρ.trace_one⟩
    have hind := lemma1_channels_ind hDPI p hp_nn hp_sum (le_refl (0 : ℝ))
      (fun m' hm' ρ' => by simpa using hlocal m' hm' ρ') n m hm ρF
    simp only [zero_mul, add_zero] at hind
    linarith
  have htr_sym : (symWitnessMat k t).trace = 1 := by
    rw [← traceOutF'_trace 1 2, symWitnessMat_traceOutF' k t]
    exact (witnessState k hk ht0 ht1).trace_one
  let ρw : DensityMatrix (2 ^ 1 * (2 * 2)) :=
    ⟨symWitnessMat k t, symWitnessMat_posSemidef k ht0 ht1, htr_sym⟩
  have hsymw : IsSymmetricSideInput 1 2 ρw := symWitnessMat_sym k t
  have hval : ssCoherentInfo p hp_nn hp_sum 1 2 ρw =
      hashingRate p + (localDivE p 2 (witnessState k hk ht0 ht1) -
        localDivB p 2 (witnessState k hk ht0 ht1)) := by
    unfold ssCoherentInfo
    rw [traceOutF_eq_traceOutF' hsymw, Nat.cast_one, div_one]
    have htrF : traceOutF' 1 2 ρw.mat = (witnessState k hk ht0 ht1).mat :=
      symWitnessMat_traceOutF' k t
    rw [htrF]
    have hent := localDivE_sub_localDivB_eq_entropy hp_nn hp_sum (by norm_num : (0 : ℕ) < 2)
      (witnessState k hk ht0 ht1)
    have hB_eq : channelLeftExt (pauliPowerChannel p hp_nn hp_sum 1) 2 (witnessState k hk ht0 ht1).mat =
        pauliBExt p 2 (witnessState k hk ht0 ht1).mat := by
      rw [← channelLeftExt_pauliB p hp_nn hp_sum]
      unfold channelLeftExt pauliPowerChannel pauliQuantumChannel
      dsimp only
      refine Finset.sum_congr rfl fun i _ => ?_
      have hK : kronPowerMat 1 (fun j => ((Real.sqrt (p (base4Digit 1 i j)) : ℝ) : ℂ) • pauliMat (base4Digit 1 i j)) =
          ((Real.sqrt (p i) : ℝ) : ℂ) • pauliMat i := by
        have hd : base4Digit 1 i ⟨0, by norm_num⟩ = i := by
          ext; simp [base4Digit, Nat.mod_eq_of_lt i.2]
        change kronMat (Matrix.of fun _ _ => (1 : ℂ))
          (((Real.sqrt (p (base4Digit 1 i ⟨0, by norm_num⟩)) : ℝ) : ℂ) • pauliMat (base4Digit 1 i ⟨0, by norm_num⟩)) = _
        rw [hd]; ext r c; fin_cases r <;> fin_cases c <;> simp [kronMat]
      rw [hK]
    have hE_eq : channelLeftExt (compPowerChannel p hp_nn hp_sum 1) 2 (witnessState k hk ht0 ht1).mat =
        pauliEExt p 2 (witnessState k hk ht0 ht1).mat := by
      rw [← channelLeftExt_pauliE p hp_nn hp_sum (by norm_num : (0 : ℕ) < 2)]
      let E := pauliCompChannel p hp_nn hp_sum
      let EK : Fin 2 → Matrix (Fin 4) (Fin 2) ℂ := fun i => E.kraus i
      change ∑ idx : Fin (1 * 2),
          kronMat (kronMat (1 : Matrix (Fin 1) (Fin 1) ℂ) (EK ⟨idx.1 % 2, Nat.mod_lt _ (by norm_num)⟩))
            (1 : Matrix (Fin 2) (Fin 2) ℂ) * (witnessState k hk ht0 ht1).mat *
          (kronMat (kronMat (1 : Matrix (Fin 1) (Fin 1) ℂ) (EK ⟨idx.1 % 2, Nat.mod_lt _ (by norm_num)⟩))
            (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ =
        ∑ b : Fin 2,
          kronMat (EK b) (1 : Matrix (Fin 2) (Fin 2) ℂ) * (witnessState k hk ht0 ht1).mat *
          (kronMat (EK b) (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ
      let e2 : Fin 2 ≃ Fin (1 * 2) := finCongr (one_mul 2).symm
      rw [← Equiv.sum_comp e2]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hb : (⟨(e2 b).1 % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = b := by
        ext; simp [e2, Nat.mod_eq_of_lt b.2]
      have hK : kronMat (1 : Matrix (Fin 1) (Fin 1) ℂ) (EK ⟨(e2 b).1 % 2, Nat.mod_lt _ (by norm_num)⟩) =
          EK b := by
        have h1_mat : ∀ a c : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℂ) a c = 1 := fun a c => by
          rw [Subsingleton.elim a c]; simp
        rw [hb]; ext r c
        have hr : r.1 % 4 = r.1 := Nat.mod_eq_of_lt (by have := r.2; omega)
        have hc : c.1 % 2 = c.1 := Nat.mod_eq_of_lt (by have := c.2; omega)
        simp [kronMat, h1_mat, hr, hc]
      rw [hK]
    rw [hB_eq, hE_eq]; linarith
  rw [← hval]
  exact le_csSup hbdd ⟨1, 2, Nat.one_pos, by norm_num, ρw, hsymw, rfl⟩

/-- **Remark 2 (combined bounds for BB84)**:
for `0 < q ≤ 10^{-3}`, `R_hash ≤ Q_ss ≤ R_hash + Δ` and `Δ ≤ theorem1U q (4 q + q^2)`. -/
theorem remark2_bb84_bounds (hF : FrenkelDivIntegral) (hDPI : PartialTraceDPI)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 1000) :
    let p := bb84Law q
    let hp_nn := bb84Law_nonneg hq0.le (by linarith)
    let hp_sum := bb84Law_sum q
    hashingRate p ≤ symmetricSideCapacity p hp_nn hp_sum ∧
    symmetricSideCapacity p hp_nn hp_sum ≤ hashingRate p + localGapSup p ∧
    localGapSup p ≤ theorem1U q (4 * q + q ^ 2) := by
  intro p hp_nn hp_sum
  have hloc_U : ∀ (m : ℕ) (_hm : 0 < m) (ρ : DensityMatrix (2 * m)),
      localDivE p m ρ - localDivB p m ρ ≤ theorem1U q (4 * q + q ^ 2) := by
    intro m hm ρ
    have h1 := theorem1_local_bb84_actual hq0 hq1 hm ρ hF
    have hB := localDivB_nonneg hp_nn hp_sum hm ρ
    nlinarith [sq_nonneg q]
  have hbdd : BddAbove { r : ℝ | ∃ (m : ℕ) (_ : 0 < m) (ρ : DensityMatrix (2 * m)),
      r = localDivE p m ρ - localDivB p m ρ } :=
    ⟨theorem1U q (4 * q + q ^ 2), by rintro r ⟨m, hm, ρ, rfl⟩; exact hloc_U m hm ρ⟩
  have hloc_Δ : ∀ (m : ℕ) (_hm : 0 < m) (ρ : DensityMatrix (2 * m)),
      localDivE p m ρ - localDivB p m ρ ≤ localGapSup p :=
    fun m hm ρ => le_csSup hbdd ⟨m, hm, ρ, rfl⟩
  exact ⟨hashingRate_le_symmetricSideCapacity hDPI p hp_nn hp_sum hloc_U,
         symmetricSideCapacity_le_of_local hDPI p hp_nn hp_sum (localGapSup p) hloc_Δ,
         localGapSup_le_bb84 hq0 hq1 hF⟩

/-- **Remark 2 (strict inequality `Q_ss > R_hash` for BB84 at every `0 < q < 1/2`)**
under any uniform local upper bound `U`. -/
theorem remark2_bb84_strict_gt (hDPI : PartialTraceDPI)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    {U : ℝ} (hlocal : ∀ (m : ℕ) (_hm : 0 < m) (ρ : DensityMatrix (2 * m)),
      localDivE (bb84Law q) m ρ - localDivB (bb84Law q) m ρ ≤ U) :
    hashingRate (bb84Law q) <
      symmetricSideCapacity (bb84Law q) (bb84Law_nonneg hq0.le (by linarith)) (bb84Law_sum q) := by
  have hp_pos : ∀ i : Fin 4, 0 < bb84Law q i := by
    intro i; fin_cases i <;> simp [bb84Law] <;> nlinarith
  have hp_nn : ∀ i : Fin 4, 0 ≤ bb84Law q i := fun i => (hp_pos i).le
  obtain ⟨t, ht0, ht1, hpos⟩ := bb84_witness_pos_all_q hq0 hq1
  have hE := witnessState_relEntropyE_eq (bb84Law q) hp_pos (bb84Law_sum q) 1 ht0 ht1
  have hB := witnessState_relEntropyB_eq (bb84Law q) hp_nn (bb84Law_sum q) 1 (by decide) ht0 ht1
  have hgap_eq := witnessState_localDiv_sub_eq (bb84Law q) hp_nn 1 (by decide) ht0.le (by linarith)
  have hge := remark2_Qss_witness_ge hDPI (bb84Law q) hp_nn (bb84Law_sum q) hlocal
    1 (by decide) ht0.le (by linarith)
  unfold witnessGain at hpos
  linarith

/-- **Remark 2 (exact exponent `-1/4` for `Q_ss - R_hash` on BB84)**:
`lim_{q ↓ 0} q ln(Q_ss(q) - R_hash(q)) / ln(1/q) = -1/4`. -/
theorem remark2_bb84_exponent (hF : FrenkelDivIntegral) (hDPI : PartialTraceDPI) :
    Tendsto (fun q : ℝ =>
      q * Real.log (if h : 0 < q ∧ q ≤ 1 / 1000 then
        symmetricSideCapacity (bb84Law q)
          (bb84Law_nonneg h.1.le (by linarith [h.2])) (bb84Law_sum q) -
          hashingRate (bb84Law q)
      else 1) / Real.log (1 / q))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / 4 : ℝ))) := by
  refine theorem2_concrete_bb84 (fun q =>
    if h : 0 < q ∧ q ≤ 1 / 1000 then
      symmetricSideCapacity (bb84Law q)
        (bb84Law_nonneg h.1.le (by linarith [h.2])) (bb84Law_sum q) -
        hashingRate (bb84Law q)
    else 1) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 1000)] with q hq
    have hcond : 0 < q ∧ q ≤ 1 / 1000 := ⟨hq.1, hq.2.le⟩
    rw [dif_pos hcond]
    obtain ⟨_, hle, hΔ⟩ := remark2_bb84_bounds hF hDPI hq.1 hq.2.le
    linarith
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 1000)] with q hq t ht0 ht1
    have hcond : 0 < q ∧ q ≤ 1 / 1000 := ⟨hq.1, hq.2.le⟩
    rw [dif_pos hcond]
    have hp_nn : ∀ i, 0 ≤ bb84Law q i := bb84Law_nonneg hq.1.le (by linarith [hq.2])
    have hloc_U : ∀ (m : ℕ) (_hm : 0 < m) (ρ : DensityMatrix (2 * m)),
        localDivE (bb84Law q) m ρ - localDivB (bb84Law q) m ρ ≤ theorem1U q (4 * q + q ^ 2) := by
      intro m hm ρ
      have h1 := theorem1_local_bb84_actual hq.1 hq.2.le hm ρ hF
      have hB := localDivB_nonneg hp_nn (bb84Law_sum q) hm ρ
      nlinarith [sq_nonneg q]
    have hge := remark2_Qss_witness_ge hDPI (bb84Law q) hp_nn (bb84Law_sum q) hloc_U
      1 (by decide) ht0.le (by linarith)
    rw [witnessState_localDiv_sub_eq (bb84Law q) hp_nn 1 (by decide) ht0.le (by linarith)] at hge
    linarith

end

end InfoTheory.PaperProofs.PauliHashingGap

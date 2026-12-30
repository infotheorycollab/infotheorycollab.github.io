import InfoTheory.PaperProofs.PauliHashingGapSupport.PermConjAndFactor

/-!
# Inductive Lemma 1 for Actual Channels and Theorem 1 Capacity (Items 5 & 7)

Closes Handover Items 5 and 7:
- `lemma1_channels_ind`: inductive entropy-divergence bound on `2^n * m` with arbitrary
  side-information dimension `m > 0`, using `localDivE_sub_localDivB_eq_entropy`,
  `PartialTraceDPI`, and exact product-target additivity.
- `lemma1_channels`: specialization to `m = 1` on `Core.Quantum.coherentInfoN`, proving
  `G + γ L_B ≤ n U`.
- `theorem1_block_bb84_actual`, `theorem1_block_genPauli_actual`: actual `n`-qubit block bounds
  for BB84 and general Pauli laws (including vanishing components) without `hblock`.
- `theorem1_quantumCapacity_bb84_actual`, `theorem1_quantumCapacity_genPauli_actual`:
  Theorem 1 directly on `Core.Quantum.quantumCapacity` without `hblock`, allowing vanishing
  Pauli components.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

private theorem lemma1_step_arith {γ : ℝ} {n : ℕ}
    {sB1 sB2 sE1 sE2 sBE1 sBE2 rH dB_next dB_prev dB_loc lE lB u : ℝ}
    (h1 : lE - (1 - γ) * lB ≤ u)
    (h2 : lE - lB = sB1 - sBE2 - rH)
    (h3 : sBE1 - sE1 - (n : ℝ) * rH + γ * dB_prev ≤ (n : ℝ) * u)
    (h4 : γ * dB_loc ≤ γ * lB)
    (h5 : dB_next = dB_loc + dB_prev)
    (h6 : sB1 = sB2) (h7 : sBE1 = sBE2) (h8 : sE1 = sE2) :
    sB2 - sE2 - ((n + 1 : ℕ) : ℝ) * rH + γ * dB_next ≤ ((n + 1 : ℕ) : ℝ) * u := by
  subst h6; subst h7; subst h8; push_cast
  have h1' : lE - lB + γ * lB ≤ u := by
    linarith only [h1, show (1 - γ) * lB = lB - γ * lB from by ring]
  have h5' : γ * dB_next = γ * dB_loc + γ * dB_prev := by rw [h5, mul_add]
  linarith only [h1', h2, h3, h4, h5']

/-- **Inductive Lemma 1 for actual channels** (with arbitrary side-information dimension `m > 0`).
Proves both **Lemma 1** (`m = 1`) and **Remark 2** (`γ = 0`, arbitrary `m`) in one unified
induction on `n`. -/
theorem lemma1_channels_ind (hDPI : PartialTraceDPI)
    (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin 4, p i = 1)
    {γ U : ℝ} (hγ : 0 ≤ γ)
    (hlocal : ∀ (m : ℕ) (_hm : 0 < m) (ρ : DensityMatrix (2 * m)),
      localDivE p m ρ - (1 - γ) * localDivB p m ρ ≤ U) :
    ∀ (n m : ℕ) (_hm : 0 < m) (ρ : DensityMatrix (2 ^ n * m)),
      vnEntropyNat (channelLeftExt (pauliPowerChannel p hp_nn hp_sum n) m ρ.mat) -
        vnEntropyNat (channelLeftExt (compPowerChannel p hp_nn hp_sum n) m ρ.mat) -
        (n : ℝ) * hashingRate p +
        γ * relEntropyNat
          (partialTraceB (channelLeftExt (pauliPowerChannel p hp_nn hp_sum n) m ρ.mat))
          (maxMixedN n).mat ≤
        (n : ℝ) * U := by
  intro n
  induction n with
  | zero =>
    intro m hm ρ
    rw [channelLeftExt_zero_pauli, channelLeftExt_zero_comp]
    have hptB : partialTraceB (dA := 2 ^ 0) (dB := m) ρ.mat = (maxMixedN 0).mat := by
      ext r c
      have hr : r = ⟨0, by simp⟩ := Fin.ext (by have := r.2; simp at this; omega)
      have hc : c = ⟨0, by simp⟩ := Fin.ext (by have := c.2; simp at this; omega)
      subst hr; subst hc
      simp only [partialTraceB, maxMixedN, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, pow_zero, Nat.cast_one, div_one, Complex.ofReal_one]
      have htr : ∑ j : Fin m, ρ.mat ⟨0 * m + j.1, by simp [j.2]⟩ ⟨0 * m + j.1, by simp [j.2]⟩ =
          ρ.mat.trace := by
        simp only [Matrix.trace, Matrix.diag, zero_mul, zero_add]
        let e : Fin m ≃ Fin (2 ^ 0 * m) := finCongr (by simp)
        rw [← Equiv.sum_comp e]; rfl
      rw [htr, ρ.trace_one]
    rw [hptB, relEntropyNat_maxMixedN_eq 0 (maxMixedN 0).trace_one]
    have hS0 : vnEntropyNat (maxMixedN 0).mat = 0 := by
      have h1 : (maxMixedN 0).mat = (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ) := by
        ext r c
        have hr : r = ⟨0, by simp⟩ := Fin.ext (by have := r.2; simp at this; omega)
        have hc : c = ⟨0, by simp⟩ := Fin.ext (by have := c.2; simp at this; omega)
        subst hr; subst hc; simp [maxMixedN]
      have hH : (maxMixedN 0).mat.IsHermitian := (maxMixedN 0).posSemidef.isHermitian
      have heig : ∀ i : Fin (2 ^ 0), hH.eigenvalues i = 1 := by
        intro i
        have hi : i = ⟨0, by simp⟩ := Fin.ext (by have := i.2; simp at this; omega)
        subst hi
        let U : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ := hH.eigenvectorUnitary
        have hspec : (maxMixedN 0).mat = U *
            Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * Uᴴ := by
          simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
            RCLike.ofReal_eq_complex_ofReal] using hH.spectral_theorem
        have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
        have htr : ∑ j : Fin (2 ^ 0), (hH.eigenvalues j : ℂ) = 1 := by
          rw [← Matrix.trace_diagonal, ← (maxMixedN 0).trace_one]
          conv_rhs => rw [hspec]
          rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]
        rw [Finset.sum_eq_single ⟨0, by simp⟩] at htr
        · exact Complex.ofReal_injective (by simpa [Complex.ofReal_one] using htr)
        · intro x _ hx; exact absurd (Fin.ext (by have := x.2; simp at this; omega)) hx
        · intro h; exact absurd (Finset.mem_univ _) h
      simp [vnEntropyNat, matEntropy, hH, heig, negPLogP, log2]
    rw [hS0]; simp
  | succ n ih =>
    intro m hm ρ
    let B_n := pauliPowerChannel p hp_nn hp_sum n
    let E_n := compPowerChannel p hp_nn hp_sum n
    let B_1 := pauliQuantumChannel p hp_nn hp_sum
    let E_1 := pauliCompChannel p hp_nn hp_sum
    have h2n_pos : 0 < 2 ^ n := by positivity
    have h2nm_pos : 0 < 2 ^ n * m := Nat.mul_pos h2n_pos hm
    have h2m_pos : 0 < 2 * m := Nat.mul_pos (by norm_num) hm
    have h4m_pos : 0 < 4 * m := Nat.mul_pos (by norm_num) hm
    let ρ' : Matrix (Fin ((2 ^ n * 2) * m)) (Fin ((2 ^ n * 2) * m)) ℂ := ρ.mat
    -- 1. Form τ = (id_2 ⊗ B_n ⊗ id_m)(ρ) on 2 * (2^n * m) and apply hlocal + entropy identity!
    let ρ_assoc : Matrix (Fin (2 ^ n * (2 * m))) (Fin (2 ^ n * (2 * m))) ℂ :=
      permConj (assocMulEquiv (2 ^ n) 2 m) ρ'
    let σ_B : Matrix (Fin (2 ^ n * (2 * m))) (Fin (2 ^ n * (2 * m))) ℂ :=
      channelLeftExt B_n (2 * m) ρ_assoc
    let τ_mat : Matrix (Fin (2 * (2 ^ n * m))) (Fin (2 * (2 ^ n * m))) ℂ :=
      permConj (swapLeftMid (2 ^ n) 2 m) (permConj (assocMulEquiv (2 ^ n) 2 m).symm σ_B)
    have hτ_psd : τ_mat.PosSemidef :=
      permConj_posSemidef _ (permConj_posSemidef _
        (channelLeftExt_posSemidef B_n (2 * m) (permConj_posSemidef _ ρ.posSemidef)))
    have hτ_tr : τ_mat.trace = 1 := by
      dsimp only [τ_mat, σ_B, ρ_assoc]
      rw [permConj_trace, permConj_trace, channelLeftExt_trace, permConj_trace]
      exact ρ.trace_one
    let τ : DensityMatrix (2 * (2 ^ n * m)) := ⟨τ_mat, hτ_psd, hτ_tr⟩
    have hloc := hlocal (2 ^ n * m) h2nm_pos τ
    have hent := localDivE_sub_localDivB_eq_entropy hp_nn hp_sum h2nm_pos τ
    have hB_next : permConj (swapLeftMid (2 ^ n) 2 m)
        (channelLeftExt (pauliPowerChannel p hp_nn hp_sum (n + 1)) m ρ') =
        pauliBExt p (2 ^ n * m) τ.mat := by
      rw [← channelLeftExt_pauliB p hp_nn hp_sum]
      exact channelLeftExt_tensor_factor B_n B_1 (pauliPowerChannel p hp_nn hp_sum (n + 1))
        (pauliPowerChannel_succ_factor p hp_nn hp_sum n m) ρ'
    have hSB_eq : vnEntropyNat (pauliBExt p (2 ^ n * m) τ.mat) =
        vnEntropyNat (channelLeftExt (pauliPowerChannel p hp_nn hp_sum (n + 1)) m ρ.mat) := by
      calc vnEntropyNat (pauliBExt p (2 ^ n * m) τ.mat)
          = vnEntropyNat (permConj (swapLeftMid (2 ^ n) 2 m)
              (channelLeftExt (pauliPowerChannel p hp_nn hp_sum (n + 1)) m ρ')) := by rw [hB_next]
        _ = vnEntropyNat (channelLeftExt (pauliPowerChannel p hp_nn hp_sum (n + 1)) m ρ') :=
            vnEntropyNat_permConj _ _
        _ = vnEntropyNat (channelLeftExt (pauliPowerChannel p hp_nn hp_sum (n + 1)) m ρ.mat) := rfl
    -- 2. Form ρ_E = (id_{2^n} ⊗ E_1 ⊗ id_m)(ρ) on 2^n * (4 * m) and apply ih!
    let ρ_E_mat : Matrix (Fin (2 ^ n * (4 * m))) (Fin (2 ^ n * (4 * m))) ℂ :=
      permConj (assocMulEquiv (2 ^ n) 4 m)
        (permConj (swapLeftMid (2 ^ n) 4 m).symm
          (channelLeftExt E_1 (2 ^ n * m) (permConj (swapLeftMid (2 ^ n) 2 m) ρ')))
    have hρE_psd : ρ_E_mat.PosSemidef :=
      permConj_posSemidef _ (permConj_posSemidef _
        (channelLeftExt_posSemidef E_1 (2 ^ n * m) (permConj_posSemidef _ ρ.posSemidef)))
    have hρE_tr : ρ_E_mat.trace = 1 := by
      dsimp only [ρ_E_mat]
      rw [permConj_trace, permConj_trace, channelLeftExt_trace, permConj_trace]
      exact ρ.trace_one
    let ρ_E : DensityMatrix (2 ^ n * (4 * m)) := ⟨ρ_E_mat, hρE_psd, hρE_tr⟩
    have hih := ih (4 * m) h4m_pos ρ_E
    -- Hybrid channel BE = B_n ⊗ E_1 links channelLeftExt B_n (4*m) ρ_E to pauliEExt p (2^n * m) τ!
    let BE : QuantumChannel (2 ^ n * 2) (2 ^ n * 4) :=
      { numKraus := B_n.numKraus * E_1.numKraus
        kraus := fun idx =>
          let q := finProdFinEquiv.symm idx
          kronMat (B_n.kraus q.1) (E_1.kraus q.2)
        tracePreserving := by
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
          simp only [Equiv.symm_apply_apply, kronMat_conjTranspose, kronMat_mul]
          have h1 : ∀ a : Fin B_n.numKraus,
              ∑ b : Fin E_1.numKraus, kronMat ((B_n.kraus a)ᴴ * B_n.kraus a) ((E_1.kraus b)ᴴ * E_1.kraus b) =
              kronMat ((B_n.kraus a)ᴴ * B_n.kraus a) 1 := by
            intro a; rw [← E_1.tracePreserving]; ext r c; simp [kronMat, Matrix.sum_apply, Finset.mul_sum]
          simp_rw [h1]
          have h2 : ∑ a : Fin B_n.numKraus,
              kronMat ((B_n.kraus a)ᴴ * B_n.kraus a) (1 : Matrix (Fin 2) (Fin 2) ℂ) =
              kronMat (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [← B_n.tracePreserving]; ext r c; simp [kronMat, Matrix.sum_apply, Finset.sum_mul]
          exact h2.trans (kronMat_one _ _) }
    have hBE_fac : ∀ M : Matrix (Fin ((2 ^ n * 2) * m)) (Fin ((2 ^ n * 2) * m)) ℂ,
        channelLeftExt BE m M =
          ∑ a : Fin B_n.numKraus, ∑ b : Fin E_1.numKraus,
            kronMat (kronMat (B_n.kraus a) (E_1.kraus b)) (1 : Matrix (Fin m) (Fin m) ℂ) * M *
            (kronMat (kronMat (B_n.kraus a) (E_1.kraus b)) (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ := by
      intro M; unfold channelLeftExt
      rw [← Equiv.sum_comp (finProdFinEquiv (m := B_n.numKraus) (n := E_1.numKraus)),
        Fintype.sum_prod_type]
      simp [BE]
    have hS_BE_eq : vnEntropyNat (channelLeftExt B_n (4 * m) ρ_E.mat) =
        vnEntropyNat (pauliEExt p (2 ^ n * m) τ.mat) := by
      have h1 := channelLeftExt_tensor_factor B_n E_1 BE hBE_fac ρ'
      have h2 := channelLeftExt_tensor_factor_rev B_n E_1 BE hBE_fac ρ'
      rw [← channelLeftExt_pauliE p hp_nn hp_sum h2nm_pos]
      calc vnEntropyNat (channelLeftExt B_n (4 * m) ρ_E.mat)
          = vnEntropyNat (permConj (assocMulEquiv (2 ^ n) 4 m) (channelLeftExt BE m ρ')) := by
            rw [← h2]
        _ = vnEntropyNat (channelLeftExt BE m ρ') := vnEntropyNat_permConj _ _
        _ = vnEntropyNat (permConj (swapLeftMid (2 ^ n) 4 m) (channelLeftExt BE m ρ')) :=
            (vnEntropyNat_permConj _ _).symm
        _ = vnEntropyNat (channelLeftExt E_1 (2 ^ n * m) τ.mat) := by rw [h1]
    have hS_Enext_eq : vnEntropyNat (channelLeftExt E_n (4 * m) ρ_E.mat) =
        vnEntropyNat (channelLeftExt (compPowerChannel p hp_nn hp_sum (n + 1)) m ρ.mat) := by
      have h2 := channelLeftExt_tensor_factor_rev E_n E_1 (compPowerChannel p hp_nn hp_sum (n + 1))
        (compPowerChannel_succ_factor p hp_nn hp_sum n m) ρ'
      calc vnEntropyNat (channelLeftExt E_n (4 * m) ρ_E.mat)
          = vnEntropyNat (permConj (assocMulEquiv (4 ^ n) 4 m)
              (channelLeftExt (compPowerChannel p hp_nn hp_sum (n + 1)) m ρ')) :=
            congrArg vnEntropyNat h2.symm
        _ = vnEntropyNat (channelLeftExt (compPowerChannel p hp_nn hp_sum (n + 1)) m ρ') :=
            vnEntropyNat_permConj _ _
        _ = vnEntropyNat (channelLeftExt (compPowerChannel p hp_nn hp_sum (n + 1)) m ρ.mat) := rfl
    -- 3. PartialTraceDPI + exact chain rule on D(β_{n+1} ‖ π_{2^{n+1}})!
    let β_next : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
      partialTraceB (channelLeftExt (pauliPowerChannel p hp_nn hp_sum (n + 1)) m ρ.mat)
    let β_prev : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
      partialTraceB (channelLeftExt B_n (4 * m) ρ_E.mat)
    let swapN : Fin (2 ^ (n + 1)) ≃ Fin (2 * 2 ^ n) :=
      (finProdFinEquiv (m := 2 ^ n) (n := 2)).symm.trans
        ((Equiv.prodComm (Fin (2 ^ n)) (Fin 2)).trans (finProdFinEquiv (m := 2) (n := 2 ^ n)))
    let e_dpi : Fin (2 * (2 ^ n * m)) ≃ Fin ((2 * 2 ^ n) * m) := (assocMulEquiv 2 (2 ^ n) m).symm
    let V_dpi := permConj e_dpi (pauliBExt p (2 ^ n * m) τ.mat)
    let W_dpi := permConj e_dpi (kronMat maxMixed2 (partialTraceA τ.mat))
    have hmax2_psd : maxMixed2.PosSemidef := by
      have h : maxMixed2 = (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := rfl
      rw [h]; exact Matrix.PosSemidef.one.smul (by positivity)
    have hV_psd : V_dpi.PosSemidef := permConj_posSemidef _ (pauliBExt_posSemidef hp_nn τ.posSemidef)
    have hW_psd : W_dpi.PosSemidef := permConj_posSemidef _
      (kronMat_posSemidef hmax2_psd (partialTraceA_posSemidef τ.posSemidef))
    have hV_tr : V_dpi.trace = 1 := by
      dsimp only [V_dpi]
      rw [permConj_trace, ← channelLeftExt_pauliB p hp_nn hp_sum, channelLeftExt_trace, τ.trace_one]
    have hW_tr : W_dpi.trace = 1 := by
      dsimp only [W_dpi]; rw [permConj_trace, kronMat_trace]
      have h1 : maxMixed2.trace = 1 := by simp [maxMixed2, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      have h2 : (partialTraceA τ.mat).trace = 1 := by
        rw [← τ.trace_one]
        simp only [partialTraceA, Matrix.trace, Matrix.diag, Matrix.of_apply]
        rw [Finset.sum_comm]
        symm
        rw [← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := 2 ^ n * m)), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
        have he : finProdFinEquiv (a, j) = ⟨a.1 * (2 ^ n * m) + j.1, by nlinarith [a.2, j.2]⟩ := by
          ext; simp [finProdFinEquiv]; ring
        rw [he]
      rw [h1, h2, mul_one]
    have hptA_B : partialTraceA (pauliBExt p (2 ^ n * m) τ.mat) = partialTraceA τ.mat := by
      rw [← channelLeftExt_pauliB p hp_nn hp_sum]
      exact partialTraceA_channelLeftExt h2nm_pos B_1 τ.mat
    have hle4 : ((4 : ℂ) • W_dpi - V_dpi).PosSemidef := by
      have h1 := posSemidef_le_four_kron_maxMixed (pauliBExt_posSemidef hp_nn τ.posSemidef)
      rw [hptA_B] at h1
      have hlin : (4 : ℂ) • W_dpi - V_dpi =
          permConj e_dpi ((4 : ℂ) • kronMat maxMixed2 (partialTraceA τ.mat) - pauliBExt p (2 ^ n * m) τ.mat) := by
        ext r c; simp [W_dpi, V_dpi, permConj]
      rw [hlin]; exact permConj_posSemidef _ h1
    have hdpi := (hDPI V_dpi W_dpi hV_psd hW_psd hV_tr hW_tr
      (fun hWH i hi => support_of_le_four hV_psd hle4 hWH i hi)).2
    -- Identify partialTraceB V_dpi = permConj swapN β_next and partialTraceB W_dpi = kronMat maxMixed2 β_prev!
    have hptB_V : partialTraceB V_dpi = permConj swapN β_next := by
      ext r c
      simp only [V_dpi, β_next, partialTraceB, permConj, Matrix.of_apply]
      rw [← hB_next]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [permConj, Matrix.of_apply]
      have hidx : ∀ (x : Fin (2 * 2 ^ n)),
          (swapLeftMid (2 ^ n) 2 m).symm (e_dpi.symm ⟨x.1 * m + z.1, by nlinarith [x.2, z.2]⟩) =
          ⟨(swapN.symm x).1 * m + z.1, by
            have h := lt_of_lt_of_eq (swapN.symm x).2 (pow_succ 2 n); nlinarith [z.2]⟩ := by
        intro x
        let px := finProdFinEquiv.symm x
        have hx : x = finProdFinEquiv (px.1, px.2) := by
          rw [Prod.mk.eta]; exact (finProdFinEquiv.apply_symm_apply x).symm
        have he1 : e_dpi.symm ⟨x.1 * m + z.1, by nlinarith [x.2, z.2]⟩ =
            finProdFinEquiv (px.1, finProdFinEquiv (px.2, z)) := by
          apply Fin.ext; rw [hx]
          simp [e_dpi, assocMulEquiv, finProdFinEquiv]; ring
        have hsw : swapN.symm x = finProdFinEquiv (px.2, px.1) := by
          apply swapN.injective; rw [Equiv.apply_symm_apply, hx]
          change finProdFinEquiv (px.1, px.2) =
            finProdFinEquiv (Equiv.prodComm (Fin (2 ^ n)) (Fin 2) (finProdFinEquiv.symm (finProdFinEquiv (px.2, px.1))))
          rw [Equiv.symm_apply_apply]; rfl
        rw [he1, hsw]
        simp only [swapLeftMid, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.prodCongr_symm,
          Equiv.refl_symm, Equiv.prodComm_symm, Equiv.trans_apply, Equiv.prodCongr_apply,
          Equiv.refl_apply, Prod.map_apply, Equiv.symm_apply_apply, Equiv.prodAssoc_symm_apply,
          Equiv.prodComm_apply, Prod.swap_prod_mk]
        apply Fin.ext; simp [finProdFinEquiv]; ring
      rw [hidx r, hidx c]; rfl
    have hptB_τ : partialTraceB (dA := 2 ^ n) (dB := m) (partialTraceA τ.mat) = β_prev := by
      -- Both equal B_n.applyMat (partialTraceB (dA := 2^n) (dB := 2*m) ρ_assoc)!
      have hL : partialTraceB (dA := 2 ^ n) (dB := m) (partialTraceA τ.mat) =
          partialTraceB (dA := 2 ^ n) (dB := 2 * m) σ_B := by
        ext r c
        simp only [partialTraceB, partialTraceA, τ, τ_mat, permConj, Matrix.of_apply, Equiv.symm_symm]
        rw [Finset.sum_comm]
        symm
        rw [← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := m)), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => ?_
        have hidx : ∀ (x : Fin (2 ^ n)),
            assocMulEquiv (2 ^ n) 2 m ((swapLeftMid (2 ^ n) 2 m).symm
              ⟨a.1 * (2 ^ n * m) + (x.1 * m + z.1), by nlinarith [a.2, x.2, z.2]⟩) =
            ⟨x.1 * (2 * m) + (finProdFinEquiv (a, z)).1, by nlinarith [x.2, (finProdFinEquiv (a, z)).2]⟩ := by
          intro x
          have h1 : (⟨a.1 * (2 ^ n * m) + (x.1 * m + z.1), by nlinarith [a.2, x.2, z.2]⟩ : Fin (2 * (2 ^ n * m))) =
              finProdFinEquiv (a, finProdFinEquiv (x, z)) := by
            apply Fin.ext; simp [finProdFinEquiv]; ring
          rw [h1]
          simp only [swapLeftMid, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.prodCongr_symm,
            Equiv.refl_symm, Equiv.prodComm_symm, Equiv.trans_apply, Equiv.prodCongr_apply,
            Equiv.refl_apply, Prod.map_apply, Equiv.symm_apply_apply, Equiv.prodAssoc_symm_apply,
            Equiv.prodComm_apply, Prod.swap_prod_mk]
          apply Fin.ext; simp [assocMulEquiv, finProdFinEquiv]; ring
        rw [hidx r, hidx c]
      have hR : β_prev = B_n.applyMat (partialTraceB (dA := 2 ^ n) (dB := 2 * m) ρ_assoc) := by
        dsimp only [β_prev]
        rw [partialTraceB_channelLeftExt h4m_pos B_n ρ_E.mat]
        congr 1
        ext r c
        simp only [partialTraceB, ρ_E, ρ_E_mat, permConj, Matrix.of_apply, Equiv.symm_symm]
        have hre : ∀ f : Fin (4 * m) → ℂ, ∑ x : Fin (4 * m), f x =
            ∑ a : Fin 4, ∑ z : Fin m, f (finProdFinEquiv (a, z)) := by
          intro f; rw [← Equiv.sum_comp (finProdFinEquiv (m := 4) (n := m)), Fintype.sum_prod_type]
        rw [hre]
        have hre2 : ∀ f : Fin (2 * m) → ℂ, ∑ x : Fin (2 * m), f x =
            ∑ u : Fin 2, ∑ z : Fin m, f (finProdFinEquiv (u, z)) := by
          intro f; rw [← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := m)), Fintype.sum_prod_type]
        rw [hre2, Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hptA := congrFun (congrFun
          (partialTraceA_channelLeftExt h2nm_pos E_1 (permConj (swapLeftMid (2 ^ n) 2 m) ρ'))
          (finProdFinEquiv (r, z))) (finProdFinEquiv (c, z))
        simp only [partialTraceA, Matrix.of_apply] at hptA
        convert hptA using 1
        · refine Finset.sum_congr rfl fun a _ => ?_
          have hidx : ∀ (x : Fin (2 ^ n)),
              swapLeftMid (2 ^ n) 4 m ((assocMulEquiv (2 ^ n) 4 m).symm
                ⟨x.1 * (4 * m) + (finProdFinEquiv (a, z)).1, by nlinarith [x.2, (finProdFinEquiv (a, z)).2]⟩) =
              ⟨a.1 * (2 ^ n * m) + (finProdFinEquiv (x, z)).1, by nlinarith [a.2, (finProdFinEquiv (x, z)).2]⟩ := by
            intro x
            have h1 : (assocMulEquiv (2 ^ n) 4 m).symm
                ⟨x.1 * (4 * m) + (finProdFinEquiv (a, z)).1, by nlinarith [x.2, (finProdFinEquiv (a, z)).2]⟩ =
                finProdFinEquiv (finProdFinEquiv (x, a), z) := by
              apply Fin.ext; simp [assocMulEquiv, finProdFinEquiv]; ring
            rw [h1]
            simp only [swapLeftMid, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
              Prod.map_apply, Equiv.symm_apply_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
              Equiv.prodAssoc_apply]
            apply Fin.ext; simp [finProdFinEquiv]; ring
          rw [hidx r, hidx c]; rfl
        · refine Finset.sum_congr rfl fun u _ => ?_
          simp only [ρ_assoc, permConj, Matrix.of_apply]
          have hidx : ∀ (x : Fin (2 ^ n)),
              (assocMulEquiv (2 ^ n) 2 m).symm
                ⟨x.1 * (2 * m) + (finProdFinEquiv (u, z)).1, by nlinarith [x.2, (finProdFinEquiv (u, z)).2]⟩ =
              (swapLeftMid (2 ^ n) 2 m).symm
                ⟨u.1 * (2 ^ n * m) + (finProdFinEquiv (x, z)).1, by nlinarith [u.2, (finProdFinEquiv (x, z)).2]⟩ := by
            intro x
            have h1 : (⟨u.1 * (2 ^ n * m) + (finProdFinEquiv (x, z)).1, by nlinarith [u.2, (finProdFinEquiv (x, z)).2]⟩ : Fin (2 * (2 ^ n * m))) =
                finProdFinEquiv (u, finProdFinEquiv (x, z)) := by
              apply Fin.ext; simp [finProdFinEquiv]; ring
            rw [h1]
            simp only [swapLeftMid, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.prodCongr_symm,
              Equiv.refl_symm, Equiv.prodComm_symm, Equiv.trans_apply, Equiv.prodCongr_apply,
              Equiv.refl_apply, Prod.map_apply, Equiv.symm_apply_apply, Equiv.prodAssoc_symm_apply,
              Equiv.prodComm_apply, Prod.swap_prod_mk]
            apply Fin.ext; simp [assocMulEquiv, finProdFinEquiv]; ring
          rw [hidx r, hidx c]
      rw [hL, partialTraceB_channelLeftExt h2m_pos B_n ρ_assoc, hR]
    have hptB_W : partialTraceB W_dpi = kronMat maxMixed2 β_prev := by
      rw [← hptB_τ]
      ext r c
      simp only [W_dpi, partialTraceB, permConj, Matrix.of_apply]
      have hre : ∀ (idx : Fin (2 * 2 ^ n)) (z : Fin m),
          e_dpi.symm ⟨idx.1 * m + z.1, by nlinarith [idx.2, z.2]⟩ =
          finProdFinEquiv (⟨idx.1 / 2 ^ n, Nat.div_lt_of_lt_mul (by linarith [idx.2])⟩,
            ⟨(idx.1 % 2 ^ n) * m + z.1, by
              have hmod : idx.1 % 2 ^ n < 2 ^ n := Nat.mod_lt _ h2n_pos
              nlinarith [z.2]⟩) := by
        intro idx z; apply Fin.ext
        simp only [e_dpi, assocMulEquiv, Equiv.symm_symm, finCongr_apply, Fin.val_cast,
          finProdFinEquiv, Equiv.coe_fn_mk]
        have hdiv := Nat.div_add_mod idx.1 (2 ^ n)
        nlinarith
      simp_rw [hre, kronMat_finProdFinEquiv h2nm_pos h2nm_pos]
      rw [← Finset.mul_sum]
      simp only [kronMat, Matrix.of_apply, partialTraceB]
    have hptA_next : partialTraceA (permConj swapN β_next) = β_prev := by
      rw [← hptB_V, ← hptB_τ]
      have hptA_B : partialTraceA (pauliBExt p (2 ^ n * m) τ.mat) = partialTraceA τ.mat := by
        rw [← channelLeftExt_pauliB p hp_nn hp_sum]
        exact partialTraceA_channelLeftExt h2nm_pos B_1 τ.mat
      rw [← hptA_B]
      ext r c
      simp only [partialTraceA, partialTraceB, V_dpi, permConj, Matrix.of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
      congr 1
      · apply Fin.ext; simp [e_dpi, assocMulEquiv]; ring
      · apply Fin.ext; simp [e_dpi, assocMulEquiv]; ring
    have hlocB_ge : relEntropyNat (permConj swapN β_next)
        (kronMat maxMixed2 (partialTraceA (permConj swapN β_next))) ≤ localDivB p (2 ^ n * m) τ := by
      have h1 : relEntropyNat V_dpi W_dpi = localDivB p (2 ^ n * m) τ :=
        relEntropyNat_permConj e_dpi _ _
          (kronMat_posSemidef hmax2_psd (partialTraceA_posSemidef τ.posSemidef)).isHermitian
      rw [hptB_V, hptB_W, ← hptA_next] at hdpi
      linarith
    have hβ_next_psd : β_next.PosSemidef :=
      partialTraceB_posSemidef (channelLeftExt_posSemidef _ m ρ.posSemidef)
    have hβ_next_tr : β_next.trace = 1 := by
      have htr : (channelLeftExt (pauliPowerChannel p hp_nn hp_sum (n + 1)) m ρ.mat).trace = 1 := by
        rw [channelLeftExt_trace, ρ.trace_one]
      rw [← htr]; simp only [β_next, partialTraceB, Matrix.trace, Matrix.diag, Matrix.of_apply]
      symm
      rw [← Equiv.sum_comp (finProdFinEquiv (m := 2 ^ (n + 1)) (n := m)), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have he : finProdFinEquiv (i, j) = ⟨i.1 * m + j.1, by nlinarith [i.2, j.2]⟩ := by
        ext; simp [finProdFinEquiv]; ring
      rw [he]
    have hβ_prev_tr : β_prev.trace = 1 := by
      have htr : (channelLeftExt B_n (4 * m) ρ_E.mat).trace = 1 := by
        rw [channelLeftExt_trace, ρ_E.trace_one]
      rw [← htr]; simp only [β_prev, partialTraceB, Matrix.trace, Matrix.diag, Matrix.of_apply]
      symm
      rw [← Equiv.sum_comp (finProdFinEquiv (m := 2 ^ n) (n := 4 * m)), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have he : finProdFinEquiv (i, j) = ⟨i.1 * (4 * m) + j.1, by nlinarith [i.2, j.2]⟩ := by
        ext; simp [finProdFinEquiv]; ring
      rw [he]
    have hchain :
        relEntropyNat β_next (maxMixedN (n + 1)).mat =
          relEntropyNat (permConj swapN β_next)
            (kronMat maxMixed2 (partialTraceA (permConj swapN β_next))) +
          relEntropyNat β_prev (maxMixedN n).mat := by
      rw [relEntropyNat_maxMixedN_eq (n + 1) hβ_next_tr,
        relEntropyNat_maxMixedN_eq n hβ_prev_tr,
        relEntropyNat_kron_maxMixed2_eq h2n_pos (permConj_posSemidef swapN hβ_next_psd)
          ((permConj_trace swapN β_next).trans hβ_next_tr),
        vnEntropyNat_permConj swapN β_next, hptA_next]
      push_cast; ring
    have hγ_mul := mul_le_mul_of_nonneg_left hlocB_ge hγ
    exact lemma1_step_arith hloc hent hih hγ_mul hchain hSB_eq hS_BE_eq hS_Enext_eq

/-! ### Lemma 1 for actual channels (`m = 1`) -/

/-- **Lemma 1** (`lem:telescoping`) for actual `n`-qubit channels `B^{⊗ n}` and `E^{⊗ n}` on
`Core.Quantum.coherentInfoN`: from any one-site bound `localDivE - (1 - γ) localDivB ≤ U`
(`γ ≥ 0`) and `PartialTraceDPI`, every `n`-qubit input `η : DensityMatrix (2^n)` satisfies
`((ln 2) coherentInfoN N n η - n R_hash) + γ D(B^{⊗ n}(η) ‖ π_{2^n}) ≤ n U`. -/
theorem lemma1_channels (hDPI : PartialTraceDPI)
    (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin 4, p i = 1)
    {γ U : ℝ} (hγ : 0 ≤ γ)
    (hlocal : ∀ (m : ℕ) (_hm : 0 < m) (ρ : DensityMatrix (2 * m)),
      localDivE p m ρ - (1 - γ) * localDivB p m ρ ≤ U)
    (n : ℕ) (η : DensityMatrix (2 ^ n)) :
    let N := pauliQuantumChannel p hp_nn hp_sum
    (Real.log 2 * coherentInfoN N n η - (n : ℝ) * hashingRate p) +
      γ * relEntropyNat (channelPowerApply N n η.mat) (maxMixedN n).mat ≤
      (n : ℝ) * U := by
  intro N
  let e1 : Fin (2 ^ n) ≃ Fin (2 ^ n * 1) := finCongr (mul_one (2 ^ n)).symm
  let ρ : DensityMatrix (2 ^ n * 1) :=
    ⟨permConj e1 η.mat, permConj_posSemidef e1 η.posSemidef, (permConj_trace e1 η.mat).trans η.trace_one⟩
  have hind := lemma1_channels_ind hDPI p hp_nn hp_sum hγ hlocal n 1 Nat.one_pos ρ
  have h1_mat : ∀ a b : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℂ) a b = 1 := fun a b => by
    rw [Subsingleton.elim a b]; simp
  have hB1 : channelLeftExt (pauliPowerChannel p hp_nn hp_sum n) 1 ρ.mat =
      permConj e1 (channelPowerApply N n η.mat) := by
    rw [← pauliPowerChannel_applyMat p hp_nn hp_sum]
    unfold channelLeftExt QuantumChannel.applyMat
    ext r c; simp only [permConj, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp e1]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    · rw [← Equiv.sum_comp e1]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [kronMat, e1, ρ, permConj, h1_mat]; left; rfl
    · simp [kronMat, e1, h1_mat]; rfl
  have hE1 : channelLeftExt (compPowerChannel p hp_nn hp_sum n) 1 ρ.mat =
      permConj (finCongr (mul_one (4 ^ n)).symm) ((compPowerChannel p hp_nn hp_sum n).applyMat η.mat) := by
    unfold channelLeftExt QuantumChannel.applyMat
    ext r c; simp only [permConj, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp e1]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    · rw [← Equiv.sum_comp e1]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [kronMat, e1, ρ, permConj, h1_mat]; left; rfl
    · simp [kronMat, e1, h1_mat]; rfl
  have hpt1 : partialTraceB (channelLeftExt (pauliPowerChannel p hp_nn hp_sum n) 1 ρ.mat) =
      channelPowerApply N n η.mat := by
    rw [hB1]; ext r c; simp [partialTraceB, permConj, e1]
  have hSB : vnEntropyNat (channelLeftExt (pauliPowerChannel p hp_nn hp_sum n) 1 ρ.mat) =
      vnEntropyNat (channelPowerApply N n η.mat) := by
    rw [hB1, vnEntropyNat_permConj]
  have hSE : vnEntropyNat (channelLeftExt (compPowerChannel p hp_nn hp_sum n) 1 ρ.mat) =
      vnEntropyNat (channelPowerCompApply N n η.mat) := by
    rw [hE1, vnEntropyNat_permConj, vnEntropyNat_compPowerChannel_eq]
  have hcoh : Real.log 2 * coherentInfoN N n η =
      vnEntropyNat (channelPowerApply N n η.mat) - vnEntropyNat (channelPowerCompApply N n η.mat) := by
    unfold coherentInfoN vnEntropyNat
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog2]
  rw [hSB, hSE, hpt1] at hind
  linarith

/-! ### Theorem 1 block and capacity bounds without `hblock` (Item 7) -/

/-- **Theorem 1 (BB84, block bound)**: for `0 < q ≤ 10^{-3}` and any `n`-qubit input `η`,
`(ln 2) coherentInfoN N n η - n R_hash + q^2 L_B(B^{⊗ n}(η)) ≤ n * theorem1U q (4 q + q^2)`. -/
theorem theorem1_block_bb84_actual (hF : FrenkelDivIntegral) (hDPI : PartialTraceDPI)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 1000) (n : ℕ) (η : DensityMatrix (2 ^ n)) :
    let N := pauliQuantumChannel (bb84Law q) (bb84Law_nonneg hq0.le (by linarith)) (bb84Law_sum q)
    (Real.log 2 * coherentInfoN N n η - (n : ℝ) * hashingRate (bb84Law q)) +
      q ^ 2 * relEntropyNat (channelPowerApply N n η.mat) (maxMixedN n).mat ≤
      (n : ℝ) * theorem1U q (4 * q + q ^ 2) :=
  lemma1_channels hDPI (bb84Law q) (bb84Law_nonneg hq0.le (by linarith)) (bb84Law_sum q)
    (sq_nonneg q)
    (fun m hm ρ => theorem1_local_bb84_actual hq0 hq1 hm ρ hF) n η

/-- **Theorem 1 (general Pauli, block bound, allowing vanishing components)**:
for `0 < q ≤ 10^{-3}` and any probability vector `u : Fin 3 → ℝ` with `u_min ≤ u k`,
`(ln 2) coherentInfoN N n η - n R_hash + q^2 L_B(B^{⊗ n}(η)) ≤ n * theorem1U q (4 q (1 - u_min) + q^2)`. -/
theorem theorem1_block_genPauli_actual (hF : FrenkelDivIntegral) (hDPI : PartialTraceDPI)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 1000)
    {u : Fin 3 → ℝ} (hu_nn : ∀ k, 0 ≤ u k) (hu_sum : ∑ k : Fin 3, u k = 1)
    {u_min : ℝ} (humin_le : ∀ k, u_min ≤ u k)
    (n : ℕ) (η : DensityMatrix (2 ^ n)) :
    let p := genPauliLaw q u
    let N := pauliQuantumChannel p (genPauliLaw_nonneg hq0.le (by linarith) hu_nn) (genPauliLaw_sum hu_sum)
    (Real.log 2 * coherentInfoN N n η - (n : ℝ) * hashingRate p) +
      q ^ 2 * relEntropyNat (channelPowerApply N n η.mat) (maxMixedN n).mat ≤
      (n : ℝ) * theorem1U q (4 * q * (1 - u_min) + q ^ 2) :=
  lemma1_channels hDPI (genPauliLaw q u) (genPauliLaw_nonneg hq0.le (by linarith) hu_nn)
    (genPauliLaw_sum hu_sum) (sq_nonneg q)
    (fun m hm ρ => theorem1_local_genPauli_actual hq0 hq1 hu_nn hu_sum humin_le hm ρ hF) n η

/-- Helper: general capacity bound from a block bound (allowing vanishing `p_i`). -/
private theorem quantumCapacity_le_of_block (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) (U : ℝ)
    (hblock : ∀ (n : ℕ), 0 < n → ∀ (η : DensityMatrix (2 ^ n)),
      Real.log 2 * coherentInfoN (pauliQuantumChannel p hp_nn hp_sum) n η -
        (n : ℝ) * hashingRate p ≤ (n : ℝ) * U)
    (n : ℕ) (hn : 0 < n) :
    let N := pauliQuantumChannel p hp_nn hp_sum
    0 ≤ Real.log 2 * coherentInfoRegN N n - hashingRate p ∧
    Real.log 2 * coherentInfoRegN N n - hashingRate p ≤
      Real.log 2 * quantumCapacity N - hashingRate p ∧
    Real.log 2 * quantumCapacity N - hashingRate p ≤ U := by
  intro N
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hQn_ge : ∀ m, 0 < m → hashingRate p ≤ Real.log 2 * coherentInfoRegN N m :=
    fun m hm => hashingRate_le_coherentInfoRegN p hp_nn hp_sum m hm
  have hQn_le : ∀ m, 0 < m → Real.log 2 * coherentInfoRegN N m - hashingRate p ≤ U := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hne : ({ r : ℝ | ∃ ρ : DensityMatrix (2 ^ m), r = coherentInfoN N m ρ / (m : ℝ) }).Nonempty :=
      ⟨coherentInfoN N m (maxMixedN m) / (m : ℝ), maxMixedN m, rfl⟩
    have hcs : coherentInfoRegN N m ≤ (hashingRate p + U) / Real.log 2 := by
      refine csSup_le hne ?_
      rintro r ⟨ρ, rfl⟩
      rw [le_div_iff₀ hlog2, div_mul_eq_mul_div, div_le_iff₀ hm_pos]
      linarith [hblock m hm ρ]
    have hmul := mul_le_mul_of_nonneg_left hcs hlog2.le
    rw [mul_div_cancel₀ _ hlog2.ne'] at hmul
    linarith
  have hQ_eq : Real.log 2 * quantumCapacity N =
      sSup { r : ℝ | ∃ m : ℕ, 0 < m ∧ r = Real.log 2 * coherentInfoRegN N m } := by
    unfold quantumCapacity
    have hbdd : BddAbove { r : ℝ | ∃ m : ℕ, 0 < m ∧ r = coherentInfoRegN N m } := by
      refine ⟨(hashingRate p + U) / Real.log 2, ?_⟩
      rintro r ⟨m, hm, rfl⟩; rw [le_div_iff₀ hlog2]; linarith [hQn_le m hm]
    have hne : ({ r : ℝ | ∃ m : ℕ, 0 < m ∧ r = coherentInfoRegN N m }).Nonempty :=
      ⟨coherentInfoRegN N 1, 1, Nat.one_pos, rfl⟩
    have hbdd' : BddAbove { r : ℝ | ∃ m : ℕ, 0 < m ∧ r = Real.log 2 * coherentInfoRegN N m } := by
      refine ⟨hashingRate p + U, ?_⟩
      rintro r ⟨m, hm, rfl⟩; linarith [hQn_le m hm]
    have hne' : ({ r : ℝ | ∃ m : ℕ, 0 < m ∧ r = Real.log 2 * coherentInfoRegN N m }).Nonempty :=
      ⟨Real.log 2 * coherentInfoRegN N 1, 1, Nat.one_pos, rfl⟩
    apply le_antisymm
    · rw [← le_div_iff₀' hlog2]
      refine csSup_le hne ?_
      rintro r ⟨m, hm, rfl⟩
      rw [le_div_iff₀' hlog2]; exact le_csSup hbdd' ⟨m, hm, rfl⟩
    · refine csSup_le hne' ?_
      rintro r ⟨m, hm, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨m, hm, rfl⟩) hlog2.le
  exact theorem1_capacity_bound (fun m => Real.log 2 * coherentInfoRegN N m)
    (Real.log 2 * quantumCapacity N) hQn_ge hQn_le hQ_eq n hn

/-- **Theorem 1 (BB84, quantum capacity — NO `hblock`)**: for `0 < q ≤ 10^{-3}`,
`0 ≤ (ln 2) Q_n(N) - R_hash ≤ (ln 2) Q(N) - R_hash ≤ theorem1U q (4 q + q^2)`. -/
theorem theorem1_quantumCapacity_bb84_actual (hF : FrenkelDivIntegral) (hDPI : PartialTraceDPI)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 1000) (n : ℕ) (hn : 0 < n) :
    let N := pauliQuantumChannel (bb84Law q) (bb84Law_nonneg hq0.le (by linarith)) (bb84Law_sum q)
    0 ≤ Real.log 2 * coherentInfoRegN N n - hashingRate (bb84Law q) ∧
    Real.log 2 * coherentInfoRegN N n - hashingRate (bb84Law q) ≤
      Real.log 2 * quantumCapacity N - hashingRate (bb84Law q) ∧
    Real.log 2 * quantumCapacity N - hashingRate (bb84Law q) ≤ theorem1U q (4 * q + q ^ 2) := by
  refine quantumCapacity_le_of_block (bb84Law q) (bb84Law_nonneg hq0.le (by linarith))
    (bb84Law_sum q) (theorem1U q (4 * q + q ^ 2)) ?_ n hn
  intro m _ η
  let N := pauliQuantumChannel (bb84Law q) (bb84Law_nonneg hq0.le (by linarith)) (bb84Law_sum q)
  have hb := theorem1_block_bb84_actual hF hDPI hq0 hq1 m η
  have hLB : 0 ≤ relEntropyNat (channelPowerApply N m η.mat) (maxMixedN m).mat := by
    have hpsd := channelPowerApply_posSemidef N m η.posSemidef
    have htr := (channelPowerApply_trace N m η.mat).trans η.trace_one
    have hmax_pd : (maxMixedN m).mat.PosDef := by
      have h1 : (maxMixedN m).mat = (((1 / (2 ^ m : ℝ)) : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) := rfl
      rw [h1]; exact Matrix.PosDef.one.smul (by positivity)
    exact relEntropyNat_nonneg hpsd hmax_pd (htr.trans (maxMixedN m).trace_one.symm)
  nlinarith [sq_nonneg q]

/-- **Theorem 1 (general Pauli, quantum capacity — NO `hblock`, allowing vanishing components)**:
for `0 < q ≤ 10^{-3}` and any probability vector `u : Fin 3 → ℝ` with `u_min ≤ u k`,
`0 ≤ (ln 2) Q_n(N) - R_hash ≤ (ln 2) Q(N) - R_hash ≤ theorem1U q (4 q (1 - u_min) + q^2)`. -/
theorem theorem1_quantumCapacity_genPauli_actual (hF : FrenkelDivIntegral) (hDPI : PartialTraceDPI)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 1000)
    {u : Fin 3 → ℝ} (hu_nn : ∀ k, 0 ≤ u k) (hu_sum : ∑ k : Fin 3, u k = 1)
    {u_min : ℝ} (humin_le : ∀ k, u_min ≤ u k) (n : ℕ) (hn : 0 < n) :
    let p := genPauliLaw q u
    let N := pauliQuantumChannel p (genPauliLaw_nonneg hq0.le (by linarith) hu_nn) (genPauliLaw_sum hu_sum)
    0 ≤ Real.log 2 * coherentInfoRegN N n - hashingRate p ∧
    Real.log 2 * coherentInfoRegN N n - hashingRate p ≤
      Real.log 2 * quantumCapacity N - hashingRate p ∧
    Real.log 2 * quantumCapacity N - hashingRate p ≤ theorem1U q (4 * q * (1 - u_min) + q ^ 2) := by
  refine quantumCapacity_le_of_block (genPauliLaw q u)
    (genPauliLaw_nonneg hq0.le (by linarith) hu_nn) (genPauliLaw_sum hu_sum)
    (theorem1U q (4 * q * (1 - u_min) + q ^ 2)) ?_ n hn
  intro m _ η
  let N := pauliQuantumChannel (genPauliLaw q u)
    (genPauliLaw_nonneg hq0.le (by linarith) hu_nn) (genPauliLaw_sum hu_sum)
  have hb := theorem1_block_genPauli_actual hF hDPI hq0 hq1 hu_nn hu_sum humin_le m η
  have hLB : 0 ≤ relEntropyNat (channelPowerApply N m η.mat) (maxMixedN m).mat := by
    have hpsd := channelPowerApply_posSemidef N m η.posSemidef
    have htr := (channelPowerApply_trace N m η.mat).trans η.trace_one
    have hmax_pd : (maxMixedN m).mat.PosDef := by
      have h1 : (maxMixedN m).mat = (((1 / (2 ^ m : ℝ)) : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) := rfl
      rw [h1]; exact Matrix.PosDef.one.smul (by positivity)
    exact relEntropyNat_nonneg hpsd hmax_pd (htr.trans (maxMixedN m).trace_one.symm)
  nlinarith [sq_nonneg q]

end

end InfoTheory.PaperProofs.PauliHashingGap

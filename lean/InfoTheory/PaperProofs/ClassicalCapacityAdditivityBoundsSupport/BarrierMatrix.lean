import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.BarrierAndCPExclusion
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.SupportAndSteering
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Spectral realization of the one-sided steering barrier -/

namespace InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds

open Matrix InfoTheory.Bridge
open scoped BigOperators Matrix ComplexOrder

noncomputable section

private def sectorOrder : Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
  finSumFinEquiv.trans ((Equiv.swap 1 3).trans (Equiv.swap 1 2))

private def exchangeState (a d b c z : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(a : ℂ), 0, 0, 0;
     0, (b : ℂ), (z : ℂ), 0;
     0, (z : ℂ), (c : ℂ), 0;
     0, 0, 0, (d : ℂ)]

private theorem exchangeState_spectrum (a d b c z : ℝ)
    {p m : ℝ} (hs : p + m = b + c) (hp : p * m = b * c - z ^ 2)
    (hpos : 0 < a ∧ 0 < d ∧ 0 < p ∧ 0 < m) :
    (exchangeState a d b c z).PosDef ∧
      natEntropy (exchangeState a d b c z) = fNat a + fNat d + fNat p + fNat m := by
  let A := exchangeState a d b c z
  let D := diagonal (fun i : Fin 4 => ((![a, d, p, m] i : ℝ) : ℂ))
  have hA : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, exchangeState, Complex.star_def]
  have hDpos : D.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i
    · exact_mod_cast hpos.1
    · exact_mod_cast hpos.2.1
    · exact_mod_cast hpos.2.2.1
    · exact_mod_cast hpos.2.2.2
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![(b : ℂ), (z : ℂ); (z : ℂ), (c : ℂ)]
  let D₁ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(a : ℂ), (d : ℂ)]
  let D₂ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(p : ℂ), (m : ℂ)]
  have hAblocks : Matrix.reindex sectorOrder.symm sectorOrder.symm A = fromBlocks D₁ 0 0 B := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;> simp [A, exchangeState, B, D₁, Matrix.diagonal,
        Matrix.reindex, sectorOrder, finSumFinEquiv, Equiv.swap_apply_def, Fin.isValue]
  have hDblocks : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm D =
      fromBlocks D₁ 0 0 D₂ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;> simp [D, D₁, D₂, Matrix.diagonal,
        Matrix.reindex, finSumFinEquiv, Fin.isValue]
  have hB : B.charpoly = D₂.charpoly := by
    rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two]
    have ht : B.trace = D₂.trace := by
      simpa [B, D₂, Matrix.trace, Matrix.diag, Fin.sum_univ_two, ← Complex.ofReal_add]
        using congrArg Complex.ofReal hs.symm
    have hd : B.det = D₂.det := by
      simpa [B, D₂, Matrix.det_fin_two, ← Complex.ofReal_mul, ← Complex.ofReal_sub, pow_two]
        using congrArg Complex.ofReal hp.symm
    rw [ht, hd]
  have hcp : A.charpoly = D.charpoly := by
    let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
    calc
      A.charpoly = (Matrix.reindex sectorOrder.symm sectorOrder.symm A).charpoly :=
        (Matrix.charpoly_reindex sectorOrder.symm A).symm
      _ = (Matrix.reindex e.symm e.symm D).charpoly := by
        change (Matrix.reindex sectorOrder.symm sectorOrder.symm A).charpoly =
          (Matrix.reindex (finSumFinEquiv (m := 2) (n := 2)).symm finSumFinEquiv.symm D).charpoly
        rw [hAblocks, hDblocks, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_fromBlocks_zero₁₂, hB]
      _ = D.charpoly := Matrix.charpoly_reindex e.symm D
  have hspec := hermitian_eigenvalues_multiset_eq_of_charpoly_eq hA hDpos.isHermitian hcp
  have hApos : A.PosDef := by
    apply hA.posDef_iff_eigenvalues_pos.mpr
    intro i
    have hm : hA.eigenvalues i ∈ Finset.univ.val.map hDpos.isHermitian.eigenvalues := by
      rw [← hspec]
      exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hm
    rw [← hj]
    exact hDpos.eigenvalues_pos j
  refine ⟨hApos, ?_⟩
  change natEntropy A = _
  rw [natEntropy_eq_matEntropy_mul_log2 hApos.posSemidef,
    matEntropy_eq_of_charpoly_eq hA hDpos.isHermitian hcp]
  change matEntropy (diagonal fun i : Fin 4 => ((![a, d, p, m] i : ℝ) : ℂ)) * Real.log 2 = _
  rw [matEntropy_diag_real, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_mul]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [negPLogP_eq_fNat_div_log2 hpos.1.le, negPLogP_eq_fNat_div_log2 hpos.2.1.le,
    negPLogP_eq_fNat_div_log2 hpos.2.2.1.le, negPLogP_eq_fNat_div_log2 hpos.2.2.2.le]
  simp [hlog]

/-- The rescaled longitudinal family from the one-sided sharpness argument. -/
def oneSidedBarrierParams (R S t : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  twoQubitFromParams ![0, 0, R * Real.sqrt (1 - t)] ![0, 0, S * Real.sqrt (1 - t)]
    (Matrix.diagonal ![R * S * Real.sqrt t, R * S * Real.sqrt t, R * S])

private theorem oneSidedBarrier_rescaling {R S t : ℝ} (hR : 0 < R) (hS : 0 < S)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsBlockPositive (rescaledTwoQubit R S ![0, 0, R * Real.sqrt (1 - t)]
      ![0, 0, S * Real.sqrt (1 - t)]
      (Matrix.diagonal ![R * S * Real.sqrt t, R * S * Real.sqrt t, R * S])) := by
  let u := Real.sqrt (1 - t)
  let a := Real.sqrt ((1 + u) / 2)
  let b := Real.sqrt ((1 - u) / 2)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu1 : u ≤ 1 := by
    have hu2 : u ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
    nlinarith
  have ha : a ^ 2 = (1 + u) / 2 := Real.sq_sqrt (by positivity)
  have hb : b ^ 2 = (1 - u) / 2 := Real.sq_sqrt (by linarith)
  have hab : a * b = Real.sqrt t / 2 := by
    have hs : (a * b) ^ 2 = t / 4 := by
      rw [mul_pow, ha, hb]
      nlinarith [Real.sq_sqrt (show 0 ≤ 1 - t by linarith)]
    have hroot := Real.sq_sqrt ht
    have hnn : 0 ≤ a * b := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact (sq_eq_sq₀ hnn (by positivity)).mp (by nlinarith)
  let ψ : Fin 2 × Fin 2 → ℂ := fun p =>
    if p = (0, 0) then (a : ℂ) else if p = (1, 1) then (b : ℂ) else 0
  have hRescale : rescaledTwoQubit R S ![0, 0, R * Real.sqrt (1 - t)]
      ![0, 0, S * Real.sqrt (1 - t)]
      (Matrix.diagonal ![R * S * Real.sqrt t, R * S * Real.sqrt t, R * S]) =
      transposeOutput (Matrix.of fun x y => ψ x * star (ψ y)) := by
    have hRs : R ≠ 0 := hR.ne'
    have hSs : S ≠ 0 := hS.ne'
    have hr : R * Real.sqrt (1 - t) / R = u := by dsimp [u]; field_simp
    have hs : S * Real.sqrt (1 - t) / S = u := by dsimp [u]; field_simp
    have ht' : R * S * Real.sqrt t / (R * S) = Real.sqrt t := by field_simp
    have hdiag : R * S / (R * S) = 1 := div_self (mul_ne_zero hRs hSs)
    have haC := congrArg Complex.ofReal ha
    have hbC := congrArg Complex.ofReal hb
    have habC := congrArg Complex.ofReal hab
    push_cast at haC hbC habC
    have havec : (fun i : Fin 3 => (![0, 0, R * Real.sqrt (1 - t)] : Fin 3 → ℝ) i / R) =
        ![0, 0, u] := by
      ext i
      fin_cases i <;> simp [hr, Fin.isValue]
    have hbvec : (fun i : Fin 3 => (![0, 0, S * Real.sqrt (1 - t)] : Fin 3 → ℝ) i / S) =
        ![0, 0, u] := by
      ext i
      fin_cases i <;> simp [hs, Fin.isValue]
    have hTmat : (fun i j : Fin 3 =>
        Matrix.diagonal ![R * S * Real.sqrt t, R * S * Real.sqrt t, R * S] i j / (R * S)) =
        Matrix.diagonal ![Real.sqrt t, Real.sqrt t, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, ht', hdiag, Fin.isValue]
    unfold rescaledTwoQubit
    rw [havec, hbvec, hTmat]
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [twoQubitFromParams, transposeOutput, ψ, Fin.sum_univ_three,
        Matrix.diagonal, Matrix.kroneckerMap_apply, pauli, Fin.isValue] <;>
      push_cast <;> ring_nf <;> (try simp [Complex.I_sq]) <;>
      first | linear_combination -haC | linear_combination -hbC |
        linear_combination -habC
  rw [hRescale]
  exact pureState_transposeOutput_blockPositive ψ

private theorem barrierReindex_eq (R S t : ℝ) :
    Matrix.reindex finProdFinEquiv finProdFinEquiv (oneSidedBarrierParams R S t) =
      exchangeState (tauEig1p R S t) (tauEig1m R S t)
        ((1 - R * S + (R - S) * Real.sqrt (1 - t)) / 4)
        ((1 - R * S - (R - S) * Real.sqrt (1 - t)) / 4)
        (R * S * Real.sqrt t / 2) := by
  have e0 : finProdFinEquiv.symm (0 : Fin 4) = ((0, 0) : Fin 2 × Fin 2) := by decide
  have e1 : finProdFinEquiv.symm (1 : Fin 4) = ((0, 1) : Fin 2 × Fin 2) := by decide
  have e2 : finProdFinEquiv.symm (2 : Fin 4) = ((1, 0) : Fin 2 × Fin 2) := by decide
  have e3 : finProdFinEquiv.symm (3 : Fin 4) = ((1, 1) : Fin 2 × Fin 2) := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oneSidedBarrierParams, twoQubitFromParams, exchangeState, Matrix.reindex, e0, e1, e2, e3,
      tauEig1p, tauEig1m, Matrix.diagonal, Matrix.one_apply, Matrix.kroneckerMap_apply,
      Fin.sum_univ_three, pauli, Fin.isValue] <;>
    push_cast <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- The scalar barrier eigenvalues are the spectrum of a positive definite two-qubit state. -/
theorem oneSidedBarrier_spectrum (R S t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hpos : 0 < tauEig1p R S t ∧ 0 < tauEig1m R S t ∧
      0 < tauEig2p R S t ∧ 0 < tauEig2m R S t) :
    let τ := Matrix.reindex finProdFinEquiv finProdFinEquiv (oneSidedBarrierParams R S t)
    τ.PosDef ∧ τ.trace = 1 ∧ natEntropy τ = tauEntropy R S t := by
  dsimp only
  rw [barrierReindex_eq]
  let b := (1 - R * S + (R - S) * Real.sqrt (1 - t)) / 4
  let c := (1 - R * S - (R - S) * Real.sqrt (1 - t)) / 4
  let z := R * S * Real.sqrt t / 2
  have hs : tauEig2p R S t + tauEig2m R S t = b + c := by
    unfold tauEig2p tauEig2m b c
    ring
  have hp : tauEig2p R S t * tauEig2m R S t = b * c - z ^ 2 := by
    have hD : 0 ≤ (S - R) ^ 2 * (1 - t) + 4 * R ^ 2 * S ^ 2 * t := by positivity
    have hr := Real.sq_sqrt hD
    have ht' := Real.sq_sqrt ht
    have hu := Real.sq_sqrt (show 0 ≤ 1 - t by linarith)
    simp only [tauEig2p, tauEig2m, b, c, z]
    calc
      _ = ((1 - R * S) ^ 2 - (S - R) ^ 2 * (1 - t) - 4 * R ^ 2 * S ^ 2 * t) / 16 := by
        linear_combination -hr / 16
      _ = _ := by
        linear_combination ((R - S) ^ 2 / 16) * hu + (R ^ 2 * S ^ 2 / 4) * ht'
  obtain ⟨hPos, hEntropy⟩ :=
    exchangeState_spectrum (tauEig1p R S t) (tauEig1m R S t) b c z hs hp hpos
  refine ⟨hPos, ?_, hEntropy⟩
  simp [exchangeState, Matrix.trace, Matrix.diag, Fin.sum_univ_four,
    tauEig1p, tauEig1m, b, c]
  push_cast
  ring

/-- Channel-independent block-positive witnesses arbitrarily near the pure-partner boundary. -/
theorem thm_barrier_one_sided_matrix {R : ℝ} (hR : 1 / 2 < R) (hR1 : R < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, max R (1 - ε) < S ∧ S < 1 ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      let τ := Matrix.reindex finProdFinEquiv finProdFinEquiv (oneSidedBarrierParams R S t)
      τ.PosDef ∧ τ.trace = 1 ∧ natEntropy τ < bNat R + bNat S ∧
        IsBlockPositive (rescaledTwoQubit R S ![0, 0, R * Real.sqrt (1 - t)]
          ![0, 0, S * Real.sqrt (1 - t)]
          (Matrix.diagonal ![R * S * Real.sqrt t, R * S * Real.sqrt t, R * S])) := by
  obtain ⟨S, hS, hS1, t, ht, ht1, h₁, h₂, h₃, h₄, hGap⟩ :=
    thm_barrier_one_sided_sharpness hR hR1 hε
  refine ⟨S, hS, hS1, t, ht, ht1, ?_⟩
  obtain ⟨hPos, htrace, hEntropy⟩ :=
    oneSidedBarrier_spectrum R S t ht.le ht1.le ⟨h₁, h₂, h₃, h₄⟩
  have hRS := (le_max_left R (1 - ε)).trans_lt hS
  exact ⟨hPos, htrace, hEntropy.trans_lt hGap,
    oneSidedBarrier_rescaling (by linarith) (by linarith) ht.le ht1.le⟩

end

end InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds

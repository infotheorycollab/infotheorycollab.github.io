import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.ChannelChoi
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.SpinCovariant

/-! # The optimal depolarizing factorization and its entropy consequence -/

namespace InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds

open Matrix InfoTheory.Bridge
open scoped BigOperators Matrix ComplexOrder

noncomputable section

private theorem trace_single_one {n : ℕ} (i j : Fin n) :
    (Matrix.single i j (1 : ℂ)).trace = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

/-- The spectral minimum of the trace-one Choi matrix, taken over its actual eigenvalues. -/
def choiMinimum {d : ℕ} (hd : 0 < d) (N : QuantumChannel d 2) : ℝ :=
  let ev := (choiMat_posSemidef hd N).isHermitian.eigenvalues
  (Finset.univ.image ev).min' ⟨ev (⟨0, hd⟩, 0), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩

theorem choiMinimum_le_eigenvalue {d : ℕ} (hd : 0 < d) (N : QuantumChannel d 2)
    (i : Fin d × Fin 2) :
    choiMinimum hd N ≤ (choiMat_posSemidef hd N).isHermitian.eigenvalues i :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

theorem choiMinimum_nonneg {d : ℕ} (hd : 0 < d) (N : QuantumChannel d 2) :
    0 ≤ choiMinimum hd N := by
  have hm := Finset.min'_mem (Finset.univ.image (choiMat_posSemidef hd N).isHermitian.eigenvalues)
    ⟨_, Finset.mem_image.mpr ⟨(⟨0, hd⟩, 0), Finset.mem_univ _, rfl⟩⟩
  change choiMinimum hd N ∈ Finset.univ.image (choiMat_posSemidef hd N).isHermitian.eigenvalues at hm
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
  rw [← hi]
  exact (choiMat_posSemidef hd N).eigenvalues_nonneg i

private theorem spectralShift_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {c : ℝ}
    (hc : ∀ i, c ≤ hA.eigenvalues i) :
    (A - (c : ℂ) • 1).PosSemidef := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  have hu : U * Uᴴ = 1 := hA.eigenvectorUnitary.2.2
  let D : Matrix ι ι ℂ := diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hspec : A = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hA.spectral_theorem
  have hD : (D - (c : ℂ) • 1).PosSemidef := by
    have hdiag : D - (c : ℂ) • 1 = diagonal (fun i => ((hA.eigenvalues i - c : ℝ) : ℂ)) := by
      ext i j
      by_cases h : i = j <;> simp [D, Matrix.diagonal, Matrix.one_apply, h]
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast sub_nonneg.mpr (hc i)
  have hshift : A - (c : ℂ) • 1 = U * (D - (c : ℂ) • 1) * Uᴴ := by
    rw [hspec, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hu]
  rw [hshift]
  exact hD.mul_mul_conjTranspose_same U

theorem choiMinimum_shift_posSemidef {d : ℕ} (hd : 0 < d) (N : QuantumChannel d 2) :
    (choiMat N - (choiMinimum hd N : ℂ) • 1).PosSemidef :=
  spectralShift_posSemidef (choiMat_posSemidef hd N).isHermitian (choiMinimum_le_eigenvalue hd N)

theorem choiMinimum_rayleigh_lower {d : ℕ} (hd : 0 < d) (N : QuantumChannel d 2)
    (x : Fin d × Fin 2 → ℂ) (hx : ∑ i, Complex.normSq (x i) = 1) :
    choiMinimum hd N ≤ (star x ⬝ᵥ (choiMat N *ᵥ x)).re := by
  have hnorm : star x ⬝ᵥ x = 1 := by
    simp only [dotProduct, Pi.star_apply]
    simp_rw [mul_comm (star _) _, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum, hx,
      Complex.ofReal_one]
  have h := (choiMinimum_shift_posSemidef hd N).re_dotProduct_nonneg x
  simp only [RCLike.re_to_complex, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, hnorm, smul_eq_mul, mul_one, Complex.sub_re,
    Complex.ofReal_re] at h
  linarith

private def replaceLinear (d : ℕ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := X.trace • ((1 / 2 : ℂ) • 1)
  map_add' X Y := by simp [add_smul]
  map_smul' z X := by simp [smul_smul, mul_assoc]

private theorem replaceLinear_trace (d : ℕ) (X : Matrix (Fin d) (Fin d) ℂ) :
    (replaceLinear d X).trace = X.trace := by
  change (X.trace • ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace = X.trace
  simp [Matrix.trace_smul]

private theorem replaceLinear_choi (d : ℕ) (p q : Fin d × Fin 2) :
    replaceLinear d (Matrix.single p.1 q.1 1) p.2 q.2 =
      (1 / 2 : ℂ) * (1 : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ) p q := by
  change (Matrix.single p.1 q.1 (1 : ℂ)).trace * ((1 / 2 : ℂ) *
    (1 : Matrix (Fin 2) (Fin 2) ℂ) p.2 q.2) = _
  rw [trace_single_one]
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  by_cases hij : i = j <;> by_cases hab : a = b <;>
    simp [Matrix.one_apply, Prod.mk.injEq, hij, hab]

/-- A qubit CPTP realization of every depolarizing map with shrinkage in the unit interval. -/
theorem exists_depolarizing_realization (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ D : QuantumChannel 2 2, ∀ X, D.applyMat X = depolMap t X := by
  let p : ℝ := 3 * (1 - t) / 4
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hp1 : p ≤ 1 := by dsimp [p]; linarith
  refine ⟨depolarizingChannel p hp0 hp1, fun X => ?_⟩
  rw [depolarizingChannel_isDepolarizing p hp0 hp1 X]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [depolarizingApply, depolMap, p, pauliX, pauliY, pauliZ,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.trace, Matrix.diag] <;>
    push_cast <;> ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem choiMat_trace_one {d : ℕ} (hd : 0 < d) (N : QuantumChannel d 2) :
    (choiMat N).trace = 1 := by
  have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  unfold Matrix.trace Matrix.diag
  rw [Fintype.sum_prod_type]
  simp only [choiMat, Matrix.of_apply, ← Finset.mul_sum]
  change (1 / (d : ℂ)) * ∑ i : Fin d, (N.applyMat (Matrix.single i i 1)).trace = 1
  simp only [applyMat_trace, Matrix.trace_single_eq_same, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The depolarizing shrinkage admits a CPTP precomposition, including at zero shrinkage. -/
theorem thm_spin_factorization {d : ℕ} (hd : 0 < d) (N : QuantumChannel d 2) :
    let Q := depolShrinkage d (choiMinimum hd N)
    0 ≤ maxBlochRadius N ∧ maxBlochRadius N ≤ Q ∧ Q ≤ 1 ∧
      ∃ T : QuantumChannel d 2, ∀ X, N.applyMat X = depolMap Q (T.applyMat X) := by
  dsimp only
  let Q := depolShrinkage d (choiMinimum hd N)
  obtain ⟨hR, hRQ, hQ1⟩ := thm_spin_radius_le_shrinkage hd N
    (choiMinimum_nonneg hd N) (choiMinimum_rayleigh_lower hd N)
  refine ⟨hR, hRQ, hQ1, ?_⟩
  have hQ0 : 0 ≤ Q := hR.trans hRQ
  let Φ := DepolarizingSideChannelPositivity.krausLinear N.kraus
  let R := replaceLinear d
  have hΦ (X) : Φ X = N.applyMat X := rfl
  have hΦtrace (X) : (Φ X).trace = X.trace := applyMat_trace N X
  have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  let J := choiMat N
  have hcoeff : ((1 - Q : ℝ) : ℂ) * (1 / 2 : ℂ) = (d : ℂ) * (choiMinimum hd N : ℂ) := by
    simp only [Q, depolShrinkage]
    push_cast
    ring
  have hentry (p q : Fin d × Fin 2) :
      (Φ - ((1 - Q : ℝ) : ℂ) • R) (Matrix.single p.1 q.1 1) p.2 q.2 =
        (d : ℂ) * (J - (choiMinimum hd N : ℂ) • 1) p q := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, hΦ, R, replaceLinear_choi, J, choiMat, Matrix.of_apply]
    rw [← mul_assoc, hcoeff]
    field_simp <;> ring
  have hshift := choiMinimum_shift_posSemidef hd N
  by_cases hzero : Q = 0
  · have hminimum : (choiMinimum hd N : ℂ) * (2 * (d : ℂ)) = 1 := by
      have h := congrArg (fun x : ℝ => (x : ℂ)) hzero
      dsimp only [Q, depolShrinkage] at h
      push_cast at h
      linear_combination -h
    have hJ : J - (choiMinimum hd N : ℂ) • 1 = 0 := by
      apply hshift.trace_eq_zero_iff.mp
      simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_prod,
        Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, smul_eq_mul, J, choiMat_trace_one hd]
      rw [mul_comm (d : ℂ), hminimum, sub_self]
    have hmaps : Φ = R := by
      have hs (i j : Fin d) : Φ (Matrix.single i j 1) = R (Matrix.single i j 1) := by
        ext a b
        have he := hentry (i, a) (j, b)
        rw [hJ, hzero] at he
        exact sub_eq_zero.mp (by simpa using he :
          Φ (Matrix.single i j 1) a b - R (Matrix.single i j 1) a b = 0)
      apply LinearMap.ext
      intro X
      have hexpand : X = ∑ i, ∑ j, X i j • Matrix.single i j (1 : ℂ) := by
        conv_lhs => rw [Matrix.matrix_eq_sum_single X]
        simp
      conv_lhs => rw [hexpand]
      conv_rhs => rw [hexpand]
      simp only [map_sum, map_smul, hs]
    refine ⟨N, fun X => ?_⟩
    change Φ X = depolMap Q (N.applyMat X)
    rw [hmaps, hzero, depolMap, applyMat_trace]
    simp [R, replaceLinear]
  · have hQp : 0 < Q := lt_of_le_of_ne hQ0 (Ne.symm hzero)
    have hcQ : (Q : ℂ) ≠ 0 := by exact_mod_cast hzero
    let Ψ := ((Q : ℂ)⁻¹) • (Φ - ((1 - Q : ℝ) : ℂ) • R)
    have htrace (X) : (Ψ X).trace = X.trace := by
      simp only [Ψ, LinearMap.smul_apply, LinearMap.sub_apply, Matrix.trace_smul,
        Matrix.trace_sub, hΦtrace, R, replaceLinear_trace, smul_eq_mul]
      push_cast
      field_simp <;> ring
    have hΨChoi : (Matrix.of (fun p q : Fin d × Fin 2 =>
        Ψ (Matrix.single p.1 q.1 1) p.2 q.2)).PosSemidef := by
      have he : (Matrix.of (fun p q : Fin d × Fin 2 =>
          Ψ (Matrix.single p.1 q.1 1) p.2 q.2)) =
          ((d : ℝ) / Q) • (J - (choiMinimum hd N : ℂ) • 1) := by
        ext p q
        simp only [Ψ, Matrix.of_apply, LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul]
        rw [hentry]
        simp only [Complex.real_smul]
        push_cast
        ring
      rw [he]
      exact hshift.smul (by positivity : 0 ≤ (d : ℝ) / Q)
    obtain ⟨T, hT⟩ := choiCP_proved hd Ψ htrace hΨChoi
    refine ⟨T, fun X => ?_⟩
    rw [depolMap, applyMat_trace, hT]
    change Φ X = (Q : ℂ) • Ψ X + ((1 - Q : ℝ) : ℂ) • R X
    simp only [Ψ, LinearMap.smul_apply, LinearMap.sub_apply, smul_smul, mul_inv_cancel₀ hcQ,
      one_smul, sub_add_cancel]

/-- The channel-level entropy gap bound with the spectral, rather than assumed, shrinkage. -/
theorem thm_spin_depol_gap_spectral {d e₁ e₂ : ℕ}
    (hd : 0 < d) (he₁ : 0 < e₁) (he₂ : 0 < e₂) (hKing : KingDepolAdditivity)
    (N : QuantumChannel d 2) (M : QuantumChannel e₁ e₂) :
    let Q := depolShrinkage d (choiMinimum hd N)
    0 ≤ additivityGap N M ∧ additivityGap N M ≤ bNat (maxBlochRadius N) - bNat Q ∧
      (maxBlochRadius N = Q → additivityGap N M = 0) := by
  intro Q
  obtain ⟨hR0, hRQ, hQ1, T, hT⟩ := thm_spin_factorization hd N
  have hQ0 : 0 ≤ Q := hR0.trans hRQ
  obtain ⟨D, hD⟩ := exists_depolarizing_realization Q hQ0 hQ1
  apply thm_spin_depol_gap_bound hd he₁ he₂ hKing N M D hQ0 hQ1 hD
  intro ρ
  let σ : DensityMatrix (2 * e₁) :=
    ⟨tensorChannelApply T (idQuantumChannel e₁) ρ.mat,
      tensorChannelApply_posSemidef T (idQuantumChannel e₁) ρ.posSemidef,
      (tensorChannelApply_trace T (idQuantumChannel e₁) ρ.mat).trans ρ.trace_one⟩
  exact ⟨σ, tensor_precompose N T D M (fun X => (hT X).trans (hD _).symm) ρ.mat⟩

end

end InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds

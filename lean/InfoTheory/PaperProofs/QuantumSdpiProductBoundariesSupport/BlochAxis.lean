import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.PropositionsClosed
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Theorem2PureBinary
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Theorem2Repetition

/-! The maximizing Bloch direction for arbitrary unital qubit channels.
Only the largest singular value and a maximizing right singular vector are
needed. We obtain them variationally on the Euclidean unit sphere, then
diagonalize the two Pauli observables, including at zero output gain. -/

open scoped Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

abbrev BlochSpace := EuclideanSpace ℝ (Fin 3)
private abbrev QMat := Matrix (Fin 2) (Fin 2) ℂ

/-- The Pauli observable x σ₁ + y σ₂ + z σ₃. -/
def pauliObservable (v : BlochSpace) : QMat :=
  !![(v 2 : ℂ), (v 0 : ℂ) - (v 1 : ℂ) * Complex.I;
    (v 0 : ℂ) + (v 1 : ℂ) * Complex.I, -(v 2 : ℂ)]

private lemma pauli_herm (v : BlochSpace) : (pauliObservable v).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliObservable, Matrix.conjTranspose_apply] ; ring

private lemma pauli_trace (v : BlochSpace) : (pauliObservable v).trace = 0 := by
  simp [pauliObservable, Matrix.trace, Fin.sum_univ_two]

private lemma pauli_det (v : BlochSpace) : (pauliObservable v).det = -(‖v‖ : ℂ)^2 := by
  rw [← Complex.ofReal_pow, EuclideanSpace.real_norm_sq_eq]
  simp [pauliObservable, Matrix.det_fin_two, Fin.sum_univ_succ]
  ring_nf
  rw [Complex.I_sq]
  ring

private def blochCoordinates (A : QMat) : BlochSpace :=
  WithLp.toLp 2 ![(A 1 0).re, (A 1 0).im, (A 0 0).re]

private lemma pauli_coordinates {A : QMat} (hA : A.IsHermitian) (ht : A.trace = 0) :
    pauliObservable (blochCoordinates A) = A := by
  have ha : ((A 0 0).re : ℂ) = A 0 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hA.eq 0) 0)
    simp [Matrix.conjTranspose_apply] at h
    apply Complex.ext <;> simp ; linarith
  have hb : star (A 1 0) = A 0 1 := congrFun (congrFun hA.eq 0) 1
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at ht
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliObservable, blochCoordinates, ha]
  all_goals first
    | linear_combination -ht
    | rw [← hb]; apply Complex.ext <;> simp

private lemma pauli_add (v w : BlochSpace) :
    pauliObservable (v + w) = pauliObservable v + pauliObservable w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliObservable] <;> ring

private lemma pauli_smul (c : ℝ) (v : BlochSpace) :
    pauliObservable (c • v) = (c : ℂ) • pauliObservable v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliObservable] <;> ring

private lemma qubit_add (N : QuantumChannel 2 2) (A B : QMat) :
    N.applyMat (A+B) = N.applyMat A + N.applyMat B := by
  simp [QuantumChannel.applyMat, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

private lemma qubit_smul (N : QuantumChannel 2 2) (c : ℂ) (A : QMat) :
    N.applyMat (c • A) = c • N.applyMat A := by
  simp [QuantumChannel.applyMat, Finset.smul_sum]

/-- The real 3 by 3 Bloch matrix, as a Euclidean linear operator. -/
def blochOperator (N : QuantumChannel 2 2) : BlochSpace →L[ℝ] BlochSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => blochCoordinates (N.applyMat (pauliObservable v))
      map_add' := by
        intro v w
        rw [pauli_add, qubit_add]
        ext i
        fin_cases i <;> simp [blochCoordinates]
      map_smul' := by
        intro c v
        rw [pauli_smul, qubit_smul]
        ext i
        fin_cases i <;> simp [blochCoordinates] }

theorem blochOperator_action (N : QuantumChannel 2 2) (v : BlochSpace) :
    N.applyMat (pauliObservable v) = pauliObservable (blochOperator N v) :=
  (pauli_coordinates (applyMat_isHermitian N (pauli_herm v))
    ((applyMat_trace N _).trans (pauli_trace v))).symm

theorem blochOperator_unital (N : QuantumChannel 2 2) (hu : N.applyMat 1 = 1) (v : BlochSpace) :
    N.applyMat (1 + pauliObservable v) = 1 + pauliObservable (blochOperator N v) := by
  rw [qubit_add, hu, blochOperator_action]

theorem blochOperator_max (N : QuantumChannel 2 2) :
    ∃ v : BlochSpace, ‖v‖ = 1 ∧ ‖blochOperator N v‖ = ‖blochOperator N‖ := by
  let T := blochOperator N
  have hne : (Metric.sphere (0 : BlochSpace) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨v, hv, hm⟩ := (isCompact_sphere (0 : BlochSpace) 1).exists_isMaxOn hne
    T.continuous.norm.continuousOn
  have hv' : ‖v‖ = 1 := by simpa using hv
  refine ⟨v, hv', le_antisymm (by simpa [hv'] using T.le_opNorm v) ?_⟩
  exact ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _) fun w hw =>
    hm (by simpa using hw)

/-- Ordered eigenprojections. Their sum and difference are all that the
binary restriction needs. This includes v = 0 without dividing by ‖v‖. -/
private lemma pauli_axes (v : BlochSpace) :
    ∃ (a b : Fin 2 → ℂ) (ha : ∑ i, ‖a i‖^2 = 1) (hb : ∑ i, ‖b i‖^2 = 1),
      star a ⬝ᵥ b = 0 ∧
      (pureState a ha).mat + (pureState b hb).mat = 1 ∧
      pauliObservable v = (‖v‖ : ℂ) • ((pureState a ha).mat - (pureState b hb).mat) := by
  let hA := pauli_herm v
  let U := hermEigUnitary hA
  let a := fun i => U i 0
  let b := fun i => U i 1
  have hnorm (j : Fin 2) : ∑ i, ‖U i j‖ ^ 2 = 1 := by
    change ∑ i, ‖hA.eigenvectorBasis j i‖ ^ 2 = 1
    rw [← EuclideanSpace.norm_sq_eq, hA.eigenvectorBasis.orthonormal.1 j, one_pow]
  have horth (i j : Fin 2) (hij : i ≠ j) : star (fun k => U k i) ⬝ᵥ (fun k => U k j) = 0 := by
    have h := congrFun (congrFun (hermEigUnitary_mul_self hA) i) j
    rw [Matrix.one_apply_ne hij] at h
    exact h
  let P := (pureState a (hnorm 0)).mat
  let Q := (pureState b (hnorm 1)).mat
  have hsum : P + Q = 1 := by
    rw [← hermEigUnitary_self_mul hA]
    ext i j
    simp [P, Q, pureState, Matrix.mul_apply, Fin.sum_univ_two, a, b, U]
  have htr := (sum_eigenvalues_eq_trace hA).trans (pauli_trace v)
  rw [Fin.sum_univ_two] at htr
  have hneg : (hA.eigenvalues 1 : ℂ) = -(hA.eigenvalues 0 : ℂ) := by linear_combination htr
  have hdet := hA.det_eq_prod_eigenvalues
  change (pauliObservable v).det = ∏ i, (hA.eigenvalues i : ℂ) at hdet
  rw [pauli_det, Fin.prod_univ_two, hneg] at hdet
  have he : (hA.eigenvalues 0 : ℂ)^2 = (‖v‖ : ℂ)^2 := by linear_combination hdet
  have hdec : pauliObservable v = (hA.eigenvalues 0 : ℂ) • (P - Q) := by
    have hspec : pauliObservable v = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U, hermEigUnitary, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Function.comp_def] using hA.spectral_theorem
    refine hspec.trans ?_
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, P, Q, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul, pureState, Matrix.of_apply, a, b, hneg]
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · exact ⟨a,b,hnorm 0,hnorm 1,horth 0 1 (by decide),hsum,by rw [hdec,h]⟩
  · refine ⟨b,a,hnorm 1,hnorm 0,horth 1 0 (by decide),by rw [add_comm]; exact hsum,?_⟩
    rw [hdec,h,neg_smul,← smul_neg,neg_sub]

private lemma bloch_norm_bound {v : BlochSpace} (h : (1 + pauliObservable v).PosSemidef) :
    ‖v‖^2 ≤ 1 := by
  have hdet : (1 + pauliObservable v).det =
      1 + (pauliObservable v).trace + (pauliObservable v).det := by
    simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]; ring
  have hnn := h.det_nonneg
  rw [hdet, pauli_trace, pauli_det, add_zero, ← sub_eq_add_neg,
    ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.zero_le_real] at hnn
  exact sub_nonneg.mp hnn

theorem unital_hasBlochAxisGain (N : QuantumChannel 2 2) (hu : N.applyMat 1 = 1) :
    HasBlochAxisGain N (‖blochOperator N‖^2) := by
  obtain ⟨v, hv, hm⟩ := blochOperator_max N
  obtain ⟨a,b,ha,hb,hab,hsum,hdec⟩ := pauli_axes v
  obtain ⟨c,d,hc,hd,hcd,hsum',hdec'⟩ := pauli_axes (blochOperator N v)
  rw [hv, Complex.ofReal_one, one_smul] at hdec
  rw [hm] at hdec'
  have hp : (pureState a ha).mat = (1/2 : ℂ) • (1 + pauliObservable v) := by
    rw [hdec, ← hsum]; module
  have hq : (pureState b hb).mat = (1/2 : ℂ) • (1 - pauliObservable v) := by
    rw [hdec, ← hsum]; module
  have hle : ‖blochOperator N‖^2 ≤ 1 := by
    rw [← hm]
    apply bloch_norm_bound
    rw [← blochOperator_unital N hu, show (1 + pauliObservable v) =
      (2 : ℂ) • (pureState a ha).mat by rw [hp]; module]
    exact applyMat_posSemidef N ((pureState a ha).posSemidef.smul (by norm_num : (0 : ℂ) ≤ 2))
  have hsub : N.applyMat (1 - pauliObservable v) = 1 - pauliObservable (blochOperator N v) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ (pauliObservable v), qubit_add, qubit_smul, hu,
      blochOperator_action, neg_one_smul, sub_eq_add_neg]
  refine ⟨sq_nonneg _, hle, a,b,c,d,ha,hb,hc,hd,hab,hcd,?_,?_⟩
  · apply densityMatrix_ext
    change N.applyMat (pureState a ha).mat = _
    rw [hp, qubit_smul, blochOperator_unital N hu, hdec', ← hsum']
    simp only [binaryPureMix, mixDensity, Real.sqrt_sq (norm_nonneg _)]
    push_cast
    module
  · apply densityMatrix_ext
    change N.applyMat (pureState b hb).mat = _
    rw [hq, qubit_smul, hsub, hdec', ← hsum']
    simp only [binaryPureMix, mixDensity, Real.sqrt_sq (norm_nonneg _)]
    push_cast
    module

/-- Proposition 2 with gains expressed purely in terms of the Bloch matrix.
No hypothesis about a maximizing axis or the value of a coefficient is needed. -/
theorem proposition2_unital {k : ℕ} (hk : 1 ≤ k) (N : Fin k → QuantumChannel 2 2)
    (hu : ∀ i, (N i).applyMat 1 = 1) :
    let g := fun i => ‖blochOperator (N i)‖^2
    (∀ i, g i = 1 → etaD umegakiRelEntropy (channelProd k N) = 1) ∧
    ((∀ i, g i < 1) →
      let S := ∑ i : Fin k, g i / (1 - g i)
      S / (1 + S) ≤ etaD umegakiRelEntropy (channelProd k N)) :=
  proposition2_hetero_odds hk N _ (fun i => unital_hasBlochAxisGain (N i) (hu i))

/-- Hiai and Ruskai, J. Math. Phys. 57 (2016), Thm. 6.1, Umegaki instance.
This is an external premise only for writing the bound in terms of η_D. -/
def HiaiRuskaiThm61_Unital (N : QuantumChannel 2 2) : Prop :=
  etaD umegakiRelEntropy N = ‖blochOperator N‖^2

/-- A classical channel has commuting outputs, and diagonal inputs suffice. -/
theorem classical_commuting_eq {k m : ℕ} (hk : 2 ≤ k) (W : Fin k → Fin m → ℝ)
    (hW_nn : ∀ x y, 0 ≤ W x y) (hW_sum : ∀ x, ∑ y : Fin m, W x y = 1) :
    let N := embeddedClassicalChannel W hW_nn hW_sum
    sSup (binaryLocalRatios N (fun A B => A.mat * B.mat = B.mat * A.mat)) =
      commutingEtaD umegakiRelEntropy N ∧
    commutingEtaD umegakiRelEntropy N = etaKL W := by
  intro N
  constructor
  · apply binaryLocalRatios_eq_of_all hk
    intro ρ σ
    change N.applyMat ρ.mat * N.applyMat σ.mat = N.applyMat σ.mat * N.applyMat ρ.mat
    simp [N,embeddedClassicalChannel_applyMat,Matrix.diagonal_mul_diagonal,mul_comm]
  · refine le_antisymm ?_ (embeddedClassical_etaKL_le_commuting W hW_nn hW_sum)
    exact (commutingEtaD_le_etaD _ N (commutingEtaD_set_nonempty hk N)).trans
      (embeddedClassical_etaD_eq_etaKL W hW_nn hW_sum).le

/-- At the maximally mixed prior the eigenstates of a maximizing Pauli
direction give the full squared gain, with commuting outputs. -/
theorem unital_binaryLocal_max (N : QuantumChannel 2 2) (hu : N.applyMat 1 = 1) :
    ‖blochOperator N‖^2 ∈ binaryLocalRatios N (fun A B => A.mat * B.mat = B.mat * A.mat) := by
  obtain ⟨v,hv,hm⟩ := blochOperator_max N
  obtain ⟨a,b,ha,hb,hab,hsum,hdec⟩ := pauli_axes v
  rw [hv, Complex.ofReal_one, one_smul] at hdec
  let A := applyDensity N (pureState a ha)
  let B := applyDensity N (pureState b hb)
  have hsum' : A.mat + B.mat = 1 := by
    change N.applyMat _ + N.applyMat _ = _
    rw [← qubit_add, hsum, hu]
  have hdiff : A.mat - B.mat = pauliObservable (blochOperator N v) := by
    change N.applyMat _ - N.applyMat _ = _
    rw [← blochOperator_action, hdec, sub_eq_add_neg _ (pureState b hb).mat, ← neg_one_smul ℂ, qubit_add,
      qubit_smul, neg_one_smul, sub_eq_add_neg]
  have h₀ : (0 : ℝ) < 1/2 := by norm_num
  have h₁ : (1/2 : ℝ) < 1 := by norm_num
  refine ⟨a,b,ha,hb,1/2,h₀,h₁,hab,?_,?_⟩
  · change A.mat * B.mat = B.mat * A.mat
    rw [show B.mat = 1 - A.mat by rw [← hsum']; abel]
    simp [Matrix.mul_sub, Matrix.sub_mul]
  have hs : (mixDensity (1/2) h₀.le h₁.le A B).mat = ((1/2 : ℝ) : ℂ) • (1 : QMat) := by
    simp only [mixDensity, ← hsum']
    push_cast
    module
  have hp : (mixDensity (1/2) h₀.le h₁.le A B).mat.PosDef := by
    rw [hs]
    exact Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr h₀)
  have hd : (1 : QMat)ᴴ * (mixDensity (1/2) h₀.le h₁.le A B).mat * 1 =
      Matrix.diagonal (fun _ => ((1/2 : ℝ) : ℂ)) := by
    rw [hs]
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [binaryMixLocalBkm_eq_of_posDef A B h₀ h₁ hp,
    petzPrimalNormSq_of_unitary_diag bkmMean hp (V := (1 : QMat)) (by simp) (by simp)
      (fun _ => 1/2) hd, hdiff, ← hm, EuclideanSpace.real_norm_sq_eq]
  simp only [weightedMatrixForm, bkmMean.diag h₀]
  simp [pauliObservable, Complex.normSq_apply,
    Fin.sum_univ_succ]
  ring

/-- Hiai–Ruskai identifies the single-copy value. The preceding witness
identifies it with both restricted suprema, including zero gain. -/
theorem unital_commuting_eq (N : QuantumChannel 2 2) (hu : N.applyMat 1 = 1)
    (hHR : HiaiRuskaiThm61_Unital N) :
    sSup (binaryLocalRatios N (fun A B => A.mat * B.mat = B.mat * A.mat)) =
      commutingEtaD umegakiRelEntropy N ∧
    commutingEtaD umegakiRelEntropy N = etaD umegakiRelEntropy N := by
  have hle := binaryLocalRatios_le (by norm_num) N (fun A B => A.mat * B.mat = B.mat * A.mat)
  have hle' := commutingEtaD_le_etaD umegakiRelEntropy N (commutingEtaD_set_nonempty (by norm_num) N)
  have hge : etaD umegakiRelEntropy N ≤
      sSup (binaryLocalRatios N (fun A B => A.mat * B.mat = B.mat * A.mat)) := by
    rw [show etaD umegakiRelEntropy N = ‖blochOperator N‖^2 from hHR]
    refine le_csSup ⟨1, ?_⟩ (unital_binaryLocal_max N hu)
    rintro _ ⟨_,_,_,_,_,h₀,h₁,_,_,rfl⟩
    exact binaryMixLocalBkm_le_one _ _ h₀ h₁
  exact ⟨le_antisymm hle (hle'.trans hge), le_antisymm hle' (hge.trans hle)⟩

/-- The commuting equality required for erasure and the Bell example follows
from the ordinary single-copy theorem, including the endpoints. -/
theorem depolarizing_of_unital {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hHR : HiaiRuskaiThm61_Unital (qubitDepolarizingChannel p hp0 hp1)) :
    HiaiRuskaiThm61_Depolarizing p hp0 hp1 := by
  let N := qubitDepolarizingChannel p hp0 hp1
  have hu : N.applyMat 1 = 1 := by
    unfold N
    rw [qubitDepolarizingChannel_applyMat_any, Matrix.trace_one]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    push_cast
    module
  have he : ‖blochOperator N‖ = 1 - p := by
    obtain ⟨v,hv,hm⟩ := blochOperator_max N
    have h : blochOperator N v = (1 - p) • v := by
      change blochCoordinates ((qubitDepolarizingChannel p hp0 hp1).applyMat (pauliObservable v)) = _
      rw [qubitDepolarizingChannel_applyMat_any, pauli_trace, zero_smul, smul_zero, add_zero,
        ← pauli_smul]
      ext i
      fin_cases i <;> simp [blochCoordinates, pauliObservable]
    rw [← hm,h,norm_smul,hv,mul_one,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hp1)]
  have hh : etaD umegakiRelEntropy N = (1 - p)^2 := by rw [← he]; exact hHR
  exact ⟨hh,(unital_commuting_eq N hu hHR).2.trans hh⟩

theorem proposition2_unital_etaD {k : ℕ} (hk : 1 ≤ k) (N : Fin k → QuantumChannel 2 2)
    (hu : ∀ i, (N i).applyMat 1 = 1) (hHR : ∀ i, HiaiRuskaiThm61_Unital (N i)) :
    let g := fun i => etaD umegakiRelEntropy (N i)
    (∀ i, g i = 1 → etaD umegakiRelEntropy (channelProd k N) = 1) ∧
    ((∀ i, g i < 1) →
      let S := ∑ i : Fin k, g i / (1 - g i)
      S / (1 + S) ≤ etaD umegakiRelEntropy (channelProd k N)) := by
  exact proposition2_hetero_odds hk N _ (fun i => by
    rw [show etaD umegakiRelEntropy (N i) = ‖blochOperator (N i)‖^2 from hHR i]
    exact unital_hasBlochAxisGain (N i) (hu i))

/-- A nonconstant witness for the cited hypothesis. -/
theorem hiaiRuskaiThm61_unital_nonvacuous :
    (idQuantumChannel 2).applyMat 1 = 1 ∧ HiaiRuskaiThm61_Unital (idQuantumChannel 2) := by
  refine ⟨idQuantumChannel_applyMat _ _, ?_⟩
  have he : ‖blochOperator (idQuantumChannel 2)‖ = 1 := by
    obtain ⟨v,hv,hm⟩ := blochOperator_max (idQuantumChannel 2)
    have h : blochOperator (idQuantumChannel 2) v = v := by
      change blochCoordinates ((idQuantumChannel 2).applyMat (pauliObservable v)) = v
      rw [idQuantumChannel_applyMat]
      ext i
      fin_cases i <;> simp [blochCoordinates, pauliObservable]
    rw [h, hv] at hm
    exact hm.symm
  have hρ (ρ : DensityMatrix 2) : applyDensity (idQuantumChannel 2) ρ = ρ :=
    densityMatrix_ext (idQuantumChannel_applyMat 2 ρ.mat)
  unfold HiaiRuskaiThm61_Unital
  rw [he, one_pow]
  have hne := etaD_set_nonempty (by norm_num : 2 ≤ 2) (idQuantumChannel 2)
  refine le_antisymm (etaD_le_one _ _ hne) ?_
  obtain ⟨_, ρ, σ, hp, hf, rfl⟩ := hne
  exact le_csSup (etaD_bddAbove _ _) ⟨ρ,σ,hp,hf,by
    rw [hρ, hρ, div_self (ENNReal.toReal_pos hp.ne' hf.ne).ne']⟩

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

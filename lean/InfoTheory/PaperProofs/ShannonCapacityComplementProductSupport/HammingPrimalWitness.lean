import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.ArbitraryDPsd
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Lean.Util.CollectAxioms

/-!
# The explicit primal matrix of the arbitrary-distance Hamming certificate
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open InfoTheory InfoTheory.Known

/-- Distance-(d) adjacency divided by ((q-1)^d). -/
noncomputable def normalizedHammingDistanceMatrix (k q d : ℕ) :
    Matrix (Fin k → Fin q) (Fin k → Fin q) ℝ :=
  fun u v => if hammingDist u v = d then (((q : ℝ) - 1) ^ d)⁻¹ else 0

/-- The positivity implication of the Hamming Bose–Mesner spectral decomposition
of Delsarte (1973, §4.1.1, Thm. 4.2), for the normalized distance matrices. -/
structure HammingSpectrumPSD : Prop where
  nonnegative_eigenvalues : ∀ (k q m : ℕ) (d : Fin (m + 1) → ℕ) (b : Fin (m + 1) → ℝ),
    1 ≤ k → 2 ≤ q → (∀ i, d i ≤ k) →
    (∀ s ≤ k, 0 ≤ ∑ i : Fin (m + 1), b i * hammingEig k ((q : ℝ) - 1) (d i) s) →
    (∑ i : Fin (m + 1), b i • normalizedHammingDistanceMatrix k q (d i)).PosSemidef

/-- The specific normalized matrix in Lemma 2. -/
noncomputable def hammingPrimalWitness (k q m : ℕ)
    (d : Fin (m + 1) → ℕ) (b : Fin (m + 1) → ℝ) : Matrix (Fin k → Fin q) (Fin k → Fin q) ℝ :=
  (((q : ℝ) ^ k)⁻¹) • ∑ i : Fin (m + 1), b i • normalizedHammingDistanceMatrix k q (d i)

private lemma hammingPrimalWitness_apply (k q m : ℕ) (d : Fin (m + 1) → ℕ)
    (b : Fin (m + 1) → ℝ) (x y : Fin k → Fin q) :
    hammingPrimalWitness k q m d b x y =
      (((q : ℝ) ^ k)⁻¹) * ∑ i : Fin (m + 1), b i * normalizedHammingDistanceMatrix k q (d i) x y := by
  simp [hammingPrimalWitness, Matrix.smul_apply, Matrix.sum_apply]

private lemma hammingDist_eq_zero_imp_eq {k q : ℕ} {x y : Fin k → Fin q}
    (h : hammingDist x y = 0) : x = y := by
  funext j
  by_contra hne
  have hj : j ∈ Finset.univ.filter (fun i : Fin k => x i ≠ y i) := by simp [hne]
  have hPos : 0 < hammingDist x y := Finset.card_pos.mpr ⟨j, hj⟩
  omega

/-- Lemma 2 with primal feasibility of the specified matrix and the exact terminal
binomial product. The spectral input is the published Hamming decomposition. -/
theorem arbitrary_D_psd_certificate_complete (hSDP : HammingSchemeSDP)
    (hSpectrum : HammingSpectrumPSD) (k q m : ℕ) (D : Finset ℕ) (d : Fin (m + 1) → ℕ)
    (hk : 3 ≤ k) (hq : 2 ≤ q) (hQ : (k : ℝ) ^ 4 ≤ (q : ℝ) - 1)
    (hd0 : d 0 = 0) (hmono : StrictMono d)
    (hdD : ∀ i : Fin (m + 1), i ≠ 0 → d i ∈ D)
    (hdk : ∀ i : Fin (m + 1), d i ≤ k) :
    let Q := (q : ℝ) - 1
    let b := psdWeight k Q d
    let X := hammingPrimalWitness k q m d b
    X.PosSemidef ∧ X.trace = 1 ∧
      (∀ x y, (hammingGraph k q D)ᶜ.Adj x y → X x y = 0) ∧
      (∑ i : Fin (m + 1), b i * (Nat.choose k (d i) : ℝ)) ≤
        lovaszTheta (hammingGraph k q D)ᶜ ∧
      b (Fin.last m) ≤ ∑ i : Fin (m + 1), b i * (Nat.choose k (d i) : ℝ) ∧
      b (Fin.last m) = (Q / (k : ℝ) ^ 4) ^ m *
        ∏ i : Fin m, (Nat.choose (d i.succ) (d i.castSucc) : ℝ) := by
  intro Q b X
  classical
  have hEigen := arbitrary_D_psd_eigenvalues_pos k m Q d hk hQ hd0 hmono hdk
  have hPSD := hSpectrum.nonnegative_eigenvalues k q m d b (by omega) hq hdk
    (fun s hs => (hEigen s hs).le)
  have hXPSD : X.PosSemidef := hPSD.smul (by positivity : 0 ≤ ((q : ℝ) ^ k)⁻¹)
  have hQpow : (q : ℝ) ^ k ≠ 0 := (pow_pos (Nat.cast_pos.mpr (by omega)) k).ne'
  have hDiag (x : Fin k → Fin q) : X x x = ((q : ℝ) ^ k)⁻¹ := by
    change hammingPrimalWitness k q m d b x x = _
    rw [hammingPrimalWitness_apply]
    have hSum : ∑ i : Fin (m + 1), b i * normalizedHammingDistanceMatrix k q (d i) x x = 1 := by
      rw [Finset.sum_eq_single_of_mem (0 : Fin (m + 1)) (Finset.mem_univ _)]
      · change psdWeight k Q d 0 * normalizedHammingDistanceMatrix k q (d 0) x x = 1
        simp [psdWeight_zero, normalizedHammingDistanceMatrix, hd0, hammingDist_self]
      · intro i _ hi
        have hdNe : d i ≠ 0 := fun h => hi (hmono.injective (h.trans hd0.symm))
        simp [normalizedHammingDistanceMatrix, hammingDist_self, hdNe.symm]
    rw [hSum, mul_one]
  have hTrace : X.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, hDiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, mul_inv_cancel₀ hQpow]
  have hSupport : ∀ x y, (hammingGraph k q D)ᶜ.Adj x y → X x y = 0 := by
    intro x y hxy
    obtain ⟨hne, hNonedge⟩ := (SimpleGraph.compl_adj (hammingGraph k q D) x y).mp hxy
    change hammingPrimalWitness k q m d b x y = _
    rw [hammingPrimalWitness_apply]
    have hSum : ∑ i : Fin (m + 1), b i * normalizedHammingDistanceMatrix k q (d i) x y = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hDist : hammingDist x y ≠ d i := by
        intro heq
        by_cases hi : i = 0
        · subst i
          exact hne (hammingDist_eq_zero_imp_eq (heq.trans hd0))
        · exact hNonedge ⟨hne, heq.symm ▸ hdD i hi⟩
      simp [normalizedHammingDistanceMatrix, hDist]
    rw [hSum, mul_zero]
  obtain ⟨hTerm, hTheta⟩ := arbitrary_D_psd_certificate hSDP k q m D d hk hq hQ hd0 hmono hdD hdk
  refine ⟨hXPSD, hTrace, hSupport, hTheta, hTerm, ?_⟩
  have hStep (i : Fin m) : psdStep d i = (Nat.choose (d i.succ) (d i.castSucc) : ℝ) := by
    have hs : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) = i.succ := Fin.ext rfl
    have hc : (⟨i.val, by omega⟩ : Fin (m + 1)) = i.castSucc := Fin.ext rfl
    rw [psdStep, dite_eq_left i.isLt, hs, hc]
  change psdWeight k Q d (Fin.last m) = _
  rw [psdWeight, Fin.val_last, ← Fin.prod_univ_eq_prod_range (fun j => psdStep d j) m]
  simp only [hStep]

end InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open Lean InfoTheory.PaperProofs.ShannonCapacityComplementProduct in
run_cmd do
  let decl := ``arbitrary_D_psd_certificate_complete
  let axioms ← collectAxioms decl
  unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected axioms for {decl}: {axioms}"

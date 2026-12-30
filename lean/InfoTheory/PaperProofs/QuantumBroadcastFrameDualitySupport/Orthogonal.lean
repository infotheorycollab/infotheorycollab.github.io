import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Measurement

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral
open Matrix Unitary
open scoped Classical Matrix MatrixOrder ComplexOrder
variable {U D : Type} [Fintype U] [Fintype D] [DecidableEq D]

lemma zero_col {A : Op D} (ha : A.PosSemidef) {j : D} (h : (A j j).re = 0)
    (i : D) : A i j = 0 := by
  have h₀ : A j j = 0 :=
    Complex.ext h (Complex.nonneg_iff.mp (ha.diag_nonneg (i:=j))).2.symm
  have e := (ha.dotProduct_mulVec_zero_iff (x:=Pi.single j 1)).mp (by
    simp [dotProduct,Pi.single_apply,Matrix.mulVec_single,h₀])
  simpa [Matrix.mulVec_single] using congrFun e i

lemma zero_row {A : Op D} (ha : A.PosSemidef) {i : D} (h : (A i i).re = 0)
    (j : D) : A i j = 0 := by
  calc
    _ = Aᴴ i j := by rw [ha.isHermitian.eq]
    _ = 0 := by rw [Matrix.conjTranspose_apply,zero_col ha h,star_zero]

lemma product_zero {A B : Op D} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (V : unitary (Op D)) (h : ∀ i, 0 < readout V A i → readout V B i = 0) :
    A * B = 0 := by
  apply (conjStarAlgAut ℂ _ (star V)).injective
  change conjStarAlgAut ℂ _ (star V) (A * B) = conjStarAlgAut ℂ _ (star V) 0
  rw [map_mul,map_zero,conjStarAlgAut_star_apply,conjStarAlgAut_star_apply]
  ext i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases (readout_nn V ha k).eq_or_lt with he|he
  · exact mul_eq_zero_of_left (zero_col (ha.conjTranspose_mul_mul_same V.val) he.symm i) _
  exact mul_eq_zero_of_right _ (zero_row (hb.conjTranspose_mul_mul_same V.val) (h k he) j)

namespace Ensemble
variable (E : Ensemble U D)

lemma states_disjoint (q r : U → ℝ) (hq : ∀ u, 0 ≤ q u) (hr : ∀ u, 0 ≤ r u)
    (V : unitary (Op D)) (h : ∀ u v, 0 < q u → 0 < r v →
      ∀ i, 0 < E.profile V u i → E.profile V v i = 0) :
    E.state q * E.state r = 0 := by
  unfold state
  rw [Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro v _
  rcases (hq u).eq_or_lt with hu|hu
  · simp [← hu]
  rcases (hr v).eq_or_lt with hv|hv
  · simp [← hv]
  rw [Matrix.smul_mul,Matrix.mul_smul,product_zero (E.psd u) (E.psd v) V (h u v hu hv)]
  simp

lemma state_add (q r : U → ℝ) : E.state (q+r) = E.state q + E.state r := by
  simp [state,add_smul,Finset.sum_add_distrib]

end Ensemble
open Lean in
run_cmd do
  for n in #[``zero_col, ``zero_row, ``product_zero, ``Ensemble.states_disjoint, ``Ensemble.state_add] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral
end

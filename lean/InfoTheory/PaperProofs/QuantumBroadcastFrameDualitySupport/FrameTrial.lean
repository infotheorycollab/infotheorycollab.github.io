import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Model
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.FrameQuadrature

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral.Ensemble
open Matrix Measured Set Real
open scoped Classical Matrix MatrixOrder ComplexOrder
variable {U D : Type} [Fintype U] [Fintype D] [DecidableEq D] (E : Ensemble U D)

/-- At any maximizing prior, every missing signal is orthogonal to every active signal. -/
theorem unused {p : U → ℝ} (hp : p ∈ laws Finset.univ)
    (hm : ∀ q ∈ laws Finset.univ, E.objective q ≤ E.objective p)
    {u v : U} (hu : p u = 0) (hv : 0 < p v) : E.A v * E.A u = 0 := by
  haveI : Nonempty U := ⟨v⟩
  obtain ⟨r,hr,h⟩ := optimum E.model (Finset.univ_nonempty : (Finset.univ : Finset U).Nonempty)
  have ht (q : U → ℝ) (hq : face Finset.univ q) :
      E.model.F q ≤ (∑ i, q i) * E.model.F p :=
    (h q hq).trans (mul_le_mul_of_nonneg_left (hm _ hr)
      (Finset.sum_nonneg fun _ _ => hq.1 _))
  exact product_zero (E.psd v) (E.psd u) (E.chosen p)
    (missing E.model hp ht (Finset.mem_univ u) hu v hv)

lemma vector_mass (V : unitary (Op D)) (z : D → ℂ) (i : D) :
    readout V (vecMulVec z (star z)) i = Midpoint.mass ((V.valᴴ *ᵥ z) i) := by
  have h : star z ᵥ* V.val = star (V.valᴴ *ᵥ z) := by rw [star_mulVec,conjTranspose_conjTranspose]
  rw [readout,Matrix.star_eq_conjTranspose,mul_vecMulVec,vecMulVec_mul,h,
    Matrix.vecMulVec_apply,Pi.star_apply]
  simp [Midpoint.mass,Complex.mul_re]
  <;> ring

lemma eigen_range {w : U → ℝ} (hw : w ∈ laws Finset.univ) (i : D) :
    (E.hermitian w).eigenvalues i ∈ Icc (0:ℝ) 1 := by
  let M := E.profile (E.chosen w)
  have hn (u : U) (i : D) : 0 ≤ M u i := readout_nn _ (E.psd _) _
  have hu (u : U) : M u i ≤ 1 :=
    (Finset.single_le_sum (f:=M u) (fun _ _ => hn _ _) (Finset.mem_univ _)).trans_eq
      (E.profile_sum _ u)
  rw [← E.diagonal]
  exact ⟨Finset.sum_nonneg fun u _ => mul_nonneg (hw.1.1 _) (hn u _),
    (Finset.sum_le_sum fun u _ => mul_le_of_le_one_right (hw.1.1 u) (hu u)).trans_eq hw.2⟩

/-- Arbitrary complex trial vectors, represented in the chosen eigenbasis. -/
theorem certificate (z : U → D → ℂ) (hz : ∀ u, E.A u = vecMulVec (z u) (star (z u)))
    {w : U → ℝ} (hw : w ∈ laws Finset.univ) (hp : ∀ u, 0 < w u)
    (g : Midpoint.Grid) (y : U → ℕ → D → ℂ) (u : U) :
    entry (E.model.M w) w u ≤
      (∑ j ∈ Finset.range g.m, g.weight j * Midpoint.trial (E.hermitian w).eigenvalues
        ((E.chosen w).valᴴ *ᵥ z u) (y u j) (g.t j)) - log (w u) := by
  have he (i : D) : E.model.M w u i =
      Midpoint.mass (((E.chosen w).valᴴ *ᵥ z u) i) := by
    change readout _ (E.A u) i = _
    rw [hz]
    exact vector_mass _ _ _
  have hm : (∑ i, Midpoint.mass (((E.chosen w).valᴴ *ᵥ z u) i)) = 1 := by
    simp_rw [← he]
    exact E.model.total w u
  have hs (i : D) (hi : (E.hermitian w).eigenvalues i = 0) :
      Midpoint.mass (((E.chosen w).valᴴ *ᵥ z u) i) = 0 := by
    rw [← he]
    apply le_antisymm _ (E.model.nonneg w u i)
    apply nonpos_of_mul_nonpos_right _ (hp u)
    exact (positive hw.1.1 (E.model.nonneg w) u i).trans_eq ((congrFun (E.diagonal w) i).trans hi)
  unfold entry
  rw [sub_le_sub_iff_right]
  have hd : mix (E.model.M w) w = (E.hermitian w).eigenvalues := E.diagonal w
  simp_rw [hd,he]
  exact Midpoint.quad g (E.eigen_range hw) hm hs (y u)

open Lean in
run_cmd do
  for n in #[``unused,``vector_mass,``eigen_range,``certificate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral.Ensemble
end

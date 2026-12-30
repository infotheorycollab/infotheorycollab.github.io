import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.LiftMax
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.BinaryGram
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral.Lift
open Matrix Real Set Filter Measured
open scoped Classical Matrix MatrixOrder ComplexOrder Topology ComplexConjugate
variable {U D G : Type} [Fintype U] [Fintype D] [DecidableEq U] [DecidableEq D]

/-- Diagonal entries of the usual spectral matrix power. -/
def powerDiag {A : Op U} (h : A.IsHermitian) (a : ℝ) (i : U) :=
  ∑ j, transition (star (1 : unitary (Op U)) * h.eigenvectorUnitary) i j *
    h.eigenvalues j ^ a

/-- Araki–Lieb–Thirring, as stated in Audenaert, Theorem 1, at q=1, applied
to the coefficient matrix and a nonnegative diagonal multiplier. -/
def ALT :=
  ∀ (M : Op (Fin 2)) (hm : M.PosSemidef) (a : ℝ), 1 < a → ∀ r : Fin 2 → ℝ,
    (∀ i, 0 ≤ r i) →
    trPower a (powers r (1/2) * M * powers r (1/2)) ≤
      ∑ i, r i ^ a * powerDiag hm.isHermitian a i

def c := Real.sqrt 2 / 2
lemma c_pos : 0 < c := by unfold c; positivity
lemma c_lt : c < 1 := by unfold c; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
lemma c_sq : c^2 = 1/2 := by rw [c,div_pow,Real.sq_sqrt (by norm_num)]; norm_num

def cap (a : ℝ) := ((1+c)^a + (1-c)^a)/2

def Binary (M : Op (Fin 2)) :=
  (∀ i, M i i = 1) ∧ M 0 1 * M 1 0 = (1:ℂ)/2

lemma roots {M : Op (Fin 2)} (h : Binary M) :
    M.charpoly.roots = {(↑(1+c):ℂ),(↑(1-c):ℂ)} := by
  apply binary_roots
  · simp [Matrix.trace,Matrix.diag,Fin.sum_univ_two,h.1] <;> ring
  rw [Matrix.det_fin_two,h.1,h.1,h.2,← Complex.ofReal_mul,
    show (1+c)*(1-c) = 1/2 by nlinarith [c_sq]]
  norm_num

lemma eigen {M : Op (Fin 2)} (hm : M.IsHermitian) (h : Binary M) (j : Fin 2) :
    hm.eigenvalues j = 1+c ∨ hm.eigenvalues j = 1-c := by
  have he : (↑(hm.eigenvalues j):ℂ) ∈ M.charpoly.roots := by
    rw [hm.roots_charpoly_eq_eigenvalues]
    exact Multiset.mem_map.mpr ⟨j,by simp,rfl⟩
  simp [roots h] at he
  rcases he with he|he
  · left; simpa using congrArg Complex.re he
  · right; simpa using congrArg Complex.re he

lemma flat {M : Op (Fin 2)} (hm : M.IsHermitian) (h : Binary M) (a : ℝ) (i : Fin 2) :
    powerDiag hm a i = cap a := by
  let slope := ((1+c)^a - (1-c)^a) / (2*c)
  let W := star (1 : unitary (Op (Fin 2))) * hm.eigenvectorUnitary
  have hp := c_pos
  have e (j : Fin 2) :
      hm.eigenvalues j ^ a = cap a + slope * (hm.eigenvalues j - 1) := by
    unfold cap slope
    rcases eigen hm h j with e|e <;> rw [e] <;> field_simp <;> ring
  have hd : ∑ j, transition W i j * hm.eigenvalues j = 1 := by
    simpa [readout,h.1,W] using (transition_eq hm 1 i).symm
  unfold powerDiag
  simp_rw [e]
  change ∑ j, transition W i j * (cap a + slope * (hm.eigenvalues j - 1)) = _
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,transition_row,one_mul]
  have he (j) : transition W i j * (slope * (hm.eigenvalues j - 1)) =
      slope * (transition W i j * hm.eigenvalues j - transition W i j) := by ring
  simp_rw [he]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,hd,transition_row]
  ring

lemma upper (hc : ALT) {V : Matrix D (Fin 2) ℂ} (h : Binary (Vᴴ * V))
    {a : ℝ} (ha : 1 < a) {r : Fin 2 → ℝ} (hr : r ∈ Renyi.unit a) :
    trPower a (weighted V r) ≤ cap a := by
  have hm := posSemidef_conjTranspose_mul_self V
  have hl := hc _ hm a ha r hr.1
  simp_rw [flat hm.isHermitian h] at hl
  rw [← Finset.sum_mul,hr.2,one_mul] at hl
  have he : trPower a (gram V r) = trPower a (weighted V r) :=
    gram_cycle V hr.1 (fun z => z.re ^ a) (by simp [zero_rpow (show a ≠ 0 by linarith)])
  exact he.symm.trans_le hl

open Lean in
run_cmd do
  for n in #[``powerDiag, ``ALT, ``c, ``c_pos, ``c_lt, ``c_sq, ``cap, ``Binary, ``roots, ``eigen, ``flat, ``upper] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral.Lift
end

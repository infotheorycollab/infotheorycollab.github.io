import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Renyi
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.OneUse
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.OverlapTrace

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ
open Matrix Spectral Set
open scoped Classical Matrix ComplexOrder MatrixOrder
variable {I V : Type} {d n : ℕ} [Fintype I] [Fintype V]
variable (N : Channel (I × V) I d)

lemma kron_trace (f : Fin n → Op (Fin d)) : (kron f).trace = ∏ i, (f i).trace := by
  simp only [kron,Matrix.trace,Matrix.diag,Matrix.of_apply]
  exact (Fintype.prod_sum (κ:=fun _ : Fin n => Fin d) (fun i j => f i j j)).symm

lemma kron_pos (f : Fin n → Op (Fin d)) (h : ∀ i, (f i).PosSemidef) :
    (kron f).PosSemidef := by
  choose B hB using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h i).nonneg
  have he : kron f = (kron B)ᴴ * kron B := by
    rw [← kron_star,← kron_mul]
    exact congrArg kron (funext hB)
  rw [he]
  exact posSemidef_conjTranspose_mul_self _

def wordFamily (n : ℕ) : Family (Fin n → I) (Fin n → V) (Fin n → Fin d) where
  M u v := kron fun i => (N.state (u i,v i)).mat
  psd u v := kron_pos _ fun _ => (N.state _).posSemidef
  tr u v := by simp only [kron_trace,DensityMatrix.trace_one,Finset.prod_const_one]

lemma word_pure {v : I → V → Fin d → ℂ} (hv : (family N).Pure v) (n : ℕ) :
    (wordFamily N n).Pure (fun u g i => ∏ k, v (u k) (g k) (i k)) := by
  intro u g i j
  simp only [wordFamily,kron,of_apply,star_prod,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => hv _ _ _ _

lemma trace_product (u v : Fin n → I) (g h : Fin n → V) :
    ((wordFamily N n).M u g * (wordFamily N n).M v h).trace =
    ∏ i, ((N.state (u i,g i)).mat * (N.state (v i,h i)).mat).trace := by
  simp only [wordFamily,← kron_mul,kron_trace]

lemma trace_real (A B : DensityMatrix d) :
    (A.mat * B.mat).trace = ((A.mat * B.mat).trace.re : ℂ) := by
  have he : 0 ≤ (A.mat * B.mat).trace := by
    obtain ⟨X,hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp A.posSemidef.nonneg
    rw [hX,Matrix.star_eq_conjTranspose,← trace_mul_cycle X B.mat Xᴴ]
    exact (B.posSemidef.mul_mul_conjTranspose_same X).trace_nonneg
  apply Complex.ext
  · simp
  simp [← (Complex.nonneg_iff.mp he).2]

theorem overlap_word [Nonempty I] {μ : ℝ} (hμ : 0 ≤ μ)
    (hb : ∀ u v x y, ((N.state (u,x)).mat * (N.state (v,y)).mat).trace.re ≤
      if u=v then 1 else μ)
    (g : (Fin n → I) → (Fin n → V)) {p : (Fin n → I) → ℝ}
    (hp : p ∈ stdSimplex ℝ (Fin n → I)) :
    ((wordFamily N n).choose g).objective p ≤
      n * Real.log (1 + ((Fintype.card I : ℝ)-1)*μ) := by
  apply Ensemble.overlap_trace _ hp hμ
  intro u v
  simp only [Family.choose,trace_product,Measured.kernel]
  have he (i : Fin n) := trace_real (N.state (u i,g u i)) (N.state (v i,g v i))
  conv_lhs =>
    enter [1,2,i]
    rw [he]
  rw [← Complex.ofReal_prod,Complex.ofReal_re]
  exact Finset.prod_le_prod₀ (fun i _ => Renyi.pos (N.state _).posSemidef (N.state _).posSemidef)
    (fun i _ => hb _ _ _ _)

open Lean in
run_cmd do
  for n in #[``word_pure, ``trace_product, ``overlap_word] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ
end

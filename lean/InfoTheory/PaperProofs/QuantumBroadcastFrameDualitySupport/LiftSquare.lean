import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.LiftMax
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.OrbitGram
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral.Lift
open Matrix Real Set Filter Measured
open scoped Classical Matrix MatrixOrder ComplexOrder Topology ComplexConjugate
variable {U D G : Type} [Fintype U] [Fintype D] [DecidableEq U] [DecidableEq D]

lemma tr_square {M : Op D} (hm : M.IsHermitian) : trPower 2 M = (M*M).trace.re := by
  let W := hm.eigenvectorUnitary
  let E : Op D := Matrix.diagonal (RCLike.ofReal ∘ hm.eigenvalues)
  have he : M = W.val * E * star W.val := by
    simpa only [Unitary.conjStarAlgAut_apply] using hm.spectral_theorem
  have hh : M*M = W.val * (E*E) * star W.val := by
    rw [he]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star W.val) W.val, W.property.1,Matrix.one_mul]
  rw [tr_eq hm,hh,trace_mul_cycle,W.property.1,Matrix.one_mul]
  simp [E,Matrix.diagonal_mul_diagonal,Matrix.trace,Matrix.diag,Real.rpow_two,pow_two]

lemma quadratic_eq {V : Matrix D U ℂ} (h : UnitColumns V)
    (r : U → ℝ) :
    trPower 2 (weighted V r) =
      Renyi.quadratic (fun u v => ((Vᴴ * V) u v * (Vᴴ * V) v u).re) r := by
  let W := Matrix.diagonal (fun i => (r i : ℂ))
  let A := Vᴴ * V
  have he : (weighted V r).IsHermitian := by rw [← state_eq V h]; exact Ensemble.hermitian _ _
  have ht : (weighted V r * weighted V r).trace = (W*A*(W*A)).trace := by
    unfold weighted
    change (V*W*Vᴴ*(V*W*Vᴴ)).trace = _
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm V]
    simp only [A,Matrix.mul_assoc]
  rw [tr_square he,ht]
  simp only [Renyi.quadratic,Matrix.trace,Matrix.diag,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [W,Matrix.diagonal_mul]
  change ((r i:ℂ)*A i j*((r j:ℂ)*A j i)).re = (r i*r j)*(A i j*A j i).re
  rw [show (r i:ℂ)*A i j*((r j:ℂ)*A j i) = ((r i*r j:ℝ):ℂ)*(A i j*A j i) by
    push_cast; ring]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

variable {n : ℕ}

lemma inv_square : (√2)⁻¹ * (√2)⁻¹ = (1:ℝ)/2 := by
  rw [← sq,inv_pow,Real.sq_sqrt (by norm_num),one_div]

lemma overlap_sq (u v a b : Bool) :
    Orbit.overlap u v a b * Orbit.overlap a b u v ≤ (if u=a then 1 else (1:ℝ)/2) := by
  cases u <;> cases v <;> cases a <;> cases b <;>
    norm_num [Orbit.overlap,Orbit.sgn,div_mul_div_comm,Real.mul_self_sqrt,inv_square]

lemma overlap_abs (u v a b : Bool) :
    0 ≤ Orbit.overlap u v a b * Orbit.overlap a b u v := by
  cases u <;> cases v <;> cases a <;> cases b <;>
    norm_num [Orbit.overlap,Orbit.sgn,div_mul_div_comm,Real.mul_self_sqrt,inv_square]

lemma gram_le (g : Orbit.Assignment (Fin n)) (u v : Orbit.Word (Fin n)) :
    Orbit.gram g u v * Orbit.gram g v u ≤ kernel (1/2) u v := by
  rw [Orbit.gram,Orbit.gram,← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => overlap_abs _ _ _ _) (fun i _ => by
    have hv := overlap_sq (u i) (g u i) (v i) (g v i)
    by_cases hv' : u i = v i <;> simp only [hv',if_true,if_false] at hv ⊢ <;> exact hv)

lemma gram_local (u v : Orbit.Word (Fin n)) :
    let g : Orbit.Assignment (Fin n) := fun _ _ => false
    Orbit.gram g u v * Orbit.gram g v u = kernel (1/2) u v := by
  dsimp only
  rw [Orbit.gram,Orbit.gram,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases u i <;> cases v i <;> norm_num [Orbit.overlap,Orbit.sgn,div_mul_div_comm,Real.mul_self_sqrt,inv_square]

theorem square (V : Orbit.Assignment (Fin n) → Matrix D (Orbit.Word (Fin n)) ℂ)
    (hv : ∀ g i j, ((V g)ᴴ * V g) i j = (Orbit.gram g i j : ℂ)) :
    gamma V 2 = (n:ℝ) * log (3/2) / log 2 := by
  have h (g) : UnitColumns (V g) := fun i => by simp [hv,Orbit.gram,Orbit.overlap]
  have eq (g) (r) : trPower 2 (weighted (V g) r) =
      Renyi.quadratic (fun u v => Orbit.gram g u v * Orbit.gram g v u) r := by
    rw [quadratic_eq (h g)]
    simp [hv]
  have hm : IsGreatest (traces V 2) ((3/2)^n) := by
    constructor
    · obtain ⟨r,hr,hs,he⟩ := Renyi.local_attains n
      refine ⟨fun _ _ => false,r,⟨hr,by simpa [Real.rpow_two] using hs⟩,?_⟩
      rw [eq,show (fun u v => Orbit.gram (fun _ _ => false) u v *
        Orbit.gram (fun _ _ => false) v u) = kernel (1/2) (T:=Bool) (n:=n) from
          funext fun u => funext fun v => gram_local u v]
      exact he
    rintro _ ⟨g,r,hr,rfl⟩
    rw [eq]
    exact Renyi.bb84 _ (gram_le g) r hr.1 (by simpa [Real.rpow_two] using hr.2)
  rw [gamma_eq h (by norm_num : (1:ℝ)<2) hm,transform,Real.log_pow]
  ring

open Lean in
run_cmd do
  for n in #[``tr_square, ``quadratic_eq, ``inv_square, ``overlap_sq, ``overlap_abs, ``gram_le, ``gram_local, ``square] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral.Lift
end

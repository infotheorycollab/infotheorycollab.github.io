module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Readout

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {n : ℕ} {p : ℝ}

def dickeMeasurement (n : ℕ) : Option (Fin (n+1)) → Op (Bits n)
  | none => 1 - ∑ k : Fin (n+1), ket (xMode n k)
  | some k => ket (xMode n k)

theorem projection_trim {J : Type} [Fintype J] {A : Op J} {a v : J → ℂ} {c : ℝ}
    (hA : A.IsHermitian) (he : A * A = A) (ha : A *ᵥ a = (c:ℂ) • v)
    (hv : star v ⬝ᵥ v = 1) (hc : 0 < c) : trim A a = ket v := by
  have hh : quad A a = (c:ℂ)*(c:ℂ) := by
    calc
      _ = star (A *ᵥ a) ⬝ᵥ A *ᵥ a := by
        rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,hA.eq,he]; rfl
      _ = _ := by rw [ha,star_smul,smul_dotProduct,dotProduct_smul,hv]; simp
  have ht : ket ((c:ℂ) • v) = ((c:ℂ)*(c:ℂ)) • ket v := by
    rw [ket,ket,star_smul,smul_vecMulVec,vecMulVec_smul,smul_smul]
    simp
  rw [trim,ha,ht,hh,inv_smul_smul₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') (Complex.ofReal_ne_zero.mpr hc.ne'))]

theorem dicke_eq (n : ℕ) : dickeMeasurement n = resolved (xProjector n) (copies n north) := by
  have ht (k : Fin (n+1)) : trim (xProjector n k) (copies n north) = ket (xMode n k) := by
    refine projection_trim ((xData.lift n).component_povm popIndex k).1.isHermitian ?_
      (projected_mode k) (mode_transform_size k) ?_
    · rw [xProjector,Spectral.component,Spectral.functional_mul]
      congr 1
      funext i; split <;> simp
    · have hh := Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
      positivity
  funext i; cases i <;> simp [dickeMeasurement,resolved,remainder,ht]

theorem basis_components {J X : Type} [Fintype J] [DecidableEq J] [DecidableEq X]
    {A B : Op J} (D : Spectral A) (E : Spectral B) (h : D.U = E.U)
    (n : ℕ) (b : (Fin n → J) → X) :
    (D.lift n).component b = (E.lift n).component b := by
  funext i
  unfold Spectral.component Spectral.functional
  have he : (D.lift n).U = (E.lift n).U := congrArg (tensor n) h
  rw [he]

theorem plus_components (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) (n : ℕ) :
    ((plusBasis hp).lift n).component popIndex = xProjector n :=
  basis_components (plusBasis hp) xData rfl n popIndex

theorem projective_rate (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) (hn : 0 < n) :
    dickeMeasurement n ∈ fullPOVM (Option (Fin (n+1))) (Bits n) ∧
    blockCoeff (equator p) n (symmetricTilt 0) (dickeMeasurement n) ≤
      exp (-n*(binaryD p - log (n+1:ℝ)/n)) := by
  have hp' := hp.1
  have hq : 0 < 1-p := by linarith [hp.2]
  have hf : ∀ j, 0 ≤ pairValues (1-p) p j := by
    intro j; fin_cases j <;> simp [pairValues,hp'.le,hq.le]
  have hk j : (plusBasis hp).s j * pairValues (1-p) p j = p*(1-p) := by
    fin_cases j <;> simp [plusBasis,pairValues,mul_comm]
  have he {i j : Bits n} (h : popIndex i = popIndex j) : bins i 0 = bins j 0 := by
    apply Fin.ext
    rw [pop_flip,pop_flip,show pop i = pop j from congrArg Fin.val h]
  obtain ⟨hM,hh⟩ := dicke_measurement_bound (plusBasis hp) north hf (plus_reverse hp)
    (mul_pos hp' hq) hk (popIndex (n := n))
    (fun _ _ h => equal_qubit _ (he h)) (fun _ _ h => equal_qubit _ (he h))
  rw [plus_components hp n] at hM hh
  rw [dicke_eq]
  refine ⟨hM,hh.trans_eq ?_⟩
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one,rpow_def_of_pos (pow_pos (mul_pos hp' hq) n),
    log_pow,binaryD,show -(n:ℝ)*(-(1/2)*log (p*(1-p)) - log (n+1:ℝ)/n) =
      log (n+1:ℝ) + (n*log (p*(1-p)))*((1:ℝ)/2) by field_simp; ring,
    exp_add,exp_log (by positivity)]

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end

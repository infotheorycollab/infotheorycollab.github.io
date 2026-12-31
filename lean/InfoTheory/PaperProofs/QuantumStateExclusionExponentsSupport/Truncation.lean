module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Vacuum

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology Polynomial
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {n k m : ℕ}

variable {M : ℕ}
def excitation (i : Fin (M+1)) := 2*(3*i.val+1)+1
def energySum (M n : ℕ) := ∑ i : Fin (M+1), coupling n (excitation i)^2
def witnessOdd (M n : ℕ) : Bits n → ℂ :=
  mixVec (fun i : Fin (M+1) => coupling n (excitation i)) (fun i => mode n (excitation i))

theorem excitation_odd (i : Fin (M+1)) : Odd (excitation i) := ⟨_,rfl⟩
theorem excitation_sector (i : Fin (M+1)) : 3 ∣ excitation i := ⟨2*i.val+1,by unfold excitation; omega⟩

theorem witness_orthogonal (M n : ℕ) :
    pairing (mode n 0) (witnessOdd M n) = 0 := by
  rw [witnessOdd,mixPair]
  exact sum_eq_zero fun i _ => by
    rw [pairing,mode_orthogonal (by unfold excitation; omega),Complex.zero_re,mul_zero]

theorem witness_norm (hn : 6*M+3 ≤ n) : sizeSq (witnessOdd M n) = energySum M n := by
  have he (i : Fin (M+1)) : pairing (mode n (excitation i)) (witnessOdd M n) = coupling n (excitation i) := by
    rw [witnessOdd,mixPair,sum_eq_single i]
    · have h := mode_size (show excitation i ≤ n by unfold excitation; omega)
      simp only [sizeSq,Q,quad,one_mulVec] at h
      rw [pairing,h,mul_one]
    · intro j _ hji
      have hij : excitation i ≠ excitation j := by unfold excitation; omega
      rw [pairing,mode_orthogonal hij,Complex.zero_re,mul_zero]
    · simp
  rw [sizeSq,Q,quad,one_mulVec,← pairing]
  conv_lhs => rhs; rw [witnessOdd]
  rw [mixPair]
  exact sum_congr rfl fun i _ => by rw [pairing_comm,he,sq]

theorem witness_value (M n : ℕ) :
    pairing (mode n 0) (strictCut n *ᵥ witnessOdd M n) = energySum M n := by
  have h : strictCut n *ᵥ witnessOdd M n = mixVec
      (fun i : Fin (M+1) => coupling n (excitation i))
      (fun i => strictCut n *ᵥ mode n (excitation i)) := by
    simp [witnessOdd,mixVec,mulVec_sum,mulVec_smul]
  rw [h,mixPair]
  exact sum_congr rfl fun i _ => by rw [← coupling,sq]

theorem witness_half (M n : ℕ) :
    Q (strictCut n) (witnessOdd M n) = sizeSq (witnessOdd M n)/2 := by
  have hh i : ((xData.lift n).Uᴴ *ᵥ witnessOdd M n) i =
      ∑ j : Fin (M+1), (coupling n (excitation j):ℂ)*(amp n (excitation j) i:ℂ) := by
    simp only [witnessOdd,mixVec,mulVec_sum,mulVec_smul,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,mode_transform]
  apply odd_half
  · intro i
    rw [hh,hh,← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [inverse_amp,(excitation_odd j).neg_one_pow]; simp
  · intro i hi
    rw [hh]
    exact sum_eq_zero fun j _ => by rw [odd_amp_zero (excitation_odd j) hi]; simp

theorem trial_lower (hn : 6*M+3 ≤ n) (hs : 0 < energySum M n) :
    Q (strictCut n) (mode n 0)/2 + 1/4 + √(energySum M n) ≤ midpointMax n := by
  let t := -(√(energySum M n))⁻¹
  let v := mode n 0 - (t:ℂ) • witnessOdd M n
  have h₁ : t^2 * energySum M n = 1 := by
    unfold t
    rw [neg_sq,inv_pow,sq_sqrt hs.le,inv_mul_cancel₀ hs.ne']
  have h₂ : -(t * energySum M n) = √(energySum M n) := by
    unfold t
    field_simp
    rw [sq_sqrt hs.le]
  have hv : sizeSq v = 2 := by
    rw [sizeSq,show v = _ from rfl,square_expand isHermitian_one,one_mulVec,
      witness_orthogonal,← sizeSq,← sizeSq,mode_size (Nat.zero_le n),witness_norm hn,h₁]
    ring
  have hi : invariant v := by
    intro a
    simp only [v,witnessOdd,mixVec,mulVec_sub,mulVec_smul,mulVec_sum,
      mode_invariant (dvd_zero 3) a,fun j : Fin (M+1) => mode_invariant (n := n) (excitation_sector j) a]
  have hsym : symmetric v := by
    intro σ i
    simp only [v,witnessOdd,mixVec,Pi.sub_apply,Pi.smul_apply,Finset.sum_apply,
      mode_symmetric n _ σ i]
  refine le_trans ?_ (score_witness (strict_props n).2 hsym hi (by rw [hv]; norm_num))
  rw [hv,show v = _ from rfl,square_expand (strict_props n).1.isHermitian,
    witness_half,witness_norm hn,witness_value]
  linarith

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end

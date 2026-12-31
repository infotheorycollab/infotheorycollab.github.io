module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Kraw

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology Polynomial
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {n k m : ℕ}

def mode (n k : ℕ) (i : Bits n) : ℂ := if pop i = k then (√(n.choose k:ℝ):ℂ)⁻¹ else 0
def amp (n k : ℕ) (i : Bits n) := (√2/2)^n * (kraw n (pop i)).coeff k / √(n.choose k:ℝ)
def strictCut (n : ℕ) := (xData.lift n).functional (fun i => if 2*pop i < n then 1 else 0)
def midpointMax (n : ℕ) := sectorMax n (strictCut n)

theorem mode_size (hk : k ≤ n) : sizeSq (mode n k) = 1 := by
  apply size_unit
  rw [weights_sum]
  have h : ∑ i, weights (mode n k) i =
      ∑ i ∈ univ.filter (fun i : Bits n => pop i = k), (n.choose k:ℝ)⁻¹ := by
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    unfold weights mode
    split <;> simp [inv_pow,sq_sqrt (Nat.cast_nonneg _)]
  rw [h,sum_const,pop_size,nsmul_eq_mul,mul_inv_cancel₀ (by exact_mod_cast (Nat.choose_pos hk).ne'),
    Complex.ofReal_one]

theorem mode_orthogonal {l : ℕ} (h : k ≠ l) : star (mode n k) ⬝ᵥ mode n l = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases he : pop i = k
  · simp [mode,he,h]
  · simp [mode,he]

theorem mode_symmetric (n k : ℕ) : symmetric (mode n k) := by
  intro σ i
  have h : pop (shuffle σ i) = pop i := by
    change #{a | i (σ a) = 1} = #{a | i a = 1}
    simpa only [pop,bins,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using
      (Equiv.sum_comp σ (fun l => if i l = 1 then (1:ℕ) else 0))
  simp [mode,h]

theorem mode_invariant (hk : 3 ∣ k) : invariant (mode n k) := by
  intro a
  have hh : root3 a ^ k = 1 := by
    obtain ⟨m,rfl⟩ := hk
    rw [pow_mul,pow_succ,pow_two,root_mul,root_mul,
      show a+a+a = 0 by fin_cases a <;> decide]
    exact one_pow _
  have he : tensor n (phaseGate a) = diagonal (fun i : Bits n => root3 a ^ pop i) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp only [tensor,of_apply,phaseGate,diagonal_apply_eq]
      rw [bits_product ![1,root3 a] i]
      simp
    obtain ⟨l,hl⟩ := Function.ne_iff.mp h
    rw [diagonal_apply_ne _ h,tensor,of_apply]
    exact prod_eq_zero (mem_univ l) (by simp [phaseGate,hl])
  rw [he]
  funext i
  rw [mulVec_diagonal]
  by_cases h : pop i = k <;> simp [mode,h,hh]

theorem walsh_entry (i j : Bits n) :
    ((xData.lift n).U)ᴴ i j = ((√2/2)^n * walsh i j:ℝ) := by
  have he (a b : Fin 2) : star (xData.U b a) = ((√2/2 * walshOne a b:ℝ):ℂ) := by
    fin_cases a <;> fin_cases b <;>
      simp [xData,polarData,frame,show π/2/2 = π/4 by ring,Real.sin_pi_div_four,
        Real.cos_pi_div_four,walshOne]
  simp only [Spectral.lift,conjTranspose_apply,tensor,of_apply,star_prod,he,
    ← Complex.ofReal_prod,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,walsh]

theorem mode_transform (n k : ℕ) (i : Bits n) :
    ((xData.lift n).Uᴴ *ᵥ mode n k) i = (amp n k i:ℂ) := by
  rw [amp,kraw_coeff,mul_sum,Finset.sum_div,sum_filter]
  simp only [Complex.ofReal_sum,mulVec,dotProduct,walsh_entry]
  exact sum_congr rfl fun j _ => by unfold mode; split <;> simp [div_eq_mul_inv]

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end

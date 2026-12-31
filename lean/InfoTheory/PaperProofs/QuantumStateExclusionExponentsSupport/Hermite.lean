module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Halfspace

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology Polynomial
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {n k m : ℕ}

def inverseBits (n : ℕ) : Equiv.Perm (Bits n) :=
  Equiv.arrowCongr (Equiv.refl _) (Equiv.swap 0 1)

theorem inverse_pop (i : Bits n) : pop (inverseBits n i) = n-pop i := by
  rw [← pop_flip]
  have he : (fun l => inverseBits n i l = 1) = (fun l => i l = 0) := by
    funext l
    apply propext
    change Equiv.swap 0 1 (i l) = 1 ↔ i l = 0
    generalize i l = a
    fin_cases a <;> simp
  simp only [pop,bins,he]

theorem inverse_walsh (i j : Bits n) :
    walsh (inverseBits n i) j = (-1:ℝ)^pop j * walsh i j := by
  let f (a : Fin 2) : ℝ := if a = 0 then 1 else -1
  have he : ∏ l, f (j l) = (-1:ℝ)^pop j := by rw [bits_product]; simp [f]
  rw [← he,walsh,walsh,← prod_mul_distrib]
  refine prod_congr rfl fun l _ => ?_
  change walshOne (Equiv.swap 0 1 (i l)) (j l) = _
  generalize i l = a; generalize j l = b
  fin_cases a <;> fin_cases b <;> norm_num [f,walshOne]

theorem inverse_amp (i : Bits n) (k : ℕ) : amp n k (inverseBits n i) = (-1:ℝ)^k * amp n k i := by
  have he : (kraw n (pop (inverseBits n i))).coeff k = (-1:ℝ)^k * (kraw n (pop i)).coeff k := by
    rw [kraw_coeff,kraw_coeff,mul_sum]
    exact sum_congr rfl fun j hj => by rw [inverse_walsh,(mem_filter.mp hj).2]
  rw [amp,amp,he]
  ring

theorem odd_amp_zero (hk : Odd k) {i : Bits n} (hi : 2*pop i = n) : amp n k i = 0 := by
  have he := inverse_amp i k
  rw [hk.neg_one_pow,amp,inverse_pop,show n-pop i = pop i by omega,← amp] at he
  linarith

theorem odd_half (v : Bits n → ℂ)
    (he : ∀ i, ((xData.lift n).Uᴴ *ᵥ v) (inverseBits n i) = -((xData.lift n).Uᴴ *ᵥ v) i)
    (hz : ∀ i, 2*pop i = n → ((xData.lift n).Uᴴ *ᵥ v) i = 0) :
    Q (strictCut n) v = sizeSq v/2 := by
  let f := fun i : Bits n => if 2*pop i < n then (1:ℝ) else 0
  let p := weights ((xData.lift n).Uᴴ *ᵥ v)
  have hh : average p f + average p f = average p (fun _ => 1) := by
    unfold average
    conv_lhs => rhs; rw [← Equiv.sum_comp (inverseBits n) (fun i => p i * f i)]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [p,f,inverse_pop,weights,he,norm_neg]
    rcases lt_trichotomy (2*pop i) n with h|h|h
    · rw [ite_eq_left h,ite_eq_right (by omega)]; ring
    · simp [hz i h]
    · have hle := pop_le i; rw [ite_eq_right h.not_gt,ite_eq_left (by omega)]; ring
  rw [← Spectral.scale_eval] at hh
  rw [strictCut,Spectral.functional_eval]
  unfold p f at hh
  linarith

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end

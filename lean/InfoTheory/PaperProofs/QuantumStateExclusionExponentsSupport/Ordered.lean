module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.EquatorPower

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J K X : Type} {A Z : Op J} {B W : Op K}

variable {p : ℝ} {E : Op (Fin 2)}

variable [Fintype X] {M : X → Op (Fin 2)} {s : Option Bool → ℝ}

theorem ordered_overlap (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) (hs : law s)
    (i j : Bool) (hij : i ≠ j) (h : s (some i) ≤ s (some j)) (hM : M ∈ fullPOVM X (Fin 2)) :
    starQ p / 2 * exp (binaryEntropy (thetaQ p)) ≤
      ∑ x, overlapCoeff s (fun k => obs (equator p k) (M x)) := by
  let t := s (some j)-s (some i)
  have he : s none+s (some i)+s (some j) = 1 := by
    have hh := hs.2
    rw [Fintype.sum_option,Fintype.sum_bool] at hh
    cases i <;> cases j <;> first | contradiction | linarith
  have ht : t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr h,by unfold t; linarith [hs.1 none,hs.1 (some i)]⟩
  have hl : (p^t+(1-p)^t)/2 ≤ powerMean (fun x => Q (M x) north)
      (fun x => ratio (Q (M x) north) (obs (noiseLaw p 0 j) (M x))) t := by
    cases j
    · exact equator_power hp (π/2-0) (by simp) hM ht
    · exact equator_power hp (-(π/2)) (by simp) hM ht
  obtain ⟨h₁,h₂⟩ := starQ_bounds hp
  have hq := hp.1.trans h₁
  apply (starQ_tangent hp t).trans
  apply (mul_le_mul_of_nonneg_left hl (rpow_nonneg hq.le _)).trans
  rw [powerMean,Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  rcases (Q_nonneg (hM.1 x) north).eq_or_lt with hx|hx
  · rw [← hx,zero_mul,mul_zero]
    exact overlap_nonneg _ _
  have hk k := likelihood_positive north_unit (noise_pos hp 0 k) (hM.1 x) hx
  have hv : obs (equator p none) (M x) = Q (M x) north := by
    change obs (ket north) (M x) = _
    rw [obs,trace_ket]; rfl
  have hw k : obs (equator p (some k)) (M x) = obs (noiseLaw p 0 k) (M x) := by
    cases k <;> rfl
  have hu : ∀ k, 0 < obs (equator p k) (M x) := by
    rintro (_|k)
    · rwa [hv]
    · rw [hw]; exact hk k
  rw [overlapCoeff,ite_eq_left hu,average,Fintype.sum_option,Fintype.sum_bool]
  simp only [Function.comp_apply,hv,hw]
  have hg : starQ p ^ 2 * Q (M x) north ^ 2 ≤
      obs (noiseLaw p 0 i) (M x) * obs (noiseLaw p 0 j) (M x) := by
    cases i <;> cases j <;> first | contradiction | exact equator_floor (hM.1 x) hp |
      rw [mul_comm (obs _ _)]; exact equator_floor (hM.1 x) hp
  apply (overlap_split (hs.1 none) (hs.1 (some i)) h he
    (show starQ p ∈ Set.Ioc (0:ℝ) 1 from ⟨hq,by linarith⟩) hx (hk i) (hk j) hg).trans
  apply le_of_eq
  congr 1
  cases i <;> cases j <;> first | contradiction | ring1

theorem single_overlap (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) (hs : law s)
    (hM : M ∈ fullPOVM X (Fin 2)) :
    starQ p / 2 * exp (binaryEntropy (thetaQ p)) ≤
      ∑ x, overlapCoeff s (fun k => obs (equator p k) (M x)) := by
  rcases le_total (s (some true)) (s (some false)) with h|h
  · exact ordered_overlap hp hs true false (by decide) h hM
  · exact ordered_overlap hp hs false true (by decide) h hM

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end

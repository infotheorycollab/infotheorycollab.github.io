module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Phase

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
variable {η θ : ℝ}

theorem meridian_ground (c x z : ℝ) :
    (Q (meridian c x z) north : ℂ) • (1:Op (Fin 2)) ≤ meridian c x z ↔ x = 0 ∧ z ≤ 0 := by
  rw [Q,meridian_quad,Complex.ofReal_re,Matrix.le_iff]
  have he : meridian c x z - ((c+z:ℝ):ℂ) • (1:Op (Fin 2)) =
      !![(0:ℂ),(x:ℂ);(x:ℂ),((-2*z:ℝ):ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [meridian]; ring
  rw [he]
  constructor
  · intro h
    have hh := h.dotProduct_mulVec_zero_iff (x := north) |>.mp (by
      simp [north,mulVec,dotProduct,Fin.sum_univ_two])
    have hk := congrFun hh 1
    have hp := Complex.zero_le_real.mp (show 0 ≤ ((-2*z:ℝ):ℂ) from h.diag_nonneg (i := 1))
    exact ⟨by simpa [north,mulVec,dotProduct,Fin.sum_univ_two] using hk,by linarith⟩
  · rintro ⟨rfl,h⟩
    rw [show !![(0:ℂ),((0:ℝ):ℂ);((0:ℝ):ℂ),((-2*z:ℝ):ℂ)] = diagR (pairValues 0 (-2*z))
        by ext i j; fin_cases i <;> fin_cases j <;> simp [diagR,pairValues]]
    apply diag_positive
    intro j; fin_cases j <;> simp [pairValues]; linarith

theorem mix_meridian (s c x z : Bool → ℝ) :
    mixOp s (fun i => meridian (c i) (x i) (z i)) =
      meridian (average s c) (average s x) (average s z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mixOp,average,meridian] <;> ring

theorem angles (hθ : θ ∈ Set.Ioo (0:ℝ) π) {φ : ℝ} (hφ : φ ∈ Set.Ioo (0:ℝ) π) :
    0 ≤ sin (θ+φ) ↔ θ+φ ≤ π := by
  constructor
  · intro h
    by_contra! hh
    have hp := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hh)
      (show θ+φ-π < π by linarith [hθ.2,hφ.2])
    rw [← sub_add_cancel (θ+φ) π,sin_add_pi] at h
    linarith
  exact sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1,hφ.1])

theorem planar_scalar {φ u v : ℝ} (hθ : θ ∈ Set.Ioo (0:ℝ) π) (hφ : φ ∈ Set.Ioo (0:ℝ) π)
    (hu : 0 < u) (hv : 0 < v) :
    (∃ s : Bool → ℝ, law s ∧
      s true*(-u*sin θ) + s false*(v*sin φ) = 0 ∧
      s true*(-u*cos θ) + s false*(-v*cos φ) ≤ 0) ↔ θ+φ ≤ π := by
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have ht := sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  rw [← angles hθ hφ,sin_add]
  let a := u * sin θ
  let b := v * sin φ
  have ha : 0 < a := mul_pos hu hs
  have hb : 0 < b := mul_pos hv ht
  have hc : 0 < a+b := by positivity
  have he (s : Bool → ℝ) (hs : law s) (h : s true*(-u*sin θ) + s false*(v*sin φ) = 0) :
      s true*(a+b) = b ∧ s false*(a+b) = a := by
    have hk := hs.2
    rw [Fintype.sum_bool] at hk
    unfold a b
    constructor <;> nlinarith only [h,congrArg (fun x => x*(u*sin θ)) hk,
      congrArg (fun x => x*(v*sin φ)) hk]
  constructor
  · rintro ⟨s,h,h₀,h₁⟩
    obtain ⟨h₂,h₃⟩ := he s h h₀
    apply nonneg_of_mul_nonneg_left _ (mul_pos hu hv)
    have hh := mul_nonpos_of_nonpos_of_nonneg h₁ hc.le
    unfold a b at h₂ h₃ hh
    linarith only [hh,congrArg (fun x => x*(u*cos θ)) h₂,congrArg (fun x => x*(v*cos φ)) h₃]
  intro h
  let s (i : Bool) : ℝ := if i then b/(a+b) else a/(a+b)
  refine ⟨s,⟨?_,?_⟩,?_,?_⟩
  · intro i; unfold s; split <;> positivity
  · rw [Fintype.sum_bool]
    change b/(a+b) + a/(a+b) = 1
    rw [← add_div,add_comm b,div_self hc.ne']
  · change b/(a+b)*_ + a/(a+b)*_ = 0
    field_simp
    unfold a b; ring
  · change b/(a+b)*_ + a/(a+b)*_ ≤ 0
    field_simp
    unfold a b
    linarith only [mul_nonneg (mul_pos hu hv).le h]

def planarData {ξ : ℝ} (hη : η ∈ Set.Ioo (0:ℝ) 1) (hξ : ξ ∈ Set.Ioo (0:ℝ) 1)
    (θ φ : ℝ) : ∀ i, Spectral (pair (polar η θ) (polar ξ (-φ)) i)
  | true => polarData hη θ
  | false => polarData hξ (-φ)

theorem planar_duality {ξ φ : ℝ} (hη : η ∈ Set.Ioo (0:ℝ) 1) (hξ : ξ ∈ Set.Ioo (0:ℝ) 1)
    (hθ : θ ∈ Set.Ioo (0:ℝ) π) (hφ : φ ∈ Set.Ioo (0:ℝ) π) :
    (∃ s, law s ∧ ground (planarData hη hξ θ φ) north s) ↔ θ+φ ≤ π := by
  let H i := (planarData hη hξ θ φ i).hamiltonian
  let c (i : Bool) := if i then baseline η else baseline ξ
  let x (i : Bool) := if i then -artanh η*sin θ else artanh ξ*sin φ
  let z (i : Bool) := if i then -artanh η*cos θ else -artanh ξ*cos φ
  have he : H = fun i => meridian (c i) (x i) (z i) := by
    funext i; cases i
    · change (polarData hξ (-φ)).hamiltonian = _
      rw [polar_log]
      simp [c,x,z]
    · exact polar_log hη θ
  rw [← planar_scalar hθ hφ (artanh_pos hη) (artanh_pos hξ)]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  change ((∑ i, s i * Q (H i) north : ℝ) : ℂ) • (1:Op (Fin 2)) ≤ mixOp s H ↔ _
  rw [← mixQ,he,mix_meridian,meridian_ground]
  simp only [average,Fintype.sum_bool,x,z,ite_true,ite_false,Bool.false_eq_true]

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end

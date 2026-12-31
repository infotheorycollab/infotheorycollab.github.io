module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Slope
public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Dual

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J K X : Type} {A Z : Op J} {B W : Op K}

variable [Fintype J] [DecidableEq J] [Fintype X] {a : J → ℂ} {M : X → Op J} {μ : ℝ}

def obs (A E : Op J) := (E*A).trace.re

theorem obs_nonneg (hA : A.PosSemidef) {E : Op J} (hE : E.PosSemidef) :
    0 ≤ obs A E := trace_pos hE hA

omit [DecidableEq J] in
theorem obs_sum (A : Op J) (M : X → Op J) : obs A (∑ x, M x) = ∑ x, obs A (M x) := by
  simp only [obs,Finset.sum_mul,trace_sum,Complex.re_sum]

theorem obs_scale (A E : Op J) (c : ℝ) : obs A ((c:ℂ) • E) = c * obs A E := by
  simp [obs,trace_smul]

theorem obs_law (hM : M ∈ fullPOVM X J) (hA : A.PosSemidef) (ht : A.trace = 1) :
    law (obs A ∘ M) := by
  refine ⟨fun x => obs_nonneg hA (hM.1 x),?_⟩
  simp only [Function.comp_apply]
  rw [← obs_sum,hM.2,obs,one_mul,ht,Complex.one_re]

theorem measured_pure_law (hM : M ∈ fullPOVM X J) (ha : star a ⬝ᵥ a = 1) :
    law (fun x => Q (M x) a) :=
  ⟨fun x => Q_nonneg (hM.1 x) _,by rw [← Q_sum,hM.2]; exact size_unit ha⟩

theorem anchor_le (ha : star a ⬝ᵥ a = 1) : ket a ≤ 1 := Matrix.le_iff.mpr (perp_positive ha)

theorem obs_anchor (ha : star a ⬝ᵥ a = 1) (hA : A.PosSemidef) : Q A a ≤ A.trace.re := by
  have hh := tr_mono hA (anchor_le ha)
  rwa [trace_mul_comm,trace_ket,one_mul] at hh

theorem spectral_floor [Nonempty J] (hA : A.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ (μ:ℂ) • (1:Op J) ≤ A := by
  let D := spectral hA.posSemidef
  obtain ⟨j,_,hj⟩ := exists_min_image univ D.s univ_nonempty
  refine ⟨D.s j,hA.eigenvalues_pos j,?_⟩
  rw [← D.functional_const]
  exact (D.functional_mono (g := D.s) (fun k => hj k (mem_univ k))).trans_eq D.eq.symm

omit [DecidableEq J] in
theorem anchor_nonempty (ha : star a ⬝ᵥ a = 1) : Nonempty J := by
  by_contra! he
  simp [dotProduct] at ha

theorem likelihood_floor (ha : star a ⬝ᵥ a = 1) (hμ : 0 ≤ μ)
    (h : (μ:ℂ) • (1:Op J) ≤ A) {E : Op J} (hE : E.PosSemidef) :
    μ * Q E a ≤ obs A E := by
  have hh := tr_mono hE h
  rw [Matrix.smul_mul,one_mul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul,trace_mul_comm] at hh
  exact (mul_le_mul_of_nonneg_left (obs_anchor ha hE) hμ).trans hh

def adjusted (A : Op J) (a : J → ℂ) (μ : ℝ) := A + (μ:ℂ) • perp a

theorem adj_ge (ha : star a ⬝ᵥ a = 1) (hμ : 0 ≤ μ) (A : Op J) :
    A ≤ adjusted A a μ :=
  le_add_of_nonneg_right ((perp_positive ha).smul (Complex.zero_le_real.mpr hμ)).nonneg

theorem adj_pd (ha : star a ⬝ᵥ a = 1) (hμ : 0 ≤ μ) (hA : A.PosDef) :
    (adjusted A a μ).PosDef :=
  hA.add_posSemidef ((perp_positive ha).smul (Complex.zero_le_real.mpr hμ))

theorem hermitian_cost {H : Op J} (hH : H.IsHermitian) (ha : star a ⬝ᵥ a = 1)
    (hA : A.PosSemidef) : Q A (H *ᵥ a) ≤ obs A (H*H) := by
  have ht := obs_anchor ha (sandwich_pos hH hA)
  rw [Q,sandwich,trace_mul_cycle] at ht
  have he := quad_pullback H A a
  rw [hH.eq] at he
  rwa [he] at ht

theorem transverse_cost {H : Op J} (hH : H.IsHermitian) (ha : star a ⬝ᵥ a = 1) :
    sizeSq (H *ᵥ a) + Q (perp a) (H *ᵥ a) ≤ (H*H).trace.re := by
  have ht := hermitian_cost hH ha (perp_positive ha)
  rw [obs,perp,Matrix.mul_sub,mul_one,trace_sub,trace_ket,Complex.sub_re] at ht
  have he : sizeSq (H *ᵥ a) = Q (H*H) a := by
    rw [sizeSq,Q,Q,quad,one_mulVec,star_mulVec,hH.eq,← dotProduct_mulVec,mulVec_mulVec]
    rfl
  rw [he,add_comm]
  exact (le_sub_iff_add_le.mp ht)

theorem adjusted_cost {H : Op J} (hH : H.IsHermitian) (ha : star a ⬝ᵥ a = 1)
    (hμ : 0 ≤ μ) (h : (μ:ℂ) • (1:Op J) ≤ A) :
    Q (adjusted A a μ) (H *ᵥ a) ≤ obs A (H*H) := by
  have ht := hermitian_cost hH ha (Matrix.le_iff.mp h)
  rw [Q_sub,Q_scale,obs,Matrix.mul_sub,Matrix.mul_smul,mul_one,trace_sub,trace_smul,
    smul_eq_mul,Complex.sub_re,Complex.re_ofReal_mul] at ht
  have hv := mul_le_mul_of_nonneg_left (transverse_cost hH ha) hμ
  rw [adjusted,Q_add,Q_scale,obs]
  unfold sizeSq at hv
  linarith

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end

module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Observed

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J K X : Type} {A Z : Op J} {B W : Op K}

variable [Fintype J] [DecidableEq J] [Fintype X] {a : J → ℂ} {M : X → Op J} {μ : ℝ}
variable {t : ℝ}

theorem variance_order (hM : M ∈ fullPOVM X J) (r : X → ℝ) :
    let H := mixOp r M
    H * H ≤ mixOp (fun x => r x ^ 2) M := by
  let H := mixOp r M
  have hH : H.IsHermitian := by
    change Hᴴ = H
    simp [H,mixOp,conjTranspose_sum,fun x => (hM.1 x).isHermitian.eq]
  let C (x : X) := (r x : ℂ) • (1:Op J) - H
  have hc (x : X) : (C x).IsHermitian := by
    change (C x)ᴴ = C x
    simp [C,hH.eq]
  have he x : sandwich (C x) (M x) = ((r x^2:ℝ):ℂ) • M x -
      ((r x:ℂ) • M x) * H - H * ((r x:ℂ) • M x) + H * M x * H := by
    simp only [sandwich,C,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      mul_one,one_mul,smul_sub,smul_smul,Complex.ofReal_mul,sq]
    abel
  have hh : ∑ x, sandwich (C x) (M x) = mixOp (fun x => r x ^ 2) M - H * H := by
    simp only [he,sum_add_distrib,sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,hM.2,mul_one]
    change mixOp (fun x => r x ^ 2) M - H * H - H * H + H * H = _
    abel
  change H * H ≤ _
  rw [Matrix.le_iff,← hh]
  exact (sum_nonneg fun x _ => (sandwich_pos (hc x) (hM.1 x)).nonneg).posSemidef

def shifted (A : Op J) (t : ℝ) := A + (t:ℂ) • (1:Op J)

omit [Fintype J] in
theorem shifted_pd (hA : A.PosDef) (ht : 0 ≤ t) : (shifted A t).PosDef :=
  hA.add_posSemidef (PosSemidef.one.smul (Complex.zero_le_real.mpr ht))

theorem quadratic_observed (hM : M ∈ fullPOVM X J) (ha : star a ⬝ᵥ a = 1)
    (hA : A.PosDef) (hμ : 0 ≤ μ) (h : (μ:ℂ) • (1:Op J) ≤ A)
    (ht : 0 ≤ t) (r : X → ℝ) :
    ∑ x, (2 * r x * Q (M x) a - r x^2 * (obs A (M x) + t*Q (M x) a)) ≤
      Q (shifted (adjusted A a μ) t)⁻¹ a := by
  let H := mixOp r M
  let K := mixOp (fun x => r x^2) M
  have hH : H.IsHermitian := by
    change Hᴴ = H
    simp [H,mixOp,conjTranspose_sum,fun x => (hM.1 x).isHermitian.eq]
  have hv : H*H ≤ K := variance_order hM r
  have hh : Q (adjusted A a μ) (H *ᵥ a) ≤ ∑ x, r x^2 * obs A (M x) := by
    have he : obs A K = ∑ x, r x^2 * obs A (M x) := by
      rw [show K = mixOp (fun x => r x^2) M from rfl,mixOp,obs_sum]
      simp_rw [obs_scale]
    exact ((adjusted_cost hH ha hμ h).trans (tr_mono hA.posSemidef hv)).trans_eq he
  have hk : Q 1 (H *ᵥ a) ≤ ∑ x, r x^2 * Q (M x) a := by
    have he : Q 1 (H *ᵥ a) = Q (H*H) a := by
      rw [Q,Q,quad,one_mulVec,star_mulVec,hH.eq,← dotProduct_mulVec,mulVec_mulVec]; rfl
    rw [he,← mixQ]
    exact Q_mono hv _
  have hj := square_bound (shifted_pd (adj_pd ha hμ hA) ht) (H *ᵥ a) a 1
  change 2 * 1 * Q H a ≤ _ at hj
  rw [shifted,Q_add,Q_scale,show H = mixOp r M from rfl,mixQ] at hj
  simp only [mul_add,mul_assoc,mul_left_comm (_ ^ 2) t,sum_sub_distrib,sum_add_distrib,← mul_sum]
  unfold shifted
  linarith only [hj,hh,mul_le_mul_of_nonneg_left hk ht]

def ratio (p q : ℝ) := if 0 < p then q/p else 1

theorem ratio_pos {p q : ℝ} (hp : 0 < p → 0 < q) : 0 < ratio p q := by
  unfold ratio
  split
  · exact div_pos (hp (by assumption)) (by assumption)
  · exact one_pos

def argRatio (p q t : ℝ) := if 0 < p then (ratio p q+t)⁻¹ else 0

theorem optimized_ratio {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < p → 0 < q) (ht : 0 ≤ t) :
    p/(ratio p q+t) ≤ 2*argRatio p q t*p - (argRatio p q t)^2*(q+t*p) := by
  rcases hp.eq_or_lt with he|he
  · subst p
    simp [argRatio]
  have hr := add_pos_of_pos_of_nonneg (ratio_pos hq) ht
  have hh : q+t*p = (ratio p q+t)*p := by rw [ratio,ite_eq_left he,add_mul,div_mul_cancel₀ _ he.ne']
  rw [argRatio,ite_eq_left he,hh]
  exact le_of_eq (by field_simp; ring)

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end

module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Observed

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J K X : Type} {A Z : Op J} {B W : Op K}

variable [Fintype J] [DecidableEq J] [Fintype X] {a : J → ℂ} {M : X → Op J} {μ : ℝ}
variable {P E : Op J}

def Spectral.column (D : Spectral A) (j : J) (i : J) := D.U i j

theorem Spectral.expand (D : Spectral A) (f : J → ℝ) :
    D.functional f = ∑ j, (f j:ℂ) • ket (D.column j) := by
  ext i k
  simp only [Spectral.functional,rotate,Matrix.mul_apply,diagR,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_apply,mul_ite,mul_zero,
    sum_ite_eq',mem_univ,ite_true,conjTranspose_apply,
    ket,vecMulVec_apply,Pi.star_apply,Spectral.column]
  exact sum_congr rfl fun j _ => by ring

theorem Spectral.trace_expand (D : Spectral A) (E : Op J) (f : J → ℝ) :
    obs (D.functional f) E = ∑ j, f j * Q E (D.column j) := by
  rw [obs,D.expand,Finset.mul_sum,trace_sum,Complex.re_sum]
  exact sum_congr rfl fun j _ => by
    rw [Matrix.mul_smul,trace_smul,trace_ket,smul_eq_mul,Complex.re_ofReal_mul]; rfl

theorem Spectral.obs_expand (D : Spectral A) (E : Op J) :
    obs A E = ∑ j, D.s j * Q E (D.column j) :=
  (congrArg (fun F => obs F E) D.eq).trans (D.trace_expand E D.s)

theorem Spectral.trace_sum (D : Spectral A) (E : Op J) :
    E.trace.re = ∑ j, Q E (D.column j) := by
  simpa [Spectral.functional_const,obs] using D.trace_expand E (fun _ => 1)

theorem Spectral.kernel_zero (D : Spectral A) (h : ∀ j, E *ᵥ D.column j = 0) : E = 0 := by
  have he : E * D.U = 0 := by
    ext i j
    exact congrFun (h j) i
  rw [← mul_one E,← D.right,← Matrix.mul_assoc,he,zero_mul]

omit [DecidableEq J] in
theorem kernel_sub {u : J → ℂ} (hE : E.PosSemidef) (h : E ≤ P) (hu : P *ᵥ u = 0) :
    E *ᵥ u = 0 := by
  have hp : Q P u = 0 := by rw [Q,quad,hu,dotProduct_zero,Complex.zero_re]
  have hh := le_antisymm ((Q_mono h u).trans_eq hp) (Q_nonneg hE u)
  exact hE.dotProduct_mulVec_zero_iff.mp (by rw [← quad,quad_real hE,hh,Complex.ofReal_zero])

theorem trim_trace (hP : P.PosSemidef) (hle : P ≤ 1) (u : J → ℂ) :
    (trim P u).trace.re ≤ 1 := by
  have he : (ket (P *ᵥ u)).trace = quad 1 (P *ᵥ u) := by rw [← trace_ket,one_mul]
  rw [trim,quad_real hP,← Complex.ofReal_inv,trace_smul,smul_eq_mul,Complex.re_ofReal_mul,he]
  have hk := effect_square hP hle u
  rcases (Q_nonneg hP u).eq_or_lt with h|h
  · simp [← h]
  exact (inv_mul_le_iff₀ h).mpr (by rw [mul_one]; exact hk)

theorem pivot_cost (D : Spectral A) (hP : P.PosSemidef) (hle : P ≤ 1)
    {S : Finset J} (hz : ∀ j, j ∉ S → P *ᵥ D.column j = 0)
    {j : J} (hj : ∀ k ∈ S, D.s k ≤ D.s j) :
    obs A (trim P (D.column j)) ≤ D.s j := by
  let F := trim P (D.column j)
  have hf : F.PosSemidef := trim_pos hP _
  change obs A F ≤ D.s j
  rw [D.obs_expand]
  calc
    _ ≤ ∑ k, D.s j * Q F (D.column k) := by
      refine sum_le_sum fun k _ => ?_
      by_cases h : k ∈ S
      · exact mul_le_mul_of_nonneg_right (hj k h) (Q_nonneg hf _)
      have he := kernel_sub hf (trim_le hP _) (hz k h)
      simp [Q,quad,he]
    _ ≤ _ := by
      rw [← Finset.mul_sum,← D.trace_sum]
      exact mul_le_of_le_one_right (D.nonneg _) (trim_trace hP hle _)

/-- Orthogonalize the projected eigenvectors in descending eigenvalue
order. Every pivot has trace at most one and costs at most the
corresponding eigenvalue. The argument also handles a non-projector. -/
theorem spectral_pivots (D : Spectral A) (hP : P.PosSemidef) (hle : P ≤ 1)
    (S : Finset J) (hz : ∀ j, j ∉ S → P *ᵥ D.column j = 0) :
    ∃ F : J → Op J, ∑ j, F j = P ∧ ∀ j, (F j).PosSemidef ∧ F j ≤ P ∧
      (F j).trace.re ≤ 1 ∧ obs A (F j) ≤ D.s j ∧ (j ∉ S → F j = 0) := by
  induction S using Finset.strongInductionOn generalizing P with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S
      have he := D.kernel_zero (fun j => hz j (notMem_empty _))
      subst P
      exact ⟨fun _ => 0,by simp,fun j => by simp [obs,D.nonneg j,PosSemidef.zero]⟩
    obtain ⟨i,hi,hmax⟩ := exists_max_image S D.s h
    obtain ⟨hr,hr',he⟩ := restricted_props hP (D.column i)
    have hk j (hj : j ∉ S.erase i) : restricted P (D.column i) *ᵥ D.column j = 0 := by
      by_cases hji : j = i
      · subst j; exact he
      exact kernel_sub hr hr' (hz j (fun h => hj (mem_erase.mpr ⟨hji,h⟩)))
    obtain ⟨F,hF,hf⟩ := ih (S.erase i) (erase_ssubset hi) hr (hr'.trans hle) hk
    let T := trim P (D.column i)
    refine ⟨fun j => F j + if j = i then T else 0,?_,?_⟩
    · rw [sum_add_distrib,hF]
      simp [restricted,T]
    intro j
    dsimp only
    obtain ⟨hp,hf',ht,hc,hh⟩ := hf j
    by_cases hji : j = i
    · subst j
      rw [hh (notMem_erase _ _),zero_add,ite_eq_left rfl]
      exact ⟨trim_pos hP _,trim_le hP _,trim_trace hP hle _,pivot_cost D hP hle hz hmax,
        fun he => (he hi).elim⟩
    rw [ite_eq_right hji,add_zero]
    exact ⟨hp,hf'.trans hr',ht,hc,fun hj => hh (fun h => hj (mem_of_mem_erase h))⟩

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end

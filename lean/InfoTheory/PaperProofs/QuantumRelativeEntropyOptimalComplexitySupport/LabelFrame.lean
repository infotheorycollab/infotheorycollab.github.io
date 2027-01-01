import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Ensemble
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.AmplifiedBlock

/-! Implement the random spectra on finite-dimensional input wires. -/
noncomputable section
open Matrix Finset Real Function MeasureTheory InfoTheory
open scoped Matrix MatrixOrder ComplexOrder
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
open Recovery (Op Hist power GroupE uniform)
open Lobatto Spectral Toss RareBlock
attribute [local instance] Recovery.compact_unitaries Recovery.group_measurable Recovery.group_borel
variable {B P d : ℕ} {a r κ p : ℝ}

def levels (P : ℕ) (x : Fin B → ℝ) (r : ℝ) : Space B P → ℝ :=
  Sum.elim x (fun _ => (r-∑ i,x i)/P)

lemma levels_good {x : Fin B → ℝ} (hx : inRange x) (hp : 0 < P)
    (hp' : 2*B ≤ P) (hr : r=(B:ℝ)+P) :
    (∀ j, 0 ≤ levels P x r j) ∧ ∑ j, levels P x r j = r := by
  have hP : 0 < (P:ℝ) := by exact_mod_cast hp
  have ht : ∑ i, x i ≤ 2*(B:ℝ) :=
    (sum_le_sum (g:=fun _ => (2:ℝ)) (fun i _ => (hx i).2)).trans (by simp [mul_comm])
  have hu : 2*(B:ℝ) ≤ P := by exact_mod_cast hp'
  constructor
  · intro j
    cases j with
    | inl i => exact (hx i).1
    | inr i => exact div_nonneg (by linarith) hP.le
  rw [Fintype.sum_sum_type]
  simp [levels, mul_div_cancel₀ _ hP.ne']

lemma level_score (e : Fin d ≃ Space B P) (x : Fin B → ℝ) (a r : ℝ) :
    (∑ i, phi a (levels P x r (e i)))/r = score P a r x := by
  rw [Equiv.sum_comp e (fun j => phi a (levels P x r j)),Fintype.sum_sum_type]
  simp [levels,score]

def wire (e : Fin d ≃ Space B P) : Matrix (Fin d) (Space B P) ℂ :=
  Matrix.of fun i j => if e i=j then 1 else 0

lemma wire_iso (e : Fin d ≃ Space B P) : (wire e)ᴴ * wire e = 1 := by
  ext i j
  rw [Matrix.mul_apply,← Equiv.sum_comp e.symm]
  simp [wire,Matrix.one_apply,eq_comm]

lemma wire_eq (e : Fin d ≃ Space B P) (T : Op (Space B P)) :
    wire e * T * (wire e)ᴴ = T.submatrix e e := by
  ext i j
  simp [wire,Matrix.mul_apply,ite_mul,mul_ite]

lemma wire_diag (e : Fin d ≃ Space B P) (x : Fin B → ℝ) :
    (spectrum P x d).submatrix e e = diagR (fun i => levels P x d (e i)/d) := by
  ext i j
  by_cases h : i=j
  · subst j
    simp only [Matrix.submatrix_apply,spectrum,diagR,diagonal_apply_eq]
    cases e i <;> simp [levels,div_eq_mul_inv] <;> ring
  simp [spectrum,diagR,Matrix.diagonal_apply,h]

variable [Nonempty (Space B P)]

lemma realized (e : Fin d ≃ Space B P) (hd : 0 < d)
    (hp : 0 < P) (hp' : 2*B ≤ P) (hr : (d:ℝ)=(B:ℝ)+P)
    (ha : 0 ≤ a) (h₁ : 0 < p) (h₂ : p ≤ 1/2) (hk : 2 ≤ κ)
    (hq : (1+a)*(p/κ) ≤ 1/2)
    {x : Fin B → ℝ} (hx : inRange x) (u : GroupE (Space B P)) :
    let t := a*(p/κ)
    let ω := u.valᴴ*spectrum P x d*u.val
    let V := pad d*wire e
    ω.PosSemidef ∧ ω.trace=1 ∧
    ∃ A C : DensityMatrix (d+1), A.mat=fixed d p ∧
      C.mat=((1-t:ℝ):ℂ) • fixed d (p/κ/(1-t))+(t:ℂ) • (V*ω*Vᴴ) ∧
      A.mat ≤ (κ:ℂ) • C.mat ∧ entropyD A C=bias a p κ-p*score P a d x := by
  intro t ω V
  obtain ⟨hx',hs⟩ := levels_good hx hp hp' hr
  let U := u.valᴴ.submatrix e e
  have hu₀ : u.val*u.valᴴ=1 := u.property.2
  have hu : Uᴴ*U=1 := by
    rw [conjTranspose_submatrix,conjTranspose_conjTranspose,Matrix.submatrix_mul_equiv,
      hu₀,Matrix.submatrix_one_equiv]
  have hl := (Equiv.sum_comp e (levels P x d)).trans hs
  have hwire : wire e*ω*(wire e)ᴴ = U*diagR (fun i => levels P x d (e i)/d)*Uᴴ := by
    rw [wire_eq,← wire_diag]
    unfold U ω
    rw [conjTranspose_submatrix,conjTranspose_conjTranspose,Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv]
  have htr : (wire e*ω*(wire e)ᴴ).trace=1 := by
    rw [hwire,InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff.unitary_conj_trace hu,
      diagR,trace_diagonal,← Complex.ofReal_sum,← Finset.sum_div,hl,div_self (by positivity),
      Complex.ofReal_one]
  have ht : ω.trace=1 := by
    rwa [trace_mul_comm,← Matrix.mul_assoc,wire_iso,Matrix.one_mul] at htr
  have hw : (wire e*ω*(wire e)ᴴ).PosSemidef := by
    rw [hwire]
    exact rotated_pos (fun i => div_nonneg (hx' _) (Nat.cast_nonneg _)) _
  have hw' := hw.conjTranspose_mul_mul_same (wire e)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,wire_iso,Matrix.one_mul,Matrix.mul_assoc,wire_iso,
    Matrix.mul_one] at hw'
  refine ⟨hw',ht,?_⟩
  obtain ⟨A,C,hA,hC,hAC,hD⟩ := block_pair hd (levels P x d ∘ e) (fun i => hx' _) hl ha h₁ h₂ hk hq U hu
  refine ⟨A,C,hA,?_,hAC,?_⟩
  · unfold V
    rw [hC]
    simp only [Function.comp_apply,← hwire]
    simp only [conjTranspose_mul,Matrix.mul_assoc,t]
  rw [hD,← level_score e];rfl

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid

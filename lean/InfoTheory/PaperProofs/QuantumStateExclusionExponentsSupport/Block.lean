module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Count
public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Repetition

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J K X : Type} {A Z : Op J} {B W : Op K}

variable [Fintype J] [DecidableEq J] [Fintype X] {a : J → ℂ} {M : X → Op J} {μ : ℝ}
variable {n : ℕ} {ρ : X → Op J} {s p q : X → ℝ} {Y : Type} [Fintype Y]

/-- The common-support convention also applies at a face of the simplex. -/
def overlapCoeff (s p : X → ℝ) : ℝ := by
  classical
  exact if ∀ x, 0 < p x then exp (average s (log ∘ p)) else 0

theorem overlap_nonneg (s p : X → ℝ) : 0 ≤ overlapCoeff s p := by
  unfold overlapCoeff
  split
  · exact (exp_pos _).le
  · exact le_rfl

theorem overlap_mul (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (s : X → ℝ) :
    overlapCoeff s (fun x => p x * q x) = overlapCoeff s p * overlapCoeff s q := by
  have he : (∀ x, 0 < p x * q x) ↔ (∀ x, 0 < p x) ∧ ∀ x, 0 < q x := by
    refine ⟨fun h => ⟨fun x => pos_of_mul_pos_left (h x) (hq x),
      fun x => pos_of_mul_pos_right (h x) (hp x)⟩,fun h x => mul_pos (h.1 x) (h.2 x)⟩
  unfold overlapCoeff
  split
  · rename_i h
    obtain ⟨h₁,h₂⟩ := he.mp h
    rw [ite_eq_left h₁,ite_eq_left h₂,← exp_add]
    simp only [average,Function.comp_apply,fun i => log_mul (h₁ i).ne' (h₂ i).ne',
      mul_add,sum_add_distrib]
  · rename_i h
    by_cases hh : ∀ x, 0 < p x
    · rw [ite_eq_right (show ¬∀ x, 0 < q x from fun hq => h (he.mpr ⟨hh,hq⟩)),mul_zero]
    · rw [ite_eq_right hh,zero_mul]

theorem overlap_min [Nonempty X] (hs : law s) (_hp : ∀ x, 0 ≤ p x) :
    ∃ x, p x ≤ overlapCoeff s p := by
  unfold overlapCoeff
  split
  · rename_i h
    obtain ⟨i,_,hi⟩ := exists_min_image univ p univ_nonempty
    refine ⟨i,(log_le_iff_le_exp (h i)).mp ?_⟩
    calc
      _ = ∑ x, s x * log (p i) := by rw [← sum_mul,hs.2,one_mul]
      _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (log_le_log (h i)
        (hi x (mem_univ _))) (hs.1 x)
  · rename_i h
    push Not at h
    exact h

theorem overlap_le_one (hs : law s) (hp : ∀ x, p x ≤ 1) : overlapCoeff s p ≤ 1 := by
  unfold overlapCoeff
  split
  · rename_i h
    exact exp_le_one_iff.mpr (sum_nonpos fun x _ => mul_nonpos_of_nonneg_of_nonpos
      (hs.1 x) (log_nonpos (h x).le (hp x)))
  · norm_num

def blockCoeff (ρ : X → Op J) (n : ℕ) (s : X → ℝ) (M : Y → Op (Fin n → J)) :=
  ∑ y, overlapCoeff s (fun x => obs (tensor n (ρ x)) (M y))

/-- Rates below a single measured classical Chernoff score, normalized
per input copy. This lower set also records zero overlap without log 0. -/
def blockRates (ρ : X → Op J) (n : ℕ) :=
  {R : ℝ | ∃ (Y : Type) (i : Fintype Y), letI := i; ∃ M ∈ fullPOVM Y (Fin n → J),
    ∃ s, law s ∧ blockCoeff ρ n s M ≤ exp (-n*R)}

def regularizedRates (ρ : X → Op J) := {R | ∃ n, 0 < n ∧ R ∈ blockRates ρ n}

theorem block_repeat_step {m : ℕ} (hρ : ∀ x, (ρ x).PosSemidef)
    {F : Y → Op (Fin m → J)} (hF : F ∈ fullPOVM Y (Fin m → J))
    {G : Y → X → Op (Fin n → J)} (hG : ∀ y, G y ∈ fullPOVM X (Fin n → J)) (p : X → ℝ) :
    ∃ M ∈ fullPOVM X (Fin (m+n) → J),
      exclusionCost (tensor (m+n) ∘ ρ) p M =
      ∑ y, exclusionCost (tensor n ∘ ρ)
        (fun x => p x * obs (tensor m (ρ x)) (F y)) (G y) := by
  let e : (Fin (m+n) → J) ≃ (Fin m → J) × (Fin n → J) := (Fin.appendEquiv m n).symm
  let M x := ∑ y, (F y ⊗ₖ G y x).submatrix e e
  refine ⟨M,⟨fun x => (sum_nonneg fun y _ =>
    (((hF.1 y).kronecker ((hG y).1 x)).submatrix e).nonneg).posSemidef,?_⟩,?_⟩
  · have hh y : ∑ x, (F y ⊗ₖ G y x).submatrix e e = (F y ⊗ₖ (1:Op (Fin n → J))).submatrix e e := by
      conv_rhs => rw [← (hG y).2]
      ext i j
      simp only [Matrix.sum_apply,submatrix_apply,kroneckerMap_apply,mul_sum]
    unfold M
    rw [sum_comm]
    simp_rw [hh]
    have he : ∑ y, (F y ⊗ₖ (1:Op (Fin n → J))).submatrix e e =
        ((∑ y, F y) ⊗ₖ (1:Op (Fin n → J))).submatrix e e := by
      ext i j
      simp only [Matrix.sum_apply,submatrix_apply,kroneckerMap_apply,sum_mul]
    rw [he,hF.2,one_kronecker_one,submatrix_one_equiv]
  unfold exclusionCost
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [M,Finset.mul_sum,trace_sum,Complex.re_sum,Function.comp_apply]
  refine sum_congr rfl fun y _ => ?_
  unfold e
  rw [tensor_add,submatrix_mul_equiv,trace_relabel,← mul_kronecker_mul,trace_kronecker,
    trace_mul_comm (tensor m _),obs_real (tensor_psd (hρ x)) (hF.1 y),
    Complex.re_ofReal_mul,mul_assoc]

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end

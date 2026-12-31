module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.PrimalRate

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J X : Type} [Fintype J] [Fintype X] [DecidableEq J]
variable {a : J → ℂ} {U : Op J} {ρ : X → Op J} {L : X → J → ℝ}

def rotate (U A : Op J) := U * A * Uᴴ

theorem rotate_inverse (hu : Uᴴ * U = 1) (he : U * Uᴴ = 1) (A : Op J) :
    (rotate U A)⁻¹ = rotate U A⁻¹ := by
  rw [rotate,rotate,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
    show U⁻¹ = Uᴴ from inv_eq_left_inv hu,
    show (Uᴴ)⁻¹ = U from inv_eq_left_inv he,Matrix.mul_assoc]

theorem rotate_feasible (he : U * Uᴴ = 1) {M : X → Op J} (hM : M ∈ feasible X J) :
    (rotate U ∘ M) ∈ feasible X J ∧
      remainder (rotate U ∘ M) = rotate U (remainder M) := by
  have hh : remainder (rotate U ∘ M) = rotate U (remainder M) := by
    simp only [remainder,Function.comp_apply,rotate,Matrix.mul_sub,Matrix.sub_mul,
      Finset.mul_sum,Finset.sum_mul,mul_one,he]
  refine ⟨⟨fun x => ((hM.1 x).posSemidef.mul_mul_conjTranspose_same U).nonneg,?_⟩,hh⟩
  apply sub_nonneg.mp
  rw [← remainder,hh]
  exact (((feasible_iff _).mp hM).1.mul_mul_conjTranspose_same U).nonneg

theorem rotate_optimal_le (_hu : Uᴴ * U = 1) (he : U * Uᴴ = 1) (ρ : X → Op J)
    (a : J → ℂ) (w : ℝ) (p : X → ℝ) (n : ℕ) :
    optimal a ρ w p n ≤ optimal (Uᴴ *ᵥ a) (rotate Uᴴ ∘ ρ) w p n := by
  let V := tensor n U
  have hv : V * Vᴴ = 1 := by unfold V; rw [← tensor_adjoint,← tensor_mul,he,tensor_one]
  obtain ⟨M,hM,hh,_⟩ := optimal_attained (Uᴴ *ᵥ a) (rotate Uᴴ ∘ ρ) w p n
  obtain ⟨_,_,_,ho⟩ := optimal_attained a ρ w p n
  obtain ⟨hm,hr⟩ := rotate_feasible hv hM
  refine (ho _ hm).trans_eq (Eq.trans ?_ hh)
  rw [risk,risk,hr,rotate,quad_pullback]
  have ha' : Vᴴ *ᵥ copies n a = copies n (Uᴴ *ᵥ a) := by
    unfold V; rw [← tensor_adjoint,tensor_vec]
  rw [ha']
  congr 1
  refine sum_congr rfl fun x _ => ?_
  simp only [Function.comp_apply,rotate,conjTranspose_conjTranspose,tensor_mul,tensor_adjoint,
    V,Matrix.mul_assoc]
  rw [trace_mul_comm (tensor n U),Matrix.mul_assoc,Matrix.mul_assoc]

theorem rotate_optimal (hu : Uᴴ * U = 1) (he : U * Uᴴ = 1) (ρ : X → Op J)
    (a : J → ℂ) (w : ℝ) (p : X → ℝ) (n : ℕ) :
    optimal a ρ w p n = optimal (Uᴴ *ᵥ a) (rotate Uᴴ ∘ ρ) w p n := by
  apply le_antisymm (rotate_optimal_le hu he _ _ _ _ _)
  have hh := rotate_optimal_le (U := Uᴴ) (by simpa) (by simpa) (rotate Uᴴ ∘ ρ) (Uᴴ *ᵥ a) w p n
  have hk : rotate Uᴴᴴ ∘ (rotate Uᴴ ∘ ρ) = ρ := by
    funext x
    simp only [Function.comp_apply,rotate,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc U Uᴴ,he,one_mul,mul_one]
  rw [hk] at hh
  simpa only [conjTranspose_conjTranspose,mulVec_mulVec,he,one_mulVec] using hh

theorem rotate_harmonic (hu : Uᴴ * U = 1) (he : U * Uᴴ = 1) (ρ : X → Op J)
    (a : J → ℂ) (n : ℕ) :
    harmonic (Uᴴ *ᵥ a) (rotate Uᴴ ∘ ρ) n = harmonic a ρ n := by
  let V := tensor n U
  have h₁ : Vᴴ * V = 1 := by unfold V; rw [← tensor_adjoint,← tensor_mul,hu,tensor_one]
  have h₂ : V * Vᴴ = 1 := by unfold V; rw [← tensor_adjoint,← tensor_mul,he,tensor_one]
  have hs : inverseSum (rotate Uᴴ ∘ ρ) n = rotate Vᴴ (inverseSum ρ n) := by
    unfold inverseSum
    simp_rw [Function.comp_apply,rotate_inverse (U := Uᴴ) (by simpa) (by simpa)]
    simp only [rotate,V,conjTranspose_conjTranspose,tensor_mul,tensor_adjoint,Finset.mul_sum,
      Finset.sum_mul]
  rw [harmonic,harmonic,hs,rotate_inverse (U := Vᴴ) (by simpa) (by simpa),Q,Q,rotate,quad_pullback,
    conjTranspose_conjTranspose,← tensor_vec,tensor_adjoint]
  unfold V
  rw [mulVec_mulVec,h₂,one_mulVec]

theorem commuting_basis [Nonempty X] (ha : star a ⬝ᵥ a = 1) (hu : Uᴴ * U = 1) (he : U * Uᴴ = 1)
    (h : ∀ x, Uᴴ * ρ x * U = diagR (L x)) (hl : ∀ x j, 0 ≤ L x j)
    (h₀ : commonLetter (weights (Uᴴ *ᵥ a)) L) {w : ℝ} {p : X → ℝ}
    (hw : w ∈ Set.Ioc (0:ℝ) 1) (hp : ∀ x, p x ∈ Set.Ioc (0:ℝ) 1) :
    let P := weights (Uᴴ *ᵥ a)
    ∃ E : ℝ, IsGreatest {R | 0 ≤ R ∧ primal P L R} E ∧ gamma P L E = E ∧
      Tendsto (rate (optimal a ρ w p)) atTop (𝓝 E) := by
  have hk : star (Uᴴ *ᵥ a) ⬝ᵥ (Uᴴ *ᵥ a) = 1 := by
    rw [star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec,mulVec_mulVec,he,one_mulVec,ha]
  have hh : rotate Uᴴ ∘ ρ = diagR ∘ L := by funext x; simp [rotate,h]
  rw [funext (rotate_optimal hu he ρ a w p),hh]
  exact commuting_rate hk hl h₀ hw hp

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end

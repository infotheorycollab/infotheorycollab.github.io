module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Radius
public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Slope

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J X : Type} [Fintype J] [DecidableEq J] [Nonempty X]
variable {a : J → ℂ} {σ : X → Op J} {E D₀ : ℝ}

theorem least_radius (ha : star a ⬝ᵥ a = 1) (F : ∀ x, Spectral (σ x))
    (ht : ∀ x, (σ x).trace = 1)
    (hs : ∀ x, supported (weights ((F x).Uᴴ *ᵥ a)) (F x).s)
    (hd : ∀ x, Q (F x).hamiltonian a = D₀) :
    IsLeast (pureRadii a F) D₀ := by
  let i := Classical.arbitrary X
  refine ⟨(radius_iff ha F _).mpr ⟨(Q_nonneg ((F i).ham_pos (ht i)) a).trans_eq (hd i),
    fun x => ⟨hs x,(hd x).le⟩⟩,?_⟩
  intro r hr
  exact (hd i).symm.le.trans (((radius_iff ha F _).mp hr).2 i).2

theorem radius_tightness [Fintype X] (ha : star a ⬝ᵥ a = 1) (F : ∀ x, Spectral (σ x))
    (ht : ∀ x, (σ x).trace = 1) (U : Op J) (hu : ∀ x, (F x).U = U)
    (hs : ∀ x, insideSupport (ket a) (σ x)) (hd : ∀ x, Q (F x).hamiltonian a = D₀)
    (he : gamma (weights (Uᴴ *ᵥ a)) (fun x => (F x).s) E = E) :
    IsLeast (pureRadii a F) D₀ ∧ E ≤ D₀ ∧
    (E = D₀ ↔ ∃ s ∈ probabilityLaws X, ∃ c : ℝ,
      ∀ j, 0 < weights (Uᴴ *ᵥ a) j → ∏ x, ((F x).s j) ^ (s x) = c) := by
  refine ⟨least_radius ha F ht (fun x => (anchor_support ha _).mp (hs x)) hd,?_⟩
  have hp : law (weights (Uᴴ *ᵥ a)) := by
    have hx := (F (Classical.arbitrary X)).right
    rw [hu] at hx
    apply weights_law
    rw [star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec,mulVec_mulVec,hx,one_mulVec,ha]
  refine equal_divergence hp ?_ ?_ he ?_
  · intro x
    simpa only [hu] using (anchor_support ha (F x)).mp (hs x)
  · intro x j
    have hh := congrArg Matrix.trace (F x).eq
    rw [trace_mul_cycle,(F x).left,one_mul,diagR,trace_diagonal,← Complex.ofReal_sum,ht] at hh
    have h : ∑ i, (F x).s i = 1 := by exact_mod_cast hh.symm
    exact (single_le_sum (f := (F x).s) (fun i _ => (F x).nonneg i) (mem_univ j)).trans_eq h
  · intro x
    have h := hd x
    rw [Spectral.hamiltonian,Spectral.functional_eval,hu] at h
    exact h

theorem polar_radius {η : ℝ} (hη : η ∈ Set.Ioo (0:ℝ) 1) (θ : ℝ) :
    IsLeast (pureRadii north (planarData hη hη θ θ)) (baseline η - cos θ * artanh η) := by
  apply least_radius north_unit
  · intro i; cases i <;> exact polar_trace _ _
  · intro i j _
    cases i
    · exact polar_eigen hη (-θ) j
    · exact polar_eigen hη θ j
  · intro i
    cases i
    · change Q (polarData hη (-θ)).hamiltonian north = _
      rw [Q,polar_log,meridian_quad,Complex.ofReal_re,cos_neg]; ring
    · change Q (polarData hη θ).hamiltonian north = _
      rw [Q,polar_log,meridian_quad,Complex.ofReal_re]; ring

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end

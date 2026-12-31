module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Modular
public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Midpoint
public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Product

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {J X : Type} [Fintype J] [DecidableEq J] {a : J → ℂ} {A B : Op J}

def insideSupport (A B : Op J) := ∀ v, ∃ u, B *ᵥ u = A *ᵥ v

/-- The support condition is separate, so the value of log at zero
never contributes to the relative entropy. -/
def entropyAtMost (D : Spectral A) (F : Spectral B) (r : ℝ) :=
  insideSupport A B ∧ (A * (F.hamiltonian - D.hamiltonian)).trace.re ≤ r

/-- A real threshold is admissible for the log-Euclidean radius when
there is a center state whose relative entropy to every input is at most
that threshold. The set is empty precisely for infinite radius. -/
def pureRadii (a : J → ℂ) {σ : X → Op J} (F : ∀ x, Spectral (σ x)) :=
  {r : ℝ | ∃ τ : Op J, ∃ D : Spectral τ, τ.PosSemidef ∧ τ.trace = 1 ∧
    entropyAtMost D (spectral (ket_pos a)) r ∧ ∀ x, entropyAtMost D (F x) r}

theorem pure_center (ha : star a ⬝ᵥ a = 1) (hA : A.PosSemidef)
    (ht : A.trace = 1) (h : insideSupport A (ket a)) : A = ket a := by
  have h₁ : ket a * A = A := by
    apply Matrix.ext_of_mulVec_single
    intro i
    obtain ⟨u,hu⟩ := h (Pi.single i 1)
    rw [← mulVec_mulVec,← hu,mulVec_mulVec,ket_idem ha]
  have h₂ := congrArg Matrix.conjTranspose h₁
  rw [conjTranspose_mul,hA.isHermitian.eq,(ket_pos a).isHermitian.eq] at h₂
  have he := ket_sandwich a A
  rw [sandwich,h₁,h₂,← trace_ket,h₂,ht,one_smul] at he
  exact he

theorem pure_energy (ha : star a ⬝ᵥ a = 1) (D : Spectral (ket a)) :
    Q D.hamiltonian a = 0 := by
  rw [Spectral.hamiltonian,D.functional_eval]
  refine sum_eq_zero fun i _ => ?_
  have hh := D.coordinate a i
  rw [ket_act,ha,one_smul] at hh
  by_cases he : (D.Uᴴ *ᵥ a) i = 0
  · simp [weights,he]
  have ht : D.s i = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_one]
    exact mul_right_cancel₀ he (hh.symm.trans (one_mul _).symm)
  simp [Spectral.energyLevel,ht]

theorem anchor_support (ha : star a ⬝ᵥ a = 1) (D : Spectral A) :
    insideSupport (ket a) A ↔ supported (weights (D.Uᴴ *ᵥ a)) D.s := by
  constructor
  · intro h i hi
    obtain ⟨v,hv⟩ := h a
    rw [ket_act,ha,one_smul] at hv
    have he := D.coordinate v i
    rw [hv] at he
    refine lt_of_le_of_ne (D.nonneg i) ?_
    intro hh
    simp [weights,he,← hh] at hi
  intro h v
  let u := fun i => (D.Uᴴ *ᵥ a) i / (D.s i:ℂ)
  have hh : A *ᵥ (D.U *ᵥ u) = a := by
    have he : D.Uᴴ *ᵥ (A *ᵥ (D.U *ᵥ u)) = D.Uᴴ *ᵥ a := by
      ext i
      rw [D.coordinate,mulVec_mulVec,D.left,one_mulVec]
      by_cases hi : (D.Uᴴ *ᵥ a) i = 0
      · simp [u,hi]
      have hp := h i (by simp [weights,hi])
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')
    have hu := congrArg (fun x => D.U *ᵥ x) he
    have cancel (w : J → ℂ) : D.U *ᵥ (D.Uᴴ *ᵥ w) = w := by rw [mulVec_mulVec,D.right,one_mulVec]
    rwa [cancel,cancel] at hu
  exact ⟨(star a ⬝ᵥ v) • (D.U *ᵥ u),by rw [mulVec_smul,hh,ket_act]⟩

theorem pure_entropy (ha : star a ⬝ᵥ a = 1) (D : Spectral (ket a)) (F : Spectral A) (r : ℝ) :
    entropyAtMost D F r ↔ supported (weights (F.Uᴴ *ᵥ a)) F.s ∧ Q F.hamiltonian a ≤ r := by
  have he := pure_energy ha D
  rw [entropyAtMost,anchor_support ha F,Matrix.mul_sub,trace_sub,Complex.sub_re,
    trace_mul_comm,trace_ket,trace_mul_comm,trace_ket,← Q,← Q,he,sub_zero]

theorem radius_iff {σ : X → Op J} (ha : star a ⬝ᵥ a = 1)
    (F : ∀ x, Spectral (σ x)) (r : ℝ) :
    r ∈ pureRadii a F ↔ 0 ≤ r ∧ ∀ x, supported (weights ((F x).Uᴴ *ᵥ a)) (F x).s ∧
      Q (F x).hamiltonian a ≤ r := by
  constructor
  · rintro ⟨τ,D,hτ,ht,h,hh⟩
    have he := pure_center ha hτ ht h.1
    subst τ
    exact ⟨by simpa only [pure_energy ha] using ((pure_entropy ha _ _ _).mp h).2,
      fun x => (pure_entropy ha _ _ _).mp (hh x)⟩
  rintro ⟨hr,hh⟩
  refine ⟨_,spectral (ket_pos a),ket_pos a,?_,⟨fun v => ⟨v,rfl⟩,?_⟩,
    fun x => (pure_entropy ha _ _ _).mpr (hh x)⟩
  · rw [← one_mul (ket _),trace_ket,quad,one_mulVec,ha]
  · simpa using hr

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end

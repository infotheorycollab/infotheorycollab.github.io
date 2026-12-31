module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Congruence

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

/-- q is the complex transverse coordinate x - iy. -/
def bloch (q : ℂ) (z : ℝ) : Op (Fin 2) :=
  !![(1+z)/2,q/2; conj q/2,(1-z)/2]

def north : Fin 2 → ℂ := ![1,0]

def axial (g : ℝ) : Op (Fin 2) := diagonal ![1,(g:ℂ)]

theorem north_form {M : Op (Fin 2)} (hM : M.PosDef) (h : M ≤ 1) (ha : M *ᵥ north = north) :
    ∃ g : ℝ, g ∈ Set.Ioc (0:ℝ) 1 ∧ M = axial g := by
  have he := congrFun ha 0
  have hf := congrFun ha 1
  simp [north, mulVec, dotProduct, Fin.sum_univ_two] at he hf
  have hh := congrArg (fun N : Op (Fin 2) => N 0 1) hM.isHermitian.eq
  simp [hf] at hh
  have hp := Complex.pos_iff.mp (hM.diag_pos (i := 1))
  have hq := Complex.nonneg_iff.mp ((Matrix.le_iff.mp h).diag_nonneg (i := 1))
  simp at hq
  refine ⟨(M 1 1).re,⟨hp.1,by linarith [hq.1]⟩,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axial, diagonal, he, hf, hh.symm]
  exact Complex.ext rfl hp.2.symm

theorem axial_props {g : ℝ} (hg : g ∈ Set.Ioc (0:ℝ) 1) :
    (axial g).PosDef ∧ axial g ≤ 1 ∧ axial g *ᵥ north = north := by
  constructor
  · apply Matrix.PosDef.diagonal
    intro i
    fin_cases i <;> simp [Complex.zero_lt_real, hg.1]
  constructor
  · rw [Matrix.le_iff, axial, ← diagonal_one, diagonal_sub]
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i <;> simp [sub_nonneg, ← Complex.ofReal_one, Complex.real_le_real, hg.2]
  · funext i
    fin_cases i <;> simp [axial, north, mulVec_diagonal]

theorem transverse_test (q r : ℂ) (z w : ℝ) {g : ℝ} (hg : 0 < g) :
    let t := (g-1)/(g+1)
    compatible (pair (bloch q z) (bloch r w)) (axial g) ↔
    q * conj r = r * conj q ∧ q * (w-t : ℝ) = r * (z-t : ℝ) := by
  have hp : (g:ℂ) + 1 ≠ 0 := by exact_mod_cast (show g+1 ≠ 0 by positivity)
  have hn : (g:ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have he : compatible (pair (bloch q z) (bloch r w)) (axial g) ↔
      bloch q z * axial g * bloch r w = bloch r w * axial g * bloch q z := by
    constructor
    · intro h; exact h true false
    · intro h i j
      cases i <;> cases j <;> first | rfl | exact h | exact h.symm
  dsimp only
  rw [he]
  constructor
  · intro h
    have h₀ := congrArg (fun N : Op (Fin 2) => N 0 0) h
    have h₁ := congrArg (fun N : Op (Fin 2) => N 0 1) h
    simp [bloch, axial, vecMul_diagonal, Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁
    constructor
    · apply mul_left_cancel₀ hn
      linear_combination 4*h₀
    · push_cast
      field_simp
      linear_combination -4*h₁
  · rintro ⟨h₀,h₁⟩
    push_cast at h₁
    field_simp at h₁
    have h₂ := congrArg (fun x : ℂ => conj x) h₁
    simp at h₂
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bloch, axial, vecMul_diagonal, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (g:ℂ)/4*h₀
    · linear_combination -h₁/4
    · linear_combination h₂/4
    · linear_combination -h₀/4

/-- A common meridian means q r̄ is real. The line intercept in these
coordinates reduces to (x₂ z₃ - x₃ z₂)/(x₂-x₃) in the real meridian. -/
theorem qubit_classification {q r : ℂ} {z w : ℝ} (hn : ¬ Commute (bloch q z) (bloch r w)) :
    let ρ := pair (bloch q z) (bloch r w)
    (∃ A : Op (Fin 2), IsUnit A ∧ ‖A‖ ≤ 1 ∧ Aᴴ *ᵥ north = north ∧
      ∀ x y, Commute (Aᴴ * ρ x * A) (Aᴴ * ρ y * A)) ↔
    q * conj r = r * conj q ∧ q ≠ r ∧ ∃ t : ℝ, t ∈ Set.Ioc (-1:ℝ) 0 ∧
      (q*w - r*z)/(q-r) = t := by
  dsimp only
  rw [contraction_classification]
  constructor
  · rintro ⟨M,hM,hl,ha,hh⟩
    obtain ⟨g,hg,rfl⟩ := north_form hM hl ha
    obtain ⟨hm,he⟩ := (transverse_test q r z w hg.1).mp hh
    let t := (g-1)/(g+1)
    have hk : q*w-r*z = (t:ℂ)*(q-r) := by
      change q * ((w-t : ℝ):ℂ) = r * ((z-t : ℝ):ℂ) at he
      push_cast at he
      linear_combination he
    have hd : q ≠ r := by
      intro h
      subst r
      rw [sub_self, mul_zero] at hk
      have hv := (transverse_test q q z w (show (0:ℝ)<1 by norm_num)).mpr
        ⟨rfl,by simpa using sub_eq_zero.mp hk⟩
      have hi : axial 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [axial]
      apply hn
      simpa [Commute, SemiconjBy, hi, pair] using hv true false
    have hp : 0 < g+1 := by linarith [hg.1]
    exact ⟨hm,hd,t,⟨(lt_div_iff₀ hp).mpr (by linarith [hg.1]),
      (div_le_iff₀ hp).mpr (by linarith [hg.2])⟩,(div_eq_iff (sub_ne_zero.mpr hd)).mpr hk⟩
  · rintro ⟨hm,hd,t,ht,he⟩
    let g := (1+t)/(1-t)
    have hp : 0 < 1-t := by linarith [ht.2]
    have hg : g ∈ Set.Ioc (0:ℝ) 1 := ⟨div_pos (by linarith [ht.1]) hp,
      (div_le_iff₀ hp).mpr (by linarith [ht.2])⟩
    obtain ⟨hM,hl,ha⟩ := axial_props hg
    have hk : (g-1)/(g+1) = t := by
      rw [div_eq_iff (by linarith [hg.1])]
      unfold g; field_simp; ring
    refine ⟨_,hM,hl,ha,(transverse_test q r z w hg.1).mpr ⟨hm,?_⟩⟩
    rw [hk]
    push_cast
    linear_combination (div_eq_iff (sub_ne_zero.mpr hd)).mp he

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end

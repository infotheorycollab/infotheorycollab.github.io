module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Qubit

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

theorem axial_square (u : ℝ) : axial u * axial u = axial (u^2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axial,sq]

theorem qubit_unique {q r : ℂ} {z w t : ℝ} (hne : q ≠ r)
    (hm : q * conj r = r * conj q) (ht : t ∈ Set.Ioc (-1:ℝ) 0)
    (he : (q*w-r*z)/(q-r) = (t:ℂ)) (D : Op (Fin 2)) :
    let ρ := pair (bloch q z) (bloch r w)
    (D.PosDef ∧ D ≤ 1 ∧ D *ᵥ north = north ∧
      ∀ i j, Commute (sandwich D (ρ i)) (sandwich D (ρ j))) ↔
    D = axial (√((1+t)/(1-t))) := by
  let g := (1+t)/(1-t)
  have hp : 0 < 1-t := by linarith [ht.2]
  have hg : g ∈ Set.Ioc (0:ℝ) 1 := ⟨div_pos (by linarith [ht.1]) hp,
    (div_le_iff₀ hp).mpr (by linarith [ht.2])⟩
  dsimp only
  constructor
  · rintro ⟨hd,hl,hf,hc⟩
    obtain ⟨u,hu,rfl⟩ := north_form hd hl hf
    have hx := (image_commutes (pair (bloch q z) (bloch r w)) hd.isUnit).mp
      (by simpa [hd.isHermitian.eq,sandwich] using hc)
    rw [hd.isHermitian.eq,axial_square] at hx
    let b := (u^2-1)/(u^2+1)
    have hy := ((transverse_test q r z w (pow_pos hu.1 2)).mp hx).2
    change q * ((w-b : ℝ):ℂ) = r * ((z-b : ℝ):ℂ) at hy
    push_cast at hy
    have hb : b = t := by
      apply Complex.ofReal_injective
      rw [← he,eq_div_iff (sub_ne_zero.mpr hne)]
      linear_combination -hy
    have hh : u^2 = g := by
      unfold b at hb
      rw [div_eq_iff (by positivity : u^2+1 ≠ 0)] at hb
      exact (eq_div_iff hp.ne').mpr (by linarith)
    change axial u = axial (√g)
    rw [← hh,sqrt_sq hu.1.le]
  intro h
  change D = axial (√g) at h
  subst D
  obtain ⟨hd,hl,hf⟩ := axial_props (show √g ∈ Set.Ioc (0:ℝ) 1 from
    ⟨sqrt_pos_of_pos hg.1,by simpa using sqrt_le_sqrt hg.2⟩)
  refine ⟨hd,hl,hf,?_⟩
  have hx := image_commutes (pair (bloch q z) (bloch r w)) hd.isUnit
  rw [hd.isHermitian.eq,axial_square,sq_sqrt hg.1.le] at hx
  have hk : (g-1)/(g+1) = t := by
    rw [div_eq_iff (by linarith [hg.1])]
    unfold g; field_simp; ring
  apply hx.mpr
  refine (transverse_test q r z w hg.1).mpr ⟨hm,?_⟩
  rw [hk]
  push_cast
  linear_combination (div_eq_iff (sub_ne_zero.mpr hne)).mp he

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end

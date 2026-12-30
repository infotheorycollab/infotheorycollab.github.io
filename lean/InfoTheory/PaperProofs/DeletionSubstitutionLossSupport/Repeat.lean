import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Realizes

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation
open MeasureTheory ProbabilityTheory Real InfoTheory
variable {ι : Type} [Fintype ι]

open InnerProductSpace Shift
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem Realizes.combine {A B : Test ι} (x : ι → E)
    {a b : ℝ} (hab : a^2+b^2 = 1)
    (hA : Realizes A (fun i => a • x i)) (hB : Realizes B (fun i => b • x i)) :
    Realizes (product A B) x := by
  obtain ⟨S,hS,h1,hl⟩ := hA
  obtain ⟨T,hT,h2,hr⟩ := hB
  refine ⟨fun z => a • S z.1 + b • T z.2,?_,linear_noise hS hT h1 h2 hab,?_⟩
  · exact ((hS.comp measurable_fst).const_smul a).add ((hT.comp measurable_snd).const_smul b)
  · intro i z
    change A.L i z.1 * B.L i z.2 = _
    rw [hl,hr]
    simp only [likelihood,← exp_add,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    congr 1
    linear_combination -‖x i‖^2/2 * hab

theorem copies_realize (x : ι → E) (n : ℕ) :
    Realizes (copies (gaussian x) n) (fun i => √(n+1:ℝ) • x i) := by
  induction n with
  | zero => simpa [copies] using gaussian_realizes x
  | succ n ih =>
    rw [copies,Nat.cast_succ]
    let r := √((n:ℝ)+1+1)
    have hr : 0 < r := by unfold r; positivity
    have hh : (1/r)^2 + (√(n+1:ℝ)/r)^2 = 1 := by
      rw [div_pow,div_pow,← add_div,div_eq_iff (by positivity),Real.sq_sqrt (by positivity)]
      unfold r
      rw [Real.sq_sqrt (by positivity)]
      ring
    apply Realizes.combine _ hh
    · change Realizes (gaussian x) (fun i => (1/r) • r • x i)
      simp_rw [smul_smul,div_mul_cancel₀ _ hr.ne',one_smul]
      exact gaussian_realizes x
    · change Realizes _ (fun i => (√(n+1:ℝ)/r) • r • x i)
      simp_rw [smul_smul,div_mul_cancel₀ _ hr.ne']
      exact ih

noncomputable def weakSignal (n : ℕ) (x : ι → E) (i : ι) :=
  (√(n+1:ℝ))⁻¹ • x i

theorem copies_info (p : ProbDist ι) (x : ι → E) (n : ℕ) :
    info (copies (gaussian (weakSignal n x)) n) p = information p x := by
  have h := (copies_realize (weakSignal n x) n).eq_info p
  have he (i : ι) : √(n+1:ℝ) • weakSignal n x i = x i := by
    unfold weakSignal
    rw [smul_smul,mul_inv_cancel₀ (by positivity),one_smul]
  simp_rw [he] at h
  exact h

run_cmd do
  for result in #[``Realizes.combine, ``copies_realize, ``copies_info] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation

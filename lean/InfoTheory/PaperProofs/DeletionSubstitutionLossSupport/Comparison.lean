import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.TestChain

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation
open MeasureTheory ProbabilityTheory Real InfoTheory
variable {ι : Type} [Fintype ι]

noncomputable def cost (p : ProbDist ι) (e : ι → ℝ) := ∑ i, p.pmf i * e i

def Compares (A B : Test ι) (e : ι → ℝ) := ∀ p, info A p ≤ info B p + cost p e

theorem cost_const (p : ProbDist ι) (a : ℝ) : cost p (fun _ => a) = a := by
  rw [cost,← Finset.sum_mul,p.sum_one,one_mul]

theorem posterior_cost (A : Test ι) (p : ProbDist ι) (e : ι → ℝ) :
    Integrable (fun y => mass A p y * cost (posterior A p y) e) A.base ∧
    ∫ y, mass A p y * cost (posterior A p y) e ∂A.base = cost p e := by
  have he (y : A.Space) : mass A p y * cost (posterior A p y) e =
      ∑ i, (p.pmf i*e i)*A.L i y := by
    rw [cost,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [posterior]
    have h := mass_pos A p y
    field_simp
  have hi (i : ι) : Integrable (fun y => p.pmf i*e i*A.L i y) A.base :=
    (row_integrable A _).const_mul _
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  simp only [integral_const_mul,A.total,mul_one,cost]

variable {A B C D : Test ι} {e d : ι → ℝ}

theorem Compares.side (h : Compares B C e) (A : Test ι) :
    Compares (product A B) (product A C) e := by
  intro p
  rw [info_chain,info_chain,add_assoc]
  apply add_le_add_right
  obtain ⟨hi,he⟩ := posterior_cost A p e
  rw [← he,← integral_add (posterior_integrable A C p) hi]
  apply integral_mono (posterior_integrable A B p) ((posterior_integrable A C p).add hi)
  intro y
  simpa only [mul_add,Pi.add_apply] using mul_le_mul_of_nonneg_left
    (h (posterior A p y)) (mass_pos A p y).le

theorem Compares.pair (h : Compares A B e) (g : Compares C D d) :
    Compares (product A C) (product B D) (fun i => e i+d i) := by
  intro p
  have h1 := h.side C p
  rw [info_swap C A,info_swap C B] at h1
  have he : cost p (fun i => e i+d i) = cost p e + cost p d := by
    simp only [cost,mul_add,Finset.sum_add_distrib]
  rw [he]
  linarith [g.side B p]

noncomputable def copies (A : Test ι) : ℕ → Test ι
  | 0 => A
  | n+1 => product A (copies A n)

/-- The argument n counts additional independent copies after the first. -/
theorem Compares.copies (h : Compares A B e) (n : ℕ) :
    Compares (Observation.copies A n) (Observation.copies B n) (fun i => (n+1:ℝ)*e i) := by
  induction n with
  | zero => simpa [Observation.copies] using h
  | succ n ih =>
    rw [Observation.copies,Observation.copies]
    convert h.pair ih using 1
    funext i
    push_cast
    ring

run_cmd do
  for result in #[``cost_const, ``posterior_cost, ``Compares.side, ``Compares.pair, ``Compares.copies] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation

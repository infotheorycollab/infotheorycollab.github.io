import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.BinaryTest
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Physical

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation
open MeasureTheory ProbabilityTheory Real InfoTheory
variable {ι : Type} [Fintype ι]

abbrev Signs (ι : Type) := {s : ι → ℝ // ∀ i, |s i| = 1}

noncomputable def empty : Test ι where
  Space := Unit
  measurableSpace := inferInstance
  base := Measure.dirac ()
  prob := inferInstance
  L _ _ := 1
  pos _ _ := zero_lt_one
  meas _ := measurable_const
  total _ := by simp
  pair _ _ := Integrable.of_finite

noncomputable def sequence (f : Signs ι → Test ι) : List (Signs ι) → Test ι
  | [] => empty
  | s :: l => product (f s) (sequence f l)

theorem sequence_compare {f g : Signs ι → Test ι} {D : ℝ}
    (h : ∀ s, Compares (f s) (g s) (fun _ => D)) (l : List (Signs ι)) :
    Compares (sequence f l) (sequence g l) (fun _ => l.length * D) := by
  induction l with
  | nil => intro p; simp [sequence,cost]
  | cons s l ih =>
    rw [sequence,sequence]
    convert (h s).pair ih using 1
    funext i
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

noncomputable def bits {ρ : ℝ} (hρ : 0 ≤ ρ) (hl : ρ ≤ 1/2) (s : Signs ι) :=
  binary s.val s.property ρ hρ hl

noncomputable def noisy (ρ : ℝ) (s : Signs ι) := gaussian (fun i => ρ*s.val i)

theorem word_replacement {ρ : ℝ} (hρ : 0 ≤ ρ) (hl : ρ ≤ 1/2)
    (l : List (Signs ι)) (p : ProbDist ι) :
    |info (sequence (bits hρ hl) l) p - info (sequence (noisy ρ) l) p| ≤
      l.length * (22*ρ^4) := by
  have hs (s : Signs ι) (q : ProbDist ι) :
      |info (bits hρ hl s) q - info (noisy ρ s) q| ≤ 22*ρ^4 := by
    rw [bits,noisy,binary_info,gaussian_info]
    exact Shift.sign_replacement q s.val s.property hρ hl
  have hf (s : Signs ι) : Compares (bits hρ hl s) (noisy ρ s) (fun _ => 22*ρ^4) := by
    intro q
    rw [cost_const]
    linarith [(abs_le.mp (hs s q)).2]
  have hg (s : Signs ι) : Compares (noisy ρ s) (bits hρ hl s) (fun _ => 22*ρ^4) := by
    intro q
    rw [cost_const]
    linarith [(abs_le.mp (hs s q)).1]
  have h1 := sequence_compare hf l p
  have h2 := sequence_compare hg l p
  rw [cost_const] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- Arbitrary conditioning data may change both the finite prior and word length.
No uniform bound on the length is needed beyond its finite expectation. -/
theorem averaged_replacement {ρ : ℝ} (hρ : 0 ≤ ρ) (hl : ρ ≤ 1/2)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (l : Ω → List (Signs ι)) (p : Ω → ProbDist ι)
    (hi : Integrable (fun z => ((l z).length:ℝ)) μ)
    (hm : AEStronglyMeasurable (fun z =>
      info (sequence (bits hρ hl) (l z)) (p z) - info (sequence (noisy ρ) (l z)) (p z)) μ) :
    |∫ z, info (sequence (bits hρ hl) (l z)) (p z) - info (sequence (noisy ρ) (l z)) (p z) ∂μ| ≤
      (∫ z, ((l z).length:ℝ) ∂μ) * (22*ρ^4) := by
  have ht := hi.mul_const (22*ρ^4)
  have he := fun z => word_replacement hρ hl (l z) (p z)
  have hx := ht.mono' hm (Filter.Eventually.of_forall (fun z => by
    rw [Real.norm_eq_abs]; exact he z))
  apply abs_integral_le_integral_abs.trans
  exact (integral_mono hx.abs ht he).trans_eq (integral_mul_const _ _)

run_cmd do
  for result in #[``sequence_compare, ``word_replacement, ``averaged_replacement] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation

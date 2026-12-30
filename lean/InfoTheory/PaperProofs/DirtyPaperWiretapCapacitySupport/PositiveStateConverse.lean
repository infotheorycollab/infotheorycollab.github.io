import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BlockRegimeBound
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.OperationalConverse

/-! The positive-state scalar bound for operational weak secrecy and
rate equivocation on the actual randomized block codes. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

variable {n : ℕ} {P Q A B : ℝ}

/-- Finite-block information gap for the actual Bob and Eve outputs. -/
theorem GaussianWiretapBlockCode.positiveState_informationGap
    (hI : GuoShamaiVerdu2005FiniteVectorIMMSE) (c : GaussianWiretapBlockCode n P Q A B)
    (hn : 0 < n) (hP : 0 ≤ P) (hQ : 0 < Q) (hA : 0 < A) (hAB : A < B) :
    c.informationGap ≤ scalarValue P Q A B := by
  have hx : Measurable c.signal :=
    c.encode_measurable.comp (c.msg_measurable.prodMk (c.state_measurable.prodMk c.seed_measurable))
  have hfp : Measurable (fun p : Fin (c.extraMessages + 1) × (Fin n → ℝ) × c.Seed =>
      (p.1, c.encode p + p.2.1)) :=
    measurable_fst.prodMk (c.encode_measurable.add (measurable_fst.comp measurable_snd))
  unfold GaussianWiretapBlockCode.informationGap GaussianWiretapBlockCode.bobLaw
    GaussianWiretapBlockCode.eveLaw
  exact positiveState_outputInformation_le hI hn c.law.toMeasure c.msg_measurable
    c.state_measurable hx c.noiseY_measurable c.noiseZ_measurable c.msg_indep_state.symm
    (c.receiver_indep.comp hfp measurable_fst) (c.receiver_indep.comp hfp measurable_snd)
    c.state_gaussian c.noiseY_gaussian c.noiseZ_gaussian hP hQ hA hAB
    c.square_integrable c.average_power

/-- The positive-state operational equivocation upper bound in bits. -/
theorem positiveState_equivocationRate_le (hI : GuoShamaiVerdu2005FiniteVectorIMMSE)
    (c : ∀ n, GaussianWiretapBlockCode n P Q A B) (R Re : ℝ)
    (hP : 0 ≤ P) (hQ : 0 < Q) (hA : 0 < A) (hAB : A < B)
    (hRate : Tendsto (fun n => (c n).rate) atTop (𝓝 R))
    (herr : Tendsto (fun n => (c n).error) atTop (𝓝 0))
    (hRe : Re ≤ liminf (fun n => (c n).equivocation) atTop) :
    Re ≤ scalarValue P Q A B / Real.log 2 := by
  apply equivocationRate_le_of_informationGap c R Re _ hRate herr hRe
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  exact (c n).positiveState_informationGap hI hn hP hQ hA hAB

/-- The upper bound on a weakly secret rate under the actual block model. -/
theorem positiveState_weakRate_le (hI : GuoShamaiVerdu2005FiniteVectorIMMSE)
    (c : ∀ n, GaussianWiretapBlockCode n P Q A B) (R : ℝ)
    (hP : 0 ≤ P) (hQ : 0 < Q) (hA : 0 < A) (hAB : A < B)
    (hRate : ∀ᶠ n in atTop, R ≤ (c n).rate)
    (herr : Tendsto (fun n => (c n).error) atTop (𝓝 0))
    (hleak : Tendsto (fun n => (c n).leakage) atTop (𝓝 0)) :
    R ≤ scalarValue P Q A B / Real.log 2 := by
  apply weakRate_le_of_informationGap c R _ hRate herr hleak
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  exact (c n).positiveState_informationGap hI hn hP hQ hA hAB

open Lean in
run_cmd do
  for result in #[``GaussianWiretapBlockCode.positiveState_informationGap,
      ``positiveState_equivocationRate_le, ``positiveState_weakRate_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

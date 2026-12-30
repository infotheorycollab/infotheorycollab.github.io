import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.MaskInformation
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.WordComparison
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.PointLift
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open MeasureTheory ProbabilityTheory Real Filter Topology InfoTheory
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Empirical
variable {b n k m : ℕ} {δ s T q ρ : ℝ} {u : Fin b → ℝ}
abbrev Positions (b : ℕ) := EuclideanSpace ℝ (Fin b)
abbrev Joined (n b : ℕ) := Word n × Positions b
noncomputable section

/-- Coupling at the fixed survivor count. The full count-averaged error is
    taken only after comparing the two Gaussian experiments. -/
structure CountBridge (k : ℕ) (T : ℝ) (u : Fin b → ℝ) (Z : Word n → Positions b)
    (M : Measure (Joined n b)) : Prop where
  fst : M.fst = maskSlice n k
  snd : M.snd = Profile.bridge T u
  int : Integrable (fun z => maxError (Z z.1,z.2)) M

variable {Z : Word n → Positions b} {M : Measure (Joined n b)}

theorem CountBridge.prob (h : CountBridge k T u Z M) : IsProbabilityMeasure M :=
  ⟨by rw [← Measure.fst_univ,h.fst,measure_univ]⟩

theorem mask_coupling (p : Path) (hT : 0 < T) (u : Fin b → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc 0 T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ hq : p.q j ∈ Interior,
      ∃ C : ℕ → Measure (Joined (sites p T j) b),
      (∀ k ≤ sites p T j, CountBridge k T u (fun y => roundedVector y T (w p j) u) (C k)) ∧
      (∑ a, (masks hq (sites p T j)).pmf a *
        ∫ z, maxError (roundedVector z.1 T (w p j) u,z.2) ∂C (count a)) < ε := by
  filter_upwards [averaged_coupling p hT u hu hε,
    (physical_scales p).1.eventually (eventually_gt_atTop 0)] with j hc hw
  intro hq
  obtain ⟨C,hC,hh⟩ := hc hq
  have hX : Measurable (fun m : Word (sites p T j) => roundedVector m T (w p j) u) :=
    measurable_of_finite _
  have hl (k) (hk : k ≤ sites p T j) := lift_max (maskSlice (sites p T j) k) hX hX
    (C k) ((hC k hk).1.trans (sample_slice p hT u j k hk).symm) (hC k hk).2.2
    (δ := 0) (fun a => by simp [maxError])
  choose! D h1 h2 hi he using hl
  refine ⟨D,fun k hk => ⟨h1 k hk,(h2 k hk).trans (hC k hk).2.1,hi k hk⟩,?_⟩
  apply lt_of_le_of_lt _ hh
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    ((he _ (count_le a)).trans_eq (add_zero _)) ((masks hq _).nonneg a)

def repair (k : ℕ) (a : Word n) : Word n :=
  if count a = k then a else canonical n k

theorem repair_count (hk : k ≤ n) (a : Word n) : count (repair k a) = k := by
  unfold repair
  split
  · assumption
  · exact canonical_count hk

theorem repair_mean (hq : q ∈ Interior) (hk : k ≤ n) (f : Word n → ℝ) :
    (∑ a, (sampleMasks hq n k).pmf a * f (repair k a)) =
      ∑ a, (sampleMasks hq n k).pmf a * f a := by
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : count a = k <;> simp [repair,sampleMasks,hk,h]

theorem CountBridge.image (h : CountBridge k T u Z M) (hq : q ∈ Interior) (hk : k ≤ n) :
    FiniteImage M (sampleMasks hq n k) (fun z => repair k z.1) := by
  refine ⟨(measurable_of_finite (repair (n := n) k)).comp measurable_fst,?_⟩
  intro f
  have hp : MeasurePreserving Prod.fst M (maskSlice n k) := ⟨measurable_fst,h.fst⟩
  rw [← repair_mean hq hk f,← sampleMasks_integral hq hk,← hp.map_eq]
  exact (integral_map hp.measurable.aemeasurable
    (measurable_of_finite (fun a : Word n => f (repair k a))).aestronglyMeasurable).symm

theorem CountBridge.repaired (h : CountBridge k T u Z M) (hk : k ≤ n) :
    ∀ᵐ a ∂M, repair k a.1 = a.1 := by
  have hp : MeasurePreserving Prod.fst M (maskSlice n k) := ⟨measurable_fst,h.fst⟩
  apply hp.quasiMeasurePreserving.ae (p := fun a => repair k a = a)
  rw [ae_iff]
  simp only [maskSlice,Measure.smul_apply,Measure.finsetSum_apply,Measure.dirac_apply,
    Set.indicator_apply,Set.mem_setOf_eq,repair,count_perm,canonical_count hk]
  simp

end

run_cmd do
  for result in #[``CountBridge.prob, ``mask_coupling, ``repair_count, ``repair_mean, ``CountBridge.image, ``CountBridge.repaired] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation

import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.Testing
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Walsh spans: the projected chi-square ratio and the bound `R ≤ S ≤ ∑ (E_P χ_E)^2`. -/

namespace InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth

open Finset

variable {n : ℕ}

/-- The span of the Walsh characters indexed by a family of edge sets. -/
noncomputable def walshSpan (𝓔 : Finset (Finset (Edge n))) : Submodule ℝ (GraphSample n → ℝ) :=
  Submodule.span ℝ (walshCharacter '' (𝓔 : Set (Finset (Edge n))))

/-- The null-only (projected chi-square) ratio of one statistic. -/
noncomputable def chiRatio (P Q : ProbDist (GraphSample n)) (f : GraphSample n → ℝ) : ℝ :=
  (meanGap P Q f)^2 / graphVariance Q f

/-- The projected chi-square divergence `S(F)` of a subspace, with `sup ∅ = 0`. -/
noncomputable def chiSubspace (P Q : ProbDist (GraphSample n))
    (F : Submodule ℝ (GraphSample n → ℝ)) : ℝ :=
  sSup {r | ∃ f ∈ F, (¬ ∃ c : ℝ, f = fun _ => c) ∧ chiRatio P Q f = r}

/-- The sum of squared planted Walsh means over the nonempty members of a family. -/
noncomputable def walshMass (P : ProbDist (GraphSample n)) (𝓔 : Finset (Finset (Edge n))) : ℝ :=
  ∑ E ∈ 𝓔.erase ∅, graphMean P (walshCharacter E) ^ 2

theorem graphMean_lincomb {ι : Type*} (P : ProbDist (GraphSample n)) (s : Finset ι)
    (c : ι → ℝ) (g : ι → GraphSample n → ℝ) :
    graphMean P (fun G => ∑ i ∈ s, c i * g i G) = ∑ i ∈ s, c i * graphMean P (g i) := by
  simp only [graphMean, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun G _ => by ring

theorem graphMean_const (P : ProbDist (GraphSample n)) (c : ℝ) :
    graphMean P (fun _ => c) = c := by
  simp [graphMean, ← sum_mul, P.sum_one]

theorem graphVariance_eq (P : ProbDist (GraphSample n)) (f : GraphSample n → ℝ) :
    graphVariance P f = graphMean P (fun G => f G ^ 2) - graphMean P f ^ 2 := by
  have e1 : graphVariance P f = ∑ G, (P.pmf G * f G ^ 2 - 2 * graphMean P f * (P.pmf G * f G) +
      graphMean P f ^ 2 * P.pmf G) := by
    show ∑ G, P.pmf G * (f G - graphMean P f) ^ 2 = _
    exact sum_congr rfl fun G _ => by ring
  rw [e1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, P.sum_one]
  simp only [graphMean]
  ring

theorem graphVariance_nonneg (P : ProbDist (GraphSample n)) (f : GraphSample n → ℝ) :
    0 ≤ graphVariance P f :=
  sum_nonneg fun G _ => mul_nonneg (P.nonneg G) (sq_nonneg _)

/-- A statistic with zero null variance is constant. -/
theorem null_variance_pos {f : GraphSample n → ℝ} (hf : ¬ ∃ c : ℝ, f = fun _ => c) :
    0 < graphVariance (nullGraphLaw n) f := by
  rcases (graphVariance_nonneg (nullGraphLaw n) f).lt_or_eq with h | h
  · exact h
  · exfalso
    apply hf
    refine ⟨graphMean (nullGraphLaw n) f, funext fun G => ?_⟩
    have hz := (sum_eq_zero_iff_of_nonneg (fun G _ => mul_nonneg ((nullGraphLaw n).nonneg G)
      (sq_nonneg _))).1 h.symm G (mem_univ G)
    have hp : (nullGraphLaw n).pmf G ≠ 0 := by
      simp only [nullGraphLaw, ProbDist.uniform]
      have : (0:ℝ) < Fintype.card (GraphSample n) := by exact_mod_cast Fintype.card_pos
      positivity
    rcases mul_eq_zero.1 hz with h0 | h0
    · exact (hp h0).elim
    · exact sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0)

private theorem sum_split_empty (s : Finset (Finset (Edge n))) (g : Finset (Edge n) → ℝ) :
    ∑ E ∈ s, g E = ∑ E ∈ s.erase ∅, g E + if ∅ ∈ s then g ∅ else 0 := by
  split_ifs with h
  · rw [sum_erase_add _ _ h]
  · rw [erase_eq_of_notMem h, add_zero]

private theorem walshCharacter_empty (G : GraphSample n) : walshCharacter ∅ G = 1 := by
  simp [walshCharacter]

/-- Moments of a finite Walsh combination under the null law and any law. -/
theorem walsh_comb_moments (P : ProbDist (GraphSample n)) (s : Finset (Finset (Edge n)))
    (c : Finset (Edge n) → ℝ) :
    let f : GraphSample n → ℝ := fun G => ∑ E ∈ s, c E * walshCharacter E G
    meanGap P (nullGraphLaw n) f = ∑ E ∈ s.erase ∅, c E * graphMean P (walshCharacter E) ∧
    graphVariance (nullGraphLaw n) f = ∑ E ∈ s.erase ∅, c E ^ 2 := by
  intro f
  have hP : graphMean P f = ∑ E ∈ s, c E * graphMean P (walshCharacter E) :=
    graphMean_lincomb P s c walshCharacter
  have hQ : graphMean (nullGraphLaw n) f = if ∅ ∈ s then c ∅ else 0 := by
    rw [graphMean_lincomb, sum_split_empty]
    simp_rw [null_walsh_mean]
    rw [sum_eq_zero fun E hE => by simp [(mem_erase.1 hE).1]]
    simp
  have hP0 : graphMean P (walshCharacter ∅) = 1 := by
    simp_rw [graphMean, walshCharacter_empty, mul_one, P.sum_one]
  have hsq : graphMean (nullGraphLaw n) (fun G => f G ^ 2) = ∑ E ∈ s, c E ^ 2 := by
    have : (fun G => f G ^ 2) = fun G => ∑ E ∈ s, c E *
        (∑ F ∈ s, c F * (walshCharacter E G * walshCharacter F G)) := by
      funext G
      simp only [f, sq, sum_mul_sum]
      refine sum_congr rfl fun E _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun F _ => by ring
    rw [this, graphMean_lincomb]
    refine sum_congr rfl fun E hE => ?_
    rw [graphMean_lincomb]
    simp_rw [null_walsh_orthogonal]
    simp [hE, sq]
  refine ⟨?_, ?_⟩
  · rw [meanGap, hP, hQ, sum_split_empty]
    split_ifs <;> simp [hP0]
  · rw [graphVariance_eq, hsq, hQ, sum_split_empty]
    split_ifs <;> ring

/-- Every member of a Walsh span is a finite combination of its characters. -/
theorem mem_walshSpan {𝓔 : Finset (Finset (Edge n))} {f : GraphSample n → ℝ}
    (hf : f ∈ walshSpan 𝓔) :
    ∃ s ⊆ 𝓔, ∃ c : Finset (Edge n) → ℝ, f = fun G => ∑ E ∈ s, c E * walshCharacter E G := by
  classical
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1 hf
  refine ⟨l.support, fun E hE => by simpa using hl hE, l, funext fun G => ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
  rfl

/-- Cauchy–Schwarz: one nonconstant statistic in a Walsh span has chi ratio at most the mass. -/
theorem chiRatio_le_mass (P : ProbDist (GraphSample n)) {𝓔 : Finset (Finset (Edge n))}
    {f : GraphSample n → ℝ} (hf : f ∈ walshSpan 𝓔) :
    chiRatio P (nullGraphLaw n) f ≤ walshMass P 𝓔 := by
  obtain ⟨s, hs, c, rfl⟩ := mem_walshSpan hf
  obtain ⟨hgap, hvar⟩ := walsh_comb_moments P s c
  have hmass : ∑ E ∈ s.erase ∅, graphMean P (walshCharacter E) ^ 2 ≤ walshMass P 𝓔 :=
    sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ hs) fun _ _ _ => sq_nonneg _
  have hcs := sum_mul_sq_le_sq_mul_sq (s.erase ∅) c (fun E => graphMean P (walshCharacter E))
  rw [chiRatio, hgap, hvar]
  rcases (sum_nonneg fun E (_ : E ∈ s.erase ∅) => sq_nonneg (c E)).lt_or_eq with hv | hv
  · rw [div_le_iff₀ hv]
    calc _ ≤ _ := hcs
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hmass hv.le
  · rw [← hv, div_zero]
    exact sum_nonneg fun _ _ => sq_nonneg _

theorem momentRatio_le_chiRatio (P : ProbDist (GraphSample n)) {f : GraphSample n → ℝ}
    (hf : ¬ ∃ c : ℝ, f = fun _ => c) :
    momentRatio P (nullGraphLaw n) f ≤ chiRatio P (nullGraphLaw n) f :=
  div_le_div_of_nonneg_left (sq_nonneg _) (null_variance_pos hf) (le_max_left _ _)

theorem walshMass_nonneg (P : ProbDist (GraphSample n)) (𝓔 : Finset (Finset (Edge n))) :
    0 ≤ walshMass P 𝓔 := sum_nonneg fun _ _ => sq_nonneg _

/-- `S(F) ≤ ∑_{E ≠ ∅} (E_P χ_E)^2` for a Walsh span. -/
theorem chiSubspace_le_mass (P : ProbDist (GraphSample n)) (𝓔 : Finset (Finset (Edge n))) :
    chiSubspace P (nullGraphLaw n) (walshSpan 𝓔) ≤ walshMass P 𝓔 := by
  apply Real.sSup_le _ (walshMass_nonneg P 𝓔)
  rintro r ⟨f, hf, -, rfl⟩
  exact chiRatio_le_mass P hf

theorem chiSubspace_nonneg (P : ProbDist (GraphSample n)) (𝓔 : Finset (Finset (Edge n))) :
    0 ≤ chiSubspace P (nullGraphLaw n) (walshSpan 𝓔) := by
  apply Real.sSup_nonneg
  rintro r ⟨f, -, -, rfl⟩
  exact div_nonneg (sq_nonneg _) (graphVariance_nonneg _ _)

/-- `R(F) ≤ S(F)` for a Walsh span. -/
theorem subspaceRatio_le_chiSubspace (P : ProbDist (GraphSample n))
    (𝓔 : Finset (Finset (Edge n))) :
    subspaceRatio P (nullGraphLaw n) (walshSpan 𝓔) ≤ chiSubspace P (nullGraphLaw n) (walshSpan 𝓔) := by
  apply Real.sSup_le _ (chiSubspace_nonneg P 𝓔)
  rintro r ⟨f, hf, hc, rfl⟩
  refine (momentRatio_le_chiRatio P hc).trans (le_csSup ⟨walshMass P 𝓔, ?_⟩ ⟨f, hf, hc, rfl⟩)
  rintro r ⟨g, hg, -, rfl⟩
  exact chiRatio_le_mass P hg

/-- Any nonconstant member of a Walsh span bounds its moment-separation ratio from below. -/
theorem momentRatio_le_subspaceRatio (P : ProbDist (GraphSample n)) {𝓔 : Finset (Finset (Edge n))}
    {f : GraphSample n → ℝ} (hf : f ∈ walshSpan 𝓔) (hc : ¬ ∃ c : ℝ, f = fun _ => c) :
    momentRatio P (nullGraphLaw n) f ≤ subspaceRatio P (nullGraphLaw n) (walshSpan 𝓔) := by
  refine le_csSup ⟨walshMass P 𝓔, ?_⟩ ⟨f, hf, hc, rfl⟩
  rintro r ⟨g, hg, hgc, rfl⟩
  exact (momentRatio_le_chiRatio P hgc).trans (chiRatio_le_mass P hg)

end InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth

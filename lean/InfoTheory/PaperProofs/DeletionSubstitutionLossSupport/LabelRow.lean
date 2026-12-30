import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LabelGain
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.OutputComparison
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open InfoTheory Real MeasureTheory ProbabilityTheory Filter Topology Shift Translation
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open scoped BoundedContinuousFunction
variable {ι α J : Type} [Fintype ι] [Fintype α] [Fintype J] [DecidableEq J]
variable {k n : ℕ} {H m ρ R D e ε q T B : ℝ} {b : J → Test}
variable {U : Set (ProbabilityMeasure (EuclideanSpace ℝ J))}
noncomputable section

theorem label_row (hr : ρ ∈ Interior) (hR : 0 ≤ R) (he : 0 ≤ e) (hε : 0 < ε)
    (x : EuclideanSpace ℝ J) (g : EuclideanSpace ℝ J → ℝ)
    (hg : ∀ y, |g y| ≤ D) (hl : ∀ y z, g y - g z ≤ R*‖y-z‖)
    (ht : ∀ μ ∈ U, (∫ z, g (x+z) ∂stdGaussian _) ≤
        (∫ z, g (x+z) ∂(μ : Measure (EuclideanSpace ℝ J))) + ε)
    (hu : trusted U b H m ρ k ∨ 2*D ≤ e) (w : Word k) :
    (∫ z, g (x+z) ∂stdGaussian _) ≤
      (∑ y, (Translation.row hr w).pmf y * g (rawStat b H m ρ y)) +
      R*‖x-meanStat b H m ρ w‖ + ε + e := by
  rcases hu with ⟨h,hw,_⟩|hu
  · have hi : (∑ y, (Translation.row hr w).pmf y * g (rawStat b H m ρ y)) =
        ∫ z, g (meanStat b H m ρ w+z) ∂biasLaw b H m ρ (flips w h) := by
      unfold biasLaw
      rw [image_integral]
      apply Finset.sum_congr rfl
      intro y _
      rw [raw_identity b H m h w y,Observation.row_weight]
    rw [hi]
    have ha := shift_change (b := b) (H := H) (m := m) (ρ := ρ) (flips w h) g hl x
      (meanStat b H m ρ w)
    unfold biasLaw at *
    linarith [ht _ (hw w)]
  have hh := norm_integral_le_of_norm_le_const (μ := stdGaussian (EuclideanSpace ℝ J))
    (f := fun y => g (x+y)) (C := D)
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hg _)
  rw [Real.norm_eq_abs] at hh
  have hi : -D ≤ ∑ y, (Translation.row hr w).pmf y * g (rawStat b H m ρ y) := by
    have hs := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
      mul_le_mul_of_nonneg_left (abs_le.mp (hg (rawStat b H m ρ y))).1
        ((Translation.row hr w).nonneg y)
    rwa [← Finset.sum_mul,ProbDist.sum_one,one_mul] at hs
  have hv : (∫ y, g (x+y) ∂stdGaussian _) ≤ D := (le_abs_self _).trans (by simpa using hh)
  linarith [mul_nonneg hR (norm_nonneg (x-meanStat b H m ρ w))]

theorem label_limit (p : Path) (hT : 0 < T) (hB : 0 < B)
    (hb : ∀ i, Regular (b i) T B) (hn : testNoise b = Profile.normalLaw _)
    (P : ProbDist ι) (x : ι → EuclideanSpace ℝ J) (hx : ∀ i, ‖x i‖ ≤ R)
    (hR : 0 ≤ R) (hε : 0 < ε) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ j in atTop, ∀ (hr : p.ρ j ∈ Interior) (i : ι) (k : ℕ) (w : Word k),
      (∫ z, labelScore P x ε i (x i+z) ∂stdGaussian _) ≤
        (∑ y, (Translation.row hr w).pmf y *
          labelScore P x ε i (rawStat b (timeMesh p T j) (lagMesh p j) (p.ρ j) y)) +
        2*R*‖x i-meanStat b (timeMesh p T j) (lagMesh p j) (p.ρ j) w‖ + ε + outlier p T c j k := by
  let G (i : ι) (j : ℕ) := ∀ (hr : p.ρ j ∈ Interior) (k : ℕ) (w : Word k),
      (∫ z, labelScore P x ε i (x i+z) ∂stdGaussian _) ≤
        (∑ y, (Translation.row hr w).pmf y *
          labelScore P x ε i (rawStat b (timeMesh p T j) (lagMesh p j) (p.ρ j) y)) +
        2*R*‖x i-meanStat b (timeMesh p T j) (lagMesh p j) (p.ρ j) w‖ + ε + outlier p T c j k
  suffices h : ∀ i, ∀ᶠ j in atTop, G i j by
    filter_upwards [eventually_all.mpr h] with j hj hr i
    exact hj i hr
  intro i
  let f : EuclideanSpace ℝ J →ᵇ ℝ :=
    (labelTest P x ε i).compContinuous ⟨fun z => x i+z,continuous_const.add continuous_id⟩
  let V := {μ : ProbabilityMeasure (EuclideanSpace ℝ J) |
    (∫ z, f z ∂stdGaussian _) ≤ (∫ z, f z ∂(μ : Measure (EuclideanSpace ℝ J))) + ε}
  have hV : V ∈ 𝓝 (testNoise b) := by
    rw [hn]
    have hh := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).tendsto
      (Profile.normalLaw _)
    exact (hh.eventually (lt_mem_nhds (sub_lt_self _ hε))).mono fun μ hμ =>
      sub_le_iff_le_add.mp hμ.le
  let W (j k : ℕ) := trusted V b (timeMesh p T j) (lagMesh p j) (p.ρ j) k
  have hW : ∀ k : ℕ → ℕ,
      Tendsto (fun j => (k j:ℝ)/((sites p T j:ℝ)*p.q j)) atTop (𝓝 1) →
        ∀ᶠ j in atTop, W j (k j) := fun k hk => lemma_tests p hT hB k hk hb hV
  filter_upwards [typical_outlier p hT W hW hc
    (show 0 ≤ 2*(|log ε|+|log (P.pmf i)|) by positivity)] with j hj
  intro hr k w
  exact label_row hr (by positivity : 0 ≤ 2*R) (mul_nonneg hc.le (sq_nonneg _)) hε (x i)
    (labelScore P x ε i) (label_bound P x ε i) (label_lip P x ε hx i)
    (fun _ h => h) (hj k) w

end

run_cmd do
  for result in #[``label_row, ``label_limit] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic

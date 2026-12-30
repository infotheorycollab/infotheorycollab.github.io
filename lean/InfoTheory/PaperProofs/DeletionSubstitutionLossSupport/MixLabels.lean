import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LabelRow
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.MixEnergy
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open InfoTheory Real MeasureTheory ProbabilityTheory Filter Topology Shift Translation
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open scoped BoundedContinuousFunction
variable {ι α J : Type} [Fintype ι] [Fintype α] [Fintype J] [DecidableEq J]
variable {k n : ℕ} {H m ρ R D e ε q T B : ℝ} {b : J → Test}
variable {U : Set (ProbabilityMeasure (EuclideanSpace ℝ J))}
noncomputable section

theorem mix_label_row (hr : ρ ∈ Interior) (P : ProbDist ι) (x : ι → EuclideanSpace ℝ J)
    (hε : 0 < ε) (Q : ι → ProbDist α) (f : ι → α → Word k)
    (hg : ∀ i (w : Word k), (∫ z, labelScore P x ε i (x i+z) ∂stdGaussian _) ≤
        (∑ y, (Translation.row hr w).pmf y * labelScore P x ε i (rawStat b H m ρ y)) +
        2*R*‖x i-meanStat b H m ρ w‖ + ε + e) :
    energyAt hr (coupled P Q) (Function.uncurry f) + information P x ≤
      (∑ i, P.pmf i * energyAt hr (Q i) (f i)) +
      2*R * (∑ i, P.pmf i * ∑ z, (Q i).pmf z * ‖x i-meanStat b H m ρ (f i z)‖) + 2*ε + e := by
  let g (i : ι) (y : Word k) := labelScore P x ε i (rawStat b H m ρ y)
  have hm := mix_energy hr P Q f g (fun y => label_normalization P x hε _)
  have h (i) : (∫ z, labelScore P x ε i (x i+z) ∂stdGaussian _) ≤
      (∑ y, (Observation.effective hr (Q i) (f i)).pmf y * g i y) +
      2*R*(∑ z, (Q i).pmf z * ‖x i-meanStat b H m ρ (f i z)‖) + ε + e := by
    have hi := Finset.sum_le_sum (s := Finset.univ) fun z _ =>
      mul_le_mul_of_nonneg_left (hg i (f i z)) ((Q i).nonneg z)
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,ProbDist.sum_one,one_mul,
      mul_left_comm ((Q i).pmf _) (2*R),← Finset.mul_sum] at hi
    refine hi.trans (le_of_eq ?_)
    simp only [Observation.effective,g,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  have h' := (label_gain P x ε).trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (P.nonneg i))
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,ProbDist.sum_one,one_mul,
    mul_left_comm (P.pmf _) (2*R),← Finset.mul_sum] at h'
  linarith only [h',hm]

def labelError (b : J → Test) (H m ρ : ℝ) (hq : q ∈ Interior) (P : ProbDist ι)
    (x : ι → EuclideanSpace ℝ J) (Q : ι → ProbDist α) (f : ι → α → Word n) :=
  ∑ i, P.pmf i * ∑ u, (masks hq n).pmf u * ∑ z, (Q i).pmf z *
    ‖x i-meanStat b H m ρ (extract u (f i z))‖

theorem weighted_swap (P : ProbDist ι) (D : ProbDist α) (g : ι → α → ℝ) :
    ∑ i, P.pmf i * ∑ u, D.pmf u * g i u = ∑ u, D.pmf u * ∑ i, P.pmf i * g i u := by
  simp only [Finset.mul_sum,mul_left_comm (P.pmf _) (D.pmf _)]
  rw [Finset.sum_comm]

theorem mix_labels (p : Path) (hT : 0 < T) (hB : 0 < B)
    (hb : ∀ i, Regular (b i) T B) (hn : testNoise b = Profile.normalLaw _)
    (P : ProbDist ι) (x : ι → EuclideanSpace ℝ J) (hx : ∀ i, ‖x i‖ ≤ R)
    (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (hr : p.ρ j ∈ Interior) (hq : p.q j ∈ Interior)
      {A : Type} [Fintype A] (Q : ι → ProbDist A) (f : ι → A → Word (sites p T j)),
    avgEnergy hr hq (coupled P Q) (Function.uncurry f) + information P x ≤
      (∑ i, P.pmf i * avgEnergy hr hq (Q i) (f i)) +
      2*R*labelError b (timeMesh p T j) (lagMesh p j) (p.ρ j) hq P x Q f + ε := by
  let c := ε/3/(2*T)
  have hc : 0 < c := by unfold c; positivity
  have he : 0 < ε/3 := by positivity
  filter_upwards [label_limit p hT hB hb hn P x hx hR he hc,
    outlier_mean p hT hc] with j hj hm
  intro hr hq A _ Q f
  let D := masks hq (sites p T j)
  have h := Finset.sum_le_sum (s := Finset.univ) fun u _ =>
    mul_le_mul_of_nonneg_left (mix_label_row hr P x he Q
      (fun i => retained u (f i)) (fun i => hj hr i (count u))) (D.nonneg u)
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,ProbDist.sum_one,one_mul,
    mul_left_comm (D.pmf _) (2*R),← Finset.mul_sum] at h
  have hu := hm hq
  rw [show c*(2*T) = ε/3 by unfold c; field_simp] at hu
  refine h.trans ?_
  simp only [avgEnergy,labelError]
  rw [weighted_swap D P (fun u i => energyAt hr (Q i) (retained u (f i))),
    weighted_swap D P (fun u i => ∑ z, (Q i).pmf z *
      ‖x i-meanStat b (timeMesh p T j) (lagMesh p j) (p.ρ j) (retained u (f i) z)‖)]
  unfold D retained
  linarith

end

run_cmd do
  for result in #[``mix_label_row, ``mix_labels] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic

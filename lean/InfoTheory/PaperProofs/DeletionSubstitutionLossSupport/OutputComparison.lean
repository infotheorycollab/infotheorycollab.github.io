import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RowCertificate
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.AtomicDivergence
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Outlier
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open MeasureTheory ProbabilityTheory Real InfoTheory Filter Topology Translation
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open TopologicalSpace
variable {J : Type} [Fintype J] [DecidableEq J]
variable {A : Type} {x : A → EuclideanSpace ℝ J}
variable {n k : ℕ} {ρ q R ε T B : ℝ} {b : J → Test} {H m : ℝ}
noncomputable section

theorem row_budget (hr : ρ ∈ Interior) (hq : q ∈ Interior)
    (P : ProbDist (Word n)) (a : Word n × Word n → A)
    (g : EuclideanSpace ℝ J → ℝ) (e : ℕ → ℝ)
    (hf : ∀ k, ∃ f : Word k → ℝ, ∀ w : Word k, ∀ z,
      (∫ y, g (x z+y) ∂stdGaussian _) - (∫ y, exp (g y) ∂stdGaussian _) + 1 ≤
        (∑ y, (Translation.row hr w).pmf y * normScore f y) +
          R*‖x z-meanStat b H m ρ w‖ + 2*ε + e k) :
    (∑ i, (P.prod (masks hq n)).pmf i * (∫ y, g (x (a i)+y) ∂stdGaussian _)) -
      (∫ y, exp (g y) ∂stdGaussian _) + 1 ≤
      outputCost hr hq P + R * (∑ i, (P.prod (masks hq n)).pmf i *
        ‖x (a i)-meanStat b H m ρ (extract i.2 i.1)‖) + 2*ε +
        ∑ u, (masks hq n).pmf u * e (count u) := by
  choose f h using hf
  let Q := P.prod (masks hq n)
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => mul_le_mul_of_nonneg_left
    (h (count i.2) (extract i.2 i.1) (a i)) (Q.nonneg i)
  simp only [mul_add,mul_sub,mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    mul_left_comm (Q.pmf _) R,← Finset.mul_sum,← Finset.sum_mul,Q.sum_one,one_mul] at hh
  have ho : (∑ i, Q.pmf i * ∑ y, (Translation.row hr (extract i.2 i.1)).pmf y *
      normScore (f (count i.2)) y) ≤ outputCost hr hq P := by
    rw [Fintype.sum_prod_type]
    simpa only [Q,ProbDist.prod,mul_assoc,Finset.mul_sum] using output_test hr hq P f
  have he : (∑ i, Q.pmf i * e (count i.2)) = ∑ u, (masks hq n).pmf u * e (count u) := by
    rw [Fintype.sum_prod_type]
    simp only [Q,ProbDist.prod,mul_assoc,← Finset.mul_sum,← Finset.sum_mul,P.sum_one,one_mul]
  rw [he] at hh
  exact hh.trans (by gcongr)

variable [TopologicalSpace A] [MetrizableSpace A] [CompactSpace A]
  [MeasurableSpace A] [BorelSpace A]

theorem output_comparison (p : Path) (hT : 0 < T) (hB : 0 < B)
    (hb : ∀ i, Regular (b i) T B) (hn : testNoise b = Profile.normalLaw _)
    (hx : Continuous x) (hrx : ∀ i, ‖x i‖ ≤ R) (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (hr : p.ρ j ∈ Interior) (hq : p.q j ∈ Interior)
      (P : ProbDist (Word (sites p T j))) (a : Word (sites p T j) × Word (sites p T j) → A),
    Shift.divergence (P.prod (masks hq (sites p T j))) (x ∘ a) ≤ outputCost hr hq P +
      R * (∑ i, (P.prod (masks hq (sites p T j))).pmf i *
        ‖x (a i)-meanStat b (timeMesh p T j) (lagMesh p j) (p.ρ j) (extract i.2 i.1)‖) + ε := by
  have he' : 0 < ε/4 := by positivity
  obtain ⟨D,hD,U,hU,hu⟩ := Profile.gaussian_certificates hx hrx he'
  rw [← hn] at hU
  let G (j k : ℕ) := trusted U b (timeMesh p T j) (lagMesh p j) (p.ρ j) k
  have hG : ∀ k : ℕ → ℕ,
      Tendsto (fun j => (k j:ℝ)/((sites p T j:ℝ)*p.q j)) atTop (𝓝 1) →
        ∀ᶠ j in atTop, G j (k j) := fun k hk => lemma_tests p hT hB k hk hb hU
  let c := ε/4/(2*T)
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [typical_outlier p hT G hG hc (show 0 ≤ D+1 by linarith),
    outlier_mean p hT hc] with j hj hm
  intro hr hq P a
  obtain ⟨g,hg,hl,hd,ht⟩ := hu (Profile.atomLaw (P.prod (masks hq _)) a)
  have hh := row_budget hr hq P a g (outlier p T c j)
    (fun k => row_certificate hr hR he'
      (show 0 ≤ outlier p T c j k from mul_nonneg hc.le (sq_nonneg _)) g hg hl ht (hj k))
  rw [Profile.atom_divergence, Profile.atom_integral] at hd
  have hv := hm hq
  rw [show c*(2*T) = ε/4 by unfold c; field_simp] at hv
  linarith

end

run_cmd do
  for result in #[``row_budget, ``output_comparison] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic

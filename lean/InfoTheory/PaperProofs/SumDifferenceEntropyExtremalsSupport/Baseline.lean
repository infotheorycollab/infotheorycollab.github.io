import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.RightBound
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Denominator
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Ratio
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

theorem positive_minus (q : Weight) (hq : 0 < q.val) (hsmall : q.val ≤ 87/1000)
    {R : GroupPMF G} (hr : R.HasFiniteEntropy) (hz : R.pmf 0 = 0) :
    0 < minus (spike q R) := by
  have hf : 0 < F q := by
    have hb := (le_div_iff₀ hq).mp (right_bound q hq hsmall)
    linarith only [hb,hq,mul_nonneg (sq_nonneg q.val) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  have h := tail_decomposition q hr hz
  rw [h.1]
  have ht := mul_nonneg hq.le (sub_nonneg.mpr q.property.2)
  linarith only [hf,mul_nonneg ht R.entropy_nonneg,mul_nonneg (sq_nonneg q.val)
    (minus_nonneg hr),mul_nonneg ht (J_bounds hr).1,h.2.2.1.1]

theorem baseline [Nontrivial G] :
    ∃ P : GroupPMF G, P.HasFiniteEntropy ∧ 0 < minus P ∧ (1:ℝ) = rho P := by
  obtain ⟨a,ha⟩ := exists_ne (0:G)
  let R := mix half (dirac a) (dirac (-a))
  have hf (x : G) : (dirac x).HasFiniteEntropy := by
    refine summable_of_ne_finset_zero (s := {x}) ?_
    intro y hy
    simp only [Finset.mem_singleton] at hy
    simp [dirac,hy,entTerm_zero]
  have hr : R.HasFiniteEntropy := mix_finite half (hf a) (hf (-a))
  have hz : R.pmf 0 = 0 := by simp [R,mix,dirac,Ne.symm ha,ha]
  have hs : reflect R = R := by
    apply GroupPMF.ext
    intro x
    simp only [R,reflect,mix,half,dirac,neg_eq_iff_eq_neg,neg_inj,neg_neg]
    ring
  let q : Weight := ⟨1/100, by constructor <;> norm_num⟩
  have hm := positive_minus q (by norm_num [q]) (by norm_num [q]) hr hz
  refine ⟨spike q R,mix_finite q origin_finite hr,hm,?_⟩
  have he : plus (spike q R) = minus (spike q R) := by
    unfold plus minus
    rw [reflect_spike,hs]
  rw [rho,he,div_self hm.ne']

theorem ratios_eq [Nontrivial G] :
    ratios G = {r | ∃ P : GroupPMF G, P.HasFiniteEntropy ∧ 0 < minus P ∧ r = rho P} :=
  Set.insert_eq_of_mem baseline

open Lean in
run_cmd do
  for n in #[``positive_minus, ``baseline, ``ratios_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end

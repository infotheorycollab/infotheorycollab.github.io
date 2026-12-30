import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.CrossEntropy
import Mathlib.Analysis.SpecificLimits.Basic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

def geometric (μ : ℝ) (z : ℤ) := (μ/(1+μ))^z.toNat / (1+μ)

def geomEntropy (μ : ℝ) := (1+μ)*log (1+μ) - μ*log μ

theorem geom_mass {μ : ℝ} (h : 0 < μ) (S : Finset ℤ) (hs : ∀ x ∈ S, 0 ≤ x) :
    ∑ z ∈ S, geometric μ z ≤ 1 := by
  let r := μ/(1+μ)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hm := hasSum_geometric_of_lt_one hr.le hr'
  have hu := hm.summable.sum_le_tsum (S.image Int.toNat) (fun i _ => pow_nonneg hr.le i)
  rw [hm.tsum_eq,Finset.sum_image] at hu
  · have he : (1-r)⁻¹ = 1+μ := by
      unfold r
      rw [← one_div,div_eq_iff (by unfold r at hr'; linarith)]
      field_simp
      ring
    unfold geometric
    rw [← Finset.sum_div,div_le_iff₀ (by positivity),one_mul]
    exact hu.trans_eq he
  intro x hx y hy he
  have h₁ := hs x hx
  have h₂ := hs y hy
  omega

theorem geom_bound {μ : ℝ} (h : 0 < μ) {S : Finset ℤ} (hs : ∀ x ∈ S, 0 ≤ x)
    {P : GroupPMF ℤ} (hp : P.support ⊆ (S : Set ℤ))
    (he : ∑ z ∈ S, P.pmf z * (z:ℝ) = μ) : P.entropy ≤ geomEntropy μ := by
  have hz (z) (hn : z ∉ S) := P.pmf_eq_zero_of_not_mem_support (fun hx => hn (hp hx))
  have hu := P.tsum_one
  rw [tsum_eq_sum hz] at hu
  rw [entropy_eq_finset_sum _ hz]
  have hh (z : ℤ) (h₁ : z ∈ S) : entTerm (P.pmf z) ≤ geometric μ z - P.pmf z +
      P.pmf z * log (1+μ) - P.pmf z * (z:ℝ) * (log μ - log (1+μ)) := by
    apply (tangent (P.nonneg z) (show 0 < geometric μ z by unfold geometric; positivity)).trans
    rw [geometric,log_div (by positivity) (by positivity),log_pow,
      log_div h.ne' (by positivity),← Int.cast_natCast,Int.toNat_of_nonneg (hs z h₁)]
    exact le_of_eq (by ring)
  have h₂ := Finset.sum_le_sum hh
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul,← Finset.sum_mul,hu,he] at h₂
  unfold geomEntropy
  linarith only [h₂,geom_mass h S hs]

open Lean in
run_cmd do
  for n in #[``geometric, ``geomEntropy, ``geom_mass, ``geom_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end

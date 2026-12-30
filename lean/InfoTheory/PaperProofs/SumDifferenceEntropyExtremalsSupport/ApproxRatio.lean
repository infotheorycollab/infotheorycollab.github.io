import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Density
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Infimum
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Baseline
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.IntegerRates
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

open Filter
open scoped Topology

theorem opposite_nonneg (s : Bool) : 0 ≤ opposite s := by
  cases s
  · change 0 ≤ sInf (ratios ℤ)
    refine le_csInf ⟨1,Set.mem_insert _ _⟩ ?_
    intro r hr
    rw [ratios_eq] at hr
    obtain ⟨P,hp,hd,rfl⟩ := hr
    exact div_nonneg (sub_nonneg.mpr (entropy_conv_ge_left _ _ hp hp)) hd.le
  exact div_nonneg zero_le_one (zero_le_one.trans cmax_one)

theorem approx_ratio (s : Bool) {v : ℝ} (hv : opposite s < v) :
    ∃ P : GroupPMF ℤ, P.HasFiniteSupport ∧ 0 < increment s P ∧
      increment (!s) P < increment s P * v := by
  have h₀ := (opposite_nonneg s).trans_lt hv
  cases s
  · obtain ⟨x,hx,h⟩ := exists_lt_of_csInf_lt
      (show (ratios ℤ).Nonempty from ⟨1,Set.mem_insert _ _⟩) hv
    rw [ratios_eq] at hx
    obtain ⟨P,hp,hd,rfl⟩ := hx
    obtain ⟨E⟩ := exhaustion P
    obtain ⟨n,hn,hn'⟩ := (((E.minus_limit hp).eventually (lt_mem_nhds hd)).and
      ((E.rho_limit hp hd).eventually (gt_mem_nhds h))).exists
    exact ⟨_,E.finite n,hn,by rw [mul_comm]; exact (div_lt_iff₀ hn).mp hn'⟩
  have hc : 0 < cmax ℤ := zero_lt_one.trans_le cmax_one
  have hh : 1/v < cmax ℤ := (div_lt_iff₀ h₀).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hc).mp hv)
  obtain ⟨x,hx,h⟩ := exists_lt_of_lt_csSup
    (show (ratios ℤ).Nonempty from ⟨1,Set.mem_insert _ _⟩) hh
  rw [ratios_eq] at hx
  obtain ⟨P,hp,hd,rfl⟩ := hx
  obtain ⟨E⟩ := exhaustion P
  obtain ⟨n,hn,hn'⟩ := (((E.minus_limit hp).eventually (lt_mem_nhds hd)).and
    ((E.rho_limit hp hd).eventually (lt_mem_nhds h))).exists
  have h' := (div_lt_div_iff₀ h₀ hn).mp hn'
  rw [one_mul] at h'
  exact ⟨_,E.finite n,pos_of_mul_pos_left (hn.trans h') h₀.le,h'⟩

open Lean in
run_cmd do
  for n in #[``opposite_nonneg, ``approx_ratio] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end

import InfoTheory.Bridge.MrsGerber
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapNoise
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
open InfoTheory.Bridge Filter Topology
variable {X Y Z A B C : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]


open Continuity

theorem budget_zero (m : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun t : ℝ => modulus m (t*c)) (𝓝[>] 0) (𝓝 0) := by
  by_cases hm : 2 ≤ m
  · have he : 0 ≤ 1-1/(m:ℝ) := by
      have : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      exact sub_nonneg.mpr (div_le_self zero_le_one this)
    let f := fun t : ℝ => min (t*c) (1-1/(m:ℝ))
    have hf : Tendsto f (𝓝[>] 0) (𝓝 0) := by
      have hh : Continuous f := by unfold f;fun_prop
      simpa only [f,zero_mul,min_eq_left he] using (hh.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
    have hg : Tendsto f (𝓝[>] 0) (𝓝[Set.Icc 0 1] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hf,?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ⟨le_min (mul_nonneg (le_of_lt ht) hc) he,
        (min_le_right _ _).trans (sub_le_self _ (by positivity))⟩
    have hb := (binaryEntropy_continuousOn 0 (show (0:ℝ) ∈ Set.Icc 0 1 by simp)).tendsto.comp hg
    have hz : binaryEntropy 0 = 0 := by norm_num [binaryEntropy,negPLogP,log2]
    simp only [modulus_formula hm]
    simpa only [Function.comp_def,hz,zero_mul,add_zero,f] using
      (hb.add (hf.mul_const (log2 ((m:ℝ)-1))))
  · simp [modulus,hm,tendsto_const_nhds]

def budget (q : ℕ) (t : ℝ) := 2*modulus q (t*(1-1/q)) +
    2*modulus (Fintype.card (Alphabet q)) t

theorem small_budget {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (budget q) (𝓝[>] 0) (𝓝 0) := by
  have h : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  unfold budget
  simpa only [mul_one,mul_zero,add_zero] using ((budget_zero q _ (sub_nonneg.mpr (div_le_self zero_le_one h))).const_mul 2).add
    ((budget_zero (Fintype.card (Alphabet q)) 1 zero_le_one).const_mul 2)

open Lean in
run_cmd do
  for n in #[``budget_zero, ``small_budget] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
end

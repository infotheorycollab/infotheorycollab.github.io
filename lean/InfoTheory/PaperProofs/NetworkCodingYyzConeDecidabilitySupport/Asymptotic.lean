import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Capping
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
variable {n : ℕ} {D : System n} {h : Finset (Fin n) → ℝ}

namespace System
variable (D : System n)
def sequenceRates : Set ℝ := {r | 0 ≤ r ∧
  ∃ (x : ℕ → Space n) (c : ℕ → ℝ), (∀ m, x m ∈ D.yyz ∧ D.decoded (x m) ∧ 0 < c m) ∧
    (∀ i ∈ D.src, ∃ a, r ≤ a ∧ Tendsto (fun m => c m * x m {i}) atTop (𝓝 a)) ∧
    (∀ i ∈ D.edges, ∃ a, a ≤ 1 ∧ Tendsto (fun m => c m * x m {i}) atTop (𝓝 a))}

theorem constant_sequence {r : ℝ} (hx : h ∈ D.yyz) (hf : D.positiveRank h r) :
    r ∈ D.sequenceRates := by
  refine ⟨hf.2.1,fun _ => h,fun _ => 1,fun _ => ⟨hx,hf.1,one_pos⟩,?_,?_⟩
  · intro i hi
    exact ⟨_,hf.2.2.1 i hi,by simp [tendsto_const_nhds]⟩
  · intro i hi
    exact ⟨_,hf.2.2.2 i hi,by simp [tendsto_const_nhds]⟩

theorem normalize {r : ℝ} (hr : r ∈ D.sequenceRates)
    {e : ℝ} (he : 0 < e) (he' : e ≤ r) :
    ∃ g ∈ D.yyz, D.positiveRank g ((r-e)/(1+e)) := by
  obtain ⟨_,x,c,hx,hs,ht⟩ := hr
  have h₁ : ∀ᶠ m in atTop, ∀ i ∈ D.src, r-e < c m * x m {i} := by
    apply (eventually_all_finset _).mpr
    intro i hi
    obtain ⟨a,ha,h⟩ := hs i hi
    exact h.eventually (Ioi_mem_nhds (by linarith))
  have h₂ : ∀ᶠ m in atTop, ∀ i ∈ D.edges, c m * x m {i} < 1+e := by
    apply (eventually_all_finset _).mpr
    intro i hi
    obtain ⟨a,ha,h⟩ := ht i hi
    exact h.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨m,hm,hm'⟩ := (h₁.and h₂).exists
  obtain ⟨hh,hd,hc⟩ := hx m
  have hp : 0 < 1+e := by positivity
  refine ⟨(c m/(1+e)) • x m,D.yyz_cone.scale (by positivity) hh,
    ?_,div_nonneg (sub_nonneg.mpr he') hp.le,?_,?_⟩
  · intro p h
    simp only [Pi.smul_apply,hd p h]
  · intro i hi
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hm i hi).le hp.le
  · intro i hi
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,div_le_iff₀ hp,one_mul]
    exact (hm' i hi).le

theorem sequence_attained (hd : ∃ i, D.nonlocal i) :
    ∃ p ∈ D.feasible D.yyz, IsGreatest D.sequenceRates p.2 := by
  obtain ⟨p,hp,hm⟩ := uncapped_maximum D.yyz_subset_outer D.yyz_cone (stable_yyz D) hd
  refine ⟨p,hp,D.constant_sequence hp.1 hp.2.1,?_⟩
  intro r hr
  by_contra! h
  have h0 := hp.2.1.2.1
  let e := (r-p.2)/(2*(1+p.2))
  have hpos : 0 < e := div_pos (sub_pos.mpr h) (by positivity)
  have he : e*(2*(1+p.2)) = r-p.2 := div_mul_cancel₀ _ (by positivity)
  have her : e ≤ r := by linarith only [he,hpos,h0,mul_nonneg hpos.le h0]
  have hk := hm.2 (D.normalize hr hpos her)
  rw [div_le_iff₀ (by positivity : 0 < 1+e)] at hk
  linarith only [he,hk,h]

end System

open Lean in
run_cmd do
  for n in #[``System.sequenceRates, ``System.constant_sequence, ``System.normalize, ``System.sequence_attained] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end

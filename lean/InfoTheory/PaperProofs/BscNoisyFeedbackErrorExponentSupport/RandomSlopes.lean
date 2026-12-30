import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real Filter Topology
noncomputable section

def prefixSlope (J B R α : ℝ) := (1-α)*J+α*B-R
def rivalSlope (J A R ρ α : ℝ) := (1-α)*J+((1-α)*A-ρ*R)/2-R
def tailSlope (J ε R α : ℝ) := (1-α)*(J+2*ε^2)-R

theorem select_shell {d R ρ H T L : ℝ} (hd : 0 < d ∧ d < 1) (h : ρ*R < ρ*H+T) :
    ∃ ε : ℝ, 0 < ε ∧ 0 < d-ε ∧ d+ε < 1 ∧ ρ*R < ρ*H+T-ε*L := by
  have ht : Tendsto (fun ε : ℝ => ρ*H+T-ε*L) (𝓝[>] 0) (𝓝 (ρ*H+T)) := by
    simpa using (show Continuous (fun ε : ℝ => ρ*H+T-ε*L) by fun_prop).continuousWithinAt
      (x:=0) (s:=Set.Ioi 0) |>.tendsto
  have he := (eventually_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0)).and
    ((gt_mem_nhds (lt_min hd.1 (sub_pos.mpr hd.2))).filter_mono nhdsWithin_le_nhds)
  obtain ⟨ε,⟨hε,hε'⟩,ht'⟩ := (he.and (ht.eventually (lt_mem_nhds h))).exists
  exact ⟨ε,hε,sub_pos.mpr (lt_min_iff.mp hε').1,by linarith [(lt_min_iff.mp hε').2],ht'⟩

theorem select_split {J B R ρ ε A : ℝ} (hB : J < B) (hA : ρ*R < A) (hε : 0 < ε) :
    ∃ α E : ℝ, 0 < α ∧ α < 1 ∧ J-R < E ∧ E ≤ prefixSlope J B R α ∧
      E ≤ rivalSlope J A R ρ α ∧ E ≤ tailSlope J ε R α := by
  have ht : Continuous (tailSlope J ε R) := by unfold tailSlope; fun_prop
  have hr : Continuous (rivalSlope J A R ρ) := by unfold rivalSlope; fun_prop
  have hh : J-R < tailSlope J ε R 0 := by unfold tailSlope; nlinarith
  have hi : J-R < rivalSlope J A R ρ 0 := by unfold rivalSlope; linarith
  have he : ∀ᶠ α : ℝ in 𝓝[>] 0, 0 < α ∧ α < 1 :=
    eventually_mem_nhdsWithin.and ((gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
  obtain ⟨α,⟨hα,hα'⟩,h₂,h₃⟩ := (he.and ((hr.continuousWithinAt.tendsto.eventually
    (lt_mem_nhds hi)).and (ht.continuousWithinAt.tendsto.eventually (lt_mem_nhds hh)))).exists
  have h₁ : J-R < prefixSlope J B R α := by unfold prefixSlope; nlinarith
  exact ⟨α,min (prefixSlope J B R α) (min (rivalSlope J A R ρ α) (tailSlope J ε R α)),
    hα,hα',lt_min h₁ (lt_min h₂ h₃),min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩

theorem integer_split {α : ℝ} (hα : 0 < α ∧ α < 1) (n : ℕ) :
    ∃ m l : ℕ, m+l=n ∧ (n:ℝ)*(1-α) ≤ m ∧ (n:ℝ)*α-1 ≤ l := by
  let l := ⌊(n:ℝ)*α⌋₊
  have hl : (l:ℝ) ≤ n*α := Nat.floor_le (by have := hα.1; positivity)
  have hu : (n:ℝ)*α < l+1 := Nat.lt_floor_add_one _
  have ht : (l:ℝ) ≤ n := hl.trans (mul_le_of_le_one_right (by positivity) hα.2.le)
  have ht' : l ≤ n := by exact_mod_cast ht
  exact ⟨n-l,l,Nat.sub_add_cancel ht',by rw [Nat.cast_sub ht']; linarith,by linarith⟩

end
open Lean Elab Command in
run_cmd do
  for result in #[``select_shell,``select_split,``integer_split] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

import Mathlib.Analysis.Normed.Group.FunctionSeries
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.PowerIteration

/-! A single geometric majorant works for every kernel in the same energy ball. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

open Filter
open scoped Topology
variable {α : Type*} [Fintype α] [Nonempty α]

def limitVector (K : α → α → ℂ) (i : α) :=
  (∑' n, (iter K (n+1) i - iter K n i)) + 1

theorem uniform_limit {β : Type*} {s : Set β} (K : β → α → α → ℂ)
    (h : ∀ z ∈ s, energy (K z) ≤ (1/32:ℝ)^2) (i : α) :
    TendstoUniformlyOn (fun n z => iter (K z) n i) (fun z => limitVector (K z) i) atTop s := by
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left
    (4 * √(Fintype.card α))
  have ht := tendstoUniformlyOn_tsum_nat (s := s)
    (f := fun n z => iter (K z) (n+1) i - iter (K z) n i) hs
    (fun n z hz => coord_diff (h z hz) i n)
  rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
  intro ε he
  filter_upwards [ht ε he] with n hn
  intro z hz
  have hh := hn z hz
  rw [sum_range_sub (fun j => iter (K z) j i),show iter (K z) 0 i = 1 from rfl,dist_eq_norm] at hh
  rw [limitVector,dist_eq_norm]
  rwa [show (∑' j, (iter (K z) (j+1) i - iter (K z) j i)) + 1 - iter (K z) n i =
    (∑' j, (iter (K z) (j+1) i - iter (K z) j i)) - (iter (K z) n i - 1) by ring]

theorem limit_coord {K : α → α → ℂ} (h : energy K ≤ (1/32:ℝ)^2) (i : α) :
    Tendsto (fun n => iter K n i) atTop (𝓝 (limitVector K i)) :=
  (uniform_limit (s := Set.univ) (fun _ : Unit => K) (fun _ _ => h) i).tendsto_at
    (Set.mem_univ ())

open Lean in
run_cmd do
  for nm in #[``uniform_limit,``limit_coord] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end

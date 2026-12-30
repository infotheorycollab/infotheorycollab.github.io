import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Design
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman.Design
open Finset Filter Topology Boundary

variable {C ε p : ℝ} (d : Design C ε) {m N : ℕ}

def budget := (d.n:ℝ)+1 + ∑ i ∈ range (d.n+1), (d.coeff i+1)

theorem budget_pos : 0 < d.budget := by
  unfold budget
  apply add_pos_of_pos_of_nonneg (by positivity)
  exact sum_nonneg fun i _ => add_nonneg (d.pos _) zero_le_one

theorem length_bound (hm : 0 < m) :
    (↑(m+m*d.n+d.total m : ℕ):ℝ) ≤ m*d.budget := by
  unfold budget total
  push_cast
  rw [mul_add,mul_sum]
  apply add_le_add (le_of_eq (by ring))
  apply sum_le_sum
  intro i hi
  have hf : (d.count m i:ℝ) < d.coeff i*m+1 :=
    Nat.ceil_lt_add_one (mul_nonneg (d.pos _) (Nat.cast_nonneg _))
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  linarith

theorem fits (hp : 0 < p) (hu : p < 1/d.budget) :
    ∀ᶠ N : ℕ in atTop, 0 < ⌈p*N⌉₊ ∧ ∃ r : ℕ, ⌈p*N⌉₊*d.n ≤ r ∧
      ⌈p*N⌉₊+r+d.total ⌈p*N⌉₊ = N := by
  filter_upwards [(ceil_limit hp.le).eventually (Iio_mem_nhds hu),eventually_gt_atTop 0]
    with N hN hn
  let m := ⌈p*N⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have h : (m:ℝ)/N < 1/d.budget := hN
  rw [div_lt_div_iff₀ (by positivity) d.budget_pos,one_mul] at h
  have he : m+m*d.n+d.total m ≤ N := by
    exact_mod_cast (d.length_bound hm).trans h.le
  change 0 < m ∧ ∃ r : ℕ, m*d.n ≤ r ∧ m+r+d.total m = N
  exact ⟨hm,N-(m+d.total m),by omega,by omega⟩

end Carleman.Design

open Lean in
run_cmd do
  for n in #[``Carleman.Design.budget_pos, ``Carleman.Design.length_bound, ``Carleman.Design.fits] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end

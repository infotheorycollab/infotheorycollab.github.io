import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.EdgeCost
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
open Profile (Cell Space knot knot_bound knot_left knot_end prob pair pair_lag interpolate intensity)
open Quadratic (sign)
variable {b m k n R L : ℕ}
noncomputable section

open Translation (row cost energyAt avgEnergy retained coupled mix_energy)
open InfoTheory.Bridge (sum_pmf_mul_comp)
variable [NeZero b] [NeZero L] [NeZero R] {ρ q : ℝ}


open Translation (gap_bound)

variable {s : ℝ}

def changesIn (u : Word n) (i : Fin b) :=
  ∑ x ∈ fiber (cellAt b) i, changeAt u x

theorem changes_nonneg (u : Word n) (i : Fin b) : 0 ≤ changesIn u i :=
  Finset.sum_nonneg fun _ _ => (change_range _ _).1

theorem changes_bound (a : Fin L) (z : Draw n b m R L) (i : Fin b) :
    changesIn (encode a z) i ≤ (∑ l, localCount a i l (z l)) +
      ∑ x ∈ fiber (cellAt b : Fin n → Fin b) i, edgeCost b a x := by
  have h := Finset.sum_le_sum (s := fiber (cellAt b) i) fun x _ => edge_le a z x
  rw [Finset.sum_add_distrib,← Finset.sum_fiberwise _ (label b a)
    (fun x => changeAt (tapeAt (z (label b a x))) x)] at h
  apply le_trans h
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro l _
  exact Finset.sum_le_sum fun x hx => le_of_eq (by rw [(Finset.mem_filter.mp hx).2])

theorem excess_cond (hs : 0 < s) (hm : 1 ≤ m) (P : Space b m) (a : Fin L) (i : Fin b) :
    expectation (drawLaw n R L P) (fun z =>
      max (changesIn (encode a z) i - allowance n b R s (P i)) 0) ≤
    √(((L:ℝ)/R+1)*allowance n b R s (P i)) +
      ∑ x ∈ fiber (cellAt b : Fin n → Fin b) i, edgeCost b a x := by
  let A := allowance n b R s (P i)
  let c := localMean R P a i n
  let E := ∑ x ∈ fiber (cellAt b : Fin n → Fin b) i, edgeCost b a x
  let Q := drawLaw n R L P
  let X (z : Draw n b m R L) := ∑ l, localCount a i l (z l)
  have hc : c ≤ A := local_mean hs hm P a i
  have he : 0 ≤ E := Finset.sum_nonneg fun _ _ => edge_range _ _
  have hv : expectation Q (fun z => |X z-c|) ≤ √(((L:ℝ)/R+1)*c) :=
    array_deviation (fun l : Label n b L => tapeLaw n R (P l.1)) (localCount a i)
      (local_range _ _)
  have hu (z : Draw n b m R L) :
      max (changesIn (encode a z) i - A) 0 ≤ |X z-c| + E := by
    have hh : changesIn (encode a z) i ≤ X z + E := changes_bound a z i
    exact max_le (by linarith [le_abs_self (X z-c)]) (add_nonneg (abs_nonneg _) he)
  have ht := Finset.sum_le_sum (s := Finset.univ) fun z _ =>
    mul_le_mul_of_nonneg_left (hu z) (Q.nonneg z)
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,ProbDist.sum_one,one_mul] at ht
  exact ht.trans (add_le_add_left (hv.trans (sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hc (by positivity)))) _)

def excessCost (n b R L : ℕ) (s : ℝ) (P : Cell m) :=
  √(((L:ℝ)/R+1)*allowance n b R s P) + (volumeCell n b / L + 1)

theorem excess_mean (hs : 0 < s) (hm : 1 ≤ m) (P : Space b m) (i : Fin b) :
    expectation (inputLaw n R L P) (fun z =>
      max (changesIn z i - allowance n b R s (P i)) 0) ≤ excessCost n b R L s (P i) := by
  have ht := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    mul_le_mul_of_nonneg_left (excess_cond (n := n) (R := R) (L := L) hs hm P a i)
      (ProbDist.uniform.nonneg a)
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,ProbDist.sum_one,one_mul] at ht
  unfold expectation
  rw [input_sum]
  exact ht.trans (add_le_add_right (edge_mean i) _)

theorem scaled_excess (hs : 0 < s) (hm : 1 ≤ m) (P : Space b m) (i : Fin b)
    {c : ℝ} (hc : 0 ≤ c) (d : ℝ) :
    expectation (inputLaw n R L P) (fun z => max (c*changesIn z i - d) 0) ≤
      c*excessCost n b R L s (P i) + max (c*allowance n b R s (P i) - d) 0 := by
  let A := allowance n b R s (P i)
  let Q := inputLaw n R L P
  have hh (x : ℝ) : max (c*x-d) 0 ≤ c*max (x-A) 0 + max (c*A-d) 0 := by
    apply max_le
    · linarith [mul_le_mul_of_nonneg_left (le_max_left (x-A) 0) hc,
        le_max_left (c*A-d) 0]
    exact add_nonneg (mul_nonneg hc (le_max_right _ _)) (le_max_right _ _)
  have ht := Finset.sum_le_sum (s := Finset.univ) fun z _ =>
    mul_le_mul_of_nonneg_left (hh (changesIn z i)) (Q.nonneg z)
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,ProbDist.sum_one,one_mul,
    mul_left_comm (Q.pmf _) c,← Finset.mul_sum] at ht
  exact ht.trans (add_le_add_left (mul_le_mul_of_nonneg_left (excess_mean hs hm P i) hc) _)

end

run_cmd do
  for result in #[``changes_nonneg, ``changes_bound, ``excess_cond, ``excess_mean, ``scaled_excess] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling

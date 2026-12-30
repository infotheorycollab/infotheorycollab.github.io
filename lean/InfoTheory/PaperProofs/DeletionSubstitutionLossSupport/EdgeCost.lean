import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LocalChanges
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

def edgeCost (b : ℕ) [NeZero b] (a : Fin L) (x : Fin n) : ℝ :=
  crossing x (afterSite x) a + if cellAt b x = cellAt b (afterSite x) then 0 else 1

theorem edge_range (a : Fin L) (x : Fin n) : 0 ≤ edgeCost b a x := by
  unfold edgeCost crossing
  split_ifs <;> norm_num

theorem edge_le (a : Fin L) (z : Draw n b m R L) (x : Fin n) :
    changeAt (encode a z) x ≤ changeAt (tapeAt (z (label b a x))) x + edgeCost b a x := by
  by_cases h : label b a x = label b a (afterSite x)
  · have he : changeAt (encode a z) x = changeAt (tapeAt (z (label b a x))) x := by
      unfold changeAt encode
      rw [h]
    rw [he]
    exact le_add_of_nonneg_right (edge_range _ _)
  apply le_trans (change_range _ _).2
  apply le_add_of_nonneg_of_le (change_range _ _).1
  unfold edgeCost crossing
  split_ifs with hb hc <;> first | norm_num1; done | exact (h (Prod.ext hc hb)).elim

theorem edge_mean (i : Fin b) :
    ∑ a : Fin L, ProbDist.uniform.pmf a *
      ∑ x ∈ fiber (cellAt b : Fin n → Fin b) i, edgeCost b a x ≤ volumeCell n b / L + 1 := by
  let S := fiber (cellAt b : Fin n → Fin b) i
  have he (x : Fin n) :
      ∑ a : Fin L, ProbDist.uniform.pmf a * crossing x (afterSite x) a ≤ (1:ℝ)/L := by
    by_cases hx : x.val+1<n
    · simpa only [Nat.cast_one] using crossing_le (L := L) x (afterSite x)
        (d := 1) (by rw [afterSite,dif_pos hx])
    simp [afterSite,hx,crossing]
  have hs (x y : Fin n) (hx : x ∈ S) (hy : y ∈ S) (h : x.val < y.val) :
      cellAt b x = cellAt b (afterSite x) := by
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have hn : x.val+1<n := by omega
    rw [hx',eq_comm,cell_iff,afterSite,dif_pos hn]
    exact ⟨((cell_iff x i).mp hx').1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),
      lt_of_le_of_lt (Nat.mul_le_mul_right _ h) ((cell_iff y i).mp hy').2⟩
  have hu : ∑ x ∈ S, (if cellAt b x = cellAt b (afterSite x) then (0:ℝ) else 1) ≤ 1 := by
    have hh : (S.filter (fun x => cellAt b x ≠ cellAt b (afterSite x))).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy,hy'⟩ := Finset.mem_filter.mp hy
      exact Fin.ext (le_antisymm (not_lt.mp (fun h => hy' (hs y x hy hx h)))
        (not_lt.mp (fun h => hx' (hs x y hx hy h))))
    let U := S.filter (fun x => cellAt b x ≠ cellAt b (afterSite x))
    have hv : (∑ _ ∈ U, (1:ℝ)) ≤ 1 := by simpa using hh
    simpa only [U,Finset.sum_filter,ite_not] using hv
  simp only [edgeCost,Finset.sum_add_distrib,mul_add,← Finset.sum_mul,ProbDist.sum_one,one_mul]
  apply add_le_add _ hu
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply le_trans (Finset.sum_le_sum fun x _ => he x)
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (cell_length n i) (Nat.cast_nonneg _)

end

run_cmd do
  for result in #[``edge_range, ``edge_le, ``edge_mean] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling

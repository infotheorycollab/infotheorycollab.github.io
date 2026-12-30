import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.TapeMoments
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.TickEnergy
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ChunkEnergy
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
open Profile (Cell Space knot knot_bound knot_left knot_end prob pair pair_lag interpolate intensity)
open Quadratic (sign)
variable {b m k n R L : ℕ}
noncomputable section

open InfoTheory.Bridge (sum_pmf_mul_comp)
variable [NeZero R]

def restrictTape (e : Fin k ↪o Fin n) (t : Tape n m R) : Word k :=
  fun i => tapeAt t (e i)

def tapeInput (R : ℕ) [NeZero R] (P : Cell m) (e : Fin k ↪o Fin n) :=
  (tapeLaw n R P).map (restrictTape e)

theorem tape_symmetric (P : Cell m) (e : Fin k ↪o Fin n) :
    Walsh.Symmetric (tapeInput R P e) := by
  intro w

  let E := (show Function.Involutive (turn (n := n) (m := m) (R := R))
    from turn_involutive).toPerm
  have hp (v : Word k) : (tapeInput R P e).pmf v = ∑ t, (tapeLaw n R P).pmf t *
      (if restrictTape e t = v then 1 else 0) := by
    simpa [tapeInput] using (sum_pmf_mul_comp (tapeLaw n R P) (restrictTape e)
      (fun y => if y = v then 1 else 0)).symm
  rw [hp,hp,← Equiv.sum_comp E (fun t => (tapeLaw n R P).pmf t *
    (if restrictTape e t = Walsh.negate k w then 1 else 0))]
  apply Finset.sum_congr rfl
  intro t _
  have he : restrictTape e (E t) = Walsh.negate k (restrictTape e t) :=
    funext fun i => turn_read t (e i)
  simp only [he,Equiv.apply_eq_iff_eq]
  rw [show (tapeLaw n R P).pmf (E t) = (tapeLaw n R P).pmf t from turn_prob P t]

theorem tape_correlation (P : Cell m) (e : Fin k ↪o Fin n) (i j : Fin k)
    (hij : i ≤ j) :
    Walsh.correlation (tapeInput R P e) i j = corr R P ((e j).val-(e i).val) := by
  unfold Walsh.correlation Walsh.base tapeInput
  rw [← sum_pmf_mul_comp]
  exact tape_pair P _ _ (Nat.add_sub_of_le (e.monotone hij))

theorem slot_energy (P : Cell m) (e : Fin k ↪o Fin n) (i : Fin k) :
    ∑ j, Walsh.ordered (tapeInput R P e) i j ≤ tickEnergy R P := by
  let L := (m+1)*R
  let S := Finset.univ.filter (fun j => i < j ∧ (e j).val-(e i).val < L)
  let d (j : Fin k) := (e j).val-(e i).val
  have hsum : ∑ j, Walsh.ordered (tapeInput R P e) i j =
      ∑ j ∈ S, corr R P (d j)^2 := by
    unfold S
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i < j
    · rw [Walsh.ordered,if_pos h,tape_correlation P e i j h.le]
      by_cases hh : (e j).val-(e i).val < L
      · rw [if_pos ⟨h,hh⟩] <;> rfl
      rw [if_neg (fun he => hh he.2),corr_off P (NeZero.pos R) (le_of_not_gt hh),zero_pow (by decide : (2:ℕ) ≠ 0)]
    simp [Walsh.ordered,h]
  have hi : Set.InjOn d S := by
    intro x hx y hy he
    have hx' : (e i).val < (e x).val := e.strictMono (Finset.mem_filter.mp hx).2.1
    have hy' : (e i).val < (e y).val := e.strictMono (Finset.mem_filter.mp hy).2.1
    apply e.injective
    apply Fin.ext
    unfold d at he
    omega
  rw [hsum,← Finset.sum_image (f := fun j => corr R P j ^ 2) hi,tickEnergy,Fin.sum_univ_eq_sum_range (fun j => corr R P j ^ 2)]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
  intro j hj
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hj
  exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2.2

theorem tape_energy (P : Cell m) (e : Fin k ↪o Fin n) :
    Walsh.pairSum (tapeInput R P e) Finset.univ ≤ k*tickEnergy R P := by
  unfold Walsh.pairSum
  exact (Finset.sum_le_sum fun i _ => slot_energy P e i).trans (by simp)

end

run_cmd do
  for result in #[``tape_symmetric, ``tape_correlation, ``slot_energy, ``tape_energy] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling

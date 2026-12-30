import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Crossing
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

def afterSite (x : Fin n) : Fin n :=
  if h : x.val+1<n then ⟨x.val+1,h⟩ else x

def changeAt (u : Word n) (x : Fin n) := Translation.gap (u x) (u (afterSite x))

theorem change_range (u : Word n) (x : Fin n) : 0 ≤ changeAt u x ∧ changeAt u x ≤ 1 :=
  gap_bound _ _

theorem tape_boundary (t : Tape n m R) (x : Fin n)
    (h : tapeAt t x ≠ tapeAt t (afterSite x)) : (x.val+t.1.val)%R+1=R := by
  have hR := NeZero.pos R
  have hx : x.val+1<n := by
    by_contra! hx
    exact h (by rw [afterSite,dif_neg hx.not_gt])
  have he : x.val+1 = (afterSite x).val := by rw [afterSite,dif_pos hx]
  have hr := Nat.mod_lt (x.val+t.1.val) hR
  by_contra hne
  have hd : (x.val+t.1.val)%R+1<R := by omega
  have hw : (x.val+t.1.val)%((m+1)*R)+1<(m+1)*R := by
    let u := (x.val+t.1.val)%((m+1)*R)
    have hu : u/R < m+1 := (Nat.div_lt_iff_lt_mul hR).mpr (Nat.mod_lt _ (NeZero.pos _))
    have hm : u%R+1<R := by
      unfold u
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)]
      exact hd
    have hq := Nat.mul_le_mul_left R hu
    change R*(u/R+1) ≤ R*(m+1) at hq
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm R (m+1)] at hq
    change u+1 < _
    have := Nat.mod_add_div u R
    omega
  have ha := (addr_eq t.1 x _ he).mpr hw
  have ho := offset_eq t.1 x _ he ha
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_left _ _),Nat.div_eq_of_lt hd] at ho
  exact h (by unfold tapeAt; rw [ha,Fin.ext ho])

theorem tape_changes (a : Fin L) (i : Label n b L) (t : Tape n m R) :
    ∑ x ∈ fiber (label b a) i, changeAt (tapeAt t) x ≤ (L:ℝ)/R+1 := by
  let S := (fiber (label b a) i).filter (fun x => tapeAt t x ≠ tapeAt t (afterSite x))
  have he : ∑ x ∈ fiber (label b a) i, changeAt (tapeAt t) x = (S.card:ℝ) := by
    rw [show (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) by simp]
    simp only [S,Finset.sum_filter,changeAt,Translation.gap,ite_not]
  rw [he]
  let f (x : Fin n) := (x.val+a.val)%L/R
  have hb (x : Fin n) (hx : x ∈ S) :
      (x.val+a.val)%L + L*i.2.val = x.val+a.val ∧ (x.val+t.1.val)%R+1=R := by
    refine ⟨?_,tape_boundary _ _ (Finset.mem_filter.mp hx).2⟩
    rw [← (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2]
    exact Nat.mod_add_div _ _
  have hi : Set.InjOn f S := by
    intro x hx y hy h
    obtain ⟨h₁,h₂⟩ := hb x hx
    obtain ⟨h₃,h₄⟩ := hb y hy
    have hu := Nat.mod_add_div ((x.val+a.val)%L) R
    have hv := Nat.mod_add_div ((y.val+a.val)%L) R
    unfold f at h
    rw [h] at hu
    have hr := NeZero.pos R
    have hs := Nat.mod_lt ((x.val+a.val)%L) hr
    have ht := Nat.mod_lt ((y.val+a.val)%L) hr
    have hp := Nat.mod_add_div (x.val+t.1.val) R
    have hq := Nat.mod_add_div (y.val+t.1.val) R
    apply Fin.ext
    rcases lt_trichotomy ((x.val+t.1.val)/R) ((y.val+t.1.val)/R) with hl|hl|hl
    · have := Nat.mul_le_mul_left R (show (x.val+t.1.val)/R+1 ≤ _ from hl)
      rw [Nat.mul_add,Nat.mul_one] at this
      omega
    · rw [hl] at hp
      omega
    · have := Nat.mul_le_mul_left R (show (y.val+t.1.val)/R+1 ≤ _ from hl)
      rw [Nat.mul_add,Nat.mul_one] at this
      omega
  have hc : S.card ≤ L/R+1 := by
    rw [← Finset.card_range (L/R+1)]
    exact Finset.card_le_card_of_injOn f (fun x _ => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mod_lt _ (NeZero.pos L)).le))) hi
  apply le_trans (Nat.cast_le.mpr hc)
  rw [Nat.cast_add,Nat.cast_one]
  exact add_le_add_left Nat.cast_div_le _

end

run_cmd do
  for result in #[``change_range, ``tape_boundary, ``tape_changes] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling

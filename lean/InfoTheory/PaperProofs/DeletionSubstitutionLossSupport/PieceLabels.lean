import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.TapeCost
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
open Profile (Cell Space knot knot_bound knot_left knot_end prob pair pair_lag interpolate intensity)
open Quadratic (sign)
variable {b m k n R L : ℕ}
noncomputable section

variable [NeZero b] [NeZero L] [NeZero R]

def cellAt (b : ℕ) [NeZero b] (x : Fin n) : Fin b :=
  ⟨x.val*b/n,(Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt x.isLt)).mpr
    (by rw [Nat.mul_comm b]; exact Nat.mul_lt_mul_of_pos_right x.isLt (NeZero.pos b))⟩

def blockAt (a : Fin L) (x : Fin n) : Fin (n+L) :=
  ⟨(x.val+a.val)/L,lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.add_lt_add x.isLt a.isLt)⟩

abbrev Label (n b L : ℕ) := Fin b × Fin (n+L)
def label (b : ℕ) [NeZero b] (a : Fin L) (x : Fin n) : Label n b L :=
  (cellAt b x,blockAt a x)

theorem cell_iff (x : Fin n) (i : Fin b) :
    cellAt b x = i ↔ i.val*n ≤ x.val*b ∧ x.val*b < (i.val+1)*n := by
  have hn := Nat.zero_lt_of_lt x.isLt
  rw [Fin.ext_iff]
  change x.val*b/n = i.val ↔ _
  rw [← Nat.le_div_iff_mul_le hn,← Nat.div_lt_iff_lt_mul hn]
  omega

theorem cell_length (n : ℕ) (i : Fin b) :
    (size (cellAt b : Fin n → Fin b) i : ℝ) ≤ (n:ℝ)/b + 1 := by
  let g := (cellAt b : Fin n → Fin b)
  let S := fiber g i
  have h (x : Fin n) (hx : x ∈ S) := (cell_iff x i).mp (Finset.mem_filter.mp hx).2
  have hb := NeZero.pos b
  by_cases hs : S.Nonempty
  · let a := S.min' hs
    have ha := S.min'_mem hs
    have hc : S.card ≤ n/b+1 := by
      apply le_trans (b := (Finset.Icc a.val (a.val+n/b)).card)
      · apply Finset.card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
        intro x hx
        have hl : a.val ≤ x.val := S.min'_le _ hx
        refine Finset.mem_Icc.mpr ⟨hl,?_⟩
        have hh := (h x hx).2
        rw [Nat.add_mul,one_mul] at hh
        have hv : x.val-a.val ≤ n/b := by
          rw [Nat.le_div_iff_mul_le hb,Nat.sub_mul]
          have hw := (h a ha).1
          omega
        omega
      · simp; omega
    change (S.card:ℝ) ≤ _
    apply le_trans (Nat.cast_le.mpr hc)
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add_left Nat.cast_div_le _
  change (S.card:ℝ) ≤ _
  rw [Finset.not_nonempty_iff_eq_empty.mp hs,Finset.card_empty,Nat.cast_zero]
  positivity

theorem piece_length (a : Fin L) (i : Label n b L) : size (label b a) i ≤ L := by
  let f (x : Fin n) : Fin L := ⟨(x.val+a.val)%L,Nat.mod_lt _ (NeZero.pos L)⟩
  have he (x) (hx : x ∈ fiber (label b a) i) : (f x).val + L*i.2.val = x.val+a.val := by
    rw [← (Finset.mem_filter.mp hx).2]
    exact Nat.mod_add_div _ _
  have hi : Set.InjOn f (fiber (label b a) i) := by
    intro x hx y hy hxy
    have hx' := he x hx
    rw [hxy,he y hy] at hx'
    exact Fin.ext (Nat.add_right_cancel hx'.symm)
  simpa only [size,Finset.card_univ,Fintype.card_fin] using
    Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hi

theorem block_iff (a : Fin L) (x y : Fin n) {d : ℕ} (hd : x.val+d = y.val) :
    blockAt a x = blockAt a y ↔ (x.val+a.val)%L+d < L := by
  have hL := NeZero.pos L
  rw [Fin.ext_iff]
  change (x.val+a.val)/L = (y.val+a.val)/L ↔ _
  have he : y.val+a.val = (x.val+a.val)%L+d+L*((x.val+a.val)/L) := by
    rw [add_right_comm,Nat.mod_add_div]
    omega
  rw [he,Nat.add_mul_div_left _ _ hL]
  have ht : ((x.val+a.val)%L+d)/L < 1 ↔ (x.val+a.val)%L+d < 1*L := Nat.div_lt_iff_lt_mul hL
  rw [one_mul] at ht
  rw [← ht,Nat.lt_one_iff]
  simp

end

run_cmd do
  for result in #[``cell_iff, ``cell_length, ``piece_length, ``block_iff] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling

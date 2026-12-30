import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.PhaseAverage
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.OrientedWords
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
open Profile (Cell Space knot knot_bound knot_left knot_end prob pair pair_lag interpolate intensity)
open Quadratic (sign)
variable {b m k n R L : ℕ}
noncomputable section

variable [NeZero R]

abbrev Phase (m R : ℕ) := Fin ((m+1)*R)
abbrev Address (n m R : ℕ) := Fin (n+(m+1)*R)
abbrev Tape (n m R : ℕ) := Phase m R × (Address n m R → Oriented m)

def tapeLaw (n R : ℕ) [NeZero R] (P : Cell m) : ProbDist (Tape n m R) :=
  ProbDist.uniform.prod (arrayLaw (fun _ => orientedLaw P))

def addr (a : Phase m R) (x : Fin n) : Address n m R :=
  ⟨(x.val+a.val)/((m+1)*R),lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.add_lt_add x.isLt a.isLt)⟩

def offset (a : Phase m R) (x : Fin n) : Fin (m+1) :=
  ⟨((x.val+a.val)%((m+1)*R))/R,(Nat.div_lt_iff_lt_mul (NeZero.pos R)).mpr
    (Nat.mod_lt _ (NeZero.pos _))⟩

def tapeAt (t : Tape n m R) (x : Fin n) := read (t.2 (addr t.1 x)) (offset t.1 x)

theorem addr_eq (a : Phase m R) (x y : Fin n) {d : ℕ} (hd : x.val+d = y.val) :
    addr a x = addr a y ↔ (x.val+a.val)%((m+1)*R)+d < (m+1)*R := by
  let W := (m+1)*R
  have hW : 0 < W := Nat.mul_pos (Nat.succ_pos _) (NeZero.pos R)
  rw [Fin.ext_iff]
  change (x.val+a.val)/W = (y.val+a.val)/W ↔ _
  have he : y.val+a.val = (x.val+a.val)%W+d + W*((x.val+a.val)/W) := by
    rw [add_right_comm,Nat.mod_add_div]
    omega
  rw [he,Nat.add_mul_div_left _ _ hW]
  have ht : ((x.val+a.val)%W+d)/W < 1 ↔ (x.val+a.val)%W+d < 1*W := Nat.div_lt_iff_lt_mul hW
  rw [one_mul] at ht
  change _ ↔ (x.val+a.val)%W+d < W
  rw [← ht,Nat.lt_one_iff]
  simp

theorem offset_eq (a : Phase m R) (x y : Fin n) {d : ℕ} (hd : x.val+d = y.val)
    (ha : addr a x = addr a y) :
    (offset a y).val = (offset a x).val + (((x.val+a.val)%((m+1)*R))%R+d)/R := by
  let W := (m+1)*R
  let u := (x.val+a.val)%W
  have hu : u+d < W := (addr_eq a x y hd).mp ha
  have he : y.val+a.val = u+d + W*((x.val+a.val)/W) := by
    rw [add_right_comm]
    unfold u
    rw [Nat.mod_add_div]
    omega
  change (y.val+a.val)%W/R = u/R+(u%R+d)/R
  rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu]
  conv => lhs; rw [← Nat.mod_add_div u R,add_right_comm,Nat.add_mul_div_left _ _ (NeZero.pos R)]
  exact Nat.add_comm _ _

theorem offset_off (P : Cell m) (a : Phase m R) (x y : Fin n) {d : ℕ} (hd : x.val+d = y.val)
    (ha : addr a x ≠ addr a y) :
    phaseScore R P d ((x.val+a.val)%((m+1)*R)) = 0 := by
  let u := (x.val+a.val)%((m+1)*R)
  have hu : (m+1)*R ≤ u+d := le_of_not_gt (mt (addr_eq a x y hd).mpr ha)
  have he : m+1 ≤ (u+d)/R := (Nat.le_div_iff_mul_le (NeZero.pos R)).mpr hu
  rw [← Nat.mod_add_div u R,add_right_comm,Nat.add_mul_div_left _ _ (NeZero.pos R)] at he
  unfold phaseScore within
  rw [dif_neg (by rw [Nat.add_comm]; exact not_lt.mpr he)]

end

run_cmd do
  for result in #[``addr_eq, ``offset_eq, ``offset_off] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling

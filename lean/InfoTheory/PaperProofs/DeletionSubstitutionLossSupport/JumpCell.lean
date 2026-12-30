import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.JumpBound
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Cyclic
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
variable {n k m b R L : ℕ} [NeZero R] {q w s δ : ℝ}
noncomputable section

def excerpt (R : ℕ) (z : Word k) (i : ℕ) : Word R := fun r => bit z (i*R+r.val)

def micro (b m R L : ℕ) [NeZero R] (z : Word k) : Profile.Space b m :=
  fun i => Profile.cyclic m L (excerpt R z i.val)

def lagFee (q t w : ℝ) (x u : Word n) (z : Word k) (R L i r : ℕ) :=
  let y := i*R+r
  if r+L < R then amount q t x u ⌊y/q⌋₊ ⌊((y:ℝ)+L)/q⌋₊ y L (bit z y) (bit z (y+L))
    else w*|rounded u t w|

theorem jump_rank (x u v : Word n) (z : Word k) (t : ℝ) (hw : 0 < w)
    (hq : q ∈ Interior) (h : count u = count v) (i : ℕ) (r : Fin R)
    (hn : ((i:ℝ)+1)*R ≤ n*q) :
    w*|rounded u t w - rounded v t w| *
      gap (excerpt R z i r) (excerpt R z i (r+Profile.rank R L 1)) ≤
    |increments (extract u x) L (i*R+r.val) - increments (extract v x) L (i*R+r.val)| +
      lagFee q t w x u z R L i r.val + lagFee q t w x v z R L i r.val := by
  by_cases hr : r.val+L < R
  · have he : (r+Profile.rank R L 1).val = r.val+L := by
      simp only [Profile.rank,Fin.val_add,one_mul,Nat.add_mod_mod,Nat.mod_eq_of_lt hr]
    have hy : ((i*R+r.val:ℕ):ℝ) + L ≤ n*q := by
      refine le_trans ?_ hn
      rw [add_mul,one_mul]
      push_cast
      linarith [show (r.val:ℝ)+L ≤ R by exact_mod_cast hr.le]
    have hj : ⌊(((i*R+r.val:ℕ):ℝ)+L)/q⌋₊ ≤ n := Nat.floor_le_of_le ((div_le_iff₀ hq.1).mpr hy)
    have hk : ⌊((i*R+r.val:ℕ):ℝ)/q⌋₊ ≤ n := Nat.floor_le_of_le ((div_le_iff₀ hq.1).mpr
      (show ((i*R+r.val:ℕ):ℝ) ≤ n*q by linarith))
    simp only [excerpt,he,← Nat.add_assoc,lagFee,if_pos hr]
    exact jump_bound x u v q t hw h hk hj _ L _ _
  simp only [lagFee,if_neg hr]
  refine le_trans (mul_le_of_le_one_right (by positivity) (gap_bound _ _).2) ?_
  have hh := mul_le_mul_of_nonneg_left (abs_sub (rounded u t w) (rounded v t w)) hw.le
  linarith [abs_nonneg (increments (extract u x) L (i*R+r.val) -
    increments (extract v x) L (i*R+r.val))]

def cellFee (q t w : ℝ) (x u : Word n) (z : Word k) (R L i : ℕ) :=
  ∑ r : Fin R, lagFee q t w x u z R L i r.val

theorem jump_cell (x u v : Word n) (z : Word k) (t : ℝ) (hw : 0 < w)
    (hq : q ∈ Interior) (h : count u = count v) (i : Fin b)
    (hn : (b:ℝ)*R ≤ n*q) (hm : 1 ≤ m) (hs : 0 < s) :
    w*|rounded u t w - rounded v t w| *
      (s*R*Profile.intensity s (micro b m R L z i)) ≤
    (∑ r ∈ Finset.range R, |increments (extract u x) L (i.val*R+r) -
      increments (extract v x) L (i.val*R+r)|) +
      cellFee q t w x u z R L i.val + cellFee q t w x v z R L i.val := by
  have hi : ((i.val:ℝ)+1)*R ≤ n*q :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show i.val+1 ≤ b from i.isLt) : (i.val:ℝ)+1 ≤ b)
      (Nat.cast_nonneg R)).trans hn
  rw [micro,Profile.cyclic_intensity _ _ hm hs,Profile.changes,
    Finset.mul_sum,← Fin.sum_univ_eq_sum_range,cellFee,cellFee,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun r _ => jump_rank x u v z t hw hq h i.val r hi

end

run_cmd do
  for result in #[``jump_rank, ``jump_cell] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation

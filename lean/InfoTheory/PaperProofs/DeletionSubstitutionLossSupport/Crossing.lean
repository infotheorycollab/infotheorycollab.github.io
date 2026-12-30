import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ChunkEncoder
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RotateGap
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
open Profile (Cell Space knot knot_bound knot_left knot_end prob pair pair_lag interpolate intensity)
open Quadratic (sign)
variable {b m k n R L : ℕ}
noncomputable section

open Translation (row cost energyAt avgEnergy retained coupled mix_energy)
open InfoTheory.Bridge (sum_pmf_mul_comp)
variable [NeZero b] [NeZero L] [NeZero R] {ρ q : ℝ}


def crossing (x y : Fin n) (a : Fin L) : ℝ :=
  if blockAt a x = blockAt a y then 0 else 1

theorem crossing_le (x y : Fin n) {d : ℕ} (hd : x.val+d=y.val) :
    ∑ a : Fin L, ProbDist.uniform.pmf a * crossing x y a ≤ (d:ℝ)/L := by
  let u : Fin L := ⟨x.val%L,Nat.mod_lt _ (NeZero.pos L)⟩
  have he (a : Fin L) : (x.val+a.val)%L = (u+a).val := by
    rw [Fin.val_add]
    exact (Nat.mod_add_mod _ _ _).symm
  have hh : ∑ a : Fin L, crossing x y a ≤ (d:ℝ) := by
    simp only [crossing,block_iff _ x y hd,he]
    exact le_trans (le_of_eq (Equiv.sum_comp (Equiv.addLeft u)
      (fun r => if r.val+d<L then (0:ℝ) else 1))) (Translation.strip_count _ _)
  simp only [ProbDist.uniform,Fintype.card_fin,← Finset.mul_sum]
  simpa [div_eq_inv_mul] using mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (Nat.cast_nonneg L))

theorem unit_mean {ι : Type} [Fintype ι] (P : ProbDist ι) (f : ι → ℝ) {c : ℝ}
    (h : ∀ i, |f i| ≤ c) : |∑ i, P.pmf i * f i| ≤ c := by
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  simp only [abs_mul,abs_of_nonneg (P.nonneg _)]
  simpa only [← Finset.sum_mul,ProbDist.sum_one,one_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (P.nonneg i)

def rawSigns (x y : Fin n) (u : Word n) := sign (u x)*sign (u y)

def tapeSigns (x y : Fin n) (t : Tape n m R) := sign (tapeAt t x)*sign (tapeAt t y)

theorem raw_abs (x y : Fin n) (u : Word n) : |rawSigns x y u| = 1 := by
  unfold rawSigns
  cases u x <;> cases u y <;> simp [sign]

theorem tape_abs (x y : Fin n) (t : Tape n m R) : |tapeSigns x y t| = 1 :=
  raw_abs x y (tapeAt t)

theorem replace_signs (x y : Fin n) (hc : cellAt b x = cellAt b y)
    (a : Fin L) (z : Draw n b m R L) :
    |rawSigns x y (encode a z) - tapeSigns x y (z (label b a x))| ≤ 2*crossing x y a := by
  unfold crossing
  split
  · rename_i hb
    have he : label b a y = label b a x := Prod.ext hc.symm hb.symm
    simp [rawSigns,tapeSigns,encode,he]
  apply le_trans (abs_sub _ _)
  rw [raw_abs,tape_abs]
  norm_num

end

run_cmd do
  for result in #[``crossing_le, ``unit_mean, ``raw_abs, ``tape_abs, ``replace_signs] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling

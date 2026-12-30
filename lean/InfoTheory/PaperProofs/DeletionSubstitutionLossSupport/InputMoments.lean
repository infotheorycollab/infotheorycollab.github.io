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


theorem input_close (P : Space b m) (f : Word n → ℝ) (g : Fin L → Draw n b m R L → ℝ)
    (c : ℝ) (e : Fin L → ℝ) (he : ∀ a z, |f (encode a z) - g a z| ≤ e a)
    (hg : ∀ a, ∑ z, (drawLaw n R L P).pmf z * g a z = c) :
    |(∑ u, (inputLaw n R L P).pmf u * f u) - c| ≤ ∑ a, ProbDist.uniform.pmf a * e a := by
  let Q := drawLaw n R L P
  have h (a : Fin L) : |(∑ z, Q.pmf z * f (encode a z)) - c| ≤ e a := by
    have hu := unit_mean Q (fun z => f (encode a z) - g a z) (he a)
    simp only [Q,mul_sub,Finset.sum_sub_distrib,hg] at hu
    exact hu
  rw [input_sum,show (∑ a : Fin L, ProbDist.uniform.pmf a * ∑ z, Q.pmf z * f (encode a z)) - c =
      ∑ a : Fin L, ProbDist.uniform.pmf a * ((∑ z, Q.pmf z * f (encode a z)) - c)
    by simp [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,ProbDist.sum_one]]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  simp only [abs_mul,abs_of_nonneg (ProbDist.uniform.nonneg _)]
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (ProbDist.uniform.nonneg a)

theorem input_moment (P : Space b m) (x y : Fin n) {d : ℕ} (hd : x.val+d=y.val)
    (hc : cellAt b x = cellAt b y) :
    |(∑ u, (inputLaw n R L P).pmf u * rawSigns x y u) - corr R (P (cellAt b x)) d| ≤
      2*((d:ℝ)/L) := by
  refine le_trans (input_close P (rawSigns x y)
    (fun a z => tapeSigns x y (z (label b a x))) _ (fun a => 2*crossing x y a)
    (replace_signs x y hc) ?_) ?_
  · intro a
    exact (array_single (fun i : Label n b L => tapeLaw n R (P i.1)) (label b a x)
      (tapeSigns x y)).trans (tape_pair _ _ _ hd)
  simp only [mul_left_comm (ProbDist.uniform.pmf _) 2,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (crossing_le x y hd) (by norm_num)

theorem prod_dist {u v a c : ℝ} (hv : |v|=1) (ha : |a|=1) :
    |u*v-a*c| ≤ |u-a|+|v-c| := by
  rw [show u*v-a*c = (u-a)*v+a*(v-c) by ring]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul,ha,hv,mul_one,one_mul]

theorem input_product (P : Space b m) (x y u v : Fin n) {d e : ℕ}
    (hd : x.val+d=y.val) (he : u.val+e=v.val)
    (hc : cellAt b x = cellAt b y) (hc' : cellAt b u = cellAt b v)
    (ha : ∀ a : Fin L, blockAt a x ≠ blockAt a u) :
    |(∑ z, (inputLaw n R L P).pmf z * (rawSigns x y z * rawSigns u v z)) -
      corr R (P (cellAt b x)) d * corr R (P (cellAt b u)) e| ≤
        2*((d:ℝ)/L)+2*((e:ℝ)/L) := by
  refine le_trans (input_close P (fun z => rawSigns x y z * rawSigns u v z)
    (fun a z => tapeSigns x y (z (label b a x)) * tapeSigns u v (z (label b a u)))
    _ (fun a => 2*crossing x y a + 2*crossing u v a) ?_ ?_) ?_
  · intro a z
    exact (prod_dist (raw_abs _ _ _) (tape_abs _ _ _)).trans
      (add_le_add (replace_signs x y hc a z) (replace_signs u v hc' a z))
  · intro a
    have hne : label b a x ≠ label b a u := fun h => ha a (congrArg Prod.snd h)
    exact (array_pair (fun i : Label n b L => tapeLaw n R (P i.1)) hne
      (tapeSigns x y) (tapeSigns u v)).trans
        (congrArg₂ (· * ·) (tape_pair _ _ _ hd) (tape_pair _ _ _ he))
  simp only [mul_add,Finset.sum_add_distrib,mul_left_comm (ProbDist.uniform.pmf _) 2,← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (crossing_le x y hd) (by norm_num))
    (mul_le_mul_of_nonneg_left (crossing_le u v he) (by norm_num))

end

run_cmd do
  for result in #[``input_close, ``input_moment, ``prod_dist, ``input_product] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling

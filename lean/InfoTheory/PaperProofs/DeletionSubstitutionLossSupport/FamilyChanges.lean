import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ChangeScales
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
open Profile (Cell Space knot knot_bound knot_left knot_end prob pair pair_lag interpolate intensity)
open Quadratic (sign)
variable {b m k n R L : ℕ}
noncomputable section

open Translation (row cost energyAt avgEnergy retained coupled mix_energy)
open InfoTheory.Bridge (sum_pmf_mul_comp)
variable [NeZero b] [NeZero L] [NeZero R] {ρ q : ℝ}

open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Quadratic (lagMesh tScale timeMesh meshes)
variable {s T δ : ℝ}


def excess (c δ s : ℝ) (P : Space b m) (z : Word n) :=
  ∑ i, max (c*changesIn z i - δ * intensity s (P i)) 0

theorem excess_nonneg (c δ s : ℝ) (P : Space b m) (z : Word n) : 0 ≤ excess c δ s P z :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem total_changes (c : ℝ) (hd : 0 < δ) (hs : 0 < s) (ht : (b:ℝ)*δ = T)
    (P : Space b m) (z : Word n) :
    c * (∑ x, changeAt z x) ≤ T/s + excess c δ s P z := by
  have hu (i : Fin b) : c*changesIn z i ≤
      δ*s⁻¹ + max (c*changesIn z i-δ * intensity s (P i)) 0 := by
    linarith [mul_le_mul_of_nonneg_left (Profile.intensity_range hs (P i)).2 hd.le,
      le_max_left (c*changesIn z i-δ * intensity s (P i)) 0]
  have hv := Finset.sum_le_sum (s := Finset.univ) fun i _ => hu i
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← mul_assoc,ht,← div_eq_mul_inv] at hv
  rw [← Finset.sum_fiberwise _ (cellAt b) (changeAt z)]
  exact hv

theorem excess_limit (p : Path) (hT : 0 < T) (hs : 0 < s) (ht : (b:ℝ)*δ = T)
    (P : Cell m) :
    Tendsto (fun j => jumpScale p j *
      excessCost (sites p T j) b (tick p s j) (span p j) s P) atTop (𝓝 0) := by
  have hi := (((scaled_cap p hT hs).mul (allowance_limit p hT hs ht P)).sqrt).add
    (scaled_edge p hT ht)
  rw [zero_mul,sqrt_zero,add_zero] at hi
  apply hi.congr'
  filter_upwards [(jump_scale p).2] with j hj
  rw [excessCost]
  conv_rhs => rw [mul_add]
  congr 1
  rw [mul_mul_mul_comm,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hj.1]

variable {B ε : ℝ}

def excessBound (p : Path) (T δ s : ℝ) (b : ℕ) (P : Cell m) (j : ℕ) :=
  jumpScale p j * excessCost (sites p T j) b (tick p s j) (span p j) s P +
    max (jumpScale p j * allowance (sites p T j) b (tick p s j) s P - δ*intensity s P) 0

theorem family_changes (p : Path) (hT : 0 < T) (hd : 0 < δ) (hs : 0 < s)
    (ht : (b:ℝ)*δ = T) (hB : ((m:ℝ)+1)*s = B) (hm : 1 ≤ m) (P : Space b m)
    (he : 0 < ε) :
    ∀ᶠ j in atTop, expectation (family p T s P j) (excess (jumpScale p j) δ s P) ≤
      T/(2*B)+ε := by
  have hu (i : Fin b) : Tendsto (excessBound p T δ s b (P i)) atTop (𝓝 (δ/(2*B))) := by
    have h := (excess_limit p hT hs ht (P i)).add
      (((allowance_limit p hT hs ht (P i)).sub_const (δ*intensity s (P i))).max
        (tendsto_const_nhds (x := (0:ℝ))))
    have hb : 0 < B := by rw [← hB]; positivity
    rw [zero_add,rate,hB,show δ*(intensity s (P i)+1/(2*B))-δ*intensity s (P i)=δ/(2*B)
      by ring,max_eq_left (by positivity)] at h
    exact h
  have hv := tendsto_finsetSum (s := Finset.univ) fun i _ => hu i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc,ht] at hv
  filter_upwards [hv.eventually (gt_mem_nhds (lt_add_of_pos_right _ he)),(jump_scale p).2]
    with j hj hc
  apply le_trans _ hj.le
  unfold expectation excess
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ => scaled_excess hs hm P i hc.1 _

end

run_cmd do
  for result in #[``excess_nonneg, ``total_changes, ``excess_limit, ``family_changes] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling

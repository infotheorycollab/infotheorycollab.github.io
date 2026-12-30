import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LagTicks
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LagSignal
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
open Profile (Cell Space knot knot_bound knot_left knot_end prob pair pair_lag interpolate intensity)
open Quadratic (sign)
variable {b m k n R L : ℕ}
noncomputable section

def area (P : Cell m) :=
  ∑ j, ∫ t in (0:ℝ)..1, interpolate P j t ^ 2

def tickEnergy (R : ℕ) (P : Cell m) := ∑ d : Fin ((m+1)*R), corr R P d.val ^ 2

theorem affine_sum (l r : ℝ) (hR : 0 < R) :
    (∑ u : Fin R, ((1-u.val/(R:ℝ))*l+u.val/(R:ℝ)*r)^2) =
      R*((l^2+l*r+r^2)/3) + (l^2-r^2)/2 + (r-l)^2/(6*R) := by
  have hr := (Nat.cast_pos (α := ℝ)).mpr hR
  let F (x : ℝ) := x*l^2 + x*(x-1)*l*(r-l)/R +
    x*(x-1)*(2*x-1)*(r-l)^2/(6*(R:ℝ)^2)
  have he (u : Fin R) : ((1-u.val/(R:ℝ))*l+u.val/(R:ℝ)*r)^2 =
      F ((u.val+1:ℕ):ℝ) - F u.val := by
    unfold F
    push_cast
    field_simp
    ring
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun u => F ((u+1:ℕ):ℝ) - F u),
    Finset.sum_range_sub (fun u => F u)]
  unfold F
  push_cast
  field_simp
  ring

theorem lag_energy (P : Cell m) (hR : 0 < R) (j : Fin (m+1)) :
    ∑ u : Fin R, corr R P (u.val+R*j.val)^2 ≤
      R * (∫ t in (0:ℝ)..1, interpolate P j t ^ 2) + 2 := by
  have hr : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have he (u : Fin R) : corr R P (u.val+R*j.val) = interpolate P j (u.val/(R:ℝ)) := by
    rw [corr_on P hR j (by rw [Nat.add_mul_div_left _ _ hR,Nat.div_eq_of_lt u.isLt,zero_add])]
    congr 1
    push_cast
    have hp : 0 < (R:ℝ) := by linarith
    field_simp
    ring
  simp_rw [he,interpolate]
  rw [affine_sum _ _ hR,Profile.linear_integral]
  let l := knot P j.castSucc
  let r := knot P j.succ
  have hl := knot_bound P j.castSucc
  have hu := knot_bound P j.succ
  have h1 : l^2 ≤ 1 := by unfold l; nlinarith [sq_abs (knot P j.castSucc),abs_nonneg (knot P j.castSucc)]
  have h2 : r^2 ≤ 1 := by unfold r; nlinarith [sq_abs (knot P j.succ),abs_nonneg (knot P j.succ)]
  have hv : (r-l)^2/(6*R) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (r+l)]
  unfold l r at *
  linarith [sq_nonneg (knot P j.succ)]

theorem tick_energy (P : Cell m) (hR : 0 < R) :
    tickEnergy R P ≤ R*area P+2*(m+1:ℝ) := by
  rw [tickEnergy,← Equiv.sum_comp (finProdFinEquiv (m := m+1) (n := R))
    (fun a => corr R P a.val ^ 2),Fintype.sum_prod_type]
  apply le_trans (Finset.sum_le_sum fun j _ => lag_energy P hR j)
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  simp [area,mul_comm]

theorem area_signal (P : Space b m) {δ s : ℝ} (hd : 0 ≤ δ) (hs : 0 ≤ s) :
    ‖Profile.signal δ s P‖^2 = ∑ i, δ*s*area (P i) := by
  simp only [Profile.signal_sq hd hs,area,Finset.mul_sum]

end

run_cmd do
  for result in #[``affine_sum, ``lag_energy, ``tick_energy, ``area_signal] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling

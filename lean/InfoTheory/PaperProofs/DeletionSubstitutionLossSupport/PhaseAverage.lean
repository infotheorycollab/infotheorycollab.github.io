import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LagTicks
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
open Profile (Cell Space knot knot_bound knot_left knot_end prob pair pair_lag interpolate intensity)
open Quadratic (sign)
variable {b m k n R L : ℕ}
noncomputable section

variable [NeZero R]

def phaseScore (R : ℕ) (P : Cell m) (d a : ℕ) :=
  within P (a/R) ((a%R+d)/R)

theorem phase_sum (P : Cell m) (d : ℕ) :
    ∑ a : Fin ((m+1)*R), phaseScore R P d a.val =
      ((m+1:ℝ)*R)*corr R P d := by
  have hR := NeZero.pos R
  rw [← Equiv.sum_comp (finProdFinEquiv (m := m+1) (n := R))
    (fun a => phaseScore R P d a.val),Fintype.sum_prod_type,Finset.sum_comm]
  have hf (r : Fin R) (j : Fin (m+1)) :
      phaseScore R P d (finProdFinEquiv (j,r)).val =
        within P j.val ((r.val+d)/R) := by
    change phaseScore R P d (r.val+R*j.val) = _
    rw [phaseScore,Nat.add_mul_div_left _ _ hR,Nat.div_eq_of_lt r.isLt,zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt r.isLt]
  have he (r : Fin R) : node P ((r.val+d)/R) =
      if r.val+d%R < R then node P (d/R) else node P (d/R+1) := by
    rw [Nat.add_div hR,Nat.mod_eq_of_lt r.isLt,Nat.div_eq_of_lt r.isLt,zero_add]
    split_ifs <;> first | rfl | omega | contradiction
  simp_rw [hf,within_sum,he]
  rw [← Finset.mul_sum,split_sum _ _ (Nat.mod_lt d hR).le,corr]
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  field_simp

theorem phase_shift (P : Cell m) (x d : ℕ) :
    ∑ a : Fin ((m+1)*R), ProbDist.uniform.pmf a *
      phaseScore R P d ((x+a.val)%((m+1)*R)) = corr R P d := by
  let k := (m+1)*R
  have hk : 0 < k := Nat.mul_pos (Nat.succ_pos _) (NeZero.pos R)
  let u : Fin k := ⟨x%k,Nat.mod_lt x hk⟩
  have h (a : Fin k) : (x+a.val)%k = (u+a).val := by
    rw [Fin.val_add]
    exact (Nat.mod_add_mod _ _ _).symm
  have hh : ∑ a : Fin k, phaseScore R P d ((x+a.val)%k) =
      ∑ a : Fin k, phaseScore R P d a.val := by
    simp_rw [h]
    exact Equiv.sum_comp (Equiv.addLeft u) (fun a => phaseScore R P d a.val)
  simp only [ProbDist.uniform,Fintype.card_fin,← Finset.mul_sum]
  unfold k at hh
  rw [hh,phase_sum,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr (NeZero.pos R)
  field_simp

theorem corr_one (P : Cell m) (hm : 1 ≤ m) {s : ℝ} (hs : 0 < s) :
    (1-corr R P 1)/2 =
      ((1-1/(m+1:ℝ))*intensity s P+1/(2*((m+1:ℝ)*s)))*s/R := by
  have hR := NeZero.pos R
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  let j : Fin (m+1) := ⟨1,by omega⟩
  have hz : node P 0 = 1 := Profile.knot_zero P
  have ho : node P 1 = (1-1/(m+1:ℝ))*pair P 0 j := by
    unfold node
    rw [show (⟨min 1 (m+1),by omega⟩ : Fin (m+2)) = j.castSucc by
      exact Fin.ext (min_eq_left (by omega)),knot_left]
    simp [j]
  rw [intensity,show (⟨min 1 m,by omega⟩ : Fin (m+1)) = j from Fin.ext (min_eq_left hm)]
  rcases (show 1 ≤ R from hR).eq_or_lt with h|h
  · subst R
    simp only [corr,Nat.mod_self,Nat.div_one,ho,Nat.cast_one,Nat.cast_zero,zero_div,sub_zero,
      one_mul,zero_mul,add_zero]
    field_simp
    ring
  rw [corr,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,hz,zero_add,ho,Nat.cast_one]
  field_simp
  ring

end

run_cmd do
  for result in #[``phase_sum, ``phase_shift, ``corr_one] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling

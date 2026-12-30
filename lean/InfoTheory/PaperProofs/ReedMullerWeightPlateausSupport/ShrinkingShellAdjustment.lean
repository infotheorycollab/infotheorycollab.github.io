import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.LatticeNearHalf
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ShrinkingShellLift

/-! Matching the inner four-weight lattice to an outer shrinking shell. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open CssStabilizerGvBarriers ReedMullerGeneralDmc

private theorem zero_prefix_shell_le {p n r w : ℕ} :
    weightCount (indexedReedMuller n r) w ≤ weightCount (indexedReedMuller (p+n) (r+p)) w := by
  have h := prefix_exact_shell_with_correction (w := w) (r := r)
    (0 : BitVector p) (0 : BitVector (p+n) → ZMod 2)
    (Submodule.zero_mem _) (fun _ => rfl)
  simpa [rmWordWeight] using h

/-- Round an inner count to a four-weight shell and lift it into the
outer ball. For an outer lattice weight the lift reaches the outer
shell itself. The loss in weight is bounded by four plus the uniform
valuation-one correction budget. -/
theorem shrinking_shell_four_adjustment {p n r w : ℕ}
    (hp : 2 ≤ p) (hm : 100 ≤ p+n)
    (hLat : reedMullerLatticeStep (p+n) (r+p) = if p+n ≤ 2*(r+p) then 2 else 4)
    (hBudget : 3/(2:ℝ)^(((p+n:ℕ):ℝ)/7) < (w:ℝ)/(2:ℝ)^(p+n)) :
    ∃ v out : ℕ, 4 ∣ v ∧ v ≤ out ∧ out ≤ w ∧
      (reedMullerLatticeStep (p+n) (r+p) ∣ w → out = w) ∧
      ((w-v:ℕ):ℝ)/(2:ℝ)^(p+n) ≤ 4/(2:ℝ)^(p+n)+3/(2:ℝ)^(((p+n:ℕ):ℝ)/7) ∧
      weightCount (indexedReedMuller n r) v ≤
        weightCount (indexedReedMuller (p+n) (r+p)) out := by
  by_cases h₄ : 4 ∣ w
  · exact ⟨w,w,h₄,le_rfl,le_rfl,fun _ => rfl,by simp; positivity,zero_prefix_shell_le⟩
  by_cases hD : reedMullerLatticeStep (p+n) (r+p) ∣ w
  · have hDeg : p+n ≤ 2*(r+p) := by
      by_contra! h
      rw [hLat,if_neg (not_le.mpr h)] at hD
      exact h₄ hD
    obtain ⟨g,hgC,⟨hg₂,hg₄⟩,hgW,hgZ⟩ := exists_bitOne_gadget_outside_zero_prefix hp hm hDeg
    let v := w-rmWordWeight g
    have hglt : rmWordWeight g < w := by
      exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity : 0 < (2:ℝ)^(p+n))).1
        (hgW.trans_lt hBudget)
    have hw₂ : 2 ∣ w := by simpa only [hLat,if_pos hDeg] using hD
    have hv₄ : 4 ∣ v := by
      have h₂w := Nat.mod_eq_zero_of_dvd hw₂
      have h₂g := Nat.mod_eq_zero_of_dvd hg₂
      have h₄w : w%4 ≠ 0 := fun h => h₄ (Nat.dvd_of_mod_eq_zero h)
      have h₄g : rmWordWeight g%4 ≠ 0 := fun h => hg₄ (Nat.dvd_of_mod_eq_zero h)
      apply Nat.dvd_of_mod_eq_zero
      dsimp [v]
      omega
    have hSum : v+rmWordWeight g = w := by dsimp [v]; omega
    have hSub : w-v = rmWordWeight g := by omega
    refine ⟨v,w,hv₄,by omega,le_rfl,fun _ => rfl,?_,?_⟩
    · rw [hSub]
      exact hgW.trans (le_add_of_nonneg_left (by positivity))
    · simpa only [hSum] using prefix_exact_shell_with_correction (w := v)
        (0 : BitVector p) g hgC hgZ
  · let v := 4*(w/4)
    have hv : v ≤ w := by dsimp [v]; omega
    have hv₄ : 4 ∣ v := dvd_mul_right 4 _
    refine ⟨v,v,hv₄,le_rfl,hv,fun h => (hD h).elim,?_,zero_prefix_shell_le⟩
    have hd : w-v ≤ 4 := by dsimp [v]; omega
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hd) (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))

/-- An exact layer of weight at most the radius contributes to the
centered ball. -/
theorem indexedReedMuller_weightCount_le_lowWeightCount {m r j w : ℕ} (h : j ≤ w) :
    weightCount (indexedReedMuller m r) j ≤ rmLowWeightCount m r w := by
  rw [indexedReedMuller_weightCount]
  change Nat.card {c : reedMullerCode m r // rmWordWeight c.val = j} ≤
    Nat.card {c : reedMullerCode m r // rmWordWeight c.val ≤ w}
  let inc : {c : reedMullerCode m r // rmWordWeight c.val = j} →
      {c : reedMullerCode m r // rmWordWeight c.val ≤ w} := fun c => ⟨c.val, c.property.le.trans h⟩
  exact Nat.card_le_card_of_injective inc (fun _ _ hc => Subtype.ext (Subtype.mk.inj hc))

open Lean in
run_cmd do
  for name in #[``shrinking_shell_four_adjustment, ``indexedReedMuller_weightCount_le_lowWeightCount] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus

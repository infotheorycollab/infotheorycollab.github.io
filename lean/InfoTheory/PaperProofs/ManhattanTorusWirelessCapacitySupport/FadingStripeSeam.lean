import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingStripeSeamGeometry
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingBondMarginals

/-! An explicit finite-size loss for stripe fallback at a column seam. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

variable {m : ℕ} [NeZero m]

private theorem seamRow_one_ne_zero (hm : 5 ≤ m) : (1 : ZMod m) ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
  omega

private theorem seamRow_next_ne (hm : 5 ≤ m) (y : ZMod m) : fadingCyclicNext m y ≠ y := by
  intro h
  apply seamRow_one_ne_zero hm
  change y+1 = y at h
  linear_combination h

private theorem seamRow_next_ne_prev (hm : 5 ≤ m) (y : ZMod m) :
    fadingCyclicNext m y ≠ (fadingCyclicNext m).symm y := by
  intro h
  have h' : (2 : ZMod m) = 0 := by
    change y+1 = y-1 at h
    linear_combination h
  apply (by decide : (2 : ℕ) ≠ 0)
  calc
    2 = (2 : ZMod m).val := (ZMod.val_ofNat_of_lt (show (2 : ℕ) < m by omega)).symm
    _ = (0 : ZMod m).val := congrArg ZMod.val h'
    _ = 0 := ZMod.val_zero

open Classical in
private def seamFullActive {k : ℕ} [NeZero k] (ω : FadingStripeRectangleBond (k := k) (m := m) → Bool) :
    Finset (FadingStripeRectangle (k := k) (m := m)) :=
  Finset.univ.filter (fadingStripeActive (fadingCyclicNext k) (fadingCyclicNext m)
    (fun v => ω (false,v)) (fun v => ω (true,v)))

private theorem seamFullActive_card_le {k : ℕ} [NeZero k] (hm : 5 ≤ m) (hwidth : 4*k ≤ m)
    (ω : FadingTorusBond m → Bool) :
    (seamFullActive (ω ∘ stripeSeamBondEmbed hwidth)).card ≤
      collisionMatchingNumber (fadingTorusGraph (by omega : 2 ≤ m) ω) + 3*m := by
  classical
  let full := seamFullActive (ω ∘ stripeSeamBondEmbed hwidth)
  let kept := full.filter stripeSeamRetain
  have hbound : kept.card ≤ collisionMatchingNumber (fadingTorusGraph (by omega : 2 ≤ m) ω) := by
    apply fadingStripe_selection_le_matching (fadingCyclicNext k) (fadingCyclicNext m)
      (fun v => ω (stripeSeamBondEmbed hwidth (false,v))) (fun v => ω (stripeSeamBondEmbed hwidth (true,v)))
      (seamRow_next_ne hm) kept (fun v hv => (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2)
      (fadingTorusGraph (by omega : 2 ≤ m) ω) (stripeSeamEmbed hwidth)
    intro i hi j hj
    exact stripeSeam_adj_iff (by omega) hwidth (seamRow_next_ne hm) ω _ _
      (stripeSeamRetain_sender i (Finset.mem_filter.mp hi).2)
      (stripeSeamRetain_receiver j (Finset.mem_filter.mp hj).2)
  have hparts := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset stripeSeamRetain full)
  have hsubset : full \ kept ⊆ (Finset.univ.filter fun v => ¬stripeSeamRetain v) := by
    intro v hv
    obtain ⟨hfull, hnot⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hnot (Finset.mem_filter.mpr ⟨hfull,h⟩)⟩
  have hlost := (Finset.card_le_card hsubset).trans (stripeSeam_omitted_card_le (k := k) (m := m))
  change (full \ kept).card + kept.card = full.card at hparts
  change full.card ≤ _
  omega

private theorem fadingStripeBound_unit {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    0 ≤ fadingStripeBound p ∧ fadingStripeBound p ≤ 1 := by
  have hp₂ : p^2 ≤ 1 := by nlinarith only [mul_nonneg hp₀ (sub_nonneg.mpr hp₁), hp₁]
  have h₁ : (1-p)^2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h₂ : (1-p^2)^2 ≤ 1 := pow_le_one₀ (by linarith) (by nlinarith [sq_nonneg p])
  have hprod : p*(1-p)^2*(1-p^2)^2 ≤ p := by
    calc
      p*(1-p)^2*(1-p^2)^2 ≤ p*(1-p)^2*1 := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ ≤ p := by rw [mul_one]; simpa using mul_le_mul_of_nonneg_left h₁ hp₀
  unfold fadingStripeBound
  exact ⟨by positivity, by linarith⟩

/-- Keeping the non-wrapping interior gives the same stripe lower
polynomial with an explicit loss of at most `6 / m` on general tori. -/
theorem fadingTorusStripe_seam_lower (hm : 5 ≤ m) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    fadingStripeBound p - 6/(m : ℝ) ≤
      fadingExpectation (fadingBondMass p) (fun ω =>
        (collisionMatchingNumber (fadingTorusGraph (by omega : 2 ≤ m) ω) : ℝ)) / (m : ℝ)^2 := by
  classical
  let k := m/4
  have hk : 0 < k := by dsimp [k]; omega
  letI : NeZero k := ⟨hk.ne'⟩
  have hwidth : 4*k ≤ m := by dsimp [k]; omega
  let e := stripeSeamBondEmbed hwidth
  let graph := fadingTorusGraph (by omega : 2 ≤ m)
  let E := fadingExpectation (fadingBondMass p) (fun ω => (collisionMatchingNumber (graph ω) : ℝ))
  have hfull := fadingBondExpectation_marginal p e (fun ω => ((seamFullActive ω).card : ℝ))
  have hnum : Fintype.card (FadingStripeRectangle (k := k) (m := m)) = 4*k*m := by
    simp only [FadingStripeRectangle, FadingStripeVertex, Fintype.card_prod, Fintype.card_fin, ZMod.card, mul_assoc]
  have hcount : fadingExpectation (fadingBondMass p) (fun ω => ((seamFullActive (ω ∘ e)).card : ℝ)) =
      (4 : ℝ)*k*m*fadingStripeBound p := by
    rw [hfull]
    have h := fadingStripe_expected_count (fadingCyclicNext k) (fadingCyclicNext m) (seamRow_next_ne hm)
      (seamRow_next_ne_prev hm) p
    rw [hnum] at h
    simpa only [seamFullActive, Nat.cast_mul, Nat.cast_ofNat] using h
  have hbound := Finset.sum_le_sum (s := Finset.univ) fun (ω : FadingTorusBond m → Bool) _ =>
    mul_le_mul_of_nonneg_left
      (show ((seamFullActive (ω ∘ e)).card : ℝ) ≤ (collisionMatchingNumber (graph ω) : ℝ) + 3*m from
        by exact_mod_cast seamFullActive_card_le hm hwidth ω) (fadingBondMass_nonneg hp₀ hp₁ ω)
  change fadingExpectation (fadingBondMass p) (fun ω => ((seamFullActive (ω ∘ e)).card : ℝ)) ≤ _ at hbound
  rw [hcount] at hbound
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, fadingBondMass_sum, one_mul] at hbound
  change (4 : ℝ)*k*m*fadingStripeBound p ≤ E+3*m at hbound
  have hgap : (m : ℝ)-4*k ≤ 3 := by
    have hh : m ≤ 3+4*k := by dsimp [k]; omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast hh)
  have hrem := mul_le_mul hgap (fadingStripeBound_unit hp₀ hp₁).2 (fadingStripeBound_unit hp₀ hp₁).1 (by norm_num : 0 ≤ (3 : ℝ))
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hrem' := mul_le_mul_of_nonneg_right hrem hm₀.le
  change fadingStripeBound p - 6/(m : ℝ) ≤ E / (m : ℝ)^2
  apply (le_div_iff₀ (sq_pos_of_pos hm₀)).2
  have he : (fadingStripeBound p - 6/(m : ℝ))*(m : ℝ)^2 = fadingStripeBound p*(m : ℝ)^2 - 6*m := by
    field_simp [hm₀.ne']
  rw [he]
  nlinarith only [hbound, hrem']

open Lean Elab Command in
run_cmd do
  let n := ``fadingTorusStripe_seam_lower
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

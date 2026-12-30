import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexLayerLaw

/-! A multiplicative comparison of independent layer frequencies that
allows rounding and unequal compartment sizes in the design. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset

variable {Ω : Type*} [Fintype Ω] {D : ℕ}

def Near (u q δ : ℝ) : Prop :=
  u ∈ Set.Icc (0:ℝ) 1 ∧ u ≤ Real.exp δ*q ∧ 1-u ≤ Real.exp δ*(1-q)

theorem near_mass_le {q δ : ℝ} {u : Fin D → ℝ} (hu : ∀ j, Near (u j) q δ)
    (b : Fin D → Bool) :
    bernoulliCubeMass u b ≤ Real.exp (D*δ)*bernoulliCubeMass (fun _ => q) b := by
  have he : Real.exp (D*δ) = ∏ _j : Fin D, Real.exp δ := by simp [Real.exp_nat_mul]
  rw [he,bernoulliCubeMass,bernoulliCubeMass,← prod_mul_distrib]
  apply prod_le_prod₀
  · intro j _
    split
    · exact (hu j).1.1
    · exact sub_nonneg.mpr (hu j).1.2
  · intro j _
    split
    · exact (hu j).2.1
    · exact (hu j).2.2

theorem near_type_le (J : Fin D → Ω → Bool)
    {q δ : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1)
    {u : Fin D → ℝ} (hu : ∀ j, Near (u j) q δ)
    (h : ∀ j, weight (fun x => J j x = true) = (Fintype.card Ω:ℝ)*u j)
    (Y : ℕ) (hY : Y ≤ D) :
    weight (fun x : Fin D → Ω => (univ.filter (fun j => J j (x j))).card = Y) ≤
      (Fintype.card (Fin D → Ω):ℝ)*Real.exp (D*δ-D*binaryKL ((Y:ℝ)/D) q) := by
  classical
  let P (b : Fin D → Bool) := (univ.filter fun j => b j).card = Y
  rw [weight_mapping (fun (x : Fin D → Ω) j => J j (x j)) P]
  simp_rw [layer_law J u h]
  have hs := sign_type_le (univ : Finset (Fin D)) (fun _ => q)
    (fun _ => Set.Ioo_subset_Icc_self hq) hq (fun _ _ => rfl) Y (by simpa)
  rw [card_univ,Fintype.card_fin] at hs
  rw [sub_eq_add_neg,Real.exp_add,← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left hs
    (by positivity : (0:ℝ) ≤ (Fintype.card (Fin D → Ω):ℝ)*Real.exp (D*δ)))
  rw [mul_sum]
  apply sum_le_sum
  intro b _
  unfold P
  split_ifs
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (near_mass_le hu b) (by positivity)
  · simp

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``near_type_le
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"

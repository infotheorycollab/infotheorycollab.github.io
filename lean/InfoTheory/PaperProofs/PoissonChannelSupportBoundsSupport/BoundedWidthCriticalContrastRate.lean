import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryCriticalBranch

/-! # The actual central contrast on the optimized binary branch -/

open Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The optimized binary prior and its local critical point attain a contrast
within order (b⁻²) of the Gaussian contrast on a fixed width interval. -/
theorem centered_poisson_binary_critical_contrast_O_inv_sq {aStar : ℝ}
    (haStar : 0 < aStar) (hroot : symBinaryGaussContrast aStar = 0) :
    ∃ δ B K D : ℝ, 0 < δ ∧ δ ≤ aStar / 4 ∧ 0 < B ∧ 0 ≤ K ∧ 0 ≤ D ∧
      ∀ {a b : ℝ}, a ∈ Icc (aStar - δ) (aStar + δ) → B ≤ b →
        ∃ p ∈ Icc (1 / 4 : ℝ) (3 / 4), ∃ t ∈ Ioo (-δ) δ,
          centeredPoissonBinaryEndpointDifference b a p = 0 ∧
          |p - 1 / 2| ≤ D / b ∧
          IsMaxOn (binaryMI (b ^ 2) (2 * b * a + a ^ 2)) (Icc (0 : ℝ) 1) p ∧
          let r := b + a / 2
          let P := 2 * b * a + a ^ 2
          let f := fun s => poissonKL ((r + s / 2) ^ 2) (twoPointQ (b ^ 2) P p)
          deriv f t = 0 ∧
          |poissonBinaryRowContrast (b ^ 2) P ((r + t / 2) ^ 2) p -
            symBinaryGaussContrast a| ≤ K / b ^ 2 := by
  obtain ⟨δ, c, B₀, D, hδ, hδa, hc, hB₀, hD, hbranch⟩ :=
    centered_poisson_binary_critical_branch_at_gauss_root haStar hroot
  let a₀ := aStar - δ
  let A := aStar + δ
  have ha₀ : 0 < a₀ := by unfold a₀; linarith only [haStar, hδa]
  have haA : a₀ ≤ A := by unfold a₀ A; linarith only [hδ]
  have hA : 0 ≤ A := ha₀.le.trans haA
  obtain ⟨C₁, hC₁, hP⟩ := stationary_poisson_binary_contrast_perturbation ha₀ haA hD hc
  obtain ⟨C₂, hC₂, hG⟩ := poisson_binary_contrast_O_inv_sq hA
  let B := max B₀ (2 * A + 2)
  have hB : 0 < B := hB₀.trans_le (le_max_left _ _)
  refine ⟨δ, B, C₁ + C₂, D, hδ, hδa, hB, add_nonneg hC₁ hC₂, hD,
    fun {a b} ha hb => ?_⟩
  have hb₀ : B₀ ≤ b := (le_max_left _ _).trans hb
  have hbA : 2 * A + 2 ≤ b := (le_max_right _ _).trans hb
  obtain ⟨p, hp, hstat, hpRate, hopt, hcurve, t, ht, _⟩ := hbranch ha hb₀
  refine ⟨p, hp, t, ht.1, hstat, hpRate, hopt, ht.2, ?_⟩
  have h₁ := hP ha hbA hp hpRate hδ.le (Ioo_subset_Icc_self ht.1) ht.2
    (fun s hs => (hcurve s hs).1) (fun s hs => (hcurve s hs).2)
  have h₂ := hG (a := a) (b := b) (ha₀.le.trans ha.1) ha.2 hbA
  have h := abs_sub_le
    (poissonBinaryRowContrast (b ^ 2) (2 * b * a + a ^ 2) ((b + a / 2 + t / 2) ^ 2) p)
    (symBinaryPoissonContrast b a) (symBinaryGaussContrast a)
  exact (h.trans (add_le_add h₁ h₂)).trans_eq (by ring)

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centered_poisson_binary_critical_contrast_O_inv_sq
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"

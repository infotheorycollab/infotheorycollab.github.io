import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.CitedInputs

/-!
# Instances of the cited disk theorem

Nonvacuity checks for `HolomorphicDiskTheorem`: a singular curve, where no smooth graph exists in
one of the coordinates, and the degenerate case of a map that vanishes identically.
-/

open Filter Topology Metric Set

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

/-- The conclusion of `HolomorphicDiskTheorem` at one zero. -/
def HasDisk (F : ℂ × ℂ → ℂ × ℂ) (U : Set (ℂ × ℂ)) (a : ℂ × ℂ) : Prop :=
  ∃ γ : ℂ → ℂ × ℂ, DifferentiableOn ℂ γ (ball 0 1) ∧ γ 0 = a ∧
    (∀ w ∈ ball (0 : ℂ) 1, γ w ∈ U ∧ F (γ w) = 0) ∧ ∃ w ∈ ball (0 : ℂ) 1, γ w ≠ a

/-- The cusp `z₁³ = z₂²`: the origin is a nonisolated zero and `w ↦ (w², w³)` is a disk of zeros. -/
theorem disk_cusp :
    let F : ℂ × ℂ → ℂ × ℂ := fun z => (z.1 ^ 3 - z.2 ^ 2, 0)
    Differentiable ℂ F ∧ F 0 = 0 ∧ (∃ᶠ z in 𝓝[≠] (0 : ℂ × ℂ), F z = 0) ∧ HasDisk F univ 0 := by
  intro F
  have hγ : Continuous fun w : ℂ => ((w ^ 2, w ^ 3) : ℂ × ℂ) := by fun_prop
  have hz : ∀ w : ℂ, F (w ^ 2, w ^ 3) = 0 := fun w => Prod.ext (by simp only [F]; ring_nf; rfl) rfl
  have hne : ∀ w : ℂ, w ≠ 0 → ((w ^ 2, w ^ 3) : ℂ × ℂ) ≠ 0 := fun w hw h =>
    hw (pow_eq_zero_iff two_ne_zero |>.mp (congrArg Prod.fst h))
  refine ⟨by fun_prop, by simp [F], ?_, fun w => (w ^ 2, w ^ 3), by fun_prop, by simp,
    fun w _ => ⟨trivial, hz w⟩, 1 / 2, by simp; norm_num, hne _ (by norm_num)⟩
  have h1 : Tendsto (fun w : ℂ => ((w ^ 2, w ^ 3) : ℂ × ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun w hw => hne w hw⟩
    have := hγ.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact h1.frequently (Frequently.of_forall fun w => hz w)

/-- The degenerate case `F ≡ 0` on an open set: a small straight disk of zeros. -/
theorem disk_zero {U : Set (ℂ × ℂ)} (hU : IsOpen U) {a : ℂ × ℂ} (ha : a ∈ U) :
    HasDisk (fun _ => 0) U a := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hU a ha
  refine ⟨fun w => a + ((ε / 2 : ℝ) * w, 0), by fun_prop, by simp, fun w hw => ⟨hb ?_, rfl⟩,
    1 / 2, by simp; norm_num, ?_⟩
  · rw [mem_ball_zero_iff] at hw
    rw [mem_ball_iff_norm, add_sub_cancel_left, Prod.norm_def, norm_zero, max_lt_iff]
    refine ⟨?_, hε⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg w]
  · intro h
    have h1 := congrArg Prod.fst (add_eq_left.mp h)
    simp only [Prod.fst_zero, mul_eq_zero, Complex.ofReal_eq_zero] at h1
    rcases h1 with h1 | h1
    · linarith
    · norm_num at h1

end InfoTheory.PaperProofs.PolygonalGaussianSupport

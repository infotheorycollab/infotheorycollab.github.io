import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith

/-! Dimension ten. Residual estimates for arbitrary measurement operators. -/
noncomputable section
namespace InfoTheory.PaperProofs.Dimension10MubRigidity

abbrev Vec := EuclideanSpace ℂ (Fin 10)
abbrev Op := Vec →L[ℂ] Vec

def deviation (r : ℝ) (x : Vec) : EuclideanSpace ℝ (Fin 10) :=
  WithLp.toLp 2 fun j => ‖x j‖ - r

def residual (r : ℝ) (x : Vec) : ℝ := ‖deviation r x‖

theorem residual_le (r : ℝ) (x y : Vec) :
    residual r x ≤ residual r y + ‖x - y‖ := by
  have h : ‖deviation r x - deviation r y‖ ≤ ‖x - y‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    change ‖(‖x j‖ - r) - (‖y j‖ - r)‖ ≤ ‖x j - y j‖
    rw [sub_sub_sub_cancel_right, Real.norm_eq_abs]
    exact abs_norm_sub_norm_le _ _
  unfold residual
  exact sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans h)

def level : ℝ := 1 / Real.sqrt 10
def Flat (x : Vec) : Prop := ∀ j, ‖x j‖ = level

theorem project (x : Vec) : ∃ y : Vec, Flat y ∧ ‖y - x‖ = residual level x := by
  have hr : 0 ≤ level := by unfold level; positivity
  have point (z : ℂ) : ∃ w : ℂ, ‖w‖ = level ∧ ‖w - z‖ = |‖z‖ - level| := by
    by_cases hz : z = 0
    · subst z
      exact ⟨level, by simp [hr], by simp [hr]⟩
    have hn := norm_pos_iff.mpr hz
    refine ⟨(level / ‖z‖) • z, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']
    · have he : (level / ‖z‖) • z - z = (level / ‖z‖ - 1) • z := by
        rw [sub_smul, one_smul]
      rw [he, norm_smul, Real.norm_eq_abs]
      calc
        _ = |(level / ‖z‖ - 1) * ‖z‖| := by rw [abs_mul, abs_of_pos hn]
        _ = _ := by rw [sub_mul, div_mul_cancel₀ _ hn.ne', one_mul, abs_sub_comm]
  choose y hy hd using fun j => point (x j)
  refine ⟨WithLp.toLp 2 y, hy, ?_⟩
  unfold residual
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  change ‖y j - x j‖ ^ 2 = ‖‖x j‖ - level‖ ^ 2
  rw [hd, Real.norm_eq_abs]

def Gap (A B : Op) : Prop :=
  ∀ x, Flat x → 0.09 < max (residual level (A x)) (residual level (B x))

/-- The all-vector conclusion of the unextendibility theorem given its numerical part. -/
theorem all_vectors (A B : Op) (ha : Isometry A) (hb : Isometry B) (gap : Gap A B)
    (x : Vec) : 0.045 < max (residual level x)
      (max (residual level (A x)) (residual level (B x))) := by
  obtain ⟨y, hy, hd⟩ := project x
  have aux (T : Op) (ht : Isometry T) :
      residual level (T y) ≤ residual level (T x) + residual level x := by
    have h := residual_le level (T y) (T x)
    rwa [← dist_eq_norm, ht.dist_eq, dist_eq_norm, hd] at h
  by_contra! h
  rw [max_le_iff, max_le_iff] at h
  apply (gap y hy).not_ge
  exact max_le (by linarith [aux A ha, h.1, h.2.1]) (by linarith [aux B hb, h.1, h.2.2])

/-- The operator ball corollary needs no assumption that the perturbed maps are unitary. -/
theorem ball (A B U V : Op) (gap : Gap A B)
    (near : max ‖U - A‖ ‖V - B‖ ≤ 0.09)
    (x : Vec) (hx : ‖x‖ = 1) (hf : Flat x)
    (hu : residual level (U x) = 0) (hv : residual level (V x) = 0) : False := by
  have aux (T W : Op) (hw : residual level (W x) = 0) :
      residual level (T x) ≤ ‖W - T‖ := by
    have h := residual_le level (T x) (W x)
    rw [hw, zero_add, norm_sub_rev] at h
    exact h.trans (by simpa [hx] using (W - T).le_opNorm x)
  exact (gap x hf).not_ge ((max_le_max (aux A U hu) (aux B V hv)).trans near)

run_cmd do
  for result in #[``residual_le, ``project, ``all_vectors, ``ball] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.Dimension10MubRigidity

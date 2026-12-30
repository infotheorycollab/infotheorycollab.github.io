import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiWardenKLBudget

/-! Theorem 1, Step 3, KL. Bounded first moments of rescaled weights
and shifts from the same exponential estimate along the separator. -/

open InfoTheory InfoTheory.Bridge Finset Real Filter
open scoped InnerProductSpace Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {Z I : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def multiWardenWeight (x : Fin n → Option I) : ℝ :=
  ((univ.filter fun j => (x j).isSome).card:ℝ) / √(n:ℝ)

/-- Joint domination of weight and shift by projection on a single unit vector. -/
theorem multiWarden_separator [Nonempty I] (u : I → E) (d : I → ℝ)
    (hgeom : ProjectionGeometry u d) :
    ∃ (g : E) (C : ℝ), ‖g‖ = 1 ∧ 0 ≤ C ∧ ∀ n : ℕ, ∀ x : Fin n → Option I,
      multiWardenWeight x + ‖multiWardenShift u x‖ ≤ C * ⟪g,multiWardenShift u x⟫_ℝ := by
  obtain ⟨h,a,ha,hi,hsep⟩ := hgeom.1
  have hh : 0 < ‖h‖ := by
    apply norm_pos_iff.mpr
    intro he
    obtain ⟨i⟩ := ‹Nonempty I›
    have := hi i
    rw [he,inner_zero_left] at this
    exact ha.not_ge this
  let b := ∑ i, ‖u i‖
  have hb : 0 ≤ b := sum_nonneg fun i _ => norm_nonneg _
  refine ⟨‖h‖⁻¹ • h,(1+b)*‖h‖/a,?_,by positivity,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),inv_mul_cancel₀ hh.ne']
  intro n x
  let m := fun i => ((univ.filter fun j => x j = some i).card:ℝ)
  have hm (i) : 0 ≤ m i := Nat.cast_nonneg _
  have hab (i) := abs_of_nonneg (hm i)
  have h1 := (hsep m hm).1
  simp only [hab] at h1
  have h2 : ‖mix u m‖ ≤ b * ∑ i, m i := by
    change ‖∑ i, m i • u i‖ ≤ _
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [norm_smul,Real.norm_eq_abs,hab,mul_comm (m i)]
    exact mul_le_mul_of_nonneg_right (single_le_sum (f := fun j => ‖u j‖)
      (fun _ _ => norm_nonneg _) (mem_univ i)) (hm i)
  have h3 : (∑ i, m i) + ‖mix u m‖ ≤ (1+b)/a * ⟪h,mix u m⟫_ℝ := by
    refine le_trans (b := (1+b) * ∑ i, m i) (by linarith only [h2]) ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1+b))
  rw [multiWardenWeight,multiWarden_active_count]
  change (∑ i, m i)/√(n:ℝ) + ‖(√(n:ℝ))⁻¹ • mix u m‖ ≤
    _ * ⟪‖h‖⁻¹ • h,(√(n:ℝ))⁻¹ • mix u m⟫_ℝ
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),real_inner_smul_left,
    real_inner_smul_right,← div_eq_inv_mul,← add_div]
  refine (div_le_div_of_nonneg_right h3 (sqrt_nonneg _)).trans_eq ?_
  rw [show (1+b)*‖h‖/a = (1+b)/a * ‖h‖ by ring, mul_assoc ((1+b)/a) ‖h‖,
    ← mul_assoc ‖h‖,mul_inv_cancel₀ hh.ne']
  ring

/-- Uniform first moment bound with no receiver or message-count hypothesis. -/
theorem multiWarden_kl_tight [Nonempty I] (P : Option I → ProbDist Z)
    (hQ : ∀ z, 0 < (P none).pmf z)
    (H : Submodule ℝ (EuclideanSpace ℝ Z)) (u : I → H)
    (hu : ∀ i, multiWardenU (P none) (P (some i)) = (u i : EuclideanSpace ℝ Z))
    (hI : ∀ g : H, multiWardenCov (P none) (multiWardenEval (P none)) g g = ‖g‖^2)
    (d : I → ℝ) (hgeom : ProjectionGeometry u d) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (A : Type*) [Fintype A] [Nonempty A] (X : A → Fin n → Option I),
        klNats (multiWardenMixture P X) (iidDist (P none) n) ≤ s^2/2 →
        finiteMean ProbDist.uniform (fun j => multiWardenWeight (X j) + ‖multiWardenShift u (X j)‖)
          ≤ C := by
  obtain ⟨g,c,hg,hc,hx⟩ := multiWarden_separator u d hgeom
  have hg' := hI g
  rw [hg,one_pow] at hg'
  obtain ⟨B,hB,hb⟩ := multiWarden_kl_budget P hQ H u hu g hg' hs
  refine ⟨c * (s + B/s),by positivity,?_⟩
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hb,ht.eventually (eventually_ge_atTop 1)] with n hn h1
  intro A _ _ X hkl
  have hmean := (hn A X hkl).1
  let W : ProbDist A := ProbDist.uniform
  calc
    _ ≤ ∑ j, W.pmf j * (c * ⟪g,multiWardenShift u (X j)⟫_ℝ) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx n (X j)) (W.nonneg j)
    _ = c * finiteMean W (fun j => ⟪g,multiWardenShift u (X j)⟫_ℝ) := by
      unfold finiteMean
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hmean.trans
      (add_le_add le_rfl (div_le_self (div_nonneg hB hs.le) h1))) hc

end

open Lean in
run_cmd do
  for decl in [``multiWarden_separator, ``multiWarden_kl_tight] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

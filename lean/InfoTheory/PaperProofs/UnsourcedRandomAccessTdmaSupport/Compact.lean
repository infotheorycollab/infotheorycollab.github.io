import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.Regret
import Mathlib.Topology.Separation.CompletelyRegular

/-! If one decision rule serves two clean observations for every common shift, then the two
observations differ only in directions orthogonal to the constellation. Compactness turns this into
a finite family of shifts with a uniform loss. -/

namespace InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
open MeasureTheory ProbabilityTheory Real InnerProductSpace Filter Topology
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {M : ℕ}

lemma cost_eq_zero_iff [NeZero M] (C : Fin M → F) (l : Fin M) (v : F) :
    cost C l v = 0 ↔ lik (C l) v = maxLik C v := by
  rw [cost, div_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h => (h.resolve_right (sum_lik_pos C v).ne').symm, fun h => .inl h.symm⟩

lemma lik_shift (a z D : F) : lik a (z + D) = lik a z * exp ⟪a, D⟫ := by
  simp only [lik, ← exp_add, inner_add_right]; congr 1; ring

lemma lik_self_lt {a b : F} (hab : a ≠ b) : lik a b < lik b b := by
  rw [lik, lik, exp_lt_exp, real_inner_self_eq_norm_sq]
  have h1 := norm_sub_sq_real a b
  have h2 : 0 < ‖a - b‖ ^ 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hab); positivity
  linarith

theorem common_label [NeZero M] {C : Fin M → F} (hC : Function.Injective C) {ξ ξ' : F}
    (h : ∀ q, ∃ l, cost C l (ξ + q) + cost C l (ξ' + q) = 0) (a b : Fin M) :
    ⟪C a - C b, ξ' - ξ⟫ = 0 := by
  set D := ξ' - ξ
  have hz : ∀ z, ∃ l, lik (C l) z = maxLik C z ∧ maxLik C (z + D) / maxLik C z = exp ⟪C l, D⟫ := by
    intro z
    obtain ⟨l, hl⟩ := h (z - ξ)
    have h1 := cost_nonneg C l (ξ + (z - ξ))
    have h2 := cost_nonneg C l (ξ' + (z - ξ))
    have e1 := (cost_eq_zero_iff C l _).1 (by linarith : cost C l (ξ + (z - ξ)) = 0)
    have e2 := (cost_eq_zero_iff C l _).1 (by linarith : cost C l (ξ' + (z - ξ)) = 0)
    rw [show ξ + (z - ξ) = z by abel] at e1
    rw [show ξ' + (z - ξ) = z + D by simp only [D]; abel] at e2
    refine ⟨l, e1, ?_⟩
    rw [← e1, ← e2, lik_shift, mul_div_cancel_left₀ _ (lik_pos _ _).ne']
  have hcont : Continuous fun z => maxLik C (z + D) / maxLik C z :=
    ((continuous_maxLik C).comp (by fun_prop)).div (continuous_maxLik C) fun z => (maxLik_pos C z).ne'
  have hsub : (Set.range fun z => maxLik C (z + D) / maxLik C z).Subsingleton := by
    refine (Set.Finite.countable (Set.finite_range fun l => exp ⟪C l, D⟫) : Set.Countable _).isTotallyDisconnected _ ?_
      (isPreconnected_range hcont)
    rintro _ ⟨z, rfl⟩
    obtain ⟨l, _, hl⟩ := hz z
    exact ⟨l, hl.symm⟩
  have hval : ∀ a, maxLik C (C a + D) / maxLik C (C a) = exp ⟪C a, D⟫ := by
    intro a
    obtain ⟨l, h1, h2⟩ := hz (C a)
    have : l = a := by
      by_contra hla
      have := lik_self_lt (hC.ne hla)
      linarith [le_maxLik C (C a) a]
    rwa [this] at h2
  have := hsub ⟨C a, rfl⟩ ⟨C b, rfl⟩
  simp only [hval] at this
  rw [inner_sub_left, exp_injective this, sub_self]

/-- **Uniform separation by finitely many shifts.** -/
theorem finite_shifts [NeZero M] {S : Set (Fin M → F)} (hS : IsCompact S)
    (hinj : ∀ C ∈ S, Function.Injective C) (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ Q : Finset F, ∃ κ : ℝ, 0 < κ ∧ ∀ C ∈ S, ∀ ξ ξ' : F, ‖ξ‖ ≤ R → ‖ξ'‖ ≤ R →
      (∃ a b, η ≤ |⟪C a - C b, ξ' - ξ⟫|) →
      ∃ q ∈ Q, ∀ l, κ ≤ cost C l (ξ + q) + cost C l (ξ' + q) := by
  set P : Set ((Fin M → F) × F × F) :=
    (S ×ˢ (Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R)) ∩
      ⋃ a, ⋃ b, {p | η ≤ |⟪p.1 a - p.1 b, p.2.2 - p.2.1⟫|} with hP
  have hPc : IsCompact P := by
    refine (hS.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).inter_right ?_
    refine isClosed_iUnion_of_finite fun a => isClosed_iUnion_of_finite fun b => ?_
    exact isClosed_le continuous_const (by fun_prop)
  have hcost : ∀ (l : Fin M) (q : F), Continuous fun p : (Fin M → F) × F × F =>
      cost p.1 l (p.2.1 + q) + cost p.1 l (p.2.2 + q) := fun l q =>
    (continuous_cost_comp (C := fun p : (Fin M → F) × F × F => p.1) (fun m => by fun_prop) (by fun_prop) l).add
      (continuous_cost_comp (C := fun p : (Fin M → F) × F × F => p.1) (fun m => by fun_prop) (by fun_prop) l)
  have hloc : ∀ p ∈ P, ∃ q : F, ∃ κ > 0, ∀ᶠ p' in 𝓝 p, ∀ l,
      κ < cost p'.1 l (p'.2.1 + q) + cost p'.1 l (p'.2.2 + q) := by
    rintro ⟨C, ξ, ξ'⟩ ⟨⟨hC, _⟩, hab⟩
    simp only [Set.mem_iUnion, Set.mem_setOf_eq] at hab
    obtain ⟨a, b, hab⟩ := hab
    have : ∃ q, ∀ l, cost C l (ξ + q) + cost C l (ξ' + q) ≠ 0 := by
      by_contra hcon; push Not at hcon
      rw [common_label (hinj C hC) hcon a b, abs_zero] at hab
      linarith
    obtain ⟨q, hq⟩ := this
    have hpos : ∀ l, 0 < cost C l (ξ + q) + cost C l (ξ' + q) := fun l =>
      lt_of_le_of_ne (add_nonneg (cost_nonneg _ _ _) (cost_nonneg _ _ _)) (hq l).symm
    obtain ⟨l₀, hl₀⟩ := Finite.exists_min fun l => cost C l (ξ + q) + cost C l (ξ' + q)
    refine ⟨q, _, half_pos (hpos l₀), eventually_all.2 fun l => ?_⟩
    exact (hcost l q).continuousAt.eventually (lt_mem_nhds (by linarith [hl₀ l, hpos l₀]))
  choose! q κ hκ hev using hloc
  classical
  obtain ⟨t, htP, ht⟩ := hPc.elim_nhds_subcover (fun p => {p' : (Fin M → F) × F × F | ∀ l,
      κ p < cost p'.1 l (p'.2.1 + q p) + cost p'.1 l (p'.2.2 + q p)}) hev
  have hmem : ∀ C ∈ S, ∀ ξ ξ' : F, ‖ξ‖ ≤ R → ‖ξ'‖ ≤ R →
      (∃ a b, η ≤ |⟪C a - C b, ξ' - ξ⟫|) → ∃ p ∈ t, ∀ l,
        κ p < cost C l (ξ + q p) + cost C l (ξ' + q p) := by
    intro C hC ξ ξ' hξ hξ' hab
    have hp : ((C, ξ, ξ') : (Fin M → F) × F × F) ∈ P := by
      refine ⟨⟨hC, by simpa using hξ, by simpa using hξ'⟩, ?_⟩
      simpa only [Set.mem_iUnion, Set.mem_setOf_eq] using hab
    simpa only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop] using ht hp
  rcases t.eq_empty_or_nonempty with rfl | hne
  · refine ⟨∅, 1, one_pos, fun C hC ξ ξ' h1 h2 h3 => ?_⟩
    obtain ⟨p, hp, _⟩ := hmem C hC ξ ξ' h1 h2 h3
    simp at hp
  · obtain ⟨p₀, hp₀, hmin⟩ := t.exists_min_image κ hne
    refine ⟨t.image q, κ p₀, hκ p₀ (htP p₀ hp₀), fun C hC ξ ξ' h1 h2 h3 => ?_⟩
    obtain ⟨p, hp, h⟩ := hmem C hC ξ ξ' h1 h2 h3
    exact ⟨q p, Finset.mem_image_of_mem q hp, fun l => (hmin p hp).trans (h l).le⟩

end InfoTheory.PaperProofs.UnsourcedRandomAccessTdma

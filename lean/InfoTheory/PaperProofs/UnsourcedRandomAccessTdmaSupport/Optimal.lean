import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.SingleUser
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology

/-! Optimal single-user constellations and the single-user energy. -/

namespace InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
open MeasureTheory ProbabilityTheory Real InnerProductSpace Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

variable {M : ℕ}

lemma isCompact_Ball (A : ℝ) : IsCompact (Ball M A) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have : Ball M A = ⋂ m, {C : Fin M → Euc (M - 1) | ‖C m‖ ^ 2 ≤ A} := by ext; simp [Ball]
    rw [this]
    exact isClosed_iInter fun m => isClosed_le (by fun_prop) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Fin M → Euc (M - 1))) (r := √A)).subset fun C hC => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (sqrt_nonneg _)]
    exact fun m => le_sqrt_of_sq_le (hC m)

lemma zero_mem_Ball {A : ℝ} (hA : 0 ≤ A) : (0 : Fin M → Euc (M - 1)) ∈ Ball M A := fun m => by simpa using hA

lemma Ball_mono {A B : ℝ} (h : A ≤ B) : Ball M A ⊆ Ball M B := fun _ hC m => (hC m).trans h

variable [NeZero M]

lemma exists_optimal {A : ℝ} (hA : 0 ≤ A) : (Optimal M A).Nonempty := by
  obtain ⟨C, hC, h⟩ := (isCompact_Ball (M := M) A).exists_sSup_image_eq ⟨0, zero_mem_Ball hA⟩ continuous_Pc.continuousOn
  exact ⟨C, hC, h.symm⟩

lemma Pc_le_PcStar {A : ℝ} {C : Fin M → Euc (M - 1)} (hC : C ∈ Ball M A) : Pc C ≤ PcStar M A :=
  le_csSup ((isCompact_Ball A).image continuous_Pc).bddAbove ⟨C, hC, rfl⟩

lemma PcStar_mono {A B : ℝ} (hA : 0 ≤ A) (h : A ≤ B) : PcStar M A ≤ PcStar M B := by
  obtain ⟨C, hC, e⟩ := exists_optimal (M := M) hA
  rw [← e]; exact Pc_le_PcStar (Ball_mono h hC)

lemma Pc_zero {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] : Pc (fun _ : Fin M => (0 : F)) = 1 / M := by
  simp [Pc, maxLik, lik_zero]

lemma exists_outside {d : ℕ} {A : ℝ} (hA : 0 < A) {S : AffineSubspace ℝ (Euc d)} (hS : S ≠ ⊤) :
    ∃ x : Euc d, ‖x‖ ^ 2 ≤ A ∧ x ∉ S := by
  by_contra h; push Not at h
  have hsub : Metric.ball (0 : Euc d) (√A) ⊆ S := fun x hx =>
    h x (by
      rw [mem_ball_zero_iff] at hx
      calc _ ≤ √A ^ 2 := by gcongr
        _ = A := sq_sqrt hA.le)
  have hne : (Metric.ball (0 : Euc d) (√A)).Nonempty := Metric.nonempty_ball.2 (sqrt_pos.2 hA)
  have h2 := (Metric.isOpen_ball (x := (0 : Euc d)) (ε := √A)).affineSpan_eq_top hne
  exact hS (top_le_iff.1 (h2 ▸ affineSpan_le.2 hsub))

/-- Moving one of two coincident points outside the hull of the others improves a constellation. -/
theorem optimal_injective (hM : 2 ≤ M) {A : ℝ} (hA : 0 < A) {C : Fin M → Euc (M - 1)}
    (hC : C ∈ Optimal M A) : Function.Injective C := by
  classical
  by_contra hinj
  simp only [Function.Injective, not_forall] at hinj
  obtain ⟨a, b, hab, hne⟩ := hinj
  have hrange : Set.range C = ((Finset.univ.erase b).image C : Finset _) := by
    ext x; constructor
    · rintro ⟨m, rfl⟩
      by_cases h : m = b
      · subst h; rw [← hab]; simpa using ⟨a, hne, rfl⟩
      · simpa using ⟨m, h, rfl⟩
    · intro h
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h)
      exact ⟨m, rfl⟩
  have hspan : affineSpan ℝ (Set.range C) ≠ ⊤ := by
    intro htop
    have h1 := finrank_vectorSpan_image_finset_le ℝ C (Finset.univ.erase b) (n := M - 2) (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]; omega)
    rw [← hrange, ← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top,
      finrank_euclideanSpace, Fintype.card_fin] at h1
    omega
  obtain ⟨x, hxA, hx⟩ := exists_outside hA hspan
  have hcl : IsClosed (convexHull ℝ (Set.range C)) := (Set.finite_range C).isClosed_convexHull ℝ
  obtain ⟨f, u, hf1, hf2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hcl
    (fun h => hx (convexHull_subset_affineSpan _ h))
  set v := (toDual ℝ (Euc (M - 1))).symm f
  have hv : ∀ y, ⟪y, v⟫ = f y := fun y => by
    rw [real_inner_comm]; exact toDual_symm_apply
  have hgap : ∀ m, 0 < ⟪x, v⟫ - ⟪C m, v⟫ := fun m => by
    rw [hv, hv]; linarith [hf1 (C m) (subset_convexHull ℝ _ ⟨m, rfl⟩)]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ∀ m, lik (C m) (t • v) < lik x (t • v) := by
    have : ∀ᶠ t : ℝ in atTop, ∀ m, lik (C m) (t • v) < lik x (t • v) := by
      refine eventually_all.2 fun m => ?_
      filter_upwards [eventually_gt_atTop ((‖x‖ ^ 2 / 2 - ‖C m‖ ^ 2 / 2) / (⟪x, v⟫ - ⟪C m, v⟫))] with t ht
      rw [div_lt_iff₀ (hgap m)] at ht
      rw [lik, lik, exp_lt_exp, real_inner_smul_right, real_inner_smul_right]
      linarith
    exact this.exists
  have hle : ∀ z, maxLik C z ≤ maxLik (Function.update C b x) z := fun z => maxLik_le fun m => by
    by_cases h : m = b
    · subst h
      have := le_maxLik (Function.update C m x) z a
      rwa [Function.update_of_ne hne, hab] at this
    · have := le_maxLik (Function.update C b x) z m
      rwa [Function.update_of_ne h] at this
  have hlt : maxLik C (t • v) < maxLik (Function.update C b x) (t • v) := by
    obtain ⟨m, hm⟩ := exists_maxLik C (t • v)
    have := le_maxLik (Function.update C b x) (t • v) b
    rw [Function.update_self] at this
    linarith [ht m]
  have hpos := integral_pos_of_pos (x := t • v) ((continuous_maxLik (Function.update C b x)).sub (continuous_maxLik C))
    (fun z => sub_nonneg.2 (hle z)) ((integrable_maxLik _).sub (integrable_maxLik _)) (sub_pos.2 hlt)
  have hb : Function.update C b x ∈ Ball M A := fun m => by
    by_cases h : m = b
    · subst h; simpa using hxA
    · simpa [Function.update_of_ne h] using hC.1 m
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have : Pc C < Pc (Function.update C b x) := by
    unfold Pc
    refine div_lt_div_of_pos_right ?_ hM0
    rw [← sub_pos, ← integral_sub (integrable_maxLik _) (integrable_maxLik _)]
    exact hpos
  linarith [Pc_le_PcStar hb, hC.2]

lemma scale_mem {A s : ℝ} {C : Fin M → Euc (M - 1)} (hC : C ∈ Ball M A) :
    (fun m => s • C m) ∈ Ball M (s ^ 2 * A) := fun m => by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_left (hC m) (sq_nonneg s)

lemma PcStar_zero : PcStar M 0 = 1 / M := by
  obtain ⟨C, hC, e⟩ := exists_optimal (M := M) le_rfl
  have : C = fun _ => 0 := by
    funext m
    have := hC m
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
  rw [← e, this, Pc_zero]

theorem PcStar_strictMono (hM : 2 ≤ M) {A B : ℝ} (hA : 0 ≤ A) (h : A < B) : PcStar M A < PcStar M B := by
  have hB : 0 < B := hA.trans_lt h
  let a : Fin M := ⟨0, by omega⟩
  let b : Fin M := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  rcases hA.eq_or_lt with rfl | hA
  · obtain ⟨C, hC⟩ := exists_optimal (M := M) hB.le
    have := Pc_scale_lt ((optimal_injective hM hB hC).ne hab) le_rfl zero_lt_one
    simp only [zero_smul] at this
    rw [Pc_zero, hC.2] at this
    rwa [PcStar_zero]
  · obtain ⟨C, hC⟩ := exists_optimal (M := M) hA.le
    have hinj := optimal_injective hM hA hC
    set r := √(B / A) with hr
    have hr2 : r ^ 2 = B / A := sq_sqrt (by positivity)
    have hr1 : 1 < r := by rw [hr]; exact lt_sqrt_of_sq_lt (by rw [one_pow, one_lt_div hA]; exact h)
    have hr0 : 0 < r := by linarith
    have h1 := Pc_scale_lt (C := fun m => r • C m) (a := a) (b := b)
      (fun e => hab (hinj (smul_right_injective _ hr0.ne' e))) (inv_nonneg.2 hr0.le) (inv_lt_one_of_one_lt₀ hr1)
    simp_rw [smul_smul, inv_mul_cancel₀ hr0.ne', one_smul] at h1
    have h2 := scale_mem (s := r) hC.1
    rw [hr2, div_mul_cancel₀ _ hA.ne'] at h2
    have h3 := Pc_le_PcStar h2
    rw [← hC.2]
    exact h1.trans_le h3

/-- Near-optimal constellations at nearly the same energy lie in any given neighbourhood. -/
theorem near_optimal {A r : ℝ} {U : Set (Fin M → Euc (M - 1))} (hU : IsOpen U)
    (h : {C ∈ Ball M A | r ≤ Pc C} ⊆ U) : ∃ κ > 0, {C ∈ Ball M (A + κ) | r - κ ≤ Pc C} ⊆ U := by
  let V : ℕ → Set (Fin M → Euc (M - 1)) := fun n => {C ∈ Ball M (A + 1 / ((n:ℝ) + 1)) | r - 1 / ((n:ℝ) + 1) ≤ Pc C}
  have hanti : ∀ a b : ℕ, a ≤ b → V b ⊆ V a := by
    intro a b hab C hC
    have : 1 / ((b:ℝ) + 1) ≤ 1 / ((a:ℝ) + 1) := by gcongr
    exact ⟨Ball_mono (by linarith) hC.1, by linarith [hC.2]⟩
  have hcpt : ∀ n, IsCompact (V n) := fun n =>
    (isCompact_Ball _).inter_right (isClosed_le continuous_const continuous_Pc)
  have hsub : ⋂ n, V n ⊆ {C ∈ Ball M A | r ≤ Pc C} := by
    intro C hC
    rw [Set.mem_iInter] at hC
    have hl : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨fun m => ?_, ?_⟩
    · have := hl.const_add A; rw [add_zero] at this
      exact ge_of_tendsto' this fun n => (hC n).1 m
    · have := hl.const_sub r; rw [sub_zero] at this
      exact le_of_tendsto' this fun n => (hC n).2
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact' (V := V)
    (directed_of_isDirected_le fun a b hab => hanti a b hab) hcpt
    (fun n => (hcpt n).isClosed)
    (U := U) (hU.mem_nhdsSet.2 (hsub.trans h))
  exact ⟨1 / ((n:ℝ) + 1), by positivity, hn⟩

theorem PcStar_right_cont {A : ℝ} (hA : 0 ≤ A) {θ : ℝ} (hθ : 0 < θ) :
    ∃ κ > 0, PcStar M (A + κ) < PcStar M A + θ := by
  obtain ⟨κ, hκ, h⟩ := near_optimal (M := M) (A := A) (r := 0) (U := {C | Pc C < PcStar M A + θ})
    (isOpen_lt continuous_Pc continuous_const) fun C hC => by
      have := Pc_le_PcStar hC.1
      show Pc C < PcStar M A + θ; linarith
  obtain ⟨C, hC, e⟩ := exists_optimal (M := M) (A := A + κ) (by linarith)
  exact ⟨κ, hκ, e ▸ h ⟨hC, by linarith [Pc_nonneg C]⟩⟩

/-- For every target `p ∈ (1/M, 1)` there is exactly one single-user energy. -/
theorem existsUnique_energy (hM : 2 ≤ M) {p : ℝ} (h1 : 1 / (M : ℝ) < p) (h2 : p < 1) :
    ∃! A : ℝ, 0 < A ∧ PcStar M A = p := by
  let S := {A : ℝ | 0 ≤ A ∧ p ≤ PcStar M A}
  have hne : S.Nonempty := by
    obtain ⟨C, hC⟩ := exists_optimal (M := M) zero_le_one
    obtain ⟨t, ht, h⟩ := exists_Pc_gt (optimal_injective hM one_pos hC) h2
    exact ⟨t ^ 2 * 1, by positivity, h.le.trans (Pc_le_PcStar (scale_mem hC.1))⟩
  have hbdd : BddBelow S := ⟨0, fun _ h => h.1⟩
  set A₀ := sInf S
  have h0 : 0 ≤ A₀ := le_csInf hne fun _ h => h.1
  have hge : p ≤ PcStar M A₀ := by
    refine le_of_forall_pos_lt_add fun θ hθ => ?_
    obtain ⟨κ, hκ, h⟩ := PcStar_right_cont (M := M) h0 hθ
    obtain ⟨A, hA, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right A₀ hκ)
    exact (hA.2.trans (PcStar_mono hA.1 hlt.le)).trans_lt h
  have hpos : 0 < A₀ := h0.lt_of_ne fun h => by
    rw [← h, PcStar_zero] at hge; linarith
  have heq : PcStar M A₀ = p := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) hge
    obtain ⟨C, hC⟩ := exists_optimal (M := M) h0
    have hc : Continuous fun s : ℝ => Pc fun m => s • C m := continuous_Pc.comp (by fun_prop)
    have h3 : p < Pc fun m => (1:ℝ) • C m := by simpa [hC.2] using hlt
    have hev := hc.continuousAt.eventually (lt_mem_nhds h3)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set s := max (1 - ε / 2) (1 / 2)
    have hs1 : s < 1 := max_lt (by linarith) (by norm_num)
    have hs0 : 1 / 2 ≤ s := le_max_right _ _
    have hs2 : 1 - ε / 2 ≤ s := le_max_left _ _
    have h4 : p < Pc fun m => s • C m := hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have h5 : s ^ 2 * A₀ ∈ S := ⟨by positivity, h4.le.trans (Pc_le_PcStar (scale_mem hC.1))⟩
    have h6 := csInf_le hbdd h5
    have : s ^ 2 < 1 := by nlinarith
    nlinarith
  refine ⟨A₀, ⟨hpos, heq⟩, fun B hB => ?_⟩
  rcases lt_trichotomy B A₀ with h | h | h
  · have := PcStar_strictMono hM hB.1.le h; linarith [hB.2]
  · exact h
  · have := PcStar_strictMono hM h0 h; linarith [hB.2]

end InfoTheory.PaperProofs.UnsourcedRandomAccessTdma

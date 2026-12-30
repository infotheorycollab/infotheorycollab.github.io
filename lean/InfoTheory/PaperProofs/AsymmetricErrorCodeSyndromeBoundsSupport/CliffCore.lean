import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Hierarchy
import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Deletion
import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Finite
import Mathlib.Data.Nat.Choose.Cast

/-!
# Ingredients of Theorem 4(2): the `λ`-uniform admissible bound and outside-label halving
-/

open Finset Real

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds

variable {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {a : ι → G} {U : Finset ι}

/-- `λ = 2` for arbitrary groups, `λ = 1` for cyclic or odd-order groups. -/
def LamHyp (G : Type*) [AddCommGroup G] [Fintype G] (lam : ℝ) : Prop :=
  lam = 2 ∨ (lam = 1 ∧ (IsAddCyclic G ∨ Odd (Fintype.card G)))

theorem LamHyp.bounds {lam : ℝ} (h : LamHyp G lam) : 1 ≤ lam ∧ lam ≤ 2 := by
  rcases h with rfl | ⟨rfl, -⟩ <;> norm_num

theorem card_two_torsion_le (h : IsAddCyclic G ∨ Odd (Fintype.card G)) :
    (univ.filter (fun g : G => 2 • g = 0)).card ≤ 2 := by
  rcases h with h | h
  · haveI := h
    have h2 := IsAddCyclic.card_nsmul_eq_zero_le (α := G) (n := 2) two_pos
    convert h2
  · have hsub : univ.filter (fun g : G => 2 • g = 0) ⊆ {0} := by
      intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg
      rw [mem_singleton]
      by_contra hne
      have h2 : addOrderOf g = 2 := addOrderOf_eq_prime hg hne
      have hdvd := addOrderOf_dvd_card (x := g)
      rw [h2] at hdvd
      exact (Nat.not_even_iff_odd.2 h) (even_iff_two_dvd.2 hdvd)
    calc _ ≤ ({0} : Finset G).card := card_le_card hsub
      _ ≤ 2 := by simp

theorem Nr_eq_arcs : ((arcs U).card : ℝ) = Nr U := by
  rcases Nat.eq_zero_or_pos U.card with h0 | hpos
  · rw [card_arcs, Nr, h0]; simp
  rw [card_arcs, Nr, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring

/-- `E(a) ≤ λ N + 4n + 2`. -/
theorem energy_le_lam (hadm : Admissible a U) {lam : ℝ} (hlam : LamHyp G lam) :
    (energy a U : ℝ) ≤ lam * Nr U + 4 * U.card + 2 := by
  obtain ⟨hE, hP⟩ := lemma2_energy hadm
  have hPr : (piCount a U : ℝ) ≤ 2 * U.card := by exact_mod_cast hP
  have hEr : (energy a U : ℝ) = (arcs U).card + invCount a U + 2 * piCount a U := by
    rw [hE]; push_cast; ring
  rw [hEr, Nr_eq_arcs]
  rcases hlam with rfl | ⟨rfl, hG⟩
  · have hI : (invCount a U : ℝ) ≤ Nr U := by
      rw [← Nr_eq_arcs]; exact_mod_cast invCount_le_arcs hadm
    linarith
  · have hI : (invCount a U : ℝ) ≤ 2 := by
      rcases hG with hG | hG
      · haveI := hG; exact_mod_cast invCount_cyclic hadm
      · rw [invCount_odd hG]; norm_num
    linarith

theorem Admissible.card_genSet_ge (hadm : Admissible a U) :
    1 + U.card + U.card.choose 2 ≤ (genSet a U).card := by
  refine (card_short_subsets_ge U).trans ?_
  refine card_le_card_of_injOn (syn a) (fun x hx => ?_) ?_
  · simp only [coe_filter, mem_powerset, Set.mem_setOf_eq] at hx
    exact mem_coe.2 (syn_mem_genSet x hx.1)
  · intro x hx y hy h
    simp only [coe_filter, mem_powerset, Set.mem_setOf_eq] at hx hy
    exact hadm x hx.1 y hy.1 hx.2 hy.2 h

/-- `|K|^{-1} ≤ λ (1 + 6/m)/m^2`. -/
theorem inv_card_K_lam (hadm : Admissible a U) {lam : ℝ} (hlam : LamHyp G lam)
    (hm : 6 ≤ U.card) :
    ((genSet a U).card : ℝ)⁻¹ ≤ lam * (1 + 6 / (U.card : ℝ)) / (U.card : ℝ) ^ 2 := by
  set M : ℝ := (U.card : ℝ) with hMdef
  have hM : (6 : ℝ) ≤ M := by rw [hMdef]; exact_mod_cast hm
  have hK : (0 : ℝ) < (genSet a U).card := by
    exact_mod_cast card_pos.2 ⟨0, mem_genSet.2 (zero_mem _)⟩
  rcases hlam with rfl | ⟨rfl, hG⟩
  · have h1 : ((1 + U.card + U.card.choose 2 : ℕ) : ℝ) ≤ (genSet a U).card := by
      exact_mod_cast hadm.card_genSet_ge
    push_cast [Nat.cast_choose_two] at h1
    rw [← hMdef] at h1
    rw [inv_le_comm₀ hK (by positivity), inv_div]
    have e : M ^ 2 / (2 * (1 + 6 / M)) ≤ M ^ 2 / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by
        have : 0 ≤ 6 / M := by positivity
        linarith)
    nlinarith
  · obtain ⟨h1, -⟩ := lemma2_group_order hadm
    have hT : torsCard a U ≤ 2 := by
      refine le_trans ?_ (card_two_torsion_le hG)
      exact card_le_card (filter_subset_filter _ (subset_univ _))
    have h1' : M * (M - 1) + 2 ≤ (genSet a U).card + 2 + 2 * M := by
      have : ((U.card * (U.card - 1) + 2 : ℕ) : ℝ) ≤
          (((genSet a U).card + torsCard a U + 2 * U.card : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast [Nat.cast_sub (by omega : 1 ≤ U.card)] at this
      have hTr : (torsCard a U : ℝ) ≤ 2 := by exact_mod_cast hT
      rw [← hMdef] at this
      linarith
    rw [inv_le_comm₀ hK (by positivity), inv_div, div_le_iff₀ (by positivity)]
    set c := 1 + 6 / M with hc
    have hcM : c * M = M + 6 := by rw [hc]; field_simp
    have hc1 : 1 ≤ c := by have : 0 ≤ 6 / M := by positivity
                           linarith
    have hK3 : M ^ 2 - 3 * M ≤ (genSet a U).card := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right hK3 (by linarith : (0 : ℝ) ≤ c)
    have h4 : (M ^ 2 - 3 * M) * c = M ^ 2 + 3 * M - 18 := by
      rw [show (M ^ 2 - 3 * M) * c = (M - 3) * (c * M) by ring, hcM]; ring
    nlinarith

/-- Scalar estimate behind Subcase 2a: `(β/2) L + m^{-4} ≤ (λ/2)(1 + 6300 ln m/m)/m^2`. -/
theorem scalar_2a (m : ℕ) (hm : 10 ^ 4 ≤ m) (lam E : ℝ) (hl1 : 1 ≤ lam) (hl2 : lam ≤ 2)
    (hE : E ≤ lam * ((m : ℝ) * ((m : ℝ) - 1)) + 4 * m + 2) (hE0 : 0 ≤ E) :
    ((1 - 32 * (16 * log m) / ((m : ℝ) - 1)) ^ 2)⁻¹ / 2 * (E / ((m : ℝ) * ((m : ℝ) - 1)) ^ 2) +
      ((m : ℝ) ^ 4)⁻¹ ≤ lam / 2 * (1 + 6300 * (log m / m)) / (m : ℝ) ^ 2 := by
  obtain ⟨hx0, hx2, -⟩ := lemma4_explicit m hm
  set M : ℝ := (m : ℝ) with hMdef
  have hM : (10 : ℝ) ^ 4 ≤ M := by rw [hMdef]; exact_mod_cast hm
  have hlog : 9 < log M := nine_lt_log hM
  set x := 32 * (16 * log M) / (M - 1) with hxdef
  set Y := log M / M with hYdef
  have hM1 : 0 < M - 1 := by linarith
  have hM0 : 0 < M := by linarith
  have e1 : x * (M - 1) = 512 * log M := by rw [hxdef]; field_simp; ring
  have e2 : Y * M = log M := by rw [hYdef]; field_simp
  have hY0 : 0 ≤ Y := by positivity
  have hY : Y ≤ 1 / 1024 := by
    have : 512 * log M ≤ (M - 1) / 2 := by nlinarith
    rw [hYdef, div_le_iff₀ hM0]; nlinarith
  have hxY : x ≤ 1024 * Y := by
    have h2Y : 2 * Y ≤ log M := by
      rw [hYdef]
      have : log M / M ≤ log M / 2 := div_le_div_of_nonneg_left (by linarith) (by norm_num)
        (by linarith)
      linarith
    have : x * (M - 1) ≤ 1024 * Y * (M - 1) := by rw [e1]; nlinarith
    exact le_of_mul_le_mul_right this hM1
  have hβ : ((1 - x) ^ 2)⁻¹ ≤ 1 + 6 * x := by
    rw [inv_le_comm₀ (by nlinarith) (by positivity), ← one_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hx0.le (mul_nonneg (by linarith : (0:ℝ) ≤ 1 / 2 - x)
      (by linarith : (0:ℝ) ≤ 4 / 3 - x))]
  have hP1 : ((1 - x) ^ 2)⁻¹ / 2 ≤ (1 + 6144 * Y) / 2 := by linarith
  have hP10 : 0 ≤ ((1 - x) ^ 2)⁻¹ / 2 := by positivity
  set W : ℝ := (M ^ 2)⁻¹ with hWdef
  have hW0 : 0 < W := by positivity
  have hWY : W ≤ lam * Y := by
    have h1 : W ≤ 1 / M := by
      rw [hWdef, one_div]; exact inv_anti₀ hM0 (by nlinarith)
    have h2 : 1 / M ≤ Y := by rw [hYdef]; exact div_le_div_of_nonneg_right (by linarith) hM0.le
    nlinarith
  have hLq : E / (M * (M - 1)) ^ 2 ≤ lam * (1 + 22 * Y) * W := by
    have key : E * M ≤ lam * (M + 22) * (M - 1) ^ 2 := by
      have h1 : E * M ≤ (lam * (M * (M - 1)) + 4 * M + 2) * M :=
        mul_le_mul_of_nonneg_right hE hM0.le
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ lam - 1)
        (by nlinarith : (0:ℝ) ≤ (M - 1) * (21 * M - 22))]
    have h22 : 22 / M ≤ 22 * Y := by
      rw [hYdef, mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith) hM0.le
    calc E / (M * (M - 1)) ^ 2 ≤ lam * (M + 22) / M ^ 3 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : E * M ^ 3 = (E * M) * M ^ 2 := by ring
          rw [this]
          have h := mul_le_mul_of_nonneg_right key (by positivity : (0:ℝ) ≤ M ^ 2)
          nlinarith
      _ = lam * (1 + 22 / M) * W := by rw [hWdef]; field_simp
      _ ≤ lam * (1 + 22 * Y) * W := by gcongr
  have hLq0 : 0 ≤ E / (M * (M - 1)) ^ 2 := by positivity
  have hprod := mul_le_mul hP1 hLq hLq0 (by positivity)
  have hYY : 135168 * Y ^ 2 ≤ 132 * Y := by nlinarith
  have hcore : (1 + 6144 * Y) / 2 * (lam * (1 + 22 * Y)) + W ≤ lam / 2 * (1 + 6300 * Y) := by
    nlinarith [mul_le_mul_of_nonneg_left hYY (by linarith : (0:ℝ) ≤ lam)]
  have hM4 : (M ^ 4)⁻¹ = W * W := by rw [hWdef]; ring
  have hgoal : lam / 2 * (1 + 6300 * Y) / M ^ 2 = lam / 2 * (1 + 6300 * Y) * W := by
    rw [hWdef]; ring
  rw [hM4, hgoal]
  calc ((1 - x) ^ 2)⁻¹ / 2 * (E / (M * (M - 1)) ^ 2) + W * W
      ≤ (1 + 6144 * Y) / 2 * (lam * (1 + 22 * Y) * W) + W * W := by linarith
    _ = ((1 + 6144 * Y) / 2 * (lam * (1 + 22 * Y)) + W) * W := by ring
    _ ≤ lam / 2 * (1 + 6300 * Y) * W := mul_le_mul_of_nonneg_right hcore hW0.le

/-- **Admissible dichotomy.** For an admissible tuple of length `m ≥ 10^4` with
`E ≤ λN + 4m + 2`, either every class has density at most `(λ/2)(1 + 6300 ln m/m)/m^2`, or the
syndrome is `m^{-4}`-equidistributed on `K`. -/
theorem adm_dichotomy (hadm : Admissible a U) (hm : 10 ^ 4 ≤ U.card) {lam : ℝ}
    (hl1 : 1 ≤ lam) (hl2 : lam ≤ 2) (hE : (energy a U : ℝ) ≤ lam * Nr U + 4 * U.card + 2) :
    (∀ u, mu a U u ≤ lam / 2 * (1 + 6300 * (log U.card / U.card)) / (U.card : ℝ) ^ 2) ∨
    (∀ u ∈ genSet a U, |mu a U u - 1 / (genSet a U).card| ≤ ((U.card : ℝ) ^ 4)⁻¹) := by
  obtain ⟨hx0, hx2, -⟩ := lemma4_explicit U.card hm
  set n : ℝ := (U.card : ℝ) with hndef
  have hn' : (10 : ℝ) ^ 4 ≤ n := by rw [hndef]; exact_mod_cast hm
  set t := 16 * log n
  have hn1 : 0 < n - 1 := by linarith
  have ht : 0 < t := by
    have : 0 < 32 * t := by
      have := mul_pos hx0 hn1
      rwa [div_mul_cancel₀ _ hn1.ne'] at this
    linarith
  have htn : t < (n - 1) / 32 := by
    have : 32 * t ≤ (n - 1) / 2 := by
      rw [div_le_iff₀ hn1] at hx2; linarith
    linarith
  have he : Real.exp (-t / 4) = (n ^ 4)⁻¹ := exp_t_eq U.card (by omega)
  by_cases hcase : ∃ s0, ((1 - 32 * t / (n - 1)) ^ 2)⁻¹ / 2 * (energy a U / Nr U ^ 2) +
      Real.exp (-t / 4) < mu a U s0
  · right
    intro u hu
    have h := thm2_inverse hadm t ht htn hcase u hu
    rwa [he] at h
  · left
    push Not at hcase
    intro u
    refine (hcase u).trans ?_
    rw [he]
    have hE0 : (0 : ℝ) ≤ energy a U := by positivity
    have hs := scalar_2a U.card hm lam (energy a U) hl1 hl2 (by rw [← hndef]; exact hE) hE0
    rw [← hndef] at hs
    exact hs

/-- From equidistribution on `K`: `P_*(a) ≤ |K|^{-1} + m^{-4}`. -/
theorem Pstar_le_of_equi {δ : ℝ}
    (h : ∀ u ∈ genSet a U, |mu a U u - 1 / (genSet a U).card| ≤ δ) (hδ : 0 ≤ δ) :
    Pstar a U ≤ ((genSet a U).card : ℝ)⁻¹ + δ := by
  obtain ⟨s, hs⟩ := exists_mu_eq_Pstar (a := a) (U := U)
  rw [← hs]
  by_cases hsK : s ∈ genSet a U
  · have := (abs_le.1 (h s hsK)).2; rw [one_div] at this; linarith
  · rw [mu_eq_zero_of_not_mem hsK]; positivity

theorem Pstar_le_one : Pstar a U ≤ 1 := by
  unfold Pstar
  rw [div_le_one (by positivity)]
  have : maxFib a U ≤ 2 ^ U.card := by
    unfold maxFib
    apply Finset.sup_le
    intro s _
    rw [← card_powerset]; exact card_le_card (filter_subset _ _)
  exact_mod_cast this

theorem Pstar_nonneg : 0 ≤ Pstar a U := by unfold Pstar; positivity

/-- **Outside-label halving.** If `i₀ ∈ D ⊆ U` has `a_{i₀} ∉ ⟨a_i : i ∈ U \ D⟩`, then
`μ_a(s) ≤ P_*(a_{U \ D})/2`. -/
theorem mu_le_half_of_outside {D : Finset ι} (hD : D ⊆ U) {i0 : ι} (hi0 : i0 ∈ D)
    (hout : a i0 ∉ genSet a (U \ D)) (s : G) :
    mu a U s ≤ Pstar a (U \ D) / 2 := by
  classical
  set J := U \ D
  set D' := D.erase i0
  have hJmem : ∀ z ⊆ J, ∀ u, syn a z = u → u ∈ genSet a J := fun z hz u h =>
    h ▸ syn_mem_genSet z hz
  set F : Finset ι → Finset (Finset ι) := fun y =>
    ((fiber a J (s - syn a y)).image (y ∪ ·)) ∪
      ((fiber a J (s - syn a y - a i0)).image (fun z => insert i0 (y ∪ z)))
  have hsub : fiber a U s ⊆ D'.powerset.biUnion F := by
    intro x hx
    obtain ⟨hxU, hxs⟩ := mem_fiber.1 hx
    refine mem_biUnion.2 ⟨x ∩ D', mem_powerset.2 inter_subset_right, ?_⟩
    have hsplit : x = (x ∩ D') ∪ (x ∩ J) ∪ (x ∩ {i0}) := by
      ext i; simp only [mem_union, mem_inter, mem_singleton, D', J, mem_erase, mem_sdiff]
      constructor
      · intro hi
        by_cases h1 : i = i0
        · exact Or.inr ⟨hi, h1⟩
        · by_cases h2 : i ∈ D
          · exact Or.inl (Or.inl ⟨hi, h1, h2⟩)
          · exact Or.inl (Or.inr ⟨hi, hxU hi, h2⟩)
      · rintro ((⟨hi, -⟩ | ⟨hi, -⟩) | ⟨hi, -⟩) <;> exact hi
    have hd1 : Disjoint (x ∩ D') (x ∩ J) := by
      rw [disjoint_left]; intro i h1 h2
      simp only [mem_inter, D', J, mem_erase, mem_sdiff] at h1 h2
      exact h2.2.2 h1.2.2
    have hd2 : Disjoint ((x ∩ D') ∪ (x ∩ J)) (x ∩ {i0}) := by
      rw [disjoint_left]; intro i h1 h2
      simp only [mem_union, mem_inter, D', J, mem_erase, mem_sdiff, mem_singleton] at h1 h2
      rcases h1 with h1 | h1
      · exact h1.2.1 h2.2
      · exact h1.2.2 (h2.2 ▸ hi0)
    have hsyn : syn a x = syn a (x ∩ D') + syn a (x ∩ J) + syn a (x ∩ {i0}) := by
      conv_lhs => rw [hsplit]
      rw [syn_union hd2, syn_union hd1]
    by_cases hix : i0 ∈ x
    · have hxi : x ∩ {i0} = {i0} := by
        ext i; simp only [mem_inter, mem_singleton]; constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨hix, rfl⟩
      rw [hxi, syn_singleton] at hsyn
      rw [hxi] at hsplit
      refine mem_union_right _ (mem_image.2 ⟨x ∩ J, mem_fiber.2 ⟨inter_subset_right, ?_⟩, ?_⟩)
      · rw [← hxs, hsyn]; abel
      · rw [insert_eq, union_comm {i0} _]; exact hsplit.symm
    · have hxi : x ∩ {i0} = ∅ := by
        ext i; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]
        rintro hi rfl; exact hix hi
      rw [hxi, syn_empty, add_zero] at hsyn
      rw [hxi, union_empty] at hsplit
      refine mem_union_left _ (mem_image.2 ⟨x ∩ J, mem_fiber.2 ⟨inter_subset_right, ?_⟩, ?_⟩)
      · rw [← hxs, hsyn]; abel
      · exact hsplit.symm
  have hF : ∀ y ∈ D'.powerset, (F y).card ≤ maxFib a J := by
    intro y _
    by_cases h1 : (fiber a J (s - syn a y)).Nonempty
    · have h2 : fiber a J (s - syn a y - a i0) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro z2 hz2
        obtain ⟨z1, hz1⟩ := h1
        obtain ⟨hz1J, hz1s⟩ := mem_fiber.1 hz1
        obtain ⟨hz2J, hz2s⟩ := mem_fiber.1 hz2
        apply hout
        have k1 := mem_genSet.1 (syn_mem_genSet (a := a) z1 hz1J)
        have k2 := mem_genSet.1 (syn_mem_genSet (a := a) z2 hz2J)
        have : a i0 = syn a z1 - syn a z2 := by rw [hz1s, hz2s]; abel
        rw [this]; exact mem_genSet.2 (sub_mem k1 k2)
      simp only [F, h2, image_empty, union_empty]
      exact card_image_le.trans (fiber_card_le_maxFib _)
    · rw [not_nonempty_iff_eq_empty] at h1
      simp only [F, h1, image_empty, empty_union]
      exact card_image_le.trans (fiber_card_le_maxFib _)
  have hcard : (fiber a U s).card ≤ 2 ^ D'.card * maxFib a J := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ y ∈ D'.powerset, (F y).card ≤ ∑ _y ∈ D'.powerset, maxFib a J := sum_le_sum hF
      _ = 2 ^ D'.card * maxFib a J := by rw [sum_const, card_powerset, smul_eq_mul]
  have hD'c : D'.card + 1 = D.card := card_erase_add_one hi0
  have hUc : U.card = D.card + J.card := by
    rw [card_sdiff_of_subset hD]; have := card_le_card hD; omega
  unfold mu Pstar
  rw [div_le_iff₀ (by positivity)]
  have : ((fiber a U s).card : ℝ) ≤ 2 ^ D'.card * maxFib a J := by exact_mod_cast hcard
  calc ((fiber a U s).card : ℝ) ≤ 2 ^ D'.card * maxFib a J := this
    _ = maxFib a J / 2 ^ J.card / 2 * 2 ^ U.card := by
        rw [hUc, ← hD'c, pow_add, pow_add]; field_simp

end InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds

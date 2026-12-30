import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.EntropyAux
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Product-Space Inequalities: Finner's Inequality and Less-Noisy Tensorization (Appendix B)

Formalizes Appendix B of `paper/lcc-constant-rate-query-bounds/main.tex`:
- **Lemma 6 (`lem:finner`):** Coordinatewise Finner inequality for a finite indexed family
  `(B_r)_{r ∈ R}` of subsets of `Fin m` on finite independent product spaces.
- **Lemma 7 (`lem:less-noisy`):** Less-noisy `BSC(α)`-to-`BEC(1 - (1 - 2α)²)` comparison
  (`m = 1` via concavity of `Δ(p) = s h₂(p) - h₂(p * α)`) and `m`-fold tensorization
  `I(U; Y₁,…,Yₘ) ≤ I(U; Z₁,…,Zₘ)`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport

open Finset Classical

/-! ### Lemma 6: Coordinatewise Finner Inequality -/

/-- Discrete generalized Hölder inequality on a finite probability space `(Y, p)`.
If `w r > 0` for `r ∈ R` and `∑ r ∈ R, w r ≤ 1`, then for nonnegative `g r : Y → ℝ`:
`∑ y, p y * ∏ r ∈ R, (g r y) ^ (w r) ≤ ∏ r ∈ R, (∑ y, p y * g r y) ^ (w r)`. -/
theorem discrete_gen_holder {ι Y : Type*} [DecidableEq ι] [Fintype Y]
    (p : Y → ℝ) (hp_nn : ∀ y, 0 ≤ p y) (hp_sum : ∑ y : Y, p y = 1)
    (R : Finset ι) (w : ι → ℝ) (hw_pos : ∀ r ∈ R, 0 < w r) (hw_sum : ∑ r ∈ R, w r ≤ 1)
    (g : ι → Y → ℝ) (hg_nn : ∀ r ∈ R, ∀ y, 0 ≤ g r y) :
    ∑ y : Y, p y * ∏ r ∈ R, (g r y) ^ (w r) ≤
      ∏ r ∈ R, (∑ y : Y, p y * g r y) ^ (w r) := by
  let A : ι → ℝ := fun r => ∑ y : Y, p y * g r y
  have hA_nn : ∀ r ∈ R, 0 ≤ A r := fun r hr =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hp_nn y) (hg_nn r hr y)
  by_cases hzero : ∃ r₀ ∈ R, A r₀ = 0
  · obtain ⟨r₀, hr₀, hAr₀⟩ := hzero
    -- LHS is 0 since for every y with p y > 0, g r₀ y = 0, so (g r₀ y)^(w r₀) = 0
    have hlhs : ∑ y : Y, p y * ∏ r ∈ R, (g r y) ^ (w r) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      rcases eq_or_lt_of_le (hp_nn y) with hp0 | hppos
      · rw [← hp0, zero_mul]
      · have hterm0 : p y * g r₀ y = 0 := by
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ => mul_nonneg (hp_nn y') (hg_nn r₀ hr₀ y'))).mp hAr₀
          exact this y (Finset.mem_univ y)
        have hgy0 : g r₀ y = 0 := (mul_eq_zero.mp hterm0).resolve_left hppos.ne'
        have hprod0 : ∏ r ∈ R, (g r y) ^ (w r) = 0 :=
          Finset.prod_eq_zero hr₀ (by rw [hgy0, Real.zero_rpow (hw_pos r₀ hr₀).ne'])
        rw [hprod0, mul_zero]
    rw [hlhs]
    exact Finset.prod_nonneg fun r hr => Real.rpow_nonneg (hA_nn r hr) _
  · push Not at hzero
    have hA_pos : ∀ r ∈ R, 0 < A r := fun r hr =>
      lt_of_le_of_ne (hA_nn r hr) (Ne.symm (hzero r hr))
    set P := ∏ r ∈ R, (A r) ^ (w r)
    have hP_pos : 0 < P := Finset.prod_pos fun r hr => Real.rpow_pos_of_pos (hA_pos r hr) _
    -- Divide by P: it suffices to show ∑ y, p y * ∏ r ∈ R, (g r y / A r)^(w r) ≤ 1
    suffices hnorm : ∑ y : Y, p y * ∏ r ∈ R, (g r y / A r) ^ (w r) ≤ 1 by
      have hmul := mul_le_mul_of_nonneg_right hnorm hP_pos.le
      rw [one_mul, Finset.sum_mul] at hmul
      refine le_trans (le_of_eq ?_) hmul
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [mul_assoc]
      congr 1
      dsimp [P]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Real.div_rpow (hg_nn r hr y) (hA_pos r hr).le,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hA_pos r hr) _).ne']
    -- Apply weighted AM-GM at each y with optional padding weight s = 1 - ∑ w_r
    set s := 1 - ∑ r ∈ R, w r
    have hs_nn : 0 ≤ s := by dsimp [s]; linarith
    have hpt : ∀ y : Y, ∏ r ∈ R, (g r y / A r) ^ (w r) ≤
        (∑ r ∈ R, w r * (g r y / A r)) + s := by
      intro y
      -- Use Option ι to pad with `none` of weight `s` and value `1`
      let S : Finset (Option ι) := insert none (R.image some)
      let W : Option ι → ℝ := fun o => match o with | none => s | some r => w r
      let Z : Option ι → ℝ := fun o => match o with | none => 1 | some r => g r y / A r
      have hnone : (none : Option ι) ∉ R.image some := by simp
      have hW_nn : ∀ o ∈ S, 0 ≤ W o := by
        intro o ho
        rcases Finset.mem_insert.mp ho with rfl | ho'
        · exact hs_nn
        · rcases Finset.mem_image.mp ho' with ⟨r, hr, rfl⟩
          exact (hw_pos r hr).le
      have hW_sum : ∑ o ∈ S, W o = 1 := by
        rw [Finset.sum_insert hnone, Finset.sum_image (fun a _ b _ h => Option.some.inj h)]
        dsimp [W, s]; ring
      have hZ_nn : ∀ o ∈ S, 0 ≤ Z o := by
        intro o ho
        rcases Finset.mem_insert.mp ho with rfl | ho'
        · norm_num [Z]
        · rcases Finset.mem_image.mp ho' with ⟨r, hr, rfl⟩
          exact div_nonneg (hg_nn r hr y) (hA_pos r hr).le
      have hamgm := Real.geom_mean_le_arith_mean_weighted S W Z hW_nn hW_sum hZ_nn
      rw [Finset.prod_insert hnone, Finset.prod_image (fun a _ b _ h => Option.some.inj h),
          Finset.sum_insert hnone, Finset.sum_image (fun a _ b _ h => Option.some.inj h)] at hamgm
      simp only [W, Z, Real.one_rpow, one_mul, mul_one] at hamgm
      linarith
    calc ∑ y : Y, p y * ∏ r ∈ R, (g r y / A r) ^ (w r)
        ≤ ∑ y : Y, p y * ((∑ r ∈ R, w r * (g r y / A r)) + s) :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpt y) (hp_nn y)
      _ = (∑ r ∈ R, w r * ((∑ y : Y, p y * g r y) / A r)) + s * (∑ y : Y, p y) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_div, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => by ring
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => by ring
      _ = (∑ r ∈ R, w r) + s := by
            rw [hp_sum, mul_one]
            congr 1
            refine Finset.sum_congr rfl fun r hr => ?_
            change w r * (A r / A r) = w r
            rw [div_self (hA_pos r hr).ne', mul_one]
      _ = 1 := by dsimp [s]; ring

/-- **Lemma 6 (Coordinatewise Finner Inequality):**
Let `X = (X₁, …, Xₘ)` be independent random variables on finite spaces with distributions `p_j`,
and let `(B_r)_{r ∈ R}` be a finite indexed family of subsets of `Fin m` with weights `x_r > 0`
satisfying `∑_{r ∈ R : j ∈ B_r} x_r ≤ 1` for every `j : Fin m`. For nonnegative functions
`f_r` depending only on coordinates in `B_r`:
`E[∏_{r ∈ R} f_r(X)^{x_r}] ≤ ∏_{r ∈ R} (E[f_r(X)])^{x_r}`. -/
theorem finner_inequality {ι : Type*} [DecidableEq ι] :
    ∀ (m : ℕ) (X : Fin m → Type*) [∀ j, Fintype (X j)]
      (p : ∀ j : Fin m, X j → ℝ)
      (_hp_nn : ∀ j x, 0 ≤ p j x) (_hp_sum : ∀ j, ∑ x : X j, p j x = 1)
      (R : Finset ι) (B : ι → Finset (Fin m)) (x : ι → ℝ)
      (_hx_pos : ∀ r ∈ R, 0 < x r)
      (_hx_pack : ∀ j : Fin m, ∑ r ∈ R.filter (fun r => j ∈ B r), x r ≤ 1)
      (f : ι → (∀ j : Fin m, X j) → ℝ)
      (_hf_nn : ∀ r ∈ R, ∀ u, 0 ≤ f r u)
      (_hf_dep : ∀ r ∈ R, ∀ u v, (∀ j ∈ B r, u j = v j) → f r u = f r v),
      ∑ u : (∀ j : Fin m, X j), (∏ j : Fin m, p j (u j)) * (∏ r ∈ R, (f r u) ^ (x r)) ≤
        ∏ r ∈ R, (∑ u : (∀ j : Fin m, X j), (∏ j : Fin m, p j (u j)) * f r u) ^ (x r) := by
  intro m
  induction m with
  | zero =>
    intro X _ p _ _ R B x _ _ f _ _
    simp
  | succ m ih =>
    intro X _ p hp_nn hp_sum R B x hx_pos hx_pack f hf_nn hf_dep
    -- Split (∀ j : Fin (m + 1), X j) ≃ (∀ j : Fin m, X j.castSucc) × X (Fin.last m)
    let e : (∀ j : Fin m, X j.castSucc) × X (Fin.last m) ≃ (∀ j : Fin (m + 1), X j) :=
      { toFun := fun ⟨u', y⟩ => Fin.snoc u' y
        invFun := fun u => (Fin.init u, u (Fin.last m))
        left_inv := fun ⟨u', y⟩ => by
          ext j
          · simp [Fin.init, Fin.snoc_castSucc]
          · simp [Fin.snoc_last]
        right_inv := fun u => Fin.snoc_init_self u }
    -- Rewrite product probability on Fin (m + 1)
    have hprod_snoc : ∀ u' y,
        (∏ j : Fin (m + 1), p j (Fin.snoc u' y j)) =
          (∏ j : Fin m, p j.castSucc (u' j)) * p (Fin.last m) y := by
      intro u' y
      rw [Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    -- Partition R into Rm = {r ∈ R | last m ∈ B r} and R0 = {r ∈ R | last m ∉ B r}
    let Rm := R.filter (fun r => Fin.last m ∈ B r)
    let R0 := R.filter (fun r => Fin.last m ∉ B r)
    -- Define reduced subsets B' r ⊆ Fin m and functions g r on (∀ j : Fin m, X j.castSucc)
    let B' : ι → Finset (Fin m) := fun r => Finset.univ.filter (fun j : Fin m => j.castSucc ∈ B r)
    let g : ι → (∀ j : Fin m, X j.castSucc) → ℝ := fun r u' =>
      ∑ y : X (Fin.last m), p (Fin.last m) y * f r (Fin.snoc u' y)
    -- For r ∈ R0, f r (Fin.snoc u' y) does not depend on y, so g r u' = f r (Fin.snoc u' y)
    have hf_R0_const : ∀ r ∈ R0, ∀ u' y1 y2, f r (Fin.snoc u' y1) = f r (Fin.snoc u' y2) := by
      intro r hr u' y1 y2
      have hnot : Fin.last m ∉ B r := (Finset.mem_filter.mp hr).2
      apply hf_dep r (Finset.mem_filter.mp hr).1
      intro j hj
      revert hj
      refine Fin.lastCases ?_ (fun k _ => by simp [Fin.snoc_castSucc]) j
      intro hlast
      exact absurd hlast hnot
    have hg_R0 : ∀ r ∈ R0, ∀ u' y, g r u' = f r (Fin.snoc u' y) := by
      intro r hr u' y
      dsimp [g]
      have hcongr : ∀ y', p (Fin.last m) y' * f r (Fin.snoc u' y') =
          p (Fin.last m) y' * f r (Fin.snoc u' y) :=
        fun y' => by rw [hf_R0_const r hr u' y' y]
      rw [Finset.sum_congr rfl (fun y' _ => hcongr y'), ← Finset.sum_mul, hp_sum (Fin.last m), one_mul]
    -- Inner Hölder step for each fixed u'
    have hinner : ∀ u' : (∀ j : Fin m, X j.castSucc),
        ∑ y : X (Fin.last m), p (Fin.last m) y * (∏ r ∈ R, (f r (Fin.snoc u' y)) ^ (x r)) ≤
          ∏ r ∈ R, (g r u') ^ (x r) := by
      intro u'
      have hsplit : ∀ y : X (Fin.last m),
          ∏ r ∈ R, (f r (Fin.snoc u' y)) ^ (x r) =
            (∏ r ∈ R0, (g r u') ^ (x r)) * (∏ r ∈ Rm, (f r (Fin.snoc u' y)) ^ (x r)) := by
        intro y
        rw [← Finset.prod_filter_mul_prod_filter_not R (fun r => Fin.last m ∈ B r), mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun r hr => by rw [hg_R0 r hr u' y]
      simp_rw [hsplit]
      have hpull : ∑ y : X (Fin.last m),
          p (Fin.last m) y * ((∏ r ∈ R0, (g r u') ^ (x r)) * (∏ r ∈ Rm, (f r (Fin.snoc u' y)) ^ (x r))) =
          (∏ r ∈ R0, (g r u') ^ (x r)) *
          ∑ y : X (Fin.last m), p (Fin.last m) y * (∏ r ∈ Rm, (f r (Fin.snoc u' y)) ^ (x r)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hpull]
      have hR0_nn : 0 ≤ ∏ r ∈ R0, (g r u') ^ (x r) :=
        Finset.prod_nonneg fun r hr => Real.rpow_nonneg
          (Finset.sum_nonneg fun y _ => mul_nonneg (hp_nn _ y) (hf_nn r (Finset.mem_filter.mp hr).1 _)) _
      have hhold := discrete_gen_holder (p (Fin.last m)) (hp_nn (Fin.last m)) (hp_sum (Fin.last m))
        Rm x (fun r hr => hx_pos r (Finset.mem_filter.mp hr).1) (hx_pack (Fin.last m))
        (fun r y => f r (Fin.snoc u' y)) (fun r hr y => hf_nn r (Finset.mem_filter.mp hr).1 _)
      calc (∏ r ∈ R0, (g r u') ^ (x r)) *
            ∑ y : X (Fin.last m), p (Fin.last m) y * (∏ r ∈ Rm, (f r (Fin.snoc u' y)) ^ (x r))
          ≤ (∏ r ∈ R0, (g r u') ^ (x r)) * (∏ r ∈ Rm, (g r u') ^ (x r)) :=
              mul_le_mul_of_nonneg_left hhold hR0_nn
        _ = ∏ r ∈ R, (g r u') ^ (x r) := by
              rw [mul_comm]; exact Finset.prod_filter_mul_prod_filter_not R _ _
    -- Apply induction hypothesis to g on Fin m
    have hg_nn : ∀ r ∈ R, ∀ u', 0 ≤ g r u' := fun r hr u' =>
      Finset.sum_nonneg fun y _ => mul_nonneg (hp_nn _ y) (hf_nn r hr _)
    have hg_dep : ∀ r ∈ R, ∀ u' v', (∀ j ∈ B' r, u' j = v' j) → g r u' = g r v' := by
      intro r hr u' v' huv
      dsimp [g]
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      apply hf_dep r hr
      intro j hj
      revert hj
      refine Fin.lastCases ?_ (fun k hk => ?_) j
      · intro _; simp [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
        exact huv k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
    have hx_pack' : ∀ j : Fin m, ∑ r ∈ R.filter (fun r => j ∈ B' r), x r ≤ 1 := by
      intro j
      have hfilt : R.filter (fun r => j ∈ B' r) = R.filter (fun r => j.castSucc ∈ B r) := by
        ext r; simp [B']
      rw [hfilt]
      exact hx_pack j.castSucc
    have hih := ih (fun j => X j.castSucc) (fun j => p j.castSucc)
      (fun j => hp_nn j.castSucc) (fun j => hp_sum j.castSucc)
      R B' x hx_pos hx_pack' g hg_nn hg_dep
    -- Reassemble sums using equivalence e
    have hlhs_eq :
        ∑ u : (∀ j : Fin (m + 1), X j), (∏ j : Fin (m + 1), p j (u j)) * (∏ r ∈ R, (f r u) ^ (x r)) =
        ∑ u' : (∀ j : Fin m, X j.castSucc), (∏ j : Fin m, p j.castSucc (u' j)) *
          ∑ y : X (Fin.last m), p (Fin.last m) y * (∏ r ∈ R, (f r (Fin.snoc u' y)) ^ (x r)) := by
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp [e]; rw [hprod_snoc]; ring
    have hrhs_eq : ∀ r ∈ R,
        ∑ u' : (∀ j : Fin m, X j.castSucc), (∏ j : Fin m, p j.castSucc (u' j)) * g r u' =
        ∑ u : (∀ j : Fin (m + 1), X j), (∏ j : Fin (m + 1), p j (u j)) * f r u := by
      intro r _
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u' _ => ?_
      dsimp [g, e]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hprod_snoc]; ring
    rw [hlhs_eq]
    calc ∑ u' : (∀ j : Fin m, X j.castSucc), (∏ j : Fin m, p j.castSucc (u' j)) *
            ∑ y : X (Fin.last m), p (Fin.last m) y * (∏ r ∈ R, (f r (Fin.snoc u' y)) ^ (x r))
        ≤ ∑ u' : (∀ j : Fin m, X j.castSucc), (∏ j : Fin m, p j.castSucc (u' j)) *
            (∏ r ∈ R, (g r u') ^ (x r)) := by
            refine Finset.sum_le_sum fun u' _ => ?_
            exact mul_le_mul_of_nonneg_left (hinner u')
              (Finset.prod_nonneg fun j _ => hp_nn j.castSucc _)
      _ ≤ ∏ r ∈ R, (∑ u' : (∀ j : Fin m, X j.castSucc), (∏ j : Fin m, p j.castSucc (u' j)) * g r u') ^ (x r) := hih
      _ = ∏ r ∈ R, (∑ u : (∀ j : Fin (m + 1), X j), (∏ j : Fin (m + 1), p j (u j)) * f r u) ^ (x r) :=
          Finset.prod_congr rfl fun r hr => by rw [hrhs_eq r hr]

/-! ### Lemma 7: Less-Noisy `BSC(α)`-to-`BEC(1 - (1 - 2α)²)` Comparison & Tensorization -/

/-- Concavity of `Δ(p) = (1 - 2α)² h₂(p) - h₂((1 - 2α)p + α)` on `[0, 1]` for `α ∈ (0, 1/2)`. -/
theorem lessNoisy_delta_concave {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    ConcaveOn ℝ (Set.Icc 0 1)
      (fun p => (1 - 2 * α) ^ 2 * InfoTheory.binaryEntropy p -
        InfoTheory.binaryEntropy ((1 - 2 * α) * p + α)) := by
  set s := (1 - 2 * α) ^ 2
  set c := 1 - 2 * α
  have hc0 : 0 < c := by dsimp [c]; linarith
  have hc1 : c < 1 := by dsimp [c]; linarith
  let Δ : ℝ → ℝ := fun p => s * InfoTheory.binaryEntropy p - InfoTheory.binaryEntropy (c * p + α)
  let Δ' : ℝ → ℝ := fun p =>
    s * (Real.log ((1 - p) / p) / Real.log 2) -
      c * (Real.log ((1 - (c * p + α)) / (c * p + α)) / Real.log 2)
  have hconv_in : ∀ p ∈ Set.Icc (0 : ℝ) 1, c * p + α ∈ Set.Ioo (0 : ℝ) 1 := by
    intro p hp
    dsimp [c]
    exact ⟨by nlinarith [hp.1], by nlinarith [hp.2]⟩
  have hΔ_cont : ContinuousOn Δ (Set.Icc 0 1) := by
    have h1 : ContinuousOn (fun p => s * InfoTheory.binaryEntropy p) (Set.Icc 0 1) :=
      continuousOn_const.mul binaryEntropy_continuousOn
    have h2 : ContinuousOn (fun p => InfoTheory.binaryEntropy (c * p + α)) (Set.Icc 0 1) :=
      binaryEntropy_continuousOn.comp
        ((continuous_const.mul continuous_id).add continuous_const).continuousOn
        (fun p hp => Set.Ioo_subset_Icc_self (hconv_in p hp))
    exact h1.sub h2
  have hΔ_deriv : ∀ p ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Δ (Δ' p) p := by
    intro p hp
    have hin := hconv_in p (Set.Ioo_subset_Icc_self hp)
    have hd1 := (hasDerivAt_binaryEntropy hp.1 hp.2).const_mul s
    have hlin : HasDerivAt (fun t : ℝ => c * t + α) c p :=
      (((hasDerivAt_id' p).const_mul c).fun_add (hasDerivAt_const p α)).congr_deriv (by ring)
    have hd2 := (hasDerivAt_binaryEntropy hin.1 hin.2).comp p hlin
    exact (hd1.fun_sub hd2).congr_deriv (by dsimp [Δ']; ring)
  have hΔ'_anti : AntitoneOn Δ' (Set.Ioo 0 1) := by
    have hΔ'' : ∀ p ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Δ'
        ((1 / Real.log 2) * (-s / (p * (1 - p)) + c ^ 2 / ((c * p + α) * (1 - (c * p + α))))) p := by
      intro p hp
      have hin := hconv_in p (Set.Ioo_subset_Icc_self hp)
      have hd1 := (hasDerivAt_binaryEntropy_deriv hp.1 hp.2).const_mul s
      have hlin : HasDerivAt (fun t : ℝ => c * t + α) c p :=
        (((hasDerivAt_id' p).const_mul c).fun_add (hasDerivAt_const p α)).congr_deriv (by ring)
      have hd2 := ((hasDerivAt_binaryEntropy_deriv hin.1 hin.2).comp p hlin).const_mul c
      refine (hd1.fun_sub hd2).congr_deriv ?_
      have hp1 : 0 < 1 - p := by linarith [hp.2]
      have hq1 : 0 < 1 - (c * p + α) := by linarith [hin.2]
      field_simp [hp.1.ne', hp1.ne', hin.1.ne', hq1.ne', log_two_pos.ne']
      ring
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 1) ?_ ?_ ?_
    · intro p hp; exact (hΔ'' p hp).continuousAt.continuousWithinAt
    · intro p hp; rw [interior_Ioo] at hp; exact (hΔ'' p hp).differentiableAt.differentiableWithinAt
    · intro p hp
      rw [interior_Ioo] at hp
      rw [(hΔ'' p hp).deriv]
      have hin := hconv_in p (Set.Ioo_subset_Icc_self hp)
      have hp_prod : 0 < p * (1 - p) := mul_pos hp.1 (by linarith [hp.2])
      have hq_prod : 0 < (c * p + α) * (1 - (c * p + α)) := mul_pos hin.1 (by linarith [hin.2])
      -- Show (c*p + α)(1 - (c*p + α)) ≥ p(1 - p)
      have hprod_ge : p * (1 - p) ≤ (c * p + α) * (1 - (c * p + α)) := by
        have hdiff : (c * p + α) * (1 - (c * p + α)) - p * (1 - p) =
            α * (1 - α) * (1 - 2 * p) ^ 2 := by
          dsimp [c]; ring
        have hnn : 0 ≤ α * (1 - α) * (1 - 2 * p) ^ 2 := by
          have : 0 < 1 - α := by linarith
          positivity
        linarith
      apply mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one log_two_pos.le)
      have hsc : s = c ^ 2 := rfl
      rw [hsc]
      have hdiv_le : c ^ 2 / ((c * p + α) * (1 - (c * p + α))) ≤ c ^ 2 / (p * (1 - p)) :=
        div_le_div_of_nonneg_left (sq_nonneg c) hp_prod hprod_ge
      linarith [show -(c ^ 2) / (p * (1 - p)) = -(c ^ 2 / (p * (1 - p))) by ring]
  -- Concavity from antitone derivative on (0, 1) via MVT
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  -- WLOG x ≤ y (by symmetry of the convex combination)
  suffices hordered : ∀ u v : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 → u ≤ v →
      ∀ p q : ℝ, 0 < p → 0 < q → p + q = 1 →
      p * Δ u + q * Δ v ≤ Δ (p * u + q * v) by
    rcases le_total x y with hxy | hyx
    · exact hordered x y hx hy hxy a b ha_pos hb_pos hab
    · rw [add_comm (a * Δ x), add_comm (a * x)]
      exact hordered y x hy hx hyx b a hb_pos ha_pos (by linarith)
  intro u v hu hv huv p q hp hq hpq
  rcases eq_or_lt_of_le huv with rfl | hlt
  · rw [← add_mul, ← add_mul, hpq, one_mul, one_mul]
  set z := p * u + q * v
  have hzu : z - u = q * (v - u) := by dsimp [z]; linear_combination u * hpq
  have hvz : v - z = p * (v - u) := by dsimp [z]; linear_combination -v * hpq
  have hvu : 0 < v - u := by linarith
  have huz : u < z := by nlinarith [mul_pos hq hvu]
  have hzv : z < v := by nlinarith [mul_pos hp hvu]
  have hz_mem : z ∈ Set.Icc (0 : ℝ) 1 := ⟨by nlinarith [hu.1, hv.1], by nlinarith [hu.2, hv.2]⟩
  obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_hasDerivAt_eq_slope Δ Δ' huz
    (hΔ_cont.mono (Set.Icc_subset_Icc hu.1 hz_mem.2))
    (fun t ht => hΔ_deriv t ⟨lt_of_le_of_lt hu.1 ht.1, lt_of_lt_of_le ht.2 hz_mem.2⟩)
  obtain ⟨ξ₂, hξ₂, hslope₂⟩ := exists_hasDerivAt_eq_slope Δ Δ' hzv
    (hΔ_cont.mono (Set.Icc_subset_Icc hz_mem.1 hv.2))
    (fun t ht => hΔ_deriv t ⟨lt_of_le_of_lt hz_mem.1 ht.1, lt_of_lt_of_le ht.2 hv.2⟩)
  have hanti : Δ' ξ₂ ≤ Δ' ξ₁ :=
    hΔ'_anti ⟨lt_of_le_of_lt hu.1 hξ₁.1, lt_of_lt_of_le hξ₁.2 hz_mem.2⟩
      ⟨lt_of_le_of_lt hz_mem.1 hξ₂.1, lt_of_lt_of_le hξ₂.2 hv.2⟩ (lt_trans hξ₁.2 hξ₂.1).le
  rw [hslope₁, hslope₂, hzu, hvz] at hanti
  have hden1 : 0 < p * (v - u) := mul_pos hp hvu
  have hden2 : 0 < q * (v - u) := mul_pos hq hvu
  rw [div_le_div_iff₀ hden1 hden2] at hanti
  have hmul : (Δ v - Δ z) * (q * (v - u)) ≤ (Δ z - Δ u) * (p * (v - u)) := hanti
  have hcancel : (Δ v - Δ z) * q ≤ (Δ z - Δ u) * p :=
    le_of_mul_le_mul_right (by linarith) hvu
  have hgoal : p * Δ u + q * Δ v ≤ (p + q) * Δ z := by linarith
  rwa [hpq, one_mul] at hgoal

/-- Shannon entropy in bits of a finite weight function `w : α → ℝ` (assumed nonnegative, sum 1). -/
noncomputable def finEntropy {α : Type*} [Fintype α] (w : α → ℝ) : ℝ :=
  ∑ a : α, InfoTheory.negPLogP (w a)

/-- Conditional entropy `H(A | B)` in bits for a finite joint distribution `P : α × β → ℝ`. -/
noncomputable def finCondEntropy {α β : Type*} [Fintype α] [Fintype β] (P : α × β → ℝ) : ℝ :=
  ∑ b : β,
    let pb := ∑ a : α, P (a, b)
    if pb = 0 then 0 else pb * finEntropy (fun a => P (a, b) / pb)

/-- Mutual information `I(A; B) = H(A) - H(A | B)` in bits for a finite joint distribution. -/
noncomputable def finMutualInfo {α β : Type*} [Fintype α] [Fintype β] (P : α × β → ℝ) : ℝ :=
  finEntropy (fun a => ∑ b : β, P (a, b)) - finCondEntropy P

/-- Conditional mutual information `I(A; B | C)` in bits for a finite joint distribution. -/
noncomputable def finCondMutualInfo {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : α × β × γ → ℝ) : ℝ :=
  ∑ c : γ,
    let pc := ∑ a : α, ∑ b : β, P (a, b, c)
    if pc = 0 then 0 else pc * finMutualInfo (fun ab : α × β => P (ab.1, ab.2, c) / pc)

/-- Binary symmetric channel `BSC(α)` kernel on `ZMod 2`. -/
def bscKernel (α : ℝ) (x y : ZMod 2) : ℝ :=
  if y = x then 1 - α else α

/-- Binary erasure channel `BEC(1 - s)` kernel from `ZMod 2` to `Option (ZMod 2)`
(`some x` with probability `s`, `none` (erasure) with probability `1 - s`). -/
def becKernel (s : ℝ) (x : ZMod 2) (z : Option (ZMod 2)) : ℝ :=
  match z with
  | none => 1 - s
  | some b => if b = x then s else 0

/-- Helper: sum over `ZMod 2` equals `f 0 + f 1`. -/
lemma sum_zmod2 (f : ZMod 2 → ℝ) : ∑ x : ZMod 2, f x = f 0 + f 1 := by
  have h : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]

lemma finEntropy_bernoulli_zmod2 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    finEntropy (fun b : ZMod 2 => if b = 1 then p else 1 - p) = InfoTheory.binaryEntropy p := by
  unfold finEntropy InfoTheory.binaryEntropy
  rw [sum_zmod2]
  simp [add_comm]

/-- **Lemma 7 (Single-letter `m = 1` less-noisy comparison):**
For any finite joint distribution `P_{U, X}` on `U × ZMod 2` and `α ∈ (0, 1/2)`, `s = (1 - 2α)²`:
`I(U; Y) ≤ I(U; Z)` where `Y = BSC(α)(X)` and `Z = BEC(1 - s)(X)`. -/
theorem lessNoisy_single_letter {U : Type*} [Fintype U]
    (P : U × ZMod 2 → ℝ) (hP_nn : ∀ ux, 0 ≤ P ux) (hP_sum : ∑ ux : U × ZMod 2, P ux = 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    let s := (1 - 2 * α) ^ 2
    let PY : U × ZMod 2 → ℝ := fun uy => ∑ x : ZMod 2, P (uy.1, x) * bscKernel α x uy.2
    let PZ : U × Option (ZMod 2) → ℝ := fun uz => ∑ x : ZMod 2, P (uz.1, x) * becKernel s x uz.2
    finMutualInfo (fun yu : ZMod 2 × U => PY (yu.2, yu.1)) ≤
      finMutualInfo (fun zu : Option (ZMod 2) × U => PZ (zu.2, zu.1)) := by
  intro s PY PZ
  have hs0 : 0 ≤ s := sq_nonneg _
  have hs1 : s ≤ 1 := by dsimp [s]; nlinarith
  let pu : U → ℝ := fun u => P (u, 0) + P (u, 1)
  have hpu_eq : ∀ u, pu u = ∑ x : ZMod 2, P (u, x) := fun u => by
    dsimp [pu]; rw [sum_zmod2]
  have hpu_nn : ∀ u, 0 ≤ pu u := fun u => add_nonneg (hP_nn (u, 0)) (hP_nn (u, 1))
  have hpu_sum : ∑ u : U, pu u = 1 := by
    simp_rw [hpu_eq]
    rw [← Fintype.sum_prod_type']
    exact hP_sum
  let q : U → ℝ := fun u => if pu u = 0 then 0 else P (u, 1) / pu u
  have hq_mem : ∀ u, q u ∈ Set.Icc (0 : ℝ) 1 := by
    intro u
    dsimp [q]
    split_ifs with h0
    · exact ⟨le_rfl, zero_le_one⟩
    · have hpos : 0 < pu u := lt_of_le_of_ne (hpu_nn u) (Ne.symm h0)
      refine ⟨div_nonneg (hP_nn (u, 1)) hpos.le, ?_⟩
      rw [div_le_one hpos]
      dsimp [pu]; linarith [hP_nn (u, 0)]
  set pbar := ∑ u : U, pu u * q u
  have hpbar_eq : pbar = ∑ u : U, P (u, 1) := by
    dsimp [pbar, q]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs with h0
    · have h1 : P (u, 1) = 0 := by dsimp [pu] at h0; linarith [hP_nn (u, 0), hP_nn (u, 1)]
      simp [h0, h1]
    · exact mul_div_cancel₀ _ h0
  have hpbar_0 : 0 ≤ pbar := Finset.sum_nonneg fun u _ => mul_nonneg (hpu_nn u) (hq_mem u).1
  have hpbar_1 : pbar ≤ 1 := by
    calc pbar ≤ ∑ u : U, pu u * 1 := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hq_mem u).2 (hpu_nn u)
      _ = 1 := by simp [hpu_sum]
  -- Compute I(Y; U) = h₂((1-2α)*pbar + α) - ∑ u, pu u * h₂((1-2α)*q u + α)
  have hIY : finMutualInfo (fun yu : ZMod 2 × U => PY (yu.2, yu.1)) =
      InfoTheory.binaryEntropy ((1 - 2 * α) * pbar + α) -
      ∑ u : U, pu u * InfoTheory.binaryEntropy ((1 - 2 * α) * q u + α) := by
    unfold finMutualInfo finCondEntropy
    congr 1
    · -- H(Y)
      have hmarg : (fun y : ZMod 2 => ∑ u : U, PY (u, y)) =
          (fun y : ZMod 2 => if y = 1 then (1 - 2 * α) * pbar + α else 1 - ((1 - 2 * α) * pbar + α)) := by
        funext y
        dsimp [PY]
        have h0_sum : ∑ u : U, P (u, 0) = 1 - pbar := by
          have : (∑ u : U, P (u, 0)) + (∑ u : U, P (u, 1)) = 1 := by
            rw [← Finset.sum_add_distrib]; exact hpu_sum
          linarith [hpbar_eq]
        simp_rw [sum_zmod2, bscKernel]
        have hy_cases : y = 0 ∨ y = 1 := by fin_cases y <;> [left; right] <;> rfl
        rcases hy_cases with rfl | rfl
        · simp only [show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, h0_sum, ← hpbar_eq]
          ring
        · simp only [show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, h0_sum, ← hpbar_eq]
          ring
      rw [hmarg]
      exact finEntropy_bernoulli_zmod2 (by nlinarith) (by nlinarith)
    · -- H(Y | U)
      refine Finset.sum_congr rfl fun u _ => ?_
      have hsum_y : ∑ y : ZMod 2, PY (u, y) = pu u := by
        dsimp [PY, pu]
        simp_rw [sum_zmod2, bscKernel]
        simp only [show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
        ring
      dsimp only
      rw [hsum_y]
      split_ifs with h0
      · simp [h0]
      · congr 1
        have hcond : (fun y : ZMod 2 => PY (u, y) / pu u) =
            (fun y : ZMod 2 => if y = 1 then (1 - 2 * α) * q u + α else 1 - ((1 - 2 * α) * q u + α)) := by
          funext y
          dsimp [PY, q]
          rw [if_neg h0]
          have hP0 : P (u, 0) / pu u = 1 - P (u, 1) / pu u := by
            dsimp [pu] at h0 ⊢; field_simp [h0]; ring
          simp_rw [sum_zmod2, bscKernel]
          have hy_cases : y = 0 ∨ y = 1 := by fin_cases y <;> [left; right] <;> rfl
          rcases hy_cases with rfl | rfl
          · simp only [show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
            rw [add_div, mul_div_right_comm, mul_div_right_comm, hP0]; ring
          · simp only [show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
            rw [add_div, mul_div_right_comm, mul_div_right_comm, hP0]; ring
        rw [hcond]
        have hqu := hq_mem u
        exact finEntropy_bernoulli_zmod2 (by nlinarith [hqu.1]) (by nlinarith [hqu.2])
  -- Compute I(Z; U) = s * (h₂(pbar) - ∑ u, pu u * h₂(q u))
  have hbec_ent : ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      finEntropy (fun z : Option (ZMod 2) =>
        match z with | none => 1 - s | some b => if b = 1 then s * p else s * (1 - p)) =
      InfoTheory.binaryEntropy s + s * InfoTheory.binaryEntropy p := by
    intro p hp0 hp1
    unfold finEntropy
    rw [Fintype.sum_option, sum_zmod2]
    simp only [show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte]
    -- Use negPLogP (s * a) = s * negPLogP a + a * negPLogP s (for s, a ≥ 0)
    have hmul_nplp : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        InfoTheory.negPLogP (a * b) = a * InfoTheory.negPLogP b + b * InfoTheory.negPLogP a := by
      intro a b ha hb
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp [InfoTheory.negPLogP]
      rcases eq_or_lt_of_le hb with rfl | hb'
      · simp [InfoTheory.negPLogP]
      unfold InfoTheory.negPLogP InfoTheory.log2
      have hab' : 0 < a * b := mul_pos ha' hb'
      rw [if_neg (not_le.mpr hab'), if_neg (not_le.mpr hb'), if_neg (not_le.mpr ha'),
          Real.log_mul ha'.ne' hb'.ne']
      ring
    rw [hmul_nplp s (1 - p) hs0 (by linarith), hmul_nplp s p hs0 hp0]
    unfold InfoTheory.binaryEntropy
    ring
  have hIZ : finMutualInfo (fun zu : Option (ZMod 2) × U => PZ (zu.2, zu.1)) =
      s * InfoTheory.binaryEntropy pbar - ∑ u : U, pu u * (s * InfoTheory.binaryEntropy (q u)) := by
    unfold finMutualInfo finCondEntropy
    have hHZ : finEntropy (fun z : Option (ZMod 2) => ∑ u : U, PZ (u, z)) =
        InfoTheory.binaryEntropy s + s * InfoTheory.binaryEntropy pbar := by
      have hmarg : (fun z : Option (ZMod 2) => ∑ u : U, PZ (u, z)) =
          (fun z : Option (ZMod 2) => match z with | none => 1 - s | some b => if b = 1 then s * pbar else s * (1 - pbar)) := by
        funext z
        dsimp [PZ]
        have h0_sum : ∑ u : U, P (u, 0) = 1 - pbar := by
          have : (∑ u : U, P (u, 0)) + (∑ u : U, P (u, 1)) = 1 := by
            rw [← Finset.sum_add_distrib]; exact hpu_sum
          linarith [hpbar_eq]
        cases z with
        | none =>
          simp_rw [sum_zmod2, becKernel]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, h0_sum, ← hpbar_eq]; ring
        | some b =>
          simp_rw [sum_zmod2, becKernel]
          have hb_cases : b = 0 ∨ b = 1 := by fin_cases b <;> [left; right] <;> rfl
          rcases hb_cases with rfl | rfl
          · simp only [show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, mul_zero, add_zero]
            rw [← Finset.sum_mul, h0_sum]; ring
          · simp only [show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_add]
            rw [← Finset.sum_mul, ← hpbar_eq]; ring
      rw [hmarg]
      exact hbec_ent pbar hpbar_0 hpbar_1
    have hHZu : ∑ u : U, (let pb := ∑ z : Option (ZMod 2), PZ (u, z);
        if pb = 0 then 0 else pb * finEntropy (fun z => PZ (u, z) / pb)) =
        InfoTheory.binaryEntropy s + ∑ u : U, pu u * (s * InfoTheory.binaryEntropy (q u)) := by
      have hterm : ∀ u : U,
          (let pb := ∑ z : Option (ZMod 2), PZ (u, z);
            if pb = 0 then 0 else pb * finEntropy (fun z => PZ (u, z) / pb)) =
          pu u * InfoTheory.binaryEntropy s + pu u * (s * InfoTheory.binaryEntropy (q u)) := by
        intro u
        have hsum_z : ∑ z : Option (ZMod 2), PZ (u, z) = pu u := by
          dsimp [PZ, pu]
          rw [Fintype.sum_option]
          simp_rw [sum_zmod2, becKernel]
          simp only [show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, mul_zero, add_zero, zero_add]
          ring
        dsimp only
        rw [hsum_z]
        split_ifs with h0
        · simp [h0]
        · have hcond : (fun z : Option (ZMod 2) => PZ (u, z) / pu u) =
              (fun z : Option (ZMod 2) => match z with
                | none => 1 - s | some b => if b = 1 then s * q u else s * (1 - q u)) := by
            funext z
            dsimp [PZ, q]
            rw [if_neg h0]
            have hP0 : P (u, 0) / pu u = 1 - P (u, 1) / pu u := by
              dsimp [pu] at h0 ⊢; field_simp [h0]; ring
            cases z with
            | none =>
              simp_rw [sum_zmod2, becKernel]
              rw [add_div, mul_div_right_comm, mul_div_right_comm, hP0]; ring
            | some b =>
              simp_rw [sum_zmod2, becKernel]
              have hb_cases : b = 0 ∨ b = 1 := by fin_cases b <;> [left; right] <;> rfl
              rcases hb_cases with rfl | rfl
              · simp only [show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, mul_zero, add_zero]
                rw [mul_div_right_comm, hP0]; ring
              · simp only [show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_add]
                rw [mul_div_right_comm]; ring
          rw [hcond, hbec_ent (q u) (hq_mem u).1 (hq_mem u).2, mul_add]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hpu_sum, one_mul]
    rw [hHZ, hHZu]; ring
  -- Apply Jensen's inequality for the concave function Δ
  rw [hIY, hIZ]
  have hconc := lessNoisy_delta_concave hα0 hα1
  have hjensen := hconc.le_map_sum (t := Finset.univ) (w := pu) (p := q)
    (fun u _ => hpu_nn u) hpu_sum (fun u _ => hq_mem u)
  simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib] at hjensen
  change ∑ u : U, pu u * (s * InfoTheory.binaryEntropy (q u)) -
      ∑ u : U, pu u * InfoTheory.binaryEntropy ((1 - 2 * α) * q u + α) ≤
    s * InfoTheory.binaryEntropy pbar - InfoTheory.binaryEntropy ((1 - 2 * α) * pbar + α) at hjensen
  linarith

/-- Product `BSC(α)^⊗m` kernel on `Fin m → ZMod 2`. -/
def bscProdKernel {m : ℕ} (α : ℝ) (x y : Fin m → ZMod 2) : ℝ :=
  ∏ j : Fin m, bscKernel α (x j) (y j)

/-- Product `BEC(1 - s)^⊗m` kernel from `Fin m → ZMod 2` to `Fin m → Option (ZMod 2)`. -/
def becProdKernel {m : ℕ} (s : ℝ) (x : Fin m → ZMod 2) (z : Fin m → Option (ZMod 2)) : ℝ :=
  ∏ j : Fin m, becKernel s (x j) (z j)

/-- Helper: chain rule for `finMutualInfo` on a pair `(A, B)` vs `U`:
`I((A, B); U) = I(A; U) + I(B; U | A)` (actually `H(A, B) = H(A) + H(B | A)`). -/
lemma finEntropy_prod_eq_add_cond {α β : Type*} [Fintype α] [Fintype β]
    (P : α × β → ℝ) (hP_nn : ∀ ab, 0 ≤ P ab) :
    finEntropy P = finEntropy (fun a => ∑ b : β, P (a, b)) +
      finCondEntropy (fun ba : β × α => P (ba.2, ba.1)) := by
  unfold finEntropy finCondEntropy
  rw [Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  set pa := ∑ b : β, P (a, b)
  have hpa_nn : 0 ≤ pa := Finset.sum_nonneg fun b _ => hP_nn (a, b)
  dsimp only
  split_ifs with h0
  · have hall : ∀ b, P (a, b) = 0 := fun b =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun b' _ => hP_nn (a, b'))).mp h0 b (Finset.mem_univ b)
    simp [hall, h0, InfoTheory.negPLogP]
  · have hpa_pos : 0 < pa := lt_of_le_of_ne hpa_nn (Ne.symm h0)
    unfold finEntropy
    rw [Finset.mul_sum]
    have hsplit : ∀ b : β,
        InfoTheory.negPLogP (P (a, b)) =
          pa * InfoTheory.negPLogP (P (a, b) / pa) + (P (a, b) / pa) * InfoTheory.negPLogP pa := by
      intro b
      rcases eq_or_lt_of_le (hP_nn (a, b)) with h0b | hbpos
      · rw [← h0b]; simp [InfoTheory.negPLogP]
      · unfold InfoTheory.negPLogP InfoTheory.log2
        have hdpos : 0 < P (a, b) / pa := div_pos hbpos hpa_pos
        rw [if_neg (not_le.mpr hbpos), if_neg (not_le.mpr hdpos), if_neg (not_le.mpr hpa_pos),
            Real.log_div hbpos.ne' hpa_pos.ne']
        field_simp [hpa_pos.ne', log_two_pos.ne']
        ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
    change _ = InfoTheory.negPLogP pa + _
    rw [div_self h0, one_mul, add_comm]

/-- Helper: `I(U; (A, B)) = I(U; A) + I(U; B | A)` for any finite joint distribution `P(a, b, u)`. -/
lemma finMutualInfo_prod_chain {A B U : Type*} [Fintype A] [Fintype B] [Fintype U]
    (P : (A × B) × U → ℝ) (hP_nn : ∀ x, 0 ≤ P x) :
    finMutualInfo P =
      finMutualInfo (fun au : A × U => ∑ b : B, P ((au.1, b), au.2)) +
      finCondMutualInfo (fun bua : B × U × A => P ((bua.2.2, bua.1), bua.2.1)) := by
  unfold finMutualInfo finCondMutualInfo
  -- H(A, B) = H(A) + H(B | A)
  have h1 := finEntropy_prod_eq_add_cond (fun ab : A × B => ∑ u : U, P (ab, u))
    (fun ab => Finset.sum_nonneg fun u _ => hP_nn (ab, u))
  -- H(A, B | U) = H(A | U) + H(B | U, A)
  have h2 : finCondEntropy P =
      finCondEntropy (fun au : A × U => ∑ b : B, P ((au.1, b), au.2)) +
      ∑ a : A, let pa := ∑ b : B, ∑ u : U, P ((a, b), u);
        if pa = 0 then 0 else pa * finCondEntropy (fun bu : B × U => P ((a, bu.1), bu.2) / pa) := by
    unfold finCondEntropy
    -- Expand each u-term of finCondEntropy P using finEntropy_prod_eq_add_cond
    have hstep : ∀ u : U,
        (let pu := ∑ ab : A × B, P (ab, u);
          if pu = 0 then 0 else pu * finEntropy (fun ab => P (ab, u) / pu)) =
        (let pu := ∑ a : A, ∑ b : B, P ((a, b), u);
          if pu = 0 then 0 else pu * finEntropy (fun a => (∑ b : B, P ((a, b), u)) / pu)) +
        ∑ a : A, (let pau := ∑ b : B, P ((a, b), u);
          if pau = 0 then 0 else pau * finEntropy (fun b => P ((a, b), u) / pau)) := by
      intro u
      have hpu_eq : ∑ ab : A × B, P (ab, u) = ∑ a : A, ∑ b : B, P ((a, b), u) :=
        Fintype.sum_prod_type _
      dsimp only
      rw [hpu_eq]
      split_ifs with hpu0
      · symm; rw [zero_add]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hpau0 : ∑ b : B, P ((a, b), u) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ => Finset.sum_nonneg fun b' _ => hP_nn ((a', b'), u))).mp hpu0 a (Finset.mem_univ a)
        simp [hpau0]
      · have hpu_pos : 0 < ∑ a : A, ∑ b : B, P ((a, b), u) :=
          lt_of_le_of_ne (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hP_nn ((a, b), u)) (Ne.symm hpu0)
        rw [finEntropy_prod_eq_add_cond (fun ab => P (ab, u) / (∑ a : A, ∑ b : B, P ((a, b), u)))
          (fun ab => div_nonneg (hP_nn (ab, u)) hpu_pos.le), mul_add]
        congr 1
        · congr 1; apply congrArg finEntropy; funext a; rw [← Finset.sum_div]
        · unfold finCondEntropy
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_div]
          by_cases hpau0 : ∑ b : B, P ((a, b), u) = 0
          · simp [hpau0]
          · have hdiv0 : (∑ b : B, P ((a, b), u)) / (∑ a' : A, ∑ b' : B, P ((a', b'), u)) ≠ 0 :=
              div_ne_zero hpau0 hpu0
            rw [if_neg hdiv0, if_neg hpau0]
            have hmul_cancel : (∑ a' : A, ∑ b' : B, P ((a', b'), u)) *
                ((∑ b : B, P ((a, b), u)) / (∑ a' : A, ∑ b' : B, P ((a', b'), u))) =
                ∑ b : B, P ((a, b), u) := mul_div_cancel₀ _ hpu0
            rw [← mul_assoc, hmul_cancel]
            congr 1; apply congrArg finEntropy; funext b
            rw [div_div_div_cancel_right₀ hpu0]
    simp_rw [hstep, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    set pa := ∑ b : B, ∑ u : U, P ((a, b), u)
    by_cases hpa0 : pa = 0
    · rw [if_pos hpa0]
      refine Finset.sum_eq_zero fun u _ => ?_
      have hpau0 : ∑ b : B, P ((a, b), u) = 0 := by
        have hswap : ∑ u' : U, ∑ b : B, P ((a, b), u') = 0 := by rw [Finset.sum_comm]; exact hpa0
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun u' _ => Finset.sum_nonneg fun b _ => hP_nn ((a, b), u'))).mp hswap u (Finset.mem_univ u)
      simp [hpau0]
    · rw [if_neg hpa0]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_div]
      by_cases hpau0 : ∑ b : B, P ((a, b), u) = 0
      · simp [hpau0]
      · have hdiv0 : (∑ b : B, P ((a, b), u)) / pa ≠ 0 := div_ne_zero hpau0 hpa0
        rw [if_neg hpau0, if_neg hdiv0, ← mul_assoc, mul_div_cancel₀ _ hpa0]
        congr 1; apply congrArg finEntropy; funext b
        rw [div_div_div_cancel_right₀ hpa0]
  -- Combine h1 and h2
  have h1' : finEntropy (fun ab : A × B => ∑ u : U, P (ab, u)) =
      finEntropy (fun a : A => ∑ u : U, ∑ b : B, P ((a, b), u)) +
      ∑ a : A, let pa := ∑ b : B, ∑ u : U, P ((a, b), u);
        if pa = 0 then 0 else pa * finEntropy (fun b => (∑ u : U, P ((a, b), u)) / pa) := by
    rw [h1]
    congr 1
    apply congrArg finEntropy; funext a; exact Finset.sum_comm
  rw [h1', h2]
  have hcond_eq :
      ∑ a : A, (let pa := ∑ b : B, ∑ u : U, P ((a, b), u);
        if pa = 0 then 0 else pa * (finEntropy (fun b => ∑ u : U, P ((a, b), u) / pa) -
          finCondEntropy (fun bu : B × U => P ((a, bu.1), bu.2) / pa))) =
      (∑ a : A, let pa := ∑ b : B, ∑ u : U, P ((a, b), u);
        if pa = 0 then 0 else pa * finEntropy (fun b => (∑ u : U, P ((a, b), u)) / pa)) -
      (∑ a : A, let pa := ∑ b : B, ∑ u : U, P ((a, b), u);
        if pa = 0 then 0 else pa * finCondEntropy (fun bu : B × U => P ((a, bu.1), bu.2) / pa)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    split_ifs with h0
    · ring
    · rw [mul_sub]
      congr 2; apply congrArg finEntropy; funext b; rw [← Finset.sum_div]
  have hcm : (∑ c : A, let pc := ∑ a : B, ∑ b : U, P ((c, a), b);
      if pc = 0 then 0 else pc * finMutualInfo (fun ab : B × U => P ((c, ab.1), ab.2) / pc)) =
      ∑ a : A, (let pa := ∑ b : B, ∑ u : U, P ((a, b), u);
        if pa = 0 then 0 else pa * (finEntropy (fun b => ∑ u : U, P ((a, b), u) / pa) -
          finCondEntropy (fun bu : B × U => P ((a, bu.1), bu.2) / pa))) := rfl
  rw [hcm, hcond_eq]
  ring

set_option maxHeartbeats 800000 in
/-- **Lemma 7 (Full `m`-fold Less-Noisy `BSC(α)`-to-`BEC(1 - (1 - 2α)²)` Tensorization):**
For any finite joint distribution `P_{U, X}` on `U × (Fin m → ZMod 2)` and `α ∈ (0, 1/2)`,
`s = (1 - 2α)²`:
`I(Y₁,…,Yₘ; U) ≤ I(Z₁,…,Zₘ; U)` where `Y ~ BSC(α)^⊗m(X)` and `Z ~ BEC(1 - s)^⊗m(X)`. -/
theorem lessNoisy_tensorization {U : Type*} [Fintype U] :
    ∀ (m : ℕ) (P : U × (Fin m → ZMod 2) → ℝ)
      (_hP_nn : ∀ ux, 0 ≤ P ux) (_hP_sum : ∑ ux, P ux = 1)
      {α : ℝ} (_hα0 : 0 < α) (_hα1 : α < 1 / 2),
      let s := (1 - 2 * α) ^ 2
      let PY : (Fin m → ZMod 2) × U → ℝ := fun yu =>
        ∑ x : Fin m → ZMod 2, P (yu.2, x) * bscProdKernel α x yu.1
      let PZ : (Fin m → Option (ZMod 2)) × U → ℝ := fun zu =>
        ∑ x : Fin m → ZMod 2, P (zu.2, x) * becProdKernel s x zu.1
      finMutualInfo PY ≤ finMutualInfo PZ := by
  intro m
  induction m with
  | zero =>
    intro P hP_nn hP_sum α _ _ s PY PZ
    have h0 : ∀ {A : Type} [Fintype A] (hcard : Fintype.card A = 1) (Q : A × U → ℝ),
        (∀ x, 0 ≤ Q x) → (∑ x, Q x = 1) → finMutualInfo Q = 0 := by
      intro A _ hcard Q hQ_nn hQ_sum
      obtain ⟨a0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card A)
      have huniv : (Finset.univ : Finset A) = {a0} := by
        ext a; simp [Fintype.card_le_one_iff.mp (le_of_eq hcard) a a0]
      unfold finMutualInfo finCondEntropy
      simp only [finEntropy, huniv, Finset.sum_singleton]
      have htot : ∑ u : U, Q (a0, u) = 1 := by
        have := hQ_sum
        rw [Fintype.sum_prod_type, huniv, Finset.sum_singleton] at this
        exact this
      rw [htot]
      have h1 : InfoTheory.negPLogP 1 = 0 := by simp [InfoTheory.negPLogP, InfoTheory.log2]
      have h2 : ∑ u : U, (if Q (a0, u) = 0 then 0 else Q (a0, u) * InfoTheory.negPLogP (Q (a0, u) / Q (a0, u))) = 0 := by
        refine Finset.sum_eq_zero fun u _ => ?_
        split_ifs with h
        · rfl
        · rw [div_self h, h1, mul_zero]
      rw [h1, h2, sub_self]
    have hY_nn : ∀ yu, 0 ≤ PY yu :=
      fun yu => Finset.sum_nonneg fun x _ => mul_nonneg (hP_nn (yu.2, x)) (by simp [bscProdKernel])
    have hZ_nn : ∀ zu, 0 ≤ PZ zu :=
      fun zu => Finset.sum_nonneg fun x _ => mul_nonneg (hP_nn (zu.2, x)) (by simp [becProdKernel])
    have hY_sum : ∑ yu, PY yu = 1 := by
      dsimp [PY]
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_unique, bscProdKernel, Finset.prod_empty, mul_one]
      have hP := hP_sum
      rw [Fintype.sum_prod_type] at hP
      simpa [Fintype.sum_unique] using hP
    have hZ_sum : ∑ zu, PZ zu = 1 := by
      dsimp [PZ]
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_unique, becProdKernel, Finset.prod_empty, mul_one]
      have hP := hP_sum
      rw [Fintype.sum_prod_type] at hP
      simpa [Fintype.sum_unique] using hP
    have hY0 := h0 (A := Fin 0 → ZMod 2) Fintype.card_unique PY hY_nn hY_sum
    have hZ0 := h0 (A := Fin 0 → Option (ZMod 2)) Fintype.card_unique PZ hZ_nn hZ_sum
    rw [hY0, hZ0]
  | succ m ih =>
    intro P hP_nn hP_sum α hα0 hα1 s PY PZ
    have hs0 : 0 ≤ s := sq_nonneg _
    have hs1 : s ≤ 1 := by dsimp [s]; nlinarith
    have hbsc_nn : ∀ a b, 0 ≤ bscKernel α a b := fun a b => by
      dsimp [bscKernel]; split_ifs <;> linarith
    have hbec_nn : ∀ a b, 0 ≤ becKernel s a b := fun a b => by
      cases b with
      | none => dsimp [becKernel]; linarith
      | some c => dsimp [becKernel]; split_ifs <;> linarith
    have hbsc_sum : ∀ a, ∑ b : ZMod 2, bscKernel α a b = 1 := fun a => by
      rw [sum_zmod2]
      have ha : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
      rcases ha with rfl | rfl <;>
        simp [bscKernel, show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide]
    have hbec_sum : ∀ a, ∑ b : Option (ZMod 2), becKernel s a b = 1 := fun a => by
      rw [Fintype.sum_option, sum_zmod2]
      have ha : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
      rcases ha with rfl | rfl <;>
        simp [becKernel, show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide]
    let eY : (Fin m → ZMod 2) × ZMod 2 ≃ (Fin (m + 1) → ZMod 2) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun y => (Fin.init y, y (Fin.last m))
        left_inv := fun ⟨y', ym⟩ => Prod.ext (funext fun j => by simp [Fin.init, Fin.snoc_castSucc]) (by simp [Fin.snoc_last])
        right_inv := Fin.snoc_init_self }
    let eZ : (Fin m → Option (ZMod 2)) × Option (ZMod 2) ≃ (Fin (m + 1) → Option (ZMod 2)) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun z => (Fin.init z, z (Fin.last m))
        left_inv := fun ⟨z', zm⟩ => Prod.ext (funext fun j => by simp [Fin.init, Fin.snoc_castSucc]) (by simp [Fin.snoc_last])
        right_inv := Fin.snoc_init_self }
    -- Joint distributions with split coordinates
    let PYs : ((Fin m → ZMod 2) × ZMod 2) × U → ℝ := fun p => PY (eY p.1, p.2)
    let PH : ((Fin m → ZMod 2) × Option (ZMod 2)) × U → ℝ := fun p =>
      ∑ x : Fin (m + 1) → ZMod 2, P (p.2, x) *
        bscProdKernel α (Fin.init x) p.1.1 * becKernel s (x (Fin.last m)) p.1.2
    let PH_swap : (Option (ZMod 2) × (Fin m → ZMod 2)) × U → ℝ := fun p =>
      PH ((p.1.2, p.1.1), p.2)
    let PZs : (Option (ZMod 2) × (Fin m → Option (ZMod 2))) × U → ℝ := fun p =>
      PZ (eZ (p.1.2, p.1.1), p.2)
    -- Helper: invariance of finMutualInfo under bijection on first coordinate
    have hmi_equiv : ∀ {A A' : Type} [Fintype A] [Fintype A'] (e : A ≃ A') (Q : A' × U → ℝ),
        finMutualInfo (fun au : A × U => Q (e au.1, au.2)) = finMutualInfo Q := by
      intro A A' _ _ e Q
      unfold finMutualInfo finEntropy finCondEntropy
      congr 1
      · exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      · refine Finset.sum_congr rfl fun u _ => ?_
        have hs : ∑ a : A, Q (e a, u) = ∑ a' : A', Q (a', u) := Fintype.sum_equiv e _ _ (fun _ => rfl)
        dsimp only
        rw [hs]
        split_ifs with h0
        · rfl
        · congr 1; exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    have hPY_eq : finMutualInfo PY = finMutualInfo PYs := (hmi_equiv eY PY).symm
    have hPH_eq : finMutualInfo PH = finMutualInfo PH_swap :=
      (hmi_equiv (Equiv.prodComm (Option (ZMod 2)) (Fin m → ZMod 2)) PH).symm
    have hPZ_eq : finMutualInfo PZ = finMutualInfo PZs :=
      (hmi_equiv ((Equiv.prodComm (Option (ZMod 2)) (Fin m → Option (ZMod 2))).trans eZ) PZ).symm
    have hPYs_nn : ∀ p, 0 ≤ PYs p := fun p =>
      Finset.sum_nonneg fun x _ => mul_nonneg (hP_nn _) (Finset.prod_nonneg fun j _ => hbsc_nn _ _)
    have hPH_nn : ∀ p, 0 ≤ PH p := fun p =>
      Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (hP_nn _) (Finset.prod_nonneg fun j _ => hbsc_nn _ _)) (hbec_nn _ _)
    have hPZs_nn : ∀ p, 0 ≤ PZs p := fun p =>
      Finset.sum_nonneg fun x _ => mul_nonneg (hP_nn _) (Finset.prod_nonneg fun j _ => hbec_nn _ _)
    -- Step 1: finMutualInfo PYs ≤ finMutualInfo PH
    have hstep1 : finMutualInfo PYs ≤ finMutualInfo PH := by
      rw [finMutualInfo_prod_chain PYs hPYs_nn, finMutualInfo_prod_chain PH hPH_nn]
      -- First terms (marginal on Y_{<m} and U) are equal!
      have hmarg_eq : (fun au : (Fin m → ZMod 2) × U => ∑ b : ZMod 2, PYs ((au.1, b), au.2)) =
          (fun au : (Fin m → ZMod 2) × U => ∑ b : Option (ZMod 2), PH ((au.1, b), au.2)) := by
        funext ⟨y', u⟩
        dsimp [PYs, PY, PH, eY]
        conv_lhs => rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        have h1 : ∀ b : ZMod 2, bscProdKernel α x (Fin.snoc y' b) =
            bscProdKernel α (Fin.init x) y' * bscKernel α (x (Fin.last m)) b := fun b => by
          unfold bscProdKernel
          rw [Fin.prod_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last, Fin.init]
        simp_rw [h1, ← mul_assoc, ← Finset.mul_sum, hbsc_sum, hbec_sum]
      rw [hmarg_eq]
      gcongr
      -- Compare conditional mutual informations term-by-term over y' : Fin m → ZMod 2
      unfold finCondMutualInfo
      refine Finset.sum_le_sum fun y' _ => ?_
      have hpy_eq : (∑ b : ZMod 2, ∑ u : U, PYs ((y', b), u)) =
          (∑ b : Option (ZMod 2), ∑ u : U, PH ((y', b), u)) := by
        conv_lhs => rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => congrFun hmarg_eq (y', u)
      dsimp only
      rw [hpy_eq]
      split_ifs with h0
      · exact le_rfl
      · set py' := ∑ b : Option (ZMod 2), ∑ u : U, PH ((y', b), u)
        have hpy'_pos : 0 < py' :=
          lt_of_le_of_ne (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun u _ => hPH_nn ((y', b), u)) (Ne.symm h0)
        apply mul_le_mul_of_nonneg_left _ hpy'_pos.le
        -- Apply single-letter less-noisy to P_cond(u, xm) = (∑ x', P(u, snoc x' xm) * bscProd(x', y')) / py'
        let Pcond : U × ZMod 2 → ℝ := fun uxm =>
          (∑ x' : Fin m → ZMod 2, P (uxm.1, Fin.snoc x' uxm.2) * bscProdKernel α x' y') / py'
        have hPcond_nn : ∀ uxm, 0 ≤ Pcond uxm := fun uxm =>
          div_nonneg (Finset.sum_nonneg fun x' _ => mul_nonneg (hP_nn _) (Finset.prod_nonneg fun j _ => hbsc_nn _ _)) hpy'_pos.le
        have hPcond_sum : ∑ uxm : U × ZMod 2, Pcond uxm = 1 := by
          dsimp [Pcond]
          rw [← Finset.sum_div, div_eq_one_iff_eq hpy'_pos.ne']
          rw [Fintype.sum_prod_type]
          dsimp [py', PH]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          conv_rhs => rw [Finset.sum_comm]
          conv_rhs => rw [← Fintype.sum_equiv eY _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun xm _ => ?_
          refine Finset.sum_congr rfl fun x' _ => ?_
          dsimp [eY]
          simp_rw [Fin.init_snoc, Fin.snoc_last, ← Finset.mul_sum, hbec_sum, mul_one]
        have h1 := lessNoisy_single_letter Pcond hPcond_nn hPcond_sum hα0 hα1
        convert h1 using 2
        · funext ⟨ym, u⟩
          dsimp [PYs, PY, Pcond, eY]
          rw [← Fintype.sum_equiv eY _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_div]
          refine Finset.sum_congr rfl fun xm _ => ?_
          rw [Finset.sum_div, Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x' _ => ?_
          have hker : bscProdKernel α (Fin.snoc x' xm) (Fin.snoc y' ym) =
              bscProdKernel α x' y' * bscKernel α xm ym := by
            unfold bscProdKernel; rw [Fin.prod_univ_castSucc]
            simp [Fin.snoc_castSucc, Fin.snoc_last]
          dsimp [eY]; rw [hker]; ring
        · funext ⟨zm, u⟩
          dsimp [PH, Pcond]
          rw [← Fintype.sum_equiv eY _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_div]
          refine Finset.sum_congr rfl fun xm _ => ?_
          rw [Finset.sum_div, Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x' _ => ?_
          dsimp [eY]; simp only [Fin.init_snoc, Fin.snoc_last]; ring
    -- Step 2: finMutualInfo PH_swap ≤ finMutualInfo PZs by chain rule + IH on m
    have hstep2 : finMutualInfo PH_swap ≤ finMutualInfo PZs := by
      have hPHs_nn : ∀ p, 0 ≤ PH_swap p := fun p => hPH_nn ((p.1.2, p.1.1), p.2)
      rw [finMutualInfo_prod_chain PH_swap hPHs_nn, finMutualInfo_prod_chain PZs hPZs_nn]
      have hmarg_eq : (fun au : Option (ZMod 2) × U => ∑ b : Fin m → ZMod 2, PH_swap ((au.1, b), au.2)) =
          (fun au : Option (ZMod 2) × U => ∑ b : Fin m → Option (ZMod 2), PZs ((au.1, b), au.2)) := by
        funext ⟨zm, u⟩
        dsimp [PH_swap, PH, PZs, PZ, eZ]
        conv_lhs => rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hsum_bsc : ∑ y' : Fin m → ZMod 2, bscProdKernel α (Fin.init x) y' = 1 := by
          unfold bscProdKernel
          rw [← Fintype.prod_sum]
          exact Finset.prod_eq_one fun j _ => hbsc_sum _
        have hsum_bec : ∑ z' : Fin m → Option (ZMod 2), becProdKernel s (Fin.init x) z' = 1 := by
          unfold becProdKernel
          rw [← Fintype.prod_sum]
          exact Finset.prod_eq_one fun j _ => hbec_sum _
        have h1 : ∀ z', becProdKernel s x (Fin.snoc z' zm) =
            becProdKernel s (Fin.init x) z' * becKernel s (x (Fin.last m)) zm := fun z' => by
          unfold becProdKernel; rw [Fin.prod_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last, Fin.init]
        simp_rw [h1]
        have hA : ∑ y' : Fin m → ZMod 2, P (u, x) * bscProdKernel α (Fin.init x) y' * becKernel s (x (Fin.last m)) zm =
            P (u, x) * becKernel s (x (Fin.last m)) zm * ∑ y' : Fin m → ZMod 2, bscProdKernel α (Fin.init x) y' := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        have hB : ∑ z' : Fin m → Option (ZMod 2), P (u, x) * (becProdKernel s (Fin.init x) z' * becKernel s (x (Fin.last m)) zm) =
            P (u, x) * becKernel s (x (Fin.last m)) zm * ∑ z' : Fin m → Option (ZMod 2), becProdKernel s (Fin.init x) z' := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hA, hB, hsum_bsc, hsum_bec]
      rw [hmarg_eq]
      gcongr
      unfold finCondMutualInfo
      refine Finset.sum_le_sum fun zm _ => ?_
      have hpz_eq : (∑ y' : Fin m → ZMod 2, ∑ u : U, PH_swap ((zm, y'), u)) =
          (∑ z' : Fin m → Option (ZMod 2), ∑ u : U, PZs ((zm, z'), u)) := by
        conv_lhs => rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => congrFun hmarg_eq (zm, u)
      dsimp only
      rw [hpz_eq]
      split_ifs with h0
      · exact le_rfl
      · set pzm := ∑ z' : Fin m → Option (ZMod 2), ∑ u : U, PZs ((zm, z'), u)
        have hpzm_pos : 0 < pzm :=
          lt_of_le_of_ne (Finset.sum_nonneg fun z' _ => Finset.sum_nonneg fun u _ => hPZs_nn ((zm, z'), u)) (Ne.symm h0)
        apply mul_le_mul_of_nonneg_left _ hpzm_pos.le
        let Pcond : U × (Fin m → ZMod 2) → ℝ := fun ux' =>
          (∑ xm : ZMod 2, P (ux'.1, Fin.snoc ux'.2 xm) * becKernel s xm zm) / pzm
        have hPcond_nn : ∀ ux', 0 ≤ Pcond ux' := fun ux' =>
          div_nonneg (Finset.sum_nonneg fun xm _ => mul_nonneg (hP_nn _) (hbec_nn _ _)) hpzm_pos.le
        have hPcond_sum : ∑ ux' : U × (Fin m → ZMod 2), Pcond ux' = 1 := by
          dsimp [Pcond]
          rw [← Finset.sum_div, div_eq_one_iff_eq hpzm_pos.ne']
          rw [Fintype.sum_prod_type]
          dsimp [pzm, PZs, PZ, eZ]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          conv_rhs => rw [Finset.sum_comm]
          conv_rhs => rw [← Fintype.sum_equiv eY _ _ (fun _ => rfl), Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x' _ => ?_
          refine Finset.sum_congr rfl fun xm _ => ?_
          have hsum_bec : ∑ z' : Fin m → Option (ZMod 2), becProdKernel s x' z' = 1 := by
            unfold becProdKernel
            rw [← Fintype.prod_sum]
            exact Finset.prod_eq_one fun j _ => hbec_sum _
          have h1 : ∀ z', becProdKernel s (Fin.snoc x' xm) (Fin.snoc z' zm) =
              becProdKernel s x' z' * becKernel s xm zm := fun z' => by
            unfold becProdKernel; rw [Fin.prod_univ_castSucc]
            simp [Fin.snoc_castSucc, Fin.snoc_last]
          dsimp [eY]
          simp_rw [h1]
          have hB : ∑ z' : Fin m → Option (ZMod 2), P (u, Fin.snoc x' xm) * (becProdKernel s x' z' * becKernel s xm zm) =
              P (u, Fin.snoc x' xm) * becKernel s xm zm * ∑ z' : Fin m → Option (ZMod 2), becProdKernel s x' z' := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          rw [hB, hsum_bec, mul_one]
        have hih' := ih Pcond hPcond_nn hPcond_sum hα0 hα1
        convert hih' using 2
        · funext ⟨y', u⟩
          dsimp [PH_swap, PH, Pcond]
          rw [← Fintype.sum_equiv eY _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_div]
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Finset.sum_div, Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun xm _ => ?_
          dsimp [eY]; simp only [Fin.init_snoc, Fin.snoc_last]; ring
        · funext ⟨z', u⟩
          dsimp [PZs, PZ, Pcond, eZ]
          rw [← Fintype.sum_equiv eY _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_div]
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Finset.sum_div, Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun xm _ => ?_
          have hker : becProdKernel s (Fin.snoc x' xm) (Fin.snoc z' zm) =
              becProdKernel s x' z' * becKernel s xm zm := by
            unfold becProdKernel; rw [Fin.prod_univ_castSucc]
            simp [Fin.snoc_castSucc, Fin.snoc_last]
          dsimp [eY]; rw [hker]; ring
    linarith [hPY_eq, hPH_eq, hPZ_eq, hstep1, hstep2]

/-! ### 4. Extension of Lemma 7 to Arbitrary Discrete (Countable) `U` -/

/-- Conditional entropy `H(A | U)` for a finite alphabet `A` and an arbitrary discrete type `U`,
given by the convergent series `∑'_{u : U} p_u H(A | U = u)`. -/
noncomputable def cntCondEntropy {A U : Type*} [Fintype A] (Q : A × U → ℝ) : ℝ :=
  ∑' u : U,
    let pu := ∑ a : A, Q (a, u)
    if pu = 0 then 0 else pu * finEntropy (fun a => Q (a, u) / pu)

/-- Mutual information `I(A; U) = H(A) - H(A | U)` for a finite alphabet `A` and an arbitrary
discrete type `U`. -/
noncomputable def cntMutualInfo {A U : Type*} [Fintype A] (Q : A × U → ℝ) : ℝ :=
  finEntropy (fun a => ∑' u : U, Q (a, u)) - cntCondEntropy Q

/-- Elementary upper bound `0 ≤ negPLogP t ≤ 2` for `t ∈ [0, 1]`. -/
private lemma negPLogP_le_two {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    InfoTheory.negPLogP t ≤ 2 := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · simp [InfoTheory.negPLogP]
  · unfold InfoTheory.negPLogP InfoTheory.log2
    rw [if_neg (not_le.mpr htpos)]
    have hlog_inv : Real.log (t⁻¹) ≤ t⁻¹ - 1 := by
      have := Real.log_le_sub_one_of_pos (inv_pos.mpr htpos)
      linarith
    have hmul : -(t * Real.log t) ≤ 1 - t := by
      have h1 : t * Real.log (t⁻¹) ≤ t * (t⁻¹ - 1) := mul_le_mul_of_nonneg_left hlog_inv htpos.le
      rw [Real.log_inv, mul_neg, mul_sub, mul_inv_cancel₀ htpos.ne', mul_one] at h1
      linarith
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
      rw [Real.log_inv] at h
      linarith
    have hdiv : -(t * Real.log t) / Real.log 2 ≤ (1 - t) / (1 / 2) := by
      calc -(t * Real.log t) / Real.log 2
          ≤ (1 - t) / Real.log 2 := div_le_div_of_nonneg_right hmul log_two_pos.le
        _ ≤ (1 - t) / (1 / 2) := div_le_div_of_nonneg_left (by linarith) (by norm_num) hlog2_ge
    have hrew : -t * (Real.log t / Real.log 2) = -(t * Real.log t) / Real.log 2 := by ring
    rw [hrew]
    linarith

private lemma finEntropy_nonneg_of_prob {A : Type*} [Fintype A] {q : A → ℝ}
    (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1) : 0 ≤ finEntropy q := by
  unfold finEntropy
  refine Finset.sum_nonneg fun a _ => ?_
  rcases eq_or_lt_of_le (hq0 a) with h0 | hpos
  · rw [← h0]; simp [InfoTheory.negPLogP]
  · unfold InfoTheory.negPLogP InfoTheory.log2
    rw [if_neg (not_le.mpr hpos)]
    have hlog : Real.log (q a) ≤ 0 := Real.log_nonpos hpos.le (hq1 a)
    have hdiv : Real.log (q a) / Real.log 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog log_two_pos.le
    nlinarith

private lemma finEntropy_le_two_card {A : Type*} [Fintype A] {q : A → ℝ}
    (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1) : finEntropy q ≤ 2 * (Fintype.card A : ℝ) := by
  unfold finEntropy
  calc ∑ a : A, InfoTheory.negPLogP (q a)
      ≤ ∑ _a : A, (2 : ℝ) := Finset.sum_le_sum fun a _ => negPLogP_le_two (hq0 a) (hq1 a)
    _ = 2 * (Fintype.card A : ℝ) := by simp [mul_comm]

set_option maxHeartbeats 800000 in
/-- **Lemma 7 (Full `m`-fold Less-Noisy `BSC(α)`-to-`BEC(1 - (1 - 2α)²)` Tensorization for
Arbitrary Discrete / Countable `U`):**
For any discrete type `U` (in particular any countably infinite `U`), any joint probability mass
function `P : U × (Fin m → ZMod 2) → ℝ` with `P ≥ 0` and `HasSum P 1`, and any `α ∈ (0, 1/2)`
with `s = (1 - 2α)²`:
`I(Y₁,…,Yₘ; U) ≤ I(Z₁,…,Zₘ; U)` where `Y ~ BSC(α)^⊗m(X)` and `Z ~ BEC(1 - s)^⊗m(X)`. -/
theorem lessNoisy_tensorization_countable {U : Type*}
    (m : ℕ) (P : U × (Fin m → ZMod 2) → ℝ)
    (hP_nn : ∀ ux, 0 ≤ P ux) (hP_sum : HasSum P 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    let s := (1 - 2 * α) ^ 2
    let PY : (Fin m → ZMod 2) × U → ℝ := fun yu =>
      ∑ x : Fin m → ZMod 2, P (yu.2, x) * bscProdKernel α x yu.1
    let PZ : (Fin m → Option (ZMod 2)) × U → ℝ := fun zu =>
      ∑ x : Fin m → ZMod 2, P (zu.2, x) * becProdKernel s x zu.1
    cntMutualInfo PY ≤ cntMutualInfo PZ := by
  intro s PY PZ
  have hs0 : 0 ≤ s := sq_nonneg _
  have hs1 : s ≤ 1 := by dsimp [s]; nlinarith
  have hbsc_nn : ∀ a b, 0 ≤ bscKernel α a b := fun a b => by
    dsimp [bscKernel]; split_ifs <;> linarith
  have hbec_nn : ∀ a b, 0 ≤ becKernel s a b := fun a b => by
    cases b with
    | none => dsimp [becKernel]; linarith
    | some c => dsimp [becKernel]; split_ifs <;> linarith
  have hbsc_sum : ∀ a, ∑ b : ZMod 2, bscKernel α a b = 1 := fun a => by
    rw [sum_zmod2]
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
    rcases ha with rfl | rfl <;>
      simp [bscKernel, show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide]
  have hbec_sum : ∀ a, ∑ b : Option (ZMod 2), becKernel s a b = 1 := fun a => by
    rw [Fintype.sum_option, sum_zmod2]
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
    rcases ha with rfl | rfl <;>
      simp [becKernel, show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide]
  have hbscProd_sum : ∀ x : Fin m → ZMod 2, ∑ y : Fin m → ZMod 2, bscProdKernel α x y = 1 := fun x => by
    unfold bscProdKernel; rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun j _ => hbsc_sum _
  have hbecProd_sum : ∀ x : Fin m → ZMod 2, ∑ z : Fin m → Option (ZMod 2), becProdKernel s x z = 1 := fun x => by
    unfold becProdKernel; rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun j _ => hbec_sum _
  have hbscProd_nn : ∀ x y : Fin m → ZMod 2, 0 ≤ bscProdKernel α x y := fun x y =>
    Finset.prod_nonneg fun j _ => hbsc_nn _ _
  have hbecProd_nn : ∀ (x : Fin m → ZMod 2) (z : Fin m → Option (ZMod 2)), 0 ≤ becProdKernel s x z := fun x z =>
    Finset.prod_nonneg fun j _ => hbec_nn _ _
  -- Summability of P(·, x) for each x and of pU(u) = ∑ x, P(u, x)
  have hP_summable : Summable P := hP_sum.summable
  have hPx_summable : ∀ x : Fin m → ZMod 2, Summable (fun u : U => P (u, x)) := fun x =>
    hP_summable.comp_injective (fun _ _ h => (Prod.mk.inj h).1)
  let pU : U → ℝ := fun u => ∑ x : Fin m → ZMod 2, P (u, x)
  have hpU_nn : ∀ u, 0 ≤ pU u := fun u => Finset.sum_nonneg fun x _ => hP_nn (u, x)
  have hsum_P_eq : ∑ x : Fin m → ZMod 2, ∑' u : U, P (u, x) = 1 := by
    rw [← hP_sum.tsum_eq, Summable.tsum_prod' hP_summable (fun _ => Summable.of_finite)]
    simp_rw [tsum_fintype]
    exact ((hasSum_sum fun x _ => (hPx_summable x).hasSum).tsum_eq).symm
  have hpU_hasSum : HasSum pU 1 := by
    have h1 : HasSum (fun u : U => ∑ x : Fin m → ZMod 2, P (u, x)) (∑ x : Fin m → ZMod 2, ∑' u : U, P (u, x)) :=
      hasSum_sum fun x _ => (hPx_summable x).hasSum
    rwa [hsum_P_eq] at h1
  -- Marginals of PY and PZ over A equal pU(u)
  have hPY_u : ∀ u : U, ∑ y : Fin m → ZMod 2, PY (y, u) = pU u := fun u => by
    dsimp [PY, pU]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, hbscProd_sum x, mul_one]
  have hPZ_u : ∀ u : U, ∑ z : Fin m → Option (ZMod 2), PZ (z, u) = pU u := fun u => by
    dsimp [PZ, pU]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, hbecProd_sum x, mul_one]
  -- Define term functions for cntCondEntropy PY and cntCondEntropy PZ
  let termY : U → ℝ := fun u =>
    let pu := ∑ y : Fin m → ZMod 2, PY (y, u)
    if pu = 0 then 0 else pu * finEntropy (fun y => PY (y, u) / pu)
  let termZ : U → ℝ := fun u =>
    let pu := ∑ z : Fin m → Option (ZMod 2), PZ (z, u)
    if pu = 0 then 0 else pu * finEntropy (fun z => PZ (z, u) / pu)
  have hPY_nn : ∀ y u, 0 ≤ PY (y, u) := fun y u =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hP_nn (u, x)) (hbscProd_nn x y)
  have hPZ_nn : ∀ z u, 0 ≤ PZ (z, u) := fun z u =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hP_nn (u, x)) (hbecProd_nn x z)
  have htermY_bounds : ∀ u, 0 ≤ termY u ∧ termY u ≤ (2 * (Fintype.card (Fin m → ZMod 2) : ℝ)) * pU u := by
    intro u; dsimp [termY]; rw [hPY_u u]; split_ifs with h0
    · exact ⟨le_rfl, by rw [h0, mul_zero]⟩
    · have hpos : 0 < pU u := lt_of_le_of_ne (hpU_nn u) (Ne.symm h0)
      have hq0 : ∀ y, 0 ≤ PY (y, u) / pU u := fun y => div_nonneg (hPY_nn y u) hpos.le
      have hq1 : ∀ y, PY (y, u) / pU u ≤ 1 := fun y => (div_le_one hpos).mpr (by
        rw [← hPY_u u]; exact Finset.single_le_sum (fun y' _ => hPY_nn y' u) (Finset.mem_univ y))
      exact ⟨mul_nonneg hpos.le (finEntropy_nonneg_of_prob hq0 hq1), by
        calc pU u * finEntropy (fun y => PY (y, u) / pU u)
            ≤ pU u * (2 * (Fintype.card (Fin m → ZMod 2) : ℝ)) :=
              mul_le_mul_of_nonneg_left (finEntropy_le_two_card hq0 hq1) hpos.le
          _ = (2 * (Fintype.card (Fin m → ZMod 2) : ℝ)) * pU u := mul_comm _ _⟩
  have htermZ_bounds : ∀ u, 0 ≤ termZ u ∧ termZ u ≤ (2 * (Fintype.card (Fin m → Option (ZMod 2)) : ℝ)) * pU u := by
    intro u; dsimp [termZ]; rw [hPZ_u u]; split_ifs with h0
    · exact ⟨le_rfl, by rw [h0, mul_zero]⟩
    · have hpos : 0 < pU u := lt_of_le_of_ne (hpU_nn u) (Ne.symm h0)
      have hq0 : ∀ z, 0 ≤ PZ (z, u) / pU u := fun z => div_nonneg (hPZ_nn z u) hpos.le
      have hq1 : ∀ z, PZ (z, u) / pU u ≤ 1 := fun z => (div_le_one hpos).mpr (by
        rw [← hPZ_u u]; exact Finset.single_le_sum (fun z' _ => hPZ_nn z' u) (Finset.mem_univ z))
      exact ⟨mul_nonneg hpos.le (finEntropy_nonneg_of_prob hq0 hq1), by
        calc pU u * finEntropy (fun z => PZ (z, u) / pU u)
            ≤ pU u * (2 * (Fintype.card (Fin m → Option (ZMod 2)) : ℝ)) :=
              mul_le_mul_of_nonneg_left (finEntropy_le_two_card hq0 hq1) hpos.le
          _ = (2 * (Fintype.card (Fin m → Option (ZMod 2)) : ℝ)) * pU u := mul_comm _ _⟩
  have htermY_summable : Summable termY :=
    Summable.of_nonneg_of_le (fun u => (htermY_bounds u).1) (fun u => (htermY_bounds u).2)
      (hpU_hasSum.summable.mul_left _)
  have htermZ_summable : Summable termZ :=
    Summable.of_nonneg_of_le (fun u => (htermZ_bounds u).1) (fun u => (htermZ_bounds u).2)
      (hpU_hasSum.summable.mul_left _)
  -- For any finite S : Finset U, lump U \ S into `none` on `Option ↥S` and apply finite `lessNoisy_tensorization`
  let tailMass : Finset U → ℝ := fun S => 1 - ∑ u ∈ S, pU u
  have hfinite_bound : ∀ S : Finset U,
      finEntropy (fun y => ∑' u : U, PY (y, u)) - (∑ u ∈ S, termY u) -
        (2 * (Fintype.card (Fin m → ZMod 2) : ℝ)) * tailMass S ≤
      finEntropy (fun z => ∑' u : U, PZ (z, u)) - (∑ u ∈ S, termZ u) := by
    intro S
    -- Tail probability on U \ S for each x
    let tailX : (Fin m → ZMod 2) → ℝ := fun x => ∑' u : U, if u ∈ S then 0 else P (u, x)
    have htailX_eq : ∀ x, ∑ u ∈ S, P (u, x) + tailX x = ∑' u : U, P (u, x) := fun x => by
      dsimp [tailX]
      have h1 := (hPx_summable x).sum_add_tsum_compl (s := S)
      have h2 : ∑' u : U, (if u ∈ S then (0 : ℝ) else P (u, x)) =
          ∑' u : {u : U // u ∉ S}, P (u.1, x) := by
        rw [← tsum_subtype_eq_of_support_subset (s := {u : U | u ∉ S}) (fun u hu => by
          simp only [Function.mem_support, ne_eq] at hu; simp only [Set.mem_setOf_eq]
          intro hmem; exact hu (if_pos hmem))]
        refine tsum_congr fun ⟨u, hu⟩ => if_neg hu
      rw [h2]; exact h1
    have htailX_nn : ∀ x, 0 ≤ tailX x := fun x =>
      tsum_nonneg fun u => by split_ifs; exact le_rfl; exact hP_nn (u, x)
    let PS : Option ↥S × (Fin m → ZMod 2) → ℝ := fun ux =>
      match ux.1 with
      | some u => P (u.1, ux.2)
      | none => tailX ux.2
    have hPS_nn : ∀ ux, 0 ≤ PS ux := fun ⟨u, x⟩ => by
      cases u with
      | none => exact htailX_nn x
      | some u => exact hP_nn (u.1, x)
    have hPS_sum : ∑ ux : Option ↥S × (Fin m → ZMod 2), PS ux = 1 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hinner : ∀ x : Fin m → ZMod 2, ∑ u : Option ↥S, PS (u, x) = ∑' u : U, P (u, x) := fun x => by
        rw [Fintype.sum_option]; dsimp [PS]
        rw [add_comm, Finset.sum_attach S (fun u => P (u, x))]
        exact htailX_eq x
      simp_rw [hinner]
      exact hsum_P_eq
    have hless := lessNoisy_tensorization m PS hPS_nn hPS_sum hα0 hα1
    set PYS : (Fin m → ZMod 2) × Option ↥S → ℝ := fun yu =>
      ∑ x : Fin m → ZMod 2, PS (yu.2, x) * bscProdKernel α x yu.1
    set PZS : (Fin m → Option (ZMod 2)) × Option ↥S → ℝ := fun zu =>
      ∑ x : Fin m → ZMod 2, PS (zu.2, x) * becProdKernel s x zu.1
    -- Marginals of PYS and PZS match the exact marginals of PY and PZ
    have hmargY : (fun y => ∑ u : Option ↥S, PYS (y, u)) = (fun y => ∑' u : U, PY (y, u)) := by
      funext y; dsimp [PYS, PY]
      rw [Finset.sum_comm]
      have hinner : ∀ x : Fin m → ZMod 2, ∑ u : Option ↥S, PS (u, x) = ∑' u : U, P (u, x) := fun x => by
        rw [Fintype.sum_option]; dsimp [PS]
        rw [add_comm, Finset.sum_attach S (fun u => P (u, x))]
        exact htailX_eq x
      simp_rw [← Finset.sum_mul, hinner]
      rw [(hasSum_sum fun x _ => ((hPx_summable x).mul_right (bscProdKernel α x y)).hasSum).tsum_eq]
      refine Finset.sum_congr rfl fun x _ => (tsum_mul_right).symm
    have hmargZ : (fun z => ∑ u : Option ↥S, PZS (z, u)) = (fun z => ∑' u : U, PZ (z, u)) := by
      funext z; dsimp [PZS, PZ]
      rw [Finset.sum_comm]
      have hinner : ∀ x : Fin m → ZMod 2, ∑ u : Option ↥S, PS (u, x) = ∑' u : U, P (u, x) := fun x => by
        rw [Fintype.sum_option]; dsimp [PS]
        rw [add_comm, Finset.sum_attach S (fun u => P (u, x))]
        exact htailX_eq x
      simp_rw [← Finset.sum_mul, hinner]
      rw [(hasSum_sum fun x _ => ((hPx_summable x).mul_right (becProdKernel s x z)).hasSum).tsum_eq]
      refine Finset.sum_congr rfl fun x _ => (tsum_mul_right).symm
    -- Split finCondEntropy PYS and finCondEntropy PZS into `none` + `some u`
    have hsum_tailX : ∑ x : Fin m → ZMod 2, tailX x = tailMass S := by
      have h1 : ∑ x : Fin m → ZMod 2, (∑ u ∈ S, P (u, x) + tailX x) = 1 := by
        simp_rw [htailX_eq]
        exact hsum_P_eq
      rw [Finset.sum_add_distrib, Finset.sum_comm] at h1
      dsimp [tailMass, pU]; linarith
    have hPYS_none : ∑ y : Fin m → ZMod 2, PYS (y, none) = tailMass S := by
      dsimp [PYS, PS]; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hbscProd_sum, mul_one]; exact hsum_tailX
    have hPZS_none : ∑ z : Fin m → Option (ZMod 2), PZS (z, none) = tailMass S := by
      dsimp [PZS, PS]; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hbecProd_sum, mul_one]; exact hsum_tailX
    have hcondY_le : finCondEntropy PYS ≤
        (∑ u ∈ S, termY u) + (2 * (Fintype.card (Fin m → ZMod 2) : ℝ)) * tailMass S := by
      unfold finCondEntropy
      rw [Fintype.sum_option, add_comm]
      have hsome : ∑ u : ↥S, (let pu := ∑ y : Fin m → ZMod 2, PYS (y, some u);
          if pu = 0 then 0 else pu * finEntropy (fun y => PYS (y, some u) / pu)) = ∑ u ∈ S, termY u := by
        rw [Finset.sum_coe_sort S termY]
      rw [hsome]
      gcongr
      dsimp only; rw [hPYS_none]
      split_ifs with h0
      · rw [h0, mul_zero]
      · have hnn : 0 ≤ tailMass S := by
          rw [← hsum_tailX]; exact Finset.sum_nonneg fun x _ => htailX_nn x
        have hpos : 0 < tailMass S := lt_of_le_of_ne hnn (Ne.symm h0)
        have hq0 : ∀ y, 0 ≤ PYS (y, none) / tailMass S := fun y =>
          div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (htailX_nn x) (hbscProd_nn x y)) hpos.le
        have hq1 : ∀ y, PYS (y, none) / tailMass S ≤ 1 := fun y => (div_le_one hpos).mpr (by
          rw [← hPYS_none]
          exact Finset.single_le_sum (fun y' _ => Finset.sum_nonneg fun x _ =>
            mul_nonneg (htailX_nn x) (hbscProd_nn x y')) (Finset.mem_univ y))
        calc tailMass S * finEntropy (fun y => PYS (y, none) / tailMass S)
            ≤ tailMass S * (2 * (Fintype.card (Fin m → ZMod 2) : ℝ)) :=
              mul_le_mul_of_nonneg_left (finEntropy_le_two_card hq0 hq1) hpos.le
          _ = (2 * (Fintype.card (Fin m → ZMod 2) : ℝ)) * tailMass S := mul_comm _ _
    have hcondZ_ge : ∑ u ∈ S, termZ u ≤ finCondEntropy PZS := by
      unfold finCondEntropy
      rw [Fintype.sum_option, add_comm]
      have hsome : ∑ u : ↥S, (let pu := ∑ z : Fin m → Option (ZMod 2), PZS (z, some u);
          if pu = 0 then 0 else pu * finEntropy (fun z => PZS (z, some u) / pu)) = ∑ u ∈ S, termZ u := by
        rw [Finset.sum_coe_sort S termZ]
      rw [hsome]
      have hnone_nn : 0 ≤ (let pu := ∑ z : Fin m → Option (ZMod 2), PZS (z, none);
          if pu = 0 then 0 else pu * finEntropy (fun z => PZS (z, none) / pu)) := by
        dsimp only; rw [hPZS_none]
        split_ifs with h0
        · exact le_rfl
        · have hnn : 0 ≤ tailMass S := by
            rw [← hsum_tailX]; exact Finset.sum_nonneg fun x _ => htailX_nn x
          have hpos : 0 < tailMass S := lt_of_le_of_ne hnn (Ne.symm h0)
          have hq0 : ∀ z, 0 ≤ PZS (z, none) / tailMass S := fun z =>
            div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (htailX_nn x) (hbecProd_nn x z)) hpos.le
          have hq1 : ∀ z, PZS (z, none) / tailMass S ≤ 1 := fun z => (div_le_one hpos).mpr (by
            rw [← hPZS_none]
            exact Finset.single_le_sum (fun z' _ => Finset.sum_nonneg fun x _ =>
              mul_nonneg (htailX_nn x) (hbecProd_nn x z')) (Finset.mem_univ z))
          exact mul_nonneg hpos.le (finEntropy_nonneg_of_prob hq0 hq1)
      linarith
    dsimp only at hless
    change finMutualInfo PYS ≤ finMutualInfo PZS at hless
    unfold finMutualInfo at hless
    rw [hmargY, hmargZ] at hless
    linarith
  -- Take the limit as S → atTop in Finset U
  have hlimL : Filter.Tendsto (fun S : Finset U =>
      finEntropy (fun y => ∑' u : U, PY (y, u)) - (∑ u ∈ S, termY u) -
        (2 * (Fintype.card (Fin m → ZMod 2) : ℝ)) * tailMass S)
      Filter.atTop (nhds (cntMutualInfo PY)) := by
    have h1 : Filter.Tendsto (fun S : Finset U => ∑ u ∈ S, termY u) Filter.atTop (nhds (cntCondEntropy PY)) :=
      htermY_summable.hasSum
    have h2 : Filter.Tendsto tailMass Filter.atTop (nhds 0) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub hpU_hasSum
      simpa [tailMass] using this
    have h3 := ((tendsto_const_nhds (x := finEntropy (fun y => ∑' u : U, PY (y, u)))).sub h1).sub
      (h2.const_mul (2 * (Fintype.card (Fin m → ZMod 2) : ℝ)))
    simpa [cntMutualInfo] using h3
  have hlimR : Filter.Tendsto (fun S : Finset U =>
      finEntropy (fun z => ∑' u : U, PZ (z, u)) - (∑ u ∈ S, termZ u))
      Filter.atTop (nhds (cntMutualInfo PZ)) := by
    have h1 : Filter.Tendsto (fun S : Finset U => ∑ u ∈ S, termZ u) Filter.atTop (nhds (cntCondEntropy PZ)) :=
      htermZ_summable.hasSum
    exact tendsto_const_nhds.sub h1
  exact le_of_tendsto_of_tendsto hlimL hlimR (Filter.Eventually.of_forall hfinite_bound)

end InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport

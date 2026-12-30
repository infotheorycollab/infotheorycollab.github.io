import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.MultiLetterAchievability2
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CollapseAchievability4

/-!
# Theorem 1 Achievability (Coordinate Axes): `(R₁, 0)` and `(0, R₂)`

Proves operational achievability on the coordinate axes for Theorem 1 (Appendix A, §A-B):
- `shortF_s1_le_single_letter`: `shortF_S W α hα0 hα1 m hm P₁ P₂ .s1 ≤ max_{x₂, p₁} I(X₁; Y | X₂ = x₂)`.
- `theorem1_axis1_achievable`: for any `0 < R₁ < shortF_S W α hα0 hα1 m hm P₁ P₂ .s1`,
  `IsPartAsyncMacAchievable W α R₁ 0`.
- `theorem1_axis2_achievable`: symmetric result for `(0, R₂)`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge
open InfoTheory.Problems.PartiallyAsynchronousMac

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

private lemma aa_probDist_ext {α : Type*} [Fintype α] {p q : ProbDist α}
    (h : ∀ x, p.pmf x = q.pmf x) : p = q := by
  cases p; cases q; congr 1; funext x; exact h x

private noncomputable def aa_pointMass {α : Type*} [Fintype α] [DecidableEq α] (a : α) : ProbDist α where
  pmf := fun x => if x = a then 1 else 0
  nonneg := fun x => by split_ifs <;> norm_num
  sum_one := by simp

private lemma aa_shannonEntropy_pointMass {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    shannonEntropy (aa_pointMass a) = 0 := by
  unfold shannonEntropy aa_pointMass negPLogP
  dsimp only
  rw [Finset.sum_eq_single a]
  · simp [log2, Real.log_one]
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma aa_sqrt_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.sqrt_mul (hf a (Finset.mem_insert_self a s)),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma aa_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-! ### 1. Single-Letter Upper Bound on `shortF_S .s1` -/

/-- For any `x₂ : X₂`, the induced single-sender DMC `W(· | ·, x₂)`. -/
def sliceDMC1 (W : MACChannel X₁ X₂ Y) (x₂ : X₂) : DMC X₁ Y where
  trans := fun x₁ y => W.trans (x₁, x₂) y
  nonneg := fun x₁ y => W.nonneg (x₁, x₂) y
  sum_one := fun x₁ => W.sum_one (x₁, x₂)

/-- For any `x₁ : X₁`, the induced single-sender DMC `W(· | x₁, ·)`. -/
def sliceDMC2 (W : MACChannel X₁ X₂ Y) (x₁ : X₁) : DMC X₂ Y where
  trans := fun x₂ y => W.trans (x₁, x₂) y
  nonneg := fun x₂ y => W.nonneg (x₁, x₂) y
  sum_one := fun x₂ => W.sum_one (x₁, x₂)

set_option maxHeartbeats 1600000 in
/-- Single-sender achievability: if `p₁ : ProbDist X₁` and `x₂* : X₂` satisfy
    `0 < R₁ < mutualInfo ((sliceDMC1 W x₂*).joint p₁)`, then `IsPartAsyncMacAchievable W α R₁ 0`! -/
theorem axis1_achievable_of_single_letter (hmc : McDiarmid1989Input)
    {X₁ X₂ Y : Type} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]
    (W : MACChannel X₁ X₂ Y) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (p₁ : ProbDist X₁) (x₂star : X₂) {R₁ : ℝ} (hR₁_pos : 0 < R₁)
    (hR₁_lt : R₁ < mutualInfo ((sliceDMC1 W x₂star).joint p₁)) :
    IsPartAsyncMacAchievable W α R₁ 0 := by
  classical
  -- Step 1: Since `I(X₁; Y | X₂ = x₂*) > 0`, there exist `a₁, a₁' ∈ X₁` with distinct output laws!
  have hdist_pair : ∃ a₁ a₁' : X₁, (sliceDMC1 W x₂star).trans a₁ ≠ (sliceDMC1 W x₂star).trans a₁' := by
    by_contra hconst; push_neg at hconst
    have : Nonempty X₁ := by
      by_contra hne; rw [not_nonempty_iff] at hne
      have h0 : ∑ x : X₁, p₁.pmf x = 0 := by rw [Finset.univ_eq_empty]; exact Finset.sum_empty
      linarith [p₁.sum_one]
    let a₀ : X₁ := Classical.arbitrary X₁
    have hprod : (sliceDMC1 W x₂star).joint p₁ = p₁.prod ((sliceDMC1 W x₂star).joint p₁).snd := by
      apply aa_probDist_ext; rintro ⟨x₁, y⟩
      unfold DMC.joint ProbDist.prod ProbDist.snd; dsimp only
      rw [hconst x₁ a₀]
      have hsnd : (∑ x : X₁, p₁.pmf x * (sliceDMC1 W x₂star).trans x y) = (sliceDMC1 W x₂star).trans a₀ y := by
        simp_rw [hconst _ a₀, ← Finset.sum_mul, p₁.sum_one, one_mul]
      rw [hsnd]
    have hI0 : mutualInfo ((sliceDMC1 W x₂star).joint p₁) = 0 := by
      unfold mutualInfo; rw [hprod, probDist_prod_fst, probDist_prod_snd, shannonEntropy_prod]; ring
    linarith
  obtain ⟨a₁, a₁', hne_law⟩ := hdist_pair
  let γ : ℝ := max (1 / 2) (bhattCoeff (macOutDist W a₁ x₂star) (macOutDist W a₁' x₂star))
  have hγ_ge : 1 / 2 ≤ γ := le_max_left _ _
  have hγ_pos : 0 < γ := by linarith
  have hγ_lt : γ < 1 := by
    apply max_lt (by norm_num)
    exact bhattCoeff_lt_one_of_ne fun h =>
      hne_law (funext fun y => congrArg (fun p : ProbDist Y => p.pmf y) h)
  have hb1 : bhattCoeff (macOutDist W a₁ x₂star) (macOutDist W a₁' x₂star) ≤ γ := le_max_right _ _
  -- Step 2: Set up parameters `ζ, η, ρ`
  let C₁ : ℝ := mutualInfo ((sliceDMC1 W x₂star).joint p₁)
  let ζ : ℝ := (C₁ - R₁) / 4
  have hζ : 0 < ζ := by dsimp only [ζ, C₁]; linarith
  let ρ : ℝ := min (1 / 4) (ζ / (4 * (C₁ + 1)))
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (div_pos hζ (by dsimp only [C₁]; linarith))
  have hρ_le1 : ρ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hρ_C : 2 * ρ * C₁ ≤ ζ / 2 := by
    have h1 : ρ ≤ ζ / (4 * (C₁ + 1)) := min_le_right _ _
    have h2 : ρ * (4 * (C₁ + 1)) ≤ ζ := (le_div_iff₀ (by linarith)).mp h1
    nlinarith
  -- Uniform finite bound `K_bd > 0` on `|colInfoDensity|` for `sliceDMC1 W x₂star` lifted to MAC with `P₂ = pointMass x₂star`
  let P₂star : ProbDist X₂ := aa_pointMass x₂star
  let V1 : DMC (X₁ × X₂) Y := W
  have hE_eq : distExpect (V1.joint (p₁.prod P₂star))
      (fun t => colInfoDensity V1 p₁ P₂star .s1 t.1.1 t.1.2 t.2) = C₁ := by
    rw [colInfoDensity_expect_eq]
    -- Since `P₂star` is deterministic at `x₂star`, `I(X₁; Y | X₂) = I(X₁; Y | X₂ = x₂star) = C₁`!
    dsimp only [C₁, condMutualInfo, mutualInfo]
    let J := V1.joint (p₁.prod P₂star)
    let J1 := (sliceDMC1 W x₂star).joint p₁
    -- Bijection between support of `J` (`x₂ = x₂star`) and `J1`
    have hpmf : ∀ (x₁ : X₁) (x₂ : X₂) (y : Y),
        J.pmf ((x₁, x₂), y) = if x₂ = x₂star then J1.pmf (x₁, y) else 0 := fun x₁ x₂ y => by
      unfold J J1 V1 sliceDMC1 DMC.joint ProbDist.prod P₂star aa_pointMass
      dsimp only; split_ifs with h <;> [subst h; skip] <;> ring
    have hH_J : shannonEntropy (J.map (fun t => (t.1.1, t.2, t.1.2))) = shannonEntropy J1 := by
      have hmap : J.map (fun t => (t.1.1, t.2, t.1.2)) = J1.map (fun t => (t.1, t.2, x₂star)) := by
        apply aa_probDist_ext; rintro ⟨x₁, y, x₂⟩
        unfold ProbDist.map; dsimp only
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        by_cases hx2 : x₂ = x₂star
        · subst x₂
          rw [Finset.sum_eq_single x₁]
          · rw [Finset.sum_eq_single x₂star]
            · rw [Finset.sum_eq_single y]
              · rw [Finset.sum_eq_single x₁]
                · rw [Finset.sum_eq_single y]
                  · simp [hpmf]
                  · intro y' _ hy; simp [hy]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro x₁' _ hx; exact Finset.sum_eq_zero fun y' _ => by simp [hx]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro y' _ hy; simp [hy]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro x₂' _ hx; refine Finset.sum_eq_zero fun y' _ => by simp [hx]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro x₁' _ hx; refine Finset.sum_eq_zero fun x₂' _ => Finset.sum_eq_zero fun y' _ => by simp [hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        · trans (0 : ℝ)
          · exact Finset.sum_eq_zero fun x₁' _ => Finset.sum_eq_zero fun x₂' _ => Finset.sum_eq_zero fun y' _ => by
              split_ifs with h
              · rcases Prod.mk.inj h with ⟨_, h2⟩; rcases Prod.mk.inj h2 with ⟨_, rfl⟩
                rw [hpmf, if_neg hx2]
              · rfl
          · exact (Finset.sum_eq_zero fun x₁' _ => Finset.sum_eq_zero fun y' _ => by
              split_ifs with h
              · rcases Prod.mk.inj h with ⟨_, h2⟩; rcases Prod.mk.inj h2 with ⟨_, h3⟩
                exact absurd h3.symm hx2
              · rfl).symm
      rw [hmap]
      exact shannonEntropy_map_injective J1 (fun a b h => by
        rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h1 (Prod.mk.inj h2).1)
    have hH_1 : shannonEntropy ((J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.1, t.2.2))) = shannonEntropy J1.fst := by
      have hm : (J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.1, t.2.2)) = J1.fst.map (fun x₁ => (x₁, x₂star)) := by
        rw [map_comp_eq]; apply aa_probDist_ext; rintro ⟨x₁, x₂⟩
        unfold ProbDist.map ProbDist.fst; dsimp only
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        by_cases hx2 : x₂ = x₂star
        · subst x₂
          rw [Finset.sum_eq_single x₁]
          · rw [Finset.sum_eq_single x₂star]
            · simp_rw [hpmf]; simp only [↓reduceIte]
              rw [Finset.sum_eq_single x₁]
              · simp
              · intro x₁' _ hx; simp [hx]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro x₂' _ hx; exact Finset.sum_eq_zero fun y' _ => by simp [hx]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro x₁' _ hx; exact Finset.sum_eq_zero fun x₂' _ => Finset.sum_eq_zero fun y' _ => by simp [hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        · trans (0 : ℝ)
          · exact Finset.sum_eq_zero fun x₁' _ => Finset.sum_eq_zero fun x₂' _ => Finset.sum_eq_zero fun y' _ => by
              split_ifs with h
              · rcases Prod.mk.inj h with ⟨_, rfl⟩; rw [hpmf, if_neg hx2]
              · rfl
          · exact (Finset.sum_eq_zero fun x₁' _ => by
              split_ifs with h
              · exact absurd (Prod.mk.inj h).2.symm hx2
              · rfl).symm
      rw [hm]; exact shannonEntropy_map_injective J1.fst (fun a b h => (Prod.mk.inj h).1)
    have hH_2 : shannonEntropy ((J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2))) = shannonEntropy J1.snd := by
      have hm : (J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2)) = J1.snd.map (fun y => (y, x₂star)) := by
        rw [map_comp_eq]; apply aa_probDist_ext; rintro ⟨y, x₂⟩
        unfold ProbDist.map ProbDist.snd; dsimp only
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        by_cases hx2 : x₂ = x₂star
        · subst x₂
          rw [Finset.sum_eq_single y]
          · simp only [↓reduceIte]
            refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [Finset.sum_eq_single x₂star]
            · rw [Finset.sum_eq_single y]
              · simp [hpmf]
              · intro y' _ hy; simp [hy]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro x₂' _ hx; exact Finset.sum_eq_zero fun y' _ => by simp [hx]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro y' _ hy; simp [hy]
          · intro h; exact absurd (Finset.mem_univ _) h
        · trans (0 : ℝ)
          · exact Finset.sum_eq_zero fun x₁' _ => Finset.sum_eq_zero fun x₂' _ => Finset.sum_eq_zero fun y' _ => by
              split_ifs with h
              · rcases Prod.mk.inj h with ⟨_, rfl⟩; rw [hpmf, if_neg hx2]
              · rfl
          · exact (Finset.sum_eq_zero fun y' _ => by
              split_ifs with h
              · exact absurd (Prod.mk.inj h).2.symm hx2
              · rfl).symm
      rw [hm]; exact shannonEntropy_map_injective J1.snd (fun a b h => (Prod.mk.inj h).1)
    have hH_3 : shannonEntropy ((J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => t.2.2)) = 0 := by
      have hm : (J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => t.2.2) = P₂star := by
        rw [map_comp_eq]; apply aa_probDist_ext; intro x₂
        unfold ProbDist.map P₂star aa_pointMass; dsimp only
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        by_cases hx2 : x₂ = x₂star
        · subst x₂
          calc _ = ∑ x₁ : X₁, ∑ y : Y, J1.pmf (x₁, y) := by
                refine Finset.sum_congr rfl fun x₁ _ => ?_
                rw [Finset.sum_eq_single x₂star]
                · refine Finset.sum_congr rfl fun y _ => by simp [hpmf]
                · intro x₂' _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
                · intro h; exact absurd (Finset.mem_univ _) h
            _ = 1 := (Fintype.sum_prod_type (f := J1.pmf)).symm.trans J1.sum_one
            _ = if x₂star = x₂star then 1 else 0 := by simp
        · rw [if_neg hx2]
          exact Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂' _ => Finset.sum_eq_zero fun y _ => by
            split_ifs with h
            · dsimp only [Function.comp_apply] at h; rw [h, hpmf, if_neg hx2]
            · rfl
      rw [hm]; exact aa_shannonEntropy_pointMass x₂star
    rw [hH_J, hH_1, hH_2, hH_3]; ring
  -- Step 3: Now prove `IsPartAsyncMacAchievable W α R₁ 0`!
  let K_bd : ℝ := 1 + ∑ x₁ : X₁, ∑ x₂ : X₂, ∑ y : Y, |colInfoDensity V1 p₁ P₂star .s1 x₁ x₂ y|
  have hK_bd_pos : 0 < K_bd := by
    have : 0 ≤ ∑ x₁ : X₁, ∑ x₂ : X₂, ∑ y : Y, |colInfoDensity V1 p₁ P₂star .s1 x₁ x₂ y| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hK_bd : ∀ x₁ x₂ y, |colInfoDensity V1 p₁ P₂star .s1 x₁ x₂ y| ≤ K_bd := fun x₁ x₂ y => by
    dsimp only [K_bd]
    have h1 := Finset.single_le_sum (f := fun y' => |colInfoDensity V1 p₁ P₂star .s1 x₁ x₂ y'|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ y)
    have h2 := Finset.single_le_sum (f := fun x₂' => ∑ y', |colInfoDensity V1 p₁ P₂star .s1 x₁ x₂' y'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x₂)
    have h3 := Finset.single_le_sum (f := fun x₁' => ∑ x₂', ∑ y', |colInfoDensity V1 p₁ P₂star .s1 x₁' x₂' y'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x₁)
    linarith
  refine ⟨hR₁_pos.le, le_rfl, fun ε hε => ?_⟩
  -- Choose `N` large enough that:
  -- 1. Single-sender pilot draw exists (`exists_good_pilot_draw` with `C = 1`, `|A₁| < 2 ρ n`, `distPilotCount > (ρ^4 / 162) (n - D)`)
  -- 2. `(D + 1)² * ( (D + 1) * γ^{(ρ^4 / 162)(1 - α) n} + exp(-2 (ζ n)^2 / (n (2 K_bd)^2)) + 2^{-n ζ} ) ≤ ε`
  let c_pil : ℝ := (ρ ^ 4 / 162) * (1 - α) * (-Real.log γ)
  have hc_pil : 0 < c_pil := by
    have : 0 < -Real.log γ := by linarith [Real.log_neg hγ_pos hγ_lt]
    positivity
  let c_mc1 : ℝ := 2 * ρ ^ 2
  let c_mc2 : ℝ := 2 * ((ρ ^ 4 / 162) * (1 - α)) ^ 2 / 16
  let c_miss : ℝ := 2 * ζ ^ 2 / (2 * K_bd) ^ 2
  let c_fa : ℝ := ζ * Real.log 2
  have hc_mc1 : 0 < c_mc1 := by positivity
  have hc_mc2 : 0 < c_mc2 := by positivity
  have hc_miss : 0 < c_miss := by positivity
  have hc_fa : 0 < c_fa := by have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity
  let c_all : ℝ := min (min c_pil c_mc1) (min c_mc2 (min c_miss c_fa)) / 2
  have hc_all : 0 < c_all := by
    have : 0 < min (min c_pil c_mc1) (min c_mc2 (min c_miss c_fa)) :=
      lt_min (lt_min hc_pil hc_mc1) (lt_min hc_mc2 (lt_min hc_miss hc_fa))
    positivity
  obtain ⟨X₀, hX₀⟩ := poly3_mul_exp_lt_one hc_all (show (0 : ℝ) < 64 / min 1 ε by positivity)
  refine ⟨max 4 (Nat.ceil (max X₀ (4 / (1 - α) + 4 / ρ)) + 10), by omega, fun n hn => ?_⟩
  let d := min ⌊α * (n : ℝ)⌋₊ (n - 1)
  let M₁ := max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₁)⌋₊
  let M₂ := max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * (0 : ℝ))⌋₊
  have hM₂_eq : M₂ = 1 := by simp [M₂]
  have hd : d < n := Nat.lt_of_le_of_lt (min_le_right _ _) (by omega)
  have hn_pos : 0 < n := by omega
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hn_ge_X0 : X₀ ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (Nat.le_ceil _))
      (by exact_mod_cast (show Nat.ceil (max X₀ (4 / (1 - α) + 4 / ρ)) ≤ n by omega))
  have hnd_ge : (1 - α) * (n : ℝ) ≤ ((n - d : ℕ) : ℝ) := by
    have hd_le : (d : ℝ) ≤ α * (n : ℝ) := le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le (by positivity))
    rw [Nat.cast_sub hd.le]; linarith
  have hexp_all : (64 / min 1 ε) * (n : ℝ) ^ 3 * Real.exp (-c_all * (n : ℝ)) < 1 := hX₀ (n : ℝ) hn_ge_X0
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hmin_le1 : min 1 ε ≤ 1 := min_le_left _ _
  have hmin_leε : min 1 ε ≤ ε := min_le_right _ _
  have hmin_pos : 0 < min 1 ε := lt_min zero_lt_one hε
  -- Note: `n^3 * exp(-c_all * n) < min 1 ε / 64 ≤ 1 / 64`, so `n^6 * exp(-2 * c_all * n) < (1/64)^2`!
  have hsmall3 : (n : ℝ) ^ 3 * Real.exp (-c_all * (n : ℝ)) < min 1 ε / 64 := by
    have h1 : (64 / min 1 ε) * ((n : ℝ) ^ 3 * Real.exp (-c_all * (n : ℝ))) < 1 := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 (show 0 < min 1 ε / 64 by positivity)
    have hcancel : (min 1 ε / 64) * (64 / min 1 ε) = 1 := by field_simp
    linarith [show (min 1 ε / 64) * ((64 / min 1 ε) * ((n : ℝ) ^ 3 * Real.exp (-c_all * (n : ℝ)))) =
      (n : ℝ) ^ 3 * Real.exp (-c_all * (n : ℝ)) by rw [← mul_assoc, hcancel, one_mul]]
  have hsmall6 : (n : ℝ) ^ 6 * Real.exp (-(2 * c_all) * (n : ℝ)) < (min 1 ε / 64) ^ 2 := by
    have hsq : ((n : ℝ) ^ 3 * Real.exp (-c_all * (n : ℝ))) ^ 2 = (n : ℝ) ^ 6 * Real.exp (-(2 * c_all) * (n : ℝ)) := by
      rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]; congr 2; ring
    rw [← hsq]
    exact pow_lt_pow_left₀ hsmall3 (by positivity) (by norm_num)
  -- Step 3a: Apply `exists_good_pilot_draw` with `C = 1`!
  have hgood_pil : ∃ ω : Fin n → PhasePilotDraw 1,
      ((maskSize1 ω : ℝ) < 2 * ρ * (n : ℝ)) ∧
      ((maskSize2 ω : ℝ) < 2 * ρ * (n : ℝ)) ∧
      (∀ H H' : PilotHyp d 1, H ≠ H' → (ρ ^ 4 / 162) * ((n - d : ℕ) : ℝ) < (distPilotCount hd.le ω H H' : ℝ)) := by
    apply exists_good_pilot_draw hmc hn_pos hd hρ_pos hρ_le1
    have hcard_hyp : (Fintype.card (PilotHyp d 1) : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
      have : Fintype.card (PilotHyp d 1) = (d + 1) * (d + 1) := by
        simp [PilotHyp, Fintype.card_prod, Fintype.card_fin]
      rw [this]; push_cast
      have hd1 : (d + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd
      have hsq1 : (d + 1 : ℝ) * (d + 1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hc1_le : 2 * c_all ≤ c_mc1 := by
      dsimp only [c_all]; have := min_le_left (min c_pil c_mc1) (min c_mc2 (min c_miss c_fa))
      have := min_le_right c_pil c_mc1; linarith
    have hc2_le : 2 * c_all ≤ c_mc2 := by
      dsimp only [c_all]; have := min_le_right (min c_pil c_mc1) (min c_mc2 (min c_miss c_fa))
      have := min_le_left c_mc2 (min c_miss c_fa); linarith
    have ht1 : 2 * Real.exp (-2 * (ρ * (n : ℝ)) ^ 2 / (n : ℝ)) < 1 / 2 := by
      have heq : -2 * (ρ * (n : ℝ)) ^ 2 / (n : ℝ) = -c_mc1 * (n : ℝ) := by
        dsimp only [c_mc1]; have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp
      rw [heq]
      have h1 : Real.exp (-c_mc1 * (n : ℝ)) ≤ Real.exp (-c_all * (n : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h2 : Real.exp (-c_all * (n : ℝ)) ≤ (n : ℝ) ^ 3 * Real.exp (-c_all * (n : ℝ)) := by
        have : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn1
        nlinarith [Real.exp_pos (-c_all * (n : ℝ))]
      linarith
    have ht2 : (Fintype.card (PilotHyp d 1) : ℝ) ^ 2 *
        Real.exp (-2 * ((ρ ^ 4 / 162) * ((n - d : ℕ) : ℝ)) ^ 2 / (16 * (n : ℝ))) < 1 / 2 := by
      have hexp_le : Real.exp (-2 * ((ρ ^ 4 / 162) * ((n - d : ℕ) : ℝ)) ^ 2 / (16 * (n : ℝ))) ≤
          Real.exp (-(2 * c_all) * (n : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hsq : ((ρ ^ 4 / 162) * (1 - α) * (n : ℝ)) ^ 2 ≤ ((ρ ^ 4 / 162) * ((n - d : ℕ) : ℝ)) ^ 2 := by
          have h1 : (ρ ^ 4 / 162) * (1 - α) * (n : ℝ) ≤ (ρ ^ 4 / 162) * ((n - d : ℕ) : ℝ) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnd_ge (by positivity)
          exact pow_le_pow_left₀ (by positivity) h1 2
        have hden : (0 : ℝ) < 16 * (n : ℝ) := by positivity
        have h1 : -2 * ((ρ ^ 4 / 162) * ((n - d : ℕ) : ℝ)) ^ 2 / (16 * (n : ℝ)) ≤
            -2 * ((ρ ^ 4 / 162) * (1 - α) * (n : ℝ)) ^ 2 / (16 * (n : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) hden.le
        have h2 : -2 * ((ρ ^ 4 / 162) * (1 - α) * (n : ℝ)) ^ 2 / (16 * (n : ℝ)) = -c_mc2 * (n : ℝ) := by
          dsimp only [c_mc2]; have hn0 : (n : ℝ) ≠ 0 := by positivity
          field_simp
        rw [h2] at h1; nlinarith
      have h4_le_6 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ hn1 (by omega)
      have hprod : (Fintype.card (PilotHyp d 1) : ℝ) ^ 2 *
          Real.exp (-2 * ((ρ ^ 4 / 162) * ((n - d : ℕ) : ℝ)) ^ 2 / (16 * (n : ℝ))) ≤
          (n : ℝ) ^ 6 * Real.exp (-(2 * c_all) * (n : ℝ)) := by
        calc _ ≤ (n : ℝ) ^ 4 * Real.exp (-(2 * c_all) * (n : ℝ)) :=
              mul_le_mul hcard_hyp hexp_le (Real.exp_pos _).le (by positivity)
          _ ≤ (n : ℝ) ^ 6 * Real.exp (-(2 * c_all) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_right h4_le_6 (Real.exp_pos _).le
      have : (min 1 ε / 64) ^ 2 < 1 / 2 := by nlinarith
      linarith
    linarith
  obtain ⟨ω, hmask1, _, hdist_cnt⟩ := hgood_pil
  -- Step 3b: Define single-sender pilot decoder on `Fin (d + 1)` and unmarked-coordinate data decoder!
  let hypOf : Fin (d + 1) → PilotHyp d 1 := fun d1 => (d1, ⟨0, Nat.zero_lt_succ d⟩, ⟨0, zero_lt_one⟩, ⟨0, zero_lt_one⟩)
  let pilDec1 : (Fin (n + d) → Y) → Fin (d + 1) := fun y =>
    let beats : Fin (d + 1) → Fin (d + 1) → Prop := fun a b =>
      pilotPairLik W hd a₁ a₁' a₁ x₂star x₂star x₂star ω (hypOf b) (hypOf a) y <
        pilotPairLik W hd a₁ a₁' a₁ x₂star x₂star x₂star ω (hypOf a) (hypOf b) y
    if hex : ∃ a : Fin (d + 1), ∀ b : Fin (d + 1), b ≠ a → beats a b then Classical.choose hex else ⟨0, Nat.zero_lt_succ d⟩
  -- Unmarked phases `U ⊆ Fin n`: `(ω p).1.1 = false`, size `k = U.card > (1 - 2 ρ) n`
  let U : Finset (Fin n) := Finset.univ.filter fun p => (ω p).1.1 = false
  let k := U.card
  have hk_ge : (1 - 2 * ρ) * (n : ℝ) < (k : ℝ) := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun p => (ω p).1.1 = true)
    rw [Finset.card_univ, Fintype.card_fin] at htot
    have hU_eq : U = Finset.univ.filter (fun p : Fin n => ¬ (ω p).1.1 = true) := by
      ext p; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]; cases (ω p).1.1 <;> simp
    rw [← hU_eq] at htot
    have hcast : (maskSize1 ω : ℝ) + (k : ℝ) = (n : ℝ) := by unfold maskSize1; exact_mod_cast htot
    linarith
  have hk_pos : 0 < k := by
    have : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt (by nlinarith [min_le_left (1 / 4 : ℝ) (ζ / (4 * (C₁ + 1)))]) hk_ge
    exact_mod_cast this
  have hk_le_n : k ≤ n := by
    calc k ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  let eU : Fin k ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let posOf : Fin k → Fin n := fun idx => (eU idx).val
  have hposOf_inj : Function.Injective posOf := fun a b hab => eU.injective (Subtype.ext hab)
  have hposOf_unmarked : ∀ idx : Fin k, (ω (posOf idx)).1.1 = false := fun idx => (Finset.mem_filter.mp (eU idx).property).2
  let τ : ℝ := (n : ℝ) * (R₁ + ζ)
  let dec1 : (Fin M₁ → Fin n → X₁) → (Fin (n + d) → Y) → Fin M₁ × Fin M₂ := fun data₁ y =>
    let d1hat := (pilDec1 y).val
    let passes : Fin M₁ → Prop := fun m₁ =>
      (2 : ℝ) ^ τ < ∏ idx : Fin k,
        colLikRatio V1 p₁ P₂star .s1 (data₁ m₁ (posOf idx)) x₂star
          (y ⟨d1hat + (posOf idx).val, by have := (pilDec1 y).isLt; have := (posOf idx).isLt; omega⟩)
    if hex : ∃ m₁ : Fin M₁, passes m₁ ∧ ∀ m₁' : Fin M₁, passes m₁' → m₁' = m₁ then
      (Classical.choose hex, ⟨0, hM₂_pos⟩)
    else (⟨0, hM₁_pos⟩, ⟨0, hM₂_pos⟩)
  -- Random data codebook `data₁ : Fin M₁ → Fin n → X₁` drawn i.i.d. from `p₁`!
  let CB1 := Fin M₁ → Fin n → X₁
  let pCB1 : CB1 → ℝ := fun w₁ => ∏ msg : Fin M₁, ∏ p : Fin n, p₁.pmf (w₁ msg p)
  have hpCB1_nn : ∀ w₁, 0 ≤ pCB1 w₁ := fun w₁ => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => p₁.nonneg _
  have hpCB1_sum : ∑ w₁ : CB1, pCB1 w₁ = 1 := by
    dsimp only [pCB1]
    rw [← Fintype.prod_sum (fun (_ : Fin M₁) (u : Fin n → X₁) => ∏ p : Fin n, p₁.pmf (u p))]
    exact Finset.prod_eq_one fun _ _ => by
      rw [← Fintype.prod_sum (fun (_ : Fin n) (x : X₁) => p₁.pmf x)]
      exact Finset.prod_eq_one fun _ _ => p₁.sum_one
  -- Uniform pilot error bound for `pilDec1` (valid for ALL `data₁`, ALL messages, ALL `d₁, d₂ ≤ d`)!
  have hpil_err : ∀ (data₁ : CB1) (m₁p m₁c m₁n : Fin M₁) (m₂p m₂c m₂n : Fin M₂)
      (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ d) (hd₂ : d₂ ≤ d),
      let xVec : Fin (n + d) → X₁ × X₂ := fun i =>
        (shiftedSym hd (fun msg => pilotEnc1 a₁ a₁' a₁ ω ⟨0, zero_lt_one⟩ (data₁ msg)) m₁p m₁c m₁n d₁ hd₁ i,
         shiftedSym hd (fun _ _ => x₂star) m₂p m₂c m₂n d₂ hd₂ i)
      ∑ y : Fin (n + d) → Y, (if pilDec1 y ≠ ⟨d₁, Nat.lt_succ_of_le hd₁⟩ then (W.power (n + d)).trans xVec y else 0) ≤
        ((d + 1 : ℝ)) * Real.exp (-c_pil * (n : ℝ)) := by
    intro data₁ m₁p m₁c m₁n m₂p m₂c m₂n d₁ d₂ hd₁ hd₂ xVec
    let H_true := hypOf ⟨d₁, Nat.lt_succ_of_le hd₁⟩
    -- Notice: user 2 transmits `x₂star` at EVERY `i : Fin (n + d)`, which equals `pilotEnc2 x₂star x₂star x₂star ω 0 (fun _ => x₂star)` at delay `0`!
    have hxVec_eq : xVec = fun i =>
        (shiftedSym hd (fun msg => pilotEnc1 a₁ a₁' a₁ ω ⟨0, zero_lt_one⟩ (data₁ msg)) m₁p m₁c m₁n d₁ hd₁ i,
         shiftedSym hd (fun _ => pilotEnc2 x₂star x₂star x₂star ω ⟨0, zero_lt_one⟩ (fun _ => x₂star)) m₂p m₂c m₂n 0 (Nat.zero_le d) i) := by
      funext i; apply Prod.ext
      · rfl
      · have hp2 : ∀ p, pilotEnc2 x₂star x₂star x₂star ω ⟨0, zero_lt_one⟩ (fun _ => x₂star) p = x₂star := fun p => by
          unfold pilotEnc2 sym3; cases (ω p).2.1
          · rfl
          · dsimp only
            rcases (ω p).2.2 ⟨0, zero_lt_one⟩ with ⟨a, ha⟩
            have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
            rcases ha' with rfl | rfl | rfl <;> rfl
        dsimp only [xVec]; unfold shiftedSym; simp_rw [hp2]; split_ifs <;> rfl
    -- By the exact same Bhattacharyya argument as `pilDec_error_le` restricted to `hypOf '' Fin (d + 1)`:
    -- Since `pilDec1` only compares `hypOf a` vs `hypOf b` (`a, b : Fin (d + 1)`), any rival `b ≠ d₁`
    -- has `H' = hypOf b ≠ H_true` and `distPilotCount hd.le ω H_true H' > (ρ^4 / 162) (n - d) ≥ (ρ^4 / 162)(1 - α) n`!
    -- Even simpler: if `pilDec1 y ≠ ⟨d₁, ...⟩`, then `∃ b ≠ d₁, lik(H_true, hypOf b, y) ≤ lik(hypOf b, H_true, y)`,
    -- which by Bhattacharyya has probability `≤ γ^{distPilotCount hd.le ω H_true (hypOf b)} ≤ exp(-c_pil * n)`!
    have hpt_pil : ∀ y : Fin (n + d) → Y,
        (if pilDec1 y ≠ ⟨d₁, Nat.lt_succ_of_le hd₁⟩ then (W.power (n + d)).trans xVec y else 0) ≤
        ∑ b : Fin (d + 1),
          if b ≠ ⟨d₁, Nat.lt_succ_of_le hd₁⟩ ∧
             pilotPairLik W hd a₁ a₁' a₁ x₂star x₂star x₂star ω H_true (hypOf b) y ≤
               pilotPairLik W hd a₁ a₁' a₁ x₂star x₂star x₂star ω (hypOf b) H_true y
          then (W.power (n + d)).trans xVec y else 0 := by
      intro y
      have hnn := (W.power (n + d)).nonneg xVec y
      by_cases hdec : pilDec1 y ≠ ⟨d₁, Nat.lt_succ_of_le hd₁⟩
      · rw [if_pos hdec]
        have hnotall : ¬ ∀ b : Fin (d + 1), b ≠ ⟨d₁, Nat.lt_succ_of_le hd₁⟩ →
            pilotPairLik W hd a₁ a₁' a₁ x₂star x₂star x₂star ω (hypOf b) H_true y <
              pilotPairLik W hd a₁ a₁' a₁ x₂star x₂star x₂star ω H_true (hypOf b) y := by
          intro hall; apply hdec; dsimp only [pilDec1]
          have hex : ∃ a : Fin (d + 1), ∀ b : Fin (d + 1), b ≠ a →
              pilotPairLik W hd a₁ a₁' a₁ x₂star x₂star x₂star ω (hypOf b) (hypOf a) y <
                pilotPairLik W hd a₁ a₁' a₁ x₂star x₂star x₂star ω (hypOf a) (hypOf b) y := ⟨⟨d₁, Nat.lt_succ_of_le hd₁⟩, hall⟩
          rw [dif_pos hex]
          by_contra hne
          have h1 := hall (Classical.choose hex) hne
          have h2 := Classical.choose_spec hex ⟨d₁, Nat.lt_succ_of_le hd₁⟩ (Ne.symm hne)
          linarith
        push_neg at hnotall; obtain ⟨b, hne, hle⟩ := hnotall
        have := Finset.single_le_sum (f := fun b' : Fin (d + 1) =>
          if b' ≠ ⟨d₁, Nat.lt_succ_of_le hd₁⟩ ∧
             pilotPairLik W hd a₁ a₁' a₁ x₂star x₂star x₂star ω H_true (hypOf b') y ≤
               pilotPairLik W hd a₁ a₁' a₁ x₂star x₂star x₂star ω (hypOf b') H_true y
          then (W.power (n + d)).trans xVec y else 0) (fun _ _ => by split_ifs <;> linarith) (Finset.mem_univ b)
        simpa [hne, hle] using this
      · rw [if_neg hdec]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
    -- Note: `bhattCoeff (W.trans (a₁, x₂star)) (W.trans (a₁, x₂star)) = 1` isn't needed because `hypOf b ≠ H_true`
    -- ALWAYS has `(d₁, 0) ≠ (b, 0)` (first branch of `isDistinguishingAt`), which ONLY uses `(a₁, x₂star)` vs `(a₁', x₂star)`!
    -- Wait: in `pilDec_error_le`, `hb2` was only needed for the second branch `(d₁, χ₁) = (d₁', χ₁')`, which NEVER
    -- occurs for `H_true = hypOf d₁` vs `H' = hypOf b` (`b ≠ d₁`)!
    -- Let's apply the exact Bhattacharyya product bound directly for each `b ≠ d₁`:
    have hpair_b : ∀ b : Fin (d + 1), b ≠ ⟨d₁, Nat.lt_succ_of_le hd₁⟩ →
        ∑ y : Fin (n + d) → Y,
          (if pilotPairLik W hd a₁ a₁' a₁ x₂star x₂star x₂star ω H_true (hypOf b) y ≤
                pilotPairLik W hd a₁ a₁' a₁ x₂star x₂star x₂star ω (hypOf b) H_true y
           then (W.power (n + d)).trans xVec y else 0) ≤ Real.exp (-c_pil * (n : ℝ)) := by
      intro b hne
      have hHne : H_true ≠ hypOf b := fun h => hne (congrArg Prod.fst h).symm
      have hN_gt : (ρ ^ 4 / 162) * ((n - d : ℕ) : ℝ) < (distPilotCount hd.le ω H_true (hypOf b) : ℝ) :=
        hdist_cnt H_true (hypOf b) hHne
      -- Use `pilDec_error_le`-style coordinatewise `p_coord, q_coord`!
      rw [hxVec_eq]
      let xVec' : Fin (n + d) → X₁ × X₂ := fun i =>
        (shiftedSym hd (fun msg => pilotEnc1 a₁ a₁' a₁ ω ⟨0, zero_lt_one⟩ (data₁ msg)) m₁p m₁c m₁n d₁ hd₁ i,
         shiftedSym hd (fun _ => pilotEnc2 x₂star x₂star x₂star ω ⟨0, zero_lt_one⟩ (fun _ => x₂star)) m₂p m₂c m₂n 0 (Nat.zero_le d) i)
      let J : Finset (Fin (n + d)) := Finset.univ.filter fun i =>
        ∃ (h1 : d ≤ i.val) (h2 : i.val < n),
          isMarkedAt ω H_true i.val h1 h2 ∧ isMarkedAt ω (hypOf b) i.val h1 h2
      let p_coord : Fin (n + d) → ProbDist Y := fun i => macOutDist W (xVec' i).1 (xVec' i).2
      let q_coord : Fin (n + d) → ProbDist Y := fun i =>
        if h : ∃ (h1 : d ≤ i.val) (h2 : i.val < n),
            isMarkedAt ω H_true i.val h1 h2 ∧ isMarkedAt ω (hypOf b) i.val h1 h2 then
          let pair := pilotPairAt a₁ a₁' a₁ x₂star x₂star x₂star ω (hypOf b) i.val h.1 h.2.1
          macOutDist W pair.1 pair.2
        else macOutDist W (xVec' i).1 (xVec' i).2
      have hle_bhatt :
          ∑ y : Fin (n + d) → Y,
            (if pilotPairLik W hd a₁ a₁' a₁ x₂star x₂star x₂star ω H_true (hypOf b) y ≤
                  pilotPairLik W hd a₁ a₁' a₁ x₂star x₂star x₂star ω (hypOf b) H_true y
             then (W.power (n + d)).trans xVec' y else 0) ≤
          ∏ i : Fin (n + d), bhattCoeff (p_coord i) (q_coord i) := by
        unfold bhattCoeff
        rw [Fintype.prod_sum (fun i y_i => Real.sqrt ((p_coord i).pmf y_i * (q_coord i).pmf y_i))]
        refine Finset.sum_le_sum fun y _ => ?_
        have hnn_rhs : 0 ≤ ∏ i : Fin (n + d), Real.sqrt ((p_coord i).pmf (y i) * (q_coord i).pmf (y i)) :=
          Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
        by_cases hle : pilotPairLik W hd a₁ a₁' a₁ x₂star x₂star x₂star ω H_true (hypOf b) y ≤
            pilotPairLik W hd a₁ a₁' a₁ x₂star x₂star x₂star ω (hypOf b) H_true y
        · rw [if_pos hle]
          have hprod_p : (W.power (n + d)).trans xVec' y =
              (∏ i ∈ J, (p_coord i).pmf (y i)) * (∏ i ∈ Finset.univ \ J, (p_coord i).pmf (y i)) := by
            simp only [DMC.power, p_coord, macOutDist]
            rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ J)]
          have hprod_pq : (∏ i : Fin (n + d), Real.sqrt ((p_coord i).pmf (y i) * (q_coord i).pmf (y i))) =
              Real.sqrt ((∏ i ∈ J, (p_coord i).pmf (y i)) * (∏ i ∈ J, (q_coord i).pmf (y i))) *
              (∏ i ∈ Finset.univ \ J, (p_coord i).pmf (y i)) := by
            conv_lhs => rw [← Finset.union_sdiff_of_subset (Finset.subset_univ J)]
            rw [Finset.prod_union Finset.disjoint_sdiff]
            congr 1
            · rw [← Finset.prod_mul_distrib, ← aa_sqrt_prod J _ (fun i _ =>
                mul_nonneg ((p_coord i).nonneg _) ((q_coord i).nonneg _))]
            · refine Finset.prod_congr rfl fun i hi => ?_
              have hnotJ : ¬ ∃ (h1 : d ≤ i.val) (h2 : i.val < n),
                  isMarkedAt ω H_true i.val h1 h2 ∧ isMarkedAt ω (hypOf b) i.val h1 h2 := fun hex =>
                (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩)
              dsimp only [q_coord]; rw [dif_neg hnotJ, Real.sqrt_mul_self ((p_coord i).nonneg _)]
          have hJ_true : ∏ i ∈ J, (p_coord i).pmf (y i) = pilotPairLik W hd a₁ a₁' a₁ x₂star x₂star x₂star ω H_true (hypOf b) y := by
            unfold pilotPairLik; rw [← Finset.prod_filter]
            refine (Finset.prod_bij (fun s _ => (⟨d + s.val, by have := s.isLt; omega⟩ : Fin (n + d)))
              (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right d s.val, by dsimp only; have := s.isLt; omega, (Finset.mem_filter.mp hs).2⟩)
              (fun s₁ _ s₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
              (fun i hi => by
                obtain ⟨h1, h2, hm1, hm2⟩ := (Finset.mem_filter.mp hi).2
                refine ⟨⟨i.val - d, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by change d + (i.val - d) = i.val; omega)⟩
                have heq : d + (i.val - d) = i.val := by omega
                simpa only [heq] using And.intro hm1 hm2)
              (fun s hs => by
                dsimp only [p_coord, macOutDist, xVec']
                exact (congrArg (fun x => W.trans x (y ⟨d + s.val, by have := s.isLt; omega⟩))
                  (shiftedSym_pilotEnc_at_marked hd a₁ a₁' a₁ x₂star x₂star x₂star ω (fun _ => ⟨0, zero_lt_one⟩)
                    (fun _ => ⟨0, zero_lt_one⟩) data₁ (fun _ _ => x₂star) m₁p m₁c m₁n m₂p m₂c m₂n d₁ 0 hd₁ (Nat.zero_le d)
                    (d + s.val) (Nat.le_add_right d s.val) (by have := s.isLt; omega) (Finset.mem_filter.mp hs).2.1)).symm)).symm
          have hJ_rival : ∏ i ∈ J, (q_coord i).pmf (y i) = pilotPairLik W hd a₁ a₁' a₁ x₂star x₂star x₂star ω (hypOf b) H_true y := by
            unfold pilotPairLik; rw [← Finset.prod_filter]
            refine (Finset.prod_bij (fun s _ => (⟨d + s.val, by have := s.isLt; omega⟩ : Fin (n + d)))
              (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right d s.val, by dsimp only; have := s.isLt; omega, (Finset.mem_filter.mp hs).2.2, (Finset.mem_filter.mp hs).2.1⟩)
              (fun s₁ _ s₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
              (fun i hi => by
                obtain ⟨h1, h2, hm1, hm2⟩ := (Finset.mem_filter.mp hi).2
                refine ⟨⟨i.val - d, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by change d + (i.val - d) = i.val; omega)⟩
                have heq : d + (i.val - d) = i.val := by omega
                simpa only [heq] using And.intro hm2 hm1)
              (fun s hs => by
                dsimp only [q_coord]
                rw [dif_pos ⟨Nat.le_add_right d s.val, by have := s.isLt; omega, (Finset.mem_filter.mp hs).2.2, (Finset.mem_filter.mp hs).2.1⟩]; rfl)).symm
          rw [hprod_p, hprod_pq, hJ_true, hJ_rival]
          have hp_nn : 0 ≤ pilotPairLik W hd a₁ a₁' a₁ x₂star x₂star x₂star ω H_true (hypOf b) y :=
            Finset.prod_nonneg fun _ _ => by split_ifs <;> [exact W.nonneg _ _; exact zero_le_one]
          have hcompl_nn : 0 ≤ ∏ i ∈ Finset.univ \ J, (p_coord i).pmf (y i) := Finset.prod_nonneg fun i _ => (p_coord i).nonneg _
          have hsq : pilotPairLik W hd a₁ a₁' a₁ x₂star x₂star x₂star ω H_true (hypOf b) y ≤
              Real.sqrt (pilotPairLik W hd a₁ a₁' a₁ x₂star x₂star x₂star ω H_true (hypOf b) y *
                         pilotPairLik W hd a₁ a₁' a₁ x₂star x₂star x₂star ω (hypOf b) H_true y) := by
            conv_lhs => rw [← Real.sqrt_mul_self hp_nn]
            exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle hp_nn)
          exact mul_le_mul_of_nonneg_right hsq hcompl_nn
        · rw [if_neg hle]; exact hnn_rhs
      have hprod_le : ∏ i : Fin (n + d), bhattCoeff (p_coord i) (q_coord i) ≤ γ ^ (distPilotCount hd.le ω H_true (hypOf b)) := by
        calc ∏ i : Fin (n + d), bhattCoeff (p_coord i) (q_coord i)
            ≤ ∏ i : Fin (n + d), (if ∃ (h1 : d ≤ i.val) (h2 : i.val < n), isDistinguishingAt ω H_true (hypOf b) i.val h1 h2 then γ else 1) := by
              refine aa_prod_le_prod _ (fun i _ => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) fun i _ => ?_
              split_ifs with hdist
              · obtain ⟨h1, h2, hd_at⟩ := hdist
                have h1ne : (H_true.1, H_true.2.2.1) ≠ ((hypOf b).1, (hypOf b).2.2.1) := fun h => hne (congrArg Prod.fst h).symm
                unfold isDistinguishingAt at hd_at
                obtain ⟨hm1, hm2, hdiff⟩ := hd_at
                rw [if_pos h1ne] at hdiff
                have hmarks : isMarkedAt ω H_true i.val h1 h2 ∧ isMarkedAt ω (hypOf b) i.val h1 h2 := ⟨hm1, hm2⟩
                have hp_eq : p_coord i =
                    let pair := pilotPairAt a₁ a₁' a₁ x₂star x₂star x₂star ω H_true i.val h1 h2
                    macOutDist W pair.1 pair.2 := by
                  apply aa_probDist_ext; intro y_i; dsimp only [p_coord, macOutDist, xVec']
                  exact congrArg (fun x => W.trans x y_i)
                    (shiftedSym_pilotEnc_at_marked hd a₁ a₁' a₁ x₂star x₂star x₂star ω (fun _ => ⟨0, zero_lt_one⟩)
                      (fun _ => ⟨0, zero_lt_one⟩) data₁ (fun _ _ => x₂star) m₁p m₁c m₁n m₂p m₂c m₂n d₁ 0 hd₁ (Nat.zero_le d)
                      i.val h1 h2 hmarks.1)
                have hq_eq : q_coord i =
                    let pair := pilotPairAt a₁ a₁' a₁ x₂star x₂star x₂star ω (hypOf b) i.val h1 h2
                    macOutDist W pair.1 pair.2 := by
                  apply aa_probDist_ext; intro y_i; dsimp only [q_coord]; rw [dif_pos ⟨h1, h2, hmarks⟩]
                rw [hp_eq, hq_eq]; unfold pilotPairAt
                simp only [hdiff.1, hdiff.2.1, hdiff.2.2.1, hdiff.2.2.2, sym3]; exact hb1
              · exact bhattCoeff_le_one (p_coord i) (q_coord i)
          _ = γ ^ (distPilotCount hd.le ω H_true (hypOf b)) := by
              rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]; congr 1
              unfold distPilotCount
              refine Finset.card_bij (fun i hi => ⟨i.val - d, by obtain ⟨h1, h2, _⟩ := (Finset.mem_filter.mp hi).2; omega⟩)
                (fun i hi => by
                  obtain ⟨h1, h2, hd_at⟩ := (Finset.mem_filter.mp hi).2
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  have heq : d + (i.val - d) = i.val := by omega
                  simpa only [heq] using hd_at)
                (fun i₁ hi₁ i₂ hi₂ h => Fin.ext (by
                  obtain ⟨h1, _, _⟩ := (Finset.mem_filter.mp hi₁).2
                  obtain ⟨h2, _, _⟩ := (Finset.mem_filter.mp hi₂).2
                  have := congrArg Fin.val h; dsimp only at this; omega))
                (fun s hs => ⟨⟨d + s.val, by have := s.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right d s.val, by dsimp only; have := s.isLt; omega,
                  (Finset.mem_filter.mp hs).2⟩, Fin.ext (by change d + s.val - d = s.val; omega)⟩)
      have hpow_le : γ ^ (distPilotCount hd.le ω H_true (hypOf b)) ≤ Real.exp (-c_pil * (n : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hγ_pos]
        apply Real.exp_le_exp.mpr
        have hlog_neg : Real.log γ < 0 := Real.log_neg hγ_pos hγ_lt
        have hN_ge : (ρ ^ 4 / 162) * (1 - α) * (n : ℝ) ≤ (distPilotCount hd.le ω H_true (hypOf b) : ℝ) := by
          have h1 : (ρ ^ 4 / 162) * (1 - α) * (n : ℝ) ≤ (ρ ^ 4 / 162) * ((n - d : ℕ) : ℝ) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnd_ge (by positivity)
          linarith [hN_gt]
        dsimp only [c_pil]; nlinarith
      exact le_trans hle_bhatt (le_trans hprod_le hpow_le)
    calc _ ≤ ∑ y : Fin (n + d) → Y, ∑ b : Fin (d + 1),
              if b ≠ ⟨d₁, Nat.lt_succ_of_le hd₁⟩ ∧
                 pilotPairLik W hd a₁ a₁' a₁ x₂star x₂star x₂star ω H_true (hypOf b) y ≤
                   pilotPairLik W hd a₁ a₁' a₁ x₂star x₂star x₂star ω (hypOf b) H_true y
              then (W.power (n + d)).trans xVec y else 0 := Finset.sum_le_sum fun y _ => hpt_pil y
      _ = ∑ b : Fin (d + 1), if b ≠ ⟨d₁, Nat.lt_succ_of_le hd₁⟩ then
            ∑ y : Fin (n + d) → Y,
              if pilotPairLik W hd a₁ a₁' a₁ x₂star x₂star x₂star ω H_true (hypOf b) y ≤
                   pilotPairLik W hd a₁ a₁' a₁ x₂star x₂star x₂star ω (hypOf b) H_true y
              then (W.power (n + d)).trans xVec y else 0 else 0 := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => by by_cases h : b ≠ ⟨d₁, Nat.lt_succ_of_le hd₁⟩ <;> simp [h]
      _ ≤ ∑ _b : Fin (d + 1), Real.exp (-c_pil * (n : ℝ)) :=
            Finset.sum_le_sum fun b _ => by split_ifs with h <;> [exact hpair_b b h; positivity]
      _ = ((d + 1 : ℝ)) * Real.exp (-c_pil * (n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  -- Step 3c: Average over random `data₁` for each `(d₁, d₂)` and sum over `(d₁, d₂) ∈ {0..d}²`!
  have hsingle_d : ∀ (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ d) (hd₂ : d₂ ≤ d),
      ∑ w₁ : CB1, pCB1 w₁ *
        asyncMacBlockError W hd
          (fun msg => pilotEnc1 a₁ a₁' a₁ ω ⟨0, zero_lt_one⟩ (w₁ msg))
          (fun _ _ => x₂star) (dec1 w₁) d₁ d₂ hd₁ hd₂ ≤
      ((d + 1 : ℝ)) * Real.exp (-c_pil * (n : ℝ)) +
      Real.exp (-c_miss * (n : ℝ)) +
      (M₁ : ℝ) * (2 : ℝ) ^ (-τ) := by
    intro d₁ d₂ hd₁ hd₂
    -- Bound each fixed 6-tuple `(m₁p, m₁c, m₁n, m₂p, m₂c, m₂n)` averaged over `w₁`!
    -- Notice: on unmarked coordinates `d₁ + posOf idx`, `shiftedSym` depends ONLY on `w₁ m₁c (posOf idx)` (NO neighbor overlap!),
    -- so we don't even need `m₁p, m₁c, m₁n` to be distinct!
    -- Wait: what if a rival `m₁' ≠ m₁c` equals `m₁p` or `m₁n`?!
    -- On `[d₁, d₁ + n)`, `shiftedSym` accesses ONLY `m₁c` — NEVER `m₁p` or `m₁n`!
    -- So EVERY rival `m₁' ≠ m₁c` is 100% independent of `y` on `[d₁, d₁ + n)`!!
    -- That's why Appendix A §A-B says "no colors are needed"!
    have hper6 : ∀ (m₁p m₁c m₁n : Fin M₁) (m₂p m₂c m₂n : Fin M₂),
        let xVec : CB1 → Fin (n + d) → X₁ × X₂ := fun w₁ i =>
          (shiftedSym hd (fun msg => pilotEnc1 a₁ a₁' a₁ ω ⟨0, zero_lt_one⟩ (w₁ msg)) m₁p m₁c m₁n d₁ hd₁ i,
           shiftedSym hd (fun _ _ => x₂star) m₂p m₂c m₂n d₂ hd₂ i)
        ∑ w₁ : CB1, pCB1 w₁ * ∑ y : Fin (n + d) → Y,
          (if dec1 w₁ y ≠ (m₁c, m₂c) then (W.power (n + d)).trans (xVec w₁) y else 0) ≤
        ((d + 1 : ℝ)) * Real.exp (-c_pil * (n : ℝ)) +
        Real.exp (-c_miss * (n : ℝ)) +
        (M₁ : ℝ) * (2 : ℝ) ^ (-τ) := by
      intro m₁p m₁c m₁n m₂p m₂c m₂n xVec
      have hm2c : m₂c = ⟨0, hM₂_pos⟩ := Fin.ext (by have := m₂c.isLt; omega)
      -- Pointwise union bound: `dec1 w₁ y ≠ (m₁c, m₂c)` implies pilot error OR missed hit OR some rival `m₁' ≠ m₁c` passes!
      have hpt : ∀ (w₁ : CB1) (y : Fin (n + d) → Y),
          (if dec1 w₁ y ≠ (m₁c, m₂c) then (1 : ℝ) else 0) ≤
          (if pilDec1 y ≠ ⟨d₁, Nat.lt_succ_of_le hd₁⟩ then (1 : ℝ) else 0) +
          (if ¬ ((2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (w₁ m₁c (posOf idx)) x₂star
            (y ⟨d₁ + (posOf idx).val, by have := (posOf idx).isLt; omega⟩)) then (1 : ℝ) else 0) +
          (∑ m₁' : Fin M₁, if m₁' ≠ m₁c ∧
              (2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (w₁ m₁' (posOf idx)) x₂star
                (y ⟨d₁ + (posOf idx).val, by have := (posOf idx).isLt; omega⟩)
            then (1 : ℝ) else 0) := by
        intro w₁ y
        have hnn1 : 0 ≤ (if pilDec1 y ≠ ⟨d₁, Nat.lt_succ_of_le hd₁⟩ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        have hnn2 : 0 ≤ (if ¬ ((2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (w₁ m₁c (posOf idx)) x₂star
            (y ⟨d₁ + (posOf idx).val, by have := (posOf idx).isLt; omega⟩)) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        have hnn3 : 0 ≤ ∑ m₁' : Fin M₁, if m₁' ≠ m₁c ∧
            (2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (w₁ m₁' (posOf idx)) x₂star
              (y ⟨d₁ + (posOf idx).val, by have := (posOf idx).isLt; omega⟩)
            then (1 : ℝ) else 0 := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        by_cases hdec : dec1 w₁ y ≠ (m₁c, m₂c)
        · rw [if_pos hdec]
          by_cases hpil : pilDec1 y ≠ ⟨d₁, Nat.lt_succ_of_le hd₁⟩
          · rw [if_pos hpil]; linarith
          · push_neg at hpil
            by_cases hmiss : ¬ ((2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (w₁ m₁c (posOf idx)) x₂star
                (y ⟨d₁ + (posOf idx).val, by have := (posOf idx).isLt; omega⟩))
            · rw [if_pos hmiss]; linarith
            · push_neg at hmiss
              have hriv : ∃ m₁' : Fin M₁, m₁' ≠ m₁c ∧
                  (2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (w₁ m₁' (posOf idx)) x₂star
                    (y ⟨d₁ + (posOf idx).val, by have := (posOf idx).isLt; omega⟩) := by
                by_contra hno; push_neg at hno; apply hdec
                simp only [dec1, hpil]
                split_ifs with hex
                · rw [hm2c]; exact Prod.ext ((Classical.choose_spec hex).2 m₁c hmiss).symm rfl
                · exfalso; apply hex
                  exact ⟨m₁c, hmiss, fun m₁' h => by by_contra hne; linarith [hno m₁' hne]⟩
              obtain ⟨m₁', hne, hgt⟩ := hriv
              have hge1 : (1 : ℝ) ≤ ∑ m₁'' : Fin M₁, if m₁'' ≠ m₁c ∧
                  (2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (w₁ m₁'' (posOf idx)) x₂star
                    (y ⟨d₁ + (posOf idx).val, by have := (posOf idx).isLt; omega⟩) then (1 : ℝ) else 0 := by
                have := Finset.single_le_sum (f := fun m₁'' : Fin M₁ => if m₁'' ≠ m₁c ∧
                  (2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (w₁ m₁'' (posOf idx)) x₂star
                    (y ⟨d₁ + (posOf idx).val, by have := (posOf idx).isLt; omega⟩) then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ m₁')
                simpa [hne, hgt] using this
              linarith
        · rw [if_neg hdec]; linarith
      -- Bound Term 1 (pilot), Term 2 (missed hit via `multiCol_missed_hit_le`), Term 3 (false alarm via `multiCol_false_alarm_s1`)!
      have ht1 : ∑ w₁ : CB1, pCB1 w₁ * ∑ y : Fin (n + d) → Y, (W.power (n + d)).trans (xVec w₁) y *
          (if pilDec1 y ≠ ⟨d₁, Nat.lt_succ_of_le hd₁⟩ then (1 : ℝ) else 0) ≤ ((d + 1 : ℝ)) * Real.exp (-c_pil * (n : ℝ)) := by
        calc _ ≤ ∑ w₁ : CB1, pCB1 w₁ * (((d + 1 : ℝ)) * Real.exp (-c_pil * (n : ℝ))) := by
              refine Finset.sum_le_sum fun w₁ _ => mul_le_mul_of_nonneg_left ?_ (hpCB1_nn w₁)
              have heq : ∑ y, (W.power (n + d)).trans (xVec w₁) y * (if pilDec1 y ≠ ⟨d₁, Nat.lt_succ_of_le hd₁⟩ then (1 : ℝ) else 0) =
                  ∑ y, if pilDec1 y ≠ ⟨d₁, Nat.lt_succ_of_le hd₁⟩ then (W.power (n + d)).trans (xVec w₁) y else 0 :=
                Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
              rw [heq]; exact hpil_err w₁ m₁p m₁c m₁n m₂p m₂c m₂n d₁ d₂ hd₁ hd₂
          _ = ((d + 1 : ℝ)) * Real.exp (-c_pil * (n : ℝ)) := by rw [← Finset.sum_mul, hpCB1_sum, one_mul]
      -- On the `k` unmarked coordinates `φY idx := ⟨d₁ + (posOf idx).val, ...⟩`, `xVec w₁ (φY idx) = (w₁ m₁c (posOf idx), x₂star)`!
      let φY : Fin k → Fin (n + d) := fun idx => ⟨d₁ + (posOf idx).val, by have := (posOf idx).isLt; omega⟩
      have hφY_inj : Function.Injective φY := fun a b h => hposOf_inj (Fin.ext (by have := congrArg Fin.val h; dsimp [φY] at this; omega))
      have hxVec_unmarked : ∀ (w₁ : CB1) (idx : Fin k), xVec w₁ (φY idx) = (w₁ m₁c (posOf idx), x₂star) := fun w₁ idx => by
        dsimp only [xVec, φY]; apply Prod.ext
        · unfold shiftedSym; dsimp only
          rw [dif_neg (by omega), dif_pos (by have := (posOf idx).isLt; omega)]
          have heq : (⟨d₁ + (posOf idx).val - d₁, by have := (posOf idx).isLt; omega⟩ : Fin n) = posOf idx := Fin.ext (by dsimp only; omega)
          rw [heq]; unfold pilotEnc1; rw [hposOf_unmarked idx]; rfl
        · unfold shiftedSym; split_ifs <;> rfl
      have ht2 : ∑ w₁ : CB1, pCB1 w₁ * ∑ y : Fin (n + d) → Y, (W.power (n + d)).trans (xVec w₁) y *
          (if ¬ ((2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (w₁ m₁c (posOf idx)) x₂star (y (φY idx)))
           then (1 : ℝ) else 0) ≤ Real.exp (-c_miss * (n : ℝ)) := by
        -- Marginalize `y` onto `φY` and `w₁` onto `idx ↦ (m₁c, posOf idx)` → exact `piProdDist` of `V1.joint (p₁.prod P₂star)`!
        have hmarg : ∑ w₁ : CB1, pCB1 w₁ * ∑ y : Fin (n + d) → Y, (W.power (n + d)).trans (xVec w₁) y *
            (if ¬ ((2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (w₁ m₁c (posOf idx)) x₂star (y (φY idx)))
             then (1 : ℝ) else 0) =
          @distProb _ _ (piProdDist (fun _ : Fin k => V1.joint (p₁.prod P₂star)))
            (fun t => ¬ ((2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (t idx).1.1 (t idx).1.2 (t idx).2))
            (Classical.decPred _) := by
          have hy_step : ∀ w₁ : CB1, ∑ y : Fin (n + d) → Y, (W.power (n + d)).trans (xVec w₁) y *
              (if ¬ ((2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (w₁ m₁c (posOf idx)) x₂star (y (φY idx)))
               then (1 : ℝ) else 0) =
            ∑ z : Fin k → Y, (∏ idx : Fin k, W.trans (w₁ m₁c (posOf idx), x₂star) (z idx)) *
              (if ¬ ((2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (w₁ m₁c (posOf idx)) x₂star (z idx))
               then (1 : ℝ) else 0) := fun w₁ => by
            rw [mac_power_inj_marginal W φY hφY_inj (xVec w₁)
              (fun z => if ¬ ((2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (w₁ m₁c (posOf idx)) x₂star (z idx))
                then (1 : ℝ) else 0)]
            refine Finset.sum_congr rfl fun z _ => by simp_rw [hxVec_unmarked]
          simp_rw [hy_step]
          let eCB1 : CB1 ≃ (Fin M₁ × Fin n → X₁) := (Equiv.curry _ _ _).symm
          rw [Fintype.sum_equiv eCB1 _ (fun u => (∏ p : Fin M₁ × Fin n, p₁.pmf (u p)) *
            ∑ z : Fin k → Y, (∏ idx : Fin k, W.trans (u (m₁c, posOf idx), x₂star) (z idx)) *
              (if ¬ ((2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (u (m₁c, posOf idx)) x₂star (z idx))
               then (1 : ℝ) else 0)) (fun w₁ => by
            congr 1; dsimp [pCB1, eCB1]; rw [Fintype.prod_prod_type]; rfl)]
          rw [iid_inj_marginal p₁ (fun idx : Fin k => (m₁c, posOf idx)) (fun a b h => hposOf_inj (congrArg Prod.snd h))
            (fun v => ∑ z : Fin k → Y, (∏ idx : Fin k, W.trans (v idx, x₂star) (z idx)) *
              (if ¬ ((2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (v idx) x₂star (z idx))
               then (1 : ℝ) else 0))]
          -- Match with `distProb` of `piProdDist (fun _ => V1.joint (p₁.prod P₂star))` (where `x₂` is fixed to `x₂star`)!
          let eT : (Fin k → (X₁ × X₂) × Y) ≃ (Fin k → X₁) × (Fin k → X₂) × (Fin k → Y) :=
            { toFun := fun t => (fun idx => (t idx).1.1, fun idx => (t idx).1.2, fun idx => (t idx).2)
              invFun := fun p idx => ((p.1 idx, p.2.1 idx), p.2.2 idx)
              left_inv := fun _ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
          have hrhs_eq :
              @distProb _ _ (piProdDist (fun _ : Fin k => V1.joint (p₁.prod P₂star)))
                (fun t => ¬ ((2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (t idx).1.1 (t idx).1.2 (t idx).2))
                (Classical.decPred _) =
              ∑ v : Fin k → X₁, ∑ x₂s : Fin k → X₂, ∑ z : Fin k → Y,
                if ¬ ((2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (v idx) (x₂s idx) (z idx))
                then ∏ idx : Fin k, (V1.joint (p₁.prod P₂star)).pmf ((v idx, x₂s idx), z idx) else 0 := by
            unfold distProb piProdDist; dsimp only
            refine (Fintype.sum_equiv eT _
              (fun p => if ¬ ((2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (p.1 idx) (p.2.1 idx) (p.2.2 idx))
                then ∏ idx : Fin k, (V1.joint (p₁.prod P₂star)).pmf ((p.1 idx, p.2.1 idx), p.2.2 idx) else 0)
              (fun t => by dsimp only [eT, Equiv.coe_fn_mk]; split_ifs <;> rfl)).trans ?_
            rw [Fintype.sum_prod_type]
            simp_rw [Fintype.sum_prod_type]
          rw [hrhs_eq]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum, Finset.sum_eq_single (fun _ : Fin k => x₂star)]
          · refine Finset.sum_congr rfl fun z _ => ?_
            have hpmf : (∏ idx : Fin k, (V1.joint (p₁.prod P₂star)).pmf ((v idx, x₂star), z idx)) =
                (∏ idx : Fin k, p₁.pmf (v idx)) * (∏ idx : Fin k, W.trans (v idx, x₂star) (z idx)) := by
              rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun idx _ => ?_
              simp [V1, DMC.joint, ProbDist.prod, P₂star, aa_pointMass]
            rw [hpmf]; split_ifs <;> ring
          · intro x₂s _ hx2ne
            refine Finset.sum_eq_zero fun z _ => ?_
            have hex : ∃ idx : Fin k, x₂s idx ≠ x₂star := by by_contra h; push_neg at h; exact hx2ne (funext h)
            obtain ⟨idx, hne⟩ := hex
            have h0 : (∏ i : Fin k, (V1.joint (p₁.prod P₂star)).pmf ((v i, x₂s i), z i)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ idx) (by simp [DMC.joint, ProbDist.prod, P₂star, aa_pointMass, hne])
            simp [h0]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hmarg]
        -- Support positivity + `multiCol_missed_hit_le`!
        have hsupp : @distProb _ _ (piProdDist (fun _ : Fin k => V1.joint (p₁.prod P₂star)))
            (fun t => ¬ ((2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (t idx).1.1 (t idx).1.2 (t idx).2))
            (Classical.decPred _) ≤
          @distProb _ _ (piProdDist (fun _ : Fin k => V1.joint (p₁.prod P₂star)))
            (fun t => ∑ idx : Fin k, colInfoDensity V1 p₁ P₂star .s1 (t idx).1.1 (t idx).1.2 (t idx).2 ≤ τ)
            (Classical.decPred _) := by
          unfold distProb; refine Finset.sum_le_sum fun t _ => ?_
          by_cases hp0 : (piProdDist (fun _ : Fin k => V1.joint (p₁.prod P₂star))).pmf t = 0
          · simp [hp0]
          · have hpos_all : ∀ idx : Fin k, 0 < colLikRatio V1 p₁ P₂star .s1 (t idx).1.1 (t idx).1.2 (t idx).2 := fun idx => by
              apply colLikRatio_pos_of_joint_pos
              have hne : (V1.joint (p₁.prod P₂star)).pmf (t idx) ≠ 0 := fun h0 => hp0 (Finset.prod_eq_zero (Finset.mem_univ idx) h0)
              exact lt_of_le_of_ne ((V1.joint (p₁.prod P₂star)).nonneg _) (Ne.symm hne)
            have hiff := prod_colLikRatio_gt_rpow_iff (fun _ : Fin k => V1) p₁ P₂star .s1
              (fun idx => (t idx).1.1) (fun idx => (t idx).1.2) (fun idx => (t idx).2) τ hpos_all
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso; exact h1 (hiff.mpr (not_le.mp h2))
            · exact (piProdDist _).nonneg t
            · exact le_rfl
        have hmean_k : τ + (n : ℝ) * ζ ≤ ∑ _idx : Fin k, distExpect (V1.joint (p₁.prod P₂star))
            (fun t => colInfoDensity V1 p₁ P₂star .s1 t.1.1 t.1.2 t.2) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hE_eq]
          have h1 : (1 - 2 * ρ) * (n : ℝ) * C₁ ≤ (k : ℝ) * C₁ :=
            mul_le_mul_of_nonneg_right hk_ge.le (by dsimp only [C₁]; linarith)
          have hρC' : 2 * ρ * C₁ ≤ (C₁ - R₁) / 8 := by dsimp only [ζ] at hρ_C; linarith
          dsimp only [τ, ζ]; nlinarith
        refine le_trans hsupp (le_trans (multiCol_missed_hit_le hmc hk_pos (fun _ : Fin k => V1) p₁ P₂star .s1
          hK_bd_pos (fun _ => hK_bd) τ ((n : ℝ) * ζ) (by positivity) hmean_k) (Real.exp_le_exp.mpr ?_))
        have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le_n
        have hK2 : (0 : ℝ) < (2 * K_bd) ^ 2 := sq_pos_of_pos (by linarith)
        have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
        have h1 : (k : ℝ) * (2 * K_bd) ^ 2 ≤ (n : ℝ) * (2 * K_bd) ^ 2 := mul_le_mul_of_nonneg_right hkn hK2.le
        have h2 : -2 * ((n : ℝ) * ζ) ^ 2 / ((k : ℝ) * (2 * K_bd) ^ 2) ≤ -2 * ((n : ℝ) * ζ) ^ 2 / ((n : ℝ) * (2 * K_bd) ^ 2) := by
          rw [show -2 * ((n : ℝ) * ζ) ^ 2 / ((k : ℝ) * (2 * K_bd) ^ 2) = -(2 * ((n : ℝ) * ζ) ^ 2 / ((k : ℝ) * (2 * K_bd) ^ 2)) by ring,
              show -2 * ((n : ℝ) * ζ) ^ 2 / ((n : ℝ) * (2 * K_bd) ^ 2) = -(2 * ((n : ℝ) * ζ) ^ 2 / ((n : ℝ) * (2 * K_bd) ^ 2)) by ring]
          exact neg_le_neg (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_pos hk_r hK2) h1)
        have h3 : -2 * ((n : ℝ) * ζ) ^ 2 / ((n : ℝ) * (2 * K_bd) ^ 2) = -c_miss * (n : ℝ) := by
          dsimp only [c_miss]; have hn0 : (n : ℝ) ≠ 0 := by positivity
          field_simp
        linarith
      have ht3 : ∀ m₁' : Fin M₁, m₁' ≠ m₁c →
          ∑ w₁ : CB1, pCB1 w₁ * ∑ y : Fin (n + d) → Y, (W.power (n + d)).trans (xVec w₁) y *
            (if (2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (w₁ m₁' (posOf idx)) x₂star (y (φY idx))
             then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ (-τ) := by
        intro m₁' hm1'_ne
        -- Marginalize `y` onto `φY` FIRST! Then `xVec w₁ (φY idx) = (w₁ m₁c (posOf idx), x₂star)`, which does NOT depend on `w₁ m₁'`!
        have hy_step : ∀ w₁ : CB1, ∑ y : Fin (n + d) → Y, (W.power (n + d)).trans (xVec w₁) y *
            (if (2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (w₁ m₁' (posOf idx)) x₂star (y (φY idx))
             then (1 : ℝ) else 0) =
          ∑ z : Fin k → Y, (∏ idx : Fin k, W.trans (w₁ m₁c (posOf idx), x₂star) (z idx)) *
            (if (2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (w₁ m₁' (posOf idx)) x₂star (z idx)
             then (1 : ℝ) else 0) := fun w₁ => by
          rw [mac_power_inj_marginal W φY hφY_inj (xVec w₁)
            (fun z => if (2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (w₁ m₁' (posOf idx)) x₂star (z idx)
              then (1 : ℝ) else 0)]
          refine Finset.sum_congr rfl fun z _ => by simp_rw [hxVec_unmarked]
        simp_rw [hy_step]
        let Rest1 := {m : Fin M₁ // m ≠ m₁'}
        let e1 : CB1 ≃ (Fin n → X₁) × (Rest1 → Fin n → X₁) :=
          { toFun := fun w₁ => (w₁ m₁', fun r => w₁ r.val)
            invFun := fun p m => if h : m = m₁' then p.1 else p.2 ⟨m, h⟩
            left_inv := fun w₁ => by funext m; dsimp only; split_ifs with h <;> [subst h; skip] <;> rfl
            right_inv := fun ⟨u, r⟩ => by apply Prod.ext <;> [simp; (funext s; dsimp only; rw [dif_neg s.property])] }
        have hp1 : ∀ u r, pCB1 (e1.symm (u, r)) = (∏ p : Fin n, p₁.pmf (u p)) * (∏ s : Rest1, ∏ p : Fin n, p₁.pmf (r s p)) := fun u r => by
          dsimp only [pCB1]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₁')]
          congr 1
          · simp [e1]
          · refine Finset.prod_bij (fun m hm => ⟨m, (Finset.mem_erase.mp hm).1⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h) (fun s _ => ⟨s.val, Finset.mem_erase.mpr ⟨s.property, Finset.mem_univ _⟩, rfl⟩)
              (fun m hm => by simp [e1, (Finset.mem_erase.mp hm).1])
        rw [Fintype.sum_equiv e1 _ (fun p => pCB1 (e1.symm p) * ∑ z : Fin k → Y,
          (∏ idx : Fin k, W.trans (p.2 ⟨m₁c, hm1'_ne.symm⟩ (posOf idx), x₂star) (z idx)) *
          (if (2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (p.1 (posOf idx)) x₂star (z idx)
           then (1 : ℝ) else 0)) (fun w₁ => by rw [e1.symm_apply_apply]; rfl)]
        rw [Fintype.sum_prod_type_right]
        have hper_r : ∀ r : Rest1 → Fin n → X₁,
            ∑ u : Fin n → X₁, pCB1 (e1.symm (u, r)) * ∑ z : Fin k → Y,
              (∏ idx : Fin k, W.trans (r ⟨m₁c, hm1'_ne.symm⟩ (posOf idx), x₂star) (z idx)) *
              (if (2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (u (posOf idx)) x₂star (z idx)
               then (1 : ℝ) else 0) ≤
            (∏ s : Rest1, ∏ p : Fin n, p₁.pmf (r s p)) * (2 : ℝ) ^ (-τ) := fun r => by
          simp_rw [hp1]
          have hswap : ∑ u : Fin n → X₁, ((∏ p : Fin n, p₁.pmf (u p)) * (∏ s : Rest1, ∏ p : Fin n, p₁.pmf (r s p))) *
                ∑ z : Fin k → Y, (∏ idx : Fin k, W.trans (r ⟨m₁c, hm1'_ne.symm⟩ (posOf idx), x₂star) (z idx)) *
                  (if (2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (u (posOf idx)) x₂star (z idx) then (1 : ℝ) else 0) =
              (∏ s : Rest1, ∏ p : Fin n, p₁.pmf (r s p)) * ∑ z : Fin k → Y,
                (∏ idx : Fin k, W.trans (r ⟨m₁c, hm1'_ne.symm⟩ (posOf idx), x₂star) (z idx)) *
                ∑ u : Fin n → X₁, (∏ p : Fin n, p₁.pmf (u p)) *
                  (if (2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (u (posOf idx)) x₂star (z idx) then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => by ring
          rw [hswap]
          have hmarg_u : ∀ z : Fin k → Y, ∑ u : Fin n → X₁, (∏ p : Fin n, p₁.pmf (u p)) *
              (if (2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (u (posOf idx)) x₂star (z idx) then (1 : ℝ) else 0) ≤
              (2 : ℝ) ^ (-τ) := fun z => by
            rw [iid_inj_marginal p₁ posOf hposOf_inj (fun v =>
              if (2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (v idx) x₂star (z idx) then (1 : ℝ) else 0)]
            have heq : ∑ v : Fin k → X₁, (∏ idx : Fin k, p₁.pmf (v idx)) *
                (if (2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (v idx) x₂star (z idx) then (1 : ℝ) else 0) =
                ∑ v : Fin k → X₁, if (2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (v idx) x₂star (z idx)
                then ∏ idx : Fin k, p₁.pmf (v idx) else 0 :=
              Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
            rw [heq]; exact multiCol_false_alarm_s1 (fun _ : Fin k => V1) p₁ P₂star (fun _ => x₂star) z τ
          apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => p₁.nonneg _)
          calc _ ≤ ∑ z : Fin k → Y, (∏ idx : Fin k, W.trans (r ⟨m₁c, hm1'_ne.symm⟩ (posOf idx), x₂star) (z idx)) * (2 : ℝ) ^ (-τ) :=
                Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hmarg_u z) (Finset.prod_nonneg fun _ _ => W.nonneg _ _)
            _ = (2 : ℝ) ^ (-τ) := by
                rw [← Finset.sum_mul, ← Fintype.prod_sum (fun idx y_i => W.trans (r ⟨m₁c, hm1'_ne.symm⟩ (posOf idx), x₂star) y_i)]
                have h1 : (∏ idx : Fin k, ∑ y_i : Y, W.trans (r ⟨m₁c, hm1'_ne.symm⟩ (posOf idx), x₂star) y_i) = 1 :=
                  Finset.prod_eq_one fun _ _ => W.sum_one _
                rw [h1, one_mul]
        calc _ ≤ ∑ r : Rest1 → Fin n → X₁, (∏ s : Rest1, ∏ p : Fin n, p₁.pmf (r s p)) * (2 : ℝ) ^ (-τ) :=
              Finset.sum_le_sum fun r _ => hper_r r
          _ = (2 : ℝ) ^ (-τ) := by
              rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : Rest1) (u : Fin n → X₁) => ∏ p : Fin n, p₁.pmf (u p))]
              have h1 : (∏ _s : Rest1, ∑ u : Fin n → X₁, ∏ p : Fin n, p₁.pmf (u p)) = 1 :=
                Finset.prod_eq_one fun _ _ => by
                  rw [← Fintype.prod_sum (fun (_ : Fin n) (x : X₁) => p₁.pmf x)]
                  exact Finset.prod_eq_one fun _ _ => p₁.sum_one
              rw [h1, one_mul]
      -- Combine `ht1, ht2, ht3`!
      have hcomb : ∑ w₁ : CB1, pCB1 w₁ * ∑ y : Fin (n + d) → Y,
          (if dec1 w₁ y ≠ (m₁c, m₂c) then (W.power (n + d)).trans (xVec w₁) y else 0) ≤
        (∑ w₁ : CB1, pCB1 w₁ * ∑ y : Fin (n + d) → Y, (W.power (n + d)).trans (xVec w₁) y *
          (if pilDec1 y ≠ ⟨d₁, Nat.lt_succ_of_le hd₁⟩ then (1 : ℝ) else 0)) +
        (∑ w₁ : CB1, pCB1 w₁ * ∑ y : Fin (n + d) → Y, (W.power (n + d)).trans (xVec w₁) y *
          (if ¬ ((2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (w₁ m₁c (posOf idx)) x₂star (y (φY idx)))
           then (1 : ℝ) else 0)) +
        (∑ m₁' : Fin M₁, if m₁' ≠ m₁c then
          ∑ w₁ : CB1, pCB1 w₁ * ∑ y : Fin (n + d) → Y, (W.power (n + d)).trans (xVec w₁) y *
            (if (2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (w₁ m₁' (posOf idx)) x₂star (y (φY idx))
             then (1 : ℝ) else 0) else 0) := by
        have h1 : ∀ w₁ : CB1, ∑ y : Fin (n + d) → Y, (if dec1 w₁ y ≠ (m₁c, m₂c) then (W.power (n + d)).trans (xVec w₁) y else 0) ≤
            ∑ y : Fin (n + d) → Y, (W.power (n + d)).trans (xVec w₁) y * (
              (if pilDec1 y ≠ ⟨d₁, Nat.lt_succ_of_le hd₁⟩ then (1 : ℝ) else 0) +
              (if ¬ ((2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (w₁ m₁c (posOf idx)) x₂star (y (φY idx))) then (1 : ℝ) else 0) +
              (∑ m₁' : Fin M₁, if m₁' ≠ m₁c ∧ (2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (w₁ m₁' (posOf idx)) x₂star (y (φY idx)) then (1 : ℝ) else 0)) := fun w₁ => by
          refine Finset.sum_le_sum fun y _ => ?_
          have heq : (if dec1 w₁ y ≠ (m₁c, m₂c) then (W.power (n + d)).trans (xVec w₁) y else 0) =
              (W.power (n + d)).trans (xVec w₁) y * (if dec1 w₁ y ≠ (m₁c, m₂c) then (1 : ℝ) else 0) := by split_ifs <;> ring
          rw [heq]; exact mul_le_mul_of_nonneg_left (hpt w₁ y) ((W.power (n + d)).nonneg _ _)
        refine le_trans (Finset.sum_le_sum fun w₁ _ => mul_le_mul_of_nonneg_left (h1 w₁) (hpCB1_nn w₁)) ?_
        simp only [mul_add, Finset.sum_add_distrib]
        refine add_le_add (add_le_add le_rfl le_rfl) ?_
        simp_rw [Finset.mul_sum]
        conv_lhs => arg 2; ext w₁; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun m₁' _ => ?_
        by_cases hne : m₁' ≠ m₁c
        · rw [if_pos hne]; refine Finset.sum_le_sum fun w₁ _ => Finset.sum_le_sum fun y _ => by simp [hne]
        · rw [if_neg hne]; refine le_of_eq (Finset.sum_eq_zero fun w₁ _ => Finset.sum_eq_zero fun y _ => by
            have : ¬ (m₁' ≠ m₁c ∧ (2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (w₁ m₁' (posOf idx)) x₂star (y (φY idx))) :=
              fun h => hne h.1
            simp [this])
      have ht3_sum : (∑ m₁' : Fin M₁, if m₁' ≠ m₁c then
          ∑ w₁ : CB1, pCB1 w₁ * ∑ y : Fin (n + d) → Y, (W.power (n + d)).trans (xVec w₁) y *
            (if (2 : ℝ) ^ τ < ∏ idx : Fin k, colLikRatio V1 p₁ P₂star .s1 (w₁ m₁' (posOf idx)) x₂star (y (φY idx))
             then (1 : ℝ) else 0) else 0) ≤ (M₁ : ℝ) * (2 : ℝ) ^ (-τ) := by
        calc _ ≤ ∑ _m₁' : Fin M₁, (2 : ℝ) ^ (-τ) :=
              Finset.sum_le_sum fun m₁' _ => by
                split_ifs with hne
                · exact ht3 m₁' hne
                · exact (Real.rpow_pos_of_pos (by norm_num) _).le
          _ = (M₁ : ℝ) * (2 : ℝ) ^ (-τ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
    -- Average `hper6` over all 6-tuples `(m₁p, m₁c, m₁n, m₂p, m₂c, m₂n)`!
    unfold asyncMacBlockError
    have hne0 : ¬ (M₁ = 0 ∨ M₂ = 0) := by omega
    simp_rw [if_neg hne0]
    let x6 : CB1 → Fin M₁ → Fin M₁ → Fin M₁ → Fin M₂ → Fin M₂ → Fin M₂ → Fin (n + d) → X₁ × X₂ :=
      fun w₁ m₁p m₁c m₁n m₂p m₂c m₂n i =>
        (shiftedSym hd (fun msg => pilotEnc1 a₁ a₁' a₁ ω ⟨0, zero_lt_one⟩ (w₁ msg)) m₁p m₁c m₁n d₁ hd₁ i,
         shiftedSym hd (fun _ _ => x₂star) m₂p m₂c m₂n d₂ hd₂ i)
    have hswap : ∑ w₁ : CB1, pCB1 w₁ * (((1 : ℝ) / (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ)) *
        ∑ m₁p : Fin M₁, ∑ m₁c : Fin M₁, ∑ m₁n : Fin M₁,
        ∑ m₂p : Fin M₂, ∑ m₂c : Fin M₂, ∑ m₂n : Fin M₂,
        ∑ y : Fin (n + d) → Y, if dec1 w₁ y ≠ (m₁c, m₂c) then (W.power (n + d)).trans (x6 w₁ m₁p m₁c m₁n m₂p m₂c m₂n) y else 0) =
      ((1 : ℝ) / (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ)) *
        ∑ m₁p : Fin M₁, ∑ m₁c : Fin M₁, ∑ m₁n : Fin M₁,
        ∑ m₂p : Fin M₂, ∑ m₂c : Fin M₂, ∑ m₂n : Fin M₂,
        ∑ w₁ : CB1, pCB1 w₁ * ∑ y : Fin (n + d) → Y, if dec1 w₁ y ≠ (m₁c, m₂c) then (W.power (n + d)).trans (x6 w₁ m₁p m₁c m₁n m₂p m₂c m₂n) y else 0 := by
      simp_rw [← mul_assoc, mul_comm (pCB1 _) (1 / _), mul_assoc, ← Finset.mul_sum]; congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]
    change ∑ w₁ : CB1, pCB1 w₁ * (((1 : ℝ) / (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ)) *
      ∑ m₁p : Fin M₁, ∑ m₁c : Fin M₁, ∑ m₁n : Fin M₁,
      ∑ m₂p : Fin M₂, ∑ m₂c : Fin M₂, ∑ m₂n : Fin M₂,
      ∑ y : Fin (n + d) → Y, if dec1 w₁ y ≠ (m₁c, m₂c) then (W.power (n + d)).trans (x6 w₁ m₁p m₁c m₁n m₂p m₂c m₂n) y else 0) ≤ _
    rw [hswap]
    let Bnd := ((d + 1 : ℝ)) * Real.exp (-c_pil * (n : ℝ)) + Real.exp (-c_miss * (n : ℝ)) + (M₁ : ℝ) * (2 : ℝ) ^ (-τ)
    calc _ ≤ ((1 : ℝ) / (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ)) *
            ∑ _m₁p : Fin M₁, ∑ _m₁c : Fin M₁, ∑ _m₁n : Fin M₁,
            ∑ _m₂p : Fin M₂, ∑ _m₂c : Fin M₂, ∑ _m₂n : Fin M₂, Bnd :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m₁p _ => Finset.sum_le_sum fun m₁c _ =>
            Finset.sum_le_sum fun m₁n _ => Finset.sum_le_sum fun m₂p _ => Finset.sum_le_sum fun m₂c _ =>
            Finset.sum_le_sum fun m₂n _ => hper6 m₁p m₁c m₁n m₂p m₂c m₂n) (by positivity)
      _ = Bnd := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hden : (0 : ℝ) < (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ) := by positivity
          have heq : (M₁ : ℝ) * ((M₁ : ℝ) * ((M₁ : ℝ) * ((M₂ : ℝ) * ((M₂ : ℝ) * ((M₂ : ℝ) * Bnd))))) =
              (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ) * Bnd := by push_cast; ring
          rw [heq]; field_simp
  -- Step 3d: Sum over all `(d₁, d₂) ∈ Fin (d + 1)²` and show total `≤ ε`, then extract one deterministic `w₁`!
  have hbudget : ((d + 1 : ℝ) ^ 2) *
      (((d + 1 : ℝ)) * Real.exp (-c_pil * (n : ℝ)) + Real.exp (-c_miss * (n : ℝ)) + (M₁ : ℝ) * (2 : ℝ) ^ (-τ)) ≤ ε := by
    have hd1 : (d + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd
    have hM1_le : (M₁ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := Real.one_le_rpow (by norm_num) (by positivity)
      have h2 : (⌊(2 : ℝ) ^ ((n : ℝ) * R₁)⌋₊ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := Nat.floor_le (by positivity)
      dsimp only [M₁]; rw [Nat.cast_max, Nat.cast_one]; exact max_le h1 h2
    have hfa_le : (M₁ : ℝ) * (2 : ℝ) ^ (-τ) ≤ Real.exp (-c_fa * (n : ℝ)) := by
      calc (M₁ : ℝ) * (2 : ℝ) ^ (-τ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) * (2 : ℝ) ^ (-τ) :=
            mul_le_mul_of_nonneg_right hM1_le (Real.rpow_pos_of_pos (by norm_num) _).le
        _ = (2 : ℝ) ^ ((n : ℝ) * R₁ + (-τ)) := (Real.rpow_add (by norm_num) _ _).symm
        _ = (2 : ℝ) ^ (-(n : ℝ) * ζ) := by congr 1; dsimp only [τ]; ring
        _ = Real.exp (-c_fa * (n : ℝ)) := by
            rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; dsimp only [c_fa]; ring
    have hc_pil_ge : c_all ≤ c_pil := by
      dsimp only [c_all]; have := min_le_left (min c_pil c_mc1) (min c_mc2 (min c_miss c_fa))
      have := min_le_left c_pil c_mc1; linarith
    have hc_miss_ge : c_all ≤ c_miss := by
      dsimp only [c_all]; have := min_le_right (min c_pil c_mc1) (min c_mc2 (min c_miss c_fa))
      have := min_le_right c_mc2 (min c_miss c_fa); have := min_le_left c_miss c_fa; linarith
    have hc_fa_ge : c_all ≤ c_fa := by
      dsimp only [c_all]; have := min_le_right (min c_pil c_mc1) (min c_mc2 (min c_miss c_fa))
      have := min_le_right c_mc2 (min c_miss c_fa); have := min_le_right c_miss c_fa; linarith
    have he1 : Real.exp (-c_pil * (n : ℝ)) ≤ Real.exp (-c_all * (n : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
    have he2 : Real.exp (-c_miss * (n : ℝ)) ≤ Real.exp (-c_all * (n : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
    have he3 : Real.exp (-c_fa * (n : ℝ)) ≤ Real.exp (-c_all * (n : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
    have hsum3 : ((d + 1 : ℝ)) * Real.exp (-c_pil * (n : ℝ)) + Real.exp (-c_miss * (n : ℝ)) + (M₁ : ℝ) * (2 : ℝ) ^ (-τ) ≤
        3 * (n : ℝ) * Real.exp (-c_all * (n : ℝ)) := by
      have hpos : 0 ≤ Real.exp (-c_all * (n : ℝ)) := (Real.exp_pos _).le
      nlinarith
    have hsq : (d + 1 : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hd1 2
    have htot : ((d + 1 : ℝ) ^ 2) * (((d + 1 : ℝ)) * Real.exp (-c_pil * (n : ℝ)) + Real.exp (-c_miss * (n : ℝ)) + (M₁ : ℝ) * (2 : ℝ) ^ (-τ)) ≤
        3 * (n : ℝ) ^ 3 * Real.exp (-c_all * (n : ℝ)) := by
      calc _ ≤ (n : ℝ) ^ 2 * (3 * (n : ℝ) * Real.exp (-c_all * (n : ℝ))) :=
            mul_le_mul hsq hsum3 (by positivity) (by positivity)
        _ = 3 * (n : ℝ) ^ 3 * Real.exp (-c_all * (n : ℝ)) := by ring
    linarith
  have hex : ∃ w₁ : CB1,
      ∑ d₁ : Fin (d + 1), ∑ d₂ : Fin (d + 1),
        asyncMacBlockError W hd
          (fun msg => pilotEnc1 a₁ a₁' a₁ ω ⟨0, zero_lt_one⟩ (w₁ msg))
          (fun _ _ => x₂star) (dec1 w₁) d₁.val d₂.val (Nat.lt_succ_iff.mp d₁.isLt) (Nat.lt_succ_iff.mp d₂.isLt) ≤ ε := by
    have havg : ∑ w₁ : CB1, pCB1 w₁ * ∑ d₁ : Fin (d + 1), ∑ d₂ : Fin (d + 1),
        asyncMacBlockError W hd
          (fun msg => pilotEnc1 a₁ a₁' a₁ ω ⟨0, zero_lt_one⟩ (w₁ msg))
          (fun _ _ => x₂star) (dec1 w₁) d₁.val d₂.val (Nat.lt_succ_iff.mp d₁.isLt) (Nat.lt_succ_iff.mp d₂.isLt) ≤ ε := by
      have hsw : ∑ w₁ : CB1, pCB1 w₁ * ∑ d₁ : Fin (d + 1), ∑ d₂ : Fin (d + 1),
          asyncMacBlockError W hd (fun msg => pilotEnc1 a₁ a₁' a₁ ω ⟨0, zero_lt_one⟩ (w₁ msg)) (fun _ _ => x₂star) (dec1 w₁)
            d₁.val d₂.val (Nat.lt_succ_iff.mp d₁.isLt) (Nat.lt_succ_iff.mp d₂.isLt) =
        ∑ d₁ : Fin (d + 1), ∑ d₂ : Fin (d + 1), ∑ w₁ : CB1, pCB1 w₁ *
          asyncMacBlockError W hd (fun msg => pilotEnc1 a₁ a₁' a₁ ω ⟨0, zero_lt_one⟩ (w₁ msg)) (fun _ _ => x₂star) (dec1 w₁)
            d₁.val d₂.val (Nat.lt_succ_iff.mp d₁.isLt) (Nat.lt_succ_iff.mp d₂.isLt) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hsw]
      calc _ ≤ ∑ _d₁ : Fin (d + 1), ∑ _d₂ : Fin (d + 1), _ :=
            Finset.sum_le_sum fun d₁ _ => Finset.sum_le_sum fun d₂ _ =>
              hsingle_d d₁.val d₂.val (Nat.lt_succ_iff.mp d₁.isLt) (Nat.lt_succ_iff.mp d₂.isLt)
        _ = ((d + 1 : ℝ) ^ 2) * _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
        _ ≤ ε := hbudget
    by_contra hall; push_neg at hall
    have hex_pos : ∃ w₁ : CB1, 0 < pCB1 w₁ := by
      by_contra h0; push_neg at h0
      have : ∑ w₁ : CB1, pCB1 w₁ = 0 := Finset.sum_eq_zero fun w₁ _ => le_antisymm (h0 w₁) (hpCB1_nn w₁)
      linarith [hpCB1_sum]
    obtain ⟨w₁₀, hw10⟩ := hex_pos
    have hgt : ε < ∑ w₁ : CB1, pCB1 w₁ * ∑ d₁ : Fin (d + 1), ∑ d₂ : Fin (d + 1),
        asyncMacBlockError W hd (fun msg => pilotEnc1 a₁ a₁' a₁ ω ⟨0, zero_lt_one⟩ (w₁ msg)) (fun _ _ => x₂star) (dec1 w₁)
          d₁.val d₂.val (Nat.lt_succ_iff.mp d₁.isLt) (Nat.lt_succ_iff.mp d₂.isLt) := by
      calc ε = ∑ w₁ : CB1, pCB1 w₁ * ε := by rw [← Finset.sum_mul, hpCB1_sum, one_mul]
        _ < _ := Finset.sum_lt_sum (fun w₁ _ => mul_le_mul_of_nonneg_left (hall w₁).le (hpCB1_nn w₁))
            ⟨w₁₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hall w₁₀) hw10⟩
    linarith
  obtain ⟨w₁, hw₁⟩ := hex
  refine ⟨fun msg => pilotEnc1 a₁ a₁' a₁ ω ⟨0, zero_lt_one⟩ (w₁ msg), fun _ _ => x₂star, dec1 w₁, fun d₁ d₂ hd₁ hd₂ => ?_⟩
  have hnn : ∀ a b : Fin (d + 1), 0 ≤ asyncMacBlockError W hd
      (fun msg => pilotEnc1 a₁ a₁' a₁ ω ⟨0, zero_lt_one⟩ (w₁ msg)) (fun _ _ => x₂star) (dec1 w₁)
      a.val b.val (Nat.lt_succ_iff.mp a.isLt) (Nat.lt_succ_iff.mp b.isLt) := fun a b => by
    unfold asyncMacBlockError; split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact (W.power (n + d)).nonneg _ _; exact le_rfl])
  have hs1 := Finset.single_le_sum (f := fun b : Fin (d + 1) => asyncMacBlockError W hd _ _ _ d₁ b.val hd₁ (Nat.lt_succ_iff.mp b.isLt))
    (fun b _ => hnn ⟨d₁, Nat.lt_succ_of_le hd₁⟩ b) (Finset.mem_univ ⟨d₂, Nat.lt_succ_of_le hd₂⟩)
  have hs2 := Finset.single_le_sum (f := fun a : Fin (d + 1) => ∑ b : Fin (d + 1), asyncMacBlockError W hd _ _ _ a.val b.val (Nat.lt_succ_iff.mp a.isLt) (Nat.lt_succ_iff.mp b.isLt))
    (fun a _ => Finset.sum_nonneg fun b _ => hnn a b) (Finset.mem_univ ⟨d₁, Nat.lt_succ_of_le hd₁⟩)
  exact le_trans hs1 (le_trans hs2 hw₁)

end InfoTheory.PaperProofs.PartiallyAsynchronousMac

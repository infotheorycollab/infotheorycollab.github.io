import InfoTheory.PaperProofs.TwoIntersectionRectangleSamplersSupport.FiniteDistributions
import InfoTheory.PaperProofs.TwoIntersectionRectangleSamplersSupport.PublicCoin
import InfoTheory.PaperProofs.TwoIntersectionRectangleSamplersSupport.UpperLayer
import Mathlib.Data.Nat.Log

/-! Red-blue color-marking sampler for `C_a`, unique-disjointness lower bounds for `C_a` and `C_b`,
universal dominance `C_b = O(C_a)`, and the `(0, 1)` exponential separation (Theorem 1). -/

namespace InfoTheory.PaperProofs.TwoIntersectionRectangleSamplers

open Finset
open scoped BigOperators

/-- Promise-independent rectangle-sampling cost favoring layer `a` over layer `b`. -/
noncomputable def lowerLayerCost (d a b : ℕ) : ℝ :=
  rectangleCost (Layer (d := d) a) (Layer b)

/-! ### Part 1: Red--blue color-marking cancellation sampler (`C_a` upper bound) -/

section RedBlueSampler

private lemma color_uniform_disjoint_prob {d : ℕ} (X Y : Finset (Fin d)) (hXY : Disjoint X Y) :
    eventProb (ProbDist.uniform : ProbDist (Fin d → Bool))
      (fun c => (∀ i ∈ X, c i = false) ∧ (∀ i ∈ Y, c i = true)) =
        (2 : ℝ) ^ (-(X.card + Y.card : ℤ)) := by
  classical
  let f : Fin d → ℝ := fun _ => (1 : ℝ) / 2
  have hf : ∀ i : Fin d, 0 ≤ f i ∧ f i ≤ 1 := fun _ => by norm_num [f]
  have hunif : ∀ c : Fin d → Bool,
      (ProbDist.uniform : ProbDist (Fin d → Bool)).pmf c = (bernoulliVec f hf).pmf c := by
    intro c
    simp only [ProbDist.uniform, bernoulliVec, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    have h1 : ∀ i : Fin d, (if c i then f i else 1 - f i) = (1 : ℝ) / 2 := by
      intro i; cases c i <;> norm_num [f]
    simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, inv_pow]
  unfold eventProb
  simp_rw [hunif]
  simp only [bernoulliVec]
  let g : Fin d → Bool → ℝ := fun i v =>
    if i ∈ X then (if v = false then (1 : ℝ) / 2 else 0)
    else if i ∈ Y then (if v = true then (1 : ℝ) / 2 else 0)
    else (1 : ℝ) / 2
  have hterm (c : Fin d → Bool) :
      (∏ i : Fin d, if c i then f i else 1 - f i) *
        (if (∀ i ∈ X, c i = false) ∧ (∀ i ∈ Y, c i = true) then 1 else 0) =
        ∏ i : Fin d, g i (c i) := by
    have hprod_half : (∏ i : Fin d, if c i then f i else 1 - f i) = ∏ _i : Fin d, ((1 : ℝ) / 2) := by
      apply Finset.prod_congr rfl; intro i _; cases c i <;> norm_num [f]
    rw [hprod_half]
    by_cases hc : (∀ i ∈ X, c i = false) ∧ (∀ i ∈ Y, c i = true)
    · rw [ite_eq_left hc, mul_one]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hiX : i ∈ X
      · simp [g, hiX, hc.1 i hiX]
      · by_cases hiY : i ∈ Y
        · simp [g, hiX, hiY, hc.2 i hiY]
        · simp [g, hiX, hiY]
    · rw [ite_eq_right hc, mul_zero]
      symm
      by_cases hX : ∀ i ∈ X, c i = false
      · have hY : ¬ ∀ i ∈ Y, c i = true := fun h => hc ⟨hX, h⟩
        push Not at hY
        obtain ⟨i₀, hi₀Y, hci₀⟩ := hY
        have hi₀X : i₀ ∉ X := fun hx => Finset.disjoint_left.mp hXY hx hi₀Y
        apply Finset.prod_eq_zero (Finset.mem_univ i₀)
        dsimp only [g]; simp [hi₀X, hi₀Y, hci₀]
      · push Not at hX
        obtain ⟨i₀, hi₀X, hci₀⟩ := hX
        apply Finset.prod_eq_zero (Finset.mem_univ i₀)
        dsimp only [g]; simp [hi₀X, hci₀]
  trans (∑ c : Fin d → Bool, ∏ i : Fin d, g i (c i))
  · exact Finset.sum_congr rfl fun c _ => by convert hterm c
  rw [← Fintype.prod_sum g]
  have hsum_i (i : Fin d) : (∑ v : Bool, g i v) = if i ∈ X ∪ Y then (1 : ℝ) / 2 else 1 := by
    by_cases hiX : i ∈ X
    · simp [g, hiX, Finset.mem_union]
    · by_cases hiY : i ∈ Y
      · simp [g, hiX, hiY, Finset.mem_union]
      · simp [g, hiX, hiY, Finset.mem_union]
  simp_rw [hsum_i]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  have hfilt : Finset.univ.filter (fun i : Fin d => i ∈ X ∪ Y) = X ∪ Y := by ext i; simp
  rw [hfilt, Finset.prod_const, Finset.card_union_of_disjoint hXY, one_div, inv_pow,
    zpow_neg, ← zpow_natCast]
  norm_cast

/-- Local acceptance weight for side `U` in the red--blue color-marking sampler. -/
private noncomputable def redBlueWeight {d : ℕ} (h L : ℕ) (q : ℝ)
    (M : Subsets d) (c : Fin d → Bool) (target : Bool) (S : Subsets d) : ℝ :=
  let U := Sᶜ
  if U.card ≤ h ∧ (M ∩ U).card ≤ L ∧ ∀ i ∈ M ∩ U, c i = target then
    (2 : ℝ) ^ (((M ∩ U).card : ℤ) - (L : ℤ)) * q ^ (h - U.card)
  else 0

private lemma redBlueWeight_bounds {d : ℕ} (h L : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (M : Subsets d) (c : Fin d → Bool) (target : Bool) (S : Subsets d) :
    0 ≤ redBlueWeight h L q M c target S ∧ redBlueWeight h L q M c target S ≤ 1 := by
  unfold redBlueWeight
  dsimp only
  split_ifs with hc
  · constructor
    · exact mul_nonneg (zpow_nonneg (by norm_num) _) (pow_nonneg hq0 _)
    · have h1 : (2 : ℝ) ^ (((M ∩ Sᶜ).card : ℤ) - (L : ℤ)) ≤ 1 := by
        have hexp : ((M ∩ Sᶜ).card : ℤ) - (L : ℤ) ≤ 0 := by omega
        calc (2 : ℝ) ^ (((M ∩ Sᶜ).card : ℤ) - (L : ℤ))
            ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hexp
          _ = 1 := zpow_zero _
      have h2 : q ^ (h - Sᶜ.card) ≤ 1 := pow_le_one₀ hq0 hq1
      nlinarith [zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (((M ∩ Sᶜ).card : ℤ) - (L : ℤ)),
        pow_nonneg hq0 (h - Sᶜ.card)]
  · constructor <;> norm_num

/-- The red--blue color-marking cancellation rectangle sampler on `Subsets d × Subsets d`. -/
noncomputable def redBlueLaw (d h L : ℕ) (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    ProbDist (Rectangle (Subsets d) (Subsets d)) :=
  let q := 1 - p
  have hq : 0 ≤ q ∧ q ≤ 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  bindLaw (bernoulliSetLaw (fun _ : Fin d => p) (fun _ => hp)) fun M =>
    bindLaw (ProbDist.uniform : ProbDist (Fin d → Bool)) fun c =>
      (bernoulliSetLaw (redBlueWeight h L q M c false)
        (redBlueWeight_bounds h L hq.1 hq.2 M c false)).prod
      (bernoulliSetLaw (redBlueWeight h L q M c true)
        (redBlueWeight_bounds h L hq.1 hq.2 M c true))

/-- Exact cancellation formula (Eq. `color-exact` in `main.tex`) for the red--blue sampler. -/
theorem redBlueLaw_acceptance {d h L : ℕ} {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1)
    {S T : Subsets d} (hA : Sᶜ.card ≤ h) (hB : Tᶜ.card ≤ h) :
    let q := 1 - p
    acceptance (redBlueLaw d h L p hp) S T =
      (2 : ℝ) ^ (-2 * (L : ℤ)) * q ^ (2 * h - Sᶜ.card - Tᶜ.card) *
        eventProb (bernoulliSetLaw (fun _ : Fin d => p) (fun _ => hp))
          (fun M => Disjoint M (Sᶜ ∩ Tᶜ) ∧ (M ∩ Sᶜ).card ≤ L ∧ (M ∩ Tᶜ).card ≤ L) := by
  classical
  dsimp only
  set q : ℝ := 1 - p
  set A : Subsets d := Sᶜ
  set B : Subsets d := Tᶜ
  unfold redBlueLaw
  rw [acceptance_bindLaw]
  have hinner (M : Subsets d) :
      acceptance
        (bindLaw (ProbDist.uniform : ProbDist (Fin d → Bool)) fun c =>
          (bernoulliSetLaw (redBlueWeight h L q M c false)
            (redBlueWeight_bounds h L (by linarith [hp.2]) (by linarith [hp.1]) M c false)).prod
          (bernoulliSetLaw (redBlueWeight h L q M c true)
            (redBlueWeight_bounds h L (by linarith [hp.2]) (by linarith [hp.1]) M c true))) S T =
        (2 : ℝ) ^ (-2 * (L : ℤ)) * q ^ (2 * h - A.card - B.card) *
          (if Disjoint M (A ∩ B) ∧ (M ∩ A).card ≤ L ∧ (M ∩ B).card ≤ L then 1 else 0) := by
    rw [acceptance_bindLaw]
    simp_rw [acceptance_bernoulliProd]
    by_cases hcond : Disjoint M (A ∩ B) ∧ (M ∩ A).card ≤ L ∧ (M ∩ B).card ≤ L
    · obtain ⟨hdisj, hmA, hmB⟩ := hcond
      have hMA_MB : Disjoint (M ∩ A) (M ∩ B) := by
        rw [Finset.disjoint_left]
        intro i hiA hiB
        rw [Finset.mem_inter] at hiA hiB
        exact Finset.disjoint_left.mp hdisj hiA.1 (Finset.mem_inter.mpr ⟨hiA.2, hiB.2⟩)
      have hprod_c (c : Fin d → Bool) :
          redBlueWeight h L q M c false S * redBlueWeight h L q M c true T =
            ((2 : ℝ) ^ (((M ∩ A).card : ℤ) + ((M ∩ B).card : ℤ) - 2 * (L : ℤ)) *
              q ^ (2 * h - A.card - B.card)) *
            (if (∀ i ∈ M ∩ A, c i = false) ∧ (∀ i ∈ M ∩ B, c i = true) then 1 else 0) := by
        unfold redBlueWeight
        change (if A.card ≤ h ∧ (M ∩ A).card ≤ L ∧ ∀ i ∈ M ∩ A, c i = false then
            (2 : ℝ) ^ (((M ∩ A).card : ℤ) - (L : ℤ)) * q ^ (h - A.card) else 0) *
          (if B.card ≤ h ∧ (M ∩ B).card ≤ L ∧ ∀ i ∈ M ∩ B, c i = true then
            (2 : ℝ) ^ (((M ∩ B).card : ℤ) - (L : ℤ)) * q ^ (h - B.card) else 0) = _
        by_cases hc : (∀ i ∈ M ∩ A, c i = false) ∧ (∀ i ∈ M ∩ B, c i = true)
        · rw [ite_eq_left ⟨hA, hmA, hc.1⟩, ite_eq_left ⟨hB, hmB, hc.2⟩, ite_eq_left hc, mul_one]
          have hpow2 : (2 : ℝ) ^ (((M ∩ A).card : ℤ) - (L : ℤ)) *
              (2 : ℝ) ^ (((M ∩ B).card : ℤ) - (L : ℤ)) =
              (2 : ℝ) ^ (((M ∩ A).card : ℤ) + ((M ∩ B).card : ℤ) - 2 * (L : ℤ)) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1; ring
          have hpowq : q ^ (h - A.card) * q ^ (h - B.card) = q ^ (2 * h - A.card - B.card) := by
            rw [← pow_add]
            congr 1; omega
          calc (2 : ℝ) ^ (((M ∩ A).card : ℤ) - (L : ℤ)) * q ^ (h - A.card) *
                ((2 : ℝ) ^ (((M ∩ B).card : ℤ) - (L : ℤ)) * q ^ (h - B.card))
              = ((2 : ℝ) ^ (((M ∩ A).card : ℤ) - (L : ℤ)) *
                  (2 : ℝ) ^ (((M ∩ B).card : ℤ) - (L : ℤ))) *
                (q ^ (h - A.card) * q ^ (h - B.card)) := by ring
            _ = _ := by rw [hpow2, hpowq]
        · rw [ite_eq_right hc, mul_zero]
          by_cases hcA : ∀ i ∈ M ∩ A, c i = false
          · have hcB : ¬ ∀ i ∈ M ∩ B, c i = true := fun h => hc ⟨hcA, h⟩
            rw [ite_eq_left ⟨hA, hmA, hcA⟩, ite_eq_right (fun h => hcB h.2.2), mul_zero]
          · rw [ite_eq_right (fun h => hcA h.2.2), zero_mul]
      simp_rw [hprod_c]
      have hsum :
          ∑ c : Fin d → Bool, (ProbDist.uniform : ProbDist (Fin d → Bool)).pmf c *
            (((2 : ℝ) ^ (((M ∩ A).card : ℤ) + ((M ∩ B).card : ℤ) - 2 * (L : ℤ)) *
              q ^ (2 * h - A.card - B.card)) *
            (if (∀ i ∈ M ∩ A, c i = false) ∧ (∀ i ∈ M ∩ B, c i = true) then 1 else 0)) =
          ((2 : ℝ) ^ (((M ∩ A).card : ℤ) + ((M ∩ B).card : ℤ) - 2 * (L : ℤ)) *
            q ^ (2 * h - A.card - B.card)) *
          eventProb (ProbDist.uniform : ProbDist (Fin d → Bool))
            (fun c => (∀ i ∈ M ∩ A, c i = false) ∧ (∀ i ∈ M ∩ B, c i = true)) := by
        unfold eventProb
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        by_cases hc : (∀ i ∈ M ∩ A, c i = false) ∧ (∀ i ∈ M ∩ B, c i = true)
        · rw [ite_eq_left hc, ite_eq_left hc]; ring
        · rw [ite_eq_right hc, ite_eq_right hc]; ring
      rw [hsum, color_uniform_disjoint_prob (M ∩ A) (M ∩ B) hMA_MB]
      simp only [hdisj, hmA, hmB, and_self, ↓reduceIte, mul_one]
      have hcancel :
          (2 : ℝ) ^ (((M ∩ A).card : ℤ) + ((M ∩ B).card : ℤ) - 2 * (L : ℤ)) *
            (2 : ℝ) ^ (-((M ∩ A).card + (M ∩ B).card : ℤ)) =
          (2 : ℝ) ^ (-2 * (L : ℤ)) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; ring
      calc (2 : ℝ) ^ (((M ∩ A).card : ℤ) + ((M ∩ B).card : ℤ) - 2 * (L : ℤ)) *
            q ^ (2 * h - A.card - B.card) *
            (2 : ℝ) ^ (-((M ∩ A).card + (M ∩ B).card : ℤ))
          = ((2 : ℝ) ^ (((M ∩ A).card : ℤ) + ((M ∩ B).card : ℤ) - 2 * (L : ℤ)) *
              (2 : ℝ) ^ (-((M ∩ A).card + (M ∩ B).card : ℤ))) *
            q ^ (2 * h - A.card - B.card) := by ring
        _ = _ := by rw [hcancel]
    · simp only [hcond, ↓reduceIte, mul_zero]
      apply Finset.sum_eq_zero
      intro c _
      have hzero : redBlueWeight h L q M c false S * redBlueWeight h L q M c true T = 0 := by
        unfold redBlueWeight
        change (if A.card ≤ h ∧ (M ∩ A).card ≤ L ∧ ∀ i ∈ M ∩ A, c i = false then
            (2 : ℝ) ^ (((M ∩ A).card : ℤ) - (L : ℤ)) * q ^ (h - A.card) else 0) *
          (if B.card ≤ h ∧ (M ∩ B).card ≤ L ∧ ∀ i ∈ M ∩ B, c i = true then
            (2 : ℝ) ^ (((M ∩ B).card : ℤ) - (L : ℤ)) * q ^ (h - B.card) else 0) = 0
        split_ifs with h1 h2
        · exfalso
          apply hcond
          refine ⟨?_, h1.2.1, h2.2.1⟩
          rw [Finset.disjoint_left]
          intro i hiM hiAB
          rw [Finset.mem_inter] at hiAB
          have hf := h1.2.2 i (Finset.mem_inter.mpr ⟨hiM, hiAB.1⟩)
          have ht := h2.2.2 i (Finset.mem_inter.mpr ⟨hiM, hiAB.2⟩)
          rw [hf] at ht
          exact Bool.false_ne_true ht
        · simp
        · simp
        · simp
      rw [hzero, mul_zero]
  trans (∑ M : Subsets d, (bernoulliSetLaw (fun _ : Fin d => p) (fun _ => hp)).pmf M *
      ((2 : ℝ) ^ (-2 * (L : ℤ)) * q ^ (2 * h - A.card - B.card) *
        (if Disjoint M (A ∩ B) ∧ (M ∩ A).card ≤ L ∧ (M ∩ B).card ≤ L then 1 else 0)))
  · exact Finset.sum_congr rfl fun M _ => by rw [hinner M]
  unfold eventProb
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro M _
  by_cases hc : Disjoint M (A ∩ B) ∧ (M ∩ A).card ≤ L ∧ (M ∩ B).card ≤ L
  · simp only [hc, ↓reduceIte, mul_one]; ring
  · simp only [hc, ↓reduceIte, mul_zero]

/-- Conditional Markov bound on `M ∩ A` and `M ∩ B` given `Disjoint M (A ∩ B)`. -/
private lemma mark_good_prob_lower {d h L : ℕ} {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1)
    {A B : Subsets d} (hA : A.card ≤ h) (hB : B.card ≤ h) (hL : 4 * p * (h : ℝ) ≤ (L : ℝ)) :
    (1 / 2 : ℝ) * (1 - p) ^ (A ∩ B).card ≤
      eventProb (bernoulliSetLaw (fun _ : Fin d => p) (fun _ => hp))
        (fun M => Disjoint M (A ∩ B) ∧ (M ∩ A).card ≤ L ∧ (M ∩ B).card ≤ L) := by
  classical
  set P := bernoulliSetLaw (fun _ : Fin d => p) (fun _ => hp)
  set q : ℝ := 1 - p
  let E_disj : Subsets d → Prop := fun M => Disjoint M (A ∩ B)
  let E_good : Subsets d → Prop := fun M => E_disj M ∧ (M ∩ A).card ≤ L ∧ (M ∩ B).card ≤ L
  let E_bad : Subsets d → Prop := fun M => E_disj M ∧ (L < (M ∩ A).card ∨ L < (M ∩ B).card)
  have hsplit : eventProb P E_disj = eventProb P E_good + eventProb P E_bad := by
    unfold eventProb
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro M _
    by_cases hd : E_disj M
    · by_cases hle : (M ∩ A).card ≤ L ∧ (M ∩ B).card ≤ L
      · have hnot : ¬ (L < (M ∩ A).card ∨ L < (M ∩ B).card) := by omega
        simp [E_good, E_bad, hd, hle, hnot]
      · have hgt : L < (M ∩ A).card ∨ L < (M ∩ B).card := by omega
        simp [E_good, E_bad, hd, hle, hgt]
    · simp [E_good, E_bad, hd]
  have hdisj_prob : eventProb P E_disj = q ^ (A ∩ B).card := by
    simpa [P, E_disj, q, Finset.prod_const] using
      eventProb_bernoulliSetLaw_disjoint (fun _ : Fin d => p) (fun _ => hp) (A ∩ B)
  -- Markov on X(M) = (M ∩ (A \ B)).card + (M ∩ (B \ A)).card
  have hmarkov : ((L : ℝ) + 1) * eventProb P E_bad ≤
      ∑ M : Subsets d, P.pmf M *
        (if E_disj M then (((M ∩ (A \ B)).card : ℝ) + ((M ∩ (B \ A)).card : ℝ)) else 0) := by
    unfold eventProb
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro M _
    by_cases hbad : E_bad M
    · have hdisjM : E_disj M := hbad.1
      have hMA_eq : M ∩ A = M ∩ (A \ B) := by
        ext i
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨hiM, hiA⟩
          refine ⟨hiM, hiA, fun hiB => ?_⟩
          exact Finset.disjoint_left.mp hdisjM hiM (Finset.mem_inter.mpr ⟨hiA, hiB⟩)
        · rintro ⟨hiM, hiA, _⟩; exact ⟨hiM, hiA⟩
      have hMB_eq : M ∩ B = M ∩ (B \ A) := by
        ext i
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨hiM, hiB⟩
          refine ⟨hiM, hiB, fun hiA => ?_⟩
          exact Finset.disjoint_left.mp hdisjM hiM (Finset.mem_inter.mpr ⟨hiA, hiB⟩)
        · rintro ⟨hiM, hiB, _⟩; exact ⟨hiM, hiB⟩
      have hge : (L : ℝ) + 1 ≤ ((M ∩ (A \ B)).card : ℝ) + ((M ∩ (B \ A)).card : ℝ) := by
        rw [← hMA_eq, ← hMB_eq]
        have hnat : L + 1 ≤ (M ∩ A).card + (M ∩ B).card := by
          rcases hbad.2 with h1 | h2 <;> omega
        exact_mod_cast hnat
      simp only [hbad, hdisjM, ↓reduceIte, mul_one]
      have := mul_le_mul_of_nonneg_left hge (P.nonneg M)
      linarith
    · simp only [hbad, ↓reduceIte, mul_zero]
      apply mul_nonneg (P.nonneg M)
      split_ifs <;> positivity
  -- Compute expectation of (M ∩ U).card * 1_{E_disj M} for U disjoint from A ∩ B
  have hexp_sdiff (U : Subsets d) (hU : Disjoint U (A ∩ B)) :
      ∑ M : Subsets d, P.pmf M * (if E_disj M then ((M ∩ U).card : ℝ) else 0) =
        p * (U.card : ℝ) * q ^ (A ∩ B).card := by
    have hcard (M : Subsets d) :
        (if E_disj M then ((M ∩ U).card : ℝ) else 0) =
          ∑ i ∈ U, if i ∈ M ∧ E_disj M then (1 : ℝ) else 0 := by
      by_cases hd : E_disj M
      · simp only [hd, ↓reduceIte, and_true]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2
        ext i; simp [and_comm]
      · simp [hd]
    simp_rw [hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm (i : Fin d) (hi : i ∈ U) :
        ∑ M : Subsets d, P.pmf M * (if i ∈ M ∧ E_disj M then (1 : ℝ) else 0) =
          p * q ^ (A ∩ B).card := by
      have hi_not : i ∉ A ∩ B := Finset.disjoint_left.mp hU hi
      simpa [P, E_disj, q, eventProb, Finset.prod_const] using
        eventProb_bernoulliSetLaw_mem_and_disjoint (fun _ : Fin d => p) (fun _ => hp) (A ∩ B) hi_not
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    ring
  have hexp_sum :
      ∑ M : Subsets d, P.pmf M *
        (if E_disj M then (((M ∩ (A \ B)).card : ℝ) + ((M ∩ (B \ A)).card : ℝ)) else 0) =
        p * (((A \ B).card : ℝ) + ((B \ A).card : ℝ)) * q ^ (A ∩ B).card := by
    have hadd : ∀ M : Subsets d,
        P.pmf M * (if E_disj M then (((M ∩ (A \ B)).card : ℝ) + ((M ∩ (B \ A)).card : ℝ)) else 0) =
          P.pmf M * (if E_disj M then ((M ∩ (A \ B)).card : ℝ) else 0) +
          P.pmf M * (if E_disj M then ((M ∩ (B \ A)).card : ℝ) else 0) := by
      intro M; by_cases hd : E_disj M <;> simp [hd, mul_add]
    simp_rw [hadd, Finset.sum_add_distrib]
    have hd1 : Disjoint (A \ B) (A ∩ B) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have hd2 : Disjoint (B \ A) (A ∩ B) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
    rw [hexp_sdiff (A \ B) hd1, hexp_sdiff (B \ A) hd2]
    ring
  have hAB_le : ((A \ B).card : ℝ) + ((B \ A).card : ℝ) ≤ 2 * (h : ℝ) := by
    have h1 : (A \ B).card ≤ h := (Finset.card_le_card Finset.sdiff_subset).trans hA
    have h2 : (B \ A).card ≤ h := (Finset.card_le_card Finset.sdiff_subset).trans hB
    have h1' : ((A \ B).card : ℝ) ≤ h := by exact_mod_cast h1
    have h2' : ((B \ A).card : ℝ) ≤ h := by exact_mod_cast h2
    linarith
  have hq_nonneg : 0 ≤ q ^ (A ∩ B).card := pow_nonneg (by linarith [hp.2]) _
  have hLpos : 0 < (L : ℝ) + 1 := by positivity
  have hbad_le : eventProb P E_bad ≤ (1 / 2 : ℝ) * q ^ (A ∩ B).card := by
    have h1 : ((L : ℝ) + 1) * eventProb P E_bad ≤ 2 * p * (h : ℝ) * q ^ (A ∩ B).card := by
      calc ((L : ℝ) + 1) * eventProb P E_bad
          ≤ p * (((A \ B).card : ℝ) + ((B \ A).card : ℝ)) * q ^ (A ∩ B).card :=
            hexp_sum ▸ hmarkov
        _ ≤ p * (2 * (h : ℝ)) * q ^ (A ∩ B).card := by
            apply mul_le_mul_of_nonneg_right _ hq_nonneg
            exact mul_le_mul_of_nonneg_left hAB_le hp.1
        _ = 2 * p * (h : ℝ) * q ^ (A ∩ B).card := by ring
    have h2 : 2 * p * (h : ℝ) ≤ ((L : ℝ) + 1) * (1 / 2 : ℝ) := by linarith
    have h3 : ((L : ℝ) + 1) * eventProb P E_bad ≤ ((L : ℝ) + 1) * ((1 / 2 : ℝ) * q ^ (A ∩ B).card) := by
      calc ((L : ℝ) + 1) * eventProb P E_bad
          ≤ 2 * p * (h : ℝ) * q ^ (A ∩ B).card := h1
        _ ≤ (((L : ℝ) + 1) * (1 / 2 : ℝ)) * q ^ (A ∩ B).card :=
            mul_le_mul_of_nonneg_right h2 hq_nonneg
        _ = ((L : ℝ) + 1) * ((1 / 2 : ℝ) * q ^ (A ∩ B).card) := by ring
    exact le_of_mul_le_mul_left h3 hLpos
  linarith [hsplit, hdisj_prob, hbad_le]

/-- Explicit non-asymptotic upper bound on `C_a` in Theorem 1 (Eq. `ca-explicit`). -/
theorem lower_layer_explicit {d a b : ℕ} (hab : a < b) (hbd : b ≤ d) :
    let g : ℝ := (b : ℝ) - (a : ℝ)
    let h : ℝ := (d : ℝ) - (a : ℝ)
    let q : ℝ := (4 : ℝ) ^ (-(1 : ℝ) / g)
    let L : ℕ := ⌈4 * (1 - q) * h⌉₊
    lowerLayerCost d a b ≤ 2 + 2 * (L : ℝ) + 2 * h / g ∧
      2 + 2 * (L : ℝ) + 2 * h / g ≤ 4 + (8 * Real.log 4 + 2) * h / g := by
  classical
  dsimp only
  set gN : ℕ := b - a
  set hN : ℕ := d - a
  set g : ℝ := (b : ℝ) - (a : ℝ)
  set h : ℝ := (d : ℝ) - (a : ℝ)
  have hgN_pos : 0 < gN := by omega
  have hhN_pos : 0 < hN := by omega
  have hg_eq : (gN : ℝ) = g := by
    simp only [gN, g]; rw [Nat.cast_sub (le_of_lt hab)]
  have hh_eq : (hN : ℝ) = h := by
    simp only [hN, h]; rw [Nat.cast_sub (le_trans (le_of_lt hab) hbd)]
  have hg_pos : 0 < g := by rw [← hg_eq]; exact_mod_cast hgN_pos
  have hh_pos : 0 < h := by rw [← hh_eq]; exact_mod_cast hhN_pos
  set q : ℝ := (4 : ℝ) ^ (-(1 : ℝ) / g)
  set p : ℝ := 1 - q
  set L : ℕ := ⌈4 * p * h⌉₊
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt_one : q < 1 := by
    rw [show (1 : ℝ) = (4 : ℝ) ^ (0 : ℝ) by norm_num]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (div_neg_of_neg_of_pos (by norm_num) hg_pos)
  have hp_pos : 0 < p := by dsimp [p]; linarith
  have hp_bounds : 0 ≤ p ∧ p ≤ 1 := ⟨hp_pos.le, by dsimp [p]; linarith⟩
  have hq_pow_g : q ^ gN = (1 : ℝ) / 4 := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), hg_eq]
    rw [show -(1 : ℝ) / g * g = -1 by field_simp [hg_pos.ne']]
    rw [Real.rpow_neg_one]; norm_num
  set α : ℝ := (1 / 2 : ℝ) * (2 : ℝ) ^ (-2 * (L : ℤ)) * q ^ hN
  have hα_pos : 0 < α := by
    dsimp [α]
    exact mul_pos (mul_pos (by norm_num) (zpow_pos (by norm_num) _)) (pow_pos hq_pos _)
  have hα_le_one : α ≤ 1 := by
    have h2 : (2 : ℝ) ^ (-2 * (L : ℤ)) ≤ 1 := by
      calc (2 : ℝ) ^ (-2 * (L : ℤ)) ≤ (2 : ℝ) ^ (0 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 1 := zpow_zero _
    have hq1 : q ^ hN ≤ 1 := pow_le_one₀ hq_pos.le hq_lt_one.le
    have hq0 : 0 ≤ q ^ hN := pow_nonneg hq_pos.le _
    have h20 : 0 ≤ (2 : ℝ) ^ (-2 * (L : ℤ)) := zpow_nonneg (by norm_num) _
    dsimp [α]
    nlinarith
  have hcomp_union (S T : Subsets d) : (Sᶜ ∪ Tᶜ).card = d - (S ∩ T).card := by
    rw [← Finset.compl_inter, Finset.card_compl, Fintype.card_fin]
  have hsampler : IsSampler (Layer (d := d) a) (Layer b) (redBlueLaw d hN L p hp_bounds) α := by
    refine ⟨hα_pos, hα_le_one, ?_, ?_⟩
    · intro S T hST
      have hu : (Sᶜ ∪ Tᶜ).card = hN := by rw [hcomp_union, show (S ∩ T).card = a from hST]
      have hA : Sᶜ.card ≤ hN := hu ▸ Finset.card_le_card Finset.subset_union_left
      have hB : Tᶜ.card ≤ hN := hu ▸ Finset.card_le_card Finset.subset_union_right
      rw [redBlueLaw_acceptance hp_bounds hA hB]
      have hqeq : 1 - p = q := by dsimp [p]; ring
      rw [hqeq]
      have hmk := mark_good_prob_lower (L := L) hp_bounds hA hB (by rw [hh_eq]; exact Nat.le_ceil _)
      rw [hqeq] at hmk
      have hfac : 0 ≤ (2 : ℝ) ^ (-2 * (L : ℤ)) * q ^ (2 * hN - Sᶜ.card - Tᶜ.card) :=
        mul_nonneg (zpow_nonneg (by norm_num) _) (pow_nonneg hq_pos.le _)
      have hge := mul_le_mul_of_nonneg_left hmk hfac
      have hexp : (2 * hN - Sᶜ.card - Tᶜ.card) + (Sᶜ ∩ Tᶜ).card = hN := by
        have hincl := Finset.card_union_add_card_inter Sᶜ Tᶜ
        omega
      calc α = (2 : ℝ) ^ (-2 * (L : ℤ)) * q ^ (2 * hN - Sᶜ.card - Tᶜ.card) *
              ((1 / 2 : ℝ) * q ^ (Sᶜ ∩ Tᶜ).card) := by
            dsimp [α]
            rw [show (2 : ℝ) ^ (-2 * (L : ℤ)) * q ^ (2 * hN - Sᶜ.card - Tᶜ.card) *
                ((1 / 2 : ℝ) * q ^ (Sᶜ ∩ Tᶜ).card) =
              (1 / 2 : ℝ) * (2 : ℝ) ^ (-2 * (L : ℤ)) *
                (q ^ (2 * hN - Sᶜ.card - Tᶜ.card) * q ^ (Sᶜ ∩ Tᶜ).card) by ring]
            rw [← pow_add, hexp]
        _ ≤ _ := hge
    · intro S T hST
      have hu : (Sᶜ ∪ Tᶜ).card = hN - gN := by
        rw [hcomp_union, show (S ∩ T).card = b from hST]; omega
      have hA : Sᶜ.card ≤ hN := by
        have := Finset.card_le_card (Finset.subset_union_left (s₁ := Sᶜ) (s₂ := Tᶜ))
        omega
      have hB : Tᶜ.card ≤ hN := by
        have := Finset.card_le_card (Finset.subset_union_right (s₁ := Sᶜ) (s₂ := Tᶜ))
        omega
      rw [redBlueLaw_acceptance hp_bounds hA hB]
      have hqeq : 1 - p = q := by dsimp [p]; ring
      rw [hqeq]
      have hle_disj :
          eventProb (bernoulliSetLaw (fun _ : Fin d => p) (fun _ => hp_bounds))
            (fun M => Disjoint M (Sᶜ ∩ Tᶜ) ∧ (M ∩ Sᶜ).card ≤ L ∧ (M ∩ Tᶜ).card ≤ L) ≤
          q ^ (Sᶜ ∩ Tᶜ).card := by
        have hsub :
            eventProb (bernoulliSetLaw (fun _ : Fin d => p) (fun _ => hp_bounds))
              (fun M => Disjoint M (Sᶜ ∩ Tᶜ) ∧ (M ∩ Sᶜ).card ≤ L ∧ (M ∩ Tᶜ).card ≤ L) ≤
            eventProb (bernoulliSetLaw (fun _ : Fin d => p) (fun _ => hp_bounds))
              (fun M => Disjoint M (Sᶜ ∩ Tᶜ)) := by
          unfold eventProb
          apply Finset.sum_le_sum
          intro M _
          apply mul_le_mul_of_nonneg_left _ ((bernoulliSetLaw _ _).nonneg M)
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd h1.1 h2
          · norm_num
          · exact le_rfl
        exact hsub.trans_eq (by
          simpa [hqeq, Finset.prod_const] using
            eventProb_bernoulliSetLaw_disjoint (fun _ : Fin d => p) (fun _ => hp_bounds) (Sᶜ ∩ Tᶜ))
      have hfac : 0 ≤ (2 : ℝ) ^ (-2 * (L : ℤ)) * q ^ (2 * hN - Sᶜ.card - Tᶜ.card) :=
        mul_nonneg (zpow_nonneg (by norm_num) _) (pow_nonneg hq_pos.le _)
      have hle := mul_le_mul_of_nonneg_left hle_disj hfac
      have hexp : (2 * hN - Sᶜ.card - Tᶜ.card) + (Sᶜ ∩ Tᶜ).card = hN + gN := by
        have hincl := Finset.card_union_add_card_inter Sᶜ Tᶜ
        omega
      calc (2 : ℝ) ^ (-2 * (L : ℤ)) * q ^ (2 * hN - Sᶜ.card - Tᶜ.card) *
            eventProb (bernoulliSetLaw (fun _ : Fin d => p) (fun _ => hp_bounds))
              (fun M => Disjoint M (Sᶜ ∩ Tᶜ) ∧ (M ∩ Sᶜ).card ≤ L ∧ (M ∩ Tᶜ).card ≤ L)
          ≤ (2 : ℝ) ^ (-2 * (L : ℤ)) * q ^ (2 * hN - Sᶜ.card - Tᶜ.card) * q ^ (Sᶜ ∩ Tᶜ).card := hle
        _ = (2 : ℝ) ^ (-2 * (L : ℤ)) * (q ^ (2 * hN - Sᶜ.card - Tᶜ.card) * q ^ (Sᶜ ∩ Tᶜ).card) := by ring
        _ = (2 : ℝ) ^ (-2 * (L : ℤ)) * q ^ (hN + gN) := by rw [← pow_add, hexp]
        _ = (2 : ℝ) ^ (-2 * (L : ℤ)) * (q ^ hN * q ^ gN) := by rw [pow_add]
        _ = α / 2 := by rw [hq_pow_g]; dsimp [α]; ring
  have hcost : thresholdCost α = 2 + 2 * (L : ℝ) + 2 * h / g := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hinv_alpha : (1 : ℝ) / α = 2 * (2 : ℝ) ^ (2 * (L : ℤ)) * ((4 : ℝ) ^ (h / g)) := by
      dsimp [α, q]
      have hqinv : ((4 : ℝ) ^ (-(1 : ℝ) / g)) ^ hN = ((4 : ℝ) ^ (h / g))⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), hh_eq]
        rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
        congr 1; ring
      rw [hqinv, show (-2 * (L : ℤ)) = -(2 * (L : ℤ)) by ring, zpow_neg]
      have h2L : ((2 : ℝ) ^ (2 * (L : ℤ))) ≠ 0 := by positivity
      have h4hg : (4 : ℝ) ^ (h / g) ≠ 0 := by positivity
      field_simp [h2L, h4hg]
    unfold thresholdCost log2
    rw [hinv_alpha]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
      Real.log_zpow, Real.log_rpow (by norm_num : (0 : ℝ) < 4), hlog4]
    push_cast
    field_simp [hlog2_pos.ne']
    ring
  constructor
  · exact hcost ▸ rectangleCost_le hsampler
  · have hL_lt : (L : ℝ) < 4 * p * h + 1 := Nat.ceil_lt_add_one (by positivity)
    have hp_le : p ≤ Real.log 4 / g := by
      dsimp [p, q]
      have h1 : Real.exp (-(Real.log 4 / g)) = (4 : ℝ) ^ (-(1 : ℝ) / g) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
        congr 1; ring
      rw [← h1]
      linarith [Real.add_one_le_exp (-(Real.log 4 / g))]
    have h4ph : 4 * p * h ≤ 4 * (Real.log 4 / g) * h := by
      have := mul_le_mul_of_nonneg_right hp_le hh_pos.le
      linarith
    have hbound : 2 + 2 * (L : ℝ) + 2 * h / g ≤ 4 + (8 * Real.log 4 + 2) * h / g := by
      have h1 : 4 * (Real.log 4 / g) * h = (4 * Real.log 4) * h / g := by ring
      have h2 : (8 * Real.log 4 + 2) * h / g = 2 * ((4 * Real.log 4) * h / g) + 2 * h / g := by ring
      linarith
    exact hbound

end RedBlueSampler

/-! ### Part 2: Unique-Disjointness (`UDISJ_n`) and Lower Bounds for `C_a` and `C_b` -/

/-- Unique Disjointness promise problem on `Subsets n × Subsets n`. -/
def udisjYes (n : ℕ) (S T : Subsets n) : Prop := (S ∩ T).card = 0
def udisjNo (n : ℕ) (S T : Subsets n) : Prop := (S ∩ T).card = 1

/-- Explicit Göös--Watson (2016) hypothesis: `SBP(UDISJ_n) ≥ c₀ n` for all `n ≥ 1`. -/
def GoosWatsonBound (c0 : ℝ) : Prop :=
  0 < c0 ∧ ∀ n : ℕ, 1 ≤ n → c0 * (n : ℝ) ≤ sbpCost (udisjYes n) (udisjNo n)

theorem udisj_rectangleCost_lower {c0 : ℝ} (hGW : GoosWatsonBound c0) {n : ℕ} (hn : 1 ≤ n) :
    (c0 / 2) * (n : ℝ) ≤ rectangleCost (udisjYes n) (udisjNo n) := by
  have hne : ∃ S T : Subsets n, udisjYes n S T := ⟨∅, ∅, by simp [udisjYes]⟩
  have hdisj : ∀ S T : Subsets n, udisjYes n S T → ¬ udisjNo n S T := by
    intro S T h1 h2; rw [udisjYes] at h1; rw [udisjNo] at h2; omega
  have hge1 : 1 ≤ rectangleCost (udisjYes n) (udisjNo n) :=
    rectangleCost_ge_one (udisjYes n) (udisjNo n) hne hdisj
  have heq := (rectangle_sbp_equivalence (udisjYes n) (udisjNo n) hne hdisj).1
  have hsbp := hGW.2 n hn
  by_cases hc : 2 ≤ c0 * (n : ℝ)
  · linarith
  · linarith

/-- Lower bound on `C_a` in Theorem 1: `C_a ≥ (c₀ / 4) * (h / g)`. -/
theorem lower_layer_lower_bound {c0 : ℝ} (hGW : GoosWatsonBound c0)
    {d a b : ℕ} (hab : a < b) (hbd : b ≤ d) :
    let g : ℝ := (b : ℝ) - (a : ℝ)
    let h : ℝ := (d : ℝ) - (a : ℝ)
    (c0 / 4) * (h / g) ≤ lowerLayerCost d a b := by
  classical
  dsimp only
  set gN : ℕ := b - a
  set hN : ℕ := d - a
  set n : ℕ := hN / gN
  have hgN : 0 < gN := by omega
  have hn_ge1 : 1 ≤ n := Nat.div_pos (by omega) hgN
  have hbudget : a + n * gN ≤ d := by
    have h1 : n * gN ≤ hN := Nat.div_mul_le_self hN gN
    omega
  -- Map `x : Subsets n` to `P_0 ∪ ⋃_{j ∈ x} B_j` inside `Fin d`
  let φ : Subsets n → Subsets d := fun x =>
    Finset.univ.filter fun i : Fin d =>
      i.val < a ∨ (a ≤ i.val ∧ i.val < a + n * gN ∧
        ∃ hj : (i.val - a) / gN < n, (⟨(i.val - a) / gN, hj⟩ : Fin n) ∈ x)
  have hinter (x y : Subsets n) : (φ x ∩ φ y).card = a + gN * (x ∩ y).card := by
    have hset : φ x ∩ φ y =
        (Finset.univ.filter fun i : Fin d => i.val < a) ∪
        (Finset.univ.filter fun i : Fin d =>
          a ≤ i.val ∧ i.val < a + n * gN ∧
            ∃ hj : (i.val - a) / gN < n, (⟨(i.val - a) / gN, hj⟩ : Fin n) ∈ x ∩ y) := by
      ext i
      simp only [φ, Finset.mem_inter, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨h1 | ⟨ha1, hb1, hj1, hx1⟩, h2 | ⟨_, _, _, hy1⟩⟩
        · exact Or.inl h1
        · exact Or.inl h1
        · exact Or.inl h2
        · exact Or.inr ⟨ha1, hb1, hj1, hx1, hy1⟩
      · rintro (h1 | ⟨ha1, hb1, hj1, hx1, hy1⟩)
        · exact ⟨Or.inl h1, Or.inl h1⟩
        · exact ⟨Or.inr ⟨ha1, hb1, hj1, hx1⟩, Or.inr ⟨ha1, hb1, hj1, hy1⟩⟩
    rw [hset, Finset.card_union_of_disjoint]
    · -- Card of P_0 is a
      have hP0 : (Finset.univ.filter fun i : Fin d => i.val < a).card = a := by
        trans (Finset.range a).card
        · refine Finset.card_bij (fun (i : Fin d) _ => i.val) ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_range.mpr hi
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro k hk
            rw [Finset.mem_range] at hk
            exact ⟨⟨k, by omega⟩, by simp [hk], rfl⟩
        · exact Finset.card_range a
      -- Card of blocks is gN * (x ∩ y).card
      have hB : (Finset.univ.filter fun i : Fin d =>
          a ≤ i.val ∧ i.val < a + n * gN ∧
            ∃ hj : (i.val - a) / gN < n, (⟨(i.val - a) / gN, hj⟩ : Fin n) ∈ x ∩ y).card =
          gN * (x ∩ y).card := by
        rw [show gN * (x ∩ y).card = (x ∩ y).card * gN from mul_comm _ _]
        have hcard_prod : ((x ∩ y) ×ˢ Finset.range gN).card = (x ∩ y).card * gN := by
          rw [Finset.card_product, Finset.card_range]
        rw [← hcard_prod]
        refine Finset.card_bij
          (fun (i : Fin d) (hi : _) =>
            let hmem := (Finset.mem_filter.mp hi).2
            (⟨(i.val - a) / gN, hmem.2.2.choose⟩, (i.val - a) % gN))
          ?_ ?_ ?_
        · intro i hi
          have hmem := (Finset.mem_filter.mp hi).2
          rw [Finset.mem_product, Finset.mem_range]
          exact ⟨hmem.2.2.choose_spec, Nat.mod_lt _ hgN⟩
        · intro i₁ hi₁ i₂ hi₂ heq
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          have hq : (i₁.val - a) / gN = (i₂.val - a) / gN := by
            have := congrArg (fun p : Fin n × ℕ => p.1.val) heq
            exact this
          have hr : (i₁.val - a) % gN = (i₂.val - a) % gN := congrArg Prod.snd heq
          have hsub : i₁.val - a = i₂.val - a := by
            have hd1 := Nat.div_add_mod (i₁.val - a) gN
            have hd2 := Nat.div_add_mod (i₂.val - a) gN
            rw [hq, hr] at hd1
            omega
          exact Fin.ext (by omega)
        · intro jr hjr
          rw [Finset.mem_product, Finset.mem_range] at hjr
          rcases jr with ⟨j, r⟩
          obtain ⟨hjxy, hrg⟩ := hjr
          have hval_lt : a + j.val * gN + r < a + n * gN := by
            have : (j.val + 1) * gN ≤ n * gN := Nat.mul_le_mul_right gN j.isLt
            nlinarith
          let i : Fin d := ⟨a + j.val * gN + r, by omega⟩
          have hdiv : (i.val - a) / gN = j.val := by
            have hsub : i.val - a = r + gN * j.val := by simp only [i]; ring_nf; omega
            rw [hsub, Nat.add_mul_div_left _ _ hgN, Nat.div_eq_of_lt hrg, zero_add]
          have hmod : (i.val - a) % gN = r := by
            have hsub : i.val - a = r + gN * j.val := by simp only [i]; ring_nf; omega
            rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrg]
          refine ⟨i, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by dsimp [i]; omega, hval_lt, by rw [hdiv]; exact j.isLt, ?_⟩
            convert hjxy using 1
            exact Fin.ext hdiv
          · apply Prod.ext
            · exact Fin.ext hdiv
            · exact hmod
      rw [hP0, hB]
    · rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
  have hpull : rectangleCost (udisjYes n) (udisjNo n) ≤ lowerLayerCost d a b := by
    apply rectangleCost_pullback φ φ
    · intro x y hxy
      change (φ x ∩ φ y).card = a
      rw [hinter, hxy]; simp
    · intro x y hxy
      change (φ x ∩ φ y).card = b
      rw [hinter, hxy]; omega
    · exact ⟨∅, ∅, by simp [udisjYes]⟩
    · intro S T h1 h2; rw [Layer] at h1 h2; omega
  have hlb := udisj_rectangleCost_lower hGW hn_ge1
  have hn_half : ((d : ℝ) - a) / (2 * ((b : ℝ) - a)) ≤ (n : ℝ) := by
    have hgR : 0 < (b : ℝ) - a := sub_pos.mpr (by exact_mod_cast hab)
    rw [div_le_iff₀ (by positivity)]
    have hnat : hN < (n + 1) * gN := by
      have h1 : hN < n * gN + gN := Nat.lt_div_mul_add hgN
      linarith
    have hnat2 : hN ≤ 2 * n * gN := by
      have : n + 1 ≤ 2 * n := by omega
      nlinarith
    have hR : (hN : ℝ) ≤ 2 * (n : ℝ) * (gN : ℝ) := by exact_mod_cast hnat2
    rw [Nat.cast_sub (le_trans (le_of_lt hab) hbd), Nat.cast_sub (le_of_lt hab)] at hR
    linarith
  have hgR : 0 < (b : ℝ) - a := sub_pos.mpr (by exact_mod_cast hab)
  calc (c0 / 4) * (((d : ℝ) - a) / ((b : ℝ) - a))
      = (c0 / 2) * (((d : ℝ) - a) / (2 * ((b : ℝ) - a))) := by field_simp [hgR.ne']; ring
    _ ≤ (c0 / 2) * (n : ℝ) := mul_le_mul_of_nonneg_left hn_half (by linarith [hGW.1])
    _ ≤ rectangleCost (udisjYes n) (udisjNo n) := hlb
    _ ≤ lowerLayerCost d a b := hpull

/-- Block-encoded `UDISJ_{mk}` embedding for `C_b` (Eq. `block-budget` in `main.tex`). -/
theorem upper_layer_block_embedding {c0 : ℝ} (hGW : GoosWatsonBound c0)
    {d a b m k : ℕ} (hab : a < b) (hbd : b ≤ d) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hmb : m * (b - a) ≤ b) (hbudget : m * (b - a) * (2 ^ k - 1) ≤ d - b) :
    (c0 / 2) * ((m * k : ℕ) : ℝ) ≤ upperLayerCost d a b := by
  classical
  set gN : ℕ := b - a
  have hgN : 0 < gN := by omega
  have htot : (b - m * gN) + m * (2 ^ k) * gN ≤ d := by
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have hexp : m * (2 ^ k) * gN = m * gN + m * gN * (2 ^ k - 1) := by
      have : m * gN * (2 ^ k - 1) + m * gN = m * gN * (2 ^ k) := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel h2k]
      linarith
    omega
  -- Equivalence `Fin (m * k) ≃ Fin m × Fin k`
  let eMK : Fin (m * k) ≃ Fin m × Fin k := finProdFinEquiv.symm
  -- Equivalence `Subsets k ≃ Fin (2 ^ k)`
  let eSub : Subsets k ≃ Fin (2 ^ k) :=
    Fintype.equivFinOfCardEq (by simp [Subsets, Fintype.card_finset, Fintype.card_fin])
  -- Coordinate injection `(Fin (b - m*gN)) ⊕ (Fin m × Fin (2^k) × Fin gN) ↪ Fin d`
  let idxP0 (t : Fin (b - m * gN)) : Fin d := ⟨t.val, by omega⟩
  let idxBlk (j : Fin m) (w : Subsets k) (r : Fin gN) : Fin d :=
    ⟨(b - m * gN) + (j.val * 2 ^ k + (eSub w).val) * gN + r.val, by
      have h1 : j.val * 2 ^ k + (eSub w).val < m * 2 ^ k := by
        have h2 : (j.val + 1) * 2 ^ k ≤ m * 2 ^ k := Nat.mul_le_mul_right _ j.isLt
        have h3 : (eSub w).val < 2 ^ k := (eSub w).isLt
        nlinarith
      have h4 : (j.val * 2 ^ k + (eSub w).val + 1) * gN ≤ m * 2 ^ k * gN :=
        Nat.mul_le_mul_right _ h1
      nlinarith [r.isLt]⟩
  have hP0_inj : Function.Injective idxP0 := fun t₁ t₂ h => Fin.ext (congrArg (Fin.val : Fin d → ℕ) h)
  have hBlk_inj : Function.Injective (fun p : Fin m × Subsets k × Fin gN => idxBlk p.1 p.2.1 p.2.2) := by
    rintro ⟨j₁, w₁, r₁⟩ ⟨j₂, w₂, r₂⟩ h
    have hv : (j₁.val * 2 ^ k + (eSub w₁).val) * gN + r₁.val =
        (j₂.val * 2 ^ k + (eSub w₂).val) * gN + r₂.val := by
      have := congrArg Fin.val h
      dsimp [idxBlk] at this
      omega
    have hr : r₁.val = r₂.val := by
      have h1 := congrArg (· % gN) hv
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt r₁.isLt, Nat.mod_eq_of_lt r₂.isLt] at h1
      exact h1
    have hq : j₁.val * 2 ^ k + (eSub w₁).val = j₂.val * 2 ^ k + (eSub w₂).val := by
      have : (j₁.val * 2 ^ k + (eSub w₁).val) * gN = (j₂.val * 2 ^ k + (eSub w₂).val) * gN := by omega
      exact Nat.eq_of_mul_eq_mul_right hgN this
    have hw : (eSub w₁).val = (eSub w₂).val := by
      have h1 := congrArg (· % (2 ^ k)) hq
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (eSub w₁).isLt, Nat.mod_eq_of_lt (eSub w₂).isLt] at h1
      exact h1
    have hj : j₁.val = j₂.val := by
      have h2k : 0 < 2 ^ k := by positivity
      have : j₁.val * 2 ^ k = j₂.val * 2 ^ k := by omega
      exact Nat.eq_of_mul_eq_mul_right h2k this
    exact Prod.ext (Fin.ext hj) (Prod.ext (eSub.injective (Fin.ext hw)) (Fin.ext hr))
  have hP0_disj_Blk (t : Fin (b - m * gN)) (j : Fin m) (w : Subsets k) (r : Fin gN) :
      idxP0 t ≠ idxBlk j w r := by
    intro h
    have := congrArg Fin.val h
    dsimp [idxP0, idxBlk] at this
    omega
  -- Block slice of `x : Subsets (m * k)` at `j : Fin m`
  let slice (x : Subsets (m * k)) (j : Fin m) : Subsets k :=
    Finset.univ.filter fun l : Fin k => eMK.symm (j, l) ∈ x
  let P0 : Subsets d := Finset.univ.image idxP0
  let B (j : Fin m) (w : Subsets k) : Subsets d := Finset.univ.image (fun r : Fin gN => idxBlk j w r)
  let φ : Subsets (m * k) → Subsets d := fun x =>
    P0 ∪ Finset.univ.biUnion (fun j : Fin m => B j (slice x j))
  let ψ : Subsets (m * k) → Subsets d := fun y =>
    P0 ∪ Finset.univ.biUnion (fun j : Fin m =>
      (Finset.univ.filter (fun w : Subsets k => Disjoint w (slice y j))).biUnion (fun w => B j w))
  have hB_card (j : Fin m) (w : Subsets k) : (B j w).card = gN := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro r₁ r₂ h
      have := hBlk_inj (a₁ := (j, w, r₁)) (a₂ := (j, w, r₂)) h
      exact (Prod.mk.inj (Prod.mk.inj this).2).2
  have hP0_card : P0.card = b - m * gN := by
    rw [Finset.card_image_of_injective _ hP0_inj]; simp
  have hB_disj {j₁ j₂ : Fin m} {w₁ w₂ : Subsets k} (hne : (j₁, w₁) ≠ (j₂, w₂)) :
      Disjoint (B j₁ w₁) (B j₂ w₂) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_image] at hi1 hi2
    obtain ⟨r₁, _, rfl⟩ := hi1
    obtain ⟨r₂, _, hEq⟩ := hi2
    have := hBlk_inj (a₁ := (j₁, w₁, r₁)) (a₂ := (j₂, w₂, r₂)) hEq.symm
    have h1 := (Prod.mk.inj this).1
    have h2 := (Prod.mk.inj (Prod.mk.inj this).2).1
    exact hne (Prod.ext h1 h2)
  have hP0_disj_B (j : Fin m) (w : Subsets k) : Disjoint P0 (B j w) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_image] at hi1 hi2
    obtain ⟨t, _, rfl⟩ := hi1
    obtain ⟨r, _, hEq⟩ := hi2
    exact hP0_disj_Blk t j w r hEq.symm
  have hinter (x y : Subsets (m * k)) :
      (φ x ∩ ψ y).card =
        (b - m * gN) + gN * (Finset.univ.filter fun j : Fin m => Disjoint (slice x j) (slice y j)).card := by
    have heq : φ x ∩ ψ y =
        P0 ∪ (Finset.univ.filter fun j : Fin m => Disjoint (slice x j) (slice y j)).biUnion
          (fun j => B j (slice x j)) := by
      ext i
      simp only [φ, ψ, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1 | ⟨j, hi⟩, h2 | ⟨j', w', hdisj', hi'⟩⟩
        · exact Or.inl h1
        · exact Or.inl h1
        · exact Or.inl h2
        · have heq_jw : (j, slice x j) = (j', w') := by
            by_contra hne
            exact Finset.disjoint_left.mp (hB_disj hne) hi hi'
          have hj : j = j' := congrArg Prod.fst heq_jw
          have hw : slice x j = w' := congrArg Prod.snd heq_jw
          exact Or.inr ⟨j, by rw [hw, hj]; exact hdisj', hi⟩
      · rintro (h1 | ⟨j, hdisj, hi⟩)
        · exact ⟨Or.inl h1, Or.inl h1⟩
        · exact ⟨Or.inr ⟨j, hi⟩, Or.inr ⟨j, slice x j, hdisj, hi⟩⟩
    rw [heq, Finset.card_union_of_disjoint]
    · rw [hP0_card, Finset.card_biUnion]
      · simp_rw [hB_card, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro j₁ _ j₂ _ hne
        exact hB_disj (fun h => hne (congrArg Prod.fst h))
    · rw [Finset.disjoint_biUnion_right]
      intro j _; exact hP0_disj_B j (slice x j)
  have hpull : rectangleCost (udisjYes (m * k)) (udisjNo (m * k)) ≤ upperLayerCost d a b := by
    apply rectangleCost_pullback φ ψ
    · intro x y hxy
      change (φ x ∩ ψ y).card = b
      rw [hinter]
      have hall : Finset.univ.filter (fun j : Fin m => Disjoint (slice x j) (slice y j)) = Finset.univ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [Finset.disjoint_left]
        intro l hlx hly
        simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and] at hlx hly
        have hmem : eMK.symm (j, l) ∈ x ∩ y := Finset.mem_inter.mpr ⟨hlx, hly⟩
        rw [Finset.card_eq_zero.mp hxy] at hmem
        exact Finset.notMem_empty _ hmem
      rw [hall, Finset.card_univ, Fintype.card_fin, mul_comm gN m]
      omega
    · intro x y hxy
      change (φ x ∩ ψ y).card = a
      rw [hinter]
      obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp hxy
      let j₀ := (eMK p₀).1
      let l₀ := (eMK p₀).2
      have hfilt : Finset.univ.filter (fun j : Fin m => Disjoint (slice x j) (slice y j)) =
          Finset.univ.erase j₀ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        constructor
        · intro hdisj hj
          subst hj
          have hp₀_mem : p₀ ∈ x ∩ y := by rw [hp₀]; exact Finset.mem_singleton_self p₀
          rw [Finset.mem_inter] at hp₀_mem
          have hl₀x : l₀ ∈ slice x j₀ := by
            simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and]
            change eMK.symm (eMK p₀) ∈ x
            rw [Equiv.symm_apply_apply]
            exact hp₀_mem.1
          have hl₀y : l₀ ∈ slice y j₀ := by
            simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and]
            change eMK.symm (eMK p₀) ∈ y
            rw [Equiv.symm_apply_apply]
            exact hp₀_mem.2
          exact Finset.disjoint_left.mp hdisj hl₀x hl₀y
        · intro hjne
          rw [Finset.disjoint_left]
          intro l hlx hly
          simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and] at hlx hly
          have hmem : eMK.symm (j, l) ∈ x ∩ y := Finset.mem_inter.mpr ⟨hlx, hly⟩
          rw [hp₀, Finset.mem_singleton] at hmem
          have := congrArg (fun p => (eMK p).1) hmem
          simp only [Equiv.apply_symm_apply] at this
          exact hjne this
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
      have hgm : gN * (m - 1) = m * gN - gN := by
        rw [Nat.mul_sub_left_distrib, mul_one, mul_comm]
      have hge : gN ≤ m * gN := Nat.le_mul_of_pos_left gN hm
      rw [hgm]
      omega
    · exact ⟨∅, ∅, by simp [udisjYes]⟩
    · intro S T h1 h2; rw [Layer] at h1 h2; omega
  have hmk_ge1 : 1 ≤ m * k := by nlinarith
  exact (udisj_rectangleCost_lower hGW hmk_ge1).trans hpull

/-- Lower bound on `C_b` across both sparse (`d ≥ 2b`) and dense (`b ≤ d < 2b`) regimes in Theorem 1. -/
theorem upper_layer_lower_bound {c0 : ℝ} (hGW : GoosWatsonBound c0)
    {d a b : ℕ} (hab : a < b) (hbd : b ≤ d) :
    let g : ℝ := (b : ℝ) - (a : ℝ)
    let cb : ℝ := min (min (1 / 2) (c0 / 16))
      (min (c0 * Real.log 2 / 8) (1 / (1 + 1 / Real.log 2)))
    0 < cb ∧ cb * (1 + (b : ℝ) / g * log2 ((d : ℝ) / b)) ≤ upperLayerCost d a b := by
  dsimp only
  set gN : ℕ := b - a
  set g : ℝ := (b : ℝ) - (a : ℝ)
  set cb : ℝ := min (min (1 / 2) (c0 / 16))
    (min (c0 * Real.log 2 / 8) (1 / (1 + 1 / Real.log 2)))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcb_pos : 0 < cb := by
    dsimp [cb]
    have hc0 := hGW.1
    have h1 : 0 < c0 / 16 := by linarith
    have h2 : 0 < c0 * Real.log 2 / 8 := by positivity
    have h3 : 0 < 1 / (1 + 1 / Real.log 2) := by positivity
    exact lt_min (lt_min (by norm_num) h1) (lt_min h2 h3)
  refine ⟨hcb_pos, ?_⟩
  have hgN : 0 < gN := by omega
  have hg_eq : (gN : ℝ) = g := by simp only [gN, g]; rw [Nat.cast_sub (le_of_lt hab)]
  have hg_pos : 0 < g := by rw [← hg_eq]; exact_mod_cast hgN
  have hb_pos : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hne : ∃ S T : Subsets d, Layer (d := d) b S T := by
    let S : Subsets d := Finset.univ.filter (fun i : Fin d => i.val < b)
    refine ⟨S, S, ?_⟩
    rw [Layer, Finset.inter_self, ← Finset.card_range b]
    refine Finset.card_bij (fun (i : Fin d) _ => i.val) ?_ ?_ ?_
    · intro i hi; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨⟨k, by omega⟩, by simp [S, hk], rfl⟩
  have hdisj : ∀ S T : Subsets d, Layer (d := d) b S T → ¬ Layer a S T := by
    intro S T h1 h2; rw [Layer] at h1 h2; omega
  have hge1 : 1 ≤ upperLayerCost d a b := rectangleCost_ge_one (Layer b) (Layer a) hne hdisj
  have hcb_le_half : cb ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  by_cases hsparse : 2 * b ≤ d
  · -- Sparse regime: d ≥ 2b
    set m : ℕ := b / gN
    set k : ℕ := Nat.log 2 (d / b)
    have hm1 : 1 ≤ m := Nat.div_pos (by omega) hgN
    have hdb2 : 2 ≤ d / b := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hk1 : 1 ≤ k := Nat.le_log_of_pow_le (by norm_num) (by simpa using hdb2)
    have hmb : m * gN ≤ b := Nat.div_mul_le_self b gN
    have h2k_le : 2 ^ k ≤ d / b := Nat.pow_log_le_self 2 (by omega)
    have h2k_mul : b * 2 ^ k ≤ d := by
      have h1 : 2 ^ k * b ≤ d := (Nat.le_div_iff_mul_le (show 0 < b by omega)).mp h2k_le
      linarith
    have hbudget : m * gN * (2 ^ k - 1) ≤ d - b := by
      have h1 : m * gN * (2 ^ k - 1) ≤ b * (2 ^ k - 1) := Nat.mul_le_mul_right _ hmb
      have h2 : b * (2 ^ k - 1) = b * 2 ^ k - b := by rw [Nat.mul_sub_left_distrib, mul_one]
      omega
    have hemb := upper_layer_block_embedding hGW hab hbd hm1 hk1 hmb hbudget
    have hm_half : (b : ℝ) / (2 * g) ≤ (m : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h1' : b < m * gN + gN := Nat.lt_div_mul_add hgN
      have h1 : b < (m + 1) * gN := by linarith
      have h2 : b ≤ 2 * m * gN := by
        have : (m + 1) * gN ≤ 2 * m * gN := Nat.mul_le_mul_right gN (by omega)
        omega
      have hR : (b : ℝ) ≤ 2 * (m : ℝ) * (gN : ℝ) := by exact_mod_cast h2
      rw [hg_eq] at hR; linarith
    have hk_half : log2 ((d : ℝ) / b) / 2 ≤ (k : ℝ) := by
      have hlt : d / b < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (d / b)
      have hlt' : (d : ℝ) / b < (2 : ℝ) ^ (k + 1) := by
        have hnat : d < 2 ^ (k + 1) * b := by
          have := Nat.lt_div_mul_add (a := d) (show 0 < b by omega)
          have hle : d / b + 1 ≤ 2 ^ (k + 1) := hlt
          nlinarith
        rw [div_lt_iff₀ hb_pos]
        exact_mod_cast hnat
      have hlog_lt : log2 ((d : ℝ) / b) < (k : ℝ) + 1 := by
        unfold log2
        rw [div_lt_iff₀ hlog2]
        have := Real.log_lt_log (div_pos hd_pos hb_pos) hlt'
        rw [Real.log_pow] at this
        push_cast at this
        linarith
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
    have hlog_nonneg : 0 ≤ log2 ((d : ℝ) / b) := by
      unfold log2
      exact div_nonneg (Real.log_nonneg ((one_le_div hb_pos).mpr (by exact_mod_cast hbd))) hlog2.le
    have hmk_lb : (c0 / 8) * ((b : ℝ) / g * log2 ((d : ℝ) / b)) ≤ upperLayerCost d a b := by
      have hprod : ((b : ℝ) / (2 * g)) * (log2 ((d : ℝ) / b) / 2) ≤ (m : ℝ) * (k : ℝ) :=
        mul_le_mul hm_half hk_half (by positivity) (by positivity)
      calc (c0 / 8) * ((b : ℝ) / g * log2 ((d : ℝ) / b))
          = (c0 / 2) * (((b : ℝ) / (2 * g)) * (log2 ((d : ℝ) / b) / 2)) := by field_simp [hg_pos.ne']; ring
        _ ≤ (c0 / 2) * ((m : ℝ) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod (by linarith [hGW.1])
        _ = (c0 / 2) * ((m * k : ℕ) : ℝ) := by push_cast; ring
        _ ≤ upperLayerCost d a b := hemb
    have hcb_le_c0 : cb ≤ c0 / 16 := (min_le_left _ _).trans (min_le_right _ _)
    have hterm : 0 ≤ (b : ℝ) / g * log2 ((d : ℝ) / b) := by positivity
    calc cb * (1 + (b : ℝ) / g * log2 ((d : ℝ) / b))
        = cb * 1 + cb * ((b : ℝ) / g * log2 ((d : ℝ) / b)) := by ring
      _ ≤ (1 / 2) * upperLayerCost d a b + (c0 / 16) * ((b : ℝ) / g * log2 ((d : ℝ) / b)) := by
          have h1 : cb * 1 ≤ (1 / 2) * upperLayerCost d a b := by nlinarith
          have h2 : cb * ((b : ℝ) / g * log2 ((d : ℝ) / b)) ≤
              (c0 / 16) * ((b : ℝ) / g * log2 ((d : ℝ) / b)) :=
            mul_le_mul_of_nonneg_right hcb_le_c0 hterm
          linarith
      _ ≤ (1 / 2) * upperLayerCost d a b + (1 / 2) * upperLayerCost d a b := by linarith
      _ = upperLayerCost d a b := by ring
  · -- Dense regime: b ≤ d < 2b
    push Not at hsparse
    set m : ℕ := (d - b) / gN
    have hlog_le : (b : ℝ) / g * log2 ((d : ℝ) / b) ≤ ((d : ℝ) - b) / (g * Real.log 2) := by
      unfold log2
      have hln : Real.log ((d : ℝ) / b) ≤ ((d : ℝ) - b) / b := by
        rw [sub_div, div_self hb_pos.ne']
        exact Real.log_le_sub_one_of_pos (div_pos hd_pos hb_pos)
      have h1 : (b : ℝ) / g * (Real.log ((d : ℝ) / b) / Real.log 2) ≤
          (b : ℝ) / g * ((((d : ℝ) - b) / b) / Real.log 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_right hln hlog2.le
      calc (b : ℝ) / g * (Real.log ((d : ℝ) / b) / Real.log 2)
          ≤ (b : ℝ) / g * ((((d : ℝ) - b) / b) / Real.log 2) := h1
        _ = ((d : ℝ) - b) / (g * Real.log 2) := by field_simp [hb_pos.ne', hg_pos.ne', hlog2.ne']
    by_cases hm1 : 1 ≤ m
    · have hmb : m * gN ≤ b := by
        have h1 : m * gN ≤ d - b := Nat.div_mul_le_self (d - b) gN
        omega
      have hbudget : m * gN * (2 ^ 1 - 1) ≤ d - b := by
        simpa using Nat.div_mul_le_self (d - b) gN
      have hemb := upper_layer_block_embedding hGW hab hbd hm1 le_rfl hmb hbudget
      have hm_half : ((d : ℝ) - b) / (2 * g) ≤ (m : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have h1' : d - b < m * gN + gN := Nat.lt_div_mul_add hgN
        have h1 : d - b < (m + 1) * gN := by linarith
        have h2 : d - b ≤ 2 * m * gN := by
          have : (m + 1) * gN ≤ 2 * m * gN := Nat.mul_le_mul_right gN (by omega)
          omega
        have hR : ((d - b : ℕ) : ℝ) ≤ 2 * (m : ℝ) * (gN : ℝ) := by exact_mod_cast h2
        rw [Nat.cast_sub hbd, hg_eq] at hR; linarith
      have hc0 := hGW.1
      have hterm_lb : (c0 * Real.log 2 / 4) * ((b : ℝ) / g * log2 ((d : ℝ) / b)) ≤ upperLayerCost d a b := by
        calc (c0 * Real.log 2 / 4) * ((b : ℝ) / g * log2 ((d : ℝ) / b))
            ≤ (c0 * Real.log 2 / 4) * (((d : ℝ) - b) / (g * Real.log 2)) :=
              mul_le_mul_of_nonneg_left hlog_le (by positivity)
          _ = (c0 / 2) * (((d : ℝ) - b) / (2 * g)) := by field_simp [hlog2.ne']; ring
          _ ≤ (c0 / 2) * (m : ℝ) := mul_le_mul_of_nonneg_left hm_half (by linarith)
          _ = (c0 / 2) * ((m * 1 : ℕ) : ℝ) := by simp
          _ ≤ upperLayerCost d a b := hemb
      have hcb_le_dense : cb ≤ c0 * Real.log 2 / 8 :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hterm : 0 ≤ (b : ℝ) / g * log2 ((d : ℝ) / b) := by
        unfold log2
        have := Real.log_nonneg ((one_le_div hb_pos).mpr (show (b : ℝ) ≤ d by exact_mod_cast hbd))
        positivity
      calc cb * (1 + (b : ℝ) / g * log2 ((d : ℝ) / b))
          = cb * 1 + cb * ((b : ℝ) / g * log2 ((d : ℝ) / b)) := by ring
        _ ≤ (1 / 2) * upperLayerCost d a b +
            (c0 * Real.log 2 / 8) * ((b : ℝ) / g * log2 ((d : ℝ) / b)) := by
            have h1 : cb * 1 ≤ (1 / 2) * upperLayerCost d a b := by nlinarith
            have h2 := mul_le_mul_of_nonneg_right hcb_le_dense hterm
            linarith
        _ ≤ (1 / 2) * upperLayerCost d a b + (1 / 2) * upperLayerCost d a b := by linarith
        _ = upperLayerCost d a b := by ring
    · -- m = 0, so d - b < g
      have hlt : d - b < gN := by
        by_contra hge
        push_neg at hge
        exact hm1 (Nat.div_pos hge hgN)
      have hltR : (d : ℝ) - b < g := by
        rw [← hg_eq]
        have : ((d - b : ℕ) : ℝ) < (gN : ℝ) := by exact_mod_cast hlt
        rwa [Nat.cast_sub hbd] at this
      have hterm_le : (b : ℝ) / g * log2 ((d : ℝ) / b) ≤ 1 / Real.log 2 := by
        calc (b : ℝ) / g * log2 ((d : ℝ) / b)
            ≤ ((d : ℝ) - b) / (g * Real.log 2) := hlog_le
          _ ≤ g / (g * Real.log 2) := div_le_div_of_nonneg_right hltR.le (by positivity)
          _ = 1 / Real.log 2 := by field_simp [hg_pos.ne']
      have hcb_le_m0 : cb ≤ 1 / (1 + 1 / Real.log 2) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hsum_pos : 0 < 1 + 1 / Real.log 2 := by positivity
      calc cb * (1 + (b : ℝ) / g * log2 ((d : ℝ) / b))
          ≤ cb * (1 + 1 / Real.log 2) := mul_le_mul_of_nonneg_left (by linarith) hcb_pos.le
        _ ≤ (1 / (1 + 1 / Real.log 2)) * (1 + 1 / Real.log 2) :=
            mul_le_mul_of_nonneg_right hcb_le_m0 hsum_pos.le
        _ = 1 := by field_simp [hsum_pos.ne']
        _ ≤ upperLayerCost d a b := hge1

/-! ### Part 3: Universal Dominance `C_b = O(C_a)` and `(0, 1)` Separation -/

/-- Universal dominance `C_b = O(C_a)` across the full cone `0 ≤ a < b ≤ d` (Theorem 1). -/
theorem universal_dominance {c0 : ℝ} (hGW : GoosWatsonBound c0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d a b : ℕ}, a < b → b ≤ d →
      upperLayerCost d a b ≤ C * lowerLayerCost d a b := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(1 + 2 / Real.log 2) * (4 / c0), by have := hGW.1; positivity, ?_⟩
  intro d a b hab hbd
  have hub := upper_layer_explicit hab hbd
  have hlb := lower_layer_lower_bound hGW hab hbd
  have hg_pos : 0 < (b : ℝ) - a := sub_pos.mpr (by exact_mod_cast hab)
  have hh_ge_g : (b : ℝ) - a ≤ (d : ℝ) - a := by
    have : (b : ℝ) ≤ d := by exact_mod_cast hbd
    linarith
  have h1_le : (1 : ℝ) ≤ ((d : ℝ) - a) / ((b : ℝ) - a) := (one_le_div hg_pos).mpr hh_ge_g
  have hcb_le : upperLayerCost d a b ≤ (1 + 2 / Real.log 2) * (((d : ℝ) - a) / ((b : ℝ) - a)) := by
    have h1 : upperLayerCost d a b < 1 + 2 * ((d : ℝ) - a) / (((b : ℝ) - a) * Real.log 2) :=
      lt_of_le_of_lt (hub.1.trans hub.2.1) hub.2.2
    have h2 : 2 * ((d : ℝ) - a) / (((b : ℝ) - a) * Real.log 2) =
        (2 / Real.log 2) * (((d : ℝ) - a) / ((b : ℝ) - a)) := by
      field_simp [hg_pos.ne', hlog2.ne']
    linarith
  have hca_ge : ((d : ℝ) - a) / ((b : ℝ) - a) ≤ (4 / c0) * lowerLayerCost d a b := by
    have hc0 := hGW.1
    have := mul_le_mul_of_nonneg_left hlb (show 0 ≤ 4 / c0 by positivity)
    have hsimp : (4 / c0) * (c0 / 4 * (((d : ℝ) - a) / ((b : ℝ) - a))) =
        ((d : ℝ) - a) / ((b : ℝ) - a) := by field_simp [hc0.ne']
    linarith
  calc upperLayerCost d a b
      ≤ (1 + 2 / Real.log 2) * (((d : ℝ) - a) / ((b : ℝ) - a)) := hcb_le
    _ ≤ (1 + 2 / Real.log 2) * ((4 / c0) * lowerLayerCost d a b) :=
        mul_le_mul_of_nonneg_left hca_ge (by positivity)
    _ = (1 + 2 / Real.log 2) * (4 / c0) * lowerLayerCost d a b := by ring

/-- Exponential separation `C_a / C_b = Θ(d / log₂ d)` at `(a, b) = (0, 1)` for `d ≥ 2` (Theorem 1). -/
theorem sparse_endpoint_separation {c0 : ℝ} (hGW : GoosWatsonBound c0) :
    ∃ c₁ C₁ c₂ C₂ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧
      ∀ d : ℕ, 2 ≤ d →
        c₁ * log2 d ≤ upperLayerCost d 0 1 ∧ upperLayerCost d 0 1 ≤ C₁ * log2 d ∧
        c₂ * (d : ℝ) ≤ lowerLayerCost d 0 1 ∧ lowerLayerCost d 0 1 ≤ C₂ * (d : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let cb : ℝ := min (min (1 / 2) (c0 / 16))
    (min (c0 * Real.log 2 / 8) (1 / (1 + 1 / Real.log 2)))
  have hcb_pos : 0 < cb := by
    have hc0 := hGW.1
    have h1 : 0 < c0 / 16 := by linarith
    have h2 : 0 < c0 * Real.log 2 / 8 := by positivity
    have h3 : 0 < 1 / (1 + 1 / Real.log 2) := by positivity
    exact lt_min (lt_min (by norm_num) h1) (lt_min h2 h3)
  refine ⟨cb, 2, c0 / 4, 2 + (8 * Real.log 4 + 2),
    hcb_pos, by norm_num, by linarith [hGW.1], by positivity, ?_⟩
  intro d hd
  have hab : (0 : ℕ) < 1 := by omega
  have hbd : (1 : ℕ) ≤ d := by omega
  have hlogd_ge1 : 1 ≤ log2 (d : ℝ) := by
    unfold log2
    rw [one_le_div hlog2]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hd)
  have hub_cb := (upper_layer_explicit (d := d) hab hbd).1
  have hlb_cb := (upper_layer_lower_bound hGW (d := d) hab hbd).2
  have hub_ca := lower_layer_explicit (d := d) hab hbd
  have hlb_ca := lower_layer_lower_bound hGW (d := d) hab hbd
  simp only [Nat.cast_zero, Nat.cast_one, sub_zero, div_one, Nat.ceil_one, one_mul] at hub_cb hlb_cb hub_ca hlb_ca
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc cb * log2 d ≤ cb * (1 + log2 d) := by nlinarith
      _ ≤ upperLayerCost d 0 1 := hlb_cb
  · linarith
  · exact hlb_ca
  · have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hca : lowerLayerCost d 0 1 ≤ 4 + (8 * Real.log 4 + 2) * (d : ℝ) := hub_ca.1.trans hub_ca.2
    nlinarith

end InfoTheory.PaperProofs.TwoIntersectionRectangleSamplers

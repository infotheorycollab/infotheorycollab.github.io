import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.ThreeSourceAndStructural
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.HierarchyPart1
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.CitedInputs
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.SourceChannelTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.HierarchyPart1c
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.DegradedPart2d

/-!
# Strict Hierarchy — Part 2a (Theorem 3(b)(ii))

Proves Theorem 3(b)(ii) (`thm:hierarchy` part (b)(ii) and Appendix C of `main.tex`):
For the stochastically degraded ternary source `X ~ Unif(Fin 3)` with channels `W₁, D₁₂, D₂₃`
(eq. (8)) and weight `w = (1, -3, 4, -5)`, assuming only the certified 1D rational-interval bound
`Branch11IntervalBound` (`CitedInputs.lean`, `code/verify_four_source_certs.py`),
`max_{v ∈ conv R_1(P)} w · v ≤ 1.591741 < 1.605912 ≤ max_{v ∈ R_2(P)} w · v = s_P(w)`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-! ### Local entropy helpers -/

private lemma condEntropy_swap_jointOfChannel {α β : Type} [Fintype α] [Fintype β]
    (μ : ProbDist α) (W : Channel α β) :
    condEntropy ((jointOfChannel μ W).map Prod.swap) = ∑ x : α, μ.pmf x * shannonEntropy (W x) := by
  classical
  have hsw : ∀ (y : β) (x : α), ((jointOfChannel μ W).map Prod.swap).pmf (y, x) = μ.pmf x * (W x).pmf y := by
    intro y x; dsimp only [ProbDist.map, jointOfChannel]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsnd : ((jointOfChannel μ W).map Prod.swap).snd = μ := by
    apply ProbDist.ext_pmf; funext x
    dsimp only [ProbDist.snd]
    simp_rw [hsw, ← Finset.mul_sum, (W x).sum_one, mul_one]
  unfold condEntropy shannonEntropy; rw [hsnd, Fintype.sum_prod_type, Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [hsw]
  by_cases hx : μ.pmf x = 0
  · simp [hx, negPLogP]
  · have hxp : 0 < μ.pmf x := lt_of_le_of_ne (μ.nonneg x) (Ne.symm hx)
    have hsplit : ∀ y : β, negPLogP (μ.pmf x * (W x).pmf y) =
        μ.pmf x * negPLogP ((W x).pmf y) + (W x).pmf y * negPLogP (μ.pmf x) := fun y => by
      by_cases hy : (W x).pmf y = 0
      · simp [hy, negPLogP]
      · have hyp : 0 < (W x).pmf y := lt_of_le_of_ne ((W x).nonneg y) (Ne.symm hy)
        unfold negPLogP
        rw [if_neg (not_le.mpr (mul_pos hxp hyp)), if_neg (not_le.mpr hyp), if_neg (not_le.mpr hxp)]
        unfold log2; rw [Real.log_mul hxp.ne' hyp.ne', add_div]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, (W x).sum_one, one_mul]
    ring

private lemma shannonEntropy_pushforward_ge_local {α β : Type} [Fintype α] [Fintype β]
    (μ : ProbDist α) (W : Channel α β) :
    ∑ x : α, μ.pmf x * shannonEntropy (W x) ≤ shannonEntropy (pushforward μ W) := by
  rw [← condEntropy_swap_jointOfChannel μ W]
  have h := condEntropy_le_shannonEntropy ((jointOfChannel μ W).map Prod.swap)
  have hfst : ((jointOfChannel μ W).map Prod.swap).fst = pushforward μ W := by
    rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; exact (snd_eq_map _).symm
  rwa [hfst] at h

private lemma condEntropy_self_eq_zero_local {α : Type} [Fintype α] (μ : ProbDist α) :
    condEntropy (μ.map (fun x => (x, x))) = 0 := by
  unfold condEntropy
  have hs := InfoTheory.Bridge.shannonEntropy_map_injective μ (f := fun x => (x, x)) (fun _ _ h => (Prod.mk.inj h).1)
  have hsd : (μ.map (fun x => (x, x))).snd = μ := by
    apply ProbDist.ext_pmf; funext x
    rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; dsimp only [ProbDist.map]
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hs, hsd, sub_self]

/-! ### High-precision rational bounds on `log2 3` and `log2 5` via smooth ratios -/

private lemma log2_3_and_5_bounds :
    (1584962500 : ℝ) / 10 ^ 9 ≤ log2 3 ∧ log2 3 ≤ (1584962502 : ℝ) / 10 ^ 9 ∧
    (2321928094 : ℝ) / 10 ^ 9 ≤ log2 5 ∧ log2 5 ≤ (2321928096 : ℝ) / 10 ^ 9 := by
  have haL := log_ratio_lower (t := (1 : ℝ) / 31) (by norm_num) (by norm_num)
  have haU := log_ratio_upper (t := (1 : ℝ) / 31) (by norm_num) (by norm_num)
  have hbL := log_ratio_lower (t := (1 : ℝ) / 49) (by norm_num) (by norm_num)
  have hbU := log_ratio_upper (t := (1 : ℝ) / 49) (by norm_num) (by norm_num)
  have hcL := log_ratio_lower (t := (1 : ℝ) / 161) (by norm_num) (by norm_num)
  have hcU := log_ratio_upper (t := (1 : ℝ) / 161) (by norm_num) (by norm_num)
  have hr1 : (1 + (1 : ℝ) / 31) / (1 - (1 : ℝ) / 31) = (16 : ℝ) / 15 := by norm_num
  have hr2 : (1 + (1 : ℝ) / 49) / (1 - (1 : ℝ) / 49) = (25 : ℝ) / 24 := by norm_num
  have hr3 : (1 + (1 : ℝ) / 161) / (1 - (1 : ℝ) / 161) = (81 : ℝ) / 80 := by norm_num
  rw [hr1] at haL haU; rw [hr2] at hbL hbU; rw [hr3] at hcL hcU
  have h16 : Real.log ((16 : ℝ) / 15) = 4 * Real.log 2 - Real.log 3 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    have h1 : (16 : ℝ) = 2 ^ 4 := by norm_num
    have h2 : (15 : ℝ) = 3 * 5 := by norm_num
    rw [h1, h2, Real.log_pow, Real.log_mul (by norm_num) (by norm_num)]; ring
  have h25 : Real.log ((25 : ℝ) / 24) = 2 * Real.log 5 - 3 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    have h1 : (25 : ℝ) = 5 ^ 2 := by norm_num
    have h2 : (24 : ℝ) = 2 ^ 3 * 3 := by norm_num
    rw [h1, h2, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; ring
  have h81 : Real.log ((81 : ℝ) / 80) = 4 * Real.log 3 - 4 * Real.log 2 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    have h1 : (81 : ℝ) = 3 ^ 4 := by norm_num
    have h2 : (80 : ℝ) = 2 ^ 4 * 5 := by norm_num
    rw [h1, h2, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; ring
  have hlog2 : Real.log 2 = 7 * Real.log ((16 : ℝ) / 15) + 5 * Real.log ((25 : ℝ) / 24) + 3 * Real.log ((81 : ℝ) / 80) := by
    rw [h16, h25, h81]; ring
  have hlog3 : Real.log 3 = 11 * Real.log ((16 : ℝ) / 15) + 8 * Real.log ((25 : ℝ) / 24) + 5 * Real.log ((81 : ℝ) / 80) := by
    rw [h16, h25, h81]; ring
  have hlog5 : Real.log 5 = 16 * Real.log ((16 : ℝ) / 15) + 12 * Real.log ((25 : ℝ) / 24) + 7 * Real.log ((81 : ℝ) / 80) := by
    rw [h16, h25, h81]; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold log2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by norm_num) hlog2_pos]; nlinarith
  · rw [div_le_div_iff₀ hlog2_pos (by norm_num)]; nlinarith
  · rw [div_le_div_iff₀ (by norm_num) hlog2_pos]; nlinarith
  · rw [div_le_div_iff₀ hlog2_pos (by norm_num)]; nlinarith

/-! ### Degraded ternary source of eq. (8) -/

/-- Channel `W₁ : Fin 3 → ProbDist (Fin 3)` from eq. (8). -/
def degW1 : Channel (Fin 3) (Fin 3) := fun x =>
  { pmf := fun y =>
      match x.1, y.1 with
      | 0, 0 => 1
      | 1, 1 => 1
      | 2, 1 => 1 / 2
      | 2, 2 => 1 / 2
      | _, _ => 0
    nonneg := fun y => by fin_cases x <;> fin_cases y <;> norm_num
    sum_one := by fin_cases x <;> simp [Fin.sum_univ_three] <;> norm_num }

/-- Degrading channel `D₁₂ : Fin 3 → ProbDist (Fin 3)` from eq. (8). -/
def degD12 : Channel (Fin 3) (Fin 3) := fun y1 =>
  { pmf := fun y2 =>
      match y1.1, y2.1 with
      | 0, 0 => 1
      | 1, 1 => 1 / 2
      | 1, 2 => 1 / 2
      | 2, 2 => 1
      | _, _ => 0
    nonneg := fun y2 => by fin_cases y1 <;> fin_cases y2 <;> norm_num
    sum_one := by fin_cases y1 <;> simp [Fin.sum_univ_three] <;> norm_num }

/-- Degrading channel `D₂₃ : Fin 3 → ProbDist (Fin 2)` from eq. (8). -/
def degD23 : Channel (Fin 3) (Fin 2) := fun y2 =>
  { pmf := fun y3 =>
      match y2.1, y3.1 with
      | 0, 0 => 1
      | 1, 1 => 1
      | 2, 1 => 1
      | _, _ => 0
    nonneg := fun y3 => by fin_cases y2 <;> fin_cases y3 <;> norm_num
    sum_one := by fin_cases y2 <;> simp [Fin.sum_univ_two] }

/-- Composed channel `W₂ = W₁ D₁₂`. -/
def degW2 : Channel (Fin 3) (Fin 3) := fun x => pushforward (degW1 x) degD12

/-- Composed channel `W₃ = W₂ D₂₃`. -/
def degW3 : Channel (Fin 3) (Fin 2) := fun x => pushforward (degW2 x) degD23

/-- Joint Markov distribution `P` of `X - Y₁ - Y₂ - Y₃` for Theorem 3(b)(ii). -/
def degWitnessSource : ProbDist (Fin 3 × (∀ j : Fin 3, Fin3Out (Fin 3) (Fin 3) (Fin 2) j)) :=
  let Pchain : ProbDist (Fin 3 × (Fin 3 × Fin 3 × Fin 2)) :=
    { pmf := fun t => (1 / 3 : ℝ) * (degW1 t.1).pmf t.2.1 *
        (degD12 t.2.1).pmf t.2.2.1 * (degD23 t.2.2.1).pmf t.2.2.2
      nonneg := fun t => mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        ((degW1 _).nonneg _)) ((degD12 _).nonneg _)) ((degD23 _).nonneg _)
      sum_one := by
        rw [Fintype.sum_prod_type]
        have h1 : ∀ x : Fin 3, ∑ y : Fin 3 × Fin 3 × Fin 2,
            (1 / 3 : ℝ) * (degW1 x).pmf y.1 * (degD12 y.1).pmf y.2.1 * (degD23 y.2.1).pmf y.2.2 = 1 / 3 := fun x => by
          rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
          have h2 : ∀ y1 : Fin 3, ∑ y2 : Fin 3, ∑ y3 : Fin 2,
              (1 / 3 : ℝ) * (degW1 x).pmf y1 * (degD12 y1).pmf y2 * (degD23 y2).pmf y3 =
              (1 / 3 : ℝ) * (degW1 x).pmf y1 := fun y1 => by
            have h3 : ∀ y2 : Fin 3, ∑ y3 : Fin 2,
                (1 / 3 : ℝ) * (degW1 x).pmf y1 * (degD12 y1).pmf y2 * (degD23 y2).pmf y3 =
                (1 / 3 : ℝ) * (degW1 x).pmf y1 * (degD12 y1).pmf y2 := fun y2 => by
              rw [← Finset.mul_sum, (degD23 y2).sum_one, mul_one]
            simp_rw [h3, ← Finset.mul_sum, (degD12 y1).sum_one, mul_one]
          simp_rw [h2, ← Finset.mul_sum, (degW1 x).sum_one, mul_one]
        simp_rw [h1, Fin.sum_univ_three]; norm_num }
  Pchain.map (fun t => (t.1, fin3OutEquiv (Fin 3) (Fin 3) (Fin 2) t.2))

private lemma shannonEntropy_pushforward_congr {X α β : Type} [Fintype X] [hF₁ : Fintype α] [hF₂ : Fintype β]
    (h : α = β) (q : ProbDist X) (W₁ : Channel X α) (W₂ : Channel X β)
    (hW : ∀ x, ∀ a : α, (W₁ x).pmf a = (W₂ x).pmf (h ▸ a)) :
    shannonEntropy (pushforward q W₁) = shannonEntropy (pushforward q W₂) := by
  subst h; cases Subsingleton.elim hF₁ hF₂
  congr 1; apply ProbDist.ext_pmf; funext a
  dsimp only [pushforward, ProbDist.snd, jointOfChannel]
  exact Finset.sum_congr rfl fun x _ => congrArg _ (hW x a)

private lemma binaryEntropy_nonneg_local {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binaryEntropy p := by
  let B : ProbDist Bool :=
    { pmf := fun b => if b then p else 1 - p
      nonneg := fun b => by cases b <;> simp <;> linarith
      sum_one := by rw [Fintype.sum_bool]; simp }
  have hH : shannonEntropy B = binaryEntropy p := by
    unfold shannonEntropy binaryEntropy; rw [Fintype.sum_bool]; simp [B, add_comm]
  rw [← hH]; exact shannonEntropy_nonneg B

private lemma binaryEntropy_le_one_local {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryEntropy p ≤ 1 := by
  let B : ProbDist Bool :=
    { pmf := fun b => if b then p else 1 - p
      nonneg := fun b => by cases b <;> simp <;> linarith
      sum_one := by rw [Fintype.sum_bool]; simp }
  have hH : shannonEntropy B = binaryEntropy p := by
    unfold shannonEntropy binaryEntropy; rw [Fintype.sum_bool]; simp [B, add_comm]
  have hle := shannonEntropy_le_log2_card B
  have hlog2 : log2 2 = 1 := by unfold log2; exact div_self (Real.log_pos (by norm_num)).ne'
  rw [hH, Fintype.card_bool, Nat.cast_ofNat, hlog2] at hle
  exact hle

private lemma degWitness_PX : degWitnessSource.fst = ProbDist.uniform (α := Fin 3) := by
  classical
  apply ProbDist.ext_pmf; funext x
  rw [fst_eq_map]; dsimp only [degWitnessSource]; rw [InfoTheory.Bridge.map_comp_eq]
  dsimp only [ProbDist.map, ProbDist.uniform]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · dsimp only [Function.comp_def]; simp only [↓reduceIte, Fintype.sum_prod_type]
    have h2 : ∀ y1 : Fin 3, ∑ y2 : Fin 3, ∑ y3 : Fin 2,
        (1 / 3 : ℝ) * (degW1 x).pmf y1 * (degD12 y1).pmf y2 * (degD23 y2).pmf y3 =
        (1 / 3 : ℝ) * (degW1 x).pmf y1 := fun y1 => by
      have h3 : ∀ y2 : Fin 3, ∑ y3 : Fin 2,
          (1 / 3 : ℝ) * (degW1 x).pmf y1 * (degD12 y1).pmf y2 * (degD23 y2).pmf y3 =
          (1 / 3 : ℝ) * (degW1 x).pmf y1 * (degD12 y1).pmf y2 := fun y2 => by
        rw [← Finset.mul_sum, (degD23 y2).sum_one, mul_one]
      simp_rw [h3, ← Finset.mul_sum, (degD12 y1).sum_one, mul_one]
    rw [Finset.sum_congr rfl fun y1 _ => h2 y1, ← Finset.mul_sum, (degW1 x).sum_one, mul_one]; norm_num [Fintype.card_fin]
  · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => if_neg (fun heq => hne heq)
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma degWitness_XY0 :
    degWitnessSource.map (fun t => (t.1, (t.2 0 : Fin 3))) = jointOfChannel (ProbDist.uniform (α := Fin 3)) degW1 := by
  classical
  apply ProbDist.ext_pmf; funext ⟨x, y1⟩
  dsimp only [degWitnessSource]; rw [InfoTheory.Bridge.map_comp_eq]
  dsimp only [ProbDist.map, jointOfChannel, ProbDist.uniform]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single y1]
    · have heq : ((fun t : Fin 3 × (∀ j : Fin 3, Fin3Out (Fin 3) (Fin 3) (Fin 2) j) => (t.1, (t.2 0 : Fin 3))) ∘
          fun t : Fin 3 × (Fin 3 × Fin 3 × Fin 2) => (t.1, fin3OutEquiv (Fin 3) (Fin 3) (Fin 2) t.2)) =
          fun t => (t.1, t.2.1) := rfl
      rw [Fintype.sum_prod_type]
      trans ∑ y2 : Fin 3, ∑ y3 : Fin 2, (1 / 3 : ℝ) * (degW1 x).pmf y1 * (degD12 y1).pmf y2 * (degD23 y2).pmf y3
      · refine Finset.sum_congr rfl fun y2 _ => Finset.sum_congr rfl fun y3 _ => by exact if_pos rfl
      · have h3 : ∀ y2 : Fin 3, ∑ y3 : Fin 2,
            (1 / 3 : ℝ) * (degW1 x).pmf y1 * (degD12 y1).pmf y2 * (degD23 y2).pmf y3 =
            (1 / 3 : ℝ) * (degW1 x).pmf y1 * (degD12 y1).pmf y2 := fun y2 => by
          rw [← Finset.mul_sum, (degD23 y2).sum_one, mul_one]
        rw [Finset.sum_congr rfl fun y2 _ => h3 y2, ← Finset.mul_sum, (degD12 y1).sum_one, mul_one]; norm_num [Fintype.card_fin]
    · intro y1' _ hne; exact Finset.sum_eq_zero fun _ _ => if_neg (fun heq => hne (Prod.mk.inj heq).2)
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => if_neg (fun heq => hne (Prod.mk.inj heq).1)
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma degWitness_XY1 :
    degWitnessSource.map (fun t => (t.1, (t.2 1 : Fin 3))) = jointOfChannel (ProbDist.uniform (α := Fin 3)) degW2 := by
  classical
  apply ProbDist.ext_pmf; funext ⟨x, y2⟩
  dsimp only [degWitnessSource]; rw [InfoTheory.Bridge.map_comp_eq]
  dsimp only [ProbDist.map, jointOfChannel, ProbDist.uniform, degW2, pushforward, ProbDist.snd]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y1 _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single y2]
    · simp only [Function.comp_apply, fin3OutEquiv, Equiv.coe_fn_mk, Fin.cases_succ, Fin.cases_zero, ↓reduceIte]
      rw [← Finset.mul_sum, (degD23 y2).sum_one, mul_one]; norm_num [Fintype.card_fin]; ring
    · intro y2' _ hne; exact Finset.sum_eq_zero fun _ _ => if_neg (fun heq => hne (Prod.mk.inj heq).2)
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => if_neg (fun heq => hne (Prod.mk.inj heq).1)
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma degWitness_XY2 :
    degWitnessSource.map (fun t => (t.1, (t.2 2 : Fin 2))) = jointOfChannel (ProbDist.uniform (α := Fin 3)) degW3 := by
  classical
  apply ProbDist.ext_pmf; funext ⟨x, y3⟩
  dsimp only [degWitnessSource]; rw [InfoTheory.Bridge.map_comp_eq]
  dsimp only [ProbDist.map, jointOfChannel, ProbDist.uniform, degW3, degW2, pushforward, ProbDist.snd]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type]
    trans ∑ y1 : Fin 3, ∑ y2 : Fin 3, (1 / 3 : ℝ) * (degW1 x).pmf y1 * (degD12 y1).pmf y2 * (degD23 y2).pmf y3
    · refine Finset.sum_congr rfl fun y1 _ => ?_; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y2 _ => ?_; rw [Finset.sum_eq_single y3]
      · simp [fin3OutEquiv]
      · intro y3' _ hne; simp [fin3OutEquiv, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.mul_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun y2 _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun y1 _ => by norm_num [Fintype.card_fin]; ring
  · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => if_neg (fun heq => hne (Prod.mk.inj heq).1)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: entropy of a 3-point distribution `(s, (1-s)r, (1-s)(1-r))` splits as `h₂(s) + (1-s) h₂(r)`. -/
private lemma shannonEntropy_fin3_split (q : ProbDist (Fin 3)) (hs : q.pmf 0 < 1) :
    shannonEntropy q = binaryEntropy (q.pmf 0) +
      (1 - q.pmf 0) * binaryEntropy (q.pmf 1 / (1 - q.pmf 0)) := by
  have hsum := q.sum_one; rw [Fin.sum_univ_three] at hsum
  set s := q.pmf 0
  set a := q.pmf 1
  set b := q.pmf 2
  have h1ms : 0 < 1 - s := by linarith
  have ha_nn : 0 ≤ a := q.nonneg 1
  have hb_nn : 0 ≤ b := q.nonneg 2
  have hab : a + b = 1 - s := by linarith
  have hr1 : 1 - a / (1 - s) = b / (1 - s) := by field_simp [h1ms.ne']; linarith
  unfold shannonEntropy binaryEntropy
  rw [Fin.sum_univ_three, hr1]
  have hneg_scale : ∀ x : ℝ, 0 ≤ x →
      negPLogP x = (1 - s) * negPLogP (x / (1 - s)) + x * (-log2 (1 - s)) := fun x hx => by
    by_cases hx0 : x = 0
    · subst hx0; simp [negPLogP]
    · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hdiv : 0 < x / (1 - s) := div_pos hxp h1ms
      unfold negPLogP
      rw [if_neg (not_le.mpr hxp), if_neg (not_le.mpr hdiv)]
      unfold log2
      rw [Real.log_div hxp.ne' h1ms.ne', sub_div]
      field_simp [h1ms.ne']; ring
  have hneg1ms : negPLogP (1 - s) = -(1 - s) * log2 (1 - s) := by
    unfold negPLogP; rw [if_neg (not_le.mpr h1ms)]
  rw [hneg_scale a ha_nn, hneg_scale b hb_nn, hneg1ms]
  have : a * -log2 (1 - s) + b * -log2 (1 - s) = -(1 - s) * log2 (1 - s) := by
    rw [← add_mul, hab]; ring
  linarith

private lemma negPLogP_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    negPLogP (a / b) = (a / b) * (log2 b - log2 a) := by
  unfold negPLogP
  rw [if_neg (not_le.mpr (div_pos ha hb))]
  unfold log2; rw [Real.log_div ha.ne' hb.ne', sub_div]; ring

private lemma log2_two_eq : log2 2 = 1 := by
  unfold log2; exact div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

private lemma log2_four_eq : log2 4 = 2 := by
  unfold log2; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  simp [mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

private lemma log2_six_eq : log2 6 = 1 + log2 3 := by
  unfold log2; rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    add_div, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

private lemma log2_div_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log2 (a / b) = log2 a - log2 b := by
  unfold log2; rw [Real.log_div ha.ne' hb.ne', sub_div]

private lemma log2_twelve_eq : log2 12 = 2 + log2 3 := by
  unfold log2; rw [show (12 : ℝ) = 4 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), add_div]
  change log2 4 + log2 3 = 2 + log2 3; rw [log2_four_eq]

private lemma degWitness_sourceChannel (j : Fin 3)
    (W : Channel (Fin 3) (Fin3Out (Fin 3) (Fin 3) (Fin 2) j))
    (hW : degWitnessSource.map (fun t => (t.1, t.2 j)) =
      jointOfChannel (ProbDist.uniform (α := Fin 3)) W) (x : Fin 3) :
    sourceChannel degWitnessSource j x = W x := by
  apply ProbDist.ext_pmf
  funext y
  have hpos : 0 < degWitnessSource.fst.pmf x := by rw [degWitness_PX]; simp [ProbDist.uniform]
  dsimp only [sourceChannel]
  rw [dif_pos hpos]
  dsimp only
  rw [hW, degWitness_PX]
  dsimp only [jointOfChannel, ProbDist.uniform]
  norm_num [Fintype.card_fin]

/-- The witness channels are degraded by the two displayed transition matrices. -/
theorem degWitness_degradation :
    sourceChannel degWitnessSource 1 = compChannel (sourceChannel degWitnessSource 0) degD12 ∧
    sourceChannel degWitnessSource 2 = compChannel (sourceChannel degWitnessSource 1) degD23 := by
  have h0 := funext (degWitness_sourceChannel 0 degW1 degWitness_XY0)
  have h1 := funext (degWitness_sourceChannel 1 degW2 degWitness_XY1)
  have h2 := funext (degWitness_sourceChannel 2 degW3 degWitness_XY2)
  rw [h0, h1, h2]
  exact ⟨rfl, rfl⟩

/-- Closed-form entropies of `degWitnessSource`. -/
private lemma degWitness_entropies :
    let P := degWitnessSource
    sourceHX P = log2 3 ∧
    sourceHY P 0 = 2 / 3 + (1 / 2 : ℝ) * log2 3 ∧
    sourceHYGivenX P 0 = 1 / 3 ∧
    sourceHY P 1 = 4 / 3 + (3 / 4 : ℝ) * log2 3 - (5 / 12 : ℝ) * log2 5 ∧
    sourceHYGivenX P 1 = 1 - (1 / 4 : ℝ) * log2 3 ∧
    sourceHY P 2 = log2 3 - 2 / 3 ∧
    sourceHYGivenX P 2 = 0 := by
  intro P
  have hl1 : log2 1 = 0 := by simp [log2]
  have hHX : sourceHX P = log2 3 := by
    unfold sourceHX; rw [degWitness_PX]; unfold shannonEntropy ProbDist.uniform
    rw [Fin.sum_univ_three]; simp only [Fintype.card_fin, Nat.cast_ofNat]
    rw [negPLogP_div (by norm_num) (by norm_num), hl1]; ring
  have hHY0 : sourceHY P 0 = 2 / 3 + (1 / 2 : ℝ) * log2 3 := by
    change shannonEntropy (P.map (fun t => (t.2 0 : Fin 3))) = _
    have hm : P.map (fun t => (t.2 0 : Fin 3)) = (jointOfChannel (ProbDist.uniform (α := Fin 3)) degW1).snd := by
      rw [snd_eq_map, ← degWitness_XY0, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hm]; unfold shannonEntropy; rw [Fin.sum_univ_three]
    have p0 : (jointOfChannel (ProbDist.uniform (α := Fin 3)) degW1).snd.pmf 0 = 1 / 3 := by
      simp [ProbDist.snd, jointOfChannel, ProbDist.uniform, degW1, Fin.sum_univ_three]
    have p1 : (jointOfChannel (ProbDist.uniform (α := Fin 3)) degW1).snd.pmf 1 = 1 / 2 := by
      simp [ProbDist.snd, jointOfChannel, ProbDist.uniform, degW1, Fin.sum_univ_three]; norm_num
    have p2 : (jointOfChannel (ProbDist.uniform (α := Fin 3)) degW1).snd.pmf 2 = 1 / 6 := by
      simp [ProbDist.snd, jointOfChannel, ProbDist.uniform, degW1, Fin.sum_univ_three]; norm_num
    rw [p0, p1, p2, negPLogP_div (by norm_num) (by norm_num), negPLogP_div (by norm_num) (by norm_num),
      negPLogP_div (by norm_num) (by norm_num), hl1, log2_two_eq, log2_six_eq]; ring
  have hHY0X : sourceHYGivenX P 0 = 1 / 3 := by
    change condEntropy (P.map (fun t => ((t.2 0 : Fin 3), t.1))) = _
    have hm : P.map (fun t => ((t.2 0 : Fin 3), t.1)) = (jointOfChannel (ProbDist.uniform (α := Fin 3)) degW1).map Prod.swap := by
      rw [← degWitness_XY0, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hm, condEntropy_swap_jointOfChannel, Fin.sum_univ_three]
    have e0 : shannonEntropy (degW1 0) = 0 := by unfold shannonEntropy; rw [Fin.sum_univ_three]; simp [degW1, negPLogP, log2]
    have e1 : shannonEntropy (degW1 1) = 0 := by unfold shannonEntropy; rw [Fin.sum_univ_three]; simp [degW1, negPLogP, log2]
    have e2 : shannonEntropy (degW1 2) = 1 := by
      unfold shannonEntropy; rw [Fin.sum_univ_three]
      have a0 : (degW1 2).pmf 0 = 0 := by rfl
      have a1 : (degW1 2).pmf 1 = 1 / 2 := by rfl
      have a2 : (degW1 2).pmf 2 = 1 / 2 := by rfl
      rw [a0, a1, a2, negPLogP_div (by norm_num) (by norm_num), hl1, log2_two_eq]; simp [negPLogP]; ring
    rw [e0, e1, e2]; simp [ProbDist.uniform]
  have hHY1 : sourceHY P 1 = 4 / 3 + (3 / 4 : ℝ) * log2 3 - (5 / 12 : ℝ) * log2 5 := by
    change shannonEntropy (P.map (fun t => (t.2 1 : Fin 3))) = _
    have hm : P.map (fun t => (t.2 1 : Fin 3)) = (jointOfChannel (ProbDist.uniform (α := Fin 3)) degW2).snd := by
      rw [snd_eq_map, ← degWitness_XY1, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hm]; unfold shannonEntropy; rw [Fin.sum_univ_three]
    have p0 : (jointOfChannel (ProbDist.uniform (α := Fin 3)) degW2).snd.pmf 0 = 1 / 3 := by
      simp [ProbDist.snd, jointOfChannel, ProbDist.uniform, degW2, pushforward, degW1, degD12, Fin.sum_univ_three]
    have p1 : (jointOfChannel (ProbDist.uniform (α := Fin 3)) degW2).snd.pmf 1 = 1 / 4 := by
      simp [ProbDist.snd, jointOfChannel, ProbDist.uniform, degW2, pushforward, degW1, degD12, Fin.sum_univ_three]; norm_num
    have p2 : (jointOfChannel (ProbDist.uniform (α := Fin 3)) degW2).snd.pmf 2 = 5 / 12 := by
      simp [ProbDist.snd, jointOfChannel, ProbDist.uniform, degW2, pushforward, degW1, degD12, Fin.sum_univ_three]; norm_num
    rw [p0, p1, p2, negPLogP_div (by norm_num) (by norm_num), negPLogP_div (by norm_num) (by norm_num),
      negPLogP_div (by norm_num) (by norm_num), hl1, log2_four_eq, log2_twelve_eq]; ring
  have hHY1X : sourceHYGivenX P 1 = 1 - (1 / 4 : ℝ) * log2 3 := by
    change condEntropy (P.map (fun t => ((t.2 1 : Fin 3), t.1))) = _
    have hm : P.map (fun t => ((t.2 1 : Fin 3), t.1)) = (jointOfChannel (ProbDist.uniform (α := Fin 3)) degW2).map Prod.swap := by
      rw [← degWitness_XY1, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hm, condEntropy_swap_jointOfChannel, Fin.sum_univ_three]
    have e0 : shannonEntropy (degW2 0) = 0 := by
      unfold shannonEntropy; rw [Fin.sum_univ_three]
      simp [degW2, pushforward, ProbDist.snd, jointOfChannel, degW1, degD12, Fin.sum_univ_three, negPLogP, log2]
    have e1 : shannonEntropy (degW2 1) = 1 := by
      unfold shannonEntropy; rw [Fin.sum_univ_three]
      have a0 : (degW2 1).pmf 0 = 0 := by simp [degW2, pushforward, ProbDist.snd, jointOfChannel, degW1, degD12, Fin.sum_univ_three]
      have a1 : (degW2 1).pmf 1 = 1 / 2 := by simp [degW2, pushforward, ProbDist.snd, jointOfChannel, degW1, degD12, Fin.sum_univ_three]
      have a2 : (degW2 1).pmf 2 = 1 / 2 := by simp [degW2, pushforward, ProbDist.snd, jointOfChannel, degW1, degD12, Fin.sum_univ_three]
      rw [a0, a1, a2, negPLogP_div (by norm_num) (by norm_num), hl1, log2_two_eq]; simp [negPLogP]; ring
    have e2 : shannonEntropy (degW2 2) = 2 - (3 / 4 : ℝ) * log2 3 := by
      unfold shannonEntropy; rw [Fin.sum_univ_three]
      have a0 : (degW2 2).pmf 0 = 0 := by simp [degW2, pushforward, ProbDist.snd, jointOfChannel, degW1, degD12, Fin.sum_univ_three]
      have a1 : (degW2 2).pmf 1 = 1 / 4 := by simp [degW2, pushforward, ProbDist.snd, jointOfChannel, degW1, degD12, Fin.sum_univ_three]; norm_num
      have a2 : (degW2 2).pmf 2 = 3 / 4 := by simp [degW2, pushforward, ProbDist.snd, jointOfChannel, degW1, degD12, Fin.sum_univ_three]; norm_num
      rw [a0, a1, a2, negPLogP_div (by norm_num) (by norm_num), negPLogP_div (by norm_num) (by norm_num),
        hl1, log2_four_eq]; simp [negPLogP]; ring
    rw [e0, e1, e2]; simp [ProbDist.uniform]; ring
  have hHY2 : sourceHY P 2 = log2 3 - 2 / 3 := by
    change shannonEntropy (P.map (fun t => (t.2 2 : Fin 2))) = _
    have hm : P.map (fun t => (t.2 2 : Fin 2)) = (jointOfChannel (ProbDist.uniform (α := Fin 3)) degW3).snd := by
      rw [snd_eq_map, ← degWitness_XY2, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hm]; unfold shannonEntropy; rw [Fin.sum_univ_two]
    have p0 : (jointOfChannel (ProbDist.uniform (α := Fin 3)) degW3).snd.pmf 0 = 1 / 3 := by
      simp [ProbDist.snd, jointOfChannel, ProbDist.uniform, degW3, degW2, pushforward, degW1, degD12, degD23, Fin.sum_univ_three]
    have p1 : (jointOfChannel (ProbDist.uniform (α := Fin 3)) degW3).snd.pmf 1 = 2 / 3 := by
      simp [ProbDist.snd, jointOfChannel, ProbDist.uniform, degW3, degW2, pushforward, degW1, degD12, degD23, Fin.sum_univ_three]; norm_num
    rw [p0, p1, negPLogP_div (by norm_num) (by norm_num), negPLogP_div (by norm_num) (by norm_num), hl1, log2_two_eq]; ring
  have hHY2X : sourceHYGivenX P 2 = 0 := by
    change condEntropy (P.map (fun t => ((t.2 2 : Fin 2), t.1))) = _
    have hm : P.map (fun t => ((t.2 2 : Fin 2), t.1)) = (jointOfChannel (ProbDist.uniform (α := Fin 3)) degW3).map Prod.swap := by
      rw [← degWitness_XY2, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hm, condEntropy_swap_jointOfChannel, Fin.sum_univ_three]
    have e0 : shannonEntropy (degW3 0) = 0 := by
      unfold shannonEntropy; rw [Fin.sum_univ_two]
      simp [degW3, degW2, pushforward, ProbDist.snd, jointOfChannel, degW1, degD12, degD23, Fin.sum_univ_three, negPLogP, log2]
    have e1 : shannonEntropy (degW3 1) = 0 := by
      unfold shannonEntropy; rw [Fin.sum_univ_two]
      have a0 : (degW3 1).pmf 0 = 0 := by simp [degW3, degW2, pushforward, ProbDist.snd, jointOfChannel, degW1, degD12, degD23, Fin.sum_univ_three]
      have a1 : (degW3 1).pmf 1 = 1 := by simp [degW3, degW2, pushforward, ProbDist.snd, jointOfChannel, degW1, degD12, degD23, Fin.sum_univ_three]; norm_num
      rw [a0, a1]; simp [negPLogP, log2]
    have e2 : shannonEntropy (degW3 2) = 0 := by
      unfold shannonEntropy; rw [Fin.sum_univ_two]
      have a0 : (degW3 2).pmf 0 = 0 := by simp [degW3, degW2, pushforward, ProbDist.snd, jointOfChannel, degW1, degD12, degD23, Fin.sum_univ_three]
      have a1 : (degW3 2).pmf 1 = 1 := by simp [degW3, degW2, pushforward, ProbDist.snd, jointOfChannel, degW1, degD12, degD23, Fin.sum_univ_three]; norm_num
      rw [a0, a1]; simp [negPLogP, log2]
    rw [e0, e1, e2]; simp
  exact ⟨hHX, hHY0, hHY0X, hHY1, hHY1X, hHY2, hHY2X⟩

private def degQV : Channel (Fin 3) (Fin 3) := fun x =>
  { pmf := fun v =>
      match x.1, v.1 with
      | 0, 2 => 1
      | 1, 0 => 1 / 2
      | 1, 1 => 1 / 2
      | 2, 0 => 1
      | _, _ => 0
    nonneg := fun v => by fin_cases x <;> fin_cases v <;> norm_num
    sum_one := by fin_cases x <;> simp [Fin.sum_univ_three] <;> norm_num }

private def degfU : Fin 3 → Fin 2 := fun v => if v = 2 then 1 else 0

set_option maxHeartbeats 1200000 in
private lemma hdeg_R2_wit :
    let P := degWitnessSource
    let w : Fin 4 → ℝ := ![1, -3, 4, -5]
    ∃ v ∈ Rm P 2, (1605912 : ℝ) / 10 ^ 6 ≤ dot w v := by
  classical
  intro P w
  obtain ⟨h3L, h3U, h5L, h5U⟩ := log2_3_and_5_bounds
  obtain ⟨_, _, _, hHY1, hHY1X, _, _⟩ := degWitness_entropies
  have hlog2_1 : log2 1 = 0 := by simp [log2]
  let Uty : Fin 2 → Type := fun s => if s.1 = 0 then Fin 2 else Fin 3
  haveI : ∀ s : Fin 2, Fintype (Uty s) := fun s => by dsimp only [Uty]; split_ifs <;> infer_instance
  let liftU : Fin 3 → ∀ s : Fin 2, Uty s := fun v s =>
    if h : s.1 = 0 then (show Fin 2 = Uty s by dsimp only [Uty]; rw [if_pos h]) ▸ degfU v
    else (show Fin 3 = Uty s by dsimp only [Uty]; rw [if_neg h]) ▸ v
  let Qchain : Channel (Fin 3) (∀ s : Fin 2, Uty s) := fun x => (degQV x).map liftU
  let C : NestedChain P 2 :=
    { U := Uty
      instFin := fun _ => inferInstance
      joint := coupleAux P Qchain
      margXY := coupleAux_marg P Qchain
      markovY := by
        have hmap : (coupleAux P Qchain).map (fun t => (t.1, t.2.1, t.2.2)) = coupleAux P Qchain := by
          apply ProbDist.ext_pmf; funext x; dsimp only [ProbDist.map]
          rw [Finset.sum_eq_single x]
          · simp
          · intro x' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hmap]; exact coupleAux_isMarkovChain P Qchain
      markovStep := by
        intro s; fin_cases s
        · unfold IsMarkovChain
          rw [InfoTheory.Bridge.map_comp_eq, condMutualInfo_eq_condEntropy_sub',
            InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
          haveI : Unique (∀ k : {k : Fin 2 // k.1 < 0}, Uty k.1) :=
            ⟨⟨fun k => absurd k.2 (Nat.not_lt_zero _)⟩, fun f => funext fun k => absurd k.2 (Nat.not_lt_zero _)⟩
          have h0 : ∀ {β : Type} [Fintype β] (R : ProbDist ((∀ k : {k : Fin 2 // k.1 < 0}, Uty k.1) × β)), condEntropy R = 0 := by
            intro β _ R; apply le_antisymm _ (condEntropy_nonneg _)
            calc condEntropy R ≤ shannonEntropy R.fst := condEntropy_le_shannonEntropy R
              _ ≤ log2 (Fintype.card (∀ k : {k : Fin 2 // k.1 < 0}, Uty k.1) : ℝ) := shannonEntropy_le_log2_card _
              _ = 0 := by rw [Fintype.card_unique]; simp [log2]
          rw [h0, h0, sub_zero]
        · -- s = 1: U_0 = degfU (U_1) a.s., so H(U_0 | U_1) = 0, hence I(U_0; X | U_1) = 0!
          unfold IsMarkovChain
          apply le_antisymm _ (InfoTheory.Bridge.condMutualInfo_nonneg _)
          rw [InfoTheory.Bridge.map_comp_eq, condMutualInfo_eq_condEntropy_sub',
            InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
          have hce0 : condEntropy ((coupleAux P Qchain).map (fun t =>
              ((fun k : {k : Fin 2 // k.1 < 1} => t.1 k.1), t.1 1))) = 0 := by
            let e0 : (∀ k : {k : Fin 2 // k.1 < 1}, Uty k.1) ≃ Fin 2 :=
              { toFun := fun f => f ⟨0, by decide⟩
                invFun := fun b ⟨k, hk⟩ => (show Fin 2 = Uty k by have : k = 0 := Fin.ext (by omega); subst this; rfl) ▸ b
                left_inv := fun f => funext fun ⟨k, hk⟩ => by
                  have hk0 : k = 0 := by ext; omega
                  subst hk0; rfl
                right_inv := fun _ => rfl }
            let e1 : Uty 1 ≃ Fin 3 := Equiv.cast (by dsimp only [Uty]; simp)
            have h := condEntropy_map_prodCongr ((coupleAux P Qchain).map (fun t =>
              ((fun k : {k : Fin 2 // k.1 < 1} => t.1 k.1), t.1 1))) e0 e1
            rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
            have hdet : (coupleAux P Qchain).map ((fun p => (e0 p.1, e1 p.2)) ∘ fun t =>
                ((fun k : {k : Fin 2 // k.1 < 1} => t.1 k.1), t.1 1)) =
                ((coupleAux P degQV).map Prod.fst).map (fun v => (degfU v, v)) := by
              apply ProbDist.ext_pmf; funext ⟨u, v0⟩
              dsimp only [ProbDist.map, coupleAux, Qchain]
              rw [Fintype.sum_prod_type, Finset.sum_comm]
              trans ∑ xys : Fin 3 × (∀ j : Fin 3, Fin3Out (Fin 3) (Fin 3) (Fin 2) j),
                  ∑ v : Fin 3, (if (degfU v, v) = (u, v0) then P.pmf xys * (degQV xys.1).pmf v else 0)
              · refine Finset.sum_congr rfl fun xys _ => ?_
                trans ∑ w : ∀ s : Fin 2, Uty s, ∑ v : Fin 3,
                    (if liftU v = w then (if (e0 (fun k : {k : Fin 2 // k.1 < 1} => w k.1), e1 (w 1)) = (u, v0) then P.pmf xys * (degQV xys.1).pmf v else 0) else 0)
                · refine Finset.sum_congr rfl fun w _ => ?_
                  by_cases h1 : (e0 (fun k : {k : Fin 2 // k.1 < 1} => w k.1), e1 (w 1)) = (u, v0)
                  · simp only [Function.comp_apply, h1, ↓reduceIte, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
                  · simp only [Function.comp_apply, h1, ↓reduceIte]
                    exact (Finset.sum_eq_zero fun v _ => by split_ifs <;> rfl).symm
                · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
                  rw [Finset.sum_eq_single (liftU v)]
                  · simp only [↓reduceIte]
                    have he0 : e0 (fun k : {k : Fin 2 // k.1 < 1} => liftU v k.1) = degfU v := by
                      simp only [e0, liftU, ↓reduceDIte, eqRec_eq_cast, cast_eq]; rfl
                    have he1 : e1 (liftU v 1) = v := by
                      dsimp only [e1, liftU]; simp only [Fin.val_one, one_ne_zero, ↓reduceDIte, Equiv.cast_apply, eqRec_eq_cast, cast_cast, cast_eq]
                    rw [he0, he1]
                  · intro w _ hne; exact if_neg (Ne.symm hne)
                  · intro h; exact absurd (Finset.mem_univ _) h
              · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
                by_cases hv : (degfU v, v) = (u, v0)
                · simp only [hv, ↓reduceIte]
                  symm; rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
                  · refine Finset.sum_congr rfl fun _ _ => by simp
                  · intro v' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · simp only [hv, ↓reduceIte, Finset.sum_const_zero]
            rw [hdet]; unfold condEntropy
            have hs := InfoTheory.Bridge.shannonEntropy_map_injective ((coupleAux P degQV).map Prod.fst)
              (f := fun v => (degfU v, v)) (fun _ _ h => (Prod.mk.inj h).2)
            have hsd : (((coupleAux P degQV).map Prod.fst).map (fun v => (degfU v, v))).snd =
                (coupleAux P degQV).map Prod.fst := by
              apply ProbDist.ext_pmf; funext v
              rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; dsimp only [ProbDist.map]
              rw [Finset.sum_eq_single v]
              · simp
              · intro v' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hs, hsd, sub_self]
          have hnn := condEntropy_nonneg ((coupleAux P Qchain).map (fun t =>
            ((fun k : {k : Fin 2 // k.1 < 1} => t.1 k.1), (((fun k : {k : Fin 2 // 1 < k.1} => t.1 k.1), t.2.1), t.1 1))))
          change condEntropy ((coupleAux P Qchain).map (fun t => ((fun k : {k : Fin 2 // k.1 < 1} => t.1 k.1), t.1 1))) -
            condEntropy ((coupleAux P Qchain).map (fun t =>
              ((fun k : {k : Fin 2 // k.1 < 1} => t.1 k.1), (((fun k : {k : Fin 2 // 1 < k.1} => t.1 k.1), t.2.1), t.1 1)))) ≤ 0
          linarith }
  let JV := coupleAux P degQV
  have hC_joint : C.joint = JV.map (fun t => (liftU t.1, t.2)) := by
    apply ProbDist.ext_pmf; funext ⟨w, xys⟩
    dsimp only [C, JV, coupleAux, Qchain, ProbDist.map]
    rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_comm]
    rw [Finset.sum_eq_single xys]
    · refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : liftU v = w
      · simp [hv]
      · rw [if_neg hv, mul_zero, if_neg (fun hc => hv (Prod.mk.inj hc).1)]
    · intro xys' _ hne; exact Finset.sum_eq_zero fun _ _ => if_neg (fun hc => hne (Prod.mk.inj hc).2)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hst1 : ∀ {Ω : Type} [Fintype Ω] (g : Fin 3 × (∀ j : Fin 3, Fin3Out (Fin 3) (Fin 3) (Fin 2) j) → Ω),
      condEntropy (C.joint.map (fun t => (g t.2, C.stageVal 1 t))) =
      condEntropy (JV.map (fun t => (g t.2, degfU t.1))) := by
    intro Ω _ g
    let e0 : C.stageType 1 ≃ Fin 2 := Equiv.cast (by unfold NestedChain.stageType; dsimp only [C, Uty]; simp)
    have h := condEntropy_map_prodCongr (C.joint.map (fun t => (g t.2, C.stageVal 1 t))) (Equiv.refl _) e0
    rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h, hC_joint, InfoTheory.Bridge.map_comp_eq]
    congr 2
  have hst2 : ∀ {Ω : Type} [Fintype Ω] (g : Fin 3 × (∀ j : Fin 3, Fin3Out (Fin 3) (Fin 3) (Fin 2) j) → Ω),
      condEntropy (C.joint.map (fun t => (g t.2, C.stageVal 2 t))) =
      condEntropy (JV.map (fun t => (g t.2, t.1))) := by
    intro Ω _ g
    let e1 : C.stageType 2 ≃ Fin 3 := Equiv.cast (by unfold NestedChain.stageType; dsimp only [C, Uty]; simp)
    have h := condEntropy_map_prodCongr (C.joint.map (fun t => (g t.2, C.stageVal 2 t))) (Equiv.refl _) e1
    rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h, hC_joint, InfoTheory.Bridge.map_comp_eq]
    congr 2
  have hXV_eq : JV.map (fun t => (t.2.1, t.1)) = jointOfChannel (ProbDist.uniform (α := Fin 3)) degQV := by
    apply ProbDist.ext_pmf; funext ⟨x, v⟩
    dsimp only [ProbDist.map, JV, coupleAux, jointOfChannel]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · simp only [↓reduceIte, ← Finset.sum_mul]
        congr 1; have h1 := congrArg (fun d => d.pmf x) degWitness_PX
        rw [← h1]; rfl
      · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro v' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hHXV : condEntropy (JV.map (fun t => (t.2.1, t.1))) = (1 / 2 : ℝ) * log2 3 - 1 / 3 := by
    rw [hXV_eq]; unfold condEntropy shannonEntropy
    rw [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three]
    have pV0 : (jointOfChannel (ProbDist.uniform (α := Fin 3)) degQV).snd.pmf 0 = 1 / 2 := by
      simp [ProbDist.snd, jointOfChannel, ProbDist.uniform, degQV, Fin.sum_univ_three]; norm_num
    have pV1 : (jointOfChannel (ProbDist.uniform (α := Fin 3)) degQV).snd.pmf 1 = 1 / 6 := by
      simp [ProbDist.snd, jointOfChannel, ProbDist.uniform, degQV, Fin.sum_univ_three]; norm_num
    have pV2 : (jointOfChannel (ProbDist.uniform (α := Fin 3)) degQV).snd.pmf 2 = 1 / 3 := by
      simp [ProbDist.snd, jointOfChannel, ProbDist.uniform, degQV, Fin.sum_univ_three]
    rw [pV0, pV1, pV2]
    simp only [jointOfChannel, ProbDist.uniform, degQV, Fintype.card_fin, Nat.cast_ofNat]
    norm_num [negPLogP, log2_div_eq (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2),
      log2_div_eq (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 3),
      log2_div_eq (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 6),
      hlog2_1, log2_two_eq, log2_six_eq]; ring
  have hHXU : condEntropy (JV.map (fun t => (t.2.1, degfU t.1))) = 2 / 3 := by
    have hXU : JV.map (fun t => (t.2.1, degfU t.1)) =
        (jointOfChannel (ProbDist.uniform (α := Fin 3)) degQV).map (fun p => (p.1, degfU p.2)) := by
      rw [← hXV_eq, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hXU]; unfold condEntropy shannonEntropy
    rw [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two]
    have hpmf : ∀ x u, ((jointOfChannel (ProbDist.uniform (α := Fin 3)) degQV).map (fun p => (p.1, degfU p.2))).pmf (x, u) =
        ∑ v : Fin 3, if degfU v = u then (1 / 3 : ℝ) * (degQV x).pmf v else 0 := fun x u => by
      dsimp only [ProbDist.map, jointOfChannel, ProbDist.uniform]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · refine Finset.sum_congr rfl fun v _ => by by_cases h : degfU v = u <;> simp [h]
      · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsnd : ∀ u, ((jointOfChannel (ProbDist.uniform (α := Fin 3)) degQV).map (fun p => (p.1, degfU p.2))).snd.pmf u =
        ∑ x : Fin 3, ∑ v : Fin 3, if degfU v = u then (1 / 3 : ℝ) * (degQV x).pmf v else 0 := fun u => by
      dsimp only [ProbDist.snd]; refine Finset.sum_congr rfl fun x _ => hpmf x u
    simp_rw [hpmf, hsnd, Fin.sum_univ_three]
    simp only [degQV, degfU]
    norm_num [negPLogP, log2_div_eq (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 3),
      log2_div_eq (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3),
      hlog2_1, log2_two_eq]; ring
  have hY_V_pmf : ∀ {β : Type} [Fintype β] (proj : (∀ j : Fin 3, Fin3Out (Fin 3) (Fin 3) (Fin 2) j) → β)
      (W : Channel (Fin 3) β),
      P.map (fun t => (t.1, proj t.2)) = jointOfChannel (ProbDist.uniform (α := Fin 3)) W →
      ∀ y v, (JV.map (fun t => (proj t.2.2, t.1))).pmf (y, v) =
        ∑ x : Fin 3, (1 / 3 : ℝ) * (W x).pmf y * (degQV x).pmf v := by
    intro β _ proj W hW y v
    dsimp only [ProbDist.map, JV, coupleAux]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
    · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ => ?_
      have hpmf := congrArg (fun d => d.pmf (x, y)) hW
      dsimp only [ProbDist.map, jointOfChannel, ProbDist.uniform] at hpmf
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x] at hpmf
      · trans (∑ ys : ∀ j : Fin 3, Fin3Out (Fin 3) (Fin 3) (Fin 2) j,
            if ((x, ys).1, proj (x, ys).2) = (x, y) then P.pmf (x, ys) else 0) * (degQV x).pmf v
        · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ys _ => by by_cases h : proj ys = y <;> simp [h]
        · dsimp only [P] at hpmf ⊢
          have heq : (∑ ys : ∀ j : Fin 3, Fin3Out (Fin 3) (Fin 3) (Fin 2) j,
              if ((x, ys).1, proj (x, ys).2) = (x, y) then degWitnessSource.pmf (x, ys) else 0) =
              (1 / 3 : ℝ) * (W x).pmf y := by
            refine (Finset.sum_congr rfl fun ys _ => by by_cases h : (x, proj ys) = (x, y) <;> simp [h]).trans
              (hpmf.trans (by norm_num [Fintype.card_fin]))
          rw [heq]
      · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => if_neg (fun heq => hne (Prod.mk.inj heq).1)
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro v' _ hne; exact Finset.sum_eq_zero fun _ _ => if_neg (fun heq => hne (Prod.mk.inj heq).2)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hHY0V : condEntropy (JV.map (fun t => ((t.2.2 0 : Fin 3), t.1))) = (1 / 2 : ℝ) * log2 3 - 1 / 3 := by
    unfold condEntropy shannonEntropy; rw [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three]
    have hp : ∀ y v, (JV.map (fun t => ((t.2.2 0 : Fin 3), t.1))).pmf (y, v) =
        ∑ x : Fin 3, (1 / 3 : ℝ) * (degW1 x).pmf y * (degQV x).pmf v :=
      hY_V_pmf (fun f => (f 0 : Fin 3)) degW1 degWitness_XY0
    have hs : ∀ v, (JV.map (fun t => ((t.2.2 0 : Fin 3), t.1))).snd.pmf v =
        ∑ y : Fin 3, ∑ x : Fin 3, (1 / 3 : ℝ) * (degW1 x).pmf y * (degQV x).pmf v := fun v => by
      dsimp only [ProbDist.snd]; refine Finset.sum_congr rfl fun y _ => hp y v
    simp_rw [hp, hs, Fin.sum_univ_three]; simp only [degW1, degQV]
    norm_num [negPLogP, log2_div_eq (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2),
      log2_div_eq (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 3),
      log2_div_eq (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 6),
      hlog2_1, log2_two_eq, log2_six_eq]; ring
  have hHY1V : condEntropy (JV.map (fun t => ((t.2.2 1 : Fin 3), t.1))) = (1 / 2 : ℝ) * log2 3 - 1 / 6 := by
    unfold condEntropy shannonEntropy; rw [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three]
    have hp : ∀ y v, (JV.map (fun t => ((t.2.2 1 : Fin 3), t.1))).pmf (y, v) =
        ∑ x : Fin 3, (1 / 3 : ℝ) * (degW2 x).pmf y * (degQV x).pmf v :=
      hY_V_pmf (fun f => (f 1 : Fin 3)) degW2 degWitness_XY1
    have hs : ∀ v, (JV.map (fun t => ((t.2.2 1 : Fin 3), t.1))).snd.pmf v =
        ∑ y : Fin 3, ∑ x : Fin 3, (1 / 3 : ℝ) * (degW2 x).pmf y * (degQV x).pmf v := fun v => by
      dsimp only [ProbDist.snd]; refine Finset.sum_congr rfl fun y _ => hp y v
    simp_rw [hp, hs, Fin.sum_univ_three]; simp only [degW2, pushforward, ProbDist.snd, jointOfChannel, degW1, degD12, degQV, Fin.sum_univ_three]
    norm_num [negPLogP, log2_div_eq (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2),
      log2_div_eq (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 3),
      log2_div_eq (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 6),
      log2_div_eq (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 12),
      hlog2_1, log2_two_eq, log2_six_eq, log2_twelve_eq]; ring
  have hHY1U : condEntropy (JV.map (fun t => ((t.2.2 1 : Fin 3), degfU t.1))) =
      2 - (1 / 4 : ℝ) * log2 3 - (5 / 12 : ℝ) * log2 5 := by
    have hm : JV.map (fun t => ((t.2.2 1 : Fin 3), degfU t.1)) = (JV.map (fun t => ((t.2.2 1 : Fin 3), t.1))).map (fun p => (p.1, degfU p.2)) := by
      rw [InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hm]; unfold condEntropy shannonEntropy
    rw [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two]
    have hp : ∀ y v, (JV.map (fun t => ((t.2.2 1 : Fin 3), t.1))).pmf (y, v) =
        ∑ x : Fin 3, (1 / 3 : ℝ) * (degW2 x).pmf y * (degQV x).pmf v :=
      hY_V_pmf (fun f => (f 1 : Fin 3)) degW2 degWitness_XY1
    have hpU : ∀ y u, ((JV.map (fun t => ((t.2.2 1 : Fin 3), t.1))).map (fun p => (p.1, degfU p.2))).pmf (y, u) =
        ∑ v : Fin 3, if degfU v = u then ∑ x : Fin 3, (1 / 3 : ℝ) * (degW2 x).pmf y * (degQV x).pmf v else 0 := fun y u => by
      dsimp only [ProbDist.map]; rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
      · refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h : degfU v = u
        · simp only [h, ↓reduceIte]; exact hp y v
        · simp [h]
      · intro y' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsU : ∀ u, ((JV.map (fun t => ((t.2.2 1 : Fin 3), t.1))).map (fun p => (p.1, degfU p.2))).snd.pmf u =
        ∑ y : Fin 3, ∑ v : Fin 3, if degfU v = u then ∑ x : Fin 3, (1 / 3 : ℝ) * (degW2 x).pmf y * (degQV x).pmf v else 0 := fun u => by
      dsimp only [ProbDist.snd]; refine Finset.sum_congr rfl fun y _ => hpU y u
    simp_rw [hpU, hsU, Fin.sum_univ_three]; simp only [degW2, pushforward, ProbDist.snd, jointOfChannel, degW1, degD12, degQV, degfU, Fin.sum_univ_three]
    norm_num [negPLogP, log2_div_eq (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 4),
      log2_div_eq (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 3),
      log2_div_eq (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3),
      log2_div_eq (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 12),
      hlog2_1, log2_two_eq, log2_four_eq, log2_twelve_eq]; ring
  have hHY2U : condEntropy (JV.map (fun t => ((t.2.2 2 : Fin 2), degfU t.1))) = 0 := by
    have hm : JV.map (fun t => ((t.2.2 2 : Fin 2), degfU t.1)) = (JV.map (fun t => ((t.2.2 2 : Fin 2), t.1))).map (fun p => (p.1, degfU p.2)) := by
      rw [InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hm]; unfold condEntropy shannonEntropy
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two]
    have hp : ∀ y v, (JV.map (fun t => ((t.2.2 2 : Fin 2), t.1))).pmf (y, v) =
        ∑ x : Fin 3, (1 / 3 : ℝ) * (degW3 x).pmf y * (degQV x).pmf v :=
      hY_V_pmf (fun f => (f 2 : Fin 2)) degW3 degWitness_XY2
    have hpU : ∀ y u, ((JV.map (fun t => ((t.2.2 2 : Fin 2), t.1))).map (fun p => (p.1, degfU p.2))).pmf (y, u) =
        ∑ v : Fin 3, if degfU v = u then ∑ x : Fin 3, (1 / 3 : ℝ) * (degW3 x).pmf y * (degQV x).pmf v else 0 := fun y u => by
      dsimp only [ProbDist.map]; rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
      · refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h : degfU v = u
        · simp only [h, ↓reduceIte]; exact hp y v
        · simp [h]
      · intro y' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsU : ∀ u, ((JV.map (fun t => ((t.2.2 2 : Fin 2), t.1))).map (fun p => (p.1, degfU p.2))).snd.pmf u =
        ∑ y : Fin 2, ∑ v : Fin 3, if degfU v = u then ∑ x : Fin 3, (1 / 3 : ℝ) * (degW3 x).pmf y * (degQV x).pmf v else 0 := fun u => by
      dsimp only [ProbDist.snd]; refine Finset.sum_congr rfl fun y _ => hpU y u
    simp_rw [hpU, hsU, Fin.sum_univ_two, Fin.sum_univ_three]
    simp only [degW3, degW2, pushforward, ProbDist.snd, jointOfChannel, degW1, degD12, degD23, degQV, degfU, Fin.sum_univ_three]
    norm_num [negPLogP]; ring
  let cV : ℝ := condEntropy (JV.map (fun t => ((t.2.2 1 : Fin 3), degfU t.1))) - condEntropy (JV.map (fun t => ((t.2.2 1 : Fin 3), t.1)))
  let cX : ℝ := cV + condEntropy (JV.map (fun t => (t.2.1, t.1)))
  let cvec : Fin 4 → ℝ := ![0, 0, cV, cX]
  have hcV_eq : cV = 13 / 6 - (3 / 4 : ℝ) * log2 3 - (5 / 12 : ℝ) * log2 5 := by
    dsimp only [cV]; rw [hHY1U, hHY1V]; ring
  have hcV_nn : 0 ≤ cV := by rw [hcV_eq]; linarith [h3U, h5U]
  have hcX_eq : cX = cV + ((1 / 2 : ℝ) * log2 3 - 1 / 3) := by dsimp only [cX]; rw [hHXV]
  have hHXV_nn : 0 ≤ condEntropy (JV.map (fun t => (t.2.1, t.1))) := condEntropy_nonneg _
  have hstep1_eq : C.stageStepInfo 1 =
      condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 1 t))) -
      condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 2 t))) := by
    unfold NestedChain.stageStepInfo
    rw [condMutualInfo_eq_condEntropy_sub', InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
    congr 1
    have hm1 := C.markovStep 1
    unfold IsMarkovChain at hm1
    rw [InfoTheory.Bridge.map_comp_eq, condMutualInfo_comm', condMutualInfo_eq_condEntropy_sub',
      InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq,
      InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at hm1
    dsimp only [Function.comp_def] at hm1
    let e0 : (∀ k : {k : Fin 2 // k.1 < 1}, C.U k.1) ≃ C.stageType 1 :=
      { toFun := fun f => Equiv.cast (by unfold NestedChain.stageType C; simp) (f ⟨0, by decide⟩)
        invFun := fun u ⟨k, hk⟩ => (Equiv.cast (by unfold NestedChain.stageType C; simp [show k = 0 by ext; omega])).symm u
        left_inv := fun f => funext fun ⟨k, hk⟩ => by
          have hk0 : k = 0 := by ext; omega
          subst hk0; exact (Equiv.cast _).symm_apply_apply _
        right_inv := fun u => (Equiv.cast _).apply_symm_apply u }
    let e1 : C.U 1 ≃ C.stageType 2 := Equiv.cast (by unfold NestedChain.stageType C; simp)
    let e2 : ((∀ k : {k : Fin 2 // 1 < k.1}, C.U k.1) × Fin 3) ≃ Fin 3 :=
      { toFun := fun p => p.2, invFun := fun x => (fun k => absurd k.2 (by omega), x)
        left_inv := fun ⟨g, x⟩ => Prod.ext (funext fun ⟨k, hk⟩ => absurd hk (by omega)) rfl
        right_inv := fun _ => rfl }
    have ha := condEntropy_map_prodCongr (C.joint.map (fun t => (((fun k : {k : Fin 2 // 1 < k.1} => t.1 k.1), t.2.1), t.1 1))) e2 e1
    have hb := condEntropy_map_prodCongr (C.joint.map (fun t => (((fun k : {k : Fin 2 // 1 < k.1} => t.1 k.1), t.2.1), ((fun k : {k : Fin 2 // k.1 < 1} => t.1 k.1), t.1 1))))
      e2 ((Equiv.prodCongr e0 e1).trans (Equiv.prodComm _ _))
    rw [InfoTheory.Bridge.map_comp_eq] at ha hb
    have ha' : condEntropy (C.joint.map (fun t => (((fun k : {k : Fin 2 // 1 < k.1} => t.1 k.1), t.2.1), t.1 1))) =
        condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 2 t))) := by
      rw [← ha]; rfl
    have hb' : condEntropy (C.joint.map (fun t => (((fun k : {k : Fin 2 // 1 < k.1} => t.1 k.1), t.2.1), ((fun k : {k : Fin 2 // k.1 < 1} => t.1 k.1), t.1 1)))) =
        condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t)))) := by
      rw [← hb]; rfl
    have hm1' : condEntropy (C.joint.map (fun t => (((fun k : {k : Fin 2 // 1 < k.1} => t.1 k.1), t.2.1), t.1 1))) -
        condEntropy (C.joint.map (fun t => (((fun k : {k : Fin 2 // 1 < k.1} => t.1 k.1), t.2.1), ((fun k : {k : Fin 2 // k.1 < 1} => t.1 k.1), t.1 1)))) = 0 := hm1
    rw [ha', hb'] at hm1'
    change condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t)))) =
        condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 2 t)))
    linarith
  have hstep2_eq : C.stageStepInfo 2 =
      condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 2 t))) -
      condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 3 t))) := by
    unfold NestedChain.stageStepInfo
    rw [condMutualInfo_eq_condEntropy_sub', InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
    change condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 2 t))) -
        condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 3 t, C.stageVal 2 t)))) = _
    congr 1
    have hHX3 : condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 3 t))) = 0 := by
      let eX : C.stageType 3 ≃ Fin 3 := Equiv.cast (by unfold NestedChain.stageType; simp)
      have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.1, C.stageVal 3 t))) (Equiv.refl _) eX
      rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
      have hm : C.joint.map ((fun p => ((Equiv.refl _) p.1, eX p.2)) ∘ fun t => (t.2.1, C.stageVal 3 t)) =
          P.fst.map (fun x => (x, x)) := by
        rw [fst_eq_map]; trans ((C.joint.map Prod.snd).map Prod.fst).map (fun x => (x, x))
        · rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
        · rw [C.margXY]
      rw [hm]; exact condEntropy_self_eq_zero_local _
    apply le_antisymm
    · have hle := InfoTheory.Bridge.condEntropy_le_map_right
        (C.joint.map (fun t => (t.2.1, (C.stageVal 3 t, C.stageVal 2 t)))) Prod.fst
      rw [InfoTheory.Bridge.map_comp_eq] at hle; exact hle
    · rw [hHX3]; exact condEntropy_nonneg _
  have hfeas : C.FeasibleCosts cvec := by
    refine ⟨rfl, fun s => ?_⟩
    fin_cases s
    · change 0 ≤ cvec 1 - cvec 0 ∧ cvec 1 - cvec 0 ≤ C.stageStepInfo 0
      simp only [cvec, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero]
      exact ⟨le_rfl, InfoTheory.Bridge.condMutualInfo_nonneg _⟩
    · change 0 ≤ cvec 2 - cvec 1 ∧ cvec 2 - cvec 1 ≤ C.stageStepInfo 1
      rw [hstep1_eq, hst1 (fun t => t.1), hst2 (fun t => t.1), hHXU, hHXV]
      simp only [cvec, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons, sub_zero]
      refine ⟨hcV_nn, ?_⟩; rw [hcV_eq]; nlinarith
    · change 0 ≤ cvec 3 - cvec 2 ∧ cvec 3 - cvec 2 ≤ C.stageStepInfo 2
      rw [hstep2_eq, hst2 (fun t => t.1)]
      simp only [cvec, Matrix.cons_val_three, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
      have hsub : cX - cV = condEntropy (JV.map (fun t => (t.2.1, t.1))) := by dsimp only [cX]; ring
      rw [hsub]; refine ⟨hHXV_nn, ?_⟩
      have hHX3 : condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 3 t))) = 0 := by
        let eX : C.stageType 3 ≃ Fin 3 := Equiv.cast (by unfold NestedChain.stageType; simp)
        have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.1, C.stageVal 3 t))) (Equiv.refl _) eX
        rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
        have hm : C.joint.map ((fun p => ((Equiv.refl _) p.1, eX p.2)) ∘ fun t => (t.2.1, C.stageVal 3 t)) =
            P.fst.map (fun x => (x, x)) := by
          rw [fst_eq_map]; trans ((C.joint.map Prod.snd).map Prod.fst).map (fun x => (x, x))
          · rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
          · rw [C.margXY]
        rw [hm]; exact condEntropy_self_eq_zero_local _
      rw [hHX3, sub_zero]
  have hv0 : C.tuple cvec 0 = cX := rfl
  have hv1_le : C.tuple cvec 1 ≤ condEntropy (JV.map (fun t => ((t.2.2 0 : Fin 3), t.1))) + cV := by
    change (Finset.univ.inf' Finset.univ_nonempty fun s : Fin 4 =>
      condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal s t))) + cvec s) ≤ _
    refine le_trans (Finset.inf'_le _ (Finset.mem_univ (2 : Fin 4))) (le_of_eq ?_)
    have h2 := hst2 (fun t => (t.2 0 : Fin 3))
    change condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal 2 t))) =
      condEntropy (JV.map (fun t => ((t.2.2 0 : Fin 3), t.1))) at h2
    rw [h2]; rfl
  have hv2_ge : condEntropy (JV.map (fun t => ((t.2.2 1 : Fin 3), degfU t.1))) ≤ C.tuple cvec 2 := by
    change _ ≤ Finset.univ.inf' Finset.univ_nonempty fun s : Fin 4 =>
      condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal s t))) + cvec s
    rw [Finset.le_inf'_iff]; intro s _
    fin_cases s <;> dsimp only
    · have h0 : condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal 0 t))) = sourceHY P 1 := by
        let e0 : C.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp)
        have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.2 1, C.stageVal 0 t))) (Equiv.refl _) e0
        rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq] at h
        rw [← h]; change shannonEntropy (C.joint.map (fun t => t.2.2 1)) = sourceHY P 1
        have hm : C.joint.map (fun t => t.2.2 1) = P.map (fun t => t.2 1) := by
          trans (C.joint.map Prod.snd).map (fun t => t.2 1)
          · rw [InfoTheory.Bridge.map_comp_eq]; rfl
          · rw [C.margXY]
        rw [hm]; rfl
      change _ ≤ condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal 0 t))) + cvec 0
      rw [h0, hHY1, hHY1U]; simp only [cvec, Matrix.cons_val_zero, add_zero]; nlinarith
    · change _ ≤ condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal 1 t))) + cvec 1
      have h1 := hst1 (fun t => (t.2 1 : Fin 3))
      change condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal 1 t))) =
        condEntropy (JV.map (fun t => ((t.2.2 1 : Fin 3), degfU t.1))) at h1
      rw [h1]; simp [cvec]
    · change _ ≤ condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal 2 t))) + cvec 2
      have h2 := hst2 (fun t => (t.2 1 : Fin 3))
      change condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal 2 t))) =
        condEntropy (JV.map (fun t => ((t.2.2 1 : Fin 3), t.1))) at h2
      rw [h2]; simp [cvec, cV]
    · have h3 : condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal 3 t))) = sourceHYGivenX P 1 := by
        let eX : C.stageType 3 ≃ Fin 3 := Equiv.cast (by unfold NestedChain.stageType; simp)
        have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.2 1, C.stageVal 3 t))) (Equiv.refl _) eX
        rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
        have hm : C.joint.map ((fun p => ((Equiv.refl _) p.1, eX p.2)) ∘ fun t => (t.2.2 1, C.stageVal 3 t)) = P.map (fun t => (t.2 1, t.1)) := by
          trans (C.joint.map Prod.snd).map (fun t => (t.2 1, t.1))
          · rw [InfoTheory.Bridge.map_comp_eq]; rfl
          · rw [C.margXY]
        rw [hm]; rfl
      change _ ≤ condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal 3 t))) + cvec 3
      rw [h3, hHY1X, hHY1U]; simp only [cvec, Matrix.cons_val_three, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
      rw [hcX_eq, hcV_eq]; nlinarith
  have hv3_le : C.tuple cvec 3 ≤ 0 := by
    change (Finset.univ.inf' Finset.univ_nonempty fun s : Fin 4 =>
      condEntropy (C.joint.map (fun t => (t.2.2 2, C.stageVal s t))) + cvec s) ≤ 0
    refine le_trans (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 4))) (le_of_eq ?_)
    have h1 := hst1 (fun t => (t.2 2 : Fin 2))
    change condEntropy (C.joint.map (fun t => (t.2.2 2, C.stageVal 1 t))) =
      condEntropy (JV.map (fun t => ((t.2.2 2 : Fin 2), degfU t.1))) at h1
    rw [h1, hHY2U]; simp [cvec]
  refine ⟨C.tuple cvec, ⟨C, cvec, hfeas, rfl⟩, ?_⟩
  unfold dot w; rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  have hval : cX - 3 * (condEntropy (JV.map (fun t => ((t.2.2 0 : Fin 3), t.1))) + cV) +
      4 * condEntropy (JV.map (fun t => ((t.2.2 1 : Fin 3), degfU t.1))) =
      13 / 3 - (1 / 2 : ℝ) * log2 3 - (5 / 6 : ℝ) * log2 5 := by
    rw [hcX_eq, hHY0V, hHY1U, hcV_eq]; ring
  rw [hv0]; nlinarith

set_option maxHeartbeats 1200000 in
private lemma hdeg_R1_le (hcert : Branch11IntervalBound) :
    let P := degWitnessSource
    let w : Fin 4 → ℝ := ![1, -3, 4, -5]
    ∀ v ∈ Rm P 1, dot w v ≤ 1591741 / 10 ^ 6 := by
  classical
  intro P w
  obtain ⟨h3L, h3U, h5L, h5U⟩ := log2_3_and_5_bounds
  obtain ⟨hHX, hHY0, hHY0X, hHY1, hHY1X, hHY2, hHY2X⟩ := degWitness_entropies
  have hlog2_1 : log2 1 = 0 := by simp [log2]
  rintro v ⟨C, cvec, ⟨hc0, hcf⟩, rfl⟩
  have hc1_nn : 0 ≤ cvec 1 := by have := (hcf 0).1; simp [hc0] at this; exact this
  have hc2_ge : cvec 1 ≤ cvec 2 := by have := (hcf 1).1; simp at this; linarith
  have hc2_nn : 0 ≤ cvec 2 := le_trans hc1_nn hc2_ge
  have hst0_Y : ∀ j : Fin 3, condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 0 t))) = sourceHY P j := fun j => by
    let e0 : C.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp)
    have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.2 j, C.stageVal 0 t))) (Equiv.refl _) e0
    rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq] at h
    rw [← h]; change shannonEntropy (C.joint.map (fun t => t.2.2 j)) = sourceHY P j
    have hm : C.joint.map (fun t => t.2.2 j) = P.map (fun t => t.2 j) := by
      trans (C.joint.map Prod.snd).map (fun t => t.2 j)
      · rw [InfoTheory.Bridge.map_comp_eq]; rfl
      · rw [C.margXY]
    rw [hm]; rfl
  have hst2_Y : ∀ j : Fin 3, condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 2 t))) = sourceHYGivenX P j := fun j => by
    let eX : C.stageType 2 ≃ Fin 3 := Equiv.cast (by unfold NestedChain.stageType; simp)
    have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.2 j, C.stageVal 2 t))) (Equiv.refl _) eX
    rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
    have hm : C.joint.map ((fun p => ((Equiv.refl _) p.1, eX p.2)) ∘ fun t => (t.2.2 j, C.stageVal 2 t)) = P.map (fun t => (t.2 j, t.1)) := by
      trans (C.joint.map Prod.snd).map (fun t => (t.2 j, t.1))
      · rw [InfoTheory.Bridge.map_comp_eq]; rfl
      · rw [C.margXY]
    rw [hm]; rfl
  have hstep1_eq : C.stageStepInfo 1 =
      condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 1 t))) -
      condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 2 t))) := by
    unfold NestedChain.stageStepInfo
    rw [condMutualInfo_eq_condEntropy_sub', InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
    congr 1
    apply le_antisymm
    · have hle := InfoTheory.Bridge.condEntropy_le_map_right
        (C.joint.map (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t)))) Prod.fst
      rw [InfoTheory.Bridge.map_comp_eq] at hle; exact hle
    · have hX2 : condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 2 t))) = 0 := by
        let eX : C.stageType 2 ≃ Fin 3 := Equiv.cast (by unfold NestedChain.stageType; simp)
        have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.1, C.stageVal 2 t))) (Equiv.refl _) eX
        rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
        have hm : C.joint.map ((fun p => ((Equiv.refl _) p.1, eX p.2)) ∘ fun t => (t.2.1, C.stageVal 2 t)) = P.fst.map (fun x => (x, x)) := by
          rw [fst_eq_map]; trans ((C.joint.map Prod.snd).map Prod.fst).map (fun x => (x, x))
          · rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
          · rw [C.margXY]
        rw [hm]; exact condEntropy_self_eq_zero_local _
      rw [hX2]; exact condEntropy_nonneg _
  have hc2_le_HXV : cvec 2 ≤ cvec 1 + condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 1 t))) := by
    have h1 := (hcf 1).2; rw [hstep1_eq] at h1
    have hX2 : condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 2 t))) = 0 := by
      let eX : C.stageType 2 ≃ Fin 3 := Equiv.cast (by unfold NestedChain.stageType; simp)
      have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.1, C.stageVal 2 t))) (Equiv.refl _) eX
      rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
      have hm : C.joint.map ((fun p => ((Equiv.refl _) p.1, eX p.2)) ∘ fun t => (t.2.1, C.stageVal 2 t)) = P.fst.map (fun x => (x, x)) := by
        rw [fst_eq_map]; trans ((C.joint.map Prod.snd).map Prod.fst).map (fun x => (x, x))
        · rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
        · rw [C.margXY]
      rw [hm]; exact condEntropy_self_eq_zero_local _
    rw [hX2, sub_zero] at h1
    change cvec 2 - cvec 1 ≤ condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 1 t))) at h1
    linarith
  have hc2_le_HX : cvec 2 ≤ sourceHX P := by
    have h0 := (hcf 0).2; unfold NestedChain.stageStepInfo at h0
    rw [condMutualInfo_eq_condEntropy_sub', InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at h0
    have hX0 : condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 0 t))) = sourceHX P := by
      let e0 : C.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp)
      have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.1, C.stageVal 0 t))) (Equiv.refl _) e0
      rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq] at h
      rw [← h]; change shannonEntropy (C.joint.map (fun t => t.2.1)) = sourceHX P
      have hm : C.joint.map (fun t => t.2.1) = P.fst := by
        rw [fst_eq_map]; trans (C.joint.map Prod.snd).map Prod.fst
        · rw [InfoTheory.Bridge.map_comp_eq]; rfl
        · rw [C.margXY]
      rw [hm]; rfl
    have hle1 : condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 1 t, C.stageVal 0 t)))) ≤
        condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 1 t))) := by
      have h := InfoTheory.Bridge.condEntropy_le_map_right
        (C.joint.map (fun t => (t.2.1, (C.stageVal 1 t, C.stageVal 0 t)))) Prod.fst
      rw [InfoTheory.Bridge.map_comp_eq] at h; exact h
    have hge0 : condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 1 t))) ≤
        condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 1 t, C.stageVal 0 t)))) := by
      let e0 : C.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp)
      have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.1, (C.stageVal 1 t, C.stageVal 0 t))))
        (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) e0).trans (Equiv.prodPUnit _))
      rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
      exact le_of_eq (congrArg condEntropy (by congr 1))
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, hc0, sub_zero] at h0
    change cvec 1 ≤ condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 0 t))) -
      condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 1 t, C.stageVal 0 t)))) at h0
    rw [hX0] at h0; linarith
  have hmark : IsMarkovChain C.joint := by
    have hm := C.markovY
    have hmap : C.joint.map (fun t => (t.1, t.2.1, t.2.2)) = C.joint := by
      apply ProbDist.ext_pmf; funext t; dsimp only [ProbDist.map]
      rw [Finset.sum_eq_single t]
      · simp
      · intro t' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rwa [hmap] at hm
  obtain ⟨QV1, hQV1⟩ := exists_channel_of_markov P C.joint C.margXY hmark
  let eV : C.stageType 1 ≃ C.U 0 := Equiv.cast (by unfold NestedChain.stageType; simp)
  let J1 := C.joint.map (fun t => (eV (C.stageVal 1 t), t.2))
  let Q1 : Channel (Fin 3) (C.U 0) := fun x => (QV1 x).map (fun u => u 0)
  have hJ1_eq : J1 = coupleAux P Q1 := by
    dsimp only [J1]; rw [← hQV1]; apply ProbDist.ext_pmf; funext ⟨u0, xys⟩
    dsimp only [J1, ProbDist.map, coupleAux, Q1]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single xys]
    · have hu : eV (C.stageVal 1 (u, xys)) = u 0 := by dsimp only [eV, NestedChain.stageVal]; rfl
      by_cases h : u 0 = u0
      · have h' : (eV (C.stageVal 1 (u, xys)), xys) = (u0, xys) := Prod.ext (hu.trans h) rfl
        simp [h, h']
      · have h' : (eV (C.stageVal 1 (u, xys)), xys) ≠ (u0, xys) := fun heq => h (hu.symm.trans (Prod.mk.inj heq).1)
        simp [h, h']
    · intro xys' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hH1_X : condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 1 t))) =
      condEntropy ((coupleAux P Q1).map (fun t => (t.2.1, t.1))) := by
    have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.1, C.stageVal 1 t))) (Equiv.refl _) eV
    rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h, ← hJ1_eq]; dsimp only [J1]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
  have hH1_Y : ∀ j : Fin 3, condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 1 t))) =
      condEntropy ((coupleAux P Q1).map (fun t => (t.2.2 j, t.1))) := fun j => by
    have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.2 j, C.stageVal 1 t))) (Equiv.refl _) eV
    rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h, ← hJ1_eq]; dsimp only [J1]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
  obtain ⟨wV, postV, hmixV, hHXV_dec, hHYV_dec⟩ := source_posterior_decomp P Q1
  have hW0_eq : ∀ x, sourceChannel P 0 x = degW1 x :=
    degWitness_sourceChannel 0 degW1 degWitness_XY0
  have hW1_eq : ∀ x, sourceChannel P 1 x = degW2 x :=
    degWitness_sourceChannel 1 degW2 degWitness_XY1
  have hW2_eq : ∀ x, sourceChannel P 2 x = degW3 x :=
    degWitness_sourceChannel 2 degW3 degWitness_XY2
  have hv2_le0 : C.tuple cvec 2 ≤ sourceHY P 1 := by
    change (Finset.univ.inf' Finset.univ_nonempty fun s : Fin 3 =>
      condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal s t))) + cvec s) ≤ _
    refine le_trans (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 3))) (le_of_eq ?_)
    rw [hst0_Y 1, hc0, add_zero]
  have hv2_le1 : C.tuple cvec 2 ≤ condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal 1 t))) + cvec 1 := by
    change (Finset.univ.inf' Finset.univ_nonempty fun s : Fin 3 =>
      condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal s t))) + cvec s) ≤ _
    exact Finset.inf'_le _ (Finset.mem_univ (1 : Fin 3))
  have hv2_le2 : C.tuple cvec 2 ≤ sourceHYGivenX P 1 + cvec 2 := by
    change (Finset.univ.inf' Finset.univ_nonempty fun s : Fin 3 =>
      condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal s t))) + cvec s) ≤ _
    refine le_trans (Finset.inf'_le _ (Finset.mem_univ (2 : Fin 3))) (le_of_eq ?_)
    rw [hst2_Y 1]
  obtain ⟨m1, _, hm1⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun s : Fin 3 => condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal s t))) + cvec s)
  obtain ⟨m3, _, hm3⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun s : Fin 3 => condEntropy (C.joint.map (fun t => (t.2.2 2, C.stageVal s t))) + cvec s)
  have hv1_eq : C.tuple cvec 1 = condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal m1 t))) + cvec m1 := by
    change (Finset.univ.inf' Finset.univ_nonempty fun s : Fin 3 =>
      condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal s t))) + cvec s) = _
    exact hm1
  have hv3_eq : C.tuple cvec 3 = condEntropy (C.joint.map (fun t => (t.2.2 2, C.stageVal m3 t))) + cvec m3 := by
    change (Finset.univ.inf' Finset.univ_nonempty fun s : Fin 3 =>
      condEntropy (C.joint.map (fun t => (t.2.2 2, C.stageVal s t))) + cvec s) = _
    exact hm3
  have hdot_def : dot w (C.tuple cvec) = cvec 2 - 3 * C.tuple cvec 1 + 4 * C.tuple cvec 2 - 5 * C.tuple cvec 3 := by
    unfold dot w; rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    have h0 : C.tuple cvec 0 = cvec 2 := rfl
    rw [h0]; ring
  rw [hdot_def]
  -- Shared helper for H(Y_2 | V) - H(Y_3 | V) ≤ 2/3
  have hY2V_sub_Y3 : condEntropy ((coupleAux P Q1).map (fun t => (t.2.2 1, t.1))) -
      condEntropy ((coupleAux P Q1).map (fun t => (t.2.2 2, t.1))) ≤ 2 / 3 := by
    rw [hHYV_dec 1, hHYV_dec 2, ← Finset.sum_sub_distrib]
    have hpt : ∀ v : C.U 0,
        wV.pmf v * shannonEntropy (pushforward (postV v) (sourceChannel P 1)) -
        wV.pmf v * shannonEntropy (pushforward (postV v) (sourceChannel P 2)) ≤
        wV.pmf v * (1 - (postV v).pmf 0) := fun v => by
      rw [← mul_sub]; refine mul_le_mul_of_nonneg_left ?_ (wV.nonneg v)
      have hW2 : shannonEntropy (pushforward (postV v) (sourceChannel P 1)) = shannonEntropy (pushforward (postV v) degW2) :=
        shannonEntropy_pushforward_congr rfl (postV v) (sourceChannel P 1) degW2 (fun x a => congrArg (fun d => d.pmf a) (hW1_eq x))
      have hW3 : shannonEntropy (pushforward (postV v) (sourceChannel P 2)) = shannonEntropy (pushforward (postV v) degW3) :=
        shannonEntropy_pushforward_congr rfl (postV v) (sourceChannel P 2) degW3 (fun x a => congrArg (fun d => d.pmf a) (hW2_eq x))
      rw [hW2, hW3]
      have hp0 : (pushforward (postV v) degW2).pmf 0 = (postV v).pmf 0 := by
        simp [pushforward, ProbDist.snd, jointOfChannel, degW2, degW1, degD12, Fin.sum_univ_three]
      have hH3 : shannonEntropy (pushforward (postV v) degW3) = binaryEntropy ((postV v).pmf 0) := by
        unfold shannonEntropy binaryEntropy; rw [Fin.sum_univ_two]
        have p0 : (pushforward (postV v) degW3).pmf 0 = (postV v).pmf 0 := by
          simp [pushforward, ProbDist.snd, jointOfChannel, degW3, degW2, degW1, degD12, degD23, Fin.sum_univ_three]
        have p1 : (pushforward (postV v) degW3).pmf 1 = 1 - (postV v).pmf 0 := by
          have hsum := (postV v).sum_one; rw [Fin.sum_univ_three] at hsum
          have : (pushforward (postV v) degW3).pmf 1 = (postV v).pmf 1 + (postV v).pmf 2 := by
            simp [pushforward, ProbDist.snd, jointOfChannel, degW3, degW2, degW1, degD12, degD23, Fin.sum_univ_three]; ring
          linarith
        rw [p0, p1]
      rw [show shannonEntropy (pushforward (postV v) degW3) = binaryEntropy ((postV v).pmf 0) from hH3]
      by_cases hs : (postV v).pmf 0 < 1
      · rw [shannonEntropy_fin3_split (pushforward (postV v) degW2) (by rw [hp0]; exact hs), hp0]
        have h1ms : 0 < 1 - (postV v).pmf 0 := by linarith
        have hr0 : 0 ≤ (pushforward (postV v) degW2).pmf 1 / (1 - (postV v).pmf 0) :=
          div_nonneg ((pushforward (postV v) degW2).nonneg 1) h1ms.le
        have hr1 : (pushforward (postV v) degW2).pmf 1 / (1 - (postV v).pmf 0) ≤ 1 := by
          rw [div_le_one h1ms]; have hsum := (pushforward (postV v) degW2).sum_one
          rw [Fin.sum_univ_three, hp0] at hsum; linarith [(pushforward (postV v) degW2).nonneg 2]
        have hle1 := binaryEntropy_le_one_local hr0 hr1
        nlinarith
      · have hs1 : (postV v).pmf 0 = 1 := le_antisymm
          (by have hsum := (postV v).sum_one; rw [Fin.sum_univ_three] at hsum; linarith [(postV v).nonneg 1, (postV v).nonneg 2])
          (not_lt.mp hs)
        have h10 : (pushforward (postV v) degW2).pmf 1 = 0 := by
          have hsum := (pushforward (postV v) degW2).sum_one; rw [Fin.sum_univ_three, hp0, hs1] at hsum
          linarith [(pushforward (postV v) degW2).nonneg 1, (pushforward (postV v) degW2).nonneg 2]
        have h20 : (pushforward (postV v) degW2).pmf 2 = 0 := by
          have hsum := (pushforward (postV v) degW2).sum_one; rw [Fin.sum_univ_three, hp0, hs1] at hsum
          linarith [(pushforward (postV v) degW2).nonneg 1, (pushforward (postV v) degW2).nonneg 2]
        unfold shannonEntropy binaryEntropy; rw [Fin.sum_univ_three, hp0, hs1, h10, h20]; simp [negPLogP, log2]
    refine le_trans (Finset.sum_le_sum fun v _ => hpt v) (le_of_eq ?_)
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, wV.sum_one]
    have h0 := hmixV 0
    rw [degWitness_PX] at h0; simp only [ProbDist.uniform, Fintype.card_fin, Nat.cast_ofNat] at h0
    rw [h0]; ring
  have hst_congr : ∀ {s1 s2 : Fin 3}, s1 = s2 → ∀ j : Fin 3,
      condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal s1 t))) =
      condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal s2 t))) := by
    rintro s1 _ rfl _; rfl
  have hf0 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  have hf1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
  have hf2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  by_cases hm3_2 : m3 = 2
  · subst hm3_2; rw [hv3_eq, hst2_Y 2, hHY2X, zero_add]
    have hv1_ge : sourceHYGivenX P 0 ≤ C.tuple cvec 1 := by
      change _ ≤ Finset.univ.inf' Finset.univ_nonempty fun s : Fin 3 =>
        condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal s t))) + cvec s
      rw [Finset.le_inf'_iff]; intro s _
      have hcs : 0 ≤ cvec s := by
        fin_cases s <;> dsimp only <;> try simp only [hf0, hf1, hf2]
        · rw [hc0]
        · exact hc1_nn
        · exact hc2_nn
      have hY_ge : sourceHYGivenX P 0 ≤ condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal s t))) := by
        fin_cases s <;> dsimp only
        · rw [hst_congr hf0, hst0_Y 0, hHY0, hHY0X]; nlinarith
        · rw [hst_congr hf1, hH1_Y 0, hHYV_dec 0]
          have h2 := hmixV 2
          rw [degWitness_PX] at h2; simp only [ProbDist.uniform, Fintype.card_fin, Nat.cast_ofNat] at h2
          have hge2 : ∀ v : C.U 0, (postV v).pmf 2 ≤ shannonEntropy (pushforward (postV v) (sourceChannel P 0)) := fun v => by
            have hW1 : shannonEntropy (pushforward (postV v) (sourceChannel P 0)) = shannonEntropy (pushforward (postV v) degW1) :=
              shannonEntropy_pushforward_congr rfl (postV v) (sourceChannel P 0) degW1 (fun x a => congrArg (fun d => d.pmf a) (hW0_eq x))
            rw [hW1]
            have hconc := shannonEntropy_pushforward_ge_local (postV v) degW1
            have hsum : ∑ x : Fin 3, (postV v).pmf x * shannonEntropy (degW1 x) = (postV v).pmf 2 := by
              rw [Fin.sum_univ_three]
              have e0 : shannonEntropy (degW1 0) = 0 := by unfold shannonEntropy; rw [Fin.sum_univ_three]; simp [degW1, negPLogP, log2]
              have e1 : shannonEntropy (degW1 1) = 0 := by unfold shannonEntropy; rw [Fin.sum_univ_three]; simp [degW1, negPLogP, log2]
              have e2 : shannonEntropy (degW1 2) = 1 := by
                unfold shannonEntropy; rw [Fin.sum_univ_three]
                have a0 : (degW1 2).pmf 0 = 0 := by rfl
                have a1 : (degW1 2).pmf 1 = 1 / 2 := by rfl
                have a2 : (degW1 2).pmf 2 = 1 / 2 := by rfl
                rw [a0, a1, a2, negPLogP_div (by norm_num) (by norm_num), hlog2_1, log2_two_eq]; simp [negPLogP]; norm_num
              rw [e0, e1, e2]; ring
            linarith
          rw [hHY0X]; calc (1 / 3 : ℝ) = ∑ v : C.U 0, wV.pmf v * (postV v).pmf 2 := by rw [h2]
            _ ≤ ∑ v : C.U 0, wV.pmf v * shannonEntropy (pushforward (postV v) (sourceChannel P 0)) :=
              Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hge2 v) (wV.nonneg v)
        · rw [hst_congr hf2, hst2_Y 0]
      linarith
    linarith [hv2_le2, hHY0X, hHY1X, h3L]
  fin_cases m3 <;> dsimp only at hv3_eq hm3_2 ⊢ <;> try simp only [hf0, hf1, hf2] at hv3_eq hm3_2 ⊢
  · rw [hv3_eq, hst_congr hf0, hst0_Y 2, hc0, add_zero]
    fin_cases m1 <;> dsimp only at hv1_eq ⊢ <;> try simp only [hf0, hf1, hf2] at hv1_eq ⊢
    · rw [hv1_eq, hst_congr hf0, hst0_Y 0, hc0, add_zero]
      nlinarith [hc2_le_HX, hv2_le0, hHX, hHY0, hHY1, hHY2, h3L, h3U, h5L, h5U]
    · rw [hv1_eq, hst_congr hf1, hH1_Y 0]
      have hY2_sub_Y1 : condEntropy ((coupleAux P Q1).map (fun t => (t.2.2 1, t.1))) -
          condEntropy ((coupleAux P Q1).map (fun t => (t.2.2 0, t.1))) ≤ 1 / 2 := by
        rw [hHYV_dec 1, hHYV_dec 0, ← Finset.sum_sub_distrib]
        have hpt : ∀ v : C.U 0,
            wV.pmf v * shannonEntropy (pushforward (postV v) (sourceChannel P 1)) -
            wV.pmf v * shannonEntropy (pushforward (postV v) (sourceChannel P 0)) ≤
            wV.pmf v * ((postV v).pmf 1 + (1 / 2 : ℝ) * (postV v).pmf 2) := fun v => by
          rw [← mul_sub]; refine mul_le_mul_of_nonneg_left ?_ (wV.nonneg v)
          have hW1 : shannonEntropy (pushforward (postV v) (sourceChannel P 0)) = shannonEntropy (pushforward (postV v) degW1) :=
            shannonEntropy_pushforward_congr rfl (postV v) (sourceChannel P 0) degW1 (fun x a => congrArg (fun d => d.pmf a) (hW0_eq x))
          have hW2 : shannonEntropy (pushforward (postV v) (sourceChannel P 1)) =
              shannonEntropy (pushforward (pushforward (postV v) degW1) degD12) := by
            rw [shannonEntropy_pushforward_congr rfl (postV v) (sourceChannel P 1) degW2 (fun x a => congrArg (fun d => d.pmf a) (hW1_eq x))]
            congr 1; apply ProbDist.ext_pmf; funext y2; dsimp only [pushforward, ProbDist.snd, jointOfChannel]
            simp_rw [degW2, pushforward, ProbDist.snd, jointOfChannel, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun x _ => by ring
          rw [hW1, hW2]
          set μ := pushforward (postV v) degW1
          let J12 := jointOfChannel μ degD12
          have h12 : shannonEntropy (pushforward μ degD12) - shannonEntropy μ ≤
              condEntropy (J12.map Prod.swap) := by
            have hfst : J12.fst = μ := jointOfChannel_fst μ degD12
            have hsnd : J12.snd = pushforward μ degD12 := rfl
            have hc : condEntropy (J12.map Prod.swap) = shannonEntropy J12 - shannonEntropy μ := by
              unfold condEntropy
              have hsd : (J12.map Prod.swap).snd = μ := by
                rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; exact (fst_eq_map _).symm.trans hfst
              rw [hsd, InfoTheory.Bridge.shannonEntropy_map_injective _ (f := Prod.swap) Prod.swap_injective]
            have hnn : 0 ≤ condEntropy J12 := condEntropy_nonneg J12
            unfold condEntropy at hnn; rw [hsnd] at hnn; linarith
          have hce : condEntropy (J12.map Prod.swap) = μ.pmf 1 := by
            rw [condEntropy_swap_jointOfChannel, Fin.sum_univ_three]
            have d0 : shannonEntropy (degD12 0) = 0 := by unfold shannonEntropy; rw [Fin.sum_univ_three]; simp [degD12, negPLogP, log2]
            have d1 : shannonEntropy (degD12 1) = 1 := by
              unfold shannonEntropy; rw [Fin.sum_univ_three]
              have a0 : (degD12 1).pmf 0 = 0 := by rfl
              have a1 : (degD12 1).pmf 1 = 1 / 2 := by rfl
              have a2 : (degD12 1).pmf 2 = 1 / 2 := by rfl
              rw [a0, a1, a2, negPLogP_div (by norm_num) (by norm_num), hlog2_1, log2_two_eq]; simp [negPLogP]; norm_num
            have d2 : shannonEntropy (degD12 2) = 0 := by unfold shannonEntropy; rw [Fin.sum_univ_three]; simp [degD12, negPLogP, log2]
            rw [d0, d1, d2]; ring
          have hμ1 : μ.pmf 1 = (postV v).pmf 1 + (1 / 2 : ℝ) * (postV v).pmf 2 := by
            dsimp only [μ, pushforward, ProbDist.snd, jointOfChannel]; rw [Fin.sum_univ_three]; simp [degW1]; ring
          linarith
        refine le_trans (Finset.sum_le_sum fun v _ => hpt v) (le_of_eq ?_)
        simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ (1 / 2 : ℝ), mul_assoc, ← Finset.mul_sum]
        have h1 := hmixV 1
        have h2 := hmixV 2
        rw [degWitness_PX] at h1 h2; simp only [ProbDist.uniform, Fintype.card_fin, Nat.cast_ofNat] at h1 h2
        rw [h1, h2]; ring
      have hHX_V : condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 1 t))) ≤ sourceHX P := by
        have := condEntropy_le_shannonEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 1 t)))
        have hfst : (C.joint.map (fun t => (t.2.1, C.stageVal 1 t))).fst = P.fst := by
          rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
          trans (C.joint.map Prod.snd).map Prod.fst
          · rw [InfoTheory.Bridge.map_comp_eq]; rfl
          · rw [C.margXY]; exact (fst_eq_map _).symm
        rw [hfst] at this; exact this
      have hHY0V_nn : 0 ≤ condEntropy ((coupleAux P Q1).map (fun t => (t.2.2 0, t.1))) := condEntropy_nonneg _
      rw [hH1_Y 1] at hv2_le1
      nlinarith [hc2_le_HXV, hv2_le0, hv2_le1, hY2_sub_Y1, hHX_V, hHY0V_nn, hHX, hHY1, hHY2, h3L, h3U, h5L, h5U]
    · rw [hv1_eq, hst_congr hf2, hst2_Y 0]
      nlinarith [hc2_nn, hv2_le0, hHY0X, hHY1, hHY2, h3L, h3U, h5L, h5U]
  · rw [hv3_eq, hst_congr hf1, hH1_Y 2]
    fin_cases m1 <;> dsimp only at hv1_eq ⊢ <;> try simp only [hf0, hf1, hf2] at hv1_eq ⊢
    · rw [hv1_eq, hst_congr hf0, hst0_Y 0, hc0, add_zero]
      have hXV_sub_Y3 : condEntropy ((coupleAux P Q1).map (fun t => (t.2.1, t.1))) -
          condEntropy ((coupleAux P Q1).map (fun t => (t.2.2 2, t.1))) ≤ 2 / 3 := by
        rw [hHXV_dec, hHYV_dec 2, ← Finset.sum_sub_distrib]
        have hpt : ∀ v : C.U 0,
            wV.pmf v * shannonEntropy (postV v) -
            wV.pmf v * shannonEntropy (pushforward (postV v) (sourceChannel P 2)) ≤
            wV.pmf v * (1 - (postV v).pmf 0) := fun v => by
          rw [← mul_sub]; refine mul_le_mul_of_nonneg_left ?_ (wV.nonneg v)
          have hW3 : shannonEntropy (pushforward (postV v) (sourceChannel P 2)) = shannonEntropy (pushforward (postV v) degW3) :=
            shannonEntropy_pushforward_congr rfl (postV v) (sourceChannel P 2) degW3 (fun x a => congrArg (fun d => d.pmf a) (hW2_eq x))
          rw [hW3]
          have hH3 : shannonEntropy (pushforward (postV v) degW3) = binaryEntropy ((postV v).pmf 0) := by
            unfold shannonEntropy binaryEntropy; rw [Fin.sum_univ_two]
            have p0 : (pushforward (postV v) degW3).pmf 0 = (postV v).pmf 0 := by
              simp [pushforward, ProbDist.snd, jointOfChannel, degW3, degW2, degW1, degD12, degD23, Fin.sum_univ_three]
            have p1 : (pushforward (postV v) degW3).pmf 1 = 1 - (postV v).pmf 0 := by
              have hsum := (postV v).sum_one; rw [Fin.sum_univ_three] at hsum
              have : (pushforward (postV v) degW3).pmf 1 = (postV v).pmf 1 + (postV v).pmf 2 := by
                simp [pushforward, ProbDist.snd, jointOfChannel, degW3, degW2, degW1, degD12, degD23, Fin.sum_univ_three]; ring
              linarith
            rw [p0, p1]
          rw [hH3]
          by_cases hs : (postV v).pmf 0 < 1
          · rw [shannonEntropy_fin3_split (postV v) hs]
            have h1ms : 0 < 1 - (postV v).pmf 0 := by linarith
            have hr0 : 0 ≤ (postV v).pmf 1 / (1 - (postV v).pmf 0) := div_nonneg ((postV v).nonneg 1) h1ms.le
            have hr1 : (postV v).pmf 1 / (1 - (postV v).pmf 0) ≤ 1 := by
              rw [div_le_one h1ms]; have hsum := (postV v).sum_one; rw [Fin.sum_univ_three] at hsum
              linarith [(postV v).nonneg 2]
            have hle1 := binaryEntropy_le_one_local hr0 hr1
            nlinarith
          · have hs1 : (postV v).pmf 0 = 1 := le_antisymm
              (by have hsum := (postV v).sum_one; rw [Fin.sum_univ_three] at hsum; linarith [(postV v).nonneg 1, (postV v).nonneg 2])
              (not_lt.mp hs)
            have h10 : (postV v).pmf 1 = 0 := by
              have hsum := (postV v).sum_one; rw [Fin.sum_univ_three] at hsum; linarith [(postV v).nonneg 1, (postV v).nonneg 2]
            have h20 : (postV v).pmf 2 = 0 := by
              have hsum := (postV v).sum_one; rw [Fin.sum_univ_three] at hsum; linarith [(postV v).nonneg 1, (postV v).nonneg 2]
            unfold shannonEntropy binaryEntropy; rw [Fin.sum_univ_three, hs1, h10, h20]; simp [negPLogP, log2]
        refine le_trans (Finset.sum_le_sum fun v _ => hpt v) (le_of_eq ?_)
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, wV.sum_one]
        have h0 := hmixV 0
        rw [degWitness_PX] at h0; simp only [ProbDist.uniform, Fintype.card_fin, Nat.cast_ofNat] at h0
        rw [h0]; ring
      rw [hH1_X] at hc2_le_HXV; rw [hH1_Y 1] at hv2_le1
      nlinarith [hc2_le_HXV, hv2_le1, hXV_sub_Y3, hY2V_sub_Y3, hHY0, h3L]
    · rw [hv1_eq, hst_congr hf1, hH1_Y 0]
      rw [hH1_X] at hc2_le_HXV; rw [hH1_Y 1] at hv2_le1
      have hPhi_avg :
          condEntropy ((coupleAux P Q1).map (fun t => (t.2.1, t.1))) -
          3 * condEntropy ((coupleAux P Q1).map (fun t => (t.2.2 0, t.1))) +
          4 * condEntropy ((coupleAux P Q1).map (fun t => (t.2.2 1, t.1))) -
          5 * condEntropy ((coupleAux P Q1).map (fun t => (t.2.2 2, t.1))) ≤ 1591741 / 10 ^ 6 := by
        rw [hHXV_dec, hHYV_dec 0, hHYV_dec 1, hHYV_dec 2]
        have hpt : ∀ v : C.U 0,
            shannonEntropy (postV v) -
            3 * shannonEntropy (pushforward (postV v) (sourceChannel P 0)) +
            4 * shannonEntropy (pushforward (postV v) (sourceChannel P 1)) -
            5 * shannonEntropy (pushforward (postV v) (sourceChannel P 2)) ≤
            ((31 : ℝ) / 40 + (11142 : ℝ) / 10 ^ 8) * (1 - (postV v).pmf 0) +
            (129 : ℝ) / 40 * (postV v).pmf 1 := fun v => by
          set q := postV v
          have hW1 : shannonEntropy (pushforward q (sourceChannel P 0)) = shannonEntropy (pushforward q degW1) :=
            shannonEntropy_pushforward_congr rfl q (sourceChannel P 0) degW1 (fun x a => congrArg (fun d => d.pmf a) (hW0_eq x))
          have hW2 : shannonEntropy (pushforward q (sourceChannel P 1)) = shannonEntropy (pushforward q degW2) :=
            shannonEntropy_pushforward_congr rfl q (sourceChannel P 1) degW2 (fun x a => congrArg (fun d => d.pmf a) (hW1_eq x))
          have hW3 : shannonEntropy (pushforward q (sourceChannel P 2)) = shannonEntropy (pushforward q degW3) :=
            shannonEntropy_pushforward_congr rfl q (sourceChannel P 2) degW3 (fun x a => congrArg (fun d => d.pmf a) (hW2_eq x))
          rw [hW1, hW2, hW3]
          have hp0_1 : (pushforward q degW1).pmf 0 = q.pmf 0 := by simp [pushforward, ProbDist.snd, jointOfChannel, degW1, Fin.sum_univ_three]
          have hp0_2 : (pushforward q degW2).pmf 0 = q.pmf 0 := by simp [pushforward, ProbDist.snd, jointOfChannel, degW2, degW1, degD12, Fin.sum_univ_three]
          have hH3 : shannonEntropy (pushforward q degW3) = binaryEntropy (q.pmf 0) := by
            unfold shannonEntropy binaryEntropy; rw [Fin.sum_univ_two]
            have p0 : (pushforward q degW3).pmf 0 = q.pmf 0 := by
              simp [pushforward, ProbDist.snd, jointOfChannel, degW3, degW2, degW1, degD12, degD23, Fin.sum_univ_three]
            have p1 : (pushforward q degW3).pmf 1 = 1 - q.pmf 0 := by
              have hsum := q.sum_one; rw [Fin.sum_univ_three] at hsum
              have : (pushforward q degW3).pmf 1 = q.pmf 1 + q.pmf 2 := by
                simp [pushforward, ProbDist.snd, jointOfChannel, degW3, degW2, degW1, degD12, degD23, Fin.sum_univ_three]; ring
              linarith
            rw [p0, p1]
          rw [hH3]
          by_cases hs : q.pmf 0 < 1
          · have h1ms : 0 < 1 - q.pmf 0 := by linarith
            have hsum := q.sum_one; rw [Fin.sum_univ_three] at hsum
            set r := q.pmf 1 / (1 - q.pmf 0)
            have hr0 : 0 ≤ r := div_nonneg (q.nonneg 1) h1ms.le
            have hr1 : r ≤ 1 := by rw [div_le_one h1ms]; linarith [q.nonneg 2]
            have hq1_1 : (pushforward q degW1).pmf 1 / (1 - q.pmf 0) = (1 + r) / 2 := by
              have : (pushforward q degW1).pmf 1 = q.pmf 1 + (1 / 2 : ℝ) * q.pmf 2 := by
                simp [pushforward, ProbDist.snd, jointOfChannel, degW1, Fin.sum_univ_three]; ring
              rw [this]; dsimp only [r]; field_simp [h1ms.ne']; linarith
            have hq1_2 : (pushforward q degW2).pmf 1 / (1 - q.pmf 0) = (1 + r) / 4 := by
              have : (pushforward q degW2).pmf 1 = (1 / 2 : ℝ) * q.pmf 1 + (1 / 4 : ℝ) * q.pmf 2 := by
                dsimp only [pushforward, ProbDist.snd, jointOfChannel, degW2, degW1, degD12]
                rw [Fin.sum_univ_three]; simp only [Fin.sum_univ_three]; norm_num; ring
              rw [this]; dsimp only [r]; field_simp [h1ms.ne']; linarith
            rw [shannonEntropy_fin3_split q hs,
              shannonEntropy_fin3_split (pushforward q degW1) (by rw [hp0_1]; exact hs), hp0_1, hq1_1,
              shannonEntropy_fin3_split (pushforward q degW2) (by rw [hp0_2]; exact hs), hp0_2, hq1_2]
            have hψ := hcert r hr0 hr1
            unfold branch11Psi branch11Line at hψ
            have hs_nn : 0 ≤ binaryEntropy (q.pmf 0) := binaryEntropy_nonneg_local (q.nonneg 0) (by linarith)
            have hmul : (1 - q.pmf 0) * r = q.pmf 1 := mul_div_cancel₀ _ h1ms.ne'
            have hscaled := mul_le_mul_of_nonneg_left hψ h1ms.le
            linarith [hscaled, hmul, hs_nn]
          · have hs1 : q.pmf 0 = 1 := le_antisymm
              (by have hsum := q.sum_one; rw [Fin.sum_univ_three] at hsum; linarith [q.nonneg 1, q.nonneg 2])
              (not_lt.mp hs)
            have h10 : q.pmf 1 = 0 := by
              have hsum := q.sum_one; rw [Fin.sum_univ_three] at hsum; linarith [q.nonneg 1, q.nonneg 2]
            have h20 : q.pmf 2 = 0 := by
              have hsum := q.sum_one; rw [Fin.sum_univ_three] at hsum; linarith [q.nonneg 1, q.nonneg 2]
            have hHq : shannonEntropy q = 0 := by
              unfold shannonEntropy; rw [Fin.sum_univ_three, hs1, h10, h20]; simp [negPLogP, log2]
            have hHW1 : shannonEntropy (pushforward q degW1) = 0 := by
              unfold shannonEntropy; rw [Fin.sum_univ_three]
              simp [pushforward, ProbDist.snd, jointOfChannel, degW1, Fin.sum_univ_three, hs1, h10, h20, negPLogP, log2]
            have hHW2 : shannonEntropy (pushforward q degW2) = 0 := by
              unfold shannonEntropy; rw [Fin.sum_univ_three]
              simp [pushforward, ProbDist.snd, jointOfChannel, degW2, degW1, degD12, Fin.sum_univ_three, hs1, h10, h20, negPLogP, log2]
            have hb1 : binaryEntropy 1 = 0 := by simp [binaryEntropy, negPLogP, log2]
            rw [hHq, hHW1, hHW2, hs1, h10, hb1]; norm_num
        have hsum_le : ∑ v : C.U 0, wV.pmf v * (shannonEntropy (postV v) -
            3 * shannonEntropy (pushforward (postV v) (sourceChannel P 0)) +
            4 * shannonEntropy (pushforward (postV v) (sourceChannel P 1)) -
            5 * shannonEntropy (pushforward (postV v) (sourceChannel P 2))) ≤
            ∑ v : C.U 0, wV.pmf v * (((31 : ℝ) / 40 + (11142 : ℝ) / 10 ^ 8) * (1 - (postV v).pmf 0) +
              (129 : ℝ) / 40 * (postV v).pmf 1) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hpt v) (wV.nonneg v)
        have hLHS_rew : (∑ v : C.U 0, wV.pmf v * shannonEntropy (postV v)) -
            3 * (∑ v : C.U 0, wV.pmf v * shannonEntropy (pushforward (postV v) (sourceChannel P 0))) +
            4 * (∑ v : C.U 0, wV.pmf v * shannonEntropy (pushforward (postV v) (sourceChannel P 1))) -
            5 * (∑ v : C.U 0, wV.pmf v * shannonEntropy (pushforward (postV v) (sourceChannel P 2))) =
            ∑ v : C.U 0, wV.pmf v * (shannonEntropy (postV v) -
              3 * shannonEntropy (pushforward (postV v) (sourceChannel P 0)) +
              4 * shannonEntropy (pushforward (postV v) (sourceChannel P 1)) -
              5 * shannonEntropy (pushforward (postV v) (sourceChannel P 2))) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ => by ring
        have hRHS_eq : ∑ v : C.U 0, wV.pmf v * (((31 : ℝ) / 40 + (11142 : ℝ) / 10 ^ 8) * (1 - (postV v).pmf 0) +
            (129 : ℝ) / 40 * (postV v).pmf 1) =
            ((31 : ℝ) / 40 + (11142 : ℝ) / 10 ^ 8) * (2 / 3) + (129 : ℝ) / 40 * (1 / 3) := by
          have h0 := hmixV 0
          have h1 := hmixV 1
          rw [degWitness_PX] at h0 h1; simp only [ProbDist.uniform, Fintype.card_fin, Nat.cast_ofNat] at h0 h1
          have ha : ∑ v : C.U 0, wV.pmf v * (1 - (postV v).pmf 0) = 2 / 3 := by
            simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, wV.sum_one, h0]; ring
          have hb : ∑ v : C.U 0, wV.pmf v * (postV v).pmf 1 = 1 / 3 := by exact h1
          calc ∑ v : C.U 0, wV.pmf v * (((31 : ℝ) / 40 + (11142 : ℝ) / 10 ^ 8) * (1 - (postV v).pmf 0) +
                  (129 : ℝ) / 40 * (postV v).pmf 1)
              = ((31 : ℝ) / 40 + (11142 : ℝ) / 10 ^ 8) * (∑ v : C.U 0, wV.pmf v * (1 - (postV v).pmf 0)) +
                (129 : ℝ) / 40 * (∑ v : C.U 0, wV.pmf v * (postV v).pmf 1) := by
                simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun v _ => by ring
            _ = _ := by rw [ha, hb]
        rw [hLHS_rew]; linarith [hsum_le, hRHS_eq]
      linarith [hc2_le_HXV, hv2_le1, hc1_nn, hPhi_avg]
    · rw [hv1_eq, hst_congr hf2, hst2_Y 0]
      have hY3V_nn : 0 ≤ condEntropy ((coupleAux P Q1).map (fun t => (t.2.2 2, t.1))) := condEntropy_nonneg _
      rw [hH1_Y 1] at hv2_le1
      nlinarith [hv2_le2, hv2_le1, hc1_nn, hY2V_sub_Y3, hY3V_nn, hHY0X, hHY1X, h3L]
  · contradiction

/-- **Theorem 3(b)(ii) (`thm:hierarchy` part (b)(ii))**:
    Strict separation `conv R_1(P) ⊊ conv R_2(P)` on `w₀ > 0` for the stochastically degraded
    ternary source `degWitnessSource` and `w = (1, -3, 4, -5)`, assuming only the certified
    1D rational-interval bound `Branch11IntervalBound` for branch `(1, 1)`. -/
theorem hierarchy_part_b_ii (hcert : Branch11IntervalBound) :
    let P := degWitnessSource
    let w : Fin 4 → ℝ := ![1, -3, 4, -5]
    (∀ v ∈ convexHull ℝ (Rm P 1), dot w v ≤ 1591741 / 10 ^ 6) ∧
    (∃ v ∈ Rm P 2, (1605912 : ℝ) / 10 ^ 6 ≤ dot w v) ∧
    (1605912 : ℝ) / 10 ^ 6 ≤ kSourceSupport P w := by
  intro P w
  have hR2_wit := hdeg_R2_wit
  have hR1_le := hdeg_R1_le hcert
  have hcvx : Convex ℝ { v : Fin 4 → ℝ | dot w v ≤ 1591741 / 10 ^ 6 } := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    change dot w (a • u₁ + b • u₂) ≤ 1591741 / 10 ^ 6
    have hlin : dot w (a • u₁ + b • u₂) = a * dot w u₁ + b * dot w u₂ := by
      unfold dot
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring) (Finset.sum_congr rfl fun _ _ => by ring)
    have h1 : dot w u₁ ≤ 1591741 / 10 ^ 6 := hu₁
    have h2 : dot w u₂ ≤ 1591741 / 10 ^ 6 := hu₂
    rw [hlin]; nlinarith
  have hsup_ge : (1605912 : ℝ) / 10 ^ 6 ≤ kSourceSupport P w := by
    obtain ⟨v, hv2, hge⟩ := hR2_wit
    have hv_reg : v ∈ kSourceRegion P :=
      RparStoch_clconv_subset_kSourceRegion P
        (subset_closure (subset_convexHull ℝ _ (Rm_subset_RparStoch P 2 hv2)))
    exact le_trans hge (dot_le_kSourceSupport P w hv_reg)
  exact ⟨fun v hv => convexHull_min (fun u hu => hR1_le u hu) hcvx hv, hR2_wit, hsup_ge⟩

/-- The two-stage maximum equals the support in the degraded ternary separation. -/
theorem hierarchy_part_b_ii_attainment :
    IsGreatest (dot (![1, -3, 4, -5] : Fin 4 → ℝ) '' Rm degWitnessSource 2)
      (kSourceSupport degWitnessSource ![1, -3, 4, -5]) := by
  obtain ⟨h12, h23⟩ := degWitness_degradation
  exact Rm_support_isGreatest_of_attained degWitnessSource _
    ((fully_degraded_exact degWitnessSource degD12 degD23 h12 h23).2.1 ![1, -3, 4, -5])

/-- The printed ternary hierarchy chain, with both maxima attained. -/
theorem hierarchy_part_b_ii_exact (hcert : Branch11IntervalBound) :
    let w : Fin 4 → ℝ := ![1, -3, 4, -5]
    ∃ a, IsGreatest (dot w '' convexHull ℝ (Rm degWitnessSource 1)) a ∧
      a ≤ 1591741 / 10 ^ 6 ∧
      (1605912 : ℝ) / 10 ^ 6 ≤ kSourceSupport degWitnessSource w ∧
      IsGreatest (dot w '' Rm degWitnessSource 2) (kSourceSupport degWitnessSource w) ∧
      (14171 : ℝ) / 10 ^ 6 ≤ kSourceSupport degWitnessSource w - a ∧
      convexHull ℝ (Rm degWitnessSource 1) ⊂ convexHull ℝ (Rm degWitnessSource 2) := by
  intro w
  obtain ⟨a, ha⟩ := Rm_one_score_attains degWitnessSource w
  obtain ⟨v, hv, hscore⟩ := ha.1
  obtain ⟨h1, _, h2⟩ := hierarchy_part_b_ii hcert
  have hUpper : a ≤ 1591741 / 10 ^ 6 := hscore ▸ h1 v hv
  have hLower : (1605912 : ℝ) / 10 ^ 6 ≤ kSourceSupport degWitnessSource w := h2
  have hStrict := hierarchy_stage_strict_of_score degWitnessSource w
    (fun v hv => (h1 v hv).trans_lt ((by norm_num : (1591741 : ℝ) / 10 ^ 6 < 1605912 / 10 ^ 6).trans_le hLower))
    hierarchy_part_b_ii_attainment.1
  exact ⟨a, ha, hUpper, hLower, hierarchy_part_b_ii_attainment, by linarith only [hUpper, hLower], hStrict⟩

end InfoTheory.PaperProofs.FourSourceEntropyBinning

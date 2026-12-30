import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.SolvableNoisy
import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.SwitchingRayMaximum
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.ComputeEval

/-! Uniform rational approximation of the noisy switching ray maximum. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.MacDeterministicMaximalErrorCapacity
open InfoTheory.PaperProofs.Dmbc (approxLog approxTerm approxLog_error approxTerm_error entropy_modulus)

namespace InfoTheory.PaperProofs.MacMaxErrorSwitching

/-- The capacity in Theorem 1 equals the rectangle rate at some maximizing
controller distribution. The same formula applies to rays on either axis. -/
theorem solvableGroupSwitching_rayCapacity_maximum
    {G S : Type*} [Group G] [Fintype G] [Group.IsSolvable G]
    [Fintype S] [Nonempty S] [DecidableEq S]
    (H : S → Type*) [∀ s, Group (H s)] [∀ s, Fintype (H s)]
    (π : ∀ s : S, G →* H s) (hπ : ∀ s : S, Function.Surjective (π s))
    (P_N : ∀ s : S, ProbDist (H s))
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : 0 < α + β) :
    ∃ Q₀ : ProbDist S,
      macMaxErrorRayCapacity (noisyGroupQuotientMAC H π P_N) α β =
        rayRectangleRate α β (expectedRate (noisySwitchingRates H P_N) Q₀) (shannonEntropy Q₀) ∧
      ∀ Q : ProbDist S,
        rayRectangleRate α β (expectedRate (noisySwitchingRates H P_N) Q) (shannonEntropy Q) ≤
          rayRectangleRate α β (expectedRate (noisySwitchingRates H P_N) Q₀) (shannonEntropy Q₀) := by
  rw [solvableGroupSwitching_rayCapacity H π hπ P_N hα hβ hsum]
  exact switchingRay_maximum _ (noisySwitchingRates_nonneg H P_N) hα hβ hsum

section RationalEvaluation

variable {S : Type} [Fintype S] [DecidableEq S] [Inhabited S]
variable (H : S → Type) [∀ s, Group (H s)] [∀ s, Fintype (H s)]

private def gridSize (n : ℕ) : ℕ := (Fintype.card S + 1) * n * n

private def evaluationBudget : ℕ :=
  1 + 6 * Fintype.card S + 3 * ∑ s, Fintype.card (H s)

private def approximationPrecision (α β ε : ℚ) : ℕ :=
  ⌈(evaluationBudget H : ℚ) * (1 + α⁻¹ + β⁻¹) / ε⌉₊ + 1

private def rationalRayRate (α β a h : ℚ) : ℚ :=
  if α = 0 then h / β else if β = 0 then a / α else min (a / α) (h / β)

private def rationalStateRate (P : ∀ s, H s → ℚ) (n : ℕ) (s : S) : ℚ :=
  approxLog n (Fintype.card (H s)) - ∑ z, approxTerm n (P s z)

private def rationalGridScore (P : ∀ s, H s → ℚ) (α β : ℚ) (n : ℕ)
    (q : S → Fin (gridSize (S := S) n + 1)) : ℚ :=
  rationalRayRate α β
    (∑ s, Dmbc.decode q s * rationalStateRate H P n s)
    (∑ s, approxTerm n (Dmbc.decode q s))

/-- A finite rational algorithm using controller-grid scores and the certified
bounded-integer approximation to logarithms. -/
def approximateSwitchingRay (P : ∀ s, H s → ℚ) (α β ε : ℚ) : ℚ :=
  let n := approximationPrecision H α β ε
  Finset.univ.fold max 0 (rationalGridScore H P α β n)

private theorem rat_rayRate_eq (α β a h : ℚ) :
    (rationalRayRate α β a h : ℝ) = rayRectangleRate α β a h := by
  by_cases hα : α = 0
  · simp [rationalRayRate, rayRectangleRate, hα, Rat.cast_div]
  by_cases hβ : β = 0
  · simp [rationalRayRate, rayRectangleRate, hα, hβ, Rat.cast_div]
  simp [rationalRayRate, rayRectangleRate, hα, hβ, Rat.cast_div, Rat.cast_min]

private theorem rayRate_stability {α β a h a' h' δ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hδ : 0 ≤ δ) (ha : |a - a'| ≤ δ) (hh : |h - h'| ≤ δ) :
    |rayRectangleRate α β a h - rayRectangleRate α β a' h'| ≤
      δ * (1 + α⁻¹ + β⁻¹) := by
  have hαinv := inv_nonneg.mpr hα
  have hβinv := inv_nonneg.mpr hβ
  have hdata : |a / α - a' / α| ≤ δ * (1 + α⁻¹ + β⁻¹) := by
    rw [← sub_div, abs_div, abs_of_nonneg hα, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right ha hαinv).trans
      (mul_le_mul_of_nonneg_left (by linarith) hδ)
  have hentropy : |h / β - h' / β| ≤ δ * (1 + α⁻¹ + β⁻¹) := by
    rw [← sub_div, abs_div, abs_of_nonneg hβ, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right hh hβinv).trans
      (mul_le_mul_of_nonneg_left (by linarith) hδ)
  by_cases hαzero : α = 0
  · simpa only [rayRectangleRate, hαzero, if_true] using hentropy
  by_cases hβzero : β = 0
  · simpa only [rayRectangleRate, hαzero, hβzero, if_true, if_false] using hdata
  simpa only [rayRectangleRate, hαzero, hβzero, if_false] using
    (abs_min_sub_min_le_max _ _ _ _).trans (max_le hdata hentropy)

private theorem pmf_in_unit {A : Type*} [Fintype A] (P : ProbDist A) (a : A) :
    P.pmf a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨P.nonneg a, P.sum_one ▸ Finset.single_le_sum (fun x _ => P.nonneg x) (Finset.mem_univ a)⟩

private theorem capacity_le_card (P : ∀ s, ProbDist (H s)) (s : S) :
    noisySwitchingRates H P s ≤ 2 * (Fintype.card (H s) : ℝ) := by
  have hlog := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by norm_num at hlog; linarith
  have hk : (0 : ℝ) < Fintype.card (H s) := Nat.cast_pos.mpr Fintype.card_pos
  have hbound : Real.logb 2 (Fintype.card (H s) : ℝ) ≤ 2 * (Fintype.card (H s) : ℝ) := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
    nlinarith [Real.log_le_sub_one_of_pos hk, mul_le_mul_of_nonneg_left hlog2 hk.le]
  exact (sub_le_self _ (shannonEntropy_nonneg _)).trans hbound

private theorem rationalStateRate_error
    (P : ∀ s, ProbDist (H s)) (p : ∀ s, H s → ℚ)
    (hp : ∀ s z, (p s z : ℝ) = (P s).pmf z) (s : S) {n : ℕ} (hn : 0 < n) :
    |(rationalStateRate H p n s : ℝ) - noisySwitchingRates H P s| ≤
      (Fintype.card (H s) + 1 : ℝ) * (1 / n) := by
  have hcard : (1 : ℚ) ≤ Fintype.card (H s) := by exact_mod_cast Fintype.card_pos
  have hlog := approxLog_error hcard hn
  have hent : |(∑ z, (approxTerm n (p s z) : ℝ)) - shannonEntropy (P s)| ≤
      (Fintype.card (H s) : ℝ) * (1 / n) := by
    unfold shannonEntropy
    apply Dmbc.sum_error
    intro z
    obtain ⟨h0, h1⟩ := pmf_in_unit (P s) z
    rw [← hp s z] at h0 h1 ⊢
    exact approxTerm_error (by exact_mod_cast h0) (by exact_mod_cast h1) hn
  simp only [rationalStateRate, Rat.cast_sub, Rat.cast_sum, Rat.cast_natCast, noisySwitchingRates]
  have h := Dmbc.dif_error hlog hent
  simpa only [Rat.cast_natCast, Real.logb, log2, add_mul, one_mul, add_comm] using h

private theorem gridScore_error
    (P : ∀ s, ProbDist (H s)) (p : ∀ s, H s → ℚ)
    (hp : ∀ s z, (p s z : ℝ) = (P s).pmf z) (Q : ProbDist S)
    {α β : ℚ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {n : ℕ} (hn : 0 < n)
    (q : S → Fin (gridSize (S := S) n + 1))
    (hgrid : ∀ s, |(Dmbc.decode q s : ℝ) - Q.pmf s| ≤ (1 / (n : ℝ)) * (1 / n)) :
    |(rationalGridScore H p α β n q : ℝ) -
      rayRectangleRate α β (expectedRate (noisySwitchingRates H P) Q) (shannonEntropy Q)| ≤
      ((evaluationBudget H : ℝ) * (1 / n)) * (1 + (α : ℝ)⁻¹ + (β : ℝ)⁻¹) := by
  let δ : ℝ := 1 / n
  let A := fun s => (Dmbc.decode q s : ℝ)
  let c := noisySwitchingRates H P
  have ha (s : S) : A s ∈ Set.Icc (0 : ℝ) 1 :=
    mem_Icc_of_mem_stdSimplex (Dmbc.decode_simplex q) s
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδle : δ ≤ 1 :=
    (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
      (by simpa using (show (1 : ℝ) ≤ n by exact_mod_cast hn))
  have hδsq : δ * δ ≤ δ := by nlinarith
  have hC (s : S) : 0 ≤ c s := noisySwitchingRates_nonneg H P s
  have hdata (s : S) :
      |A s * (rationalStateRate H p n s : ℝ) - Q.pmf s * c s| ≤
        (3 * Fintype.card (H s) + 1 : ℝ) * δ := by
    have hs : A s * (rationalStateRate H p n s : ℝ) - Q.pmf s * c s =
        A s * ((rationalStateRate H p n s : ℝ) - c s) + (A s - Q.pmf s) * c s := by ring
    rw [hs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (ha s).1, abs_of_nonneg (hC s)]
    have h1 := (mul_le_mul_of_nonneg_left (rationalStateRate_error H P p hp s hn) (ha s).1).trans
      (mul_le_of_le_one_left (show 0 ≤ (Fintype.card (H s) + 1 : ℝ) * δ by positivity) (ha s).2)
    have h2 := (mul_le_mul_of_nonneg_right (hgrid s) (hC s)).trans
      (mul_le_mul_of_nonneg_left (capacity_le_card H P s) (by positivity : 0 ≤ δ * δ))
    have h3 := mul_le_mul_of_nonneg_right hδsq
      (show 0 ≤ 2 * (Fintype.card (H s) : ℝ) by positivity)
    linarith
  have hentropy (s : S) : |(approxTerm n (Dmbc.decode q s) : ℝ) - negPLogP (Q.pmf s)| ≤ 5 * δ := by
    obtain ⟨hdecode0, hdecode1⟩ := ha s
    change 0 ≤ (Dmbc.decode q s : ℝ) at hdecode0
    change (Dmbc.decode q s : ℝ) ≤ 1 at hdecode1
    have h1 := approxTerm_error (show 0 ≤ Dmbc.decode q s by exact_mod_cast hdecode0)
      (show Dmbc.decode q s ≤ 1 by exact_mod_cast hdecode1) hn
    have h2 := entropy_modulus (ha s) (pmf_in_unit Q s) hδ (hgrid s)
    linarith [abs_sub_le (approxTerm n (Dmbc.decode q s) : ℝ) (negPLogP (A s)) (negPLogP (Q.pmf s))]
  simp only [rationalGridScore, rat_rayRate_eq, Rat.cast_sum, Rat.cast_mul, expectedRate, shannonEntropy]
  apply rayRate_stability (by exact_mod_cast hα) (by exact_mod_cast hβ) (by positivity)
  · rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s _ => hdata s).trans ?_)
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have hs : (0 : ℝ) ≤ Fintype.card S := Nat.cast_nonneg _
    have hm := mul_nonneg hs hδ.le
    simp only [evaluationBudget, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
    linarith
  · refine (Dmbc.sum_error hentropy).trans ?_
    simp only [evaluationBudget, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ Fintype.card S by positivity) hδ.le,
      mul_nonneg (show (0 : ℝ) ≤ ∑ s, (Fintype.card (H s) : ℝ) by positivity) hδ.le]

private theorem exists_controllerGrid_close (Q : ProbDist S) {n : ℕ} (hn : 0 < n) :
    ∃ q : S → Fin (gridSize (S := S) n + 1),
      ∀ s, |(Dmbc.decode q s : ℝ) - Q.pmf s| ≤ (1 / (n : ℝ)) * (1 / n) := by
  have hm : 0 < gridSize (S := S) n := by unfold gridSize; positivity
  obtain ⟨q, hq⟩ := Dmbc.grid_row hm Q.pmf (show Q.pmf ∈ stdSimplex ℝ S from ⟨Q.nonneg, Q.sum_one⟩)
  have hval : (Fintype.card S + 1 : ℝ) / (gridSize (S := S) n : ℝ) =
      (1 / (n : ℝ)) * (1 / n) := by
    simp only [gridSize, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have hs : (Fintype.card S + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hnR, hs]
  exact ⟨q, fun s => hval ▸ hq s⟩

private theorem approximationPrecision_correct {α β ε : ℚ} (hε : 0 < ε) :
    let n := approximationPrecision H α β ε
    (evaluationBudget H : ℝ) * (1 / (n : ℝ)) * (1 + (α : ℝ)⁻¹ + (β : ℝ)⁻¹) ≤ ε := by
  intro n
  have hbound : (evaluationBudget H : ℚ) * (1 + α⁻¹ + β⁻¹) / ε ≤ (n : ℚ) := by
    exact (Nat.le_ceil _).trans (by unfold n approximationPrecision; push_cast; linarith)
  have hmul : (evaluationBudget H : ℝ) * (1 + (α : ℝ)⁻¹ + (β : ℝ)⁻¹) ≤
      (n : ℝ) * (ε : ℝ) := by
    exact_mod_cast (div_le_iff₀ hε).mp hbound
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_pos _)
  calc
    _ = ((evaluationBudget H : ℝ) * (1 + (α : ℝ)⁻¹ + (β : ℝ)⁻¹)) / n := by ring
    _ ≤ ε := (div_le_iff₀ hn).mpr (by simpa only [mul_comm] using hmul)

/-- The finite rational grid algorithm approximates the exact noisy switching
ray capacity uniformly in the channel, ray, and requested rational accuracy. -/
theorem approximateSwitchingRay_correct
    {G : Type*} [Group G] [Fintype G] [Group.IsSolvable G]
    (π : ∀ s : S, G →* H s) (hπ : ∀ s : S, Function.Surjective (π s))
    (P : ∀ s, ProbDist (H s)) (p : ∀ s, H s → ℚ)
    (hp : ∀ s z, (p s z : ℝ) = (P s).pmf z)
    {α β ε : ℚ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hRay : 0 < α + β) (hε : 0 < ε) :
    |(approximateSwitchingRay H p α β ε : ℝ) -
      macMaxErrorRayCapacity (noisyGroupQuotientMAC H π P) α β| ≤ ε := by
  let W := noisyGroupQuotientMAC H π P
  let cap := macMaxErrorRayCapacity W α β
  let n := approximationPrecision H α β ε
  let Score := rationalGridScore H p α β n
  let Out := (Finset.univ.fold max 0 Score : ℚ)
  haveI : Nonempty (Σ s : S, H s) := ⟨⟨default, 1⟩⟩
  have hc0 : 0 ≤ cap := Known.Certificates.MacDeterministicMaximalErrorCapacity.macMaxErrorRayCapacity_nonneg W
    (by exact_mod_cast hα) (by exact_mod_cast hβ) (by exact_mod_cast hRay)
  obtain ⟨Q₀, hcap, hmax⟩ := solvableGroupSwitching_rayCapacity_maximum H π hπ P
    (show (0 : ℝ) ≤ α by exact_mod_cast hα) (show (0 : ℝ) ≤ β by exact_mod_cast hβ)
    (by exact_mod_cast hRay)
  have hn : 0 < n := Nat.succ_pos _
  have hεR : 0 < (ε : ℝ) := by exact_mod_cast hε
  have hscore (Q : ProbDist S) (q : S → Fin (gridSize (S := S) n + 1))
      (h : ∀ s, |(Dmbc.decode q s : ℝ) - Q.pmf s| ≤ (1 / (n : ℝ)) * (1 / n)) :
      |(Score q : ℝ) -
        rayRectangleRate α β (expectedRate (noisySwitchingRates H P) Q) (shannonEntropy Q)| ≤ ε :=
    (gridScore_error H P p hp Q hα hβ hn q h).trans (approximationPrecision_correct H hε)
  have hscoreUpper (q : S → Fin (gridSize (S := S) n + 1)) : (Score q : ℝ) ≤ cap + ε := by
    have hq := Dmbc.decode_simplex q
    let Q : ProbDist S := ⟨fun s => Dmbc.decode q s, hq.1, hq.2⟩
    have hSame (s : S) : |(Dmbc.decode q s : ℝ) - Q.pmf s| ≤ (1 / (n : ℝ)) * (1 / n) := by
      change |(Dmbc.decode q s : ℝ) - Dmbc.decode q s| ≤ _
      rw [sub_self, abs_zero]
      positivity
    have herr := (abs_le.mp (hscore Q q hSame)).2
    have hopt := hmax Q
    rw [← hcap] at hopt
    change _ ≤ cap at hopt
    linarith
  have hupper (T : Finset (S → Fin (gridSize (S := S) n + 1))) :
      ((T.fold max 0 Score : ℚ) : ℝ) ≤ cap + ε := by
    classical
    induction T using Finset.induction_on with
    | empty => simpa using add_nonneg hc0 hεR.le
    | insert q T hq ih =>
      rw [Finset.fold_insert hq, Rat.cast_max]
      exact max_le (hscoreUpper q) ih
  obtain ⟨q, hq⟩ := exists_controllerGrid_close Q₀ hn
  have herr := hscore Q₀ q hq
  rw [← hcap] at herr
  have hsample : (Score q : ℝ) ≤ (Out : ℝ) := by
    have hq_max : Score q ≤ Out :=
      (Finset.le_fold_max (c := Score q)).mpr (Or.inr ⟨q, Finset.mem_univ _, le_rfl⟩)
    exact_mod_cast hq_max
  change |(Out : ℝ) - cap| ≤ ε
  rw [abs_le]
  constructor <;> linarith [hupper Finset.univ, (abs_le.mp herr).1]

/-- A rational transition array supplies the rational noise law through its
identity-input rows. -/
theorem approximateSwitchingRay_of_rational_transitions
    {G : Type*} [Group G] [Fintype G] [Group.IsSolvable G]
    (π : ∀ s : S, G →* H s) (hπ : ∀ s : S, Function.Surjective (π s))
    (P : ∀ s, ProbDist (H s))
    (r : (G × S) → (Σ s, H s) → ℚ)
    (hr : ∀ x y, (r x y : ℝ) = (noisyGroupQuotientMAC H π P).trans x y)
    {α β ε : ℚ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hRay : 0 < α + β) (hε : 0 < ε) :
    |(approximateSwitchingRay H (fun s z => r (1, s) ⟨s, z⟩) α β ε : ℝ) -
      macMaxErrorRayCapacity (noisyGroupQuotientMAC H π P) α β| ≤ ε := by
  apply approximateSwitchingRay_correct H π hπ P _ _ hα hβ hRay hε
  intro s z
  simp [hr, noisyGroupQuotientMAC]

/-- Decide a rational threshold query with a promised margin of `1/(prec+1)`. -/
def switchingRayPromiseDecision (p : ∀ s, H s → ℚ) (α β threshold : ℚ) (prec : ℕ) : Bool :=
  decide (approximateSwitchingRay H p α β (1 / (2 * ((prec + 1 : ℕ) : ℚ))) ≤ threshold)

theorem switchingRayPromiseDecision_correct
    {G : Type*} [Group G] [Fintype G] [Group.IsSolvable G]
    (π : ∀ s : S, G →* H s) (hπ : ∀ s : S, Function.Surjective (π s))
    (P : ∀ s, ProbDist (H s)) (p : ∀ s, H s → ℚ)
    (hp : ∀ s z, (p s z : ℝ) = (P s).pmf z)
    {α β : ℚ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hRay : 0 < α + β)
    (threshold : ℚ) (prec : ℕ) :
    let cap := macMaxErrorRayCapacity (noisyGroupQuotientMAC H π P) α β
    let gap : ℝ := 1 / ((prec + 1 : ℕ) : ℝ)
    (cap ≤ (threshold : ℝ) - gap → switchingRayPromiseDecision H p α β threshold prec = true) ∧
      ((threshold : ℝ) + gap ≤ cap → switchingRayPromiseDecision H p α β threshold prec = false) := by
  intro cap gap
  let ε : ℚ := 1 / (2 * ((prec + 1 : ℕ) : ℚ))
  have hε : 0 < ε := by unfold ε; positivity
  have hhalf : (ε : ℝ) < gap := by
    have hp' : 0 < ((prec + 1 : ℕ) : ℝ) := by positivity
    simp only [ε, gap, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
    exact div_lt_div_of_pos_left zero_lt_one hp' (by linarith)
  have hval := abs_le.mp (approximateSwitchingRay_correct H π hπ P p hp hα hβ hRay hε)
  change -(ε : ℝ) ≤ (approximateSwitchingRay H p α β ε : ℝ) - cap ∧
    (approximateSwitchingRay H p α β ε : ℝ) - cap ≤ (ε : ℝ) at hval
  constructor
  · intro h
    have hlt : (approximateSwitchingRay H p α β ε : ℝ) ≤ (threshold : ℝ) := by
      linarith [hval.2]
    have hltQ : approximateSwitchingRay H p α β ε ≤ threshold := by exact_mod_cast hlt
    exact decide_eq_true hltQ
  · intro h
    have hlt : (threshold : ℝ) < (approximateSwitchingRay H p α β ε : ℝ) := by
      linarith [hval.1]
    have hltQ : threshold < approximateSwitchingRay H p α β ε := by exact_mod_cast hlt
    exact decide_eq_false_iff_not.mpr (not_le.mpr hltQ)

run_cmd do
  for result in #[``solvableGroupSwitching_rayCapacity_maximum, ``approximateSwitchingRay_correct, ``approximateSwitchingRay_of_rational_transitions,
      ``switchingRayPromiseDecision_correct] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on non-standard axiom {ax}"

end RationalEvaluation

end InfoTheory.PaperProofs.MacMaxErrorSwitching

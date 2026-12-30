import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.Budgets
import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.CitedInputs
import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.Lift
import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.SourceInfo

/-! The exponential separation (Theorem 2) and its corollary on compression. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.BooleanExternalIcSeparation

open InfoTheory

noncomputable section

/-- Input distributions of the hidden layers game with parameter `k`. -/
abbrev HiddenLaw (k : ℕ) :=
  ProbDist (AliceInput k (hiddenHeight k) × BobInput k (hiddenHeight k))

/-- The planted law `μ_k`, with gadget width `q = 4k`. -/
def separationLaw (k : ℕ) (η : HiddenLaw k) :
    ProbDist (LiftedAlice k (hiddenHeight k) × LiftedBob k (hiddenHeight k)) :=
  plantedLaw (ι := Fin (4 * k)) η (validLeaves k (hiddenHeight k))

/-- The total Boolean function `f_k`. -/
def separationFunction (k : ℕ) :
    LiftedAlice k (hiddenHeight k) × LiftedBob k (hiddenHeight k) → Bool :=
  liftedFunction (validLeaves k (hiddenHeight k)) (validLeaves_nonempty k (hiddenHeight k))

/-- Theorem 2 (given the two cited theorems). For all large `k` there is a law `η_k` such that
the total Boolean function `f_k` under `μ_k` has (a) a zero-error private-coin protocol of
external information at most `12k+2`, and (b) no protocol of length at most `⌊2^k/(32k)⌋` with
distributional error at most `1/3`. The lower bound `4k+1` on the external information in (a) is
used in the corollary. -/
theorem exponential_separation (hKLM : GlobalLevelInequality) (hGKR : HiddenLayersHardness) :
    ∃ k₀ : ℕ, 16 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → ∃ η : HiddenLaw k,
      (∃ (D : ℕ) (PA PB : Type) (_ : Fintype PA) (_ : Fintype PB)
        (π : BoolProtocol (LiftedAlice k (hiddenHeight k)) (LiftedBob k (hiddenHeight k)) D
          Unit PA PB),
        (∀ r t T, π.owner r t T = decide (t % 2 = 0)) ∧
        π.error (separationLaw k η) (separationFunction k) = 0 ∧
        (4 * k + 1 : ℝ) ≤ π.extInfo D (separationLaw k η) ∧
        π.extInfo D (separationLaw k η) ≤ 12 * k + 2) ∧
      ∀ D : ℕ, HasBoolProtocol (separationLaw k η) (separationFunction k) D (1 / 3) →
        2 ^ k / (32 * k) < D := by
  obtain ⟨C₀, hC₀, hlift⟩ := search_to_boolean_lift hKLM
  obtain ⟨k₁, _, hhard⟩ := hGKR
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (64 * C₀) (by norm_num : (1 : ℝ) < 2)
  refine ⟨max 16 (max k₁ m), le_max_left _ _, fun k hk => ?_⟩
  have hk16 : 16 ≤ k := (le_max_left _ _).trans hk
  have hk1 : k₁ ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
  have hkm : m ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
  obtain ⟨η, hη⟩ := hhard k hk1
  refine ⟨η, ?_, fun D hD => ?_⟩
  · obtain ⟨π, h1, h2, h3, h4⟩ := source_protocol k (hiddenHeight k) η
    exact ⟨_, _, _, _, _, π, h1, h2, h3, h4⟩
  · by_contra! hle
    have hD' : HasBoolProtocol (separationLaw k η) (separationFunction k) (bitBudget k) (1 / 3) :=
      hD.mono hle
    have hcost := scalar_hash_cost k hk16
    have hspec : 64 * C₀ * ((bitBudget k + 16 : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (((4 * k : ℕ) : ℝ) / 2) := by
      have h1 : (2 : ℝ) ^ (((4 * k : ℕ) : ℝ) / 2) = 2 ^ k * 2 ^ k := by
        rw [show ((4 * k : ℕ) : ℝ) / 2 = ((2 * k : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, two_mul, pow_add]
      have h2 : ((bitBudget k + 16 : ℕ) : ℝ) ≤ 2 ^ k := by exact_mod_cast hcost.1.le
      have h3 : 64 * C₀ ≤ 2 ^ k := hm.le.trans (pow_le_pow_right₀ (by norm_num) hkm)
      rw [h1]
      exact mul_le_mul h3 h2 (by positivity) (by positivity)
    obtain ⟨Pub, PA, PB, _, _, _, σ, hσ⟩ := hlift _ _ _ (validLeaves k (hiddenHeight k))
      (validLeaves_nonempty k (hiddenHeight k)) η (4 * k) (bitBudget k) (by omega) hspec hD'
    have hup := hη _ _ σ.publicize hcost.2
    rw [σ.publicize_success] at hup
    have hsucc := scalar_success k hk16
    have h5 : (2 ^ k : ℝ)⁻¹ < 3 / (32 * ((bitBudget k + 16 : ℕ) : ℝ)) := hsucc
    linarith

/-- `Φ(I) = 2^{o(I)}` as `I → ∞`. -/
def Subexponential (Φ : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ I₀ : ℝ, ∀ I : ℝ, I₀ ≤ I → Φ I ≤ (2 : ℝ) ^ (ε * I)

/-- Every linear bound `C (I+1)` is subexponential. -/
theorem subexponential_linear (C : ℝ) : Subexponential (fun I => C * (I + 1)) := by
  intro ε hε
  have hb : 0 < Real.log 2 * ε := mul_pos (Real.log_pos (by norm_num)) hε
  have h1 := (isLittleO_pow_exp_pos_mul_atTop (k := 1) hb).const_mul_left (2 * |C|)
  have h2 := h1.bound (c := 1) one_pos
  obtain ⟨I₀, hI₀⟩ := Filter.eventually_atTop.mp h2
  refine ⟨max I₀ 1, fun I hI => ?_⟩
  have h3 := hI₀ I ((le_max_left _ _).trans hI)
  have hI1 : 1 ≤ I := (le_max_right _ _).trans hI
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), pow_one] at h3
  have h4 : (2 : ℝ) ^ (ε * I) = Real.exp (Real.log 2 * ε * I) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_assoc]
  rw [h4]
  refine le_trans ?_ ((le_abs_self _).trans h3)
  have h5 := le_abs_self C
  have h6 := abs_nonneg C
  nlinarith

theorem square_budget (k : ℕ) (hk : 20 ≤ k) : (32 * k) ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith

/-- Corollary 1 (given the two cited theorems): no subexponential function of the external
information bounds the compressed length, even for protocols of constant error `1/10` for total
Boolean functions and target error `1/3`. -/
theorem no_subexponential_compression (hKLM : GlobalLevelInequality)
    (hGKR : HiddenLayersHardness) (Φ : ℝ → ℝ) (hΦ : Subexponential Φ) :
    ¬ ∀ (X Y : Type) [Fintype X] [Fintype Y] (μ : ProbDist (X × Y)) (f : X × Y → Bool) (D : ℕ)
        (Pub PA PB : Type) [Fintype Pub] [Fintype PA] [Fintype PB]
        (π : BoolProtocol X Y D Pub PA PB), π.error μ f ≤ 1 / 10 →
        ∃ D' : ℕ, (D' : ℝ) ≤ Φ (π.extInfo D μ) ∧ HasBoolProtocol μ f D' (1 / 3) := by
  intro hcomp
  obtain ⟨k₀, _, hsep⟩ := exponential_separation hKLM hGKR
  obtain ⟨I₀, hI₀⟩ := hΦ (1 / 28) (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_ge I₀
  let k := max k₀ (max m 20)
  have hk0 : k₀ ≤ k := le_max_left _ _
  have hkm : m ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hk20 : 20 ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨η, ⟨D, PA, PB, _, _, π, _, herr, hlow, hup⟩, hhard⟩ := hsep k hk0
  obtain ⟨D', hD', hprot⟩ := hcomp _ _ (separationLaw k η) (separationFunction k) D Unit PA PB π
    (by rw [herr]; norm_num)
  have hlt := hhard D' hprot
  have hkR : (20 : ℝ) ≤ k := by exact_mod_cast hk20
  have hkmR : (m : ℝ) ≤ k := by exact_mod_cast hkm
  have h1 : Φ (π.extInfo D (separationLaw k η)) ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := by
    refine (hI₀ _ (by linarith)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2 : ((2 : ℝ) ^ ((k : ℝ) / 2)) * (2 : ℝ) ^ ((k : ℝ) / 2) = 2 ^ k := by
    rw [← Real.rpow_add (by norm_num), add_halves, Real.rpow_natCast]
  have h3 : ((32 * k : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq ((2 : ℝ) ^ ((k : ℝ) / 2)), h2]
    exact_mod_cast square_budget k hk20
  have h4 : 2 ^ k < 32 * k * D' := by
    have h5 := (Nat.div_lt_iff_lt_mul (by omega : 0 < 32 * k)).mp hlt
    rwa [mul_comm] at h5
  have h5 : (2 : ℝ) ^ k < ((32 * k : ℕ) : ℝ) * D' := by exact_mod_cast h4
  have h6 : ((32 * k : ℕ) : ℝ) * D' ≤ (2 : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ ((k : ℝ) / 2) :=
    mul_le_mul h3 (hD'.trans h1) (Nat.cast_nonneg _) (by positivity)
  rw [h2] at h6
  exact absurd h5 (not_lt.mpr h6)

/-- The constant-factor case of Corollary 1. -/
theorem no_linear_compression (hKLM : GlobalLevelInequality) (hGKR : HiddenLayersHardness)
    (C : ℝ) :
    ¬ ∀ (X Y : Type) [Fintype X] [Fintype Y] (μ : ProbDist (X × Y)) (f : X × Y → Bool) (D : ℕ)
        (Pub PA PB : Type) [Fintype Pub] [Fintype PA] [Fintype PB]
        (π : BoolProtocol X Y D Pub PA PB), π.error μ f ≤ 1 / 10 →
        ∃ D' : ℕ, (D' : ℝ) ≤ C * (π.extInfo D μ + 1) ∧ HasBoolProtocol μ f D' (1 / 3) :=
  no_subexponential_compression hKLM hGKR _ (subexponential_linear C)

end

end InfoTheory.PaperProofs.BooleanExternalIcSeparation

import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.AddOper

/-! # The cited coding theorems for finite alphabets

Two classical theorems about one arbitrary finite source are used as explicit hypotheses: Han's
lower bound and the lower bound of Shimokawa, Han and Amari. Neither speaks about products of
different sources. Each comes with a proved instance. -/

open MeasureTheory ProbabilityTheory InformationTheory Real Finset

noncomputable section

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

/-- **Han's lower bound**, for finite alphabets and a common input marginal: if one auxiliary has
`I(V;X) < R` and Han's projection exponent is at least `e`, then `e` is achievable at rate `R`.
In `RegX` the number `r` is an upper bound on `I(V;X)`.

Source: T. S. Han, IEEE Trans. Inf. Theory 33 (1987), 759-772; restated as Theorem 2.1 of Z. Wen,
A. Gohari and M. Wigger, arXiv:2608.23465v4, where the rate constraint is not strict. -/
def HanFinite : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] (p : X → ℝ) (W K : X → Y → ℝ),
    (∀ x, 0 < p x) → ∑ x, p x = 1 → IsChan W → IsChan K → ∀ e r R : ℝ, RegX p W K e r →
    r < R → DetAchievable (srcLaw p W) (srcLaw p K) R e

/-- The null conditional information `I(V;X|Y) = I(V;X) - I(V;Y)` of the auxiliary with
sub-probability posteriors `ρ`. -/
def condInfo {X Y U : Type} [Fintype X] [Fintype Y] [Fintype U] (p : X → ℝ) (W : X → Y → ℝ)
    (ρ : U → X → ℝ) : ℝ := info p ρ - info (out W p) fun u => out W (ρ u)

/-- The joint laws of `(V, X, Y)` in the binning exponent: the marginals of `(V, X)` and of `Y`
are the null ones, and `I(V;Y)` is at most its null value. -/
structure IsShaLaw {X Y U : Type} [Fintype X] [Fintype Y] [Fintype U] (p : X → ℝ) (W : X → Y → ℝ)
    (ρ : U → X → ℝ) (A : U → X → Y → ℝ) : Prop where
  nonneg : ∀ u x y, 0 ≤ A u x y
  row : ∀ u x, ∑ y, A u x y = ρ u x
  col : ∀ y, ∑ u, ∑ x, A u x y = out W p y
  info_le : info (out W p) (fun u y => ∑ x, A u x y) ≤ info (out W p) fun u => out W (ρ u)

/-- **The Shimokawa-Han-Amari lower bound**, for finite alphabets and a common input marginal. Let
one auxiliary satisfy `I(V;X|Y) < R < I(V;X)`. If `e` is at most Han's projection exponent, and at
most `D(A‖Q) + R - I(V;X|Y)` for every law `A` in `IsShaLaw`, then `e` is achievable at rate `R`.

Source: H. Shimokawa, T. S. Han and S. Amari, Proc. IEEE ISIT 1994, p. 114, as restated in
equations (17)-(19) of Y. Kochman and L. Wang, IEEE Trans. Inf. Theory 71 (2025), 8217-8222, and
in Theorem 2.3 of Z. Wen, A. Gohari and M. Wigger, arXiv:2608.23465v4. -/
def ShaLowerBound : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] (p : X → ℝ) (W K : X → Y → ℝ),
    (∀ x, 0 < p x) → ∑ x, p x = 1 → IsChan W → IsChan K →
    ∀ (U : Type) [Fintype U] (ρ : U → X → ℝ), (∀ u x, 0 ≤ ρ u x) → (∀ x, ∑ u, ρ u x = p x) →
    ∀ e R : ℝ, condInfo p W ρ < R → R < info p ρ → e ≤ hanVal W K ρ →
    (∀ A, IsShaLaw p W ρ A → e ≤ ∑ u, cost K (A u) (ρ u) + (R - condInfo p W ρ)) →
    DetAchievable (srcLaw p W) (srcLaw p K) R e

/-! ### Proved instances -/

theorem DetAchievable.mono_exp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P Q : Measure (X × Y)} {R E E' : ℝ} (hE : E' ≤ E) (h : DetAchievable P Q R E) :
    DetAchievable P Q R E' := fun ε hε => by
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨M, T, h1, h2, h3⟩ := hN n hn
  refine ⟨M, T, h1, h2, h3.trans (exp_le_exp.mpr ?_)⟩
  have := mul_le_mul_of_nonneg_left (show E' - ε ≤ E - ε by linarith) (Nat.cast_nonneg (α := ℝ) n)
  linarith

section Instances

variable {X Y : Type} [Fintype X] [Fintype Y] {p : X → ℝ} {W : X → Y → ℝ}

theorem hanVal_le_div {K : X → Y → ℝ} (hW : IsChan W) (hK : IsChan K) {U : Type} [Fintype U]
    {ρ : U → X → ℝ} (hρ : ∀ u x, 0 ≤ ρ u x) (h : ∀ x, ∑ u, ρ u x = p x) :
    hanVal W K ρ ≤ ∑ x, p x * ∑ y, rl (W x y) (K x y) := by
  have h1 (u : U) : otc K (ρ u) (out W (ρ u)) ≤ ∑ x, ρ u x * ∑ y, rl (W x y) (K x y) := by
    refine (otc_le hK (isCoupling_out (fun i o => (hW.pos i o).le) hW.sum (hρ u))).trans
      (le_of_eq ?_)
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rcases eq_or_ne (ρ u x) 0 with h0 | h0
    · simp [h0]
    · rw [rl_smul h0]
  refine (sum_le_sum fun u _ => h1 u).trans (le_of_eq ?_)
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by rw [← sum_mul, h]

variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
  [MeasurableSingletonClass Y]

/-- Equal hypotheses: every value of Han's exponent is achievable. -/
theorem han_self (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1) (hW : IsChan W) {U : Type} [Fintype U]
    {ρ : U → X → ℝ} (h1 : ∀ u x, 0 ≤ ρ u x) (h2 : ∀ x, ∑ u, ρ u x = p x) {e R : ℝ}
    (h : e ≤ hanVal W W ρ) (hR : 0 ≤ R) : DetAchievable (srcLaw p W) (srcLaw p W) R e := by
  classical
  have := isProbabilityMeasure_srcLaw hp hp1 hW
  refine (detAchievable_zero _ _ hR).mono_exp (h.trans ((hanVal_le_div hW hW h1 h2).trans ?_))
  simp [rl_self]

/-- `HanFinite` holds for equal hypotheses. -/
theorem hanFinite_instance (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1) (hW : IsChan W) {e r R : ℝ}
    (h : RegX p W W e r) (hR : r < R) : DetAchievable (srcLaw p W) (srcLaw p W) R e := by
  obtain ⟨-, h0, U, hU, ρ, h1, h2, h3, -⟩ := h
  exact han_self hp hp1 hW h1 h2 h3 (h0.trans hR.le)

/-- `ShaLowerBound` holds for equal hypotheses. -/
theorem shaLowerBound_instance (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1) (hW : IsChan W)
    {U : Type} [Fintype U] {ρ : U → X → ℝ} (h1 : ∀ u x, 0 ≤ ρ u x) (h2 : ∀ x, ∑ u, ρ u x = p x)
    {e R : ℝ} (hR : condInfo p W ρ < R) (h : e ≤ hanVal W W ρ) :
    DetAchievable (srcLaw p W) (srcLaw p W) R e :=
  han_self hp hp1 hW h1 h2 h
    ((sub_nonneg.mpr (info_out_le hW hp h1)).trans hR.le)

end Instances

end InfoTheory.PaperProofs.GaussianDhtAffineBridge

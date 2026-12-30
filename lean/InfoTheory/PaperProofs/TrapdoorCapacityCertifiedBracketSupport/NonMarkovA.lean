import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.LocalVar
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.ComparisonAndPropagation

/-!
# Non-Optimality of Stationary Finite-Order Markov Inputs (Theorem 2(a))

This module combines the full Stage-3 chain to prove **Theorem 2(a)** (`thm:nonmarkov`):
no stationary finite-order Markov input process attains `C_TD`, even if arbitrary
transitions are forbidden.

1. **Order lifting (`r → r + 1` and `r → max r 5`)**: any stationary order-`r` Markov
   pair `(κ, π)` lifts to an order-`r'` (`5 ≤ r'`) stationary Markov pair with the exact
   same block distributions `markovNu` and stationary rate `statRate`.
2. **Irreducible component reduction**: any capacity-achieving stationary order-`r` Markov
   pair `(κ, π)` admits an irreducible (`IsIrreducibleContext`) capacity-achieving
   stationary component `(κ, π_irr)` via finite-support strong induction and
   `StationaryJointProcess.statRate_mix`.
3. **Theorem 2(a) (`thm_nonmarkov_a`)**: given `cert : WitnessFiniteSquareCert`,
   applying `lemma_zerorun` → `lemma_localvar_triple` → `no_triple_kkt_solution` yields
   `(markovStationaryProcess κ π hπ).statRate < C_TD`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

/-! ### 1. Order Lifting (`r → r + 1` and `r → max r 5`) -/

/-- Drop the oldest bit of an order-`(r + 1)` context to obtain an order-`r` context. -/
def dropOldest {r : ℕ} (c : Fin (r + 1) → Bool) : Fin r → Bool :=
  fun i => c ⟨i.1 + 1, by omega⟩

/-- Append a new bit `x` to an order-`r` context to obtain an order-`(r + 1)` context. -/
def snocContext {r : ℕ} (c : Fin r → Bool) (x : Bool) : Fin (r + 1) → Bool :=
  fun i => if h : i.1 < r then c ⟨i.1, h⟩ else x

lemma dropOldest_snocContext {r : ℕ} (c : Fin r → Bool) (x : Bool) :
    dropOldest (snocContext c x) = shiftContext c x := by
  funext i
  unfold dropOldest snocContext shiftContext
  split_ifs <;> rfl

lemma shiftContext_eq_snocContext_dropOldest {r : ℕ} (c : Fin (r + 1) → Bool) (x : Bool) :
    shiftContext c x = snocContext (dropOldest c) x := by
  funext i
  unfold shiftContext snocContext dropOldest
  by_cases h : i.1 < r
  · have h' : i.1 + 1 < r + 1 := by omega
    simp only [h, h', ↓reduceDIte]
  · have h' : ¬ (i.1 + 1 < r + 1) := by omega
    simp only [h, h', ↓reduceDIte]

/-- Lift an order-`r` Markov kernel to order `r + 1` by ignoring the oldest bit. -/
def liftKernel {r : ℕ} (κ : MarkovKernel r) : MarkovKernel (r + 1) where
  probOne c := κ.probOne (dropOldest c)
  nonneg c := κ.nonneg (dropOldest c)
  le_one c := κ.le_one (dropOldest c)

lemma liftKernel_stepProb {r : ℕ} (κ : MarkovKernel r) (c : Fin (r + 1) → Bool) (x : Bool) :
    (liftKernel κ).stepProb c x = κ.stepProb (dropOldest c) x := by
  cases x <;> rfl

lemma contextNat_lift_dropOldest {r n : ℕ} (c : Fin (r + 1) → Bool) (x : Fin n → Bool) (k : ℕ) :
    dropOldest (contextNat c x k) = contextNat (dropOldest c) x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold contextNat
    by_cases h : k < n
    · simp only [h, ↓reduceDIte]
      rw [shiftContext_eq_snocContext_dropOldest, dropOldest_snocContext, ih]
    · simp only [h, ↓reduceDIte]; exact ih

lemma markovInputProb_liftKernel {r n : ℕ} (κ : MarkovKernel r)
    (c : Fin (r + 1) → Bool) (x : Fin n → Bool) :
    markovInputProb (liftKernel κ) c x = markovInputProb κ (dropOldest c) x := by
  unfold markovInputProb
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [liftKernel_stepProb, contextNat_lift_dropOldest]

/-- Lift a stationary joint-state distribution `π` on `JointState r` to `JointState (r + 1)`
by taking one step of `(κ, trapdoor)` and recording `(snocContext c x, S_1)`. -/
noncomputable def liftJointDist {r : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r)) :
    ProbDist (JointState (r + 1)) where
  pmf z' := ∑ z : JointState r, ∑ x : Bool, ∑ coin : Bool,
    if (snocContext z.1 x, (trapdoorStep z.2 x coin).2) = z' then
      π.pmf z * κ.stepProb z.1 x * (1 / 2 : ℝ)
    else 0
  nonneg z' := Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun coin _ => by
    split_ifs
    · exact mul_nonneg (mul_nonneg (π.nonneg z) (κ.stepProb_nonneg z.1 x)) (by norm_num)
    · exact le_rfl
  sum_one := by
    rw [Finset.sum_comm]
    trans (∑ z : JointState r, π.pmf z)
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_comm]
      trans (∑ x : Bool, π.pmf z * κ.stepProb z.1 x)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        trans (∑ coin : Bool, π.pmf z * κ.stepProb z.1 x * (1 / 2 : ℝ))
        · refine Finset.sum_congr rfl fun coin _ => ?_
          rw [Finset.sum_eq_single (snocContext z.1 x, (trapdoorStep z.2 x coin).2)]
          · simp
          · intro z' _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Fintype.sum_bool]; ring
      · rw [← Finset.mul_sum, κ.stepProb_sum, mul_one]
    · exact π.sum_one

/-- The `(dropOldest c', s')` marginal of `liftJointDist κ π` recovers `π` when `π` is stationary. -/
lemma liftJointDist_dropOldest_marginal {r : ℕ} (κ : MarkovKernel r)
    (π : ProbDist (JointState r)) (hπ : IsJointStationary κ π) (w : JointState r) :
    (∑ z' : JointState (r + 1),
      if (dropOldest z'.1, z'.2) = w then (liftJointDist κ π).pmf z' else 0) = π.pmf w := by
  unfold liftJointDist; dsimp only
  trans (∑ z : JointState r, π.pmf z * jointStepProb κ z w)
  · trans (∑ z' : JointState (r + 1), ∑ z : JointState r, ∑ x : Bool, ∑ coin : Bool,
        if (dropOldest z'.1, z'.2) = w ∧ (snocContext z.1 x, (trapdoorStep z.2 x coin).2) = z' then
          π.pmf z * κ.stepProb z.1 x * (1 / 2 : ℝ)
        else 0)
    · refine Finset.sum_congr rfl fun z' _ => ?_
      by_cases hw : (dropOldest z'.1, z'.2) = w
      · simp only [hw, ↓reduceIte, true_and]
      · simp only [hw, ↓reduceIte, false_and, Finset.sum_const_zero]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_comm]
      unfold jointStepProb
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun coin _ => ?_
      rw [Finset.sum_eq_single (snocContext z.1 x, (trapdoorStep z.2 x coin).2)]
      · simp only [and_true, dropOldest_snocContext]
        split_ifs <;> ring
      · intro z' _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  · exact hπ w

lemma liftJointDist_stationary {r : ℕ} (κ : MarkovKernel r)
    (π : ProbDist (JointState r)) (hπ : IsJointStationary κ π) :
    IsJointStationary (liftKernel κ) (liftJointDist κ π) := by
  intro z''
  -- `jointStepProb (liftKernel κ) z' z''` depends only on `(dropOldest z'.1, z'.2)`.
  have hstep : ∀ z' : JointState (r + 1),
      jointStepProb (liftKernel κ) z' z'' =
      ∑ x : Bool, ∑ coin : Bool,
        if (snocContext (dropOldest z'.1) x, (trapdoorStep z'.2 x coin).2) = z'' then
          κ.stepProb (dropOldest z'.1) x * (1 / 2 : ℝ)
        else 0 := fun z' => by
    unfold jointStepProb
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun coin _ => ?_
    rw [shiftContext_eq_snocContext_dropOldest, liftKernel_stepProb]
  simp_rw [hstep]
  let g : JointState r → ℝ := fun w =>
    ∑ x : Bool, ∑ coin : Bool,
      if (snocContext w.1 x, (trapdoorStep w.2 x coin).2) = z'' then
        κ.stepProb w.1 x * (1 / 2 : ℝ)
      else 0
  have hgroup : (∑ z' : JointState (r + 1), (liftJointDist κ π).pmf z' * g (dropOldest z'.1, z'.2)) =
      ∑ w : JointState r, (∑ z' : JointState (r + 1),
        if (dropOldest z'.1, z'.2) = w then (liftJointDist κ π).pmf z' else 0) * g w := by
    trans (∑ z' : JointState (r + 1), ∑ w : JointState r,
        if (dropOldest z'.1, z'.2) = w then (liftJointDist κ π).pmf z' * g w else 0)
    · refine Finset.sum_congr rfl fun z' _ => ?_
      rw [Finset.sum_eq_single (dropOldest z'.1, z'.2)]
      · simp
      · intro w _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z' _ => by split_ifs <;> ring
  change (∑ z' : JointState (r + 1), (liftJointDist κ π).pmf z' * g (dropOldest z'.1, z'.2)) = _
  rw [hgroup]
  simp_rw [liftJointDist_dropOldest_marginal κ π hπ]
  unfold liftJointDist; dsimp only [g]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun coin _ => by split_ifs <;> ring

lemma markovNu_lift {r : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r))
    (hπ : IsJointStationary κ π) (n : ℕ) :
    markovNu (liftKernel κ) (liftJointDist κ π) n = markovNu κ π n := by
  apply probDist_ext; intro ⟨s, x⟩
  unfold markovNu; dsimp only
  simp_rw [markovInputProb_liftKernel]
  have hgroup : (∑ c' : Fin (r + 1) → Bool, (liftJointDist κ π).pmf (c', s) * markovInputProb κ (dropOldest c') x) =
      ∑ c : Fin r → Bool, (∑ c' : Fin (r + 1) → Bool,
        if dropOldest c' = c then (liftJointDist κ π).pmf (c', s) else 0) * markovInputProb κ c x := by
    trans (∑ c' : Fin (r + 1) → Bool, ∑ c : Fin r → Bool,
        if dropOldest c' = c then (liftJointDist κ π).pmf (c', s) * markovInputProb κ c x else 0)
    · refine Finset.sum_congr rfl fun c' _ => ?_
      rw [Finset.sum_eq_single (dropOldest c')]
      · simp
      · intro c _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c' _ => by split_ifs <;> ring
  rw [hgroup]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  have hmarg := liftJointDist_dropOldest_marginal κ π hπ (c, s)
  rw [← hmarg, Fintype.sum_prod_type]
  trans (∑ c' : Fin (r + 1) → Bool, if dropOldest c' = c then (liftJointDist κ π).pmf (c', s) else 0)
  · rfl
  · refine Finset.sum_congr rfl fun c' _ => ?_
    rw [Finset.sum_eq_single s]
    · by_cases hc : dropOldest c' = c <;> simp [hc]
    · intro s' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma statRate_eq_of_nu_eq {P Q : StationaryJointProcess} (h : ∀ n, P.nu n = Q.nu n) :
    P.statRate = Q.statRate := by
  have hPQ : P = Q := by
    cases P; cases Q; congr; funext n; exact h n
  rw [hPQ]

lemma statRate_lift {r : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r))
    (hπ : IsJointStationary κ π) :
    (markovStationaryProcess (liftKernel κ) (liftJointDist κ π)
      (liftJointDist_stationary κ π hπ)).statRate =
    (markovStationaryProcess κ π hπ).statRate :=
  statRate_eq_of_nu_eq fun n => markovNu_lift κ π hπ n

/-- Any stationary order-`r` Markov pair lifts to an order `r' ≥ 5` stationary Markov pair
with the exact same stationary mutual information rate. -/
lemma exists_lift_ge_five {r : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r))
    (hπ : IsJointStationary κ π) :
    ∃ (r' : ℕ) (_ : 5 ≤ r') (κ' : MarkovKernel r') (π' : ProbDist (JointState r'))
      (hπ' : IsJointStationary κ' π'),
      (markovStationaryProcess κ' π' hπ').statRate =
        (markovStationaryProcess κ π hπ).statRate := by
  have hstep : ∀ d : ℕ, ∀ {r : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r))
      (hπ : IsJointStationary κ π),
      ∃ (κ' : MarkovKernel (r + d)) (π' : ProbDist (JointState (r + d)))
        (hπ' : IsJointStationary κ' π'),
        (markovStationaryProcess κ' π' hπ').statRate =
          (markovStationaryProcess κ π hπ).statRate := by
    intro d
    induction d with
    | zero => intro r κ π hπ; exact ⟨κ, π, hπ, rfl⟩
    | succ d ih =>
      intro r κ π hπ
      obtain ⟨κ₁, π₁, hπ₁, hrate₁⟩ := ih κ π hπ
      refine ⟨liftKernel κ₁, liftJointDist κ₁ π₁, liftJointDist_stationary κ₁ π₁ hπ₁, ?_⟩
      exact (statRate_lift κ₁ π₁ hπ₁).trans hrate₁
  obtain ⟨κ', π', hπ', hrate⟩ := hstep (5 - r) κ π hπ
  exact ⟨r + (5 - r), by omega, κ', π', hπ', hrate⟩

/-! ### 2. Irreducible Component Reduction -/

/-- Support cardinality of the context marginal `ctxMarginal π`. -/
noncomputable def ctxSupportCard {r : ℕ} (π : ProbDist (JointState r)) : ℕ :=
  (Finset.univ.filter fun c : Fin r → Bool => 0 < (ctxMarginal π).pmf c).card

/-- If `S ⊆ (Fin r → Bool)` is closed under positive-probability transitions of `κ`,
and `π` is joint-stationary, then `S` and `Sᶜ` decouple completely under `π`:
conditioning `π` on `S × Bool` (when `0 < π(S) < 1`) produces two stationary
joint-state distributions whose convex combination is `π`. -/
lemma split_stationary_of_closed {r : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r))
    (hπ : IsJointStationary κ π) (S : Set (Fin r → Bool)) [DecidablePred (· ∈ S)]
    (hclosed : ∀ c ∈ S, ∀ x : Bool, 0 < κ.stepProb c x → shiftContext c x ∈ S)
    (hposS : ∃ c ∈ S, 0 < (ctxMarginal π).pmf c)
    (hposSc : ∃ c ∉ S, 0 < (ctxMarginal π).pmf c) :
    ∃ (π₁ π₂ : ProbDist (JointState r)) (hπ₁ : IsJointStationary κ π₁)
      (hπ₂ : IsJointStationary κ π₂) (α : ℝ),
      0 < α ∧ α < 1 ∧
      ctxSupportCard π₁ < ctxSupportCard π ∧
      (∀ z, π.pmf z = α * π₁.pmf z + (1 - α) * π₂.pmf z) := by
  let α : ℝ := ∑ z : JointState r, if z.1 ∈ S then π.pmf z else 0
  have hα_eq : α = ∑ c : Fin r → Bool, if c ∈ S then (ctxMarginal π).pmf c else 0 := by
    dsimp only [α]; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c ∈ S
    · simp only [hc, ↓reduceIte]; rfl
    · simp only [hc, ↓reduceIte, Finset.sum_const_zero]
  have hα_pos : 0 < α := by
    rw [hα_eq]
    obtain ⟨c₀, hc₀S, hc₀pos⟩ := hposS
    calc 0 < (ctxMarginal π).pmf c₀ := hc₀pos
      _ = (if c₀ ∈ S then (ctxMarginal π).pmf c₀ else 0) := by rw [if_pos hc₀S]
      _ ≤ ∑ c : Fin r → Bool, if c ∈ S then (ctxMarginal π).pmf c else 0 :=
          Finset.single_le_sum (f := fun c => if c ∈ S then (ctxMarginal π).pmf c else 0)
            (fun c _ => by by_cases h : c ∈ S <;> simp [h, (ctxMarginal π).nonneg c])
            (Finset.mem_univ c₀)
  have h1mα_eq : 1 - α = ∑ z : JointState r, if z.1 ∉ S then π.pmf z else 0 := by
    have hsplit : (∑ z : JointState r, if z.1 ∈ S then π.pmf z else 0) +
        (∑ z : JointState r, if z.1 ∉ S then π.pmf z else 0) = ∑ z : JointState r, π.pmf z := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => by by_cases hz : z.1 ∈ S <;> simp [hz]
    rw [π.sum_one] at hsplit
    linarith
  have h1mα_pos : 0 < 1 - α := by
    rw [h1mα_eq, Fintype.sum_prod_type]
    obtain ⟨c₁, hc₁S, hc₁pos⟩ := hposSc
    have hsum : (∑ c : Fin r → Bool, ∑ b : Bool, if c ∉ S then π.pmf (c, b) else 0) =
        ∑ c : Fin r → Bool, if c ∉ S then (ctxMarginal π).pmf c else 0 := by
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : c ∉ S
      · simp only [hc, ↓reduceIte]; rfl
      · simp only [hc, ↓reduceIte, Finset.sum_const_zero]
    rw [hsum]
    calc 0 < (ctxMarginal π).pmf c₁ := hc₁pos
      _ = (if c₁ ∉ S then (ctxMarginal π).pmf c₁ else 0) := by rw [if_pos hc₁S]
      _ ≤ ∑ c : Fin r → Bool, if c ∉ S then (ctxMarginal π).pmf c else 0 :=
          Finset.single_le_sum (f := fun c => if c ∉ S then (ctxMarginal π).pmf c else 0)
            (fun c _ => by by_cases h : c ∉ S <;> simp [h, (ctxMarginal π).nonneg c])
            (Finset.mem_univ c₁)
  have hα_lt1 : α < 1 := by linarith
  -- Key step 1: no transition leaves `S` (`z.1 ∈ S` and `z'.1 ∉ S` → `jointStepProb κ z z' = 0`).
  have hno_exit : ∀ z z' : JointState r, z.1 ∈ S → z'.1 ∉ S → jointStepProb κ z z' = 0 := by
    intro z z' hzS hz'S
    unfold jointStepProb
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun coin _ => ?_
    split_ifs with heq
    · have hcx : shiftContext z.1 x = z'.1 := congrArg Prod.fst heq
      by_cases hxp : 0 < κ.stepProb z.1 x
      · exact absurd (hcx ▸ hclosed z.1 hzS x hxp) hz'S
      · have hx0 : κ.stepProb z.1 x = 0 := le_antisymm (not_lt.mp hxp) (κ.stepProb_nonneg z.1 x)
        rw [hx0, zero_mul]
    · rfl
  -- Key step 2: by stationarity of `π`, no positive-mass state in `Sᶜ` enters `S`!
  have hsum_in_S : ∀ z : JointState r, z.1 ∈ S →
      (∑ z' : JointState r, if z'.1 ∈ S then jointStepProb κ z z' else 0) = 1 := by
    intro z hzS
    rw [← jointStepProb_sum κ z]
    refine Finset.sum_congr rfl fun z' _ => ?_
    by_cases hz'S : z'.1 ∈ S
    · simp [hz'S]
    · simp [hz'S, hno_exit z z' hzS hz'S]
  have hno_enter_sum : (∑ z : JointState r, if z.1 ∉ S then
      ∑ z' : JointState r, if z'.1 ∈ S then π.pmf z * jointStepProb κ z z' else 0 else 0) = 0 := by
    have hstat_S : α = ∑ z' : JointState r, if z'.1 ∈ S then
        ∑ z : JointState r, π.pmf z * jointStepProb κ z z' else 0 := by
      dsimp only [α]
      refine Finset.sum_congr rfl fun z' _ => ?_
      by_cases hz'S : z'.1 ∈ S
      · simp only [hz'S, ↓reduceIte]; exact (hπ z').symm
      · simp [hz'S]
    have hswap : (∑ z' : JointState r, if z'.1 ∈ S then
        ∑ z : JointState r, π.pmf z * jointStepProb κ z z' else 0) =
        (∑ z : JointState r, if z.1 ∈ S then π.pmf z else 0) +
        (∑ z : JointState r, if z.1 ∉ S then
          ∑ z' : JointState r, if z'.1 ∈ S then π.pmf z * jointStepProb κ z z' else 0 else 0) := by
      trans (∑ z : JointState r, ∑ z' : JointState r,
          if z'.1 ∈ S then π.pmf z * jointStepProb κ z z' else 0)
      · trans (∑ z' : JointState r, ∑ z : JointState r,
            if z'.1 ∈ S then π.pmf z * jointStepProb κ z z' else 0)
        · refine Finset.sum_congr rfl fun z' _ => ?_
          by_cases hz'S : z'.1 ∈ S
          · simp [hz'S]
          · simp [hz'S]
        · exact Finset.sum_comm
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hzS : z.1 ∈ S
        · simp only [hzS, ↓reduceIte, not_true_eq_false, add_zero]
          have h1 : (∑ z' : JointState r, if z'.1 ∈ S then π.pmf z * jointStepProb κ z z' else 0) =
              π.pmf z * ∑ z' : JointState r, if z'.1 ∈ S then jointStepProb κ z z' else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z' _ => by split_ifs <;> ring
          rw [h1, hsum_in_S z hzS, mul_one]
        · simp [hzS]
    rw [hswap] at hstat_S
    linarith
  have hno_enter : ∀ z z' : JointState r, z.1 ∉ S → z'.1 ∈ S →
      π.pmf z * jointStepProb κ z z' = 0 := by
    intro z z' hzS hz'S
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => by
      by_cases hw : w.1 ∉ S
      · rw [if_pos hw]
        exact Finset.sum_nonneg fun w' _ => by
          by_cases hw' : w'.1 ∈ S
          · rw [if_pos hw']; exact mul_nonneg (π.nonneg w) (jointStepProb_nonneg κ w w')
          · rw [if_neg hw']
      · rw [if_neg hw]).mp hno_enter_sum z (Finset.mem_univ z)
    rw [if_pos hzS] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun w' _ => by
      by_cases hw' : w'.1 ∈ S
      · rw [if_pos hw']; exact mul_nonneg (π.nonneg z) (jointStepProb_nonneg κ z w')
      · rw [if_neg hw']).mp h1 z' (Finset.mem_univ z')
    rwa [if_pos hz'S] at h2
  -- Define `π₁` (conditioned on `S`) and `π₂` (conditioned on `Sᶜ`).
  let π₁ : ProbDist (JointState r) :=
    { pmf := fun z => if z.1 ∈ S then π.pmf z / α else 0
      nonneg := fun z => by
        by_cases hz : z.1 ∈ S
        · rw [if_pos hz]; exact div_nonneg (π.nonneg z) (le_of_lt hα_pos)
        · rw [if_neg hz]
      sum_one := by
        have h : (∑ z : JointState r, if z.1 ∈ S then π.pmf z / α else 0) = α / α := by
          dsimp only [α]; rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
        rw [h, div_self (ne_of_gt hα_pos)] }
  let π₂ : ProbDist (JointState r) :=
    { pmf := fun z => if z.1 ∉ S then π.pmf z / (1 - α) else 0
      nonneg := fun z => by
        by_cases hz : z.1 ∉ S
        · rw [if_pos hz]; exact div_nonneg (π.nonneg z) (le_of_lt h1mα_pos)
        · rw [if_neg hz]
      sum_one := by
        have h : (∑ z : JointState r, if z.1 ∉ S then π.pmf z / (1 - α) else 0) = (1 - α) / (1 - α) := by
          rw [h1mα_eq, Finset.sum_div]
          refine Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
        rw [h, div_self (ne_of_gt h1mα_pos)] }
  have hπ₁ : IsJointStationary κ π₁ := by
    intro z'
    dsimp only [π₁]
    by_cases hz'S : z'.1 ∈ S
    · rw [if_pos hz'S, ← hπ z', Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hzS : z.1 ∈ S
      · rw [if_pos hzS]; ring
      · rw [if_neg hzS, zero_mul, hno_enter z z' hzS hz'S, zero_div]
    · rw [if_neg hz'S]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hzS : z.1 ∈ S
      · rw [if_pos hzS, hno_exit z z' hzS hz'S, mul_zero]
      · rw [if_neg hzS, zero_mul]
  have hπ₂ : IsJointStationary κ π₂ := by
    intro z'
    dsimp only [π₂]
    by_cases hz'S : z'.1 ∉ S
    · rw [if_pos hz'S, ← hπ z', Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hzS : z.1 ∉ S
      · rw [if_pos hzS]; ring
      · have hzS' : z.1 ∈ S := not_not.mp hzS
        rw [if_neg hzS, zero_mul, hno_exit z z' hzS' hz'S, mul_zero, zero_div]
    · rw [if_neg hz'S]
      have hz'S' : z'.1 ∈ S := not_not.mp hz'S
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hzS : z.1 ∉ S
      · rw [if_pos hzS, div_mul_eq_mul_div, hno_enter z z' hzS hz'S', zero_div]
      · rw [if_neg hzS, zero_mul]
  have hcard : ctxSupportCard π₁ < ctxSupportCard π := by
    unfold ctxSupportCard
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun c hc => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      have hmarg : (ctxMarginal π₁).pmf c = if c ∈ S then (ctxMarginal π).pmf c / α else 0 := by
        unfold ctxMarginal ProbDist.fst; dsimp only [π₁]
        by_cases h : c ∈ S
        · simp only [h, ↓reduceIte]; rw [Finset.sum_div]
        · simp only [h, ↓reduceIte, Finset.sum_const_zero]
      rw [hmarg] at hc
      split_ifs at hc with h
      · exact (div_pos_iff_of_pos_right hα_pos).mp hc
      · exact absurd hc (lt_irrefl 0)
    · obtain ⟨c₁, hc₁S, hc₁pos⟩ := hposSc
      have hmem : c₁ ∈ Finset.univ.filter fun c : Fin r → Bool => 0 < (ctxMarginal π).pmf c := by
        simp [hc₁pos]
      rw [← heq] at hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have h0 : (ctxMarginal π₁).pmf c₁ = 0 := by
        unfold ctxMarginal ProbDist.fst; dsimp only [π₁]
        simp [hc₁S]
      linarith
  have hmix : ∀ z, π.pmf z = α * π₁.pmf z + (1 - α) * π₂.pmf z := fun z => by
    dsimp only [π₁, π₂]
    by_cases hzS : z.1 ∈ S
    · simp only [hzS, ↓reduceIte, not_true_eq_false, mul_zero, add_zero]
      field_simp [ne_of_gt hα_pos]
    · simp only [hzS, ↓reduceIte, not_false_eq_true, mul_zero, zero_add]
      field_simp [ne_of_gt h1mα_pos]
  exact ⟨π₁, π₂, hπ₁, hπ₂, α, hα_pos, hα_lt1, hcard, hmix⟩

/-- Mixing two stationary Markov joint-state distributions mixes their `StationaryJointProcess`. -/
lemma markovStationaryProcess_mix {r : ℕ} (κ : MarkovKernel r)
    (π π₁ π₂ : ProbDist (JointState r))
    (hπ : IsJointStationary κ π) (hπ₁ : IsJointStationary κ π₁) (hπ₂ : IsJointStationary κ π₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hmix : ∀ z, π.pmf z = a * π₁.pmf z + b * π₂.pmf z) :
    (markovStationaryProcess κ π hπ).statRate =
      a * (markovStationaryProcess κ π₁ hπ₁).statRate +
      b * (markovStationaryProcess κ π₂ hπ₂).statRate := by
  have heq : ∀ n, (markovStationaryProcess κ π hπ).nu n =
      ((markovStationaryProcess κ π₁ hπ₁).mix (markovStationaryProcess κ π₂ hπ₂) ha hb hab).nu n := by
    intro n; apply probDist_ext; intro ⟨s, x⟩
    change (markovNu κ π n).pmf (s, x) =
      a * (markovNu κ π₁ n).pmf (s, x) + b * (markovNu κ π₂ n).pmf (s, x)
    unfold markovNu; dsimp only
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hmix (c, s)]; ring
  rw [statRate_eq_of_nu_eq heq]
  exact StationaryJointProcess.statRate_mix _ _ ha hb hab

/-- Any capacity-achieving stationary order-`r` Markov pair `(κ, π)` admits an
irreducible capacity-achieving stationary component `(κ, π_irr)`. -/
theorem exists_irreducible_optimal {r : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r))
    (hπ : IsJointStationary κ π)
    (hopt : (markovStationaryProcess κ π hπ).statRate = C_TD) :
    ∃ (π_irr : ProbDist (JointState r)) (hπ_irr : IsJointStationary κ π_irr),
      IsIrreducibleContext κ π_irr ∧
      (markovStationaryProcess κ π_irr hπ_irr).statRate = C_TD := by
  -- Strong induction on `N = ctxSupportCard π`.
  suffices ∀ N : ℕ, ∀ (π : ProbDist (JointState r)) (hπ : IsJointStationary κ π),
      ctxSupportCard π ≤ N →
      (markovStationaryProcess κ π hπ).statRate = C_TD →
      ∃ (π_irr : ProbDist (JointState r)) (hπ_irr : IsJointStationary κ π_irr),
        IsIrreducibleContext κ π_irr ∧
        (markovStationaryProcess κ π_irr hπ_irr).statRate = C_TD from
    this (ctxSupportCard π) π hπ le_rfl hopt
  intro N
  induction N with
  | zero =>
    intro π hπ hcard _
    -- Impossible: `ctxMarginal π` sums to 1, so at least one context has positive mass.
    exfalso
    have h0 : ∀ c : Fin r → Bool, (ctxMarginal π).pmf c = 0 := by
      intro c
      have hcard0 : (Finset.univ.filter fun c : Fin r → Bool => 0 < (ctxMarginal π).pmf c).card = 0 :=
        Nat.eq_zero_of_le_zero hcard
      have hemp := Finset.card_eq_zero.mp hcard0
      by_contra hne
      have hpos : 0 < (ctxMarginal π).pmf c := lt_of_le_of_ne ((ctxMarginal π).nonneg c) (Ne.symm hne)
      have hmem : c ∈ Finset.univ.filter fun c : Fin r → Bool => 0 < (ctxMarginal π).pmf c := by simp [hpos]
      rw [hemp] at hmem; exact Finset.notMem_empty c hmem
    have hsum := (ctxMarginal π).sum_one
    simp [h0] at hsum
  | succ N ih =>
    intro π hπ hcard hopt
    by_cases hirr : IsIrreducibleContext κ π
    · exact ⟨π, hπ, hirr, hopt⟩
    · unfold IsIrreducibleContext at hirr
      push_neg at hirr
      obtain ⟨S, hposS, hclosed, c₁, hc₁pos, hc₁nS⟩ := hirr
      classical
      obtain ⟨π₁, π₂, hπ₁, hπ₂, α, hα0, hα1, hcard₁, hmix⟩ :=
        split_stationary_of_closed κ π hπ S hclosed hposS ⟨c₁, hc₁nS, hc₁pos⟩
      have hrate_mix := markovStationaryProcess_mix κ π π₁ π₂ hπ hπ₁ hπ₂
        (le_of_lt hα0) (by linarith) (by ring) hmix
      have hle₁ := (markovStationaryProcess κ π₁ hπ₁).statRate_le_C_TD
      have hle₂ := (markovStationaryProcess κ π₂ hπ₂).statRate_le_C_TD
      have hopt₁ : (markovStationaryProcess κ π₁ hπ₁).statRate = C_TD := by
        nlinarith
      exact ih π₁ hπ₁ (by omega) hopt₁

/-! ### 3. Theorem 2(a): Non-Optimality of All Stationary Finite-Order Markov Inputs -/

/-- **Theorem 2(a) (`thm:nonmarkov`)**:
Given the certified finite-square three-particle witness `cert`, no stationary
finite-order Markov input process `(κ, π)` (of any order `r : ℕ`, even with arbitrary
forbidden transitions) attains Blackwell's trapdoor channel capacity `C_TD`. -/
theorem thm_nonmarkov_a (cert : WitnessFiniteSquareCert) {r : ℕ}
    (κ : MarkovKernel r) (π : ProbDist (JointState r)) (hπ : IsJointStationary κ π) :
    (markovStationaryProcess κ π hπ).statRate < C_TD := by
  have hle := (markovStationaryProcess κ π hπ).statRate_le_C_TD
  refine lt_of_le_of_ne hle fun hopt => ?_
  -- Step 1: Lift to order `r' ≥ 5`.
  obtain ⟨r', hr', κ', π', hπ', hrate'⟩ := exists_lift_ge_five κ π hπ
  have hopt' : (markovStationaryProcess κ' π' hπ').statRate = C_TD := hrate'.trans hopt
  -- Step 2: Extract an irreducible optimal stationary component.
  obtain ⟨π_irr, hπ_irr, hirr, hopt_irr⟩ := exists_irreducible_optimal κ' π' hπ' hopt'
  -- Step 3: Lemma 5 (`lem:zerorun`) gives `π_ctx(0^{r'}) > 0` and `p_0 > 0`.
  obtain ⟨hπ0, hp0, _⟩ := lemma_zerorun κ' π_irr hπ_irr hirr hopt_irr
  -- Step 4: Lemma 7 (`lem:localvar`, `s = 3`) gives a triple KKT solution.
  have htriple := lemma_localvar_triple hr' κ' π_irr hπ_irr hopt_irr hπ0 hp0
  -- Step 5: Backward propagation contradiction (`no_triple_kkt_solution`) yields `False`.
  exact no_triple_kkt_solution cert htriple

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

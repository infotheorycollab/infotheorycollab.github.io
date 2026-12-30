import InfoTheory.Bridge.MethodOfTypes
import InfoTheory.Known.Entropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp

open Filter Finset
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

open InfoTheory InfoTheory.Bridge

/-- Round a target jet law to integer counts without introducing mass
outside its support, and with error at most one count per symbol. -/
theorem roundedTypeCounts {α : Type*} [Fintype α] (P : ProbDist α) (n : ℕ) :
    ∃ k : α → ℕ, (∑ a, k a) = n ∧
      (∀ a, P.pmf a = 0 → k a = 0) ∧
      ∀ a, |(k a : ℝ) - (n : ℝ) * P.pmf a| ≤ 1 := by
  classical
  let f (a : α) := Nat.floor ((n : ℝ) * P.pmf a)
  let S := (univ : Finset α).filter (fun a => 0 < P.pmf a)
  have hfloor (a : α) : (f a : ℝ) ≤ (n : ℝ) * P.pmf a :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (P.nonneg a))
  have hfloor' (a : α) : (n : ℝ) * P.pmf a < (f a : ℝ) + 1 :=
    Nat.lt_floor_add_one ((n : ℝ) * P.pmf a)
  have hsum : ∑ a, (n : ℝ) * P.pmf a = (n : ℝ) := by
    rw [← mul_sum, P.sum_one, mul_one]
  have hf : (∑ a, f a) ≤ n := by
    have h : (∑ a, (f a : ℝ)) ≤ ∑ a, (n : ℝ) * P.pmf a :=
      sum_le_sum (fun a _ => hfloor a)
    rw [hsum] at h
    exact_mod_cast (show ((∑ a, f a : ℕ) : ℝ) ≤ (n : ℝ) by simpa only [Nat.cast_sum] using h)
  let r := n - ∑ a, f a
  have hr : r ≤ S.card := by
    have hdiff : ((r : ℕ) : ℝ) = ∑ a, ((n : ℝ) * P.pmf a - (f a : ℝ)) := by
      simp only [r, Nat.cast_sub hf, Nat.cast_sum, sum_sub_distrib, hsum]
    have hpoint (a : α) : (n : ℝ) * P.pmf a - (f a : ℝ) ≤ if a ∈ S then 1 else 0 := by
      by_cases ha : 0 < P.pmf a
      · simp only [S, mem_filter, mem_univ, true_and, ha, if_true]
        linarith [hfloor' a]
      · have hz : P.pmf a = 0 := le_antisymm (le_of_not_gt ha) (P.nonneg a)
        simp [S, hz, f]
    have hrc : (r : ℝ) ≤ S.card := by
      rw [hdiff]
      trans ∑ a : α, if a ∈ S then (1 : ℝ) else 0
      · exact sum_le_sum fun a _ => hpoint a
      · simp [sum_const, nsmul_eq_mul]
    exact_mod_cast hrc
  obtain ⟨D, hDS, hD⟩ := exists_subset_card_eq hr
  let k (a : α) := f a + if a ∈ D then 1 else 0
  refine ⟨k, ?_, ?_, ?_⟩
  · simp only [k, sum_add_distrib, sum_ite_mem_eq, sum_const, Nat.nsmul_eq_mul, mul_one, hD, r]
    exact Nat.add_sub_of_le hf
  · intro a ha
    have hnot : a ∉ D := fun h => (mem_filter.mp (hDS h)).2.ne' ha
    simp [k, f, ha, hnot]
  · intro a
    apply abs_le.mpr
    by_cases ha : a ∈ D
    · simp only [k, if_pos ha, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith [hfloor' a, hfloor a]
    · simp only [k, if_neg ha, add_zero]
      constructor <;> linarith [hfloor' a, hfloor a]

/-- A collection of integer counts with total blocklength is realized by
enumerating the finite sigma type with one fiber per symbol. -/
private theorem realizeCounts {α : Type*} [Fintype α] {n : ℕ}
    (k : α → ℕ) (hk : ∑ a, k a = n) :
    ∃ x : Fin n → α, ∀ a, typeCount x a = k a := by
  classical
  let e : (Σ a : α, Fin (k a)) ≃ Fin n :=
    Fintype.equivFinOfCardEq (by simpa only [Fintype.card_sigma, Fintype.card_fin] using hk)
  let x (i : Fin n) := (e.symm i).1
  refine ⟨x, fun a => ?_⟩
  let ef : {i // x i = a} ≃ {p : Σ b : α, Fin (k b) // p.1 = a} :=
    Equiv.subtypeEquiv e.symm (fun _ => Iff.rfl)
  have h := Fintype.card_congr (ef.trans (Equiv.sigmaSubtype a))
  rw [Fintype.card_subtype, Fintype.card_fin] at h
  simpa only [typeCount] using h

theorem exists_roundedType {α : Type*} [Fintype α] (P : ProbDist α) {n : ℕ} (hn : 0 < n) :
    ∃ Pₙ ∈ typesSet α hn, (∀ a, P.pmf a = 0 → Pₙ.pmf a = 0) ∧
      ∀ a, |(n : ℝ) * Pₙ.pmf a - (n : ℝ) * P.pmf a| ≤ 1 := by
  classical
  obtain ⟨k, hk, hzero, happrox⟩ := roundedTypeCounts P n
  obtain ⟨x, hx⟩ := realizeCounts k hk
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  refine ⟨empiricalType hn x, ?_, ?_, ?_⟩
  · exact mem_image.mpr ⟨x, mem_univ x, rfl⟩
  · intro a ha
    change (typeCount x a : ℝ) / n = 0
    rw [hx a, hzero a ha]
    simp
  · intro a
    change |(n : ℝ) * ((typeCount x a : ℝ) / n) - (n : ℝ) * P.pmf a| ≤ 1
    rw [mul_div_cancel₀ _ hn', hx a]
    exact happrox a

theorem exists_roundedTypeSequence {α : Type*} [Fintype α] (P : ProbDist α)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) (hn₀ : ∀ k, 0 < n k) :
    ∃ types : ℕ → ProbDist α,
      (∀ k, types k ∈ typesSet α (hn₀ k)) ∧
      (∀ k a, P.pmf a = 0 → (types k).pmf a = 0) ∧
      ∀ a, Tendsto (fun k => (types k).pmf a) atTop (𝓝 (P.pmf a)) := by
  choose types hmem hzero happrox using fun k => exists_roundedType P (hn₀ k)
  refine ⟨types, hmem, hzero, fun a => ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hn' : Tendsto (fun k => (n k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hupper : Tendsto (fun k => (1 : ℝ) / n k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ => dist_nonneg) (fun k => ?_)
  have hnₖ : (0 : ℝ) < n k := Nat.cast_pos.mpr (hn₀ k)
  rw [Real.dist_eq]
  apply (le_div_iff₀ hnₖ).mpr
  have h := happrox k a
  rw [← mul_sub, abs_mul, abs_of_pos hnₖ] at h
  simpa only [mul_comm] using h

/-- Finite logarithmic bounds for the retained type class. -/
theorem logTypeClass_bounds {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : 0 < n) {P : ProbDist α} (hP : P ∈ typesSet α hn) :
    (n : ℝ) * shannonEntropy P * Real.log 2 -
        (Fintype.card α : ℝ) * Real.log (n + 1) ≤
      Real.log ((typeClass hn P).card : ℝ) ∧
    Real.log ((typeClass hn P).card : ℝ) ≤ (n : ℝ) * shannonEntropy P * Real.log 2 := by
  have hlow := typeClass_card_ge hn hP
  have hhigh := typeClass_card_le hn P
  let x : ℝ := (n : ℝ) + 1
  have hx : 0 < x := by positivity
  let H := (n : ℝ) * shannonEntropy P
  change (x ^ (Fintype.card α))⁻¹ * (2 : ℝ) ^ H ≤ ((typeClass hn P).card : ℝ) at hlow
  change ((typeClass hn P).card : ℝ) ≤ (2 : ℝ) ^ H at hhigh
  have hp : 0 < (x ^ (Fintype.card α))⁻¹ * (2 : ℝ) ^ H :=
    mul_pos (inv_pos.mpr (pow_pos hx _)) (Real.rpow_pos_of_pos (by norm_num) _)
  have hloglow := Real.log_le_log hp hlow
  have hloghigh := Real.log_le_log (hp.trans_le hlow) hhigh
  rw [Real.log_mul (inv_ne_zero (pow_ne_zero _ hx.ne'))
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne',
    Real.log_inv, Real.log_pow, Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hloglow
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hloghigh
  exact ⟨by change H * _ - _ * Real.log x ≤ _; linarith,
    by change _ ≤ H * _; linarith⟩

/-- Type-class exponents converge to natural-log entropy along any
cofinal blocklength sequence with coordinatewise convergence of types. -/
theorem logTypeClass_tendsto {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) (hn₀ : ∀ k, 0 < n k)
    (P : ℕ → ProbDist α) (target : ProbDist α) (hP : ∀ k, P k ∈ typesSet α (hn₀ k))
    (hlim : ∀ a, Tendsto (fun k => (P k).pmf a) atTop (𝓝 (target.pmf a))) :
    Tendsto (fun k => Real.log ((typeClass (hn₀ k) (P k)).card : ℝ) / (n k : ℝ))
      atTop (𝓝 (∑ a, Real.negMulLog (target.pmf a))) := by
  have hH : Tendsto (fun k => shannonEntropy (P k) * Real.log 2) atTop
      (𝓝 (∑ a, Real.negMulLog (target.pmf a))) := by
    simp_rw [Known.shannonEntropy_eq_sum_negMulLog,
      div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
    apply tendsto_finsetSum
    intro a _
    exact (Real.continuous_negMulLog.tendsto _).comp (hlim a)
  have hn' : Tendsto (fun k => (n k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hn₁ : Tendsto (fun k => (n k : ℝ) + 1) atTop atTop :=
    hn'.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  have hlog : Tendsto (fun k => Real.log ((n k : ℝ) + 1) / n k) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_neg_cancel_right] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hn₁
  have hlow : Tendsto (fun k => shannonEntropy (P k) * Real.log 2 -
      (Fintype.card α : ℝ) * (Real.log ((n k : ℝ) + 1) / n k)) atTop
      (𝓝 (∑ a, Real.negMulLog (target.pmf a))) := by
    simpa only [mul_zero, sub_zero] using hH.sub (hlog.const_mul (Fintype.card α : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hH
  · intro k
    have hk : (0 : ℝ) < n k := Nat.cast_pos.mpr (hn₀ k)
    apply (le_div_iff₀ hk).mpr
    have hscale : (shannonEntropy (P k) * Real.log 2 -
        (Fintype.card α : ℝ) * (Real.log ((n k : ℝ) + 1) / n k)) * n k =
      (n k : ℝ) * shannonEntropy (P k) * Real.log 2 -
        (Fintype.card α : ℝ) * Real.log ((n k : ℝ) + 1) := by
      field_simp [hk.ne']
      <;> ring
    rw [hscale]
    exact (logTypeClass_bounds (hn₀ k) (hP k)).1
  · intro k
    apply (div_le_iff₀ (Nat.cast_pos.mpr (hn₀ k))).mpr
    calc
      _ ≤ (n k : ℝ) * shannonEntropy (P k) * Real.log 2 :=
        (logTypeClass_bounds (hn₀ k) (hP k)).2
      _ = _ := by ring

/-- Weighted comparison with the auxiliary law. A lower probability
bound need only hold on the pairs being summed. -/
theorem weightedBadPairs_le {X : Type*} [Fintype X]
    (B : Finset X) (w μ : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hμ : ∀ x, 0 ≤ μ x)
    {L : ℝ} (hL : 0 < L) (hmin : ∀ x ∈ B, L ≤ μ x) :
    (∑ x ∈ B, w x) ≤ (∑ x, μ x * w x) / L := by
  apply (le_div_iff₀ hL).mpr
  rw [sum_mul]
  calc
    _ ≤ ∑ x ∈ B, μ x * w x := by
      apply sum_le_sum
      intro x hx
      rw [mul_comm (w x)]
      exact mul_le_mul_of_nonneg_right (hmin x hx) (hw x)
    _ ≤ ∑ x, μ x * w x := by
      exact sum_le_sum_of_subset_of_nonneg (subset_univ B)
        (fun x _ _ => mul_nonneg (hμ x) (hw x))

/-- Tensorization of the weighted expectation on all ordered array pairs. -/
theorem pairWeight_tensor {X : Type*} [Fintype X] {n : ℕ}
    (w : X × X → ℝ) :
    (∑ p : (Fin n → X) × (Fin n → X), ∏ i, w (p.1 i, p.2 i)) =
      (∑ x, w x)^n := by
  classical
  let e : ((Fin n → X) × (Fin n → X)) ≃ (Fin n → X × X) :=
    { toFun := fun p i => (p.1 i, p.2 i)
      invFun := fun a => (fun i => (a i).1, fun i => (a i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑ a : Fin n → X × X, ∏ i, w (a i) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∏ _i : Fin n, ∑ x, w x := by
      exact (Fintype.prod_sum (fun (_ : Fin n) x => w x)).symm
    _ = _ := by simp

/-- The conditional product is constant on a retained type. Positivity
is needed only for the symbols that occur in the word. -/
theorem log_conditionalProduct {α : Type*} [Fintype α] {n : ℕ} (hn : 0 < n)
    (x : Fin n → α) (P : ProbDist α) (hx : empiricalType hn x = P)
    (u : α → ℝ) (hu : ∀ i, 0 < u (x i)) :
    Real.log (∏ i, u (x i)) = (n : ℝ) * ∑ a, P.pmf a * Real.log (u a) := by
  classical
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcount (a : α) : (typeCount x a : ℝ) = (n : ℝ) * P.pmf a := by
    have h := congrArg (fun p : ProbDist α => p.pmf a) hx
    change (typeCount x a : ℝ) / (n : ℝ) = P.pmf a at h
    simpa only [mul_comm] using (div_eq_iff hn'.ne').mp h
  rw [Real.log_prod (fun i _ => (hu i).ne')]
  calc
    _ = ∑ a : α, ∑ _i ∈ univ.filter (fun i => x i = a), Real.log (u a) :=
      (Finset.sum_fiberwise' _ x (fun a => Real.log (u a))).symm
    _ = ∑ a : α, (typeCount x a : ℝ) * Real.log (u a) := by
      simp only [sum_const, nsmul_eq_mul, typeCount]
    _ = _ := by simp_rw [hcount, mul_assoc, mul_sum]

/-- The letter transition probability in the auxiliary law decreases
with distance when a match is at least as likely as a specific mismatch. -/
theorem matchMismatch_mono {m u : ℝ} (hu : 0 ≤ u) (hum : u ≤ m)
    {d D n : ℕ} (hd : d ≤ D) (hD : D ≤ n) :
    m ^ (n - D) * u ^ D ≤ m ^ (n - d) * u ^ d := by
  have hleft : n - d = (n - D) + (D - d) := by omega
  have hright : D = (D - d) + d := by omega
  calc
    m ^ (n - D) * u ^ D = (m ^ (n - D) * u ^ (D - d)) * u ^ d := by
      conv_lhs =>
        arg 2
        rw [hright, pow_add]
      rw [← mul_assoc]
    _ ≤ (m ^ (n - D) * m ^ (D - d)) * u ^ d :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hum _)
          (pow_nonneg (hu.trans hum) _)) (pow_nonneg hu _)
    _ = m ^ (n - d) * u ^ d := by rw [hleft, pow_add]

/-- Auxiliary letter-pair measure with conditional jet draws. -/
noncomputable def auxiliaryJetPairMass {X : Type*} {q : ℕ}
    (δ : ℝ) (φ : X → Fin q) (u : X → ℝ) (x y : X) : ℝ :=
  (if φ x ≠ φ y then δ / ((q : ℝ) - 1) else 1 - δ) *
    (q : ℝ)⁻¹ * u x * u y

theorem auxiliaryJetPairMass_product {X : Type*} {q n : ℕ}
    (δ : ℝ) (φ : X → Fin q) (u : X → ℝ) (x y : Fin n → X) :
    let d := InfoTheory.hammingDistVec (φ ∘ x) (φ ∘ y)
    (∏ i, auxiliaryJetPairMass δ φ u (x i) (y i)) =
      ((q : ℝ)^n)⁻¹ * (1 - δ) ^ (n - d) * (δ / ((q : ℝ) - 1)) ^ d *
        (∏ i, u (x i)) * (∏ i, u (y i)) := by
  dsimp only
  let mismatch (i : Fin n) := φ (x i) ≠ φ (y i)
  let d := InfoTheory.hammingDistVec (φ ∘ x) (φ ∘ y)
  have hmCard : (univ.filter mismatch).card = d := rfl
  have haCard : (univ.filter (fun i => ¬mismatch i)).card = n - d := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) mismatch
    rw [hmCard, card_univ, Fintype.card_fin] at h
    omega
  have hp :
      (∏ i, if mismatch i then δ / ((q : ℝ) - 1) else 1 - δ) =
        (δ / ((q : ℝ) - 1)) ^ d * (1 - δ) ^ (n - d) := by
    rw [prod_ite, prod_const, prod_const, hmCard, haCard]
  change (∏ i, (if mismatch i then δ / ((q : ℝ) - 1) else 1 - δ) *
      (q : ℝ)⁻¹ * u (x i) * u (y i)) = _
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, inv_pow, hp]
  ring

/-- Uniform lower bound for the auxiliary mass of two retained words
whose mapped distance is at most the cutoff. -/
theorem auxiliaryJetPairMass_lower {X : Type*} [Fintype X] {q n : ℕ}
    (hq : 2 ≤ q) (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (hδq : δ < 1 - 1 / (q : ℝ))
    (φ : X → Fin q) (u : X → ℝ) (x y : Fin n → X) (P : ProbDist X)
    (hx : empiricalType hn x = P) (hy : empiricalType hn y = P)
    (hux : ∀ i, 0 < u (x i)) (huy : ∀ i, 0 < u (y i))
    (hd : InfoTheory.hammingDistVec (φ ∘ x) (φ ∘ y) ≤ Nat.ceil (δ * (n : ℝ))) :
    let D := Nat.ceil (δ * (n : ℝ))
    let c := ∑ z, P.pmf z * Real.log (u z)
    Real.exp (-(n : ℝ) * Real.log q +
      Real.log ((1 - δ) ^ (n - D) * (δ / ((q : ℝ) - 1)) ^ D) + 2 * ((n : ℝ) * c)) ≤
      ∏ i, auxiliaryJetPairMass δ φ u (x i) (y i) := by
  dsimp only
  let D := Nat.ceil (δ * (n : ℝ))
  let b := δ / ((q : ℝ) - 1)
  let m := 1 - δ
  let c := ∑ z, P.pmf z * Real.log (u z)
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hq₀ : (0 : ℝ) < q := zero_lt_one.trans hq'
  have hb : 0 < b := div_pos hδ (sub_pos.mpr hq')
  have hbm : b ≤ m := by
    change δ / ((q : ℝ) - 1) ≤ 1 - δ
    apply (div_le_iff₀ (sub_pos.mpr hq')).mpr
    have hδ' := (lt_sub_iff_add_lt.mp hδq)
    have hδ'' := mul_lt_mul_of_pos_right hδ' hq₀
    rw [add_mul, one_div_mul_cancel hq₀.ne', one_mul] at hδ''
    nlinarith
  have hm : 0 < m := hb.trans_le hbm
  have hD : D ≤ n := Nat.ceil_le.mpr (by
    have he : δ ≤ 1 := by linarith [one_div_pos.mpr hq₀]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n))
  have hxprod : Real.exp ((n : ℝ) * c) = ∏ i, u (x i) := by
    rw [← log_conditionalProduct hn x P hx u hux]
    exact Real.exp_log (prod_pos fun i _ => hux i)
  have hyprod : Real.exp ((n : ℝ) * c) = ∏ i, u (y i) := by
    rw [← log_conditionalProduct hn y P hy u huy]
    exact Real.exp_log (prod_pos fun i _ => huy i)
  have hboth : Real.exp (2 * ((n : ℝ) * c)) = (∏ i, u (x i)) * (∏ i, u (y i)) := by
    rw [two_mul, Real.exp_add]
    exact congrArg₂ (· * ·) hxprod hyprod
  have hqexp : Real.exp (-(n : ℝ) * Real.log q) = ((q : ℝ) ^ n)⁻¹ := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hq₀]
  rw [auxiliaryJetPairMass_product]
  change Real.exp (-(n : ℝ) * Real.log q + Real.log (m ^ (n - D) * b ^ D) +
      2 * ((n : ℝ) * c)) ≤
    ((q : ℝ) ^ n)⁻¹ * m ^ (n - InfoTheory.hammingDistVec (φ ∘ x) (φ ∘ y)) *
      b ^ InfoTheory.hammingDistVec (φ ∘ x) (φ ∘ y) * (∏ i, u (x i)) * (∏ i, u (y i))
  rw [Real.exp_add, Real.exp_add, hqexp, Real.exp_log (mul_pos (pow_pos hm _) (pow_pos hb _)), hboth]
  have hmono := matchMismatch_mono hb.le hbm hd hD
  have hp :
      (((q : ℝ) ^ n)⁻¹ * (m ^ (n - D) * b ^ D)) * ((∏ i, u (x i)) * (∏ i, u (y i))) ≤
      (((q : ℝ) ^ n)⁻¹ *
        (m ^ (n - InfoTheory.hammingDistVec (φ ∘ x) (φ ∘ y)) *
          b ^ InfoTheory.hammingDistVec (φ ∘ x) (φ ∘ y))) * ((∏ i, u (x i)) * (∏ i, u (y i))) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr (pow_nonneg hq₀.le _)))
      (mul_nonneg (prod_nonneg fun i _ => (hux i).le) (prod_nonneg fun i _ => (huy i).le))
  simpa only [mul_assoc] using hp

/-- The logarithmic exponent of the letter-transition probability at the
distance cutoff. The finite inequality uses the ceiling even when the
relative distance times the blocklength is an integer. -/
theorem cutoffTransition_tendsto {q : ℕ} (hq : 2 ≤ q) {δ : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ < 1)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) (hn₀ : ∀ k, 0 < n k) :
    let d (k : ℕ) := Nat.ceil (δ * (n k : ℝ))
    Tendsto (fun k => Real.log ((1 - δ) ^ (n k - d k) *
      (δ / ((q : ℝ) - 1)) ^ (d k)) / (n k : ℝ))
      atTop (𝓝 (-Real.qaryEntropy q δ)) := by
  dsimp only
  let d (k : ℕ) := Nat.ceil (δ * (n k : ℝ))
  let u := δ / ((q : ℝ) - 1)
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hu : 0 < u := div_pos hδ (sub_pos.mpr hq')
  have hm : 0 < 1 - δ := sub_pos.mpr hδ₁
  have hd (k : ℕ) : d k ≤ n k :=
    Nat.ceil_le.mpr (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hδ₁.le (Nat.cast_nonneg (n k) : (0 : ℝ) ≤ n k))
  have hn' : Tendsto (fun k => (n k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hratio : Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 δ) :=
    (tendsto_nat_ceil_mul_div_atTop hδ.le).comp hn'
  have hH : (1 - δ) * Real.log (1 - δ) + δ * Real.log u = -Real.qaryEntropy q δ := by
    dsimp only [u, Real.qaryEntropy, Real.binEntropy]
    rw [Real.log_div hδ.ne' (sub_pos.mpr hq').ne', Real.log_inv, Real.log_inv]
    push_cast
    ring
  rw [← hH]
  apply ((((tendsto_const_nhds (x := (1 : ℝ))).sub hratio).mul_const (Real.log (1 - δ))).add
    (hratio.mul_const (Real.log u))).congr
  intro k
  change _ = Real.log ((1 - δ) ^ (n k - d k) * u ^ (d k)) / (n k : ℝ)
  have hn₀' : (n k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hn₀ k)).ne'
  rw [Real.log_mul (pow_ne_zero _ hm.ne') (pow_ne_zero _ hu.ne'),
    Real.log_pow, Real.log_pow, Nat.cast_sub (hd k)]
  field_simp [hn₀']
  <;> ring

/-- The uniform auxiliary mass lower bound has the cross-entropy
exponent used in the Laplace criterion. -/
theorem auxiliaryMassExponent_tendsto {α : Type*} [Fintype α] {q : ℕ}
    (hq : 2 ≤ q) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) (hn₀ : ∀ k, 0 < n k)
    (P : ℕ → ProbDist α) (target : ProbDist α) (u : α → ℝ)
    (hlim : ∀ x, Tendsto (fun k => (P k).pmf x) atTop (𝓝 (target.pmf x))) :
    let d (k : ℕ) := Nat.ceil (δ * (n k : ℝ))
    let c (k : ℕ) := ∑ x, (P k).pmf x * Real.log (u x)
    let h := -∑ x, target.pmf x * Real.log (u x)
    let B (k : ℕ) := Real.exp (-(n k : ℝ) * Real.log q +
      Real.log ((1 - δ) ^ (n k - d k) * (δ / ((q : ℝ) - 1)) ^ (d k)) + 2 * ((n k : ℝ) * c k))
    Tendsto (fun k => Real.log (B k) / (n k : ℝ)) atTop
      (𝓝 (-Real.log q - Real.qaryEntropy q δ - 2 * h)) := by
  dsimp only
  let d (k : ℕ) := Nat.ceil (δ * (n k : ℝ))
  let c (k : ℕ) := ∑ x, (P k).pmf x * Real.log (u x)
  let logCutoff (k : ℕ) := Real.log ((1 - δ) ^ (n k - d k) * (δ / ((q : ℝ) - 1)) ^ (d k))
  have hc : Tendsto c atTop (𝓝 (∑ x, target.pmf x * Real.log (u x))) :=
    tendsto_finsetSum univ fun x _ => (hlim x).mul_const (Real.log (u x))
  have hcutoff : Tendsto (fun k => logCutoff k / n k) atTop (𝓝 (-Real.qaryEntropy q δ)) :=
    cutoffTransition_tendsto hq hδ hδ₁ n hn hn₀
  have h := ((tendsto_const_nhds (x := -Real.log q)).add hcutoff).add (hc.const_mul 2)
  have he :
      -Real.log q + (-Real.qaryEntropy q δ) + 2 * (∑ x, target.pmf x * Real.log (u x)) =
        -Real.log q - Real.qaryEntropy q δ - 2 * (-∑ x, target.pmf x * Real.log (u x)) := by ring
  rw [← he]
  apply h.congr
  intro k
  change -Real.log q + logCutoff k / n k + 2 * c k =
    Real.log (Real.exp (-(n k : ℝ) * Real.log q + logCutoff k + 2 * ((n k : ℝ) * c k))) / n k
  rw [Real.log_exp]
  have hk : (n k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hn₀ k)).ne'
  field_simp [hk]
  <;> ring

/-- The jet entropy equals the entropy of a uniform output letter plus
the conditional entropy of the hidden jet. Zero masses contribute zero. -/
theorem entropy_uniformLetter {α : Type*} [Fintype α] (P : ProbDist α)
    {q : ℝ} (hq : 0 < q) (u : α → ℝ) (hp : ∀ a, P.pmf a = u a / q) :
    (∑ a, Real.negMulLog (P.pmf a)) =
      Real.log q - ∑ a, P.pmf a * Real.log (u a) := by
  have hterm (a : α) : Real.negMulLog (P.pmf a) =
      P.pmf a * Real.log q - P.pmf a * Real.log (u a) := by
    by_cases hu : u a = 0
    · have hz : P.pmf a = 0 := by rw [hp a, hu, zero_div]
      simp [hz, Real.negMulLog]
    · rw [Real.negMulLog, hp a, Real.log_div hu hq.ne']
      ring
  simp_rw [hterm, sum_sub_distrib, ← sum_mul, P.sum_one, one_mul]

/-- The two exponent simplifications in Lemma 2 use the same choice of
evaluation dimension and the same natural-log entropy normalization. -/
theorem laplaceExponent_identities {q L H h Δ θ W : ℝ} (hq : 1 < q) (hL : 0 < L) :
    let a₀ := (13 / 6 : ℝ) - (H + h) / L
    let a := a₀ + Δ * (Real.log q / L)
    (Real.log q + h + (a - 13 / 6) * L) / Real.log q =
      1 - H / Real.log q + Δ ∧
    H + h + (a - 13 / 6) * L + a * θ + Real.log W =
      Δ * Real.log q * (1 + θ / L) + (a₀ * θ + Real.log W) := by
  dsimp only
  have hlog := (Real.log_pos hq).ne'
  constructor <;> field_simp [hlog, hL.ne'] <;> ring

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41

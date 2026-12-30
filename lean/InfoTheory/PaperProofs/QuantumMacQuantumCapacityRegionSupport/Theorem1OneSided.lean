import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.SlotTrace
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.Lemma1And2

/-!
# Theorem 1: One-Sided-Product Collapse and Support-Function Reduction

Formalizes all four parts of **Theorem 1 (`thm:one-sided`)**:
1. Own-input product (arbitrary QMAC): `IsProd1 ρ₁ → F₁ ≤ ∑_t f₁(t)` (and symmetric `F₂`).
2. Other-input product (degradable QMAC): `IsProd2 ρ₂ → F₁ ≤ ∑_t f₁(t)` via `F₁ = F₁₂ + H(R₂ | Bⁿ)`
   (and symmetric `F₂`).
3. One-sided-product region collapse: componentwise domination `(F₁, F₂, F₁₂) ≤ ∑_t f(t)`,
   `(1/n) 𝒫(F₁, F₂, F₁₂) ⊆ 𝒬_TS⁽¹⁾(𝒩)`, and exact equality `𝒞_Q^{1-prod}(𝒩) = 𝒬_TS⁽¹⁾(𝒩)`.
4. Support-function reduction: exact formula
   `max_{(Q₁, Q₂) ∈ 𝒫(τ)} (λ₁ Q₁ + λ₂ Q₂) = λ₂ τ₁₂ + (λ₁ - λ₂) min(τ₁, τ₁₂)`
   for `τ ∈ ℝ_{≥ 0}³` with `τ₁₂ ≤ τ₁ + τ₂` and `λ₁ ≥ λ₂ ≥ 0`, and the consequence that
   beating `𝒬_TS⁽¹⁾(𝒩)` in direction `(λ₁, λ₂)` requires `n ≥ 2`, both senders non-product,
   and strict pointwise superadditivity `F₁ > ∑_t f₁(t)`.
-/

open scoped BigOperators
open Set

namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion

/-- Representation of the two individual cuts on product inputs in terms of
a purified sender, an isometry and the other sender's (arbitrary) block state.
These fields identify entropy expressions. They impose no cut inequalities. -/
structure OwnProductInputs (N : QMACSystem) : Prop where
  env1 : ∀ (n : ℕ) (x : N.State1 n) (y : N.State2 n), N.IsProd1 x →
    Parallel.RealizesCut (N.triple n x y).1
      (fun t : Fin n => (N.triple 1 (N.marg1 x t) (N.marg2 y t)).1)
  env2 : ∀ (n : ℕ) (x : N.State1 n) (y : N.State2 n), N.IsProd2 y →
    Parallel.RealizesCut (N.triple n x y).2.1
      (fun t : Fin n => (N.triple 1 (N.marg1 x t) (N.marg2 y t)).2.1)

/-- Analogous conditional entropy representation for the receiver leg. -/
structure ProductInputs (N : QMACSystem) : Prop extends OwnProductInputs N where
  recv1 : ∀ (n : ℕ) (x : N.State1 n) (y : N.State2 n), N.IsProd1 x →
    Parallel.RealizesCut (N.hR1_given_B n x y)
      (fun t : Fin n => N.hR1_given_B 1 (N.marg1 x t) (N.marg2 y t))
  recv2 : ∀ (n : ℕ) (x : N.State1 n) (y : N.State2 n), N.IsProd2 y →
    Parallel.RealizesCut (N.hR2_given_B n x y)
      (fun t : Fin n => N.hR2_given_B 1 (N.marg1 x t) (N.marg2 y t))

/-! ### Part (1): Own-input product (arbitrary QMAC) -/

/-- **Theorem 1(1) (`thm:one-sided`)**: For an arbitrary QMAC `𝒩`, if Sender 1's `n`-use input
    is product across uses, then `F₁ ≤ ∑_t f₁(t)`; symmetrically for Sender 2 and `F₂`. -/
theorem theorem1_part1_own_product (N : QMACSystem) (ssa : Parallel.StrongSubadditivity)
    (inp : OwnProductInputs N) (n : ℕ) :
    (∀ (ρ₁ : N.State1 n) (ρ₂ : N.State2 n), N.IsProd1 ρ₁ →
      (N.triple n ρ₁ ρ₂).1 ≤ ∑ t : Fin n, (N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).1) ∧
    (∀ (ρ₁ : N.State1 n) (ρ₂ : N.State2 n), N.IsProd2 ρ₂ →
      (N.triple n ρ₁ ρ₂).2.1 ≤ ∑ t : Fin n, (N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).2.1) :=
  ⟨fun x y hx => (inp.env1 n x y hx).le_sum ssa,
   fun x y hy => (inp.env2 n x y hy).le_sum ssa⟩

/-! ### Part (2): Other-input product (degradable QMAC) -/

/-- **Theorem 1(2) (`thm:one-sided`)**: For a degradable QMAC `𝒩`, if Sender 2's `n`-use input
    is product across uses, then `F₁ ≤ ∑_t f₁(t)` for arbitrary entangled `ρ₁`; symmetrically,
    if Sender 1's input is product across uses, then `F₂ ≤ ∑_t f₂(t)`. -/
theorem theorem1_part2_other_product (N : QMACSystem) (hdeg : N.IsDegradable)
    (ssa : Parallel.StrongSubadditivity) (prod : ProductInputs N)
    (inp : QMACQuantumEntropyInputs N) (n : ℕ) :
    (∀ (ρ₁ : N.State1 n) (ρ₂ : N.State2 n), N.IsProd2 ρ₂ →
      (N.triple n ρ₁ ρ₂).1 ≤ ∑ t : Fin n, (N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).1) ∧
    (∀ (ρ₁ : N.State1 n) (ρ₂ : N.State2 n), N.IsProd1 ρ₁ →
      (N.triple n ρ₁ ρ₂).2.1 ≤ ∑ t : Fin n, (N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).2.1) := by
  constructor
  · intro ρ₁ ρ₂ hprod2
    rw [N.cut_diff_1 n ρ₁ ρ₂]
    have h12 := inp.sum_cut_subadd hdeg n ρ₁ ρ₂
    have hB2 := (prod.recv2 n ρ₁ ρ₂ hprod2).le_sum ssa
    calc (N.triple n ρ₁ ρ₂).2.2 + N.hR2_given_B n ρ₁ ρ₂
        ≤ (∑ t : Fin n, (N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).2.2) +
          (∑ t : Fin n, N.hR2_given_B 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)) := add_le_add h12 hB2
      _ = ∑ t : Fin n, ((N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).2.2 +
            N.hR2_given_B 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)) := (Finset.sum_add_distrib).symm
      _ = ∑ t : Fin n, (N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).1 := by
          refine Finset.sum_congr rfl fun t _ => (N.cut_diff_1 1 _ _).symm
  · intro ρ₁ ρ₂ hprod1
    rw [N.cut_diff_2 n ρ₁ ρ₂]
    have h12 := inp.sum_cut_subadd hdeg n ρ₁ ρ₂
    have hB1 := (prod.recv1 n ρ₁ ρ₂ hprod1).le_sum ssa
    calc (N.triple n ρ₁ ρ₂).2.2 + N.hR1_given_B n ρ₁ ρ₂
        ≤ (∑ t : Fin n, (N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).2.2) +
          (∑ t : Fin n, N.hR1_given_B 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)) := add_le_add h12 hB1
      _ = ∑ t : Fin n, ((N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).2.2 +
            N.hR1_given_B 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)) := (Finset.sum_add_distrib).symm
      _ = ∑ t : Fin n, (N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).2.1 := by
          refine Finset.sum_congr rfl fun t _ => (N.cut_diff_2 1 _ _).symm

/-! ### Part (3): One-sided-product region collapse -/

/-- Helper: average of `n > 0` single-use triples lies in `convexHull ℝ N.T1`. -/
lemma avg_single_use_mem_convexHull (N : QMACSystem) {n : ℕ} (hn : 0 < n)
    (ρ₁ : Fin n → N.State1 1) (ρ₂ : Fin n → N.State2 1) :
    ((∑ t : Fin n, (N.triple 1 (ρ₁ t) (ρ₂ t)).1) / (n : ℝ),
     (∑ t : Fin n, (N.triple 1 (ρ₁ t) (ρ₂ t)).2.1) / (n : ℝ),
     (∑ t : Fin n, (N.triple 1 (ρ₁ t) (ρ₂ t)).2.2) / (n : ℝ)) ∈ convexHull ℝ N.T1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [convexHull_eq]
  refine ⟨Fin n, Finset.univ, fun _ => (1 : ℝ) / (n : ℝ), fun t => N.triple 1 (ρ₁ t) (ρ₂ t),
    fun _ _ => by positivity, ?_, fun t _ => ⟨ρ₁ t, ρ₂ t, rfl⟩, ?_⟩
  · simp [Finset.sum_const, nsmul_eq_mul, hnR.ne']
  · rw [Finset.univ.centerMass_eq_of_sum_1 (fun t => N.triple 1 (ρ₁ t) (ρ₂ t))
      (by simp [Finset.sum_const, nsmul_eq_mul, hnR.ne'])]
    ext
    · simp [Prod.fst_sum, div_eq_inv_mul, ← Finset.mul_sum]
    · simp [Prod.fst_sum, Prod.snd_sum, div_eq_inv_mul, ← Finset.mul_sum]
    · simp [Prod.snd_sum, div_eq_inv_mul, ← Finset.mul_sum]

/-- **Theorem 1(3) (`thm:one-sided`)**: For a degradable QMAC `𝒩`, whenever at least one sender's
    `n`-use input is product across uses (`n ≥ 1`), `(F₁, F₂, F₁₂) ≤ ∑_t f(t)` componentwise,
    `(1/n) 𝒫(F₁, F₂, F₁₂) ⊆ 𝒬_TS⁽¹⁾(𝒩)`, and the one-sided-product capacity region equals
    `𝒬_TS⁽¹⁾(𝒩)`. -/
theorem theorem1_part3_one_sided_collapse (N : QMACSystem) (hdeg : N.IsDegradable)
    (ssa : Parallel.StrongSubadditivity) (prod : ProductInputs N)
    (inp : QMACQuantumEntropyInputs N) :
    (∀ (n : ℕ) (hn : 0 < n) (ρ₁ : N.State1 n) (ρ₂ : N.State2 n),
      (N.IsProd1 ρ₁ ∨ N.IsProd2 ρ₂) →
      (N.triple n ρ₁ ρ₂).leComp
        (∑ t : Fin n, (N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).1,
         ∑ t : Fin n, (N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).2.1,
         ∑ t : Fin n, (N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).2.2) ∧
      scaleRegion n (pentagon (N.triple n ρ₁ ρ₂)) ⊆ N.QTS) ∧
    N.OneSidedCQ = N.QTS := by
  have hpart1 := theorem1_part1_own_product N ssa prod.toOwnProductInputs
  have hpart2 := theorem1_part2_other_product N hdeg ssa prod inp
  have hdom : ∀ (n : ℕ) (hn : 0 < n) (ρ₁ : N.State1 n) (ρ₂ : N.State2 n),
      (N.IsProd1 ρ₁ ∨ N.IsProd2 ρ₂) →
      (N.triple n ρ₁ ρ₂).leComp
        (∑ t : Fin n, (N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).1,
         ∑ t : Fin n, (N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).2.1,
         ∑ t : Fin n, (N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).2.2) ∧
      scaleRegion n (pentagon (N.triple n ρ₁ ρ₂)) ⊆ N.QTS := by
    intro n hn ρ₁ ρ₂ hprod
    have hle : (N.triple n ρ₁ ρ₂).leComp
        (∑ t : Fin n, (N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).1,
         ∑ t : Fin n, (N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).2.1,
         ∑ t : Fin n, (N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).2.2) := by
      rcases hprod with hp1 | hp2
      · exact ⟨(hpart1 n).1 ρ₁ ρ₂ hp1, (hpart2 n).2 ρ₁ ρ₂ hp1, inp.sum_cut_subadd hdeg n ρ₁ ρ₂⟩
      · exact ⟨(hpart2 n).1 ρ₁ ρ₂ hp2, (hpart1 n).2 ρ₁ ρ₂ hp2, inp.sum_cut_subadd hdeg n ρ₁ ρ₂⟩
    refine ⟨hle, ?_⟩
    rw [scaleRegion_pentagon hn]
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have havg_mem := avg_single_use_mem_convexHull N hn (N.marg1 ρ₁) (N.marg2 ρ₂)
    intro q hq
    refine mem_iUnion₂.mpr ⟨_, havg_mem, pentagon_mono ?_ hq⟩
    exact ⟨div_le_div_of_nonneg_right hle.1 hnR.le,
           div_le_div_of_nonneg_right hle.2.1 hnR.le,
           div_le_div_of_nonneg_right hle.2.2 hnR.le⟩
  refine ⟨hdom, Subset.antisymm ?_ (QTS_subset_OneSidedCQ N hdeg inp)⟩
  -- Converse `N.OneSidedCQ ⊆ N.QTS`:
  have hQTS_closed : IsClosed N.QTS := (isCompact_QTSRegion inp.T1_compact).isClosed
  have hQTS_convex : Convex ℝ N.QTS := convex_QTSRegion N.T1
  refine closure_minimal (iUnion₂_subset fun n hn => ?_) hQTS_closed
  -- Show `scaleRegion n (Q1Region (N.TblockOneSided n)) ⊆ N.QTS`.
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let f : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 / (n : ℝ), q.2 / (n : ℝ))
  have hf_cont : Continuous f :=
    (continuous_fst.div_const _).prodMk (continuous_snd.div_const _)
  have hpre_closed : IsClosed (f ⁻¹' N.QTS) := hQTS_closed.preimage hf_cont
  have hpre_convex : Convex ℝ (f ⁻¹' N.QTS) := by
    intro x hx y hy a b ha hb hab
    have hlin : f (a • x + b • y) = a • f x + b • f y := by
      ext <;> simp [f] <;> ring
    change f (a • x + b • y) ∈ N.QTS
    rw [hlin]
    exact hQTS_convex hx hy ha hb hab
  have hsub : Q1Region (N.TblockOneSided n) ⊆ f ⁻¹' N.QTS := by
    refine closure_minimal (convexHull_min (iUnion₂_subset fun τ hτ => ?_) hpre_convex) hpre_closed
    rcases hτ with ⟨ρ₁, ρ₂, hprod, rfl⟩
    intro q hq
    exact (hdom n hn ρ₁ ρ₂ hprod).2 ⟨q, hq, rfl⟩
  rintro q ⟨x, hx, rfl⟩
  exact hsub hx

/-! ### Part (4): Support-function reduction -/

/-- **Theorem 1(4a) (`thm:one-sided`, eq. (13))**: Exact support function of a nonnegative
    rate pentagon `𝒫(τ)` for `τ ∈ ℝ_{≥ 0}³` satisfying `τ₁₂ ≤ τ₁ + τ₂` and `λ₁ ≥ λ₂ ≥ 0`:
    `max_{(Q₁, Q₂) ∈ 𝒫(τ)} (λ₁ Q₁ + λ₂ Q₂) = λ₂ τ₁₂ + (λ₁ - λ₂) min(τ₁, τ₁₂)`. -/
theorem theorem1_part4_support_function {τ : RateTriple}
    (hnn : τ.Nonneg) (hsum : τ.2.2 ≤ τ.1 + τ.2.1)
    {l₁ l₂ : ℝ} (hl₂ : 0 ≤ l₂) (hl : l₂ ≤ l₁) :
    (∀ q ∈ pentagon τ, supportVal l₁ l₂ q ≤ l₂ * τ.2.2 + (l₁ - l₂) * min τ.1 τ.2.2) ∧
    (∃ q ∈ pentagon τ, supportVal l₁ l₂ q = l₂ * τ.2.2 + (l₁ - l₂) * min τ.1 τ.2.2) := by
  constructor
  · intro q hq
    have hq1_min : q.1 ≤ min τ.1 τ.2.2 := le_min hq.2.2.1 (by linarith [hq.2.1, hq.2.2.2.2])
    have hrewrite : supportVal l₁ l₂ q = l₂ * (q.1 + q.2) + (l₁ - l₂) * q.1 := by
      unfold supportVal; ring
    rw [hrewrite]
    nlinarith [hq.2.2.2.2, hq1_min]
  · refine ⟨(min τ.1 τ.2.2, τ.2.2 - min τ.1 τ.2.2), ?_, ?_⟩
    · refine ⟨le_min hnn.1 hnn.2.2, sub_nonneg.mpr (min_le_right _ _),
        min_le_left _ _, ?_, by ring_nf; exact le_rfl⟩
      by_cases h : τ.1 ≤ τ.2.2
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right (le_of_not_ge h), sub_self]; exact hnn.2.1
    · unfold supportVal; ring

/-- **Theorem 1(4b) (`thm:one-sided`)**: For a degradable QMAC `𝒩`, if `𝒞_Q(𝒩)` strictly beats
    `𝒬_TS⁽¹⁾(𝒩)` in a direction `l₁ ≥ l₂ ≥ 0` (i.e., there exists `q₀ ∈ 𝒞_Q(𝒩)` with
    `l₁ q₀.1 + l₂ q₀.2 > M` where `M` upper-bounds `l₁ q.1 + l₂ q.2` on `𝒬_TS⁽¹⁾(𝒩)`), then
    there exist `n ≥ 2` and an `n`-use block input `(ρ₁, ρ₂)` with BOTH `ρ₁` and `ρ₂` non-product
    across uses and strict pointwise superadditivity `F₁ > ∑_t f₁(t)`. -/
theorem theorem1_part4_strict_separation (N : QMACSystem) (hdeg : N.IsDegradable)
    (ssa : Parallel.StrongSubadditivity) (prod : ProductInputs N)
    (inp : QMACQuantumEntropyInputs N)
    {l₁ l₂ M : ℝ} (hl₂ : 0 ≤ l₂) (hl : l₂ ≤ l₁)
    (hQTS_le : ∀ q ∈ N.QTS, supportVal l₁ l₂ q ≤ M)
    {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ N.CQ) (hstrict : M < supportVal l₁ l₂ q₀) :
    ∃ (n : ℕ) (_ : 2 ≤ n) (ρ₁ : N.State1 n) (ρ₂ : N.State2 n),
      ¬ N.IsProd1 ρ₁ ∧ ¬ N.IsProd2 ρ₂ ∧
      ∑ t : Fin n, (N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).1 < (N.triple n ρ₁ ρ₂).1 := by
  have hcont : Continuous (supportVal l₁ l₂) :=
    (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)
  have hopen : IsOpen { q : ℝ × ℝ | M < supportVal l₁ l₂ q } :=
    isOpen_lt continuous_const hcont
  have hmem_nhds : { q : ℝ × ℝ | M < supportVal l₁ l₂ q } ∈ nhds q₀ :=
    hopen.mem_nhds hstrict
  rcases (mem_closure_iff_nhds.mp hq₀) _ hmem_nhds with ⟨q₁, hq₁_gt, hq₁_union⟩
  rcases mem_iUnion₂.mp hq₁_union with ⟨n, hn, x₁, hx₁_Q1, rfl⟩
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq₁_gt' : M * (n : ℝ) < supportVal l₁ l₂ x₁ := by
    have : supportVal l₁ l₂ (x₁.1 / (n : ℝ), x₁.2 / (n : ℝ)) = supportVal l₁ l₂ x₁ / (n : ℝ) := by
      unfold supportVal; ring
    change M < supportVal l₁ l₂ (x₁.1 / (n : ℝ), x₁.2 / (n : ℝ)) at hq₁_gt
    rw [this, lt_div_iff₀ hnR] at hq₁_gt
    exact hq₁_gt
  have hex : ∃ (ρ₁ : N.State1 n) (ρ₂ : N.State2 n) (x₂ : ℝ × ℝ),
      x₂ ∈ pentagon (N.triple n ρ₁ ρ₂) ∧ M * (n : ℝ) < supportVal l₁ l₂ x₂ := by
    by_contra hall
    push_neg at hall
    have hclosed_le : IsClosed { x : ℝ × ℝ | supportVal l₁ l₂ x ≤ M * (n : ℝ) } :=
      isClosed_le hcont continuous_const
    have hconvex_le : Convex ℝ { x : ℝ × ℝ | supportVal l₁ l₂ x ≤ M * (n : ℝ) } := by
      intro x hx y hy a b ha hb hab
      change supportVal l₁ l₂ (a • x + b • y) ≤ M * (n : ℝ)
      have hlin : supportVal l₁ l₂ (a • x + b • y) =
          a * supportVal l₁ l₂ x + b * supportVal l₁ l₂ y := by
        unfold supportVal; simp; ring
      rw [hlin]
      calc a * supportVal l₁ l₂ x + b * supportVal l₁ l₂ y
          ≤ a * (M * (n : ℝ)) + b * (M * (n : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
        _ = M * (n : ℝ) := by rw [← add_mul, hab, one_mul]
    have hsub : Q1Region (N.Tblock n) ⊆ { x : ℝ × ℝ | supportVal l₁ l₂ x ≤ M * (n : ℝ) } := by
      refine closure_minimal (convexHull_min (iUnion₂_subset fun τ hτ => ?_) hconvex_le) hclosed_le
      rcases hτ with ⟨ρ₁, ρ₂, rfl⟩
      intro x hx
      exact hall ρ₁ ρ₂ x hx
    exact not_lt.mpr (hsub hx₁_Q1) hq₁_gt'
  rcases hex with ⟨ρ₁, ρ₂, x₂, hx₂_pent, hx₂_gt⟩
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    have hx₂_QTS : x₂ ∈ N.QTS :=
      mem_iUnion₂.mpr ⟨N.triple 1 ρ₁ ρ₂, subset_convexHull ℝ N.T1 ⟨ρ₁, ρ₂, rfl⟩, hx₂_pent⟩
    have hle := hQTS_le x₂ hx₂_QTS
    simp only [Nat.cast_one, mul_one] at hx₂_gt
    linarith
  have hsuper : ∑ t : Fin n, (N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).1 <
      (N.triple n ρ₁ ρ₂).1 := by
    by_contra hle1
    push_neg at hle1
    have hnn := inp.degradable_nonneg hdeg n ρ₁ ρ₂
    have hsum := inp.sum_le_add n ρ₁ ρ₂
    have h12 := inp.sum_cut_subadd hdeg n ρ₁ ρ₂
    have hub := (theorem1_part4_support_function hnn hsum hl₂ hl).1 x₂ hx₂_pent
    let τbar : RateTriple :=
      ((∑ t : Fin n, (N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).1) / (n : ℝ),
       (∑ t : Fin n, (N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).2.1) / (n : ℝ),
       (∑ t : Fin n, (N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).2.2) / (n : ℝ))
    have hτbar_mem : τbar ∈ convexHull ℝ N.T1 :=
      avg_single_use_mem_convexHull N hn (N.marg1 ρ₁) (N.marg2 ρ₂)
    have hτbar_nn : τbar.Nonneg := by
      refine ⟨div_nonneg (Finset.sum_nonneg fun t _ => (inp.degradable_nonneg hdeg 1 _ _).1) hnR.le,
              div_nonneg (Finset.sum_nonneg fun t _ => (inp.degradable_nonneg hdeg 1 _ _).2.1) hnR.le,
              div_nonneg (Finset.sum_nonneg fun t _ => (inp.degradable_nonneg hdeg 1 _ _).2.2) hnR.le⟩
    have hτbar_sum : τbar.2.2 ≤ τbar.1 + τbar.2.1 := by
      dsimp only [τbar]
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hnR.le
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun t _ => inp.sum_le_add 1 _ _
    obtain ⟨q_star, hq_star_pent, hq_star_eq⟩ :=
      (theorem1_part4_support_function hτbar_nn hτbar_sum hl₂ hl).2
    have hq_star_QTS : q_star ∈ N.QTS := mem_iUnion₂.mpr ⟨τbar, hτbar_mem, hq_star_pent⟩
    have hq_star_le : supportVal l₁ l₂ q_star ≤ M := hQTS_le q_star hq_star_QTS
    have hmin_le : min (N.triple n ρ₁ ρ₂).1 (N.triple n ρ₁ ρ₂).2.2 ≤
        (n : ℝ) * min τbar.1 τbar.2.2 := by
      rw [mul_min_of_nonneg _ _ hnR.le]
      have h1' : (n : ℝ) * τbar.1 = ∑ t : Fin n, (N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).1 :=
        mul_div_cancel₀ _ hnR.ne'
      have h12' : (n : ℝ) * τbar.2.2 = ∑ t : Fin n, (N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).2.2 :=
        mul_div_cancel₀ _ hnR.ne'
      rw [h1', h12']
      exact min_le_min hle1 h12
    have h12_eq : (n : ℝ) * τbar.2.2 = ∑ t : Fin n, (N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).2.2 :=
      mul_div_cancel₀ _ hnR.ne'
    have hbound : supportVal l₁ l₂ x₂ ≤ (n : ℝ) * supportVal l₁ l₂ q_star := by
      rw [hq_star_eq]
      nlinarith [hub, h12, h12_eq, hmin_le]
    nlinarith [hq_star_le, hbound, hx₂_gt]
  -- Step 4: By Parts (1) and (2), strict superadditivity forces both senders non-product.
  have hnot1 : ¬ N.IsProd1 ρ₁ := fun hp1 =>
    not_le.mpr hsuper ((theorem1_part1_own_product N ssa prod.toOwnProductInputs n).1 ρ₁ ρ₂ hp1)
  have hnot2 : ¬ N.IsProd2 ρ₂ := fun hp2 =>
    not_le.mpr hsuper ((theorem1_part2_other_product N hdeg ssa prod inp n).1 ρ₁ ρ₂ hp2)
  exact ⟨n, hn2, ρ₁, ρ₂, hnot1, hnot2, hsuper⟩

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion

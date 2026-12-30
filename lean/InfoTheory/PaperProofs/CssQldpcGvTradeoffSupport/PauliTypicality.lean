import InfoTheory.Core.Entropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic

/-!
# Strongly typical sets for correlated binary Pauli channels (Appendix A of `thm:pauli-hashing`)

Completely self-contained finite-sum formalization over `A = ZMod 2 × ZMod 2`:
1. `hoeffding_bernoulli`: `Real.log (1 - p + p * exp t) - p * t ≤ t^2 / 8` for `p ∈ [0, 1]`.
2. `atypical_prob_le`: `∑_{ω ∉ T_N(ν)} P^N(ω) ≤ 8 * exp (-2 * ν^2 * N)`.
3. `type_class_card_le` and `cond_type_class_card_le` via empirical distributions `Q`.
4. `exists_strongly_typical_set`: for any `P` on `ZMod 2 × ZMod 2` and any `u > 0`,
   there exist a tolerance `ν > 0`, `c0 > 0` and `N0 : ℕ` such that for all `N ≥ N0` the strongly
   typical set `T_N(ν)` (`stronglyTypical P ν`) satisfies all three items (i), (ii), (iii) required by `thm:pauli-hashing`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.PauliTypicality

open InfoTheory

abbrev Sym : Type := ZMod 2 × ZMod 2

/-- Joint Shannon entropy (base 2) of a nonnegative vector `p : ι → ℝ`. -/
noncomputable def ent2 {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  ∑ a : ι, negPLogP (p a)

theorem ent2_continuous {ι : Type*} [Fintype ι] : Continuous (ent2 (ι := ι)) := by
  have hcont : Continuous negPLogP := by
    unfold negPLogP InfoTheory.log2
    have heq : (fun x : ℝ => if x ≤ 0 then (0 : ℝ) else -x * (Real.log x / Real.log 2)) =
        fun x : ℝ => -(max x 0 * Real.log (max x 0)) / Real.log 2 := by
      ext x
      by_cases h : x ≤ 0
      · simp [h]
      · have hp : 0 < x := lt_of_not_ge h
        simp [h, max_eq_left hp.le]; ring
    rw [heq]
    exact (Real.continuous_mul_log.comp (continuous_id.max continuous_const)).neg.div_const _
  unfold ent2
  classical
  exact Finset.induction_on Finset.univ (by simpa using continuous_const) fun a s ha ih => by
    simp_rw [Finset.sum_insert ha]; exact (hcont.comp (continuous_apply a)).add ih

/-- Bernoulli Hoeffding lemma: `log (1 - p + p * exp t) - p * t ≤ t^2 / 8` for `p ∈ [0, 1]`. -/
theorem hoeffding_bernoulli {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    Real.log (1 - p + p * Real.exp t) - p * t ≤ t ^ 2 / 8 := by
  have hpos : ∀ s : ℝ, 0 < 1 - p + p * Real.exp s := fun s => by
    have he : 0 < Real.exp s := Real.exp_pos s
    by_cases h0 : p = 0
    · simp [h0]
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
      nlinarith
  let g : ℝ → ℝ := fun s => Real.log (1 - p + p * Real.exp s) - p * s - s ^ 2 / 8
  let g' : ℝ → ℝ := fun s => p * Real.exp s / (1 - p + p * Real.exp s) - p - s / 4
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s => by
    have hd1 : HasDerivAt (fun x => 1 - p + p * Real.exp x) (p * Real.exp s) s := by
      have h := (hasDerivAt_const s (1 - p)).add ((Real.hasDerivAt_exp s).const_mul p)
      convert h using 1; simp
    have hdp : HasDerivAt (fun x : ℝ => p * x) p s := by
      simpa using (hasDerivAt_id s).const_mul p
    have hd2 := (hd1.log (hpos s).ne').sub hdp
    have hd3 : HasDerivAt (fun x : ℝ => x ^ 2 / 8) (s / 4) s := by
      have := ((hasDerivAt_pow 2 s).div_const 8)
      convert this using 1; ring
    exact hd2.sub hd3
  let g'' : ℝ → ℝ := fun s =>
    let q := p * Real.exp s / (1 - p + p * Real.exp s)
    q * (1 - q) - 1 / 4
  have hg'_deriv : ∀ s : ℝ, HasDerivAt g' (g'' s) s := fun s => by
    have hnum : HasDerivAt (fun x => p * Real.exp x) (p * Real.exp s) s :=
      (Real.hasDerivAt_exp s).const_mul p
    have hden : HasDerivAt (fun x => 1 - p + p * Real.exp x) (p * Real.exp s) s := by
      have h := (hasDerivAt_const s (1 - p)).add hnum
      convert h using 1; simp
    have hdq := (hnum.div hden (hpos s).ne').sub (hasDerivAt_const s p)
    have hds : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) s := by
      simpa using (hasDerivAt_id s).div_const 4
    have hsub := hdq.sub hds
    convert hsub using 1
    simp only [g'']
    have hne : 1 - p + p * Real.exp s ≠ 0 := (hpos s).ne'
    field_simp [hne]; ring
  have hg''_nonpos : ∀ s : ℝ, g'' s ≤ 0 := fun s => by
    simp only [g'']
    have hsq : 0 ≤ (p * Real.exp s / (1 - p + p * Real.exp s) - 1 / 2) ^ 2 := sq_nonneg _
    nlinarith
  have hg'_anti : Antitone g' := antitone_of_deriv_nonpos
    (fun s => (hg'_deriv s).differentiableAt)
    (fun s => by rw [(hg'_deriv s).deriv]; exact hg''_nonpos s)
  have hg'0 : g' 0 = 0 := by simp [g']
  have hg0 : g 0 = 0 := by simp [g]
  suffices h : g t ≤ 0 by simp only [g] at h; linarith
  by_cases ht : 0 ≤ t
  · have hmono : AntitoneOn g (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s _ => (hg_deriv s).continuousAt.continuousWithinAt)
        (fun s _ => (hg_deriv s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hg_deriv s).deriv, ← hg'0]
          exact hg'_anti (interior_subset hs))
    rw [← hg0]; exact hmono (Set.mem_Ici.mpr le_rfl) ht ht
  · have ht' : t ≤ 0 := le_of_not_ge ht
    have hmono : MonotoneOn g (Set.Iic 0) :=
      monotoneOn_of_deriv_nonneg (convex_Iic 0)
        (fun s _ => (hg_deriv s).continuousAt.continuousWithinAt)
        (fun s _ => (hg_deriv s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hg_deriv s).deriv, ← hg'0]
          exact hg'_anti (interior_subset hs))
    rw [← hg0]; exact hmono ht' (Set.mem_Iic.mpr le_rfl) ht'

/-- Empirical count of symbol `a` in a sequence `ω : Fin N → α`. -/
def empCount {N : ℕ} {α : Type*} [DecidableEq α] (ω : Fin N → α) (a : α) : ℕ :=
  (Finset.univ.filter fun i : Fin N => ω i = a).card

/-- Empirical distribution `Q_ω(a) = empCount ω a / N`. -/
noncomputable def empType {N : ℕ} {α : Type*} [DecidableEq α] (ω : Fin N → α) (a : α) : ℝ :=
  (empCount ω a : ℝ) / (N : ℝ)

/-- Strongly typical set `T_N(ν)` on `Fin N → Sym`. -/
noncomputable def stronglyTypical {N : ℕ} (P : Sym → ℝ) (ν : ℝ) : Finset (Fin N → Sym) := by
  classical
  exact Finset.univ.filter fun ω =>
    (∀ a : Sym, P a = 0 → empCount ω a = 0) ∧
    (∀ a : Sym, |empType ω a - P a| ≤ ν)

/-- Exact product probability of `ω : Fin N → α` under distribution `P`. -/
def prodProb {N : ℕ} {α : Type*} (P : α → ℝ) (ω : Fin N → α) : ℝ :=
  ∏ i : Fin N, P (ω i)

theorem prodProb_nonneg {N : ℕ} {α : Type*} {P : α → ℝ} (hP0 : ∀ a, 0 ≤ P a)
    (ω : Fin N → α) : 0 ≤ prodProb P ω :=
  Finset.prod_nonneg fun _ _ => hP0 _

theorem prodProb_eq_prod_pow {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → ℝ) (ω : Fin N → α) :
    prodProb P ω = ∏ a : α, P a ^ empCount ω a := by
  unfold prodProb
  symm
  calc ∏ a : α, P a ^ empCount ω a
      = ∏ a : α, ∏ _i ∈ Finset.univ.filter (fun i : Fin N => ω i = a), P a :=
          Finset.prod_congr rfl fun a _ => by rw [Finset.prod_const]; rfl
    _ = ∏ a : α, ∏ i ∈ Finset.univ.filter (fun i : Fin N => ω i = a), P (ω i) :=
          Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun i hi => by
            rw [(Finset.mem_filter.mp hi).2]
    _ = ∏ i : Fin N, P (ω i) :=
          Finset.prod_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) (fun i => P (ω i))

theorem sum_prodProb {N : ℕ} {α : Type*} [Fintype α] (P : α → ℝ) (hsum : ∑ a : α, P a = 1) :
    ∑ ω : Fin N → α, prodProb P ω = 1 := by
  unfold prodProb
  rw [← Fintype.prod_sum (fun (_ : Fin N) (a : α) => P a)]
  simp [hsum]

/-- One-sided Hoeffding tail bound for `empCount` on `Fin N → α`. -/
theorem hoeffding_one_sided {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → ℝ) (hP0 : ∀ a, 0 ≤ P a) (hsum : ∑ a : α, P a = 1)
    (a : α) {ν : ℝ} (hν : 0 < ν) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → α => ν * (N : ℝ) < (empCount ω a : ℝ) - P a * (N : ℝ)),
      prodProb P ω ≤ Real.exp (-2 * ν ^ 2 * (N : ℝ)) := by
  have hPa0 : 0 ≤ P a := hP0 a
  have hPa1 : P a ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun b _ => hP0 b) (Finset.mem_univ a)
  let t : ℝ := 4 * ν
  have ht_pos : 0 < t := by linarith
  have hmgf : ∑ ω : Fin N → α, prodProb P ω * Real.exp (t * ((empCount ω a : ℝ) - P a * (N : ℝ))) =
      (1 - P a + P a * Real.exp t) ^ N * Real.exp (-t * P a * (N : ℝ)) := by
    have hterm : ∀ ω : Fin N → α,
        prodProb P ω * Real.exp (t * ((empCount ω a : ℝ) - P a * (N : ℝ))) =
        (∏ i : Fin N, P (ω i) * Real.exp (t * (if ω i = a then (1 : ℝ) else 0))) *
          Real.exp (-t * P a * (N : ℝ)) := fun ω => by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      have hcnt : ∑ i : Fin N, t * (if ω i = a then (1 : ℝ) else 0) = t * (empCount ω a : ℝ) := by
        rw [← Finset.mul_sum]; congr 1
        simp [empCount]
      unfold prodProb
      rw [hcnt, mul_assoc (∏ i : Fin N, P (ω i)), ← Real.exp_add]
      congr 2; simp only [t]; ring
    simp_rw [hterm, ← Finset.sum_mul]
    congr 1
    rw [← Fintype.prod_sum (fun (_ : Fin N) (b : α) => P b * Real.exp (t * (if b = a then (1 : ℝ) else 0)))]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hrest : ∑ b ∈ Finset.univ.erase a, P b * Real.exp (t * (if b = a then (1 : ℝ) else 0)) =
        1 - P a := by
      have heq : ∑ b ∈ Finset.univ.erase a, P b * Real.exp (t * (if b = a then (1 : ℝ) else 0)) =
          ∑ b ∈ Finset.univ.erase a, P b :=
        Finset.sum_congr rfl fun b hb => by simp [(Finset.mem_erase.mp hb).1]
      rw [heq]
      have := Finset.add_sum_erase Finset.univ P (Finset.mem_univ a)
      linarith
    rw [hrest]; simp; ring
  have hmark :
      (∑ ω ∈ Finset.univ.filter (fun ω : Fin N → α => ν * (N : ℝ) < (empCount ω a : ℝ) - P a * (N : ℝ)),
        prodProb P ω) * Real.exp (t * (ν * (N : ℝ))) ≤
      ∑ ω : Fin N → α, prodProb P ω * Real.exp (t * ((empCount ω a : ℝ) - P a * (N : ℝ))) := by
    calc _ = ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → α => ν * (N : ℝ) < (empCount ω a : ℝ) - P a * (N : ℝ)),
              prodProb P ω * Real.exp (t * (ν * (N : ℝ))) := Finset.sum_mul ..
      _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → α => ν * (N : ℝ) < (empCount ω a : ℝ) - P a * (N : ℝ)),
              prodProb P ω * Real.exp (t * ((empCount ω a : ℝ) - P a * (N : ℝ))) :=
            Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2.le ht_pos.le))
              (prodProb_nonneg hP0 ω)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun ω _ _ => mul_nonneg (prodProb_nonneg hP0 ω) (Real.exp_pos _).le
  have hhoef := hoeffding_bernoulli hPa0 hPa1 t
  have hpos_base : 0 < 1 - P a + P a * Real.exp t := by
    by_cases h0 : P a = 0
    · simp [h0]
    · have : 0 < P a := lt_of_le_of_ne hPa0 (Ne.symm h0); nlinarith [Real.exp_pos t]
  have hrhs_le : (1 - P a + P a * Real.exp t) ^ N * Real.exp (-t * P a * (N : ℝ)) ≤
      Real.exp (t ^ 2 / 8 * (N : ℝ)) := by
    rw [show (1 - P a + P a * Real.exp t) ^ N =
        Real.exp ((N : ℝ) * Real.log (1 - P a + P a * Real.exp t)) by
      rw [Real.exp_nat_mul, Real.exp_log hpos_base]]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  rw [hmgf] at hmark
  have hcomb : (∑ ω ∈ Finset.univ.filter (fun ω : Fin N → α => ν * (N : ℝ) < (empCount ω a : ℝ) - P a * (N : ℝ)),
      prodProb P ω) * Real.exp (t * (ν * (N : ℝ))) ≤ Real.exp (t ^ 2 / 8 * (N : ℝ)) :=
    hmark.trans hrhs_le
  have hdiv := (le_div_iff₀ (Real.exp_pos _)).mpr hcomb
  rw [← Real.exp_sub] at hdiv
  exact hdiv.trans_eq (by congr 1; simp only [t]; ring)

/-- Two-sided Hoeffding tail for `empCount` (apply one-sided to `empCount ω a` and complement). -/
theorem hoeffding_two_sided {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → ℝ) (hP0 : ∀ a, 0 ≤ P a) (hsum : ∑ a : α, P a = 1)
    (a : α) {ν : ℝ} (hν : 0 < ν) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → α => ν * (N : ℝ) < |(empCount ω a : ℝ) - P a * (N : ℝ)|),
      prodProb P ω ≤ 2 * Real.exp (-2 * ν ^ 2 * (N : ℝ)) := by
  have hneg : ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → α => ν * (N : ℝ) < P a * (N : ℝ) - (empCount ω a : ℝ)),
      prodProb P ω ≤ Real.exp (-2 * ν ^ 2 * (N : ℝ)) := by
    have hPa0 : 0 ≤ P a := hP0 a
    have hPa1 : P a ≤ 1 := by
      rw [← hsum]; exact Finset.single_le_sum (fun b _ => hP0 b) (Finset.mem_univ a)
    let t : ℝ := -4 * ν
    have hmgf : ∑ ω : Fin N → α, prodProb P ω * Real.exp (t * ((empCount ω a : ℝ) - P a * (N : ℝ))) =
        (1 - P a + P a * Real.exp t) ^ N * Real.exp (-t * P a * (N : ℝ)) := by
      have hterm : ∀ ω : Fin N → α,
          prodProb P ω * Real.exp (t * ((empCount ω a : ℝ) - P a * (N : ℝ))) =
          (∏ i : Fin N, P (ω i) * Real.exp (t * (if ω i = a then (1 : ℝ) else 0))) *
            Real.exp (-t * P a * (N : ℝ)) := fun ω => by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum]
        have hcnt : ∑ i : Fin N, t * (if ω i = a then (1 : ℝ) else 0) = t * (empCount ω a : ℝ) := by
          rw [← Finset.mul_sum]; congr 1
          simp [empCount]
        unfold prodProb
        rw [hcnt, mul_assoc (∏ i : Fin N, P (ω i)), ← Real.exp_add]
        congr 2; simp only [t]; ring
      simp_rw [hterm, ← Finset.sum_mul]; congr 1
      rw [← Fintype.prod_sum (fun (_ : Fin N) (b : α) => P b * Real.exp (t * (if b = a then (1 : ℝ) else 0)))]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hrest : ∑ b ∈ Finset.univ.erase a, P b * Real.exp (t * (if b = a then (1 : ℝ) else 0)) =
          1 - P a := by
        have heq : ∑ b ∈ Finset.univ.erase a, P b * Real.exp (t * (if b = a then (1 : ℝ) else 0)) =
            ∑ b ∈ Finset.univ.erase a, P b :=
          Finset.sum_congr rfl fun b hb => by simp [(Finset.mem_erase.mp hb).1]
        rw [heq]; linarith [Finset.add_sum_erase Finset.univ P (Finset.mem_univ a)]
      rw [hrest]; simp; ring
    have hmark :
        (∑ ω ∈ Finset.univ.filter (fun ω : Fin N → α => ν * (N : ℝ) < P a * (N : ℝ) - (empCount ω a : ℝ)),
          prodProb P ω) * Real.exp (4 * ν * (ν * (N : ℝ))) ≤
        ∑ ω : Fin N → α, prodProb P ω * Real.exp (t * ((empCount ω a : ℝ) - P a * (N : ℝ))) := by
      calc _ = ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → α => ν * (N : ℝ) < P a * (N : ℝ) - (empCount ω a : ℝ)),
                prodProb P ω * Real.exp (4 * ν * (ν * (N : ℝ))) := Finset.sum_mul ..
        _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → α => ν * (N : ℝ) < P a * (N : ℝ) - (empCount ω a : ℝ)),
                prodProb P ω * Real.exp (t * ((empCount ω a : ℝ) - P a * (N : ℝ))) :=
              Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by
                  have := (Finset.mem_filter.mp hω).2; simp only [t]; nlinarith))
                (prodProb_nonneg hP0 ω)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun ω _ _ => mul_nonneg (prodProb_nonneg hP0 ω) (Real.exp_pos _).le
    have hhoef := hoeffding_bernoulli hPa0 hPa1 t
    have hpos_base : 0 < 1 - P a + P a * Real.exp t := by
      by_cases h0 : P a = 0
      · simp [h0]
      · have : 0 < P a := lt_of_le_of_ne hPa0 (Ne.symm h0); nlinarith [Real.exp_pos t]
    have hrhs_le : (1 - P a + P a * Real.exp t) ^ N * Real.exp (-t * P a * (N : ℝ)) ≤
        Real.exp (t ^ 2 / 8 * (N : ℝ)) := by
      rw [show (1 - P a + P a * Real.exp t) ^ N =
          Real.exp ((N : ℝ) * Real.log (1 - P a + P a * Real.exp t)) by
        rw [Real.exp_nat_mul, Real.exp_log hpos_base]]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    rw [hmgf] at hmark
    have hdiv := (le_div_iff₀ (Real.exp_pos _)).mpr (hmark.trans hrhs_le)
    rw [← Real.exp_sub] at hdiv
    exact hdiv.trans_eq (by congr 1; simp only [t]; ring)
  have hpos := hoeffding_one_sided (N := N) P hP0 hsum a hν
  have hsub : (Finset.univ.filter fun ω : Fin N → α => ν * (N : ℝ) < |(empCount ω a : ℝ) - P a * (N : ℝ)|) ⊆
      (Finset.univ.filter fun ω : Fin N → α => ν * (N : ℝ) < (empCount ω a : ℝ) - P a * (N : ℝ)) ∪
      (Finset.univ.filter fun ω : Fin N → α => ν * (N : ℝ) < P a * (N : ℝ) - (empCount ω a : ℝ)) := by
    intro ω hω
    have := (Finset.mem_filter.mp hω).2
    rcases lt_abs.mp this with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
  have hsub_le : ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → α => ν * (N : ℝ) < |(empCount ω a : ℝ) - P a * (N : ℝ)|),
      prodProb P ω ≤
      ∑ ω ∈ (Finset.univ.filter fun ω : Fin N → α => ν * (N : ℝ) < (empCount ω a : ℝ) - P a * (N : ℝ)) ∪
          (Finset.univ.filter fun ω : Fin N → α => ν * (N : ℝ) < P a * (N : ℝ) - (empCount ω a : ℝ)),
          prodProb P ω :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => prodProb_nonneg hP0 ω
  have h1 := Finset.sum_union_inter
    (s₁ := Finset.univ.filter (fun ω : Fin N → α => ν * (N : ℝ) < (empCount ω a : ℝ) - P a * (N : ℝ)))
    (s₂ := Finset.univ.filter (fun ω : Fin N → α => ν * (N : ℝ) < P a * (N : ℝ) - (empCount ω a : ℝ)))
    (f := prodProb P)
  have hnn : 0 ≤ ∑ ω ∈ (Finset.univ.filter (fun ω : Fin N → α => ν * (N : ℝ) < (empCount ω a : ℝ) - P a * (N : ℝ))) ∩
      (Finset.univ.filter (fun ω : Fin N → α => ν * (N : ℝ) < P a * (N : ℝ) - (empCount ω a : ℝ))), prodProb P ω :=
    Finset.sum_nonneg fun ω _ => prodProb_nonneg hP0 ω
  linarith

/-- Atypicality probability bound: `P[(X^N, Z^N) ∉ T_N(ν)] ≤ 8 * exp (-2 * ν^2 * N)`. -/
theorem atypical_prob_le {N : ℕ} (hN : 1 ≤ N)
    (P : Sym → ℝ) (hP0 : ∀ a, 0 ≤ P a) (hsum : ∑ a : Sym, P a = 1) {ν : ℝ} (hν : 0 < ν) :
    ∑ ω ∈ (stronglyTypical (N := N) P ν)ᶜ, prodProb P ω ≤ 8 * Real.exp (-2 * ν ^ 2 * (N : ℝ)) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let badZero := Finset.univ.filter fun ω : Fin N → Sym => ∃ a : Sym, P a = 0 ∧ empCount ω a ≠ 0
  let badDev (a : Sym) := Finset.univ.filter fun ω : Fin N → Sym =>
    ν * (N : ℝ) < |(empCount ω a : ℝ) - P a * (N : ℝ)|
  have hsub : (stronglyTypical (N := N) P ν)ᶜ ⊆ badZero ∪ Finset.univ.biUnion badDev := by
    intro ω hω
    have hnot : ¬ ((∀ a : Sym, P a = 0 → empCount ω a = 0) ∧
        (∀ a : Sym, |empType ω a - P a| ≤ ν)) := by
      simpa [stronglyTypical] using hω
    by_cases hz : ∀ a : Sym, P a = 0 → empCount ω a = 0
    · apply Finset.mem_union_right
      have hex : ∃ a : Sym, ν < |empType ω a - P a| := by
        by_contra hall; push Not at hall; exact hnot ⟨hz, hall⟩
      obtain ⟨a, ha⟩ := hex
      refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have heq : |(empCount ω a : ℝ) - P a * (N : ℝ)| = |empType ω a - P a| * (N : ℝ) := by
        rw [show (empCount ω a : ℝ) - P a * (N : ℝ) = (empType ω a - P a) * (N : ℝ) by
          simp only [empType]; field_simp [hNpos.ne'], abs_mul, abs_of_pos hNpos]
      rw [heq]; exact mul_lt_mul_of_pos_right ha hNpos
    · apply Finset.mem_union_left
      push Not at hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
  have hzero : ∑ ω ∈ badZero, prodProb P ω = 0 := by
    apply Finset.sum_eq_zero; intro ω hω
    obtain ⟨a, hPa, hcnt⟩ := (Finset.mem_filter.mp hω).2
    rw [prodProb_eq_prod_pow]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by rw [hPa, zero_pow hcnt])
  have hsu : ∀ (A B : Finset (Fin N → Sym)),
      ∑ ω ∈ A ∪ B, prodProb P ω ≤ (∑ ω ∈ A, prodProb P ω) + ∑ ω ∈ B, prodProb P ω := fun A B => by
    have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := prodProb P)
    have hnn : 0 ≤ ∑ ω ∈ A ∩ B, prodProb P ω := Finset.sum_nonneg fun ω _ => prodProb_nonneg hP0 ω
    linarith
  have hsbu : ∀ (S : Finset Sym),
      ∑ ω ∈ S.biUnion badDev, prodProb P ω ≤ ∑ a ∈ S, ∑ ω ∈ badDev a, prodProb P ω := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (hsu _ _).trans (add_le_add le_rfl ih)
  calc ∑ ω ∈ (stronglyTypical (N := N) P ν)ᶜ, prodProb P ω
      ≤ ∑ ω ∈ badZero ∪ Finset.univ.biUnion badDev, prodProb P ω :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => prodProb_nonneg hP0 ω
    _ ≤ (∑ ω ∈ badZero, prodProb P ω) + ∑ ω ∈ Finset.univ.biUnion badDev, prodProb P ω :=
          hsu _ _
    _ = ∑ ω ∈ Finset.univ.biUnion badDev, prodProb P ω := by rw [hzero, zero_add]
    _ ≤ ∑ a : Sym, ∑ ω ∈ badDev a, prodProb P ω := hsbu Finset.univ
    _ ≤ ∑ _a : Sym, (2 * Real.exp (-2 * ν ^ 2 * (N : ℝ))) :=
          Finset.sum_le_sum fun a _ => hoeffding_two_sided P hP0 hsum a hν
    _ = 8 * Real.exp (-2 * ν ^ 2 * (N : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, show Fintype.card Sym = 4 by decide, nsmul_eq_mul]; ring

/-- Type-class cardinality bound: `|{ω | empCount ω = c}| ≤ 2 ^ (N * ent2 (c / N))`. -/
theorem type_class_card_le {N : ℕ} (hN : 1 ≤ N) (c : Sym → ℕ) (hsum : ∑ a : Sym, c a = N) :
    ((Finset.univ.filter fun ω : Fin N → Sym => empCount ω = c).card : ℝ) ≤
      (2 : ℝ) ^ ((N : ℝ) * ent2 (fun a : Sym => (c a : ℝ) / (N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let Q : Sym → ℝ := fun a => (c a : ℝ) / (N : ℝ)
  have hQ0 : ∀ a, 0 ≤ Q a := fun _ => div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hQsum : ∑ a : Sym, Q a = 1 := by
    simp only [Q, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, hsum]
    exact mul_inv_cancel₀ hNpos.ne'
  have hprob_eq : ∀ ω ∈ Finset.univ.filter (fun ω : Fin N → Sym => empCount ω = c),
      prodProb Q ω = (2 : ℝ) ^ (-(N : ℝ) * ent2 Q) := by
    intro ω hω
    have hc : empCount ω = c := (Finset.mem_filter.mp hω).2
    rw [prodProb_eq_prod_pow, hc]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hfactor : ∀ a : Sym, Q a ^ c a = (2 : ℝ) ^ (-(N : ℝ) * negPLogP (Q a)) := fun a => by
      by_cases h0 : c a = 0
      · simp [h0, Q, negPLogP]
      · have hpos : 0 < Q a := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)) hNpos
        have hneg : negPLogP (Q a) = -Q a * (Real.log (Q a) / Real.log 2) := by
          unfold negPLogP InfoTheory.log2; simp [not_le_of_gt hpos]
        rw [hneg]
        have hexp : -(N : ℝ) * (-Q a * (Real.log (Q a) / Real.log 2)) =
            (c a : ℝ) * (Real.log (Q a) / Real.log 2) := by
          simp only [Q]; field_simp [hNpos.ne']
        rw [hexp, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : Real.log 2 * ((c a : ℝ) * (Real.log (Q a) / Real.log 2)) = (c a : ℝ) * Real.log (Q a) := by
          field_simp [hlog2.ne']
        rw [this, Real.exp_nat_mul, Real.exp_log hpos]
    simp_rw [hfactor, ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; unfold ent2; rw [Finset.mul_sum]
  have hle1 : ((Finset.univ.filter fun ω : Fin N → Sym => empCount ω = c).card : ℝ) *
      (2 : ℝ) ^ (-(N : ℝ) * ent2 Q) ≤ 1 := by
    calc _ = ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → Sym => empCount ω = c), prodProb Q ω := by
              rw [← nsmul_eq_mul, ← Finset.sum_const]
              exact Finset.sum_congr rfl fun ω hω => (hprob_eq ω hω).symm
      _ ≤ ∑ ω : Fin N → Sym, prodProb Q ω :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ω _ _ => prodProb_nonneg hQ0 ω
      _ = 1 := sum_prodProb Q hQsum
  calc ((Finset.univ.filter fun ω : Fin N → Sym => empCount ω = c).card : ℝ)
      = ((Finset.univ.filter fun ω : Fin N → Sym => empCount ω = c).card : ℝ) *
          (2 : ℝ) ^ (-(N : ℝ) * ent2 Q) * (2 : ℝ) ^ ((N : ℝ) * ent2 Q) := by
          rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; simp
    _ ≤ 1 * (2 : ℝ) ^ ((N : ℝ) * ent2 Q) := mul_le_mul_of_nonneg_right hle1 (by positivity)
    _ = (2 : ℝ) ^ ((N : ℝ) * ent2 Q) := one_mul _

/-- Conditional type-class cardinality bound: for fixed `z' : Fin N → ZMod 2` and joint count `c`,
`|{x' | empCount (x', z') = c}| ≤ 2 ^ (N * (ent2 Q - ent2 Q_Z))`. -/
theorem cond_type_class_card_le {N : ℕ} (hN : 1 ≤ N)
    (z' : Fin N → ZMod 2) (c : Sym → ℕ) (hsum : ∑ a : Sym, c a = N) :
    ((Finset.univ.filter fun x' : Fin N → ZMod 2 =>
        empCount (fun i => (x' i, z' i)) = c).card : ℝ) ≤
      (2 : ℝ) ^ ((N : ℝ) * (ent2 (fun a : Sym => (c a : ℝ) / (N : ℝ)) -
        ent2 (fun z : ZMod 2 => ((c (0, z) + c (1, z) : ℕ) : ℝ) / (N : ℝ)))) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let Q : Sym → ℝ := fun a => (c a : ℝ) / (N : ℝ)
  let cZ : ZMod 2 → ℕ := fun z => c (0, z) + c (1, z)
  let QZ : ZMod 2 → ℝ := fun z => (cZ z : ℝ) / (N : ℝ)
  let Qcond : ZMod 2 → ZMod 2 → ℝ := fun x z => if cZ z = 0 then 0 else (c (x, z) : ℝ) / (cZ z : ℝ)
  have hcond_nn : ∀ x z, 0 ≤ Qcond x z := fun x z => by
    simp only [Qcond]; split_ifs
    · rfl
    · positivity
  have hcond_sum : ∀ z, cZ z ≠ 0 → ∑ x : ZMod 2, Qcond x z = 1 := fun z hz => by
    have hz_pos : (0 : ℝ) < (cZ z : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    have : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [this, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp only [Qcond, hz, ite_false]
    rw [← add_div, ← Nat.cast_add]
    exact div_self hz_pos.ne'
  have hsum_le1 : ∑ x' ∈ Finset.univ.filter (fun x' : Fin N → ZMod 2 =>
      empCount (fun i => (x' i, z' i)) = c), ∏ i : Fin N, Qcond (x' i) (z' i) ≤ 1 := by
    calc _ ≤ ∑ x' : Fin N → ZMod 2, ∏ i : Fin N, Qcond (x' i) (z' i) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun x' _ _ => Finset.prod_nonneg fun i _ => hcond_nn _ _
      _ = ∏ i : Fin N, ∑ x : ZMod 2, Qcond x (z' i) := by
              rw [← Fintype.prod_sum (fun (i : Fin N) (x : ZMod 2) => Qcond x (z' i))]
      _ ≤ 1 := by
              have hle1 : ∀ i : Fin N, ∑ x : ZMod 2, Qcond x (z' i) ≤ 1 := fun i => by
                by_cases hz : cZ (z' i) = 0
                · simp [Qcond, hz]
                · exact (hcond_sum (z' i) hz).le
              have hnn : ∀ i : Fin N, 0 ≤ ∑ x : ZMod 2, Qcond x (z' i) := fun i =>
                Finset.sum_nonneg fun x _ => hcond_nn x (z' i)
              induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
              | empty => simp
              | insert i s hi ih =>
                rw [Finset.prod_insert hi]
                nlinarith [hle1 i, hnn i, Finset.prod_nonneg (s := s) fun j _ => hnn j]
  have hprob_eq : ∀ x' ∈ Finset.univ.filter (fun x' : Fin N → ZMod 2 =>
      empCount (fun i => (x' i, z' i)) = c),
      ∏ i : Fin N, Qcond (x' i) (z' i) = (2 : ℝ) ^ (-(N : ℝ) * (ent2 Q - ent2 QZ)) := by
    intro x' hx'
    have hc : empCount (fun i => (x' i, z' i)) = c := (Finset.mem_filter.mp hx').2
    have hpow : ∏ i : Fin N, Qcond (x' i) (z' i) = ∏ a : Sym, Qcond a.1 a.2 ^ c a := by
      symm
      calc ∏ a : Sym, Qcond a.1 a.2 ^ c a
          = ∏ a : Sym, ∏ _i ∈ Finset.univ.filter (fun i : Fin N => (x' i, z' i) = a),
              Qcond a.1 a.2 := Finset.prod_congr rfl fun a _ => by
                rw [Finset.prod_const, ← hc]; rfl
        _ = ∏ a : Sym, ∏ i ∈ Finset.univ.filter (fun i : Fin N => (x' i, z' i) = a),
              Qcond (x' i) (z' i) := Finset.prod_congr rfl fun a _ =>
                Finset.prod_congr rfl fun i hi => by rw [← (Finset.mem_filter.mp hi).2]
        _ = ∏ i : Fin N, Qcond (x' i) (z' i) :=
              Finset.prod_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) (fun i => Qcond (x' i) (z' i))
    rw [hpow]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hfac : ∀ a : Sym, Qcond a.1 a.2 ^ c a =
        (2 : ℝ) ^ (-(N : ℝ) * (negPLogP (Q a) - (Q a / (if QZ a.2 = 0 then 1 else QZ a.2)) * negPLogP (QZ a.2))) := by
      intro ⟨x, z⟩
      by_cases h0 : c (x, z) = 0
      · simp [h0, Q, negPLogP]
      · have hcp : 0 < c (x, z) := Nat.pos_of_ne_zero h0
        have hcz_pos : 0 < cZ z := by
          have : (x = 0) ∨ (x = 1) := by
            have := x.val_lt
            by_cases h : x.val = 0
            · left; exact (ZMod.natCast_zmod_val x).symm.trans (by simp [h])
            · right; have h1 : x.val = 1 := by omega
              exact (ZMod.natCast_zmod_val x).symm.trans (by simp [h1])
          rcases this with rfl | rfl <;> dsimp [cZ] <;> omega
        have hQpos : 0 < Q (x, z) := div_pos (Nat.cast_pos.mpr hcp) hNpos
        have hQZpos : 0 < QZ z := div_pos (Nat.cast_pos.mpr hcz_pos) hNpos
        have hqc_eq : Qcond x z = Q (x, z) / QZ z := by
          simp only [Qcond, hcz_pos.ne', ite_false, Q, QZ]; field_simp [hNpos.ne']
        have h1 : negPLogP (Q (x, z)) = -Q (x, z) * (Real.log (Q (x, z)) / Real.log 2) := by
          unfold negPLogP InfoTheory.log2; simp [not_le_of_gt hQpos]
        have h2 : negPLogP (QZ z) = -QZ z * (Real.log (QZ z) / Real.log 2) := by
          unfold negPLogP InfoTheory.log2; simp [not_le_of_gt hQZpos]
        rw [hqc_eq, h1, h2, ite_eq_right hQZpos.ne']
        have hexp : -(N : ℝ) * (-Q (x, z) * (Real.log (Q (x, z)) / Real.log 2) -
            Q (x, z) / QZ z * (-QZ z * (Real.log (QZ z) / Real.log 2))) =
            (c (x, z) : ℝ) * (Real.log (Q (x, z) / QZ z) / Real.log 2) := by
          rw [Real.log_div hQpos.ne' hQZpos.ne']
          simp only [Q]; field_simp [hNpos.ne', hQZpos.ne', hlog2.ne']; ring
        rw [hexp, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : Real.log 2 * ((c (x, z) : ℝ) * (Real.log (Q (x, z) / QZ z) / Real.log 2)) =
            (c (x, z) : ℝ) * Real.log (Q (x, z) / QZ z) := by field_simp [hlog2.ne']
        rw [this, Real.exp_nat_mul, Real.exp_log (div_pos hQpos hQZpos)]
    simp_rw [hfac, ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    congr 1
    have hZ_sum : ∑ a : Sym, Q a / (if QZ a.2 = 0 then 1 else QZ a.2) * negPLogP (QZ a.2) = ent2 QZ := by
      unfold ent2
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h0 : QZ z = 0
      · simp [h0, negPLogP]
      · simp only [h0, ite_false]
        have : ∑ x : ZMod 2, Q (x, z) = QZ z := by
          have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
          rw [hu, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
          simp only [Q, QZ, cZ]; push_cast; ring
        simp_rw [← Finset.sum_mul, div_eq_mul_inv, ← Finset.sum_mul, this]
        rw [mul_inv_cancel₀ h0, one_mul]
    rw [hZ_sum]
  have hle1 : ((Finset.univ.filter fun x' : Fin N → ZMod 2 =>
      empCount (fun i => (x' i, z' i)) = c).card : ℝ) *
      (2 : ℝ) ^ (-(N : ℝ) * (ent2 Q - ent2 QZ)) ≤ 1 := by
    calc _ = ∑ x' ∈ Finset.univ.filter (fun x' : Fin N → ZMod 2 =>
              empCount (fun i => (x' i, z' i)) = c), ∏ i : Fin N, Qcond (x' i) (z' i) := by
                rw [← nsmul_eq_mul, ← Finset.sum_const]
                exact Finset.sum_congr rfl fun x' hx' => (hprob_eq x' hx').symm
      _ ≤ 1 := hsum_le1
  calc ((Finset.univ.filter fun x' : Fin N → ZMod 2 =>
          empCount (fun i => (x' i, z' i)) = c).card : ℝ)
      = ((Finset.univ.filter fun x' : Fin N → ZMod 2 =>
          empCount (fun i => (x' i, z' i)) = c).card : ℝ) *
          (2 : ℝ) ^ (-(N : ℝ) * (ent2 Q - ent2 QZ)) * (2 : ℝ) ^ ((N : ℝ) * (ent2 Q - ent2 QZ)) := by
          rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; simp
    _ ≤ 1 * (2 : ℝ) ^ ((N : ℝ) * (ent2 Q - ent2 QZ)) := mul_le_mul_of_nonneg_right hle1 (by positivity)
    _ = (2 : ℝ) ^ ((N : ℝ) * (ent2 Q - ent2 QZ)) := one_mul _

/-- Helper: `(N + 1) ^ 4 ≤ 2 ^ (N * u / 2)` for all sufficiently large `N`. -/
theorem exists_N0_poly_le_exp {u : ℝ} (hu : 0 < u) :
    ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → ((N + 1 : ℕ) : ℝ) ^ 4 ≤ (2 : ℝ) ^ ((N : ℝ) * (u / 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set α := u * Real.log 2 / 8
  have hα : 0 < α := by positivity
  -- Use `e^x ≥ x^5 / 120` (from `Real.pow_div_factorial_le_exp`)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max 1 (120 * 2 ^ 5 / α ^ 5))
  have hN0_1 : 1 ≤ N0 := by exact_mod_cast (le_max_left _ _).trans hN0.le
  refine ⟨N0, hN0_1, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans hN0_1 hN)
    push_cast; linarith
  have h5 : α ^ 5 * (N : ℝ) ^ 5 / 120 ≤ Real.exp (α * (N : ℝ)) := by
    have := Real.pow_div_factorial_le_exp (α * (N : ℝ)) (by positivity) 5
    have hfac : (Nat.factorial 5 : ℝ) = 120 := by norm_num
    rw [hfac, mul_pow] at this
    exact this
  have hge : 120 * 2 ^ 5 / α ^ 5 < (N : ℝ) :=
    ((le_max_right _ _).trans_lt hN0).trans_le (by exact_mod_cast hN)
  have h1 : (N + 1 : ℝ) ≤ Real.exp (α * (N : ℝ)) := by
    have : 2 * (N : ℝ) ≤ α ^ 5 * (N : ℝ) ^ 5 / 120 := by
      have hα5 : 0 < α ^ 5 := pow_pos hα 5
      have hkey : 120 * 2 ^ 5 < (N : ℝ) * α ^ 5 := (div_lt_iff₀ hα5).mp hge
      have hN4 : 1 ≤ (N : ℝ) ^ 4 := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans hN0_1 hN)
        exact one_le_pow₀ this
      have hmul : 240 * (N : ℝ) ≤ α ^ 5 * (N : ℝ) ^ 5 := by
        calc 240 * (N : ℝ)
            ≤ (120 * 2 ^ 5) * (N : ℝ) := by nlinarith
          _ ≤ ((N : ℝ) * α ^ 5) * (N : ℝ) := by nlinarith
          _ = ((N : ℝ) * α ^ 5) * ((N : ℝ) * 1) := by ring
          _ ≤ ((N : ℝ) * α ^ 5) * (N : ℝ) ^ 4 := by
                have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans hN0_1 hN)
                have hN_le_N4 : (N : ℝ) ≤ (N : ℝ) ^ 4 := by
                  calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
                    _ ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
                have hprod_le : (N : ℝ) * 1 ≤ (N : ℝ) ^ 4 := by linarith
                exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
          _ = α ^ 5 * (N : ℝ) ^ 5 := by ring
      linarith
    push_cast at hN1_le
    linarith
  have h4 : ((N + 1 : ℕ) : ℝ) ^ 4 ≤ (Real.exp (α * (N : ℝ))) ^ 4 := by
    push_cast; exact pow_le_pow_left₀ (by positivity) h1 4
  refine h4.trans_eq ?_
  rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1; simp only [α]; push_cast; ring

/-- **Main Appendix A theorem (`app:typicality`).** -/
theorem exists_strongly_typical_set
    (P : Sym → ℝ) (hP0 : ∀ a, 0 ≤ P a) (hsum : ∑ a : Sym, P a = 1)
    {u : ℝ} (hu : 0 < u) :
    let HXZ : ℝ := ent2 P
    let HX_Z : ℝ := HXZ - ent2 (fun z : ZMod 2 => P (0, z) + P (1, z))
    let HZ_X : ℝ := HXZ - ent2 (fun x : ZMod 2 => P (x, 0) + P (x, 1))
    ∃ (ν c0 : ℝ) (N0 : ℕ), 0 < ν ∧ 0 < c0 ∧ 1 ≤ N0 ∧
      ∀ N : ℕ, N0 ≤ N →
        ∃ T : Finset (Fin N → Sym), T = stronglyTypical P ν ∧
          (∑ ω ∈ Tᶜ, prodProb P ω ≤ (2 : ℝ) ^ (-c0 * (N : ℝ))) ∧
          ((T.card : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * (HXZ + u))) ∧
          (∀ z' : Fin N → ZMod 2,
            ((T.filter fun ω => (fun i => (ω i).2) = z').card : ℝ) ≤
              (2 : ℝ) ^ ((N : ℝ) * (HX_Z + u))) ∧
          (∀ x' : Fin N → ZMod 2,
            ((T.filter fun ω => (fun i => (ω i).1) = x').card : ℝ) ≤
              (2 : ℝ) ^ ((N : ℝ) * (HZ_X + u))) := by
  classical
  dsimp only
  set HXZ : ℝ := ent2 P
  set margZ : (Sym → ℝ) → (ZMod 2 → ℝ) := fun Q z => Q (0, z) + Q (1, z)
  set margX : (Sym → ℝ) → (ZMod 2 → ℝ) := fun Q x => Q (x, 0) + Q (x, 1)
  have hcont_H : Continuous (ent2 (ι := Sym)) := ent2_continuous
  have hcont_HZ : Continuous (fun Q : Sym → ℝ => ent2 Q - ent2 (margZ Q)) :=
    ent2_continuous.sub (ent2_continuous.comp (continuous_pi fun z =>
      (continuous_apply (0, z)).add (continuous_apply (1, z))))
  have hcont_HX : Continuous (fun Q : Sym → ℝ => ent2 Q - ent2 (margX Q)) :=
    ent2_continuous.sub (ent2_continuous.comp (continuous_pi fun x =>
      (continuous_apply (x, 0)).add (continuous_apply (x, 1))))
  obtain ⟨ν1, hν1_pos, hν1⟩ := Metric.continuousAt_iff.mp hcont_H.continuousAt (u / 2) (by linarith)
  obtain ⟨ν2, hν2_pos, hν2⟩ := Metric.continuousAt_iff.mp hcont_HZ.continuousAt (u / 2) (by linarith)
  obtain ⟨ν3, hν3_pos, hν3⟩ := Metric.continuousAt_iff.mp hcont_HX.continuousAt (u / 2) (by linarith)
  set ν : ℝ := min ν1 (min ν2 ν3) / 2
  have hν_pos : 0 < ν := by positivity
  have hdist_lt : ∀ Q : Sym → ℝ, (∀ a : Sym, |Q a - P a| ≤ ν) →
      dist Q P < ν1 ∧ dist Q P < ν2 ∧ dist Q P < ν3 := fun Q hQ => by
    have hd : dist Q P ≤ ν := by
      rw [dist_pi_le_iff hν_pos.le]
      intro a; simpa [Real.dist_eq] using hQ a
    refine ⟨hd.trans_lt ?_, hd.trans_lt ?_, hd.trans_lt ?_⟩
    · have : min ν1 (min ν2 ν3) ≤ ν1 := min_le_left _ _; simp only [ν]; linarith
    · have : min ν1 (min ν2 ν3) ≤ ν2 := (min_le_right _ _).trans (min_le_left _ _); simp only [ν]; linarith
    · have : min ν1 (min ν2 ν3) ≤ ν3 := (min_le_right _ _).trans (min_le_right _ _); simp only [ν]; linarith
  obtain ⟨N0_poly, hN0_poly1, hN0_poly⟩ := exists_N0_poly_le_exp hu
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c0 : ℝ := ν ^ 2 / Real.log 2
  have hc0_pos : 0 < c0 := by positivity
  obtain ⟨N0_atyp, hN0_atyp⟩ := exists_nat_gt (3 / (c0 * Real.log 2))
  let N0 : ℕ := max N0_poly (max 1 N0_atyp)
  refine ⟨ν, c0, N0, hν_pos, hc0_pos, le_trans hN0_poly1 (le_max_left _ _), fun N hN => ?_⟩
  have hN1 : 1 ≤ N := (le_trans (le_max_left 1 N0_atyp) (le_max_right N0_poly _)).trans hN
  have hNp : N0_poly ≤ N := (le_max_left _ _).trans hN
  have hNa : N0_atyp ≤ N := (le_trans (le_max_right 1 N0_atyp) (le_max_right N0_poly _)).trans hN
  let T := stronglyTypical (N := N) P ν
  refine ⟨T, rfl, ?_, ?_, ?_, ?_⟩
  · -- (i) Atypicality probability `≤ 8 * exp(-2 ν² N) ≤ 2^(-c0 N)`
    have hat := atypical_prob_le hN1 P hP0 hsum hν_pos
    refine hat.trans ?_
    have h8 : (8 : ℝ) ≤ Real.exp (ν ^ 2 * (N : ℝ)) := by
      have hlog8 : Real.log 8 < 3 := by
        have : (8 : ℝ) < Real.exp 3 := by
          have he : (2 : ℝ) < Real.exp 1 := by
            have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
          have h1 : (2 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
            pow_lt_pow_left₀ he (by norm_num) (by decide)
          rw [← Real.exp_nat_mul] at h1; norm_num at h1; exact h1
        exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr this
      have h3_le : 3 ≤ ν ^ 2 * (N : ℝ) := by
        have hgt : 3 / (c0 * Real.log 2) < (N : ℝ) := hN0_atyp.trans_le (by exact_mod_cast hNa)
        have hmul : 3 < (N : ℝ) * (c0 * Real.log 2) := (div_lt_iff₀ (mul_pos hc0_pos hlog2)).mp hgt
        have heq : c0 * Real.log 2 = ν ^ 2 := by simp only [c0]; field_simp [hlog2.ne']
        rw [heq] at hmul; linarith
      exact (Real.log_le_iff_le_exp (by norm_num)).mp (hlog8.le.trans h3_le)
    calc 8 * Real.exp (-2 * ν ^ 2 * (N : ℝ))
        ≤ Real.exp (ν ^ 2 * (N : ℝ)) * Real.exp (-2 * ν ^ 2 * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
      _ = Real.exp (-(ν ^ 2 * (N : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
      _ = (2 : ℝ) ^ (-c0 * (N : ℝ)) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            congr 1; simp only [c0]; field_simp [hlog2.ne']
  · -- (ii) `|T| ≤ (N+1)^4 * 2^(N(HXZ + u/2)) ≤ 2^(N(HXZ + u))`
    let goodTypes : Finset (Sym → Fin (N + 1)) := Finset.univ.filter fun c =>
      (∑ a : Sym, (c a).val = N) ∧ (∀ a : Sym, |((c a).val : ℝ) / (N : ℝ) - P a| ≤ ν)
    have hcov : T.card ≤ ∑ c ∈ goodTypes,
        (Finset.univ.filter fun ω : Fin N → Sym => empCount ω = fun a => (c a).val).card := by
      have hsub : T ⊆ goodTypes.biUnion fun c =>
          Finset.univ.filter fun ω : Fin N → Sym => empCount ω = fun a => (c a).val := by
        intro ω hω
        have ⟨_, hdev⟩ := (Finset.mem_filter.mp hω).2
        let c : Sym → Fin (N + 1) := fun a => ⟨empCount ω a, by
          have : empCount ω a ≤ N := (Finset.card_filter_le _ _).trans_eq (by simp)
          omega⟩
        have hc_sum : ∑ a : Sym, (c a).val = N := by
          simp only [c, empCount]
          have := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (f := ω) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)
          simpa using this.symm
        refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_sum, hdev⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc (T.card : ℝ)
        ≤ ∑ c ∈ goodTypes,
            ((Finset.univ.filter fun ω : Fin N → Sym => empCount ω = fun a => (c a).val).card : ℝ) := by
            exact_mod_cast hcov
      _ ≤ ∑ _c ∈ goodTypes, (2 : ℝ) ^ ((N : ℝ) * (HXZ + u / 2)) :=
            Finset.sum_le_sum fun c hc => by
              have ⟨hcs, hcd⟩ := (Finset.mem_filter.mp hc).2
              refine (type_class_card_le hN1 (fun a => (c a).val) hcs).trans ?_
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have hlt := hν1 (hdist_lt _ hcd).1
              rw [Real.dist_eq] at hlt
              have hent : ent2 (fun a : Sym => ((c a).val : ℝ) / (N : ℝ)) ≤ HXZ + u / 2 := by
                linarith [(abs_lt.mp hlt).2]
              exact mul_le_mul_of_nonneg_left hent (Nat.cast_nonneg N)
      _ = (goodTypes.card : ℝ) * (2 : ℝ) ^ ((N : ℝ) * (HXZ + u / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N + 1 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ ((N : ℝ) * (HXZ + u / 2)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hle : goodTypes.card ≤ (N + 1) ^ 4 :=
              (Finset.card_le_univ _).trans_eq (by
                rw [Fintype.card_fun, Fintype.card_fin, show Fintype.card Sym = 4 by decide])
            exact_mod_cast hle
      _ ≤ (2 : ℝ) ^ ((N : ℝ) * (u / 2)) * (2 : ℝ) ^ ((N : ℝ) * (HXZ + u / 2)) :=
            mul_le_mul_of_nonneg_right (hN0_poly N hNp) (by positivity)
      _ = (2 : ℝ) ^ ((N : ℝ) * (HXZ + u)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  · -- (iii-X) `|{x' | (x', z') ∈ T}| ≤ 2^(N(H(X|Z) + u))`
    intro z'
    let goodTypes : Finset (Sym → Fin (N + 1)) := Finset.univ.filter fun c =>
      (∑ a : Sym, (c a).val = N) ∧ (∀ a : Sym, |((c a).val : ℝ) / (N : ℝ) - P a| ≤ ν)
    have hcov : (T.filter fun ω => (fun i => (ω i).2) = z').card ≤
        ∑ c ∈ goodTypes, (Finset.univ.filter fun x' : Fin N → ZMod 2 =>
          empCount (fun i => (x' i, z' i)) = fun a => (c a).val).card := by
      have hinj : (T.filter fun ω => (fun i => (ω i).2) = z').card ≤
          (Finset.univ.filter fun x' : Fin N → ZMod 2 => (fun i => (x' i, z' i)) ∈ T).card :=
        Finset.card_le_card_of_injOn (fun ω i => (ω i).1)
          (fun ω hω => by
            have ⟨hT, hz⟩ := Finset.mem_filter.mp hω
            have heq : (fun i => ((ω i).1, z' i)) = ω := by
              funext i; exact Prod.ext rfl (congrFun hz.symm i)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [heq]⟩)
          (fun ω₁ h1 ω₂ h2 heq => by
            have hz1 := (Finset.mem_filter.mp h1).2
            have hz2 := (Finset.mem_filter.mp h2).2
            funext i; exact Prod.ext (congrFun heq i) ((congrFun hz1 i).trans (congrFun hz2 i).symm))
      refine hinj.trans ((Finset.card_le_card ?_).trans Finset.card_biUnion_le)
      intro x' hx'
      have hωT : (fun i => (x' i, z' i)) ∈ T := (Finset.mem_filter.mp hx').2
      have ⟨_, hdev⟩ := (Finset.mem_filter.mp hωT).2
      let c : Sym → Fin (N + 1) := fun a => ⟨empCount (fun i => (x' i, z' i)) a, by
        have : empCount (fun i => (x' i, z' i)) a ≤ N := (Finset.card_filter_le _ _).trans_eq (by simp)
        omega⟩
      have hc_sum : ∑ a : Sym, (c a).val = N := by
        simp only [c, empCount]
        have := Finset.card_eq_sum_card_fiberwise (s := Finset.univ)
          (f := fun i => (x' i, z' i)) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        simpa using this.symm
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_sum, hdev⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    calc ((T.filter fun ω => (fun i => (ω i).2) = z').card : ℝ)
        ≤ ∑ c ∈ goodTypes, ((Finset.univ.filter fun x' : Fin N → ZMod 2 =>
            empCount (fun i => (x' i, z' i)) = fun a => (c a).val).card : ℝ) := by
            exact_mod_cast hcov
      _ ≤ ∑ _c ∈ goodTypes, (2 : ℝ) ^ ((N : ℝ) * ((HXZ - ent2 (margZ P)) + u / 2)) :=
            Finset.sum_le_sum fun c hc => by
              have ⟨hcs, hcd⟩ := (Finset.mem_filter.mp hc).2
              refine (cond_type_class_card_le hN1 z' (fun a => (c a).val) hcs).trans ?_
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have hlt := hν2 (hdist_lt _ hcd).2.1
              rw [Real.dist_eq] at hlt
              have hm : (fun z : ZMod 2 => (((c (0, z)).val + (c (1, z)).val : ℕ) : ℝ) / (N : ℝ)) =
                  margZ (fun a : Sym => ((c a).val : ℝ) / (N : ℝ)) := by
                funext z; simp only [margZ]; push_cast; ring
              rw [hm]
              have hent : ent2 (fun a : Sym => ((c a).val : ℝ) / (N : ℝ)) -
                  ent2 (margZ (fun a : Sym => ((c a).val : ℝ) / (N : ℝ))) ≤
                  (HXZ - ent2 (margZ P)) + u / 2 := by
                linarith [(abs_lt.mp hlt).2]
              exact mul_le_mul_of_nonneg_left hent (Nat.cast_nonneg N)
      _ = (goodTypes.card : ℝ) * (2 : ℝ) ^ ((N : ℝ) * ((HXZ - ent2 (margZ P)) + u / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N + 1 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ ((N : ℝ) * ((HXZ - ent2 (margZ P)) + u / 2)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hle : goodTypes.card ≤ (N + 1) ^ 4 :=
              (Finset.card_le_univ _).trans_eq (by
                rw [Fintype.card_fun, Fintype.card_fin, show Fintype.card Sym = 4 by decide])
            exact_mod_cast hle
      _ ≤ (2 : ℝ) ^ ((N : ℝ) * (u / 2)) * (2 : ℝ) ^ ((N : ℝ) * ((HXZ - ent2 (margZ P)) + u / 2)) :=
            mul_le_mul_of_nonneg_right (hN0_poly N hNp) (by positivity)
      _ = (2 : ℝ) ^ ((N : ℝ) * ((HXZ - ent2 (margZ P)) + u)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  · -- (iii-Z) Symmetric bound for fixed `x'` via coordinate swap
    intro x'
    let Psw : Sym → ℝ := fun a => P (a.2, a.1)
    let Tsw : Finset (Fin N → Sym) := T.image fun ω i => ((ω i).2, (ω i).1)
    have hcard_eq : (T.filter fun ω => (fun i => (ω i).1) = x').card =
        (Tsw.filter fun ω => (fun i => (ω i).2) = x').card :=
      Finset.card_bij (fun ω _ i => ((ω i).2, (ω i).1))
        (fun ω hω => Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hω).1,
          (Finset.mem_filter.mp hω).2⟩)
        (fun ω₁ _ ω₂ _ h => funext fun i => Prod.ext (congrArg Prod.snd (congrFun h i))
          (congrArg Prod.fst (congrFun h i)))
        (fun ω hω => by
          obtain ⟨ω', hω', rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hω).1
          exact ⟨ω', Finset.mem_filter.mpr ⟨hω', (Finset.mem_filter.mp hω).2⟩, rfl⟩)
    let goodTypes : Finset (Sym → Fin (N + 1)) := Finset.univ.filter fun c =>
      (∑ a : Sym, (c a).val = N) ∧ (∀ a : Sym, |((c a).val : ℝ) / (N : ℝ) - P a| ≤ ν)
    have hcov : (T.filter fun ω => (fun i => (ω i).1) = x').card ≤
        ∑ c ∈ goodTypes, (Finset.univ.filter fun z' : Fin N → ZMod 2 =>
          empCount (fun i => (z' i, x' i)) = fun a => (c (a.2, a.1)).val).card := by
      have hinj : (T.filter fun ω => (fun i => (ω i).1) = x').card ≤
          (Finset.univ.filter fun z' : Fin N → ZMod 2 => (fun i => (x' i, z' i)) ∈ T).card :=
        Finset.card_le_card_of_injOn (fun ω i => (ω i).2)
          (fun ω hω => by
            have ⟨hT, hx⟩ := Finset.mem_filter.mp hω
            have heq : (fun i => (x' i, (ω i).2)) = ω := by
              funext i; exact Prod.ext (congrFun hx.symm i) rfl
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [heq]⟩)
          (fun ω₁ h1 ω₂ h2 heq => by
            have hx1 := (Finset.mem_filter.mp h1).2
            have hx2 := (Finset.mem_filter.mp h2).2
            funext i; exact Prod.ext ((congrFun hx1 i).trans (congrFun hx2 i).symm) (congrFun heq i))
      refine hinj.trans ((Finset.card_le_card ?_).trans Finset.card_biUnion_le)
      intro z' hz'
      have hωT : (fun i => (x' i, z' i)) ∈ T := (Finset.mem_filter.mp hz').2
      have ⟨_, hdev⟩ := (Finset.mem_filter.mp hωT).2
      let c : Sym → Fin (N + 1) := fun a => ⟨empCount (fun i => (x' i, z' i)) a, by
        have : empCount (fun i => (x' i, z' i)) a ≤ N := (Finset.card_filter_le _ _).trans_eq (by simp)
        omega⟩
      have hc_sum : ∑ a : Sym, (c a).val = N := by
        simp only [c, empCount]
        have := Finset.card_eq_sum_card_fiberwise (s := Finset.univ)
          (f := fun i => (x' i, z' i)) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        simpa using this.symm
      refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_sum, hdev⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun ⟨z, x⟩ => by
          dsimp [c, empCount]; congr 1; ext i; simp [Prod.ext_iff, and_comm]⟩⟩
    calc ((T.filter fun ω => (fun i => (ω i).1) = x').card : ℝ)
        ≤ ∑ c ∈ goodTypes, ((Finset.univ.filter fun z' : Fin N → ZMod 2 =>
            empCount (fun i => (z' i, x' i)) = fun a => (c (a.2, a.1)).val).card : ℝ) := by
            exact_mod_cast hcov
      _ ≤ ∑ _c ∈ goodTypes, (2 : ℝ) ^ ((N : ℝ) * ((HXZ - ent2 (margX P)) + u / 2)) :=
            Finset.sum_le_sum fun c hc => by
              have ⟨hcs, hcd⟩ := (Finset.mem_filter.mp hc).2
              have hcs_sw : ∑ a : Sym, (c (a.2, a.1)).val = N := by
                calc ∑ a : Sym, (c (a.2, a.1)).val
                    = ∑ a : Sym, (c a).val :=
                        Equiv.sum_comp (Equiv.prodComm (ZMod 2) (ZMod 2)) (fun a => (c a).val)
                  _ = N := hcs
              refine (cond_type_class_card_le hN1 x' (fun a => (c (a.2, a.1)).val) hcs_sw).trans ?_
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have hlt := hν3 (hdist_lt _ hcd).2.2
              rw [Real.dist_eq] at hlt
              have hent_sw : ent2 (fun a : Sym => ((c (a.2, a.1)).val : ℝ) / (N : ℝ)) =
                  ent2 (fun a : Sym => ((c a).val : ℝ) / (N : ℝ)) :=
                Equiv.sum_comp (Equiv.prodComm (ZMod 2) (ZMod 2))
                  (fun a => negPLogP (((c a).val : ℝ) / (N : ℝ)))
              have hm : (fun x : ZMod 2 => (((c (x, 0)).val + (c (x, 1)).val : ℕ) : ℝ) / (N : ℝ)) =
                  margX (fun a : Sym => ((c a).val : ℝ) / (N : ℝ)) := by
                funext x; simp only [margX]; push_cast; ring
              rw [hent_sw, hm]
              have hent : ent2 (fun a : Sym => ((c a).val : ℝ) / (N : ℝ)) -
                  ent2 (margX (fun a : Sym => ((c a).val : ℝ) / (N : ℝ))) ≤
                  (HXZ - ent2 (margX P)) + u / 2 := by
                linarith [(abs_lt.mp hlt).2]
              exact mul_le_mul_of_nonneg_left hent (Nat.cast_nonneg N)
      _ = (goodTypes.card : ℝ) * (2 : ℝ) ^ ((N : ℝ) * ((HXZ - ent2 (margX P)) + u / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N + 1 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ ((N : ℝ) * ((HXZ - ent2 (margX P)) + u / 2)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hle : goodTypes.card ≤ (N + 1) ^ 4 :=
              (Finset.card_le_univ _).trans_eq (by
                rw [Fintype.card_fun, Fintype.card_fin, show Fintype.card Sym = 4 by decide])
            exact_mod_cast hle
      _ ≤ (2 : ℝ) ^ ((N : ℝ) * (u / 2)) * (2 : ℝ) ^ ((N : ℝ) * ((HXZ - ent2 (margX P)) + u / 2)) :=
            mul_le_mul_of_nonneg_right (hN0_poly N hNp) (by positivity)
      _ = (2 : ℝ) ^ ((N : ℝ) * ((HXZ - ent2 (margX P)) + u)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring

end InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.PauliTypicality

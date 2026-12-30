import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.Defs
import Mathlib.Topology.Order.Compact
import Lean.Util.CollectAxioms

/-! The service-rate comparison from supermodularity of the logarithmic avoidance moments. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

private theorem supermodular_sum_erase {m : ℕ} (g : Finset (Fin m) → ℝ)
    (hg : ∀ A B, g A + g B ≤ g (A ∪ B) + g (A ∩ B)) :
    (∑ j : Fin m, g (univ.erase j)) ≤ ((m : ℝ) - 1) * g univ + g ∅ := by
  have h (s : Finset (Fin m)) :
      (∑ j ∈ s, g (univ.erase j)) ≤ ((s.card : ℝ) - 1) * g univ + g (univ \ s) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hu : (univ \ s) ∪ univ.erase i = (univ : Finset (Fin m)) := by
        ext j
        simp only [mem_union, mem_sdiff, mem_erase, mem_univ, true_and, and_true, iff_true]
        by_cases hj : j = i
        · subst j
          exact Or.inl hi
        · exact Or.inr hj
      have hi' : (univ \ s) ∩ univ.erase i = univ \ insert i s := by
        ext j
        simp only [mem_inter, mem_sdiff, mem_erase, mem_insert, mem_univ, true_and, and_true,
          not_or]
        tauto
      have hs := hg (univ \ s) (univ.erase i)
      rw [hu, hi'] at hs
      rw [sum_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      nlinarith only [hs, ih]
  simpa using h univ

/-- The leave-one-out product inequality in the tilted-FKG theorem. -/
theorem thm6_log_moments_product {m : ℕ} (hm : 1 ≤ m) (M : Finset (Fin m) → ℝ)
    {a0 : ℝ} {a : Fin m → ℝ} (ha0 : 0 < a0) (ha : ∀ j, 0 ≤ a j)
    (hzero : M ∅ = 1) (hfull : M univ = a0) (herase : ∀ j, M (univ.erase j) = a0 + a j)
    (hsup : ∀ A B, Real.log (M A) + Real.log (M B) ≤
      Real.log (M (A ∪ B)) + Real.log (M (A ∩ B))) :
    (∏ j : Fin m, (a0 + a j)) ≤ a0 ^ (m - 1) := by
  have hpos (i : Fin m) : 0 < a0 + a i := add_pos_of_pos_of_nonneg ha0 (ha i)
  have h := supermodular_sum_erase (fun S => Real.log (M S)) hsup
  simp only [hzero, hfull, herase, Real.log_one, add_zero] at h
  apply (Real.log_le_log_iff (Finset.prod_pos (fun i _ => hpos i)) (pow_pos ha0 _)).mp
  rw [Real.log_prod (fun i _ => (hpos i).ne'), Real.log_pow, Nat.cast_sub hm, Nat.cast_one]
  exact h

private theorem aloha_test_mul_power {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℝ) {t : ℝ}
    (ht : 0 < t) :
    (t * ∏ j, (1 + a j / t)) * t ^ (m - 1) = ∏ j : Fin m, (t + a j) := by
  have hfactor (j : Fin m) : 1 + a j / t = (t + a j) / t := by
    rw [add_div, div_self ht.ne']
  have hpow : t ^ m = t ^ (m - 1) * t := by
    calc
      t ^ m = t ^ ((m - 1) + 1) := congrArg (fun n : ℕ => t ^ n) (by omega)
      _ = _ := pow_succ _ _
  simp_rw [hfactor]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hpow]
  field_simp [ht.ne']

/-- The largest positive root of the exact test function. No derivative
or assumptions about how many of the rates are positive are needed here. -/
theorem thm6_greatest_root_from_product {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℝ)
    (ha : ∀ j, 0 ≤ a j) {a0 : ℝ} (ha0 : 0 < a0) (ha01 : a0 ≤ 1)
    (hprod : (∏ j : Fin m, (a0 + a j)) ≤ a0 ^ (m - 1)) :
    ∃ P : ℝ, a0 ≤ P ∧ P ≤ 1 ∧
      IsGreatest {t : ℝ | 0 < t ∧ t * ∏ j, (1 + a j / t) = 1} P := by
  let H : ℝ → ℝ := fun t => ∏ j : Fin m, (t + a j)
  have hH : Continuous H := by
    dsimp only [H]
    fun_prop
  have hpow : Continuous (fun t : ℝ => t ^ (m - 1)) := continuous_id.pow _
  have hdiff : Continuous (fun t : ℝ => H t - t ^ (m - 1)) := hH.sub hpow
  have hleft : H a0 - a0 ^ (m - 1) ≤ 0 := sub_nonpos.mpr hprod
  have hright : 0 ≤ H 1 - 1 ^ (m - 1) := by
    rw [one_pow]
    exact sub_nonneg.mpr (Finset.one_le_prod₀ (fun j _ => le_add_of_nonneg_right (ha j)))
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc ha01 hdiff.continuousOn ⟨hleft, hright⟩
  have hclosed : IsClosed {t : ℝ | H t = t ^ (m - 1)} := isClosed_eq hH hpow
  have hcompact : IsCompact (Set.Icc a0 1 ∩ {t : ℝ | H t = t ^ (m - 1)}) :=
    isCompact_Icc.inter_right hclosed
  have hne : (Set.Icc a0 1 ∩ {t : ℝ | H t = t ^ (m - 1)}).Nonempty :=
    ⟨t, ht, sub_eq_zero.mp hzero⟩
  obtain ⟨P, hP⟩ := hcompact.exists_isGreatest hne
  have hPpos : 0 < P := ha0.trans_le hP.1.1.1
  have hroot (x : ℝ) (hx : 0 < x) :
      x * (∏ j, (1 + a j / x)) = 1 ↔ H x = x ^ (m - 1) := by
    have he := aloha_test_mul_power hm a hx
    constructor
    · intro hr
      rw [hr, one_mul] at he
      exact he.symm
    · intro hr
      apply mul_right_cancel₀ (pow_pos hx (m - 1)).ne'
      simpa only [one_mul] using he.trans hr
  refine ⟨P, hP.1.1.1, hP.1.1.2, ⟨hPpos, (hroot P hPpos).mpr hP.1.2⟩, ?_⟩
  intro x hx
  rcases hx with ⟨hxpos, hxeq⟩
  by_cases hxa0 : a0 ≤ x
  · have hprod1 : 1 ≤ ∏ j : Fin m, (1 + a j / x) :=
      Finset.one_le_prod₀ (fun j _ => le_add_of_nonneg_right (div_nonneg (ha j) hxpos.le))
    have hx1 : x ≤ 1 := by
      simpa only [mul_one, hxeq] using mul_le_mul_of_nonneg_left hprod1 hxpos.le
    exact hP.2 ⟨⟨hxa0, hx1⟩, (hroot x hxpos).mp hxeq⟩
  · exact (le_of_not_ge hxa0).trans hP.1.1.1

private theorem aloha_root_throughputs {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℝ)
    (ha : ∀ j, 0 ≤ a j) {P : ℝ} (hP : 0 < P)
    (hroot : P * (∏ j, (1 + a j / P)) = 1) :
    let q : Fin m → ℝ := fun j => a j / (P + a j)
    (∏ j, (1 - q j)) = P ∧ (∀ j, alohaThroughput q j = a j) := by
  dsimp only
  have hden (j : Fin m) : 0 < P + a j := add_pos_of_pos_of_nonneg hP (ha j)
  have hq (j : Fin m) : 1 - a j / (P + a j) = P / (P + a j) := by
    field_simp [(hden j).ne']
    ring
  have hpoly := aloha_test_mul_power hm a hP
  rw [hroot, one_mul] at hpoly
  have hpow : P ^ m = P * P ^ (m - 1) := by
    calc
      P ^ m = P ^ ((m - 1) + 1) := congrArg (fun n : ℕ => P ^ n) (by omega)
      _ = _ := pow_succ' _ _
  have hprod : (∏ j : Fin m, (1 - a j / (P + a j))) = P := by
    simp_rw [hq]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hpoly, hpow]
    exact mul_div_cancel_right₀ _ (pow_pos hP _).ne'
  refine ⟨hprod, fun j => ?_⟩
  have hsplit := Finset.mul_prod_erase univ (fun i => 1 - a i / (P + a i)) (mem_univ j)
  rw [hprod, hq j] at hsplit
  have herase : (∏ i ∈ univ.erase j, (1 - a i / (P + a i))) = P + a j := by
    apply mul_left_cancel₀ (div_ne_zero hP.ne' (hden j).ne')
    exact hsplit.trans (div_mul_cancel₀ _ (hden j).ne').symm
  unfold alohaThroughput
  rw [herase]
  exact div_mul_cancel₀ _ (hden j).ne'

/-- Part 3's exact scalar test, fitted transmission probabilities, and
service-rate comparison. The hypotheses on moments are those supplied by
stationary balance and log-supermodularity, and `p₁P` is the larger-root
independent service value. -/
theorem thm6_tiltedFKG_service {m : ℕ} (hm : 1 ≤ m) (M : Finset (Fin m) → ℝ)
    {a0 p₁ : ℝ} {a p : Fin m → ℝ} (ha0 : 0 < a0) (ha01 : a0 ≤ 1) (hp₁ : 0 ≤ p₁)
    (ha : ∀ j, 0 ≤ a j) (hap : ∀ j, a j ≤ p j * (a0 + a j))
    (hzero : M ∅ = 1) (hfull : M univ = a0) (herase : ∀ j, M (univ.erase j) = a0 + a j)
    (hsup : ∀ A B, Real.log (M A) + Real.log (M B) ≤
      Real.log (M (A ∪ B)) + Real.log (M (A ∩ B))) :
    a0 * (∏ j, (1 + a j / a0)) ≤ 1 ∧
      ∃ P : ℝ, a0 ≤ P ∧ P ≤ 1 ∧
        IsGreatest {t : ℝ | 0 < t ∧ t * ∏ j, (1 + a j / t) = 1} P ∧
        p₁ * a0 ≤ p₁ * P ∧
        let q : Fin m → ℝ := fun j => a j / (P + a j)
        (∀ j, 0 ≤ q j ∧ q j ≤ p j ∧ q j < 1) ∧
        (∏ j, (1 - q j)) = P ∧ (∀ j, alohaThroughput q j = a j) ∧
        a ∈ regionM m := by
  have hprod := thm6_log_moments_product hm M ha0 ha hzero hfull herase hsup
  have htest : a0 * (∏ j, (1 + a j / a0)) ≤ 1 := by
    apply (mul_le_mul_iff_right₀ (pow_pos ha0 (m - 1))).mp
    rw [mul_comm (a0 ^ (m - 1)), aloha_test_mul_power hm a ha0, mul_one]
    exact hprod
  obtain ⟨P, hlow, hhigh, hmax⟩ := thm6_greatest_root_from_product hm a ha ha0 ha01 hprod
  obtain ⟨hprodP, hthroughput⟩ := aloha_root_throughputs hm a ha hmax.1.1 hmax.1.2
  have hbound (j : Fin m) : 0 ≤ a j / (P + a j) ∧ a j / (P + a j) ≤ p j ∧
      a j / (P + a j) < 1 := by
    have hab : 0 < a0 + a j := add_pos_of_pos_of_nonneg ha0 (ha j)
    have hPb : 0 < P + a j := add_pos_of_pos_of_nonneg hmax.1.1 (ha j)
    refine ⟨div_nonneg (ha j) hPb.le, ?_, (div_lt_one hPb).mpr ?_⟩
    · have hden : a0 + a j ≤ P + a j := by linarith only [hlow]
      exact (div_le_div_of_nonneg_left (ha j) hab hden).trans
        ((div_le_iff₀ hab).mpr (hap j))
    · exact lt_add_of_pos_left _ hmax.1.1
  refine ⟨htest, P, hlow, hhigh, hmax, mul_le_mul_of_nonneg_left hlow hp₁,
    hbound, hprodP, hthroughput, ?_⟩
  exact ⟨ha, fun j => a j / (P + a j), fun j => ⟨(hbound j).1, (hbound j).2.2.le⟩,
    fun j => (hthroughput j).ge⟩

/-- The finite law of the busy indicators provides the moment identities
and the per-user rate bounds used in the service comparison. -/
theorem thm6_avoidance_moments {m : ℕ} (p : Fin m → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (μ : (Fin m → Bool) → ℝ) (hμ : ∀ b, 0 ≤ μ b) (hmass : ∑ b, μ b = 1) :
    let Y : Fin m → (Fin m → Bool) → ℝ := fun j b => if b j then 1 - p j else 1
    let M : Finset (Fin m) → ℝ := fun s => ∑ b, μ b * ∏ j ∈ s, Y j b
    let a0 := M univ
    let a : Fin m → ℝ := fun j => ∑ b, μ b * ((1 - Y j b) * ∏ k ∈ univ.erase j, Y k b)
    a0 ≤ 1 ∧ M ∅ = 1 ∧ (∀ j, M (univ.erase j) = a0 + a j) ∧
      (∀ j, 0 ≤ a j) ∧ (∀ j, a j ≤ p j * (a0 + a j)) := by
  dsimp only
  let Y : Fin m → (Fin m → Bool) → ℝ := fun j b => if b j then 1 - p j else 1
  change (∑ b, μ b * ∏ j, Y j b) ≤ 1 ∧ (∑ b, μ b * ∏ j ∈ ∅, Y j b) = 1 ∧ _
  have hY (j : Fin m) (b : Fin m → Bool) : 0 ≤ Y j b ∧ Y j b ≤ 1 := by
    cases hb : b j <;> simp [Y, hb, (hp j).1, (hp j).2]
  have hcomplement (j : Fin m) (b : Fin m → Bool) : 1 - Y j b ≤ p j := by
    cases hb : b j <;> simp [Y, hb, (hp j).1]
  have hYprod (s : Finset (Fin m)) (b : Fin m → Bool) : 0 ≤ ∏ j ∈ s, Y j b :=
    Finset.prod_nonneg fun j _ => (hY j b).1
  have he (j : Fin m) : (∑ b, μ b * ∏ k ∈ univ.erase j, Y k b) =
      (∑ b, μ b * ∏ k, Y k b) + (∑ b, μ b * ((1 - Y j b) * ∏ k ∈ univ.erase j, Y k b)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.mul_prod_erase univ (fun k => Y k b) (mem_univ j)]
    ring
  refine ⟨?_, by simpa using hmass, he, ?_, ?_⟩
  · rw [← hmass]
    exact Finset.sum_le_sum fun b _ =>
      mul_le_of_le_one_right (hμ b) (Finset.prod_le_one₀ (fun j _ => (hY j b).1)
        (fun j _ => (hY j b).2))
  · intro j
    exact Finset.sum_nonneg fun b _ =>
      mul_nonneg (hμ b) (mul_nonneg (sub_nonneg.mpr (hY j b).2) (hYprod _ b))
  · intro j
    rw [← he j, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    calc
      _ ≤ μ b * (p j * ∏ k ∈ univ.erase j, Y k b) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcomplement j b) (hYprod _ b)) (hμ b)
      _ = _ := by ring

private theorem product_erase_as_ite {m : ℕ} (i : Fin m) (f : Fin m → ℝ) :
    (∏ j ∈ univ.erase i, f j) = ∏ j, if j ≠ i then f j else 1 := by
  rw [show univ.erase i = univ.filter (fun j => j ≠ i) by ext j; simp, Finset.prod_filter]

private theorem alohaThroughput_cons_zero {m : ℕ} (p₁ : ℝ) (q : Fin m → ℝ) :
    alohaThroughput (Fin.cons p₁ q) 0 = p₁ * ∏ j, (1 - q j) := by
  unfold alohaThroughput
  rw [product_erase_as_ite, Fin.prod_univ_succ]
  simp

private theorem alohaThroughput_cons_succ {m : ℕ} (p₁ : ℝ) (q : Fin m → ℝ) (j : Fin m) :
    alohaThroughput (Fin.cons p₁ q) j.succ = (1 - p₁) * alohaThroughput q j := by
  unfold alohaThroughput
  rw [product_erase_as_ite, Fin.prod_univ_succ, product_erase_as_ite]
  simp [Fin.succ_inj, (Fin.succ_ne_zero j).symm, mul_left_comm]

/-- The probability witness for the larger-root service comparison puts the
full rate vector in both stated outer regions. -/
theorem thm6_tiltedFKG_region_witness {m : ℕ} {p₁ a0 P : ℝ} {a p q : Fin m → ℝ}
    (hp₁ : 0 ≤ p₁ ∧ p₁ ≤ 1) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (ha0 : 0 ≤ a0) (haP : a0 ≤ P)
    (ha : ∀ j, 0 ≤ a j) (hq : ∀ j, 0 ≤ q j ∧ q j ≤ p j)
    (hprod : (∏ j, (1 - q j)) = P) (hthroughput : ∀ j, alohaThroughput q j = a j) :
    let rates := Fin.cons (p₁ * a0) (fun j => (1 - p₁) * a j)
    rates ∈ hatLambda (Fin.cons p₁ p) ∧ rates ∈ regionM (m + 1) := by
  dsimp only
  have hmem : Fin.cons (p₁ * a0) (fun j => (1 - p₁) * a j) ∈ hatLambda (Fin.cons p₁ p) := by
    refine ⟨?_, Fin.cons p₁ q, ?_, ?_⟩
    · intro i
      exact Fin.cases (by simpa using mul_nonneg hp₁.1 ha0)
        (fun j => by simpa using mul_nonneg (sub_nonneg.mpr hp₁.2) (ha j)) i
    · intro i
      exact Fin.cases (by simpa using And.intro hp₁.1 (le_refl p₁))
        (fun j => by simpa using hq j) i
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [alohaThroughput_cons_zero, hprod, Fin.cons_zero]
        exact mul_le_mul_of_nonneg_left haP hp₁.1
      · rw [alohaThroughput_cons_succ, hthroughput j, Fin.cons_succ]
  exact ⟨hmem, hatLambda_subset_regionM (fun i => Fin.cases (by simpa using hp₁)
    (fun j => by simpa using hp j) i) hmem⟩

open Lean Elab Command in
run_cmd do
  for n in [``thm6_log_moments_product, ``thm6_greatest_root_from_product, ``thm6_tiltedFKG_service,
      ``thm6_avoidance_moments, ``thm6_tiltedFKG_region_witness] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

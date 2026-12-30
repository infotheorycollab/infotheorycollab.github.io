import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Decoder
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

/- Adapted from Ldc3QueryBlocklengthBoundsSupport/Degree2Cover. -/
/-- Double factorial `(2p - 1)!!` defined recursively (`0 ↦ 1`, `p + 1 ↦ (2p + 1) * (2p - 1)!!`). -/
def oddDoubleFact : ℕ → ℕ
  | 0 => 1
  | p + 1 => (2 * p + 1) * oddDoubleFact p

lemma oddDoubleFact_mul_two_pow_mul_fact (p : ℕ) :
    oddDoubleFact p * 2 ^ p * p.factorial = (2 * p).factorial := by
  induction p with
  | zero => simp [oddDoubleFact]
  | succ p ih =>
    simp only [oddDoubleFact, Nat.factorial_succ, pow_succ]
    have h2 : 2 * (p + 1) = (2 * p + 1) + 1 := by omega
    rw [h2, Nat.factorial_succ, Nat.factorial_succ]
    calc (2 * p + 1) * oddDoubleFact p * (2 ^ p * 2) * ((p + 1) * p.factorial)
        = (2 * p + 1 + 1) * ((2 * p + 1) * (oddDoubleFact p * 2 ^ p * p.factorial)) := by ring
      _ = (2 * p + 1 + 1) * ((2 * p + 1) * (2 * p).factorial) := by rw [ih]

/-- Stirling upper bound on `(2p - 1)!!` via `Stirling.log_stirlingSeq'_antitone`:
    for all `p ≥ 1`, `((2p - 1)!! : ℝ) ≤ √2 * (2p / e)^p`. -/
lemma oddDoubleFact_le_stirling {p : ℕ} (hp : 1 ≤ p) :
    (oddDoubleFact p : ℝ) ≤ Real.sqrt 2 * (2 * (p : ℝ) / Real.exp 1) ^ p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hseq_p_pos : 0 < Stirling.stirlingSeq p := by
    unfold Stirling.stirlingSeq; positivity
  have hseq_2p_pos : 0 < Stirling.stirlingSeq (2 * p) := by
    unfold Stirling.stirlingSeq; positivity
  have hanti : Stirling.stirlingSeq (2 * p) ≤ Stirling.stirlingSeq p := by
    have hlog := Stirling.log_stirlingSeq'_antitone (a := p - 1) (b := 2 * p - 1) (by omega)
    simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hp,
      Nat.sub_add_cancel (show 1 ≤ 2 * p by omega)] at hlog
    exact (Real.log_le_log_iff hseq_2p_pos hseq_p_pos).mp hlog
  have hratio : Stirling.stirlingSeq (2 * p) / Stirling.stirlingSeq p ≤ 1 :=
    (div_le_one hseq_p_pos).mpr hanti
  have hfact_eq : ((2 * p).factorial : ℝ) = (oddDoubleFact p : ℝ) * (2 : ℝ) ^ p * (p.factorial : ℝ) := by
    exact_mod_cast (oddDoubleFact_mul_two_pow_mul_fact p).symm
  have heq : (oddDoubleFact p : ℝ) =
      (Stirling.stirlingSeq (2 * p) / Stirling.stirlingSeq p) * Real.sqrt 2 *
      (2 * (p : ℝ) / Real.exp 1) ^ p := by
    unfold Stirling.stirlingSeq
    rw [hfact_eq]
    have h2p_cast : ((2 * p : ℕ) : ℝ) = 2 * (p : ℝ) := by push_cast; ring
    rw [h2p_cast]
    have hsqrt_2p : Real.sqrt (2 * (2 * (p : ℝ))) = Real.sqrt 2 * Real.sqrt (2 * (p : ℝ)) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hpow_2p : (2 * (p : ℝ) / Real.exp 1) ^ (2 * p) =
        (2 * (p : ℝ) / Real.exp 1) ^ p * (2 * (p : ℝ) / Real.exp 1) ^ p := by
      rw [mul_comm 2 p, pow_mul, sq]
    have hpow_p : (2 * (p : ℝ) / Real.exp 1) ^ p = (2 : ℝ) ^ p * ((p : ℝ) / Real.exp 1) ^ p := by
      rw [mul_div_assoc, mul_pow]
    rw [hsqrt_2p, hpow_2p, hpow_p]
    have hfp : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    have hsq2p : Real.sqrt (2 * (p : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hpe : ((p : ℝ) / Real.exp 1) ^ p ≠ 0 := by positivity
    have h2p_ne : (2 : ℝ) ^ p ≠ 0 := by positivity
    field_simp [hfp, hsq2p, hsq2, hpe, h2p_ne]
  rw [heq]
  have hnn : 0 ≤ Real.sqrt 2 * (2 * (p : ℝ) / Real.exp 1) ^ p := by positivity
  nlinarith

/-- Convexity bound `e^x ≤ √2 * (1 + x)` for all `x ∈ [0, 1]`. -/
lemma exp_le_sqrt_two_mul_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ Real.sqrt 2 * (1 + x) := by
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) Real.exp :=
    convexOn_exp.subset (Set.subset_univ _) (convex_Icc 0 1)
  have hsec := hconv.2 (⟨le_refl 0, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    (⟨by norm_num, le_refl 1⟩ : (1 : ℝ) ∈ Set.Icc 0 1) (by linarith : 0 ≤ 1 - x) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hsec
  -- Need 1 - x + x * e ≤ √2 * (1 + x), which is convex combination of 1 ≤ √2 and e ≤ 2√2
  have he_le : Real.exp 1 ≤ 2 * Real.sqrt 2 := by
    have he := Real.exp_one_lt_d9
    have hsq2 : (1.414 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have h1_le : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  nlinarith

/-- Number of `2p`-tuples in `Fin K` where every element appears an even number of times
    is at most `(2p - 1)!! * K^p`. -/
lemma card_even_mult_tuples_le (K : ℕ) (p : ℕ) :
    (Finset.univ.filter fun f : Fin (2 * p) → Fin K =>
      ∀ a : Fin K, (Finset.univ.filter fun j : Fin (2 * p) => f j = a).card % 2 = 0).card ≤
    oddDoubleFact p * K ^ p := by
  induction p with
  | zero =>
    simp [oddDoubleFact]
  | succ p ih =>
    -- Every even-multiplicity tuple f : Fin (2p + 2) → Fin K has some r ∈ {1, ..., 2p+1} with f r = f 0!
    let Good := Finset.univ.filter fun f : Fin (2 * (p + 1)) → Fin K =>
      ∀ a : Fin K, (Finset.univ.filter fun j : Fin (2 * (p + 1)) => f j = a).card % 2 = 0
    -- Union over (a : Fin K) and (r : Fin (2p + 1)) of {f ∈ Good | f 0 = a ∧ f r.succ = a}
    have hcover : Good ⊆ (Finset.univ : Finset (Fin K × Fin (2 * p + 1))).biUnion fun ar =>
        Good.filter fun f => f 0 = ar.1 ∧ f ar.2.succ = ar.1 := by
      intro f hf
      have hf_ev : ∀ a : Fin K, (Finset.univ.filter fun j => f j = a).card % 2 = 0 :=
        (Finset.mem_filter.mp hf).2
      have hcard_ge2 : 2 ≤ (Finset.univ.filter fun j => f j = f 0).card := by
        have hpos : 0 < (Finset.univ.filter fun j => f j = f 0).card :=
          Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have hev := hf_ev (f 0)
        omega
      have hne_other : ((Finset.univ.filter fun j => f j = f 0).erase 0).Nonempty := by
        rw [← Finset.card_pos]
        have h0mem : (0 : Fin (2 * (p + 1))) ∈ Finset.univ.filter (fun j => f j = f 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        rw [Finset.card_erase_of_mem h0mem]
        omega
      rcases hne_other with ⟨j, hj⟩
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      have hfj : f j = f 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
      have hj_pos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
      let r : Fin (2 * p + 1) := ⟨j.val - 1, by omega⟩
      have hr_succ : r.succ = j := by ext; simp [r]; omega
      exact Finset.mem_biUnion.mpr ⟨(f 0, r), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨hf, rfl, hr_succ ▸ hfj⟩⟩
    have hslice : ∀ ar : Fin K × Fin (2 * p + 1),
        (Good.filter fun f => f 0 = ar.1 ∧ f ar.2.succ = ar.1).card ≤
        (Finset.univ.filter fun g : Fin (2 * p) → Fin K =>
          ∀ a : Fin K, (Finset.univ.filter fun j : Fin (2 * p) => g j = a).card % 2 = 0).card := by
      rintro ⟨a0, r⟩
      -- Map f to g : Fin (2p) → Fin K by deleting positions 0 and r.succ
      let skip (j : Fin (2 * p)) : Fin (2 * (p + 1)) := (r.succAbove j).succ
      have hskip_inj : Function.Injective skip := fun j1 j2 h => r.succAbove_right_injective (Fin.succ_injective _ h)
      have hskip_ne0 : ∀ j, skip j ≠ 0 := fun j => Fin.succ_ne_zero _
      have hskip_ner : ∀ j, skip j ≠ r.succ := fun j h => r.succAbove_ne j (Fin.succ_injective _ h)
      apply Finset.card_le_card_of_injOn (fun f j => f (skip j))
      · intro f hf
        have hfG := (Finset.mem_filter.mp hf).1
        have hf0 := (Finset.mem_filter.mp hf).2.1
        have hfr := (Finset.mem_filter.mp hf).2.2
        have hf_ev := (Finset.mem_filter.mp hfG).2
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        intro a
        -- Count of {j : Fin (2p) | f (skip j) = a} = count in Fin (2p+2) minus (2 if a = a0 else 0)
        have himg : (Finset.univ.filter fun j : Fin (2 * p) => f (skip j) = a).card =
            ((Finset.univ.filter fun j : Fin (2 * (p + 1)) => f j = a) \ ({0, r.succ} : Finset _)).card := by
          rw [← Finset.card_image_of_injective _ hskip_inj]
          congr 1; ext idx
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
          constructor
          · rintro ⟨j, hfj, rfl⟩; exact ⟨hfj, hskip_ne0 j, hskip_ner j⟩
          · rintro ⟨hfidx, hne0, hner⟩
            obtain ⟨idx', rfl⟩ := Fin.exists_succ_eq.mpr hne0
            have hne_r : idx' ≠ r := fun h => hner (congrArg Fin.succ h)
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne_r
            exact ⟨j, hfidx, rfl⟩
        rw [himg]
        by_cases ha : a = a0
        · subst ha
          have hsub : ({0, r.succ} : Finset _) ⊆ Finset.univ.filter (fun j : Fin (2 * (p + 1)) => f j = a) := by
            intro idx hidx; simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
            rcases hidx with rfl | rfl <;> simp [hf0, hfr]
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair (Fin.succ_ne_zero r).symm]
          have := hf_ev a; omega
        · have hdisj : Disjoint (Finset.univ.filter fun j : Fin (2 * (p + 1)) => f j = a) ({0, r.succ} : Finset _) := by
            rw [Finset.disjoint_right]; intro idx hidx hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            rcases hidx with rfl | rfl <;> exact ha (hmem.symm.trans (by first | exact hf0 | exact hfr))
          rw [Finset.sdiff_eq_self_of_disjoint hdisj]; exact hf_ev a
      · intro f1 hf1 f2 hf2 hfg
        have hf1' := (Finset.mem_filter.mp hf1).2
        have hf2' := (Finset.mem_filter.mp hf2).2
        funext idx
        by_cases h0 : idx = 0
        · rw [h0, hf1'.1, hf2'.1]
        · obtain ⟨idx', rfl⟩ := Fin.exists_succ_eq.mpr h0
          by_cases hr : idx' = r
          · rw [hr, hf1'.2, hf2'.2]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr
            exact congrFun hfg j
    calc Good.card
        ≤ ((Finset.univ : Finset (Fin K × Fin (2 * p + 1))).biUnion fun ar =>
            Good.filter fun f => f 0 = ar.1 ∧ f ar.2.succ = ar.1).card := Finset.card_le_card hcover
      _ ≤ ∑ ar : Fin K × Fin (2 * p + 1), (Good.filter fun f => f 0 = ar.1 ∧ f ar.2.succ = ar.1).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _ar : Fin K × Fin (2 * p + 1), (oddDoubleFact p * K ^ p) :=
          Finset.sum_le_sum fun ar _ => (hslice ar).trans ih
      _ = oddDoubleFact (p + 1) * K ^ (p + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
              smul_eq_mul, oddDoubleFact, pow_succ]
          ring


open Lean in
run_cmd do
  for nm in #[``oddDoubleFact_mul_two_pow_mul_fact, ``oddDoubleFact_le_stirling, ``exp_le_sqrt_two_mul_one_add, ``card_even_mult_tuples_le] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end

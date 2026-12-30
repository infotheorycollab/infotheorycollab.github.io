import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.MacCertificateEnumeration
import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.LowerSemicomp
import Mathlib.Data.Finset.Fold

/-! Correctness of the finite-certificate algorithm for rational MAC capacities. -/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.MacDeterministicMaximalErrorCapacity

namespace InfoTheory.PaperProofs.MacMaxErrorSwitching

open FiniteErrorTables

private theorem codeErrorTest_iff {k₁ k₂ kY : ℕ}
    (table : WeightTable) (v : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (hTable : ∀ (x₁ : Fin k₁) (x₂ : Fin k₂) (y : Fin kY), weight table x₁ x₂ y = v x₁ x₂ y)
    (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (w : MacCodeWitness) :
    let t := w.1.1 + 1
    let M₁ := w.1.2.1 + 1
    let M₂ := w.1.2.2 + 1
    let f₁ := encoder (t := t) (M := M₁) hk₁ w.2.1
    let f₂ := encoder (t := t) (M := M₂) hk₂ w.2.2.1
    let dec := decoder (t := t) (kY := kY) (Nat.succ_pos w.1.2.1) (Nat.succ_pos w.1.2.2) w.2.2.2.1
    codeErrorTest table (k₁, k₂, kY) w = true ↔
      ∀ m₁ m₂, macMsgPairError (macOfWeights v hv) t M₁ M₂ f₁ f₂ dec m₁ m₂ ≤
        ratPairVal w.2.2.2.2.1 := by
  let t := w.1.1 + 1
  let M₁ := w.1.2.1 + 1
  let M₂ := w.1.2.2 + 1
  let f₁ := w.2.1
  let f₂ := w.2.2.1
  let dec := w.2.2.2.1
  let e := w.2.2.2.2.1
  have hlocal (m₁ : Fin M₁) (m₂ : Fin M₂) :
      numerator table f₁ f₂ dec k₁ k₂ kY t M₁ M₂ m₁ m₂ * (e.2 + 1) ≤
        e.1 * denominator table f₁ f₂ k₁ k₂ kY t m₁ m₂ ↔
      macMsgPairError (macOfWeights v hv) t M₁ M₂ (encoder hk₁ f₁) (encoder hk₂ f₂)
        (decoder (Nat.succ_pos w.1.2.1) (Nat.succ_pos w.1.2.2) dec) m₁ m₂ ≤ ratPairVal e := by
    rw [error_eq_fraction _ v hTable hv, ratPairVal, div_le_div_iff₀
      (Nat.cast_pos.mpr (denominator_pos _ v hTable hv hk₁ hk₂ f₁ f₂ m₁ m₂))
      (Nat.cast_pos.mpr (Nat.succ_pos e.2))]
    constructor <;> intro h <;> exact_mod_cast h
  simp only [codeErrorTest, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h a b => (hlocal a b).1 (h a a.isLt b b.isLt),
    fun h a ha b hb => (hlocal ⟨a, ha⟩ ⟨b, hb⟩).2 (h ⟨a, ha⟩ ⟨b, hb⟩)⟩

private theorem flipFraction_spec (e ξ : ℕ × ℕ) :
    let p := flipFraction e ξ
    0 < p.1 ∧ 0 < p.2 ∧
      (p.1 : ℝ) / p.2 = 2 * (ratPairVal e + ratPairVal (ξ.1 + 1, ξ.2)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [flipFraction]; positivity
  · simp only [flipFraction]; positivity
  · simp only [flipFraction, ratPairVal, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    have he : ((e.2 : ℝ) + 1) ≠ 0 := by positivity
    have hξ : ((ξ.2 : ℝ) + 1) ≠ 0 := by positivity
    field_simp [he, hξ] <;> ring

private theorem flipFraction_lt_half (e ξ : ℕ × ℕ) :
    2 * (flipFraction e ξ).1 < (flipFraction e ξ).2 ↔
      2 * (ratPairVal e + ratPairVal (ξ.1 + 1, ξ.2)) < 1 / 2 := by
  obtain ⟨_, hden, heq⟩ := flipFraction_spec e ξ
  rw [← heq, div_lt_iff₀ (Nat.cast_pos.mpr hden)]
  constructor
  · intro h
    have h' : (2 : ℝ) * (flipFraction e ξ).1 < (flipFraction e ξ).2 := by exact_mod_cast h
    linarith
  · intro h
    have h' : (2 : ℝ) * (flipFraction e ξ).1 < (flipFraction e ξ).2 := by linarith
    exact_mod_cast h'

private theorem rayRateTest_spec (e ξ r ρ : ℕ × ℕ) {t M : ℕ} (ht : 0 < t)
    (hflip : 2 * (flipFraction e ξ).1 < (flipFraction e ξ).2) :
    rayRateTest (flipFraction e ξ) r ρ t M = true ↔
      ratPairVal ρ = 0 ∨ ratPairVal r * ratPairVal ρ <
        outerRateBound M (ratPairVal e) (ratPairVal (ξ.1 + 1, ξ.2)) / (t : ℝ) := by
  obtain ⟨ha, hd, heq⟩ := flipFraction_spec e ξ
  have had : (flipFraction e ξ).1 < (flipFraction e ξ).2 := by omega
  have hc : 0 < (r.2 + 1) * (ρ.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hzero : ρ.1 = 0 ↔ ratPairVal ρ = 0 := by
    have hρ : ((ρ.2 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    constructor
    · intro h
      simp [ratPairVal, h]
    · intro h
      have hnum : (ρ.1 : ℝ) = 0 := (div_eq_zero_iff.mp h).resolve_right hρ
      exact_mod_cast hnum
  have hrate :
      ((r.1 * ρ.1 * t : ℕ) : ℝ) / (((r.2 + 1) * (ρ.2 + 1) : ℕ) : ℝ) =
        ratPairVal r * ratPairVal ρ * (t : ℝ) := by
    simp only [ratPairVal, Nat.cast_mul]
    have hr : ((r.2 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hρ : ((ρ.2 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hr, hρ] <;> ring
  have hComparison :
      outerRateCheck M (flipFraction e ξ).1 (flipFraction e ξ).2 (r.1 * ρ.1 * t)
        ((r.2 + 1) * (ρ.2 + 1)) = true ↔
      ((r.1 * ρ.1 * t : ℕ) : ℝ) / (((r.2 + 1) * (ρ.2 + 1) : ℕ) : ℝ) <
        outerRateBound M (ratPairVal e) (ratPairVal (ξ.1 + 1, ξ.2)) := by
    rw [outerRateBound, ← heq]
    exact outerRateCheck_spec ha had hc
  simp only [rayRateTest, Bool.or_eq_true, decide_eq_true_eq]
  rw [hComparison, hzero, hrate, lt_div_iff₀ (Nat.cast_pos.mpr ht)]

private theorem ratPairVal_nonneg (p : ℕ × ℕ) : 0 ≤ ratPairVal p := by
  unfold ratPairVal
  positivity

private theorem ratPairVal_represents (q : ℚ) (hq : 0 ≤ q) :
    ∃ p : ℕ × ℕ, ratPairVal p = (q : ℝ) := by
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  refine ⟨(q.num.toNat, q.den - 1), ?_⟩
  have hden : q.den - 1 + 1 = q.den := Nat.sub_add_cancel q.den_pos
  rw [ratPairVal, hden, Rat.cast_def]
  have hnum : (q.num.toNat : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hn
  rw [hnum]

private theorem outerRateBound_antitone_error (M : ℕ) {e e' ξ : ℝ}
    (he : 0 ≤ e) (horder : e ≤ e') (hξ : 0 ≤ ξ) (hflip : 2 * (e' + ξ) ≤ 1 / 2) :
    outerRateBound M e' ξ ≤ outerRateBound M e ξ := by
  by_cases hM : M ≤ 1
  · simp [outerRateBound, hM]
  simp only [outerRateBound, hM, ite_false]
  have hleft : 2 * (e + ξ) ∈ Set.Icc (0 : ℝ) 2⁻¹ := by
    constructor <;> norm_num <;> linarith
  have hright : 2 * (e' + ξ) ∈ Set.Icc (0 : ℝ) 2⁻¹ := by
    constructor <;> norm_num <;> linarith
  have hm : 2 * (e + ξ) ≤ 2 * (e' + ξ) := by linarith
  have hEnt : binaryEntropy (2 * (e + ξ)) ≤ binaryEntropy (2 * (e' + ξ)) := by
    rw [Known.binaryEntropy_eq_binEntropy hleft.1 (by linarith [hleft.2]),
      Known.binaryEntropy_eq_binEntropy hright.1 (by linarith [hright.2])]
    exact div_le_div_of_nonneg_right
      (Real.binEntropy_strictMonoOn.monotoneOn hleft hright hm) (Real.log_pos one_lt_two).le
  have hlog : 0 ≤ Real.logb 2 ((M - 1 : ℕ) : ℝ) := by
    exact Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ M - 1 by omega))
  exact max_le_max (by linarith [mul_le_mul_of_nonneg_right hm hlog]) le_rfl

private theorem rationalMaxError_nonneg {k₁ k₂ kY : ℕ}
    (v : Fin k₁ → Fin k₂ → Fin kY → ℕ) {t M₁ M₂ : ℕ}
    (f₁ : Fin M₁ → Fin t → Fin k₁) (f₂ : Fin M₂ → Fin t → Fin k₂)
    (dec : (Fin t → Fin kY) → Fin M₁ × Fin M₂) :
    0 ≤ rationalMaxError v t M₁ M₂ f₁ f₂ dec := by
  unfold rationalMaxError
  exact (Finset.le_fold_max (c := (0 : ℚ))).mpr (Or.inl le_rfl)

private theorem ratFlip_lt_half_iff (e ξ : ℚ) :
    2 * (e + ξ) < (1 : ℚ) / 2 ↔ (2 : ℝ) * ((e : ℝ) + (ξ : ℝ)) < 1 / 2 := by
  simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    (Rat.cast_lt (K := ℝ) (p := 2 * (e + ξ)) (q := (1 : ℚ) / 2)).symm

/-- Theorem 3(b): the same partial recursive search halts precisely at strict
lower thresholds for every rational channel and nonzero nonnegative rational ray. -/
theorem macCertificateSearch_correct_on_table {k₁ k₂ kY : ℕ}
    (table : WeightTable) (v : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (hTable : ∀ (x₁ : Fin k₁) (x₂ : Fin k₂) (y : Fin kY), weight table x₁ x₂ y = v x₁ x₂ y)
    (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hkY : 0 < kY) (α β r : ℕ × ℕ)
    (hray : 0 < ratPairVal α + ratPairVal β) :
    (macCertificateSearch ((table, (k₁, k₂, kY), α, β), r)).Dom ↔
      ratPairVal r < macMaxErrorRayCapacity (macOfWeights v hv) (ratPairVal α) (ratPairVal β) := by
  let q : ℚ := (r.1 : ℚ) / ((r.2 + 1 : ℕ) : ℚ)
  have hq : (q : ℝ) = ratPairVal r := by simp [q, ratPairVal]
  have hq0 : ¬ q < 0 := not_lt.mpr (by dsimp [q]; positivity)
  conv_rhs => rw [← hq, macMaxErrorRayCapacity_gt_iff_finite_cert v hv hk₁ hk₂ hkY
    (ratPairVal_nonneg α) (ratPairVal_nonneg β) hray]
  rw [macCertificateSearch_dom]
  simp only [hq0, false_or]
  constructor
  · rintro ⟨w, hw⟩
    let t := w.1.1 + 1
    let M₁ := w.1.2.1 + 1
    let M₂ := w.1.2.2 + 1
    let f₁ := encoder (t := t) (M := M₁) hk₁ w.2.1
    let f₂ := encoder (t := t) (M := M₂) hk₂ w.2.2.1
    let dec := decoder (t := t) (kY := kY) (Nat.succ_pos w.1.2.1) (Nat.succ_pos w.1.2.2) w.2.2.2.1
    let e := w.2.2.2.2.1
    let ξ := w.2.2.2.2.2
    let ξQ : ℚ := ((ξ.1 + 1 : ℕ) : ℚ) / ((ξ.2 + 1 : ℕ) : ℚ)
    have hξQ : 0 < ξQ := by dsimp [ξQ]; positivity
    have hξ_cast : (ξQ : ℝ) = ratPairVal (ξ.1 + 1, ξ.2) := by simp [ξQ, ratPairVal]
    simp only [macCertificateTest, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨hflip, herr⟩, hα⟩, hβ⟩ := hw
    have hp := (flipFraction_lt_half e ξ).mp hflip
    have h1 := (rayRateTest_spec e ξ r α (Nat.succ_pos w.1.1) hflip).mp hα
    have h2 := (rayRateTest_spec e ξ r β (Nat.succ_pos w.1.1) hflip).mp hβ
    have hE := (codeErrorTest_iff table v hTable hv hk₁ hk₂ w).mp herr
    let err := rationalMaxError v t M₁ M₂ f₁ f₂ dec
    have herr0 : (0 : ℝ) ≤ (err : ℝ) := by
      exact_mod_cast rationalMaxError_nonneg v f₁ f₂ dec
    have herrR : (err : ℝ) ≤ ratPairVal e :=
      rationalMaxError_le_of_forall v hv f₁ f₂ dec (ratPairVal_nonneg e) hE
    have hp' : (2 : ℝ) * ((err : ℝ) + (ξQ : ℝ)) < 1 / 2 := by
      rw [hξ_cast]
      linarith
    have hrater (M : ℕ) :
        outerRateBound M (ratPairVal e) (ratPairVal (ξ.1 + 1, ξ.2)) / (t : ℝ) ≤
          outerRateBound M (err : ℝ) (ξQ : ℝ) / (t : ℝ) := by
      rw [hξ_cast]
      exact div_le_div_of_nonneg_right
        (outerRateBound_antitone_error M herr0 herrR (ratPairVal_nonneg _) hp.le) (by positivity)
    refine ⟨t, M₁, M₂, Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _, f₁, f₂, dec, ξQ,
      hξQ, ?_, ?_, ?_⟩
    · exact (ratFlip_lt_half_iff err ξQ).2 hp'
    · rw [hq]
      exact h1.imp id (fun h => h.trans_le (hrater M₁))
    · rw [hq]
      exact h2.imp id (fun h => h.trans_le (hrater M₂))
  · rintro ⟨t, M₁, M₂, ht, hM₁, hM₂, f₁, f₂, dec, ξ, hξ, hp, hα, hβ⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    obtain ⟨M₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM₁.ne'
    obtain ⟨M₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM₂.ne'
    obtain ⟨f₁b, hf₁⟩ := encoder_surjective hk₁ f₁
    obtain ⟨f₂b, hf₂⟩ := encoder_surjective hk₂ f₂
    obtain ⟨decb, hdec⟩ := decoder_surjective hM₁ hM₂ dec
    let err := rationalMaxError v (t + 1) (M₁ + 1) (M₂ + 1) f₁ f₂ dec
    obtain ⟨e, he⟩ := ratPairVal_represents err (rationalMaxError_nonneg v f₁ f₂ dec)
    obtain ⟨ξp, hξp⟩ := ratPairVal_represents ξ hξ.le
    rcases ξp with ⟨ξnum, ξden⟩
    have hξnum : ξnum ≠ 0 := by
      intro h
      have hξR : (0 : ℝ) < (ξ : ℝ) := by exact_mod_cast hξ
      simp [ratPairVal, h] at hξp
      linarith
    obtain ⟨ξnum, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hξnum
    let ξb := (ξnum, ξden)
    let w : MacCodeWitness := ((t, M₁, M₂), f₁b, f₂b, decb, e, ξb)
    have hflip : 2 * (flipFraction e ξb).1 < (flipFraction e ξb).2 := by
      apply (flipFraction_lt_half e ξb).mpr
      rw [he, show ratPairVal (ξb.1 + 1, ξb.2) = (ξ : ℝ) from hξp]
      exact (ratFlip_lt_half_iff err ξ).1 hp
    have herr : codeErrorTest (table) (k₁, k₂, kY) w = true := by
      apply (codeErrorTest_iff table v hTable hv hk₁ hk₂ w).mpr
      change ∀ m₁ m₂,
        macMsgPairError (macOfWeights v hv) (t + 1) (M₁ + 1) (M₂ + 1)
          (encoder hk₁ f₁b) (encoder hk₂ f₂b) (decoder hM₁ hM₂ decb) m₁ m₂ ≤ ratPairVal e
      rw [hf₁, hf₂, hdec, he]
      exact rationalMaxError_cast_ge v hv f₁ f₂ dec
    have h1 := (rayRateTest_spec e ξb r α ht hflip).mpr
      (by simpa only [← hq, he, show ratPairVal (ξb.1 + 1, ξb.2) = (ξ : ℝ) from hξp] using hα)
    have h2 := (rayRateTest_spec e ξb r β ht hflip).mpr
      (by simpa only [← hq, he, show ratPairVal (ξb.1 + 1, ξb.2) = (ξ : ℝ) from hξp] using hβ)
    refine ⟨w, ?_⟩
    simp only [macCertificateTest, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hflip, herr⟩, h1⟩, h2⟩

/-- Specialization of the uniform halting criterion to a serialized weight array. -/
theorem macCertificateSearch_correct {k₁ k₂ kY : ℕ}
    (v : Fin k₁ → Fin k₂ → Fin kY → ℕ) (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hkY : 0 < kY) (α β r : ℕ × ℕ)
    (hray : 0 < ratPairVal α + ratPairVal β) :
    (macCertificateSearch ((encodeWeights v, (k₁, k₂, kY), α, β), r)).Dom ↔
      ratPairVal r < macMaxErrorRayCapacity (macOfWeights v hv) (ratPairVal α) (ratPairVal β) :=
  macCertificateSearch_correct_on_table (encodeWeights v) v (weight_encodeWeights v) hv hk₁ hk₂ hkY α β r hray

/-- A sign flag and a nonnegative rational magnitude. -/
abbrev SignedThreshold := Bool × (ℕ × ℕ)

/-- Interpret a signed rational threshold as a real. -/
noncomputable def signedThresholdValue (r : SignedThreshold) : ℝ :=
  if r.1 then -ratPairVal r.2 else ratPairVal r.2

private def signedThresholdGuard (r : SignedThreshold) : Option Unit :=
  bif r.1 && decide (0 < r.2.1) then none else some ()

/-- Uniform lower semidecider for all rational thresholds. A strictly negative
threshold is accepted immediately. -/
def signedMacCertificateSearch (x : RationalMacRay × SignedThreshold) : Part Unit :=
  (signedThresholdGuard x.2).casesOn (Part.some ()) fun _ =>
    macCertificateSearch (x.1, x.2.2)

theorem signedMacCertificateSearch_partrec : Partrec signedMacCertificateSearch := by
  have hneg : Primrec (fun r : SignedThreshold => decide (0 < r.2.1)) :=
    (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.fst.comp Primrec.snd)).decide
  have hg : Computable signedThresholdGuard :=
    (Primrec.cond (Primrec.and.comp Primrec.fst hneg) (Primrec.const none)
      (Primrec.const (some ()))).to_comp
  have hquery : Computable (fun x : (RationalMacRay × SignedThreshold) × Unit =>
      (x.1.1, x.1.2.2)) :=
    (Computable.fst.comp Computable.fst).pair (Computable.snd.comp
      (Computable.snd.comp Computable.fst))
  exact Partrec.optionCasesOn_right (hg.comp Computable.snd) (Computable.const ())
    (macCertificateSearch_partrec.comp hquery).to₂

theorem signedThresholdValue_represents (q : ℚ) :
    ∃ r : SignedThreshold, signedThresholdValue r = (q : ℝ) := by
  by_cases hq : 0 ≤ q
  · obtain ⟨p, hp⟩ := ratPairVal_represents q hq
    exact ⟨(false, p), by simpa [signedThresholdValue] using hp⟩
  · obtain ⟨p, hp⟩ := ratPairVal_represents (-q) (neg_nonneg.mpr (le_of_not_ge hq))
    exact ⟨(true, p), by simp [signedThresholdValue, hp]⟩

theorem signedMacCertificateSearch_correct {k₁ k₂ kY : ℕ}
    (v : Fin k₁ → Fin k₂ → Fin kY → ℕ) (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hkY : 0 < kY) (α β : ℕ × ℕ) (r : SignedThreshold)
    (hray : 0 < ratPairVal α + ratPairVal β) :
    (signedMacCertificateSearch ((encodeWeights v, (k₁, k₂, kY), α, β), r)).Dom ↔
      signedThresholdValue r <
        macMaxErrorRayCapacity (macOfWeights v hv) (ratPairVal α) (ratPairVal β) := by
  rcases r with ⟨sign, a, b⟩
  cases sign
  · simpa [signedMacCertificateSearch, signedThresholdGuard, signedThresholdValue] using
      macCertificateSearch_correct v hv hk₁ hk₂ hkY α β (a, b) hray
  · by_cases ha : 0 < a
    · haveI : Nonempty (Fin k₁) := ⟨⟨0, hk₁⟩⟩
      haveI : Nonempty (Fin k₂) := ⟨⟨0, hk₂⟩⟩
      haveI : Nonempty (Fin kY) := ⟨⟨0, hkY⟩⟩
      have hcap := Known.Certificates.MacDeterministicMaximalErrorCapacity.macMaxErrorRayCapacity_nonneg
        (macOfWeights v hv) (ratPairVal_nonneg α) (ratPairVal_nonneg β) hray
      have hneg : -ratPairVal (a, b) < 0 := by
        unfold ratPairVal
        exact neg_neg_of_pos (div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr (Nat.succ_pos b)))
      simp [signedMacCertificateSearch, signedThresholdGuard, signedThresholdValue, ha,
        hneg.trans_le hcap]
    · have ha0 : a = 0 := by omega
      subst a
      have hzero : ratPairVal (0, b) = 0 := by simp [ratPairVal]
      simpa [signedMacCertificateSearch, signedThresholdGuard, signedThresholdValue, hzero] using
        macCertificateSearch_correct v hv hk₁ hk₂ hkY α β (0, b) hray

/-- Valid serialized inputs have positive alphabet sizes, a nonzero ray,
and positive weight sums in all channel rows. -/
def validRationalMacRay (x : RationalMacRay) : Bool :=
  let k := x.2.1
  (decide (0 < k.1 ∧ 0 < k.2.1 ∧ 0 < k.2.2 ∧ 0 < x.2.2.1.1 + x.2.2.2.1)) &&
    (List.range k.1).all fun a =>
      (List.range k.2.1).all fun b => decide (0 < rowWeight x.1 k.2.2 a b)

private theorem validRationalMacRay_primrec : Primrec validRationalMacRay := by
  have k : Primrec (fun x : RationalMacRay => x.2.1) := Primrec.fst.comp Primrec.snd
  have k₁ := Primrec.fst.comp k
  have k₂ := Primrec.fst.comp (Primrec.snd.comp k)
  have kY := Primrec.snd.comp (Primrec.snd.comp k)
  have rays : Primrec (fun x : RationalMacRay => x.2.2) := Primrec.snd.comp Primrec.snd
  have A := Primrec.fst.comp (Primrec.fst.comp rays)
  have B := Primrec.fst.comp (Primrec.snd.comp rays)
  have sizes := (Primrec.nat_lt.comp (Primrec.const 0) k₁).and
    ((Primrec.nat_lt.comp (Primrec.const 0) k₂).and
      ((Primrec.nat_lt.comp (Primrec.const 0) kY).and
        (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.nat_add.comp A B))))
  have stem : Primrec (fun x : (RationalMacRay × ℕ) × ℕ => x.1.1) :=
    Primrec.fst.comp Primrec.fst
  have rows := rowWeight_primrec (Primrec.fst.comp stem) (kY.comp stem)
    (Primrec.snd.comp Primrec.fst) Primrec.snd
  have positive := (Primrec.nat_lt.comp (Primrec.const 0) rows).decide
  exact Primrec.and.comp sizes.decide (Primrec.list_all (Primrec.list_range.comp k₁)
    (Primrec.list_all (Primrec.list_range.comp (k₂.comp Primrec.fst)) positive.to₂).to₂)

private theorem validRationalMacRay_pred : PrimrecPred (fun x => validRationalMacRay x = true) := by
  refine ⟨fun _ => inferInstance, ?_⟩
  exact validRationalMacRay_primrec.of_eq fun x => by
    change validRationalMacRay x = decide (validRationalMacRay x = true)
    cases h : validRationalMacRay x <;> simp [h]

/-- Well-formed encodings of rational MACs and rays, with a primitive recursive
recognition predicate. -/
abbrev ValidMacRay := {x : RationalMacRay // validRationalMacRay x = true}

instance : Primcodable ValidMacRay := Primcodable.subtype validRationalMacRay_pred

theorem validRationalMacRay_iff (x : RationalMacRay) :
    validRationalMacRay x = true ↔
      0 < x.2.1.1 ∧ 0 < x.2.1.2.1 ∧ 0 < x.2.1.2.2 ∧ 0 < x.2.2.1.1 + x.2.2.2.1 ∧
      ∀ a : Fin x.2.1.1, ∀ b : Fin x.2.1.2.1,
        0 < ∑ c : Fin x.2.1.2.2, weight x.1 a b c := by
  simp only [validRationalMacRay, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨h₁, h₂, hY, hRay⟩, hRows⟩
    exact ⟨h₁, h₂, hY, hRay, fun a b => rowWeight_eq_sum _ _ _ _ ▸ hRows a a.isLt b b.isLt⟩
  · rintro ⟨h₁, h₂, hY, hRay, hRows⟩
    refine ⟨⟨h₁, h₂, hY, hRay⟩, fun a ha b hb => ?_⟩
    rw [rowWeight_eq_sum]
    exact hRows ⟨a, ha⟩ ⟨b, hb⟩

private theorem validRay_fields (x : ValidMacRay) :
    0 < x.val.2.1.1 ∧ 0 < x.val.2.1.2.1 ∧ 0 < x.val.2.1.2.2 ∧
    0 < x.val.2.2.1.1 + x.val.2.2.2.1 ∧
    ∀ a : Fin x.val.2.1.1, ∀ b : Fin x.val.2.1.2.1,
      0 < ∑ c : Fin x.val.2.1.2.2, weight x.val.1 a b c :=
  (validRationalMacRay_iff x.val).mp x.property

/-- Every rational stochastic weight array and nonzero rational ray have a valid encoding. -/
def encodeValidMacRay {k₁ k₂ kY : ℕ} (v : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (hv : ∀ a b, 0 < ∑ y, v a b y) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hkY : 0 < kY)
    (α β : ℕ × ℕ) (hray : 0 < ratPairVal α + ratPairVal β) : ValidMacRay := by
  refine ⟨(encodeWeights v, (k₁, k₂, kY), α, β), (validRationalMacRay_iff _).mpr
    ⟨hk₁, hk₂, hkY, ?_, ?_⟩⟩
  · change 0 < α.1 + β.1
    by_contra! h
    have ha : α.1 = 0 := by omega
    have hb : β.1 = 0 := by omega
    simpa [ratPairVal, ha, hb] using hray
  · intro a b
    simpa only [weight_encodeWeights] using hv a b

private theorem validRay_positive (x : ValidMacRay) : 0 < ratPairVal x.val.2.2.1 + ratPairVal x.val.2.2.2 := by
  have h := (validRay_fields x).2.2.2.1
  by_cases ha : 0 < x.val.2.2.1.1
  · have ha' : 0 < ratPairVal x.val.2.2.1 := by
      unfold ratPairVal
      exact div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr (Nat.succ_pos _))
    exact add_pos_of_pos_of_nonneg ha' (ratPairVal_nonneg _)
  · have hb : 0 < x.val.2.2.2.1 := by omega
    have hb' : 0 < ratPairVal x.val.2.2.2 := by
      unfold ratPairVal
      exact div_pos (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr (Nat.succ_pos _))
    exact add_pos_of_nonneg_of_pos (ratPairVal_nonneg _) hb'

/-- Maximal-error ray capacity of the channel and ray encoded by a valid input. -/
noncomputable def validMacRayCapacity (x : ValidMacRay) : ℝ :=
  let v : Fin x.val.2.1.1 → Fin x.val.2.1.2.1 → Fin x.val.2.1.2.2 → ℕ :=
    fun a b c => weight x.val.1 a b c
  macMaxErrorRayCapacity (macOfWeights v (validRay_fields x).2.2.2.2)
    (ratPairVal x.val.2.2.1) (ratPairVal x.val.2.2.2)

theorem validMacRayCapacity_encode {k₁ k₂ kY : ℕ} (v : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (hv : ∀ a b, 0 < ∑ y, v a b y) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hkY : 0 < kY)
    (α β : ℕ × ℕ) (hray : 0 < ratPairVal α + ratPairVal β) :
    validMacRayCapacity (encodeValidMacRay v hv hk₁ hk₂ hkY α β hray) =
      macMaxErrorRayCapacity (macOfWeights v hv) (ratPairVal α) (ratPairVal β) := by
  let x := encodeValidMacRay v hv hk₁ hk₂ hkY α β hray
  let w : Fin k₁ → Fin k₂ → Fin kY → ℕ := fun a b c => weight (encodeWeights v) a b c
  have hw : ∀ a b, 0 < ∑ c, w a b c := (validRay_fields x).2.2.2.2
  have heq : macOfWeights w hw = macOfWeights v hv := by
    simp only [macOfWeights, DMC.mk.injEq]
    funext a y
    simp only [w, weight_encodeWeights]
  change macMaxErrorRayCapacity (macOfWeights w hw) (ratPairVal α) (ratPairVal β) = _
  rw [heq]

private theorem validMacRayCapacity_nonneg (x : ValidMacRay) : 0 ≤ validMacRayCapacity x := by
  obtain ⟨h₁, h₂, hY, _, _⟩ := validRay_fields x
  letI : Nonempty (Fin x.val.2.1.1) := ⟨⟨0, h₁⟩⟩
  letI : Nonempty (Fin x.val.2.1.2.1) := ⟨⟨0, h₂⟩⟩
  letI : Nonempty (Fin x.val.2.1.2.2) := ⟨⟨0, hY⟩⟩
  exact Known.Certificates.MacDeterministicMaximalErrorCapacity.macMaxErrorRayCapacity_nonneg _
    (ratPairVal_nonneg _) (ratPairVal_nonneg _) (validRay_positive x)

theorem validMacRayCapacity_lower_semicomputable :
    ∃ L : ValidMacRay × (ℕ × ℕ) →. Unit, Partrec L ∧
      ∀ x r, (L (x, r)).Dom ↔ ratPairVal r < validMacRayCapacity x := by
  have hv : Primrec (Subtype.val : ValidMacRay → RationalMacRay) :=
    Primrec.subtype_val (hp := validRationalMacRay_pred)
  refine ⟨fun x => macCertificateSearch (x.1.val, x.2),
    macCertificateSearch_partrec.comp ((hv.comp Primrec.fst).pair Primrec.snd).to_comp, ?_⟩
  intro x r
  obtain ⟨h₁, h₂, hY, _, hrows⟩ := validRay_fields x
  exact macCertificateSearch_correct_on_table x.val.1 (fun a b c => weight x.val.1 a b c)
    (fun _ _ _ => rfl) hrows h₁ h₂ hY x.val.2.2.1 x.val.2.2.2 r (validRay_positive x)

/-- Theorem 3(b): promise computability for the rational MAC family is
equivalent to a uniform upper semidecider. -/
theorem validMacRayCapacity_promise_computable_iff_upper_semicomputable :
    (∃ D : ValidMacRay × (ℕ × ℕ) × ℕ → Bool, Computable D ∧
      ∀ (x : ValidMacRay) (r : ℕ × ℕ) (prec : ℕ),
        (validMacRayCapacity x ≤ ratPairVal r - (1 : ℝ) / ((prec + 1 : ℕ) : ℝ) → D (x, r, prec) = true) ∧
        (ratPairVal r + (1 : ℝ) / ((prec + 1 : ℕ) : ℝ) ≤ validMacRayCapacity x → D (x, r, prec) = false)) ↔
    (∃ U : ValidMacRay × (ℕ × ℕ) →. Unit, Partrec U ∧
      ∀ x r, (U (x, r)).Dom ↔ validMacRayCapacity x < ratPairVal r) :=
  promise_computable_iff_upper_semicomputable validMacRayCapacity validMacRayCapacity_nonneg
    validMacRayCapacity_lower_semicomputable

/-- The signed threshold formulation uses `true` for a capacity above the
query and `false` for a capacity below it, under the promised gap. -/
theorem validMacRayCapacity_signed_promise_iff_upper_semicomputable :
    (∃ D : ValidMacRay × SignedThreshold × ℕ → Bool, Computable D ∧
      ∀ (x : ValidMacRay) (r : SignedThreshold) (prec : ℕ),
        (signedThresholdValue r + (1 : ℝ) / ((prec + 1 : ℕ) : ℝ) ≤ validMacRayCapacity x →
          D (x, r, prec) = true) ∧
        (validMacRayCapacity x ≤ signedThresholdValue r - (1 : ℝ) / ((prec + 1 : ℕ) : ℝ) →
          D (x, r, prec) = false)) ↔
    (∃ U : ValidMacRay × SignedThreshold →. Unit, Partrec U ∧
      ∀ x r, (U (x, r)).Dom ↔ validMacRayCapacity x < signedThresholdValue r) := by
  constructor
  · rintro ⟨D, hD, hSpec⟩
    obtain ⟨U, hU, hUSpec⟩ := validMacRayCapacity_promise_computable_iff_upper_semicomputable.mp (by
      let D₀ : ValidMacRay × (ℕ × ℕ) × ℕ → Bool := fun p => !(D (p.1, (false, p.2.1), p.2.2))
      have hArg : Computable (fun p : ValidMacRay × (ℕ × ℕ) × ℕ =>
          (p.1, (false, p.2.1), p.2.2)) :=
        Computable.fst.pair (((Computable.const false).pair
          (Computable.fst.comp Computable.snd)).pair (Computable.snd.comp Computable.snd))
      refine ⟨D₀, Primrec.not.to_comp.comp (hD.comp hArg), fun x r prec => ⟨?_, ?_⟩⟩
      · intro hLow
        have hd := (hSpec x (false, r) prec).2 (by simpa [signedThresholdValue] using hLow)
        simp [D₀, hd]
      · intro hHigh
        have hd := (hSpec x (false, r) prec).1 (by simpa [signedThresholdValue] using hHigh)
        simp [D₀, hd])
    let readMagnitude : SignedThreshold → Option (ℕ × ℕ) :=
      fun r => bif r.1 then none else some r.2
    let U₁ : ValidMacRay × SignedThreshold →. Unit := fun p =>
      (Part.ofOption (readMagnitude p.2)).bind (fun q => U (p.1, q))
    have hRead : Computable readMagnitude :=
      Computable.cond Computable.fst (Computable.const none)
        (Primrec.option_some.comp Primrec.snd).to_comp
    have hArg : Computable (fun p : (ValidMacRay × SignedThreshold) × (ℕ × ℕ) =>
        (p.1.1, p.2)) :=
      (Computable.fst.comp Computable.fst).pair Computable.snd
    refine ⟨U₁, ((hRead.comp Computable.snd).ofOption).bind (hU.comp hArg).to₂, ?_⟩
    rintro x ⟨sign, r⟩
    cases sign
    · simpa [U₁, readMagnitude, signedThresholdValue] using hUSpec x r
    · have h : ¬ validMacRayCapacity x < -ratPairVal r := by
        linarith [validMacRayCapacity_nonneg x, ratPairVal_nonneg r]
      simp [U₁, readMagnitude, signedThresholdValue, h]
  · rintro ⟨U, hU, hUSpec⟩
    obtain ⟨D, hD, hSpec⟩ := validMacRayCapacity_promise_computable_iff_upper_semicomputable.mpr (by
      have hArg : Computable (fun p : ValidMacRay × (ℕ × ℕ) => (p.1, (false, p.2))) :=
        Computable.fst.pair ((Computable.const false).pair Computable.snd)
      refine ⟨fun p => U (p.1, (false, p.2)), hU.comp hArg, ?_⟩
      intro x r
      simpa [signedThresholdValue] using hUSpec x (false, r))
    let D₁ : ValidMacRay × SignedThreshold × ℕ → Bool :=
      fun p => bif p.2.1.1 then true else !(D (p.1, p.2.1.2, p.2.2))
    have hArg : Computable (fun p : ValidMacRay × SignedThreshold × ℕ =>
        (p.1, p.2.1.2, p.2.2)) :=
      Computable.fst.pair ((Computable.snd.comp (Computable.fst.comp Computable.snd)).pair
        (Computable.snd.comp Computable.snd))
    have hSign : Computable (fun p : ValidMacRay × SignedThreshold × ℕ => p.2.1.1) :=
      Computable.fst.comp (Computable.fst.comp Computable.snd)
    refine ⟨D₁, Computable.cond hSign (Computable.const true)
      (Primrec.not.to_comp.comp (hD.comp hArg)), ?_⟩
    rintro x ⟨sign, r⟩ prec
    cases sign
    · constructor
      · intro hHigh
        have hd := (hSpec x r prec).2 (by simpa [signedThresholdValue] using hHigh)
        simp [D₁, hd]
      · intro hLow
        have hd := (hSpec x r prec).1 (by simpa [signedThresholdValue] using hLow)
        simp [D₁, hd]
    · refine ⟨fun _ => by simp [D₁], fun hLow => ?_⟩
      have hp : 0 < (1 : ℝ) / ((prec + 1 : ℕ) : ℝ) := by positivity
      have h : validMacRayCapacity x ≤ -ratPairVal r - (1 : ℝ) / ((prec + 1 : ℕ) : ℝ) := by
        simpa [signedThresholdValue] using hLow
      exfalso
      linarith [validMacRayCapacity_nonneg x, ratPairVal_nonneg r]

run_cmd do
  for result in #[``macCertificateSearch_correct, ``signedThresholdValue_represents,
      ``signedMacCertificateSearch_partrec, ``signedMacCertificateSearch_correct,
      ``validRationalMacRay_iff, ``validMacRayCapacity_encode,
      ``validMacRayCapacity_lower_semicomputable, ``validMacRayCapacity_promise_computable_iff_upper_semicomputable,
      ``validMacRayCapacity_signed_promise_iff_upper_semicomputable] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on non-standard axiom {ax}"

end InfoTheory.PaperProofs.MacMaxErrorSwitching

import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.BecPrunedCost
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.BecScalarTail

/-! The exact BEC encoder bound, from the operational erasure transforms. -/

open InfoTheory Matrix

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

def erasureThresholdInformation {m : ℕ} (z : OverlapLabel) (f : ℝ) (w : Word m) : Prop :=
  (erasurePath z w).val < Real.exp (-f * Real.log 2)

private theorem erasurePath_growth {t : ℕ} (z : OverlapLabel) (u : Word t) :
    (erasurePath z u).val ≤ (2 : ℝ) ^ t * z.val := by
  have h := syntheticPrefix_growth_upper erasureMinus erasurePlus Subtype.val
    (by norm_num : (0 : ℝ) ≤ 2)
    (fun V => by dsimp [erasureMinus]; nlinarith [sq_nonneg V.val])
    (fun V => by dsimp [erasurePlus]; nlinarith
      [V.property.1, mul_nonneg V.property.1 (sub_nonneg.mpr V.property.2)]) z (List.ofFn u)
  simpa only [erasurePath, List.length_ofFn] using h

private theorem erasurePath_deficit_growth {t : ℕ} (z : OverlapLabel) (u : Word t) :
    1 - (erasurePath z u).val ≤ (2 : ℝ) ^ t * (1 - z.val) := by
  have hm (V : OverlapLabel) : 1 - (erasureMinus V).val ≤ 2 * (1 - V.val) := by
    dsimp [erasureMinus]
    have hmul := mul_nonneg V.property.1 (sub_nonneg.mpr V.property.2)
    nlinarith only [V.property.2, hmul]
  have hp (V : OverlapLabel) : 1 - (erasurePlus V).val ≤ 2 * (1 - V.val) := by
    dsimp [erasurePlus]
    nlinarith only [sq_nonneg (1 - V.val)]
  have h := syntheticPrefix_growth_upper erasureMinus erasurePlus (fun U => 1 - U.val)
    (by norm_num : (0 : ℝ) ≤ 2) hm hp z (List.ofFn u)
  simpa only [erasurePath, List.length_ofFn] using h

private theorem erasureThreshold_margin (s t : ℕ) (f : ℝ) :
    (2 : ℝ) ^ t * Real.exp (-((s : ℝ) + t + f + 2) * Real.log 2) ≤
      Real.exp (-f * Real.log 2) / 4 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    _ = Real.exp (-(s + f + 2) * Real.log 2) := by
      rw [show (2 : ℝ) ^ t = Real.exp (t * Real.log 2) by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-(f + 2) * Real.log 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) s) hlog.le]
    _ = _ := by
      rw [show -(f + 2) * Real.log 2 = -f * Real.log 2 + -((2 : ℕ) * Real.log 2) by norm_num; ring,
        Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num [div_eq_mul_inv]

theorem erasure_mixedDensity_le_endpointFailure {s t : ℕ} (z : OverlapLabel)
    (f : ℝ) (hf : 1 ≤ f) :
    let M : ℝ := s + t + f + 2
    (mixedDensity (erasureThresholdInformation z f : Word (s + t) → Prop) s : ℝ) ≤
      wordEventFraction (fun w : Word s => Real.exp (-M * Real.log 2) ≤ (erasurePath z w).val ∧
        Real.exp (-M * Real.log 2) ≤ 1 - (erasurePath z w).val) := by
  classical
  let M : ℝ := s + t + f + 2
  let τ := Real.exp (-f * Real.log 2)
  let P : Word (s + t) → Prop := erasureThresholdInformation z f
  let good := fun w : Word s => (erasurePath z w).val < Real.exp (-M * Real.log 2)
  let bad := fun w : Word s => 1 - (erasurePath z w).val < Real.exp (-M * Real.log 2)
  have hτ : 0 < τ := Real.exp_pos _
  have hτhalf : τ ≤ 1 / 2 := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc
      _ ≤ Real.exp (-Real.log 2) :=
        Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (show 0 ≤ f - 1 by linarith) hlog.le])
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  have hmargin : (2 : ℝ) ^ t * Real.exp (-M * Real.log 2) ≤ τ / 4 :=
    erasureThreshold_margin s t f
  have hgood (w : Word s) (hw : good w) (u : Word t) : suffixSlice P w u := by
    change (erasurePath z (joinWords s t (w,u))).val < τ
    rw [erasurePath_join]
    exact (erasurePath_growth _ u).trans_lt ((mul_lt_mul_of_pos_left hw (by positivity)).trans_le
      (hmargin.trans (by linarith only [hτ])))
  have hbad (w : Word s) (hw : bad w) (u : Word t) : ¬ suffixSlice P w u := by
    change ¬ (erasurePath z (joinWords s t (w,u))).val < τ
    rw [erasurePath_join, not_lt]
    have hdef := (erasurePath_deficit_growth (erasurePath z w) u).trans
      ((mul_le_mul_of_nonneg_left hw.le (by positivity)).trans hmargin)
    linarith only [hdef, hτhalf]
  have hc := mixedDensity_le_uncertified P good bad hgood hbad
  have hfilter {n : ℕ} (event : Word n → Prop) [DecidablePred event] :
      wordEventFraction event = ((Finset.univ.filter event).card : ℝ) / 2 ^ n := by
    unfold wordEventFraction
    exact congrArg (fun set : Finset (Word n) => (set.card : ℝ) / 2 ^ n)
      (Finset.filter_congr_decidable Finset.univ event (Classical.decPred event))
  have hc' : (mixedDensity P s : ℝ) ≤ wordEventFraction (fun w => ¬(good w ∨ bad w)) := by
    rw [hfilter]
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] using
      ((Rat.cast_le (K := ℝ)).2 hc)
  change (mixedDensity P s : ℝ) ≤ wordEventFraction (fun w : Word s =>
    Real.exp (-M * Real.log 2) ≤ (erasurePath z w).val ∧
    Real.exp (-M * Real.log 2) ≤ 1 - (erasurePath z w).val)
  exact hc'.trans (wordEventFraction_mono (fun w hw => by
    simpa only [good, bad, not_or, not_lt] using hw))

/-- The printed finite BEC gate bound for the explicit pruned polar encoder. -/
theorem bec_pruned_encoder_gates_le {m : ℕ} (z : OverlapLabel) (f : ℝ)
    (hm : 2 ≤ m) (hf : 1 ≤ f) :
    ((PrunedCircuit.compile m (erasureThresholdInformation z f)).gates : ℝ) ≤
      (158 * log2 (m + f) + 292) * 2 ^ m := by
  apply gates_le_bec_bound_of_mixed_cut _ f hm hf
  let M : ℝ := m + f + 2
  let n := polarSuffixDepth M
  let k := polarPrefixDepth (Real.sqrt (7/8 : ℝ)) m n
  let s := k + n
  change s < m → (mixedDensity (erasureThresholdInformation z f : Word m → Prop) s : ℝ) ≤
    1 / (2 * (m : ℝ) ^ 2)
  intro hs
  let t := m - s
  have hlen : s + t = m := Nat.add_sub_of_le hs.le
  have hM : (s : ℝ) + t + f + 2 = M := by rw [← Nat.cast_add, hlen]
  have ht := erasure_twoStage_tail z (by exact_mod_cast hm : (2 : ℝ) ≤ m)
    (show (m : ℝ) + 2 ≤ M by dsimp [M]; linarith)
  have hmix := erasure_mixedDensity_le_endpointFailure (s := s) (t := t) z f hf
  simp only [hM] at hmix
  exact Eq.ndrec (motive := fun length =>
    (mixedDensity (erasureThresholdInformation z f : Word length → Prop) s : ℝ) ≤ 1 / (2 * (m : ℝ) ^ 2))
    (hmix.trans ht) hlen


private theorem erasureBranch_le {a b : Bool} (hab : a ≤ b) {x y : OverlapLabel}
    (hyx : y.val ≤ x.val) :
    (if b then erasurePlus y else erasureMinus y).val ≤
      (if a then erasurePlus x else erasureMinus x).val := by
  cases a <;> cases b
  · change 2 * y.val - y.val ^ 2 ≤ 2 * x.val - x.val ^ 2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hyx)
      (show 0 ≤ 2 - x.val - y.val by linarith [x.property.2, y.property.2])]
  · change y.val ^ 2 ≤ 2 * x.val - x.val ^ 2
    have hp := (sq_le_sq₀ y.property.1 x.property.1).2 hyx
    nlinarith only [hp, mul_nonneg x.property.1 (sub_nonneg.mpr x.property.2)]
  · exact False.elim ((by decide : ¬ (true ≤ false)) hab)
  · exact (sq_le_sq₀ y.property.1 x.property.1).2 hyx

private theorem erasurePath_succ {m : ℕ} (z : OverlapLabel) (w : Word (m + 1)) :
    erasurePath z w = erasurePath (if w 0 then erasurePlus z else erasureMinus z) (fun i => w i.succ) := by
  unfold erasurePath
  rw [List.ofFn_succ]
  cases w 0 <;> rfl

private theorem erasurePath_le {m : ℕ} {w w' : Word m} (hw : w ≤ w')
    {z z' : OverlapLabel} (hz : z'.val ≤ z.val) :
    (erasurePath z' w').val ≤ (erasurePath z w).val := by
  induction m generalizing z z' with
  | zero => simpa [erasurePath, syntheticPrefix] using hz
  | succ m ih =>
    rw [erasurePath_succ, erasurePath_succ]
    exact ih (fun i => hw i.succ) (erasureBranch_le (hw 0) hz)

/-- The actual BEC threshold set is upward-closed in Boolean prefix coordinates. -/
theorem erasureThresholdInformation_upward {m : ℕ} (z : OverlapLabel) (f : ℝ)
    (w w' : Word m) (h : w ≤ w') (hw : erasureThresholdInformation z f w) :
    erasureThresholdInformation z f w' := (erasurePath_le h le_rfl).trans_lt hw

/-- The BEC circuit realizes the canonical encoder, with the printed bound on
its fan-in-two XOR count. Input restriction and discarded outputs use free wires. -/
theorem bec_pruned_systematic_encoder {m : ℕ} (z : OverlapLabel) (f : ℝ)
    (hm : 2 ≤ m) (hf : 1 ≤ f) :
    let p : Word m → Prop := erasureThresholdInformation z f
    let _ : DecidablePred p := Classical.decPred p
    ∃ c : PrunedCircuit m,
      (∀ (x : {w // p w} → ZMod 2) (i : {w // ¬ p w}),
        c.eval (extendInformation x) i.val = (parityMap (upper m) p *ᵥ x) i) ∧
      (c.gates : ℝ) ≤ (158 * log2 (m + f) + 292) * 2 ^ m := by
  classical
  let p : Word m → Prop := erasureThresholdInformation z f
  refine ⟨PrunedCircuit.compile m p, ?_, bec_pruned_encoder_gates_le z f hm hf⟩
  intro x i
  rw [PrunedCircuit.eval_compile, maskedUpper,
    ← upper_canonicalProjection p (erasureThresholdInformation_upward z f)]
  exact canonicalProjection_parity_output _ p x i

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

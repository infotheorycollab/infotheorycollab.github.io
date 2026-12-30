import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarLeafReliability
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.TruncatedAsymptotics

/-! The reliability guarantee for the full SC and SSC decoders on the truncated subcode. -/

open Filter InfoTheory MeasureTheory
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private def fullZeroMessage : (m : ℕ) → BecMessage (becFullRateZero m)
  | 0 => ()
  | m + 1 => (fullZeroMessage m, fullZeroMessage m)

private def fullOneMessage : (m : ℕ) → ErasureMask m → BecMessage (becFullRateOne m)
  | 0, x => x
  | m + 1, x => (fullOneMessage m (fun i => x (Fin.cons false i)), fullOneMessage m (fun i => x (Fin.cons true i)))

private theorem encode_fullZero (m : ℕ) :
    becEncodeMessage (becFullRateZero m) (fullZeroMessage m) = fun _ => false := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [becFullRateZero, fullZeroMessage, becEncodeMessage, ih]
    funext w
    simp [becJoin]

private theorem encode_fullOne (m : ℕ) (x : ErasureMask m) :
    becEncodeMessage (becFullRateOne m) (fullOneMessage m x) = becRateOneEncoder m x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change becJoin (becEncodeMessage (becFullRateOne m) (fullOneMessage m (fun i => x (Fin.cons false i))))
      (becEncodeMessage (becFullRateOne m) (fullOneMessage m (fun i => x (Fin.cons true i)))) =
      becJoin (becRateOneEncoder m (fun i => x (Fin.cons false i)))
        (becRateOneEncoder m (fun i => x (Fin.cons true i)))
    rw [ih, ih]

private def expandMessage : {m : ℕ} → (c : PrunedCircuit m) → BecMessage c → BecMessage (becExpandedSC c)
  | _, .zero m, _ => fullZeroMessage m
  | _, .wires m, x => fullOneMessage m x
  | _, .mixed left right, x => (expandMessage left x.1, expandMessage right x.2)

private theorem expandedSC_encodeMessage {m : ℕ} (c : PrunedCircuit m) (x : BecMessage c) :
    becEncodeMessage (becExpandedSC c) (expandMessage c x) = becEncodeMessage c x := by
  induction c with
  | zero m => exact encode_fullZero m
  | wires m => exact encode_fullOne m x
  | mixed left right ihL ihR => simp only [becExpandedSC, expandMessage, becEncodeMessage, ihL, ihR]

/-- For the selected subcode, both full SC and SSC have the printed `N τ`
upper bound on their conditional block error for every transmitted codeword. -/
theorem truncatedPrefix_blockError_le {s t : ℕ} (μ : ProbabilityMeasure OverlapLabel) (f : ℝ)
    (x : BecMessage (PrunedCircuit.compile (s + t)
      (truncatedInformation (s := s) (t := t) (mixtureThresholdInformation μ f)))) :
    let c := PrunedCircuit.compile (s + t) (truncatedInformation (s := s) (t := t) (mixtureThresholdInformation μ f))
    fixedBmsBlockError μ c c x ≤ Real.exp ((((s + t : ℕ) : ℝ) - f) * Real.log 2) ∧
      fixedBmsBlockError μ c (becExpandedSC c) x ≤ Real.exp ((((s + t : ℕ) : ℝ) - f) * Real.log 2) := by
  let p : Word (s + t) → Prop := truncatedInformation (mixtureThresholdInformation μ f)
  let c := PrunedCircuit.compile (s + t) p
  let τ := Real.exp (-f * Real.log 2)
  have hτ : 0 ≤ τ := (Real.exp_pos _).le
  have hLeaf (w : Word (s + t)) (hw : c.keeps w) : mixtureOverlap (mixturePath μ w) < τ :=
    truncatedInformation_subset ((PrunedCircuit.keeps_compile _ p w).1 hw)
  have hn : (2 : ℝ) ^ (s + t) * τ = Real.exp ((((s + t : ℕ) : ℝ) - f) * Real.log 2) := by
    dsimp [τ]
    have heq : (2 : ℝ) ^ (s + t) = Real.exp (((s + t : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [heq, ← Real.exp_add]
    congr 1
    ring
  refine ⟨hn ▸ fixedBmsBlockError_le μ c x hτ hLeaf, ?_⟩
  have hCodeword : fixedBmsBlockError μ c (becExpandedSC c) x =
      fixedBmsBlockError μ (becExpandedSC c) (becExpandedSC c) (expandMessage c x) := by
    simp only [fixedBmsBlockError, expandedSC_encodeMessage]
  rw [hCodeword, ← hn]
  exact fixedBmsBlockError_le μ (becExpandedSC c) (expandMessage c x) hτ
    (fun w hw => hLeaf w ((PrunedCircuit.keeps_expanded c w).1 hw))

private theorem becMessageWeight_nonneg {m : ℕ} (c : PrunedCircuit m) : 0 ≤ becMessageWeight c := by
  induction c with
  | zero => norm_num [becMessageWeight]
  | wires m => unfold becMessageWeight; positivity
  | mixed left right ihL ihR => exact mul_nonneg ihL ihR

private theorem becMessageWeight_sum {m : ℕ} (c : PrunedCircuit m) :
    (∑ _ : BecMessage c, becMessageWeight c) = 1 := by
  induction c with
  | zero => simp [becMessageWeight, BecMessage]
  | wires m =>
    have hcard : Fintype.card (ErasureMask m) = 2 ^ Fintype.card (Word m) := by
      rw [Fintype.card_fun, Fintype.card_bool]
    rw [Finset.sum_const, Finset.card_univ]
    change Fintype.card (ErasureMask m) • ((1 / 2 : ℚ) ^ Fintype.card (Word m)) = 1
    rw [hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    norm_num
  | mixed left right ihL ihR =>
    change (∑ _ : BecMessage left × BecMessage right, becMessageWeight left * becMessageWeight right) = 1
    rw [Fintype.sum_prod_type, ← Finset.mul_sum, ihR, mul_one, ihL]

/-- Block error averaged over the independent uniform information bits. -/
noncomputable def uniformBmsBlockError {m : ℕ} (μ : ProbabilityMeasure OverlapLabel)
    (transmit decoder : PrunedCircuit m) : ℝ :=
  ∑ x : BecMessage transmit, (becMessageWeight transmit : ℝ) * fixedBmsBlockError μ transmit decoder x

private theorem uniformBmsBlockError_le_of_fixed_le {m : ℕ} (μ : ProbabilityMeasure OverlapLabel)
    (transmit decoder : PrunedCircuit m) {B : ℝ} (h : ∀ x, fixedBmsBlockError μ transmit decoder x ≤ B) :
    uniformBmsBlockError μ transmit decoder ≤ B := by
  classical
  have hsum : (∑ _ : BecMessage transmit, (becMessageWeight transmit : ℝ)) = 1 := by
    exact_mod_cast becMessageWeight_sum transmit
  calc
    _ ≤ ∑ x : BecMessage transmit, (becMessageWeight transmit : ℝ) * B :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (by exact_mod_cast becMessageWeight_nonneg transmit)
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

theorem truncatedPrefix_uniformBlockError_le {s t : ℕ} (μ : ProbabilityMeasure OverlapLabel) (f : ℝ) :
    let c := PrunedCircuit.compile (s + t) (truncatedInformation (s := s) (t := t) (mixtureThresholdInformation μ f))
    uniformBmsBlockError μ c c ≤ Real.exp ((((s + t : ℕ) : ℝ) - f) * Real.log 2) ∧
      uniformBmsBlockError μ c (becExpandedSC c) ≤ Real.exp ((((s + t : ℕ) : ℝ) - f) * Real.log 2) :=
  ⟨uniformBmsBlockError_le_of_fixed_le _ _ _ fun x => (truncatedPrefix_blockError_le μ f x).1,
    uniformBmsBlockError_le_of_fixed_le _ _ _ fun x => (truncatedPrefix_blockError_le μ f x).2⟩

private theorem uniformBmsBlockError_nonneg {m : ℕ} (μ : ProbabilityMeasure OverlapLabel)
    (transmit decoder : PrunedCircuit m) : 0 ≤ uniformBmsBlockError μ transmit decoder := by
  unfold uniformBmsBlockError fixedBmsBlockError
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (by exact_mod_cast becMessageWeight_nonneg transmit) measureReal_nonneg

noncomputable def truncatedBmsTree (μ : ProbabilityMeasure OverlapLabel) (s t : ℕ) (f : ℝ) : PrunedCircuit (s + t) :=
  PrunedCircuit.compile (s + t) (truncatedInformation (s := s) (t := t) (mixtureThresholdInformation μ f))

theorem truncatedPrefix_blockError_tendsto_zero {C : ℝ} (hC : 0 ≤ C) (μ : ProbabilityMeasure OverlapLabel)
    (f : ℕ → ℝ) (hGrowth : Tendsto (fun m : ℕ => log2 (f m) / m) atTop (𝓝 0))
    (hError : Tendsto (fun m : ℕ => f m - m) atTop atTop) :
    let tree := fun m => truncatedBmsTree μ (truncationDepth C f m) (m - truncationDepth C f m) (f m)
    Tendsto (fun m => uniformBmsBlockError μ (tree m) (tree m)) atTop (𝓝 0) ∧
      Tendsto (fun m => uniformBmsBlockError μ (tree m) (becExpandedSC (tree m))) atTop (𝓝 0) := by
  let tree := fun m => truncatedBmsTree μ (truncationDepth C f m) (m - truncationDepth C f m) (f m)
  have hf : ∀ᶠ m in atTop, 1 ≤ f m := by
    filter_upwards [hError.eventually_ge_atTop 1] with m hm
    linarith only [hm, Nat.cast_nonneg (α := ℝ) m]
  have hs := (truncationDepth_div_tendsto_zero hC f hf hGrowth).2
  have hlim := polarThreshold_error_tendsto_zero f hError
  have hbound : ∀ᶠ m in atTop,
      uniformBmsBlockError μ (tree m) (tree m) ≤ Real.exp (((m : ℝ) - f m) * Real.log 2) ∧
      uniformBmsBlockError μ (tree m) (becExpandedSC (tree m)) ≤ Real.exp (((m : ℝ) - f m) * Real.log 2) := by
    filter_upwards [hs] with m hm
    let s := truncationDepth C f m
    let t := m - s
    have hlen : s + t = m := Nat.add_sub_of_le hm.le
    have hb := truncatedPrefix_uniformBlockError_le (s := s) (t := t) μ (f m)
    have hrexp : Real.exp ((((s + t : ℕ) : ℝ) - f m) * Real.log 2) =
        Real.exp (((m : ℝ) - f m) * Real.log 2) := by rw [hlen]
    exact ⟨hb.1.trans_eq hrexp, hb.2.trans_eq hrexp⟩
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun _ => uniformBmsBlockError_nonneg _ _ _) (hbound.mono fun _ h => h.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun _ => uniformBmsBlockError_nonneg _ _ _) (hbound.mono fun _ h => h.2)⟩

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

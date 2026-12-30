import InfoTheory.Solutions.PolarCodeScalingExponentSupport.TensorEntropy
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.SCError

/-!
# Successive-cancellation polar codes over a general finite BMS channel

This file sets up the operational model used in the paper for an arbitrary
finite-output binary memoryless symmetric channel `W`:

* the tensor encoder `u ↦ u G^{⊗m}` (`polarEncode`) and the channel weight
  `W^N(y | u G^{⊗m})`;
* the synthetic SC likelihood `tensorLikelihood`, which sums over all later
  bits, frozen or not;
* SC decision rules: `IsSCDecision` (follow the strict likelihood comparison,
  arbitrary behaviour on ties) and `IsStandardSC` (in addition, every tie at
  index `t` is decided by a fixed bit `τ t`, independent of the observation);
* the sequential SC estimate and its block error, and the genie-coupled form
  of the block error used in the proofs (`blockError_eq_seq` shows the two
  agree);
* the SC compound rate of a channel family.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap

open InfoTheory.Solutions.PolarCodeScalingExponent
open InfoTheory.Problems.PolarCodeScalingExponent

variable {ℓ m : ℕ}

/-- Observations of a depth-`m` polar block over the channel `W`. -/
abbrev ChannelOutput (W : FiniteBMS) (ℓ m : ℕ) := (Fin m → Fin ℓ) → W.Output

/-- The memoryless channel weight `W^N(y | u G^{⊗ m})`. -/
noncomputable def polarWeight (G : Fin ℓ → Fin ℓ → ZMod 2) (W : FiniteBMS)
    (u : PolarWord ℓ m) (y : ChannelOutput W ℓ m) : ℝ :=
  ∏ j, W.channel.trans (polarEncode ℓ m G u j) (y j)

theorem polarWeight_nonneg (G : Fin ℓ → Fin ℓ → ZMod 2) (W : FiniteBMS)
    (u : PolarWord ℓ m) (y : ChannelOutput W ℓ m) : 0 ≤ polarWeight G W u y :=
  Finset.prod_nonneg fun _ _ => W.channel.nonneg _ _

theorem polarWeight_sum_one (G : Fin ℓ → Fin ℓ → ZMod 2) (W : FiniteBMS)
    (u : PolarWord ℓ m) : ∑ y : ChannelOutput W ℓ m, polarWeight G W u y = 1 := by
  unfold polarWeight
  rw [← Fintype.prod_sum (fun (j : Fin m → Fin ℓ) (y : W.Output) =>
    W.channel.trans (polarEncode ℓ m G u j) y)]
  simp only [DMC.sum_one, Finset.prod_const_one]

/-- A family of SC decision functions: at index `t`, the decision depends on
the observation and on the (decoded) prefix. -/
abbrev Decoder (W : FiniteBMS) (ℓ m : ℕ) :=
  ∀ t : Fin (ℓ ^ m), ChannelOutput W ℓ m → (Fin t.val → ZMod 2) → ZMod 2

/-- Arıkan's plain SC decision: choose the strictly more likely value of the
current bit under the synthetic likelihood; on a tie the decision is
arbitrary (it may depend on the observation and the prefix). -/
def IsSCDecision (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2) (W : FiniteBMS)
    (dec : Decoder W ℓ m) : Prop :=
  ∀ t y pre,
    (tensorLikelihood hℓ G W t y pre 1 < tensorLikelihood hℓ G W t y pre 0 → dec t y pre = 0) ∧
    (tensorLikelihood hℓ G W t y pre 0 < tensorLikelihood hℓ G W t y pre 1 → dec t y pre = 1)

/-- Standard (context-independent) tie-breaking: an SC decision whose ties at
index `t` are always resolved by the same bit `τ t`. -/
def IsStandardSC (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2) (W : FiniteBMS)
    (dec : Decoder W ℓ m) : Prop :=
  IsSCDecision hℓ G W dec ∧ ∃ τ : Fin (ℓ ^ m) → ZMod 2, ∀ t y pre,
    tensorLikelihood hℓ G W t y pre 0 = tensorLikelihood hℓ G W t y pre 1 → dec t y pre = τ t

/-- The SC decoder with fixed tie bits `τ`. -/
noncomputable def standardDecoder (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2) (W : FiniteBMS)
    (τ : Fin (ℓ ^ m) → ZMod 2) : Decoder W ℓ m :=
  fun t y pre =>
    if tensorLikelihood hℓ G W t y pre 1 < tensorLikelihood hℓ G W t y pre 0 then 0
    else if tensorLikelihood hℓ G W t y pre 0 < tensorLikelihood hℓ G W t y pre 1 then 1
    else τ t

theorem standardDecoder_isStandard (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2) (W : FiniteBMS)
    (τ : Fin (ℓ ^ m) → ZMod 2) : IsStandardSC hℓ G W (standardDecoder hℓ G W τ) := by
  refine ⟨fun t y pre => ⟨fun h => by simp [standardDecoder, h], fun h => ?_⟩, τ, fun t y pre h => ?_⟩
  · simp [standardDecoder, h, not_lt_of_gt h]
  · simp [standardDecoder, h]

/-- A standard SC decision is the fixed function of the two likelihoods and `τ t`. -/
theorem IsStandardSC.eq_rule {hℓ : 0 < ℓ} {G : Fin ℓ → Fin ℓ → ZMod 2} {W : FiniteBMS}
    {dec : Decoder W ℓ m} (h : IsStandardSC hℓ G W dec) :
    ∃ τ : Fin (ℓ ^ m) → ZMod 2, dec = standardDecoder hℓ G W τ := by
  obtain ⟨hsc, τ, hτ⟩ := h
  refine ⟨τ, ?_⟩
  funext t y pre
  unfold standardDecoder
  by_cases h₁ : tensorLikelihood hℓ G W t y pre 1 < tensorLikelihood hℓ G W t y pre 0
  · rw [ite_eq_left h₁]; exact (hsc t y pre).1 h₁
  rw [ite_eq_right h₁]
  by_cases h₂ : tensorLikelihood hℓ G W t y pre 0 < tensorLikelihood hℓ G W t y pre 1
  · rw [ite_eq_left h₂]; exact (hsc t y pre).2 h₂
  rw [ite_eq_right h₂]
  exact hτ t y pre (le_antisymm (not_lt.mp h₁) (not_lt.mp h₂))

/-! ## The sequential decoder and its block error -/

/-- The SC estimate of the bit at lexicographic index `t`: frozen bits are set
to `0`, and information bits are decided from the observation and the
previously decoded bits. -/
noncomputable def scEstimate (hℓ : 0 < ℓ) (A : Finset (Fin m → Fin ℓ)) {W : FiniteBMS}
    (dec : Decoder W ℓ m) (y : ChannelOutput W ℓ m) (t : Fin (ℓ ^ m)) : ZMod 2 :=
  if polarIdx ℓ m hℓ t ∈ A then
    dec t y (fun s => scEstimate hℓ A dec y ⟨s.val, s.isLt.trans t.isLt⟩)
  else 0
termination_by t.val
decreasing_by exact s.isLt

theorem scEstimate_eq (hℓ : 0 < ℓ) (A : Finset (Fin m → Fin ℓ)) {W : FiniteBMS}
    (dec : Decoder W ℓ m) (y : ChannelOutput W ℓ m) (t : Fin (ℓ ^ m)) :
    scEstimate hℓ A dec y t =
      if polarIdx ℓ m hℓ t ∈ A then
        dec t y (fun s => scEstimate hℓ A dec y ⟨s.val, s.isLt.trans t.isLt⟩)
      else 0 := by
  rw [scEstimate]

/-- The block-error event of the sequential SC decoder. -/
def SeqError (hℓ : 0 < ℓ) (A : Finset (Fin m → Fin ℓ)) {W : FiniteBMS}
    (dec : Decoder W ℓ m) (u : PolarWord ℓ m) (y : ChannelOutput W ℓ m) : Prop :=
  ∃ t : Fin (ℓ ^ m), scEstimate hℓ A dec y t ≠ u (polarIdx ℓ m hℓ t)

/-- The genie-coupled error event: some information bit is decided wrongly
when the true prefix is supplied. -/
def GenieError (hℓ : 0 < ℓ) (A : Finset (Fin m → Fin ℓ)) {W : FiniteBMS}
    (dec : Decoder W ℓ m) (u : PolarWord ℓ m) (y : ChannelOutput W ℓ m) : Prop :=
  ∃ t : Fin (ℓ ^ m), polarIdx ℓ m hℓ t ∈ A ∧ dec t y (polarPrefix hℓ t u) ≠ u (polarIdx ℓ m hℓ t)

/-- If the estimate is correct before `t`, then at `t` it uses the true prefix. -/
private theorem scEstimate_of_prefix (hℓ : 0 < ℓ) (A : Finset (Fin m → Fin ℓ))
    {W : FiniteBMS} (dec : Decoder W ℓ m) (u : PolarWord ℓ m) (y : ChannelOutput W ℓ m)
    (t : Fin (ℓ ^ m))
    (h : ∀ s : Fin (ℓ ^ m), s < t → scEstimate hℓ A dec y s = u (polarIdx ℓ m hℓ s)) :
    scEstimate hℓ A dec y t =
      if polarIdx ℓ m hℓ t ∈ A then dec t y (polarPrefix hℓ t u) else 0 := by
  rw [scEstimate_eq]
  congr 2
  funext s
  exact h ⟨s.val, s.isLt.trans t.isLt⟩ s.isLt

/-- For zero-frozen words, the sequential decoder errs exactly when the
genie-coupled decoder errs. -/
theorem seqError_iff_genieError (hℓ : 0 < ℓ) (A : Finset (Fin m → Fin ℓ)) {W : FiniteBMS}
    (dec : Decoder W ℓ m) (u : PolarWord ℓ m) (hu : u ∈ codeWords A)
    (y : ChannelOutput W ℓ m) :
    SeqError hℓ A dec u y ↔ GenieError hℓ A dec u y := by
  classical
  have hfrozen := mem_codeWords.mp hu
  constructor
  · rintro ⟨t₀, ht₀⟩
    -- the first wrong estimate
    let S := Finset.univ.filter fun t : Fin (ℓ ^ m) =>
      scEstimate hℓ A dec y t ≠ u (polarIdx ℓ m hℓ t)
    have hne : S.Nonempty := ⟨t₀, by simp [S, ht₀]⟩
    let t := S.min' hne
    have htS : t ∈ S := S.min'_mem hne
    have hmin : ∀ s, s < t → scEstimate hℓ A dec y s = u (polarIdx ℓ m hℓ s) := by
      intro s hs
      by_contra hc
      exact absurd (S.min'_le s (by simp [S, hc])) (not_le.mpr hs)
    have hwrong : scEstimate hℓ A dec y t ≠ u (polarIdx ℓ m hℓ t) := by
      simpa [S] using htS
    rw [scEstimate_of_prefix hℓ A dec u y t hmin] at hwrong
    by_cases hA : polarIdx ℓ m hℓ t ∈ A
    · exact ⟨t, hA, by simpa [hA] using hwrong⟩
    · exact (hwrong (by rw [ite_eq_right hA, hfrozen _ hA])).elim
  · rintro ⟨t₀, hA₀, ht₀⟩
    let S := Finset.univ.filter fun t : Fin (ℓ ^ m) =>
      polarIdx ℓ m hℓ t ∈ A ∧ dec t y (polarPrefix hℓ t u) ≠ u (polarIdx ℓ m hℓ t)
    have hne : S.Nonempty := ⟨t₀, by simp [S, hA₀, ht₀]⟩
    let t := S.min' hne
    have htS : t ∈ S := S.min'_mem hne
    have hgood : ∀ n : ℕ, ∀ s : Fin (ℓ ^ m), s.val = n → s < t →
        scEstimate hℓ A dec y s = u (polarIdx ℓ m hℓ s) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro s hsn hst
        have hprev : ∀ r : Fin (ℓ ^ m), r < s →
            scEstimate hℓ A dec y r = u (polarIdx ℓ m hℓ r) :=
          fun r hr => ih r.val (by rw [← hsn]; exact hr) r rfl (hr.trans hst)
        rw [scEstimate_of_prefix hℓ A dec u y s hprev]
        by_cases hA : polarIdx ℓ m hℓ s ∈ A
        · rw [ite_eq_left hA]
          by_contra hc
          exact absurd (S.min'_le s (by simp [S, hA, hc])) (not_le.mpr hst)
        · rw [ite_eq_right hA, hfrozen _ hA]
    have hcorrect : ∀ s : Fin (ℓ ^ m), s < t →
        scEstimate hℓ A dec y s = u (polarIdx ℓ m hℓ s) :=
      fun s hs => hgood s.val s rfl hs
    have htS' : polarIdx ℓ m hℓ t ∈ A ∧ dec t y (polarPrefix hℓ t u) ≠ u (polarIdx ℓ m hℓ t) := by
      simpa [S] using htS
    refine ⟨t, ?_⟩
    rw [scEstimate_of_prefix hℓ A dec u y t hcorrect, ite_eq_left htS'.1]
    exact htS'.2

open Classical in
/-- The block error probability of the sequential SC decoder, for a uniform
message on the information set and zero frozen bits. -/
noncomputable def seqBlockError (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (A : Finset (Fin m → Fin ℓ)) (W : FiniteBMS) (dec : Decoder W ℓ m) : ℝ :=
  (1 / ((2 ^ A.card : ℕ) : ℝ)) *
    ∑ u ∈ codeWords A, ∑ y : ChannelOutput W ℓ m,
      if SeqError hℓ A dec u y then polarWeight G W u y else 0

open Classical in
/-- The genie-coupled form of the block error used in the proofs. -/
noncomputable def blockError (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (A : Finset (Fin m → Fin ℓ)) (W : FiniteBMS) (dec : Decoder W ℓ m) : ℝ :=
  (1 / ((2 ^ A.card : ℕ) : ℝ)) *
    ∑ u ∈ codeWords A, ∑ y : ChannelOutput W ℓ m,
      if GenieError hℓ A dec u y then polarWeight G W u y else 0

theorem seqBlockError_eq_blockError (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (A : Finset (Fin m → Fin ℓ)) (W : FiniteBMS) (dec : Decoder W ℓ m) :
    seqBlockError hℓ G A W dec = blockError hℓ G A W dec := by
  classical
  unfold seqBlockError blockError
  congr 1
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun y _ => ?_
  exact if_congr (seqError_iff_genieError hℓ A dec u hu y) rfl rfl

theorem blockError_nonneg (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (A : Finset (Fin m → Fin ℓ)) (W : FiniteBMS) (dec : Decoder W ℓ m) :
    0 ≤ blockError hℓ G A W dec := by
  classical
  unfold blockError
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun y _ => ?_)
  split_ifs
  · exact polarWeight_nonneg G W u y
  · exact le_rfl

/-! ## The SC compound rate -/

/-- Decoders designed for the channel in use, the depth and the information set. -/
abbrev DecoderFamily (ℓ : ℕ) :=
  (W : FiniteBMS) → (m : ℕ) → Finset (Fin m → Fin ℓ) → Decoder W ℓ m

/-- The SC block error of a decoder family. -/
noncomputable def scError (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2) (D : DecoderFamily ℓ)
    (W : FiniteBMS) (m : ℕ) (A : Finset (Fin m → Fin ℓ)) : ℝ :=
  seqBlockError hℓ G A W (D W m A)

/-- Rate `R` is achievable uniformly over the family `F`: there are
channel-independent information sets of size at least `R ℓ^m` whose block
error tends to zero uniformly over `F`. -/
def CompoundAchievable (ℓ : ℕ) (F : Set FiniteBMS)
    (Pe : FiniteBMS → (m : ℕ) → Finset (Fin m → Fin ℓ) → ℝ) (R : ℝ) : Prop :=
  ∃ A : (m : ℕ) → Finset (Fin m → Fin ℓ), (∀ m, R * (ℓ : ℝ) ^ m ≤ (A m).card) ∧
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m, M ≤ m → ∀ W ∈ F, Pe W m (A m) ≤ ε

/-- The SC compound rate: the supremum of the uniformly achievable rates. -/
noncomputable def compoundRate (ℓ : ℕ) (F : Set FiniteBMS)
    (Pe : FiniteBMS → (m : ℕ) → Finset (Fin m → Fin ℓ) → ℝ) : ℝ :=
  sSup {R : ℝ | 0 ≤ R ∧ CompoundAchievable ℓ F Pe R}

theorem compoundAchievable_le_one {ℓ : ℕ} {F : Set FiniteBMS}
    {Pe : FiniteBMS → (m : ℕ) → Finset (Fin m → Fin ℓ) → ℝ} {R : ℝ}
    (h : CompoundAchievable ℓ F Pe R) : R ≤ 1 := by
  obtain ⟨A, hA, -⟩ := h
  have h0 := hA 0
  have hc : ((A 0).card : ℝ) ≤ 1 := by
    have : (A 0).card ≤ Fintype.card (Fin 0 → Fin ℓ) := Finset.card_le_univ _
    simpa using (show ((A 0).card : ℝ) ≤ (Fintype.card (Fin 0 → Fin ℓ) : ℝ) by exact_mod_cast this)
  simp only [pow_zero, mul_one] at h0
  linarith

/-- The zero rate is always achievable when the empty code has zero error. -/
theorem compoundAchievable_zero {ℓ : ℕ} {F : Set FiniteBMS}
    {Pe : FiniteBMS → (m : ℕ) → Finset (Fin m → Fin ℓ) → ℝ}
    (h : ∀ W m, Pe W m ∅ ≤ 0) : CompoundAchievable ℓ F Pe 0 :=
  ⟨fun _ => ∅, fun m => by simp, fun ε hε => ⟨0, fun m _ W _ => (h W m).trans hε.le⟩⟩

theorem compoundRate_le {ℓ : ℕ} {F : Set FiniteBMS}
    {Pe : FiniteBMS → (m : ℕ) → Finset (Fin m → Fin ℓ) → ℝ} {B : ℝ}
    (h0 : ∀ W m, Pe W m ∅ ≤ 0)
    (h : ∀ R, 0 ≤ R → CompoundAchievable ℓ F Pe R → R ≤ B) : compoundRate ℓ F Pe ≤ B :=
  csSup_le ⟨0, le_rfl, compoundAchievable_zero h0⟩ fun R hR => h R hR.1 hR.2

theorem le_compoundRate {ℓ : ℕ} {F : Set FiniteBMS}
    {Pe : FiniteBMS → (m : ℕ) → Finset (Fin m → Fin ℓ) → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (h : CompoundAchievable ℓ F Pe R) : R ≤ compoundRate ℓ F Pe :=
  le_csSup ⟨1, fun _ hS => compoundAchievable_le_one hS.2⟩ ⟨hR, h⟩

theorem seqBlockError_empty (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2) (W : FiniteBMS)
    (dec : Decoder W ℓ m) : seqBlockError hℓ G ∅ W dec = 0 := by
  classical
  rw [seqBlockError_eq_blockError]
  unfold blockError
  simp [GenieError]

end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap

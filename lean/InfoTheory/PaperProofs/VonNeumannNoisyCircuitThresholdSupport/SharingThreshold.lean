import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.SharedRoots
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.SlopeEquivalence

/-!
# Subpolynomial Gate Sharing (Theorem 8)

`sharing_lower_bound_at_sixth`, `sharing_lower_bound_above_sixth`: a three-input circuit that computes `n`-bit
parity with margin `ε` has at least the stated number of shared gates in its output cone.
`subpolynomial_sharing_threshold`: the noise threshold of circuits with `n^{o(1)}` shared gates is exactly `1/6`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-- `C` computes parity with margin `ε` at noise `δ`. -/
def ComputesParity {n G : ℕ} (C : BoolCircuit n 3 G) (δ ε : ℝ) : Prop :=
  ∀ x : Fin n → Bool, |circuitOutputProb C δ x - (if parityFn x then (1 : ℝ) else 0)| ≤ 1 / 2 - ε

lemma parity_gap {n G : ℕ} {C : BoolCircuit n 3 G} {δ ε : ℝ} (hε : 0 < ε) (hC : ComputesParity C δ ε)
    (x : Fin n → Bool) (i : Fin n) :
    4 * ε ^ 2 ≤ (circuitOutputProb C δ x - circuitOutputProb C δ (flipInput x i)) ^ 2 := by
  have h0 := hC x
  have h1 := hC (flipInput x i)
  rw [parityFn_flipInput] at h1
  rw [abs_le] at h0 h1
  cases hp : parityFn x
  · simp only [hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h0 h1
    nlinarith [h0.2, h1.1]
  · simp only [hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at h0 h1
    nlinarith [h0.1, h1.2]

/-- A circuit whose output wire is a primary input does not compute parity of two or more bits. -/
lemma output_is_gate {n G : ℕ} (hn : 2 ≤ n) {C : BoolCircuit n 3 G} {δ ε : ℝ} (hε : 0 < ε)
    (hC : ComputesParity C δ ε) : ∃ o : Fin G, C.outWire = gw o := by
  rcases wire_cases C.outWire with ⟨k, hk⟩ | h
  · exfalso
    obtain ⟨i, hi⟩ : ∃ i : Fin n, i ≠ k := by
      by_cases h : k = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h]; simp⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm h⟩
    have hg := parity_gap hε hC (fun _ => false) i
    have he : ∀ x, circuitOutputProb C δ x = if x k then 1 else 0 := by
      intro x
      rw [circuitOutputProb_eq]
      have h2 : ∀ e : Fin G → Bool, evalWire C x e C.outWire.1 C.outWire.2 = x k := by
        intro e
        have h3 : evalWire C x e C.outWire.1 C.outWire.2 = wv C x e C.outWire := rfl
        rw [h3, hk, wv_prim]
      simp only [h2]
      rw [← Finset.sum_mul, sum_pwt (nwt_sum δ (G := G)), one_mul]
    have hf : flipInput (fun _ : Fin n => false) i k = false := by unfold flipInput; simp [Ne.symm hi]
    rw [he, he, hf] at hg
    simp at hg
    nlinarith
  · exact h

/-- Roots of a circuit whose output gate is `o`. -/
lemma parity_transcript {n G : ℕ} (hn : 2 ≤ n) {C : BoolCircuit n 3 G} {δ ε : ℝ} (h0 : 1 / 6 ≤ δ) (h1 : δ < 1 / 2)
    (hε : 0 < ε) (hC : ComputesParity C δ ε) :
    ∃ d : Fin ((sharedGates C).card + 1) → Fin n → ℕ, (∀ v i, 1 ≤ d v i) ∧
      (∀ v ℓ, (Finset.univ.filter fun i : Fin n => d v i ≤ ℓ).card ≤ 3 ^ ℓ) ∧
      ∀ i : Fin n, 4 * ε ^ 2 ≤ ∑ v, contrastSeq δ (d v i) ^ 2 := by
  classical
  obtain ⟨o, ho⟩ := output_is_gate hn hε hC
  have hoS : o ∉ sharedGates C := by
    intro h
    have h2 := (Finset.mem_filter.mp h).2.2
    have h3 : coneReaders C o = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      rintro b - ⟨hb, j, hj⟩
      have h4 : ProperAnc C o b := Relation.TransGen.single (isDirect_iff.mpr ⟨j, hj⟩)
      rw [ho, ancW_gate] at hb
      rcases hb with rfl | hb
      · exact not_properAnc_self _ h4
      · exact not_properAnc_self _ (h4.trans hb)
    rw [h3] at h2; simp at h2
  set R := insert o (sharedGates C) with hR
  have hcard : R.card = (sharedGates C).card + 1 := Finset.card_insert_of_notMem hoS
  have hcone : ∀ v ∈ R, AncW C v C.outWire := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact Or.inl ho
    · exact (Finset.mem_filter.mp hv).2.1
  let f := (R.equivFinOfCardEq hcard).symm
  refine ⟨fun v i => rdepth C R (f v).1 i, fun v i => rdepth_pos C R _ i, fun v ℓ => rdepth_tree C R _ ℓ, fun i => ?_⟩
  refine (parity_gap hε hC (fun _ => false) i).trans
    ((transcript_bound h0 h1 (Finset.subset_insert _ _) hcone ho (Finset.mem_insert_self _ _) _ i).trans (le_of_eq ?_))
  rw [f.sum_comp (fun v : R => contrastSeq δ (rdepth C R v.1 i) ^ 2)]
  exact (Finset.sum_coe_sort R (fun v => contrastSeq δ (rdepth C R v i) ^ 2)).symm

/-- **Theorem 8(1).** -/
theorem sharing_lower_bound_at_sixth {n G : ℕ} (hn : 2 ≤ n) (C : BoolCircuit n 3 G) {ε : ℝ} (hε : 0 < ε)
    (hC : ComputesParity C (1 / 6) ε) : ε ^ 2 * (1 + Real.log n) ≤ ((sharedGates C).card : ℝ) + 1 := by
  obtain ⟨d, hd1, htree, hm⟩ := parity_transcript hn (by norm_num) (by norm_num) hε hC
  exact subpoly_sharing_at_sixth hn hε d hd1 htree hm

private lemma half_inv_sqrt3 : 1 / (2 * Real.sqrt 3) = Real.sqrt 3 / 6 := by
  have h : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h0 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp
  nlinarith

/-- Exponent `α = -log₃((3/2)(1-2δ))` of Theorem 8(2). -/
noncomputable def shareExp (δ : ℝ) : ℝ := -(Real.log ((3 / 2) * (1 - 2 * δ))) / Real.log 3

lemma shareExp_mem {δ : ℝ} (h0 : 1 / 6 < δ) (h1 : δ < 1 / 2 - 1 / (2 * Real.sqrt 3)) :
    0 < shareExp δ ∧ shareExp δ < 1 / 2 := by
  have h3 : 0 < Real.sqrt 3 := by positivity
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have e1 : 1 / (2 * Real.sqrt 3) = Real.sqrt 3 / 6 := half_inv_sqrt3
  rw [e1] at h1
  have hr0 : 0 < (3 / 2 : ℝ) * (1 - 2 * δ) := by linarith
  constructor
  · exact div_pos (neg_pos.mpr (Real.log_neg hr0 (by linarith))) hl3
  · unfold shareExp
    rw [div_lt_iff₀ hl3]
    have h4 : Real.log (Real.sqrt 3 / 2) < Real.log ((3 / 2) * (1 - 2 * δ)) :=
      Real.log_lt_log (by positivity) (by linarith)
    have h5 : Real.log (Real.sqrt 3 / 2) = Real.log 3 / 2 - Real.log 2 := by
      rw [Real.log_div h3.ne' (by norm_num), Real.log_sqrt (by norm_num)]
    have h6 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    linarith

/-- **Theorem 8(2).** -/
theorem sharing_lower_bound_above_sixth {n G : ℕ} (hn : 2 ≤ n) (C : BoolCircuit n 3 G) {δ ε : ℝ}
    (h0 : 1 / 6 < δ) (h1 : δ < 1 / 2 - 1 / (2 * Real.sqrt 3)) (hε : 0 < ε) (hC : ComputesParity C δ ε) :
    (0 < shareExp δ ∧ shareExp δ < 1 / 2) ∧
      4 * (1 - 2 * shareExp δ) * ε ^ 2 * (n : ℝ) ^ (2 * shareExp δ) ≤ ((sharedGates C).card : ℝ) + 1 := by
  have hα := shareExp_mem h0 h1
  have h2 : δ < 1 / 2 := by
    have : 0 < 1 / (2 * Real.sqrt 3) := by positivity
    linarith
  obtain ⟨d, hd1, htree, hm⟩ := parity_transcript hn h0.le h2 hε hC
  exact ⟨hα, subpoly_sharing_gt_sixth hn h0 h2 hα.2 d hd1 htree hm⟩

/-! ## The threshold with subpolynomial sharing -/

/-- Reliable computation of all Boolean functions by three-input circuits with at most `S n` shared gates. -/
def ReliableWithSharing (S : ℕ → ℕ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ δ < 1 / 2 ∧ ∃ ε₀ > 0, ∀ n : ℕ, 1 ≤ n → ∀ f : (Fin n → Bool) → Bool,
    ∃ (G : ℕ) (C : BoolCircuit n 3 G), (sharedGates C).card ≤ S n ∧
      ∀ x, |circuitOutputProb C δ x - (if f x then (1 : ℝ) else 0)| ≤ 1 / 2 - ε₀

/-- `S = n^{o(1)}`. -/
def Subpolynomial (S : ℕ → ℕ) : Prop := ∀ τ : ℝ, 0 < τ → ∀ᶠ n : ℕ in Filter.atTop, (S n : ℝ) ≤ (n : ℝ) ^ τ

/-- A formula has no shared gates. -/
lemma sharedGates_of_tree {n G : ℕ} {C : BoolCircuit n 3 G} (h : TreeOut C (fun _ : Fin 1 => C.outWire)) :
    sharedGates C = ∅ := by
  classical
  apply Finset.filter_eq_empty_iff.mpr
  rintro g - ⟨-, hg⟩
  have h1 := h g
  have h2 : (coneReaders C g).card ≤ fanout C (gw g) := by
    unfold fanout
    apply Finset.card_le_card
    intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.2⟩
  omega

/-- For `δ < 1/6` noisy three-input formulas are reliable (Hajek--Weller achievability). -/
theorem formula_achievability {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1 / 6) (S : ℕ → ℕ) : ReliableWithSharing S δ := by
  obtain ⟨D, g, hg⟩ := maj_amplifier True h1
  obtain ⟨ε, hε, h⟩ := reliable_of_amplifier h0 (by linarith) hg
  refine ⟨h0, by linarith, ε, hε, fun n hn f => ?_⟩
  obtain ⟨G, C, hT, hC⟩ := h n hn f
  exact ⟨G, C, by rw [sharedGates_of_tree (hT trivial)]; simp, hC⟩

/-- **Theorem 8, threshold.** For every subpolynomial sharing budget, including formulas (`S = 0`), the noise
threshold is exactly `1/6`. -/
theorem subpolynomial_sharing_threshold {S : ℕ → ℕ} (hS : Subpolynomial S) :
    sSup {δ : ℝ | ReliableWithSharing S δ} = 1 / 6 := by
  have hbdd : BddAbove {δ : ℝ | ReliableWithSharing S δ} := ⟨1 / 2, fun _ h => h.2.1.le⟩
  apply le_antisymm
  · refine csSup_le ⟨0, formula_achievability le_rfl (by norm_num) S⟩ fun δ hδ => ?_
    by_contra hcon
    push Not at hcon
    obtain ⟨h0, h1, ε, hε, h⟩ := hδ
    -- at and above the Evans-Schulman value every circuit has slope at most one
    have hrel : IsReliablyComputable 3 δ := ⟨h0, h1, ε, hε, fun n hn f => by
      obtain ⟨G, C, -, hC⟩ := h n hn f; exact ⟨G, C, hC⟩⟩
    have hES : δ < 1 / 2 - 1 / (2 * Real.sqrt 3) := by
      by_contra hge
      push Not at hge
      obtain ⟨n, G, C, hC⟩ := (slope_equivalence h0 h1).2.mp hrel
      have := (abs_le.mp (es_l2_slope C hge h1)).2
      linarith
    obtain ⟨ha0, ha1⟩ := shareExp_mem hcon hES
    set α := shareExp δ with hα
    set c := 4 * (1 - 2 * α) * ε ^ 2 with hc
    have hc0 : 0 < c := by
      have : 0 < 1 - 2 * α := by linarith
      positivity
    have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ α) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop ha0).comp tendsto_natCast_atTop_atTop
    obtain ⟨n, ⟨⟨hn1, hn2⟩, hn3⟩⟩ := (((hS α ha0).and (ht.eventually_gt_atTop (2 / c + 1))).and
      (Filter.eventually_ge_atTop 2)).exists
    obtain ⟨G, C, hs, hC⟩ := h n (by omega) parityFn
    have hb := (sharing_lower_bound_above_sixth hn3 C hcon hES hε hC).2
    have hpow : (n : ℝ) ^ (2 * α) = (n : ℝ) ^ α * (n : ℝ) ^ α := by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    rw [← hα, ← hc, hpow] at hb
    have hs' : ((sharedGates C).card : ℝ) ≤ S n := by exact_mod_cast hs
    set z := (n : ℝ) ^ α with hz
    have hz1 : 1 < z := by have : 0 < 2 / c := by positivity
                           linarith
    have h7 : 2 < c * z := by
      have := mul_lt_mul_of_pos_left hn2 hc0
      rw [mul_add, mul_one, mul_div_cancel₀ _ hc0.ne'] at this; linarith
    have h8 : 2 * z < c * z * z := mul_lt_mul_of_pos_right h7 (by linarith)
    have h9 : c * (z * z) = c * z * z := by ring
    rw [h9] at hb; linarith
  · apply le_of_forall_lt
    intro a ha
    have h : ReliableWithSharing S (max 0 ((a + 1 / 6) / 2)) :=
      formula_achievability (le_max_left _ _) (max_lt (by norm_num) (by linarith)) S
    refine lt_of_lt_of_le ?_ (le_csSup hbdd h)
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.CertsK3

/-!
# Unlayered Converses for Two- and Three-Input Circuits

* `k2_unlayered_converse`: every two-input circuit, `δ ≥ 3473/25000`.
* `k3_unlayered_converse`: three-input circuits over the `13` classes other than `f_25`, and
  weak-input-skip-free circuits over all gates, `δ ≥ 16429/78125`.
* `k3_sparse_converse`: arbitrary three-input circuits, with an additive charge per exceptional gate.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-! ## Two-input circuits -/

lemma k2Split_δ : k2Split.δ = 3473 / 25000 := by
  norm_num [NoiseSplit.δ, k2Split, ratSplit]

lemma invariant_allCircuits (K : ℕ) : InvariantUnderGateFlip (allCircuits K) :=
  fun _ _ _ _ _ => trivial

/-- **Unrestricted two-input circuits.** -/
theorem k2_unlayered_converse :
    (∀ (n G : ℕ) (C : BoolCircuit n 2 G) (δ : ℝ), 3473 / 25000 ≤ δ → δ < 1 / 2 →
      ∀ x : Fin n → Bool, squaredSensitivity C δ x ≤ 4 * Real.log 2) ∧
    noisyCircuitThreshold 2 ≤ 3473 / 25000 := by
  have h := sens_and_threshold (invariant_allCircuits 2) k2Split
    (by norm_num [k2Split, ratSplit]) (by norm_num [k2Split, ratSplit]) (M := 4 * Real.log 2)
    (fun n G C _ x => by
      have h1 := sqSens_core k2Split (by norm_num)
        (by norm_num [NoiseSplit.η₂, k2Split, ratSplit])
        (by norm_num [NoiseSplit.η₁, NoiseSplit.η₂, k2Split, ratSplit])
        (by norm_num [NoiseSplit.η₁, NoiseSplit.η₂, k2Split, ratSplit]) C (fun v hv => by
          obtain ⟨j, g, hg, hH⟩ := exists_high_parent C v hv
          refine ⟨{j}, fun _ => g, fun i hi => ?_, fun _ _ => hH, k2_localCert _ j⟩
          rw [Finset.mem_singleton.mp hi]; exact hg) x
      refine h1.trans (le_of_eq ?_); push_cast; ring)
  rw [k2Split_δ, noisyCircuitThresholdIn_all] at h
  exact ⟨fun n G C δ h1 h2 x => h.1 n G C trivial δ h1 h2 x, h.2⟩

/-- The bound `3473/25000` lies strictly below the Evans--Schulman value. -/
theorem k2_bound_lt_evansSchulman : (3473 / 25000 : ℝ) < 1 / 2 - 1 / (2 * Real.sqrt 2) := by
  have h2 : (1.41421 : ℝ) < Real.sqrt 2 := by
    rw [show (1.41421 : ℝ) = Real.sqrt (1.41421 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3 : 1 / (2 * Real.sqrt 2) < 1 / (2 * 1.41421) :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  refine lt_of_lt_of_le ?_ (sub_le_sub_left h3.le _)
  norm_num

/-! ## Three-input circuits: weak slots and exceptional gates -/

/-- Number of inputs at which `φ` is sensitive to slot `j`. -/
def slotSens (φ : (Fin 3 → Bool) → Bool) (j : Fin 3) : ℕ :=
  (Finset.univ.filter (fun i : Fin (2 ^ 3) =>
    φ (vecOf 3 i) ≠ φ (fun k => xor (vecOf 3 i k) (decide (k = j))))).card

lemma slotSens_f25 : ∀ (p : Fin 6) (a₀ a₁ a₂ b : Bool) (j : Fin 3),
    slotSens (npnGate f25Fn (perm3 p) ![a₀, a₁, a₂] b) j = if j = perm3 p 2 then 2 else 6 := by
  decide +kernel

lemma perm3_surj (σ : Equiv.Perm (Fin 3)) : ∃ p, perm3 p = σ := by revert σ; decide +kernel

/-- The weak slot of an `f_25`-type gate is unique. -/
lemma isWeakSlot_unique {φ : (Fin 3 → Bool) → Bool} {j j' : Fin 3} (h : IsWeakSlot φ j)
    (h' : IsWeakSlot φ j') : j = j' := by
  have key : ∀ {i}, IsWeakSlot φ i → slotSens φ i = 2 ∧ ∀ k, k ≠ i → slotSens φ k = 6 := by
    rintro i ⟨σ, a, b, rfl, rfl⟩
    obtain ⟨p, rfl⟩ := perm3_surj σ
    have ha : a = ![a 0, a 1, a 2] := by funext k; fin_cases k <;> rfl
    rw [ha]
    exact ⟨by rw [slotSens_f25, if_pos rfl], fun k hk => by rw [slotSens_f25, if_neg hk]⟩
  by_contra hne
  have h1 := (key h).1
  have h2 := (key h').2 j hne
  omega

lemma isWeakSlot_xor {φ : (Fin 3 → Bool) → Bool} {j : Fin 3} (e : Bool) :
    IsWeakSlot (fun u => xor (φ u) e) j ↔ IsWeakSlot φ j := by
  have key : ∀ {ψ : (Fin 3 → Bool) → Bool}, IsWeakSlot ψ j → IsWeakSlot (fun u => xor (ψ u) e) j := by
    rintro ψ ⟨σ, a, b, rfl, hj⟩
    exact ⟨σ, a, xor b e, by funext u; simp [npnGate, Bool.xor_assoc], hj⟩
  refine ⟨fun h => ?_, key⟩
  have := key h
  simpa [Bool.xor_assoc] using this

/-- Height of the wire feeding slot `j` of gate `v` (primary inputs have height `0`). -/
def slotHeight {n K G : ℕ} (C : BoolCircuit n K G) (v : Fin G) (j : Fin K) : ℕ :=
  wireHeight C (C.inputs v j).1 (by have := (C.inputs v j).2; omega)

lemma slotHeight_gate {n K G : ℕ} {C : BoolCircuit n K G} {v g : Fin G} {j : Fin K}
    (h : pw C v j = gw g) : slotHeight C v j = gateHeight C g := by
  have hval : (C.inputs v j).1 = n + g.1 := congrArg Fin.val h
  simp only [slotHeight, gateHeight, hval]

lemma slotHeight_prim {n K G : ℕ} {C : BoolCircuit n K G} {v : Fin G} {j : Fin K} {k : Fin n}
    (h : pw C v j = primW k) : slotHeight C v j = 0 := by
  have hval : (C.inputs v j).1 = k.1 := congrArg Fin.val h
  unfold slotHeight; rw [wireHeight_primary C _ (by rw [hval]; exact k.2)]

lemma slotHeight_flip {n K G : ℕ} (C : BoolCircuit n K G) (e : Fin G → Bool) (v : Fin G)
    (j : Fin K) : slotHeight (flipGates C e) v j = slotHeight C v j := wireHeight_flipGates C e _ _

lemma gateHeight_flip {n K G : ℕ} (C : BoolCircuit n K G) (e : Fin G → Bool) (v : Fin G) :
    gateHeight (flipGates C e) v = gateHeight C v := wireHeight_flipGates C e _ _

/-- Weak-input-skip-free circuits: no `f_25`-type gate has its weak input one level below while both
strong inputs are at least two levels below. -/
def WeakSkipFree {n G : ℕ} (C : BoolCircuit n 3 G) : Prop :=
  ∀ (v : Fin G) (j : Fin 3), IsWeakSlot (C.gateFn v) j → slotHeight C v j + 1 = gateHeight C v →
    ∃ i, i ≠ j ∧ ¬ slotHeight C v i + 2 ≤ gateHeight C v

/-- The class of weak-input-skip-free circuits over all `256` gates. -/
def weakSkipFreeCircuits : CircuitClass 3 := fun _ _ C => WeakSkipFree C

lemma flipGates_gateFn {n K G : ℕ} (C : BoolCircuit n K G) (e : Fin G → Bool) (v : Fin G) :
    (flipGates C e).gateFn v = fun u => xor (C.gateFn v u) (e v) := rfl

lemma invariant_weakSkipFree : InvariantUnderGateFlip weakSkipFreeCircuits := by
  intro n G C hC e v j hw hH
  rw [flipGates_gateFn, isWeakSlot_xor] at hw
  rw [slotHeight_flip, gateHeight_flip] at hH
  obtain ⟨i, hi, h⟩ := hC v j hw hH
  exact ⟨i, hi, by rw [slotHeight_flip, gateHeight_flip]; exact h⟩

lemma closed_G208 : ClosedUnderOutputNeg 3 G208 := by
  intro φ hφ h
  apply hφ
  have := npnEquiv_output_neg h
  simpa using this

lemma k3Split_δ : k3Split.δ = 16429 / 78125 := by
  norm_num [NoiseSplit.δ, k3Split, ratSplit]

/-- Weak-input-skip-free circuits at `δ₀ = 16429/78125`. -/
lemma sqSens_weakSkipFree {n G : ℕ} (C : BoolCircuit n 3 G) (hC : WeakSkipFree C)
    (x : Fin n → Bool) : squaredSensitivity C k3Split.δ x ≤ 6 * Real.log 2 := by
  have h1 := sqSens_core k3Split (by norm_num)
    (by norm_num [NoiseSplit.η₂, k3Split, ratSplit])
    (by norm_num [NoiseSplit.η₁, NoiseSplit.η₂, k3Split, ratSplit])
    (by norm_num [NoiseSplit.η₁, NoiseSplit.η₂, k3Split, ratSplit]) C (fun v hv => by
      obtain ⟨j, g, hg, hH⟩ := exists_high_parent C v hv
      rcases k3_localCert (C.gateFn v) j with hc | hw
      · refine ⟨{j}, fun _ => g, fun i hi => ?_, fun _ _ => hH, hc⟩
        rw [Finset.mem_singleton.mp hi]; exact hg
      · obtain ⟨i, hij, hi⟩ := hC v j hw (by rw [slotHeight_gate hg]; exact hH)
        have hc : LocalCert k3Split (C.gateFn v) {i} 1 := by
          rcases k3_localCert (C.gateFn v) i with hc | hw'
          · exact hc
          · exact absurd (isWeakSlot_unique hw' hw) hij
        rcases wire_cases (pw C v i) with ⟨k, hk⟩ | ⟨g', hg'⟩
        · rw [slotHeight_prim hk] at hi; omega
        · rw [slotHeight_gate hg'] at hi
          have hlt := height_parent_lt hg'
          have hi' : gateHeight C g' + 1 = gateHeight C v := by omega
          refine ⟨{i}, fun _ => g', fun k hk => ?_, fun _ _ => hi', hc⟩
          rw [Finset.mem_singleton.mp hk]; exact hg') x
  refine h1.trans (le_of_eq ?_); push_cast; ring

/-- **Three-input circuits, part (1).** The bound `6 ln 2` and the threshold bound
`16429/78125` for circuits over the `13` classes other than `f_25`, and for weak-input-skip-free
circuits over all gates. -/
theorem k3_unlayered_converse :
    ((∀ (n G : ℕ) (C : BoolCircuit n 3 G), UsesGates C G208 → ∀ δ : ℝ, 16429 / 78125 ≤ δ →
        δ < 1 / 2 → ∀ x : Fin n → Bool, squaredSensitivity C δ x ≤ 6 * Real.log 2) ∧
      noisyCircuitThresholdIn 3 (circuitsOver G208) ≤ 16429 / 78125) ∧
    ((∀ (n G : ℕ) (C : BoolCircuit n 3 G), WeakSkipFree C → ∀ δ : ℝ, 16429 / 78125 ≤ δ →
        δ < 1 / 2 → ∀ x : Fin n → Bool, squaredSensitivity C δ x ≤ 6 * Real.log 2) ∧
      noisyCircuitThresholdIn 3 weakSkipFreeCircuits ≤ 16429 / 78125) := by
  have hd1 : k3Split.d₁ < 1 / 2 := by norm_num [k3Split, ratSplit]
  have hd2 : k3Split.d₂ < 1 / 2 := by norm_num [k3Split, ratSplit]
  have h208 := sens_and_threshold (invariant_circuitsOver closed_G208) k3Split hd1 hd2
    (M := 6 * Real.log 2) (fun n G C hC x => sqSens_weakSkipFree C
      (fun v j hw _ => absurd (isWeakSlot_npn hw) (hC v)) x)
  have hw := sens_and_threshold invariant_weakSkipFree k3Split hd1 hd2
    (M := 6 * Real.log 2) (fun n G C hC x => sqSens_weakSkipFree C hC x)
  rw [k3Split_δ] at h208 hw
  exact ⟨⟨fun n G C hC δ h1 h2 x => h208.1 n G C hC δ h1 h2 x, h208.2⟩,
    ⟨fun n G C hC δ h1 h2 x => hw.1 n G C hC δ h1 h2 x, hw.2⟩⟩

/-! ## Extra output noise -/

lemma sum_gateWeights {K : ℕ} (F : Finset (Fin K)) (d₂ : ℝ) :
    ∑ e : Fin K → Bool, (∏ j : Fin K, if j ∈ F then (if e j then d₂ else 1 - d₂) else
      (if e j then 0 else 1)) = 1 := by
  rw [← Fintype.prod_sum (fun (j : Fin K) (b : Bool) =>
    if j ∈ F then (if b then d₂ else 1 - d₂) else (if b then 0 else 1))]
  apply Finset.prod_eq_one
  intro j _
  by_cases hj : j ∈ F <;> simp [hj]

/-- Increasing the output noise preserves local certificates (postprocessing by a `BSC`). -/
theorem LocalCert.more_noise {K : ℕ} {s s' : NoiseSplit} {φ : (Fin K → Bool) → Bool}
    {F : Finset (Fin K)} {γ : ℝ} (h : LocalCert s φ F γ) (h2 : s'.d₂ = s.d₂) (h1 : s.d₁ ≤ s'.d₁)
    (hlt : s.d₁ < 1 / 2) : LocalCert s' φ F γ := by
  obtain ⟨α, h0, hs, hc, hT⟩ := h
  refine ⟨α, h0, hs, by unfold NoiseSplit.η₂ at hc ⊢; rw [h2]; exact hc, ?_⟩
  intro X _ Q
  refine le_trans ?_ (hT X Q)
  have hden : 0 < 1 - 2 * s.d₁ := by linarith
  set e := (s'.d₁ - s.d₁) / (1 - 2 * s.d₁) with he
  have he0 : 0 ≤ e := div_nonneg (by linarith) hden.le
  have he1 : e ≤ 1 / 2 := by rw [he, div_le_iff₀ hden]; linarith [s'.h11]
  have hrel : s'.d₁ = s.d₁ + e - 2 * s.d₁ * e := by
    have : e * (1 - 2 * s.d₁) = s'.d₁ - s.d₁ := div_mul_cancel₀ _ hden.ne'
    linarith
  have hjoint : jointWithChannel Q (effectiveGateChannel φ F s'.d₁ s'.d₂ s'.h10 s'.h11' s'.h20 s'.h21') =
      jointWithChannel (jointWithChannel Q
        (effectiveGateChannel φ F s.d₁ s.d₂ s.h10 s.h11' s.h20 s.h21'))
        (bscChannel e he0 (by linarith)) := by
    have hpt : ∀ u, (effectiveGateChannel φ F s'.d₁ s'.d₂ s'.h10 s'.h11' s'.h20 s'.h21' u).pmf true =
        (1 - e) * (effectiveGateChannel φ F s.d₁ s.d₂ s.h10 s.h11' s.h20 s.h21' u).pmf true +
        e * (1 - (effectiveGateChannel φ F s.d₁ s.d₂ s.h10 s.h11' s.h20 s.h21' u).pmf true) := by
      intro u
      simp only [effectiveGateChannel, ProbDist.bernoulli, ↓reduceIte]
      rw [h2]
      have hw := sum_gateWeights F s.d₂
      have : (1 : ℝ) - ∑ e' : Fin K → Bool, (∏ j : Fin K, if j ∈ F then (if e' j then s.d₂ else 1 - s.d₂)
          else (if e' j then 0 else 1)) * (if φ (fun j => xor (u j) (e' j)) then 1 - s.d₁ else s.d₁) =
          ∑ e' : Fin K → Bool, (∏ j : Fin K, if j ∈ F then (if e' j then s.d₂ else 1 - s.d₂)
          else (if e' j then 0 else 1)) * (if φ (fun j => xor (u j) (e' j)) then s.d₁ else 1 - s.d₁) := by
        rw [sub_eq_iff_eq_add, ← Finset.sum_add_distrib]
        refine hw.symm.trans (Finset.sum_congr rfl fun e' _ => ?_)
        rw [← mul_add]
        cases φ (fun j => xor (u j) (e' j)) <;> simp
      rw [this, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro e' _
      rw [hrel]
      cases φ (fun j => xor (u j) (e' j)) <;> simp <;> ring
    have hf : ∀ (P : ProbDist Bool), P.pmf false = 1 - P.pmf true := fun P => by
      have := P.sum_one; rw [Fintype.sum_bool] at this; linarith
    apply probDist_ext; rintro ⟨a, b⟩
    simp only [jointWithChannel, Fintype.sum_bool]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    cases b
    · rw [hf, hpt u, hf (effectiveGateChannel φ F s.d₁ s.d₂ _ _ _ _ u)]
      simp [bscChannel, ProbDist.bernoulli]; ring
    · rw [hpt u, hf (effectiveGateChannel φ F s.d₁ s.d₂ _ _ _ _ u)]
      simp [bscChannel, ProbDist.bernoulli]; ring
  rw [hjoint]
  refine (bsc_kl_sdpi he0 he1 _).trans ?_
  have hnn : 0 ≤ miNats (jointWithChannel Q
      (effectiveGateChannel φ F s.d₁ s.d₂ s.h10 s.h11' s.h20 s.h21')) :=
    mul_nonneg (Real.log_nonneg (by norm_num)) (Bridge.mutualInfo_nonneg _)
  have hle : (1 - 2 * e) ^ 2 ≤ 1 := by nlinarith
  nlinarith

/-- The split `d₂ = 23/125` with total noise `δ ∈ [16429/78125, 1/2]`. -/
noncomputable def k3SplitAt (δ : ℝ) (h0 : 16429 / 78125 ≤ δ) (h1 : δ ≤ 1 / 2) : NoiseSplit where
  d₁ := (1 - (1 - 2 * δ) * (125 / 79)) / 2
  d₂ := 23 / 125
  h10 := by linarith
  h11 := by linarith
  h20 := by norm_num
  h21 := by norm_num

lemma k3SplitAt_δ {δ : ℝ} (h0 : 16429 / 78125 ≤ δ) (h1 : δ ≤ 1 / 2) : (k3SplitAt δ h0 h1).δ = δ := by
  unfold NoiseSplit.δ k3SplitAt; dsimp only; ring

lemma k3SplitAt_η {δ : ℝ} (h0 : 16429 / 78125 ≤ δ) (h1 : δ ≤ 1 / 2) :
    (k3SplitAt δ h0 h1).η₁ * (k3SplitAt δ h0 h1).η₂ = (1 - 2 * δ) ^ 2 := by
  unfold NoiseSplit.η₁ NoiseSplit.η₂ k3SplitAt; dsimp only; ring

lemma k3SplitAt_η₂ {δ : ℝ} (h0 : 16429 / 78125 ≤ δ) (h1 : δ ≤ 1 / 2) :
    (k3SplitAt δ h0 h1).η₂ = 6241 / 15625 := by
  unfold NoiseSplit.η₂ k3SplitAt; norm_num

lemma k3_localCert_at {δ : ℝ} (h0 : 16429 / 78125 ≤ δ) (h1 : δ ≤ 1 / 2)
    (φ : (Fin 3 → Bool) → Bool) (j : Fin 3) :
    LocalCert (k3SplitAt δ h0 h1) φ {j} 1 ∨ IsWeakSlot φ j := by
  rcases k3_localCert φ j with h | h
  · left
    refine h.more_noise ?_ ?_ ?_
    · norm_num [k3SplitAt, k3Split, ratSplit]
    · norm_num [k3SplitAt, k3Split, ratSplit]; linarith
    · norm_num [k3Split, ratSplit]
  · exact Or.inr h

/-! ## Exceptional gates -/

/-- An exceptional gate: `f_25`-type, three distinct noisy parents, the weak parent uniquely
highest. -/
def Exceptional {n G : ℕ} (C : BoolCircuit n 3 G) (v : Fin G) : Prop :=
  ∃ j, IsWeakSlot (C.gateFn v) j ∧ Function.Injective (pw C v) ∧ (∀ i, ∃ g, pw C v i = gw g) ∧
    ∀ i, i ≠ j → slotHeight C v i < slotHeight C v j

/-- The number of exceptional gates in the ancestor cone of the output. -/
noncomputable def exceptionalCount {n G : ℕ} (C : BoolCircuit n 3 G) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v : Fin G => Exceptional C v ∧ AncW C v C.outWire)).card

/-- What remains after all cost-free rules at a top gate: an exceptional gate whose weak parent is
fresh and which has no repeated or observed parent. -/
structure Stuck {n G : ℕ} (C : BoolCircuit n 3 G) (σ : FrontierState n G) (v : Fin G) (j : Fin 3)
    (u : Fin 3 → Fin G) : Prop where
  weak : IsWeakSlot (C.gateFn v) j
  notSaved : ¬ SlotSaved C σ v
  wire : ∀ i, pw C v i = gw (u i)
  high : gateHeight C (u j) + 1 = gateHeight C v
  lower : ∀ i, i ≠ j → gateHeight C (u i) < gateHeight C (u j)
  fresh : FreshSlots C σ v {j} u

lemma Stuck.exceptional {n G : ℕ} {C : BoolCircuit n 3 G} {σ : FrontierState n G} {v : Fin G}
    {j : Fin 3} {u : Fin 3 → Fin G} (h : Stuck C σ v j u) : Exceptional C v := by
  refine ⟨j, h.weak, fun i i' he => ?_, fun i => ⟨u i, h.wire i⟩, fun i hi => ?_⟩
  · by_contra hne; exact h.notSaved (Or.inl ⟨i, i', hne, he⟩)
  · rw [slotHeight_gate (h.wire i), slotHeight_gate (h.wire j)]; exact h.lower i hi

/-- **Three-input dichotomy.** With potential weight `η₂/2` on primary inputs, a top gate of `A`
can be peeled at no expected cost unless it is stuck. -/
lemma k3_dichotomy {n G : ℕ} {s : NoiseSplit} {C : BoolCircuit n 3 G} {x : Fin n → Bool} {C₀ : ℝ}
    {E : FrontierState n G → ℝ} {b : ℕ} {σ : FrontierState n G} {v : Fin G}
    (hcert : ∀ (φ : (Fin 3 → Bool) → Bool) (j : Fin 3), LocalCert s φ {j} 1 ∨ IsWeakSlot φ j)
    (hη : 5 / 2 * (s.η₁ * s.η₂) ≤ 1)
    (hE3 : 3 * (s.η₁ * s.η₂) + 2 * (s.η₁ * s.η₂) * s.η₁ ≤ 1 + s.η₁)
    (hC₀ : 0 ≤ C₀) (hE : ConeMono C E) (hb : 2 * 3 < b)
    (hI : FrontierInv C σ) (hv : v ∈ σ.A) (htop : IsTop C σ v)
    (hB : ∀ w ∈ σ.B, gateHeight C w ≠ gateHeight C v) (IH : BelowBound s C x 2 C₀ E b σ) :
    tM s C x σ ≤ C₀ * (pot s 2 σ + E σ) ∨ ∃ j u, Stuck C σ v j u := by
  have hη0 : 0 ≤ s.η₁ * s.η₂ := mul_nonneg s.η₁_nonneg s.η₂_nonneg
  have hE1' : ((3 : ℕ) - 1 : ℝ) * (s.η₁ * s.η₂) ≤ 1 := by push_cast; linarith
  have hE3' : ((3 : ℕ) : ℝ) * (s.η₁ * s.η₂) + (((3 : ℕ) : ℝ) - 1) * (s.η₁ * s.η₂) * s.η₁ ≤ 1 + s.η₁ := by
    push_cast; linarith
  by_cases hs : SlotSaved C σ v
  · left; exact step_E1 (by norm_num) (by norm_num) hC₀ hE hb hI hv htop IH hE1' hs
  by_cases hprim : ∃ (j : Fin 3) (k : Fin n), pw C v j = primW k
  · obtain ⟨j, k, hk⟩ := hprim
    left
    exact step_prim (by norm_num) (by norm_num) hC₀ hE hb hI hv htop IH
      (by push_cast; linarith) hk
  push Not at hprim
  have hgates : ∀ i, ∃ g, pw C v i = gw g := fun i => by
    rcases wire_cases (pw C v i) with ⟨k, hk⟩ | h
    · exact absurd hk (hprim i k)
    · exact h
  choose u hu using hgates
  have h2 : 2 ≤ gateHeight C v := by
    have := gateHeight_pos C (u 0); have := height_parent_lt (hu 0); omega
  obtain ⟨j, g, hg, hH⟩ := exists_high_parent C v h2
  have hgj : g = u j := gw_inj (hg.symm.trans (hu j))
  subst hgj
  have use : ∀ i, gateHeight C (u i) + 1 = gateHeight C v → LocalCert s (C.gateFn v) {i} 1 →
      tM s C x σ ≤ C₀ * (pot s 2 σ + E σ) := fun i hi hc =>
    step_A (by norm_num) (by norm_num) hC₀ hE hb hE1' hE3' hI hv htop hB IH (F := {i}) (u := u)
      (fun k _ => hu k) (fun k hk => by rw [Finset.mem_singleton.mp hk]; exact hi) hc
  rcases hcert (C.gateFn v) j with hc | hw
  · left; exact use j hH hc
  by_cases hstrong : ∃ i, i ≠ j ∧ gateHeight C (u i) + 1 = gateHeight C v
  · obtain ⟨i, hij, hi⟩ := hstrong
    left
    refine use i hi ?_
    rcases hcert (C.gateFn v) i with hc | hw'
    · exact hc
    · exact absurd (isWeakSlot_unique hw' hw) hij
  push Not at hstrong
  rcases fresh_or_shared (F := {j}) (u := u) hv htop hB hs (fun k _ => hu k)
    (fun k hk => by rw [Finset.mem_singleton.mp hk]; exact hH) with hf | ⟨w, hw', hwv, hwH, k, hk, j', hj'⟩
  · right
    refine ⟨j, u, hw, hs, hu, hH, fun i hi => ?_, hf⟩
    have h3 := height_parent_lt (hu i)
    have h4 := hstrong i hi
    omega
  · left
    exact step_shared (by norm_num) (by norm_num) hC₀ hE hb hI hv htop IH hE3' hw' hwv hwH (hu k) hj'

/-- The charge `κ · #{exceptional gates in the ancestor cone of the frontier}`. -/
noncomputable def excCharge {n G : ℕ} (C : BoolCircuit n 3 G) (κ : ℝ) (σ : FrontierState n G) : ℝ := by
  classical
  exact κ * ((Finset.univ.filter (fun v : Fin G => Exceptional C v ∧ InCone C σ v)).card : ℝ)

lemma excCharge_mono {n G : ℕ} (C : BoolCircuit n 3 G) {κ : ℝ} (hκ : 0 ≤ κ) :
    ConeMono C (excCharge C κ) := by
  classical
  intro σ τ h
  unfold excCharge
  apply mul_le_mul_of_nonneg_left _ hκ
  exact_mod_cast Finset.card_le_card (fun v hv => by
    rw [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, hv.2.1, h v hv.2.2⟩)

lemma excCharge_lt {n G : ℕ} (C : BoolCircuit n 3 G) {κ : ℝ} (hκ : 0 ≤ κ) {σ τ : FrontierState n G}
    (h : ∀ g, InCone C τ g → InCone C σ g) {v : Fin G} (hv : Exceptional C v) (h1 : InCone C σ v)
    (h2 : ¬ InCone C τ v) : excCharge C κ τ + κ ≤ excCharge C κ σ := by
  classical
  unfold excCharge
  have hcard : (Finset.univ.filter (fun v : Fin G => Exceptional C v ∧ InCone C τ v)).card + 1 ≤
      (Finset.univ.filter (fun v : Fin G => Exceptional C v ∧ InCone C σ v)).card := by
    rw [← Finset.card_insert_of_notMem (a := v) (by
      rw [Finset.mem_filter]; exact fun hh => h2 hh.2.2)]
    apply Finset.card_le_card
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, h1⟩
    · rw [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.1, h w hw.2.2⟩
  have hcard' : ((Finset.univ.filter (fun v : Fin G => Exceptional C v ∧ InCone C τ v)).card : ℝ) + 1 ≤
      ((Finset.univ.filter (fun v : Fin G => Exceptional C v ∧ InCone C σ v)).card : ℝ) := by
    exact_mod_cast hcard
  nlinarith

/-- Three-input numerics at total noise `δ ∈ [16429/78125, 1/2]`. -/
lemma k3_numerics {δ : ℝ} (h0 : 16429 / 78125 ≤ δ) (h1 : δ ≤ 1 / 2) :
    5 / 2 * ((k3SplitAt δ h0 h1).η₁ * (k3SplitAt δ h0 h1).η₂) ≤ 1 ∧
    3 * ((k3SplitAt δ h0 h1).η₁ * (k3SplitAt δ h0 h1).η₂) +
      2 * ((k3SplitAt δ h0 h1).η₁ * (k3SplitAt δ h0 h1).η₂) * (k3SplitAt δ h0 h1).η₁ ≤
      1 + (k3SplitAt δ h0 h1).η₁ := by
  have hη : (1 - 2 * δ) ^ 2 ≤ (45267 / 78125 : ℝ) ^ 2 := by
    apply pow_le_pow_left₀ (by linarith); linarith
  have hη1 : (k3SplitAt δ h0 h1).η₁ * (k3SplitAt δ h0 h1).η₂ ≤ (45267 / 78125 : ℝ) ^ 2 := by
    rw [k3SplitAt_η]; exact hη
  have h3 := k3SplitAt_η₂ h0 h1
  have h4 := (k3SplitAt δ h0 h1).η₁_nonneg
  set a := (k3SplitAt δ h0 h1).η₁
  set e := a * (k3SplitAt δ h0 h1).η₂ with he
  have hea : e = a * (6241 / 15625) := by rw [he, h3]
  constructor
  · norm_num at hη1 ⊢; linarith
  · have ha : a ≤ (45267 / 78125 : ℝ) ^ 2 * (15625 / 6241) := by
      rw [hea] at hη1; linarith
    rw [hea]
    norm_num at ha ⊢
    nlinarith

/-- **Three-input circuits, part (3), sensitivity bound.** For every circuit and every
`δ ∈ [16429/78125, δ_ES(3)]`,
`∑_i (p_C(δ,x) - p_C(δ,x^{(i)}))² ≤ 4 ln 2 (1 + (3η - 1)/q · B(C))`. -/
theorem k3_sparse_converse {n G : ℕ} (C : BoolCircuit n 3 G) {δ : ℝ} (h0 : 16429 / 78125 ≤ δ)
    (h1 : δ ≤ 1 / 2 - 1 / (2 * Real.sqrt 3)) (x : Fin n → Bool) :
    squaredSensitivity C δ x ≤ 4 * Real.log 2 *
      (1 + (3 * (1 - 2 * δ) ^ 2 - 1) / (6241 / 15625) * (exceptionalCount C : ℝ)) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1' : δ ≤ 1 / 2 := h1.trans (by have := one_div_nonneg.mpr (by positivity : 0 ≤ 2 * Real.sqrt 3); linarith)
  have hκ : 0 ≤ 3 * (1 - 2 * δ) ^ 2 - 1 := by
    have h2 : 1 / Real.sqrt 3 ≤ 1 - 2 * δ := by
      have : 1 / (2 * Real.sqrt 3) * 2 = 1 / Real.sqrt 3 := by field_simp
      linarith
    have h3 : (1 / Real.sqrt 3) ^ 2 ≤ (1 - 2 * δ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h3
    linarith
  set s := k3SplitAt δ h0 h1' with hs
  set κ := 3 * (1 - 2 * δ) ^ 2 - 1 with hκd
  have hηs : s.η₁ * s.η₂ = (1 - 2 * δ) ^ 2 := k3SplitAt_η h0 h1'
  have hη₂ : s.η₂ = 6241 / 15625 := k3SplitAt_η₂ h0 h1'
  obtain ⟨hn1, hn2⟩ := k3_numerics h0 h1'
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  set C₀ : ℝ := 2 * Real.log 2 / s.η₂ with hC₀
  have hq : 0 < s.η₂ := by rw [hη₂]; norm_num
  have hC₀0 : 0 ≤ C₀ := by positivity
  have hEmono := excCharge_mono C hκ
  have hind := peel_induction s C x (m := 2) hC₀0 (le_of_eq (by rw [hC₀]; field_simp))
    (excCharge C κ) hEmono (fun σ => by unfold excCharge; positivity) (b := 7) (by norm_num)
    (fun σ v hI hv htop hB IH => by
      rcases k3_dichotomy (k3_localCert_at h0 h1') hn1 hn2 hC₀0 hEmono (by norm_num) hI hv htop hB IH with
        h | ⟨j, u, hst⟩
      · exact h
      · have hvB : v ∉ σ.B := Finset.disjoint_left.mp hI.1 hv
        obtain ⟨i1, -, i2, -⟩ := frontierInv_peel_A_bsc C hI htop hv rfl
        have b1 := IH (dropSt σ v) (dropSt_mu (K := 3) (by norm_num) hv) i1
        have b2 := IH (openSt C σ v) (openSt_mu (by norm_num) hv) i2
        have hopen := tM_open s C x hv hvB htop.max
        have hvc : InCone C σ v := ⟨v, Finset.mem_union_left _ hv, Or.inl rfl⟩
        have hnot : ∀ τ : FrontierState n G, (∀ w ∈ τ.A ∪ τ.B, w ≠ v ∧ ¬ ProperAnc C v w) →
            ¬ InCone C τ v := by
          rintro τ hτ ⟨w, hw, rfl | hh⟩
          · exact (hτ _ hw).1 rfl
          · exact (hτ w hw).2 hh
        have e1 := excCharge_lt C hκ (dropSt_cone (C := C) (σ := σ) (v := v)) hst.exceptional hvc
          (hnot _ (fun w hw => by
            rcases Finset.mem_union.mp hw with h | h
            · exact ⟨(Finset.mem_erase.mp h).1, htop.max w (Finset.mem_union_left _ (Finset.mem_of_mem_erase h))⟩
            · exact ⟨fun he => hvB (he ▸ h), htop.max w (Finset.mem_union_right _ h)⟩))
        have e2 := excCharge_lt C hκ (openSt_cone (C := C) hv) hst.exceptional hvc
          (hnot _ (fun w hw => by
            rcases Finset.mem_union.mp hw with h | h
            · exact ⟨(Finset.mem_erase.mp h).1, htop.max w (Finset.mem_union_left _ (Finset.mem_of_mem_erase h))⟩
            · rcases Finset.mem_union.mp h with h | h
              · exact ⟨fun he => hvB (he ▸ h), htop.max w (Finset.mem_union_right _ h)⟩
              · obtain ⟨j', hj'⟩ := mem_gateParents.mp h
                have := height_parent_lt hj'
                exact ⟨fun he => by rw [he] at this; omega, fun hh => by
                  have := gateHeight_lt_of_properAnc C hh; omega⟩))
        rw [pot_drop s 2 hv] at b1; rw [pot_open s 2 C hv] at b2
        have hc := open_cost_le (s := s) (C := C) (σ := σ) (v := v) (m := 2) (by norm_num)
        have hη := s.η₁_nonneg; have hη' := s.η₁_le_one
        have b1' : tM s C x (dropSt σ v) ≤ C₀ * (pot s 2 σ - 1 + excCharge C κ σ - κ) :=
          b1.trans (mul_le_mul_of_nonneg_left (by linarith) hC₀0)
        have b2' : tM s C x (openSt C σ v) ≤ C₀ * (pot s 2 σ - 1 + 3 * s.η₂ + excCharge C κ σ - κ) :=
          b2.trans (mul_le_mul_of_nonneg_left (by push_cast at hc; linarith) hC₀0)
        calc _ ≤ _ := hopen
          _ ≤ (1 - s.η₁) * (C₀ * (pot s 2 σ - 1 + excCharge C κ σ - κ)) + s.η₁ *
              (C₀ * (pot s 2 σ - 1 + 3 * s.η₂ + excCharge C κ σ - κ)) :=
              add_le_add (mul_le_mul_of_nonneg_left b1' (by linarith)) (mul_le_mul_of_nonneg_left b2' hη)
          _ = C₀ * (pot s 2 σ + excCharge C κ σ) + C₀ * (3 * (s.η₁ * s.η₂) - 1 - κ) := by ring
          _ = _ := by rw [hηs, hκd]; ring)
  have hB0 : (0 : ℝ) ≤ κ / (6241 / 15625) * (exceptionalCount C : ℝ) :=
    mul_nonneg (div_nonneg hκ (by norm_num)) (Nat.cast_nonneg _)
  have h := sqSens_le_of_tM_all s C x
    (L := 2 * Real.log 2 * (1 + κ / (6241 / 15625) * (exceptionalCount C : ℝ)))
    (by nlinarith) (fun g₀ hg₀ => by
      refine (hind ⟨∅, {g₀}, ∅⟩ (frontierInv_single C g₀)).trans (le_of_eq ?_)
      have hcount : excCharge C κ ⟨∅, {g₀}, ∅⟩ = κ * (exceptionalCount C : ℝ) := by
        classical
        unfold excCharge exceptionalCount
        congr 2
        apply congrArg Finset.card
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_right fun _ => ?_
        rw [hg₀, ancW_gate]
        simp [InCone]
      rw [hcount]
      unfold pot; simp only [Finset.card_empty, Finset.card_singleton]
      rw [hC₀, hη₂]; push_cast; field_simp; ring)
  rw [k3SplitAt_δ h0 h1'] at h
  refine h.trans (le_of_eq ?_); ring

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

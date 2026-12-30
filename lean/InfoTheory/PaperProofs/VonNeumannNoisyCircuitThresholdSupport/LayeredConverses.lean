import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.CertsLayered
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.UnlayeredComplements

/-!
# Strictly Layered Three-Input Converses (Theorems 6 and 7)

`layered_all256_converse`: `sqSens ≤ 18 ln 2` for all `δ ∈ [3707/20000, 1/2)` and all strictly layered
three-input circuits. `layered_maj3_converse`: the same for `MAJ_3`-type gates and
`δ ∈ [3689/20000, 1/2)`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-! ## Two-layer allocation -/

/-- Bucket of a branch, in the order `p₁, p_{3g}, p_{3c}, p₅, p₇, p₉`. -/
def bk : Br → ℕ
  | .inr (_, some _) => 0
  | .inr (_, none) => 1
  | .inl c => 2 + ((if c.1 = none then 1 else 0) + (if c.2.1 = none then 1 else 0) +
      (if c.2.2 = none then 1 else 0))

/-- Number of branches in each bucket. -/
def bkMult : List ℚ := [9, 3, 27, 27, 9, 1]

/-- Bucket weights `s_k`. -/
def bkWt : List ℚ := [39537 / 100000, 30219 / 100000, 1613 / 20000, 13783 / 100000, 1799 / 25000, 3 / 250]

/-- Allocation multiplier of a branch. -/
def lamQ (ρ : ℚ) (i : Br) : ℚ := lk bkWt (bk i) / (lk bkMult (bk i) * brAmp ρ i)

lemma brAmp_cast (ρ : ℚ) (i : Br) : ((brAmp ρ i : ℚ) : ℝ) = brAmp (ρ : ℝ) i := by
  rcases i with ⟨c₀ | c₀, c₁ | c₁, c₂ | c₂⟩ | ⟨j, c | c⟩ <;> simp only [brAmp, grpAmp] <;> push_cast <;> ring

/-- Checked properties of the allocation at noise `d` with two-layer cost at most `c₂`. -/
def LamOk (ρ c₂ : ℚ) : Prop :=
  (∀ i, 1 ≤ lamQ ρ i) ∧ ∑ i, lamQ ρ i * brAmp ρ i = 1 ∧ (∀ i, 0 ≤ brAmp ρ i) ∧
    ∑ i, brAmp ρ i ^ 2 / (lamQ ρ i * brAmp ρ i) * ((brSupp i).card : ℚ) ≤ c₂

instance (ρ c₂ : ℚ) : Decidable (LamOk ρ c₂) := by unfold LamOk; infer_instance

set_option maxRecDepth 8000 in
/-- Two-layer cost `c₂ ≤ 0.982668` at `δ₀ = 3707/20000`. -/
lemma lam6_ok : LamOk (1 - 2 * (3707 / 20000)) (982668 / 1000000) := by decide +kernel

set_option maxRecDepth 8000 in
/-- Two-layer cost `c₂ ≤ 0.995468` at `δ₀ = 3689/20000`. -/
lemma lam7_ok : LamOk (1 - 2 * (3689 / 20000)) (995468 / 1000000) := by decide +kernel

lemma lam_facts {ρ c₂ : ℚ} (h : LamOk ρ c₂) (hc : c₂ ≤ 1) :
    (∀ i, 1 ≤ ((lamQ ρ i : ℚ) : ℝ)) ∧ ∑ i, ((lamQ ρ i : ℚ) : ℝ) * brAmp (ρ : ℝ) i = 1 ∧
      (∀ i, 0 ≤ brAmp (ρ : ℝ) i) ∧
      ∑ i, brAmp (ρ : ℝ) i ^ 2 / (((lamQ ρ i : ℚ) : ℝ) * brAmp (ρ : ℝ) i) * ((brSupp i).card : ℝ) ≤ 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i => by exact_mod_cast h1 i, ?_, fun i => ?_, ?_⟩
  · have := congrArg (fun q : ℚ => (q : ℝ)) h2
    simp only [Rat.cast_sum, Rat.cast_mul, brAmp_cast, Rat.cast_one] at this
    exact this
  · rw [← brAmp_cast]; exact_mod_cast h3 i
  · have h5 : ((∑ i, brAmp ρ i ^ 2 / (lamQ ρ i * brAmp ρ i) * ((brSupp i).card : ℚ) : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (h4.trans hc)
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, brAmp_cast, Rat.cast_natCast,
      Rat.cast_one] at h5
    exact h5

/-! ## Theorem 6 -/

lemma lay6_d₁ : lay6.d₁ = 0 := by simp [lay6, ratSplit]
lemma lay6_d₂ : lay6.d₂ = 3707 / 20000 := by simp [lay6, ratSplit]
lemma lay6_δ : lay6.δ = 3707 / 20000 := by unfold NoiseSplit.δ; rw [lay6_d₁, lay6_d₂]; ring
lemma lay6_η : lay6.η₂ = 39601849 / 100000000 := by unfold NoiseSplit.η₂; rw [lay6_d₂]; norm_num

lemma lay6_params : LayeredParams lay6 (3 / 100) (9891237 / 10000000) (9 * Real.log 2 / lay6.η₂)
    (6293 / 10000 * (1 - (6293 / 10000) ^ 2) / 2)
    ((6293 / 10000) ^ 6 / (1 - 3 * (6293 / 10000 * (1 - (6293 / 10000) ^ 2) / 2)))
    (fun i => ((lamQ (1 - 2 * (3707 / 20000)) i : ℚ) : ℝ)) := by
  have hρ : (1 : ℝ) - 2 * lay6.d₂ = 6293 / 10000 := by rw [lay6_d₂]; norm_num
  have hρ' : (((1 - 2 * (3707 / 20000) : ℚ)) : ℝ) = 6293 / 10000 := by push_cast; norm_num
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  obtain ⟨l1, l2, l3, l4⟩ := lam_facts lam6_ok (by norm_num)
  rw [hρ'] at l2 l3 l4
  have hη := lay6_η
  constructor
  case d1 => exact lay6_d₁
  case C0 => rw [hη]; positivity
  case term => rw [hη]; apply le_of_eq; field_simp
  case lam1 => exact l1
  case lamsum => rw [hρ]; exact l2
  case amp0 => rw [hρ]; exact l3
  case lamcost => rw [hρ]; exact l4
  all_goals first | (rw [hρ]; done) | ((try rw [hρ]); (try rw [hη]); norm_num)

lemma lay6_pairRule : PairRule lay6 (3 / 100) (9 * Real.log 2 / lay6.η₂) Set.univ := by
  have hη := lay6_η
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have key := fun φ j => slice_or_selector lay6_d₁ lay6_andCert (by norm_num) (by norm_num)
    (by rw [hη]; norm_num) (by rw [hη]; norm_num) (by rw [hη]; norm_num) φ j
  refine pairRule_selector (r := 76611849 / 100000000) (by rw [hη]; positivity) (fun φ _ j => ?_)
    (fun φ _ j => ?_) (by rw [hη]; norm_num) (by rw [hη]; norm_num)
  · rcases key φ j with h | h
    · exact h.mono (by rw [hη]; norm_num)
    · exact h.2
  · rcases key φ j with h | h
    · exact Or.inl (h.mono (by rw [hη]; norm_num))
    · exact Or.inr h.1

/-- **Theorem 6.** Strictly layered three-input circuits over all `256` gates have squared sensitivity
at most `18 ln 2` for all `δ ∈ [3707/20000, 1/2)`, so their threshold is at most `3707/20000`. -/
theorem layered_all256_converse :
    (∀ (n G : ℕ) (C : BoolCircuit n 3 G), IsStrictlyLayered C → ∀ δ : ℝ, 3707 / 20000 ≤ δ → δ < 1 / 2 →
      ∀ x : Fin n → Bool, squaredSensitivity C δ x ≤ 18 * Real.log 2) ∧
    noisyCircuitThresholdIn 3 (layeredCircuitsOver Set.univ) ≤ 3707 / 20000 := by
  have h := sens_and_threshold (invariant_layeredCircuitsOver (closedUnderOutputNeg_univ 3)) lay6
    (by rw [lay6_d₁]; norm_num) (by rw [lay6_d₂]; norm_num) (M := 18 * Real.log 2) (fun n G C hC x =>
      layered_sqSens lay6_params (by rw [lay6_η]; field_simp) lay6_pairRule hC.1 (fun g => Set.mem_univ _)
        (fun φ _ => lay6_localCert φ) x)
  rw [lay6_δ] at h
  exact ⟨fun n G C hL δ h1 h2 x => h.1 n G C ⟨hL, fun g => Set.mem_univ _⟩ δ h1 h2 x, h.2⟩

/-! ## Theorem 7 -/

lemma lay7_d₁ : lay7.d₁ = 0 := by simp [lay7, ratSplit]
lemma lay7_d₂ : lay7.d₂ = 3689 / 20000 := by simp [lay7, ratSplit]
lemma lay7_δ : lay7.δ = 3689 / 20000 := by unfold NoiseSplit.δ; rw [lay7_d₁, lay7_d₂]; ring
lemma lay7_η : lay7.η₂ = 39828721 / 100000000 := by unfold NoiseSplit.η₂; rw [lay7_d₂]; norm_num

/-- Shared certificates are invariant under NPN symmetries, with the shared slot permuted. -/
theorem SharedCert.npn {s : NoiseSplit} {φ : (Fin 3 → Bool) → Bool} {j₀ : Fin 3} {w γ : ℝ}
    (h : SharedCert s φ j₀ w γ) (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → Bool) (b : Bool) :
    SharedCert s (npnGate φ σ a b) (σ j₀) w γ := by
  obtain ⟨α, h0, h1, h2, h3⟩ := h
  obtain ⟨e, hmem⟩ : ∃ e : Finset (Fin 3) ≃ Finset (Fin 3), ∀ S j, j ∈ e S ↔ σ j ∈ S :=
    ⟨σ.symm.finsetCongr, fun S j => by simp [Finset.mem_map_equiv]⟩
  have hF : Finset.univ.erase (σ j₀) = (Finset.univ.erase j₀).map σ.toEmbedding := by
    ext j; rw [Finset.mem_map_equiv]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
    rw [Equiv.symm_apply_eq]
  refine ⟨fun S => α (e S), fun S => h0 _, (e.sum_comp α).trans_le h1, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) h2
    refine Eq.trans ?_ (e.sum_comp (fun S => α S * (((S.erase j₀).card : ℝ) + if j₀ ∈ S then w else 0)))
    apply Finset.sum_congr rfl; intro S _
    have c1 : S.erase (σ j₀) = ((e S).erase j₀).map σ.toEmbedding := by
      ext j
      rw [Finset.mem_map_equiv, Finset.mem_erase, Finset.mem_erase, hmem, Equiv.apply_symm_apply]
      simp only [ne_eq, Equiv.symm_apply_eq]
    rw [c1, Finset.card_map]
    simp only [hmem]
  · rw [hF]
    have hT : ∀ y : Fin 3 → Bool, effectiveGateChannel (npnGate φ σ a b) ((Finset.univ.erase j₀).map σ.toEmbedding)
        s.d₁ s.d₂ s.h10 s.h11' s.h20 s.h21' y =
        (effectiveGateChannel φ (Finset.univ.erase j₀) s.d₁ s.d₂ s.h10 s.h11' s.h20 s.h21'
          (fun j => xor (y (σ j)) (a j))).map (fun r => xor r b) :=
      fun y => effectiveGateChannel_npn φ σ a b _ s.h10 s.h11' s.h20 s.h21' y
    have hf : ∀ (S : Finset (Fin 3)) (y y' : Fin 3 → Bool),
        restrictTuple (U := fun _ : Fin 3 => Bool) S y = restrictTuple S y' →
        restrictTuple (U := fun _ : Fin 3 => Bool) (e S) (fun j => xor (y (σ j)) (a j)) =
          restrictTuple (e S) (fun j => xor (y' (σ j)) (a j)) := by
      intro S y y' hy
      funext ⟨j, hj⟩
      have hj' := congrFun hy ⟨σ j, (hmem S j).mp hj⟩
      simp only [restrictTuple] at hj' ⊢
      rw [hj']
    exact FamilySdpi.transfer (𝒲 := fun S : Finset (Fin 3) => ((_ : S) → Bool))
      (𝒲' := fun S : Finset (Fin 3) => ((_ : S) → Bool))
      (f := fun S => restrictTuple (U := fun _ : Fin 3 => Bool) S)
      (f' := fun S => restrictTuple (U := fun _ : Fin 3 => Bool) S)
      h3 h0 (fun (y : Fin 3 → Bool) j => xor (y (σ j)) (a j)) (fun r => xor r b) hT e hf

/-- The certificate of `MAJ_3` with shared slot `0`. -/
lemma lay7_shared_base : SharedCert lay7 maj3Fn 0 ((wShQ : ℚ) : ℝ) ((c2fQ : ℚ) : ℝ) := by
  obtain ⟨hp, hok, h1, h2⟩ := maj2_ok
  refine ⟨codeα 3 maj2Cert.α, fun S => ?_, ?_, ?_, CopCert.sound hok _ (fun i => ?_)⟩
  · unfold codeα; exact_mod_cast hok.1 _
  · rw [← (setEquiv 3).sum_comp]
    simp only [setEquiv_apply, codeα_setOf]
    exact_mod_cast h1
  · rw [← (setEquiv 3).sum_comp]
    have h3 := (Rat.cast_le (K := ℝ)).mpr h2
    refine le_trans (le_of_eq ?_) h3
    rw [Rat.cast_sum]
    apply Finset.sum_congr rfl; intro m _
    change codeα 3 maj2Cert.α (setOf 3 m) * ((((setOf 3 m).erase 0).card : ℝ) +
      if (0 : Fin 3) ∈ setOf 3 m then ((wShQ : ℚ) : ℝ) else 0) = _
    rw [codeα_setOf]
    by_cases hm : (0 : Fin 3) ∈ setOf 3 m
    · rw [if_pos hm, if_pos hm]; push_cast; ring
    · rw [if_neg hm, if_neg hm]; push_cast; ring
  · rw [← hp i]
    exact gateP_cast maj3Fn (Finset.univ.erase 0) 0 (3689 / 20000) _ _ _ _ _

/-- Every majority-type gate has the shared certificate at every slot. -/
lemma lay7_shared {φ : (Fin 3 → Bool) → Bool} (hφ : IsMaj φ) (j₀ : Fin 3) :
    SharedCert lay7 φ j₀ ((wShQ : ℚ) : ℝ) ((c2fQ : ℚ) : ℝ) := by
  obtain ⟨a, b, hφ⟩ := hφ
  have h := lay7_shared_base.npn (Equiv.swap 0 j₀) (fun j => a (Equiv.swap 0 j₀ j)) b
  rw [Equiv.swap_apply_left] at h
  have e : npnGate maj3Fn (Equiv.swap 0 j₀) (fun j => a (Equiv.swap 0 j₀ j)) b = φ := by
    funext u
    rw [hφ]; unfold npnGate
    rw [maj3Fn_perm (Equiv.swap 0 j₀) (fun j => xor (u j) (a j))]
  rwa [e] at h

/-- Credit of Theorem 7, `κ = (1 - c_{2f})/2`. -/
noncomputable def kap7 : ℝ := (1 - 436579478111 / 500000000000) / 2

lemma lay7_params : LayeredParams lay7 kap7 0 (9 * Real.log 2 / lay7.η₂)
    (6311 / 10000 * (1 - (6311 / 10000) ^ 2) / 2)
    ((6311 / 10000) ^ 6 / (1 - 3 * (6311 / 10000 * (1 - (6311 / 10000) ^ 2) / 2)))
    (fun i => ((lamQ (1 - 2 * (3689 / 20000)) i : ℚ) : ℝ)) := by
  have hρ : (1 : ℝ) - 2 * lay7.d₂ = 6311 / 10000 := by rw [lay7_d₂]; norm_num
  have hρ' : (((1 - 2 * (3689 / 20000) : ℚ)) : ℝ) = 6311 / 10000 := by push_cast; norm_num
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  obtain ⟨l1, l2, l3, l4⟩ := lam_facts lam7_ok (by norm_num)
  rw [hρ'] at l2 l3 l4
  have hη := lay7_η
  constructor
  case d1 => exact lay7_d₁
  case C0 => rw [hη]; positivity
  case term => rw [hη]; apply le_of_eq; field_simp
  case lam1 => exact l1
  case lamsum => rw [hρ]; exact l2
  case amp0 => rw [hρ]; exact l3
  case lamcost => rw [hρ]; exact l4
  all_goals first | (rw [hρ]; done) | ((try rw [hρ]); (try rw [hη]); (try unfold kap7); norm_num)

lemma lay7_pairRule : PairRule lay7 kap7 (9 * Real.log 2 / lay7.η₂) maj3Class := by
  have hη := lay7_η
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine pairRule_shared (cA := 7402 / 10000) (c2f := 436579478111 / 500000000000)
    (by rw [hη]; positivity) (fun φ hφ j => ?_) (fun φ hφ j => ?_) (by unfold kap7; norm_num)
  · exact (maj_sliceCert lay7_andCert (by norm_num) (by norm_num) (by norm_num) (isMaj_iff.mpr hφ) j).mono
      (by norm_num)
  · have h := lay7_shared (isMaj_iff.mpr hφ) j
    have e1 : ((wShQ : ℚ) : ℝ) = lay7.η₂ + 7402 / 10000 - 1 := by
      rw [hη]; unfold wShQ; push_cast; norm_num
    have e2 : ((c2fQ : ℚ) : ℝ) = 436579478111 / 500000000000 := by unfold c2fQ; push_cast; norm_num
    rwa [e1, e2] at h

/-- **Theorem 7.** Strictly layered circuits over the `MAJ_3` NPN class have squared sensitivity at most
`18 ln 2` for all `δ ∈ [3689/20000, 1/2)`, so their threshold is at most `3689/20000`. -/
theorem layered_maj3_converse :
    (∀ (n G : ℕ) (C : BoolCircuit n 3 G), IsStrictlyLayered C → UsesGates C maj3Class →
      ∀ δ : ℝ, 3689 / 20000 ≤ δ → δ < 1 / 2 →
      ∀ x : Fin n → Bool, squaredSensitivity C δ x ≤ 18 * Real.log 2) ∧
    noisyCircuitThresholdIn 3 (layeredCircuitsOver maj3Class) ≤ 3689 / 20000 := by
  have h := sens_and_threshold (invariant_layeredCircuitsOver closedUnderOutputNeg_maj3Class) lay7
    (by rw [lay7_d₁]; norm_num) (by rw [lay7_d₂]; norm_num) (M := 18 * Real.log 2) (fun n G C hC x =>
      layered_sqSens lay7_params (by rw [lay7_η]; field_simp) lay7_pairRule hC.1 hC.2
        (fun φ hφ => Or.inl (isMaj_iff.mpr hφ)) x)
  rw [lay7_δ] at h
  exact ⟨fun n G C hL hU δ h1 h2 x => h.1 n G C ⟨hL, hU⟩ δ h1 h2 x, h.2⟩

/-! ## Fractions of the gap -/

lemma one_div_two_sqrt_three : 1 / (2 * Real.sqrt 3) = Real.sqrt 3 / 6 := by
  have h : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h0 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp
  nlinarith

/-- `3707/20000` closes `58.16%`, and `3689/20000` closes `60.18%` (to the printed precision), of the gap
between the Evans--Schulman value `1/2 - 1/(2√3)` and the formula threshold `1/6`. -/
theorem layered_gap_closure :
    |((1 / 2 - 1 / (2 * Real.sqrt 3)) - 3707 / 20000) / ((1 / 2 - 1 / (2 * Real.sqrt 3)) - 1 / 6) - 0.5816|
        ≤ 0.00005 ∧
    |((1 / 2 - 1 / (2 * Real.sqrt 3)) - 3689 / 20000) / ((1 / 2 - 1 / (2 * Real.sqrt 3)) - 1 / 6) - 0.6018|
        ≤ 0.00005 := by
  obtain ⟨a1, a2⟩ := sqrt_mem_of_sq (a := 1.73205080) (b := 1.73205081) (c := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [one_div_two_sqrt_three]
  have hpos : 0 < 1 / 2 - Real.sqrt 3 / 6 - 1 / 6 := by linarith
  constructor <;> rw [abs_le] <;> constructor
  · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ hpos]; linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hpos]; linarith
  · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ hpos]; linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hpos]; linarith

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

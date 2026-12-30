import InfoTheory.PaperProofs.QuantumLogRankDegreeSignRankSupport.ListSampling
import InfoTheory.PaperProofs.QuantumLogRankDegreeSignRankSupport.Parseval
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-! Full Parseval last-step collapse protocol, hybrid telescoping, error budget,
communication accounting (Theorem 1), and Corollary 1 (exact-rank zero-error,
degree 1 deterministic one-way, and degree 2 single-quantum-round). -/

open Finset
open scoped RealInnerProductSpace Classical

namespace InfoTheory.PaperProofs.QuantumLogRankDegreeSignRank

/-- Exact bit/qubit length `⌈log₂ N⌉` for encoding an alphabet of size `N`. -/
def bitLen (N : ℕ) : ℕ := Nat.clog 2 N

theorem le_two_pow_bitLen (N : ℕ) : N ≤ 2 ^ bitLen N :=
  Nat.le_pow_clog (by norm_num) N

theorem bitLen_le_iff {N k : ℕ} (hN : 0 < N) : bitLen N ≤ k ↔ N ≤ 2 ^ k := by
  unfold bitLen
  exact Nat.clog_le_iff_le_pow (by norm_num)

theorem bitLen_mono {a b : ℕ} (hab : a ≤ b) : bitLen a ≤ bitLen b :=
  Nat.clog_mono_right 2 hab

theorem bitLen_le_logb_add_one {N : ℕ} (hN : 1 ≤ N) :
    (bitLen N : ℝ) ≤ Real.logb 2 (N : ℝ) + 1 := by
  by_cases h1 : N = 1
  · subst h1; simp [bitLen]
  · have h2 : 2 ≤ N := by omega
    have hpos : 0 < bitLen N := by
      unfold bitLen
      have : 0 < Nat.clog 2 N := by
        by_contra h0
        have h0' : Nat.clog 2 N = 0 := by omega
        have hle := Nat.le_pow_clog (by norm_num : 1 < 2) N
        rw [h0', pow_zero] at hle
        omega
      exact this
    have hlt : 2 ^ (bitLen N - 1) < N := by
      have hnot : ¬ bitLen N ≤ bitLen N - 1 := by omega
      have := (bitLen_le_iff (by omega : 0 < N)).not.mp hnot
      omega
    have hlt_r : (2 : ℝ) ^ (bitLen N - 1) < (N : ℝ) := by exact_mod_cast hlt
    have hlog : ((bitLen N - 1 : ℕ) : ℝ) < Real.logb 2 (N : ℝ) := by
      have h1 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hlt_r
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
      exact h1
    have hcast : ((bitLen N - 1 : ℕ) : ℝ) = (bitLen N : ℝ) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    linarith

theorem bitLen_four_mul {D : ℕ} (hD : 1 ≤ D) : bitLen (4 * D) = bitLen D + 2 := by
  apply le_antisymm
  · rw [bitLen_le_iff (by omega)]
    rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm 4 D]
    exact Nat.mul_le_mul_right 4 (le_two_pow_bitLen D)
  · by_contra hlt
    push Not at hlt
    have hle : bitLen (4 * D) ≤ bitLen D + 1 := by omega
    have hpow := (bitLen_le_iff (by omega : 0 < 4 * D)).mp hle
    by_cases hD1 : D = 1
    · subst hD1
      have h4 : bitLen (4 * 1) = 2 := by unfold bitLen; decide
      have h1 : bitLen 1 = 0 := by unfold bitLen; decide
      omega
    · have hpos : 1 ≤ bitLen D := by
        by_contra h0
        have h0' : bitLen D = 0 := by omega
        have := le_two_pow_bitLen D
        rw [h0', pow_zero] at this
        omega
      have hgt : 2 ^ (bitLen D - 1) < D := by
        have hnot : ¬ bitLen D ≤ bitLen D - 1 := by omega
        have := (bitLen_le_iff (by omega : 0 < D)).not.mp hnot
        omega
      have h4 : 2 ^ (bitLen D + 1) = 4 * 2 ^ (bitLen D - 1) := by
        have : bitLen D + 1 = (bitLen D - 1) + 2 := by omega
        rw [this, pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm]
      omega

/-- Exact communication cost (qubits + classical bits) of one round of Lemma 1. -/
noncomputable def listSamplingRoundCost (D : ℕ) (η : ℝ) : ℕ :=
  bitLen (2 * D + 1) + bitLen (2 * listSize D η + 1)

/-- The message cost in Lemma 1 is uniformly logarithmic in `D/η + 2`. -/
theorem listSamplingRoundCost_le {D : ℕ} (hD : 1 ≤ D) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    (listSamplingRoundCost D η : ℝ) ≤ 10 * Real.logb 2 ((D : ℝ) / η + 2) := by
  let z := (D : ℝ) / η
  let x := z + 2
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hDz : (D : ℝ) ≤ z := (le_div_iff₀ hη0).mpr
    (mul_le_of_le_one_right (by positivity) hη1.le)
  have hz : 1 ≤ z := hD'.trans hDz
  have hx : 3 ≤ x := by dsimp [x]; linarith
  have hD2 : ((2 * D + 1 : ℕ) : ℝ) ≤ x ^ 2 := by
    push_cast
    dsimp [x]
    nlinarith [sq_nonneg z]
  have hm : (listSize D η : ℝ) ≤ z ^ 4 + 1 := by
    have hceil : (listSize D η : ℝ) ≤ ((D : ℝ) ^ 2) / η ^ 4 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    refine hceil.trans (add_le_add_left ?_ 1)
    dsimp [z]
    rw [div_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hD' (by norm_num)) (by positivity)
  have hx4 : 1 ≤ x ^ (4 : ℕ) := one_le_pow₀ (by linarith)
  have hz4 : z ^ (4 : ℕ) ≤ x ^ 4 := pow_le_pow_left₀ (by linarith) (by dsimp [x]; linarith) 4
  have hm6 : ((2 * listSize D η + 1 : ℕ) : ℝ) ≤ x ^ 6 := by
    push_cast
    calc
      2 * (listSize D η : ℝ) + 1 ≤ 5 * x ^ 4 := by linarith
      _ ≤ x ^ 6 := by
        rw [show (6 : ℕ) = 4 + 2 by decide, pow_add, mul_comm 5]
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x - 3)]) (by positivity)
  have hbits {N k : ℕ} (hN : 1 ≤ N) (hNx : (N : ℝ) ≤ x ^ k) :
      (bitLen N : ℝ) ≤ (k : ℝ) * Real.logb 2 x + 1 := by
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (show 0 < (N : ℝ) by exact_mod_cast (show 0 < N by omega)) hNx
    rw [Real.logb_pow] at hlog
    exact (bitLen_le_logb_add_one hN).trans (add_le_add_left hlog 1)
  have hfirst := hbits (by omega) hD2
  have hsecond := hbits (by omega) hm6
  have hlog : 1 ≤ Real.logb 2 x := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  change (listSamplingRoundCost D η : ℝ) ≤ 10 * Real.logb 2 x
  unfold listSamplingRoundCost
  push_cast
  norm_num at hfirst hsecond
  linarith

/-- Deterministic one-way classical protocol from Alice to Bob using `bits` bits. -/
structure DetOneWayProtocol {X Y : Type*} (f : X → Y → ZMod 2) where
  bits : ℕ
  encode : X → Fin (2 ^ bits)
  decode : Fin (2 ^ bits) → Y → ZMod 2
  correct : ∀ x y, decode (encode x) y = f x y

/-- Deterministic one-way classical communication complexity `D_{1-way}(f)`. -/
noncomputable def D1Way {X Y : Type*} (f : X → Y → ZMod 2) : ℕ :=
  sInf {k : ℕ | ∃ P : DetOneWayProtocol f, P.bits = k}

theorem D1Way_le_of_protocol {X Y : Type*} {f : X → Y → ZMod 2} (P : DetOneWayProtocol f) :
    D1Way f ≤ P.bits :=
  Nat.sInf_le ⟨P, rfl⟩

private theorem decode_binarySign (b : ZMod 2) :
    (if binarySign b = 1 then (0 : ZMod 2) else 1) = b := by
  have hv : b.val = 0 ∨ b.val = 1 := by have := b.val_lt; omega
  rcases hv with hz | ho
  · have hb : b = 0 := (ZMod.val_eq_zero _).mp hz
    subst hb; norm_num [binarySign]
  · have hb : b = 1 := (ZMod.val_injective 2) (ho.trans (by decide))
    subst hb; norm_num [binarySign]

/-- Corollary 1(2) with exact bit-length encoding: for any `d = 1` function and `τ < 1`,
there exists a deterministic one-way classical protocol of at most `⌈log₂(2R/(1-τ))⌉` bits. -/
theorem degreeOne_detOneWay_protocol {X : Type*} {n : ℕ}
    (f : X → Word n → ZMod 2) (hdeg : ∀ x, f x ∈ booleanDegreeSpace n 1)
    (W : Submodule ℝ (Rows (Word n))) {τ : ℝ} (hτ : τ < 1)
    (herror : ∀ x, projectionError W (WithLp.toLp 2 fun z => binarySign (f x z)) ≤ τ) :
    ∃ P : DetOneWayProtocol f,
      P.bits ≤ ⌈Real.logb 2 (2 * (Module.finrank ℝ W : ℝ) / (1 - τ))⌉₊ ∧
      D1Way f ≤ ⌈Real.logb 2 (2 * (Module.finrank ℝ W : ℝ) / (1 - τ))⌉₊ := by
  classical
  obtain ⟨enc, dec, hcorr, hcard⟩ := degreeOne_publicList_protocol f hdeg W hτ herror
  let A := (walshList W (1 - τ)) × ZMod 2
  let k := bitLen (Fintype.card A)
  have hle : Fintype.card A ≤ 2 ^ k := le_two_pow_bitLen (Fintype.card A)
  let eFin : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let inj : A → Fin (2 ^ k) := fun a => ⟨(eFin a).val, lt_of_lt_of_le (eFin a).isLt hle⟩
  let inv : Fin (2 ^ k) → Option A := fun m =>
    if h : m.val < Fintype.card A then some (eFin.symm ⟨m.val, h⟩) else none
  let P : DetOneWayProtocol f :=
    { bits := k
      encode := fun x => inj (enc x)
      decode := fun m z =>
        match inv m with
        | some a => if dec a z = 1 then 0 else 1
        | none => 0
      correct := by
        intro x z
        have hlt : (inj (enc x)).val < Fintype.card A := (eFin (enc x)).isLt
        have hinv : inv (inj (enc x)) = some (enc x) := by
          simp only [inv, hlt, dite_true]
          congr 1
          exact eFin.symm_apply_apply (enc x)
        simp only [hinv]
        rw [hcorr x z]
        exact decode_binarySign (f x z) }
  have hk_le : k ≤ ⌈Real.logb 2 (2 * (Module.finrank ℝ W : ℝ) / (1 - τ))⌉₊ := by
    by_cases hA0 : Fintype.card A = 0
    · simp [k, bitLen, hA0]
    · have hA_pos : 0 < Fintype.card A := Nat.pos_of_ne_zero hA0
      rw [bitLen_le_iff hA_pos]
      have h1τ : 0 < 1 - τ := sub_pos.mpr hτ
      have hrhs_pos : 0 < 2 * (Module.finrank ℝ W : ℝ) / (1 - τ) := by
        have hA_r : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast hA_pos
        linarith
      have hceil : Real.logb 2 (2 * (Module.finrank ℝ W : ℝ) / (1 - τ)) ≤
          (⌈Real.logb 2 (2 * (Module.finrank ℝ W : ℝ) / (1 - τ))⌉₊ : ℝ) :=
        Nat.le_ceil _
      have hpow : (2 * (Module.finrank ℝ W : ℝ) / (1 - τ)) ≤
          (2 : ℝ) ^ (⌈Real.logb 2 (2 * (Module.finrank ℝ W : ℝ) / (1 - τ))⌉₊ : ℕ) := by
        rw [← Real.rpow_natCast]
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hceil
        rwa [Real.rpow_logb (by norm_num) (by norm_num) hrhs_pos] at this
      have hcast : (Fintype.card A : ℝ) ≤
          (2 : ℝ) ^ (⌈Real.logb 2 (2 * (Module.finrank ℝ W : ℝ) / (1 - τ))⌉₊ : ℕ) :=
        hcard.trans hpow
      exact_mod_cast hcast
  exact ⟨P, hk_le, (D1Way_le_of_protocol P).trans hk_le⟩

/-! ### Multi-round Markov execution and hybrid telescoping (Theorem 1) -/

section MultiRound

variable {n : ℕ}

/-- A `k`-round non-aborted transcript `((t_0, b_0), ..., (t_{k-1}, b_{k-1}))`. -/
abbrev Hist (n k : ℕ) := Fin k → Word n × Bool

/-- Append a round outcome `(t, b)` to a `k`-round transcript. -/
def snocHist {k : ℕ} (h : Hist n k) (step : Word n × Bool) : Hist n (k + 1) :=
  Fin.snoc h step

/-- One-step Markov kernel composition on `Option (Hist n k)` with `none` absorbing. -/
noncomputable def stepDist {k : ℕ}
    (μ : Option (Hist n k) → ℝ)
    (K : Hist n k → Option (Word n × Bool) → ℝ) :
    Option (Hist n (k + 1)) → ℝ
  | some h' => μ (some (Fin.init h')) * K (Fin.init h') (some (h' (Fin.last k)))
  | none => μ none + ∑ h : Hist n k, μ (some h) * K h none

/-- Probability-kernel normalization predicate. -/
def IsProbKernel {α β : Type*} [Fintype β] (K : α → β → ℝ) : Prop :=
  (∀ a b, 0 ≤ K a b) ∧ (∀ a, ∑ b, K a b = 1)

/-- Probability-distribution predicate. -/
def IsProbDist {α : Type*} [Fintype α] (μ : α → ℝ) : Prop :=
  (∀ a, 0 ≤ μ a) ∧ ∑ a, μ a = 1

/-- Equivalence between `Hist n (k + 1)` and `Hist n k × (Word n × Bool)`. -/
def histSuccEquiv (k : ℕ) : Hist n (k + 1) ≃ Hist n k × (Word n × Bool) where
  toFun h := (Fin.init h, h (Fin.last k))
  invFun p := Fin.snoc p.1 p.2
  left_inv h := Fin.snoc_init_self h
  right_inv := by
    rintro ⟨h, tb⟩
    exact Prod.ext (by simpa using Fin.init_snoc tb h) (by simpa using Fin.snoc_last tb h)

theorem stepDist_isProbDist {k : ℕ}
    {μ : Option (Hist n k) → ℝ} (hμ : IsProbDist μ)
    {K : Hist n k → Option (Word n × Bool) → ℝ} (hK : IsProbKernel K) :
    IsProbDist (stepDist μ K) := by
  constructor
  · rintro (_ | h')
    · exact add_nonneg (hμ.1 none)
        (Finset.sum_nonneg fun h _ => mul_nonneg (hμ.1 (some h)) (hK.1 h none))
    · exact mul_nonneg (hμ.1 (some (Fin.init h'))) (hK.1 _ _)
  · rw [Fintype.sum_option]
    have hsum_some : ∑ h' : Hist n (k + 1), stepDist μ K (some h') =
        ∑ h : Hist n k, μ (some h) * (∑ tb : Word n × Bool, K h (some tb)) := by
      rw [← (histSuccEquiv k).symm.sum_comp, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro tb _
      simp [stepDist, histSuccEquiv, Fin.init_snoc, Fin.snoc_last]
    rw [hsum_some]
    dsimp only [stepDist]
    rw [add_assoc, ← Finset.sum_add_distrib]
    have hcombine : ∀ h : Hist n k,
        μ (some h) * K h none + μ (some h) * (∑ tb : Word n × Bool, K h (some tb)) =
          μ (some h) := by
      intro h
      rw [← mul_add, ← Fintype.sum_option, hK.2 h, mul_one]
    simp_rw [hcombine]
    rw [← Fintype.sum_option]
    exact hμ.2

/-- Data-processing inequality for `stepDist`: TV does not increase under a common Markov kernel. -/
theorem tvDist_stepDist_left_le {k : ℕ}
    (μ₁ μ₂ : Option (Hist n k) → ℝ)
    {K : Hist n k → Option (Word n × Bool) → ℝ} (hK : IsProbKernel K) :
    tvDist (stepDist μ₁ K) (stepDist μ₂ K) ≤ tvDist μ₁ μ₂ := by
  unfold tvDist
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Fintype.sum_option, Fintype.sum_option]
  have hnone : |stepDist μ₁ K none - stepDist μ₂ K none| ≤
      |μ₁ none - μ₂ none| + ∑ h : Hist n k, |μ₁ (some h) - μ₂ (some h)| * K h none := by
    dsimp only [stepDist]
    have hrew : (μ₁ none + ∑ h, μ₁ (some h) * K h none) - (μ₂ none + ∑ h, μ₂ (some h) * K h none) =
        (μ₁ none - μ₂ none) + ∑ h, (μ₁ (some h) - μ₂ (some h)) * K h none := by
      rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl; intro h _; ring
    rw [hrew]
    calc |(μ₁ none - μ₂ none) + ∑ h, (μ₁ (some h) - μ₂ (some h)) * K h none|
        ≤ |μ₁ none - μ₂ none| + |∑ h, (μ₁ (some h) - μ₂ (some h)) * K h none| := abs_add_le _ _
      _ ≤ |μ₁ none - μ₂ none| + ∑ h, |(μ₁ (some h) - μ₂ (some h)) * K h none| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ = |μ₁ none - μ₂ none| + ∑ h, |μ₁ (some h) - μ₂ (some h)| * K h none := by
          congr 1; apply Finset.sum_congr rfl; intro h _
          rw [abs_mul, abs_of_nonneg (hK.1 h none)]
  have hsome : ∑ h' : Hist n (k + 1), |stepDist μ₁ K (some h') - stepDist μ₂ K (some h')| =
      ∑ h : Hist n k, |μ₁ (some h) - μ₂ (some h)| * (∑ tb : Word n × Bool, K h (some tb)) := by
    rw [← (histSuccEquiv k).symm.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro h _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro tb _
    simp only [stepDist, histSuccEquiv, Equiv.coe_fn_symm_mk, Fin.init_snoc, Fin.snoc_last]
    rw [← sub_mul, abs_mul, abs_of_nonneg (hK.1 h (some tb))]
  rw [hsome]
  calc |stepDist μ₁ K none - stepDist μ₂ K none| +
          ∑ h : Hist n k, |μ₁ (some h) - μ₂ (some h)| * (∑ tb, K h (some tb))
      ≤ |μ₁ none - μ₂ none| + ∑ h, |μ₁ (some h) - μ₂ (some h)| * K h none +
          ∑ h, |μ₁ (some h) - μ₂ (some h)| * (∑ tb, K h (some tb)) := by linarith
    _ = |μ₁ none - μ₂ none| +
          ∑ h, |μ₁ (some h) - μ₂ (some h)| * (K h none + ∑ tb, K h (some tb)) := by
        rw [add_assoc, ← Finset.sum_add_distrib]
        congr 1; apply Finset.sum_congr rfl; intro h _; ring
    _ = |μ₁ none - μ₂ none| + ∑ h, |μ₁ (some h) - μ₂ (some h)| := by
        congr 1; apply Finset.sum_congr rfl; intro h _
        rw [← Fintype.sum_option, hK.2 h, mul_one]

/-- One-step kernel divergence bound: `TV(μ K₁, μ K₂) ≤ ∑_h μ(h) TV(K₁(h), K₂(h))`. -/
theorem tvDist_stepDist_right_le {k : ℕ}
    {μ : Option (Hist n k) → ℝ} (hμ : ∀ o, 0 ≤ μ o)
    (K₁ K₂ : Hist n k → Option (Word n × Bool) → ℝ) :
    tvDist (stepDist μ K₁) (stepDist μ K₂) ≤
      ∑ h : Hist n k, μ (some h) * tvDist (K₁ h) (K₂ h) := by
  unfold tvDist
  simp_rw [← mul_assoc, mul_comm (μ (some _)) (1 / 2 : ℝ), mul_assoc, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Fintype.sum_option]
  have hnone : |stepDist μ K₁ none - stepDist μ K₂ none| ≤
      ∑ h : Hist n k, μ (some h) * |K₁ h none - K₂ h none| := by
    dsimp only [stepDist]
    have hrew : (μ none + ∑ h, μ (some h) * K₁ h none) - (μ none + ∑ h, μ (some h) * K₂ h none) =
        ∑ h, μ (some h) * (K₁ h none - K₂ h none) := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro h _; ring
    rw [hrew]
    calc |∑ h, μ (some h) * (K₁ h none - K₂ h none)|
        ≤ ∑ h, |μ (some h) * (K₁ h none - K₂ h none)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ h, μ (some h) * |K₁ h none - K₂ h none| := by
          apply Finset.sum_congr rfl; intro h _
          rw [abs_mul, abs_of_nonneg (hμ (some h))]
  have hsome : ∑ h' : Hist n (k + 1), |stepDist μ K₁ (some h') - stepDist μ K₂ (some h')| =
      ∑ h : Hist n k, μ (some h) * (∑ tb : Word n × Bool, |K₁ h (some tb) - K₂ h (some tb)|) := by
    rw [← (histSuccEquiv k).symm.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro h _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro tb _
    simp only [stepDist, histSuccEquiv, Equiv.coe_fn_symm_mk, Fin.init_snoc, Fin.snoc_last]
    rw [← mul_sub, abs_mul, abs_of_nonneg (hμ (some h))]
  rw [hsome]
  calc |stepDist μ K₁ none - stepDist μ K₂ none| +
          ∑ h, μ (some h) * (∑ tb, |K₁ h (some tb) - K₂ h (some tb)|)
      ≤ ∑ h, μ (some h) * |K₁ h none - K₂ h none| +
          ∑ h, μ (some h) * (∑ tb, |K₁ h (some tb) - K₂ h (some tb)|) := by linarith
    _ = ∑ h, μ (some h) * (|K₁ h none - K₂ h none| + ∑ tb, |K₁ h (some tb) - K₂ h (some tb)|) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro h _; ring
    _ = ∑ h, μ (some h) * (∑ o : Option (Word n × Bool), |K₁ h o - K₂ h o|) := by
        apply Finset.sum_congr rfl; intro h _; rw [Fintype.sum_option]

/-- Iterated subspace `W_k(h)` along a `k`-round transcript `h`. -/
noncomputable def iterSubspace (W₀ : Submodule ℝ (Rows (Word n))) :
    {k : ℕ} → Hist n k → Submodule ℝ (Rows (Word n))
  | 0, _ => W₀
  | _ + 1, h => shiftedSpan (iterSubspace W₀ (Fin.init h)) (h (Fin.last _)).1

/-- Iterated Boolean row `g_k(h)` along a `k`-round transcript `h`. -/
def iterBoolRow (g₀ : Word n → ZMod 2) : {k : ℕ} → Hist n k → (Word n → ZMod 2)
  | 0, _ => g₀
  | _ + 1, h => booleanDerivative (h (Fin.last _)).1 (iterBoolRow g₀ (Fin.init h))

/-- Iterated sign row `s_k(h) = (-1)^{g_k(h)}`. -/
noncomputable def iterSignRow (g₀ : Word n → ZMod 2) {k : ℕ} (h : Hist n k) : Rows (Word n) :=
  WithLp.toLp 2 (fun z => binarySign (iterBoolRow g₀ h z))

theorem iterSubspace_one (W₀ : Submodule ℝ (Rows (Word n))) (hW₀ : rowOne ∈ W₀) :
    ∀ {k : ℕ} (h : Hist n k), rowOne ∈ iterSubspace W₀ h
  | 0, _ => hW₀
  | _ + 1, h => shiftedSpan_one _ (iterSubspace_one W₀ hW₀ (Fin.init h)) _

theorem iterSubspace_finrank (W₀ : Submodule ℝ (Rows (Word n))) :
    ∀ {k : ℕ} (h : Hist n k),
      Module.finrank ℝ (iterSubspace W₀ h) ≤ (Module.finrank ℝ W₀) ^ (2 ^ k)
  | 0, _ => by simp [iterSubspace]; exact le_rfl
  | k + 1, h => by
    have ih := iterSubspace_finrank W₀ (Fin.init h)
    calc Module.finrank ℝ (iterSubspace W₀ h)
        ≤ (Module.finrank ℝ (iterSubspace W₀ (Fin.init h))) ^ 2 := shiftedSpan_finrank _ _
      _ ≤ ((Module.finrank ℝ W₀) ^ (2 ^ k)) ^ 2 := Nat.pow_le_pow_left ih 2
      _ = (Module.finrank ℝ W₀) ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ]

theorem iterBoolRow_degree {d : ℕ} {g₀ : Word n → ZMod 2} (hg : g₀ ∈ booleanDegreeSpace n d) :
    ∀ {k : ℕ} (h : Hist n k), iterBoolRow g₀ h ∈ booleanDegreeSpace n (d - k)
  | 0, _ => by simpa [iterBoolRow] using hg
  | k + 1, h => by
    have ih := iterBoolRow_degree hg (Fin.init h)
    have hstep := booleanDerivative_maps_degree (h (Fin.last k)).1 ih
    simpa [iterBoolRow, Nat.sub_sub] using hstep

theorem iterSignRow_sq (g₀ : Word n → ZMod 2) {k : ℕ} (h : Hist n k) (z : Word n) :
    iterSignRow g₀ h z ^ 2 = 1 :=
  binarySign_sq _

theorem iterSignRow_snoc (g₀ : Word n → ZMod 2) {k : ℕ} (h : Hist n k) (tb : Word n × Bool) :
    iterSignRow g₀ (Fin.snoc h tb) =
      shiftedProduct (iterSignRow g₀ h) (iterSignRow g₀ h) tb.1 := by
  ext z
  simp only [iterSignRow, iterBoolRow, Fin.init_snoc, Fin.snoc_last, shiftedProduct,
    PiLp.toLp_apply]
  exact booleanDerivative_sign _ _ _

/-- Exact telescoping sign identity:
`s_k(y) * ∏_{j < k} s_j(y + t_j) = s_0(y)`. -/
theorem iterSignRow_telescope (g₀ : Word n → ZMod 2) (y : Word n) :
    ∀ {k : ℕ} (h : Hist n k),
      iterSignRow g₀ h y * ∏ j : Fin k, iterSignRow g₀ (fun i : Fin j.val => h (Fin.castLE (by omega) i))
          (y + (h j).1) =
        iterSignRow g₀ (Fin.elim0 : Hist n 0) y := by
  intro k
  induction k with
  | zero =>
    intro h
    have heq : h = Fin.elim0 := funext fun i => i.elim0
    subst heq
    simp
  | succ k ih =>
    intro h
    rw [Fin.prod_univ_castSucc]
    have hlast : iterSignRow g₀ h y *
        iterSignRow g₀ (fun i : Fin k => h (Fin.castLE (by omega) i)) (y + (h (Fin.last k)).1) =
        iterSignRow g₀ (Fin.init h) y := by
      have hinit : (fun i : Fin k => h (Fin.castLE (by omega) i)) = Fin.init h := by
        funext i; rfl
      rw [hinit]
      have hstep : iterSignRow g₀ h y =
          iterSignRow g₀ (Fin.init h) y * iterSignRow g₀ (Fin.init h) (y + (h (Fin.last k)).1) := by
        simpa [iterSignRow, iterBoolRow] using
          booleanDerivative_sign (iterBoolRow g₀ (Fin.init h)) (h (Fin.last k)).1 y
      rw [hstep, mul_assoc, ← sq, iterSignRow_sq, mul_one]
    have hprod_eq : ∏ j : Fin k,
          iterSignRow g₀ (fun i : Fin j.val => h (Fin.castLE (by omega) i)) (y + (h j.castSucc).1) =
        ∏ j : Fin k,
          iterSignRow g₀ (fun i : Fin j.val => (Fin.init h) (Fin.castLE (by omega) i))
            (y + ((Fin.init h) j).1) := by
      apply Finset.prod_congr rfl
      intro j _
      rfl
    calc iterSignRow g₀ h y *
            ((∏ j : Fin k, iterSignRow g₀ (fun i : Fin j.val => h (Fin.castLE (by omega) i))
                (y + (h j.castSucc).1)) *
              iterSignRow g₀ (fun i : Fin k => h (Fin.castLE (by omega) i)) (y + (h (Fin.last k)).1))
        = (iterSignRow g₀ h y *
            iterSignRow g₀ (fun i : Fin k => h (Fin.castLE (by omega) i)) (y + (h (Fin.last k)).1)) *
            (∏ j : Fin k, iterSignRow g₀ (fun i : Fin j.val => h (Fin.castLE (by omega) i))
                (y + (h j.castSucc).1)) := by ring
      _ = iterSignRow g₀ (Fin.init h) y *
            (∏ j : Fin k, iterSignRow g₀ (fun i : Fin j.val => (Fin.init h) (Fin.castLE (by omega) i))
                (y + ((Fin.init h) j).1)) := by rw [hlast, hprod_eq]
      _ = iterSignRow g₀ (Fin.elim0 : Hist n 0) y := ih (Fin.init h)

/-- Actual round-`k` kernel from Lemma 1. -/
noncomputable def actualKernel (W₀ : Submodule ℝ (Rows (Word n))) (η : ℝ)
    (g₀ : Word n → ZMod 2) (y : Word n) {k : ℕ} (h : Hist n k) :
    Option (Word n × Bool) → ℝ :=
  let W := iterSubspace W₀ h
  let m := listSize (Module.finrank ℝ W) η
  listSamplingActual W η m (iterSignRow g₀ h) y

/-- Ideal round-`k` kernel: uniform shift `t` with exact sign `s_k(y + t)`. -/
noncomputable def idealKernel (g₀ : Word n → ZMod 2) (y : Word n) {k : ℕ} (h : Hist n k) :
    Option (Word n × Bool) → ℝ :=
  listSamplingIdeal (iterSignRow g₀ h) y

theorem listSamplingActual_isProb {G : Type*} [Fintype G] [AddCommGroup G]
    (W : Submodule ℝ (Rows G)) (hW : rowOne ∈ W) {η : ℝ} (hη : 0 < η) {m : ℕ} (hm : 0 < m)
    (s : Rows G) (hs : ∀ z, s z ^ 2 = 1) (y : G) :
    IsProbDist (listSamplingActual W η m s y) := by
  have hm_r : (0 : ℝ) < m := by exact_mod_cast hm
  have h1η : 0 < 1 + η := by linarith
  have hq_nn : ∀ T : Fin m → G, ∀ o : Option (Fin m × Bool), 0 ≤ condActual W η m s y T o := by
    intro T o
    rcases o with _ | ⟨i, b⟩
    · simp only [condActual]
      split_ifs with hp
      · have hle : ∑ i ∈ keptIndices W η m y T, ∑ b : Bool,
            (1 + outcomeSign b * (W.starProjection s) (y + T i)) ^ 2 / (4 * (m : ℝ) * (1 + η)) ≤ 1 := by
          have hborn := fun i b => povm_born_prob W hW hη hm s y T i b
          simp_rw [← hborn]
          calc _ ≤ ∑ x, aliceState W s x ^ 2 := povm_sum_le_id W hη hm y T hp (aliceState W s)
            _ = 1 := aliceState_norm_sq W hW s hs
        linarith
      · norm_num
    · simp only [condActual]
      split_ifs
      · positivity
      · exact le_rfl
  have hq_sum : ∀ T : Fin m → G, ∑ o : Option (Fin m × Bool), condActual W η m s y T o = 1 := by
    intro T
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    by_cases hp : passEvent W η m y T
    · simp only [condActual, hp, ite_true, true_and]
      have hfilt : ∑ i : Fin m, ∑ b : Bool,
            (if i ∈ keptIndices W η m y T then
              (1 + outcomeSign b * (W.starProjection s) (y + T i)) ^ 2 / (4 * (m : ℝ) * (1 + η))
            else 0) =
          ∑ i ∈ keptIndices W η m y T, ∑ b : Bool,
            (1 + outcomeSign b * (W.starProjection s) (y + T i)) ^ 2 / (4 * (m : ℝ) * (1 + η)) := by
        rw [← Finset.sum_subset (Finset.subset_univ (keptIndices W η m y T))]
        · apply Finset.sum_congr rfl; intro i hi; simp [hi]
        · intro i _ hi; simp [hi]
      rw [hfilt]; ring
    · simp [condActual, hp]
  constructor
  · intro ω
    unfold listSamplingActual pushforward extDist
    exact Finset.sum_nonneg fun x _ => div_nonneg (hq_nn x.1 x.2) (by positivity)
  · unfold listSamplingActual pushforward extDist
    rw [Finset.sum_fiberwise_of_maps_to (g := projOutcome) (t := univ) (fun _ _ => Finset.mem_univ _)]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_div, hq_sum]
    simp [Fintype.card_ne_zero]

theorem listSamplingIdeal_isProb {G : Type*} [Fintype G] [AddCommGroup G]
    (s : Rows G) (hs : ∀ z, s z ^ 2 = 1) (y : G) :
    IsProbDist (listSamplingIdeal s y) := by
  constructor
  · rintro (_ | ⟨t, b⟩)
    · simp [listSamplingIdeal]
    · simp only [listSamplingIdeal]; split_ifs <;> positivity
  · rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [listSamplingIdeal, zero_add]
    have h1 : ∀ t : G, ∑ b : Bool, (if outcomeSign b = s (y + t) then 1 / (Fintype.card G : ℝ) else 0) =
        1 / (Fintype.card G : ℝ) := by
      intro t
      rw [Fintype.sum_bool]
      unfold outcomeSign
      have hsq := hs (y + t)
      have hcases : s (y + t) = 1 ∨ s (y + t) = -1 := by
        have : (s (y + t) - 1) * (s (y + t) + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
      rcases hcases with h | h <;> simp [h] <;> norm_num
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hN : (Fintype.card G : ℝ) ≠ 0 := by positivity
    field_simp [hN]

/-- Initial point mass on the empty transcript `some Fin.elim0`. -/
noncomputable def initDist : Option (Hist n 0) → ℝ
  | some _ => 1
  | none => 0

theorem initDist_isProb : IsProbDist (initDist (n := n)) := by
  constructor
  · rintro (_ | _) <;> norm_num [initDist]
  · rw [Fintype.sum_option]
    have hsub : Subsingleton (Hist n 0) := ⟨fun a b => funext fun i => i.elim0⟩
    rw [Fintype.sum_subsingleton _ Fin.elim0]
    simp [initDist]

/-- Actual `k`-round transcript distribution `Q(H_k)`. -/
noncomputable def actualHistDist (W₀ : Submodule ℝ (Rows (Word n))) (η : ℝ)
    (g₀ : Word n → ZMod 2) (y : Word n) : (k : ℕ) → Option (Hist n k) → ℝ
  | 0 => initDist
  | k + 1 => stepDist (actualHistDist W₀ η g₀ y k) (actualKernel W₀ η g₀ y)

/-- Ideal `k`-round transcript distribution `P(H_k)`. -/
noncomputable def idealHistDist (g₀ : Word n → ZMod 2) (y : Word n) :
    (k : ℕ) → Option (Hist n k) → ℝ
  | 0 => initDist
  | k + 1 => stepDist (idealHistDist g₀ y k) (idealKernel g₀ y)

theorem actualHistDist_isProb (W₀ : Submodule ℝ (Rows (Word n))) (hW₀ : rowOne ∈ W₀)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (g₀ : Word n → ZMod 2) (y : Word n) :
    ∀ k, IsProbDist (actualHistDist W₀ η g₀ y k)
  | 0 => initDist_isProb
  | k + 1 => by
    apply stepDist_isProbDist (actualHistDist_isProb W₀ hW₀ hη0 hη1 g₀ y k)
    refine ⟨fun h o => ?_, fun h => ?_⟩
    · have hm := (quantum_list_sampling_tv (iterSubspace W₀ h) (iterSubspace_one W₀ hW₀ h)
        hη0 hη1 (iterSignRow g₀ h) (iterSignRow_sq g₀ h) y).1
      exact (listSamplingActual_isProb _ (iterSubspace_one W₀ hW₀ h) hη0 hm _ (iterSignRow_sq g₀ h) y).1 o
    · have hm := (quantum_list_sampling_tv (iterSubspace W₀ h) (iterSubspace_one W₀ hW₀ h)
        hη0 hη1 (iterSignRow g₀ h) (iterSignRow_sq g₀ h) y).1
      exact (listSamplingActual_isProb _ (iterSubspace_one W₀ hW₀ h) hη0 hm _ (iterSignRow_sq g₀ h) y).2

theorem idealHistDist_isProb (g₀ : Word n → ZMod 2) (y : Word n) :
    ∀ k, IsProbDist (idealHistDist g₀ y k)
  | 0 => initDist_isProb
  | k + 1 =>
    stepDist_isProbDist (idealHistDist_isProb g₀ y k)
      ⟨fun h o => (listSamplingIdeal_isProb _ (iterSignRow_sq g₀ h) y).1 o,
       fun h => (listSamplingIdeal_isProb _ (iterSignRow_sq g₀ h) y).2⟩

theorem idealHistDist_none (g₀ : Word n → ZMod 2) (y : Word n) :
    ∀ k, idealHistDist g₀ y k none = 0
  | 0 => rfl
  | k + 1 => by
    simp only [idealHistDist, stepDist, idealKernel, listSamplingIdeal, mul_zero,
      Finset.sum_const_zero, add_zero]
    exact idealHistDist_none g₀ y k

/-- Under the ideal distribution `P`, every supported transcript `h` has exact signs `b_j = s_j(y + t_j)`. -/
theorem idealHistDist_signs_exact (g₀ : Word n → ZMod 2) (y : Word n) :
    ∀ {k : ℕ} (h : Hist n k), idealHistDist g₀ y k (some h) ≠ 0 →
      ∀ j : Fin k, outcomeSign (h j).2 =
        iterSignRow g₀ (fun i : Fin j.val => h (Fin.castLE (by omega) i)) (y + (h j).1) := by
  intro k
  induction k with
  | zero => intro h _ j; exact j.elim0
  | succ k ih =>
    intro h hne j
    simp only [idealHistDist, stepDist, idealKernel, listSamplingIdeal] at hne
    have hinit_ne : idealHistDist g₀ y k (some (Fin.init h)) ≠ 0 := by
      intro h0; exact hne (by simp [h0])
    have hlast_eq : outcomeSign (h (Fin.last k)).2 =
        iterSignRow g₀ (Fin.init h) (y + (h (Fin.last k)).1) := by
      by_contra hneq
      exact hne (by simp [hneq])
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · exact hlast_eq
    · exact ih (Fin.init h) hinit_ne j'

/-- Expected projection error under the ideal distribution `P`: `E_P[e_k] ≤ 2^k e_0`. -/
theorem idealHistDist_expected_error (W₀ : Submodule ℝ (Rows (Word n)))
    (g₀ : Word n → ZMod 2) (y : Word n) :
    ∀ k : ℕ,
      ∑ h : Hist n k, idealHistDist g₀ y k (some h) *
        projectionError (iterSubspace W₀ h) (iterSignRow g₀ h) ≤
      (2 : ℝ) ^ k * projectionError W₀ (iterSignRow g₀ (Fin.elim0 : Hist n 0))
  | 0 => by
    have hsub : Subsingleton (Hist n 0) := ⟨fun a b => funext fun i => i.elim0⟩
    rw [Fintype.sum_subsingleton _ Fin.elim0]
    simp [idealHistDist, initDist, iterSubspace]
  | k + 1 => by
    have ih := idealHistDist_expected_error W₀ g₀ y k
    rw [← (histSuccEquiv k).symm.sum_comp, Fintype.sum_prod_type]
    have hstep : ∀ h : Hist n k,
        ∑ tb : Word n × Bool,
          idealHistDist g₀ y (k + 1) (some ((histSuccEquiv k).symm (h, tb))) *
            projectionError (iterSubspace W₀ ((histSuccEquiv k).symm (h, tb)))
              (iterSignRow g₀ ((histSuccEquiv k).symm (h, tb))) ≤
        idealHistDist g₀ y k (some h) *
          (2 * projectionError (iterSubspace W₀ h) (iterSignRow g₀ h)) := by
      intro h
      rw [Fintype.sum_prod_type]
      have hinner : ∀ t : Word n,
          ∑ b : Bool,
            idealHistDist g₀ y (k + 1) (some (Fin.snoc h (t, b))) *
              projectionError (iterSubspace W₀ (Fin.snoc h (t, b)))
                (iterSignRow g₀ (Fin.snoc h (t, b))) =
          idealHistDist g₀ y k (some h) * (1 / (Fintype.card (Word n) : ℝ)) *
            projectionError (shiftedSpan (iterSubspace W₀ h) t)
              (shiftedProduct (iterSignRow g₀ h) (iterSignRow g₀ h) t) := by
        intro t
        have hW : iterSubspace W₀ (Fin.snoc h (t, true)) = shiftedSpan (iterSubspace W₀ h) t := by
          simp [iterSubspace, Fin.init_snoc, Fin.snoc_last]
        have hWf : iterSubspace W₀ (Fin.snoc h (t, false)) = shiftedSpan (iterSubspace W₀ h) t := by
          simp [iterSubspace, Fin.init_snoc, Fin.snoc_last]
        rw [Fintype.sum_bool]
        simp only [idealHistDist, stepDist, idealKernel, listSamplingIdeal,
          Fin.init_snoc, Fin.snoc_last, iterSignRow_snoc, hW, hWf]
        have hsq := iterSignRow_sq g₀ h (y + t)
        have hcases : iterSignRow g₀ h (y + t) = 1 ∨ iterSignRow g₀ h (y + t) = -1 := by
          have : (iterSignRow g₀ h (y + t) - 1) * (iterSignRow g₀ h (y + t) + 1) = 0 := by nlinarith
          rcases mul_eq_zero.mp this with h1 | h1 <;> [left; right] <;> linarith
        rcases hcases with h1 | h1 <;> simp [outcomeSign, h1] <;> norm_num
      simp_rw [histSuccEquiv, Equiv.coe_fn_symm_mk, hinner]
      have hmean : ∑ t : Word n,
            idealHistDist g₀ y k (some h) * (1 / (Fintype.card (Word n) : ℝ)) *
              projectionError (shiftedSpan (iterSubspace W₀ h) t)
                (shiftedProduct (iterSignRow g₀ h) (iterSignRow g₀ h) t) =
          idealHistDist g₀ y k (some h) *
            uniformMean (fun t : Word n =>
              projectionError (shiftedSpan (iterSubspace W₀ h) t)
                (shiftedProduct (iterSignRow g₀ h) (iterSignRow g₀ h) t)) := by
        unfold uniformMean
        dsimp only
        rw [Finset.sum_div, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro t _; ring
      rw [hmean]
      have hrec := shifted_projectionError_mean (iterSignRow g₀ h) (iterSignRow_sq g₀ h) (iterSubspace W₀ h)
      exact mul_le_mul_of_nonneg_left (hrec.1.trans hrec.2) ((idealHistDist_isProb g₀ y k).1 (some h))
    calc _ ≤ ∑ h : Hist n k, idealHistDist g₀ y k (some h) *
            (2 * projectionError (iterSubspace W₀ h) (iterSignRow g₀ h)) :=
          Finset.sum_le_sum fun h _ => hstep h
      _ = 2 * ∑ h : Hist n k, idealHistDist g₀ y k (some h) *
            projectionError (iterSubspace W₀ h) (iterSignRow g₀ h) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro h _; ring
      _ ≤ 2 * ((2 : ℝ) ^ k * projectionError W₀ (iterSignRow g₀ (Fin.elim0 : Hist n 0))) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (2 : ℝ) ^ (k + 1) * projectionError W₀ (iterSignRow g₀ (Fin.elim0 : Hist n 0)) := by
          rw [pow_succ]; ring

/-- Jensen's inequality for `Real.sqrt` under a finite probability distribution `μ`. -/
theorem prob_sqrt_expectation_le {α : Type*} [Fintype α]
    {μ : α → ℝ} (hμ_nn : ∀ a, 0 ≤ μ a) (hμ_sum : ∑ a, μ a ≤ 1)
    {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a, μ a * Real.sqrt (f a) ≤ Real.sqrt (∑ a, μ a * f a) := by
  have hsum_nn : 0 ≤ ∑ a, μ a * Real.sqrt (f a) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hμ_nn a) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hsum_nn]
  apply Real.sqrt_le_sqrt
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (univ : Finset α))
    (f := fun a => Real.sqrt (μ a)) (g := fun a => Real.sqrt (μ a) * Real.sqrt (f a))
  have hlhs : ∑ a, Real.sqrt (μ a) * (Real.sqrt (μ a) * Real.sqrt (f a)) =
      ∑ a, μ a * Real.sqrt (f a) := by
    apply Finset.sum_congr rfl; intro a _
    rw [← mul_assoc, Real.mul_self_sqrt (hμ_nn a)]
  have hr1 : ∑ a, Real.sqrt (μ a) ^ 2 = ∑ a, μ a := by
    apply Finset.sum_congr rfl; intro a _; exact Real.sq_sqrt (hμ_nn a)
  have hr2 : ∑ a, (Real.sqrt (μ a) * Real.sqrt (f a)) ^ 2 = ∑ a, μ a * f a := by
    apply Finset.sum_congr rfl; intro a _
    rw [mul_pow, Real.sq_sqrt (hμ_nn a), Real.sq_sqrt (hf a)]
  rw [hlhs, hr1, hr2] at hcs
  have hmf_nn : 0 ≤ ∑ a, μ a * f a := Finset.sum_nonneg fun a _ => mul_nonneg (hμ_nn a) (hf a)
  nlinarith

/-- Hybrid telescoping bound (eq. (5)):
`TV(Q(H_k), P(H_k)) ≤ ∑_{j < k} (3η + √(2^{j+1} e_0))`. -/
theorem hybrid_telescoping_tv (W₀ : Submodule ℝ (Rows (Word n))) (hW₀ : rowOne ∈ W₀)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (g₀ : Word n → ZMod 2) (y : Word n) :
    ∀ k : ℕ,
      tvDist (actualHistDist W₀ η g₀ y k) (idealHistDist g₀ y k) ≤
        ∑ j ∈ Finset.range k,
          (3 * η + Real.sqrt ((2 : ℝ) ^ (j + 1) * projectionError W₀ (iterSignRow g₀ (Fin.elim0 : Hist n 0))))
  | 0 => by
    simp [actualHistDist, idealHistDist, tvDist]
  | k + 1 => by
    have ih := hybrid_telescoping_tv W₀ hW₀ hη0 hη1 g₀ y k
    have hK_prob : IsProbKernel (actualKernel W₀ η g₀ y (k := k)) := by
      refine ⟨fun h o => ?_, fun h => ?_⟩
      · have hm := (quantum_list_sampling_tv (iterSubspace W₀ h) (iterSubspace_one W₀ hW₀ h)
          hη0 hη1 (iterSignRow g₀ h) (iterSignRow_sq g₀ h) y).1
        exact (listSamplingActual_isProb _ (iterSubspace_one W₀ hW₀ h) hη0 hm _ (iterSignRow_sq g₀ h) y).1 o
      · have hm := (quantum_list_sampling_tv (iterSubspace W₀ h) (iterSubspace_one W₀ hW₀ h)
          hη0 hη1 (iterSignRow g₀ h) (iterSignRow_sq g₀ h) y).1
        exact (listSamplingActual_isProb _ (iterSubspace_one W₀ hW₀ h) hη0 hm _ (iterSignRow_sq g₀ h) y).2
    have hP_prob := idealHistDist_isProb g₀ y k
    have hP_sum_some : ∑ h : Hist n k, idealHistDist g₀ y k (some h) = 1 := by
      have htot := hP_prob.2
      rw [Fintype.sum_option, idealHistDist_none, zero_add] at htot
      exact htot
    have hstep_tv : tvDist (stepDist (idealHistDist g₀ y k) (actualKernel W₀ η g₀ y))
          (stepDist (idealHistDist g₀ y k) (idealKernel g₀ y)) ≤
        3 * η + Real.sqrt ((2 : ℝ) ^ (k + 1) * projectionError W₀ (iterSignRow g₀ (Fin.elim0 : Hist n 0))) := by
      calc tvDist (stepDist (idealHistDist g₀ y k) (actualKernel W₀ η g₀ y))
              (stepDist (idealHistDist g₀ y k) (idealKernel g₀ y))
          ≤ ∑ h : Hist n k, idealHistDist g₀ y k (some h) *
              tvDist (actualKernel W₀ η g₀ y h) (idealKernel g₀ y h) :=
            tvDist_stepDist_right_le hP_prob.1 _ _
        _ ≤ ∑ h : Hist n k, idealHistDist g₀ y k (some h) *
              (3 * η + Real.sqrt (2 * projectionError (iterSubspace W₀ h) (iterSignRow g₀ h))) := by
            apply Finset.sum_le_sum; intro h _
            apply mul_le_mul_of_nonneg_left _ (hP_prob.1 (some h))
            exact (quantum_list_sampling_tv (iterSubspace W₀ h) (iterSubspace_one W₀ hW₀ h)
              hη0 hη1 (iterSignRow g₀ h) (iterSignRow_sq g₀ h) y).2.1
        _ = 3 * η + ∑ h : Hist n k, idealHistDist g₀ y k (some h) *
              Real.sqrt (2 * projectionError (iterSubspace W₀ h) (iterSignRow g₀ h)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hP_sum_some, one_mul]
        _ ≤ 3 * η + Real.sqrt (∑ h : Hist n k, idealHistDist g₀ y k (some h) *
              (2 * projectionError (iterSubspace W₀ h) (iterSignRow g₀ h))) := by
            gcongr
            exact prob_sqrt_expectation_le (fun h => hP_prob.1 (some h)) hP_sum_some.le
              (fun h => mul_nonneg (by norm_num) (projectionError_nonneg _ _))
        _ ≤ 3 * η + Real.sqrt ((2 : ℝ) ^ (k + 1) *
              projectionError W₀ (iterSignRow g₀ (Fin.elim0 : Hist n 0))) := by
            gcongr
            have hexp := idealHistDist_expected_error W₀ g₀ y k
            have hrew : ∑ h : Hist n k, idealHistDist g₀ y k (some h) *
                  (2 * projectionError (iterSubspace W₀ h) (iterSignRow g₀ h)) =
                2 * ∑ h : Hist n k, idealHistDist g₀ y k (some h) *
                  projectionError (iterSubspace W₀ h) (iterSignRow g₀ h) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro h _; ring
            rw [hrew, pow_succ]
            linarith
    rw [Finset.sum_range_succ]
    calc tvDist (actualHistDist W₀ η g₀ y (k + 1)) (idealHistDist g₀ y (k + 1))
        ≤ tvDist (stepDist (actualHistDist W₀ η g₀ y k) (actualKernel W₀ η g₀ y))
            (stepDist (idealHistDist g₀ y k) (actualKernel W₀ η g₀ y)) +
          tvDist (stepDist (idealHistDist g₀ y k) (actualKernel W₀ η g₀ y))
            (stepDist (idealHistDist g₀ y k) (idealKernel g₀ y)) :=
          tvDist_triangle _ _ _
      _ ≤ tvDist (actualHistDist W₀ η g₀ y k) (idealHistDist g₀ y k) +
          (3 * η + Real.sqrt ((2 : ℝ) ^ (k + 1) *
            projectionError W₀ (iterSignRow g₀ (Fin.elim0 : Hist n 0)))) :=
          add_le_add (tvDist_stepDist_left_le _ _ hK_prob) hstep_tv
      _ ≤ _ := by linarith

/-- Numerical error budget (eq. (6)):
for every `d ≥ 1`, `1/64 + (d-1)/(100 d) + ∑_{k=0}^{d-2} √(2^{k+1} * 2^{-d} / 64) < 1/3`. -/
theorem parseval_error_budget_lt_third {d : ℕ} (hd : 1 ≤ d) :
    (1 / 64 : ℝ) + (3 * ((d - 1 : ℕ) : ℝ) * (1 / (300 * (d : ℝ)))) +
      ∑ k ∈ Finset.range (d - 1), Real.sqrt ((2 : ℝ) ^ (k + 1) * ((2 : ℝ)⁻¹ ^ d / 64)) < 1 / 3 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hterm2 : 3 * ((d - 1 : ℕ) : ℝ) * (1 / (300 * (d : ℝ))) < 1 / 100 := by
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
    rw [hcast]
    rw [show 3 * ((d : ℝ) - 1) * (1 / (300 * (d : ℝ))) = ((d : ℝ) - 1) / (100 * (d : ℝ)) by
      field_simp [hd_pos.ne']; ring]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  -- Geometric series bound on the sqrt sum: ∑_{k=0}^{d-2} (1/8) * (1/√2)^{d - 1 - k} < (√2 + 1) / 8
  let r : ℝ := 1 / Real.sqrt 2
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := by
    dsimp [r]
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact this
  have hgeom : ∑ k ∈ Finset.range (d - 1), Real.sqrt ((2 : ℝ) ^ (k + 1) * ((2 : ℝ)⁻¹ ^ d / 64)) ≤
      (1 / 8 : ℝ) * (r / (1 - r)) := by
    have hterm : ∀ k ∈ Finset.range (d - 1),
        Real.sqrt ((2 : ℝ) ^ (k + 1) * ((2 : ℝ)⁻¹ ^ d / 64)) = (1 / 8 : ℝ) * r ^ (d - 1 - k) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hsq : ((1 / 8 : ℝ) * r ^ (d - 1 - k)) ^ 2 = (2 : ℝ) ^ (k + 1) * ((2 : ℝ)⁻¹ ^ d / 64) := by
        rw [mul_pow, ← pow_mul, mul_comm (d - 1 - k) 2, pow_mul]
        have h1s : r ^ 2 = 1 / 2 := by
          dsimp [r]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        rw [h1s]
        have hsum_exp : d = (d - 1 - k) + (k + 1) := by omega
        have hpow : (2 : ℝ)⁻¹ ^ d = (2 : ℝ)⁻¹ ^ (d - 1 - k) * (2 : ℝ)⁻¹ ^ (k + 1) := by
          rw [← pow_add, ← hsum_exp]
        have hcancel : (2 : ℝ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ (k + 1) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
        rw [hpow]
        simp_rw [one_div]
        calc ((8 : ℝ)⁻¹) ^ 2 * (2 : ℝ)⁻¹ ^ (d - 1 - k)
            = ((2 : ℝ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ (k + 1)) * ((2 : ℝ)⁻¹ ^ (d - 1 - k) / 64) := by
              rw [hcancel, one_mul]; ring
          _ = (2 : ℝ) ^ (k + 1) * ((2 : ℝ)⁻¹ ^ (d - 1 - k) * (2 : ℝ)⁻¹ ^ (k + 1) / 64) := by ring
      rw [← hsq, Real.sqrt_sq (mul_nonneg (by norm_num) (pow_nonneg hr_pos.le _))]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    -- Reindex j = d - 1 - k running from 1 to d - 1
    have hsum_le : ∑ k ∈ Finset.range (d - 1), r ^ (d - 1 - k) ≤ r / (1 - r) := by
      have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt1
      rw [le_div_iff₀ h1mr]
      have htele_gen : ∀ m : ℕ, (∑ k ∈ Finset.range m, r ^ (m - k)) * (1 - r) = r - r ^ (m + 1) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, add_mul]
          have hshift : ∑ k ∈ Finset.range m, r ^ (m + 1 - k) =
              r * ∑ k ∈ Finset.range m, r ^ (m - k) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.mem_range] at hk
            have : m + 1 - k = (m - k) + 1 := by omega
            rw [this, pow_succ, mul_comm]
          rw [hshift, mul_assoc, ihm]
          simp only [Nat.add_sub_self_left, pow_one]
          ring
      have htele := htele_gen (d - 1)
      rw [Nat.sub_add_cancel hd] at htele
      rw [htele]
      have : 0 ≤ r ^ d := pow_nonneg hr_pos.le d
      linarith
    exact hsum_le
  -- Bound r / (1 - r) = √2 + 1 < 2.415
  have hr_val : r / (1 - r) = Real.sqrt 2 + 1 := by
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h1mr : 1 - r ≠ 0 := (sub_pos.mpr hr_lt1).ne'
    rw [div_eq_iff h1mr]
    dsimp [r]
    field_simp [hs2]
    nlinarith [hs2_sq]
  have hsqrt2_lt : Real.sqrt 2 < 1.415 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- Phase 2 deterministic Parseval output given a `(d-1)`-round transcript. -/
noncomputable def phase2Output {d : ℕ} (W₀ : Submodule ℝ (Rows (Word n)))
    (g₀ : Word n → ZMod 2) (hg : g₀ ∈ booleanDegreeSpace n d) (hd : 1 ≤ d)
    (y : Word n) : Option (Hist n (d - 1)) → Option (ZMod 2)
  | none => none
  | some h =>
    let W := iterSubspace W₀ h
    let g_last := iterBoolRow g₀ h
    have hdeg1 : g_last ∈ booleanDegreeSpace n 1 := by
      have := iterBoolRow_degree hg h
      rwa [show d - (d - 1) = 1 by omega] at this
    let c := (degree_one_scalar_sign_character hdeg1).choose
    let a := (degree_one_scalar_sign_character hdeg1).choose_spec.choose
    let a' : Word n := if a ∈ walshList W (1 / 2 : ℝ) then a else 0
    let c' : ZMod 2 := if a ∈ walshList W (1 / 2 : ℝ) then c else 0
    let prodB : ℝ := ∏ j : Fin (d - 1), outcomeSign (h j).2
    let sHat : ℝ := binarySign c' * walshCharacter a' y * prodB
    some (if sHat = 1 then 0 else 1)

/-- Theorem 1 (Full Parseval Last-Step Collapse):
For any total Boolean function `f : X → Word n → ZMod 2` of one-sided degree `≤ d` (`d ≥ 1`)
and any `R`-dimensional subspace `V` with `max_x dist₂(S_x, V)² ≤ 2^{-d} / 64`:
1. The `(d-1)`-round Lemma 1 + Phase 2 classical Parseval protocol achieves error `< 1/3`
   on every input `(x, y)` (when Bob outputs `0` on abort);
2. The final classical message requires at most `⌈log₂(4 D_{d-1})⌉ ≤ ⌈2^{d-1} log₂(R + 1)⌉ + 2` bits;
3. The total communication cost across all `d - 1` quantum rounds and the final classical round
   is bounded by `C * 2^{d-1} * log₂(R + 2)` with an explicit universal constant `C`. -/
theorem parseval_last_step_collapse {X : Type*} {n d : ℕ} (hd : 1 ≤ d)
    (f : X → Word n → ZMod 2) (hdeg : ∀ x, f x ∈ booleanDegreeSpace n d)
    (V : Submodule ℝ (Rows (Word n)))
    (herror : ∀ x, projectionError V (WithLp.toLp 2 fun z => binarySign (f x z)) ≤
      (2 : ℝ)⁻¹ ^ d / 64) :
    let W₀ : Submodule ℝ (Rows (Word n)) := V ⊔ Submodule.span ℝ {rowOne}
    let η : ℝ := 1 / (300 * (d : ℝ))
    let R : ℕ := Module.finrank ℝ V
    -- 1. Dimension bound on W₀ and final classical Parseval message bit-length
    Module.finrank ℝ W₀ ≤ R + 1 ∧
    (∀ h : Hist n (d - 1),
      bitLen (4 * Module.finrank ℝ (iterSubspace W₀ h)) ≤
        ⌈(2 : ℝ) ^ (d - 1) * Real.logb 2 ((R : ℝ) + 1)⌉₊ + 2) ∧
    -- 2. Bounded-error correctness (< 1/3) on every input (x, y)
    (∀ x y,
      ∑ o : Option (Hist n (d - 1)),
        (if (phase2Output W₀ (f x) (hdeg x) hd y o).getD 0 ≠ f x y
         then actualHistDist W₀ η (f x) y (d - 1) o else 0) < 1 / 3) ∧
    -- 3. Explicit O(2^{d-1} log₂(R + 2)) worst-case communication cost bound
    ((∑ k ∈ Finset.range (d - 1),
        listSamplingRoundCost ((R + 1) ^ (2 ^ k)) η) +
      bitLen (4 * (R + 1) ^ (2 ^ (d - 1))) : ℝ) ≤
        100 * (2 : ℝ) ^ (d - 1) * Real.logb 2 ((R : ℝ) + 2) := by
  intro W₀ η R
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hη0 : 0 < η := by dsimp [η]; positivity
  have hη1 : η < 1 := by
    dsimp [η]
    rw [div_lt_one (by positivity)]
    linarith
  have hW₀_one : rowOne ∈ W₀ :=
    Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have hW₀_dim : Module.finrank ℝ W₀ ≤ R + 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span ℝ {rowOne})
    have hspan : Module.finrank ℝ (Submodule.span ℝ {rowOne} : Submodule ℝ (Rows (Word n))) ≤ 1 := by
      by_cases h0 : (rowOne : Rows (Word n)) = 0
      · rw [h0, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
      · rw [finrank_span_singleton h0]
    dsimp only [W₀, R] at h1 ⊢
    omega
  have hW₀_err : ∀ x, projectionError W₀ (WithLp.toLp 2 fun z => binarySign (f x z)) ≤
      (2 : ℝ)⁻¹ ^ d / 64 := by
    intro x
    have hle : projectionError W₀ (WithLp.toLp 2 fun z => binarySign (f x z)) ≤
        projectionError V (WithLp.toLp 2 fun z => binarySign (f x z)) := by
      have hv_mem : V.starProjection (WithLp.toLp 2 fun z => binarySign (f x z)) ∈ W₀ :=
        Submodule.mem_sup_left (V.starProjection_apply_mem _)
      have h1 := projectionError_le_of_mem W₀ (WithLp.toLp 2 fun z => binarySign (f x z))
        (V.starProjection (WithLp.toLp 2 fun z => binarySign (f x z))) hv_mem
      have h2 : uniformMean (fun z =>
            ((WithLp.toLp 2 fun z => binarySign (f x z)) z -
              (V.starProjection (WithLp.toLp 2 fun z => binarySign (f x z))) z) ^ 2) =
          projectionError V (WithLp.toLp 2 fun z => binarySign (f x z)) := by
        unfold uniformMean projectionError
        rw [EuclideanSpace.real_norm_sq_eq]
        rfl
      rwa [h2] at h1
    exact hle.trans (herror x)
  -- Final classical message bit-length bound
  have hfinal_bits : ∀ h : Hist n (d - 1),
      bitLen (4 * Module.finrank ℝ (iterSubspace W₀ h)) ≤
        ⌈(2 : ℝ) ^ (d - 1) * Real.logb 2 ((R : ℝ) + 1)⌉₊ + 2 := by
    intro h
    have hD_pos : 1 ≤ Module.finrank ℝ (iterSubspace W₀ h) := by
      have h1ne : (rowOne : Rows (Word n)) ≠ 0 := by
        intro h0
        have := congrArg (fun v : Rows (Word n) => v 0) h0
        simp [rowOne] at this
      exact Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨rowOne, iterSubspace_one W₀ hW₀_one h⟩, by simpa using h1ne⟩
    rw [bitLen_four_mul hD_pos]
    apply Nat.add_le_add_right
    have hdim_le : Module.finrank ℝ (iterSubspace W₀ h) ≤ (R + 1) ^ (2 ^ (d - 1)) := by
      calc Module.finrank ℝ (iterSubspace W₀ h)
          ≤ (Module.finrank ℝ W₀) ^ (2 ^ (d - 1)) := iterSubspace_finrank W₀ h
        _ ≤ (R + 1) ^ (2 ^ (d - 1)) := Nat.pow_le_pow_left hW₀_dim _
    rw [bitLen_le_iff hD_pos]
    have hR1 : (1 : ℝ) ≤ (R : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) R]
    have hceil : (2 : ℝ) ^ (d - 1) * Real.logb 2 ((R : ℝ) + 1) ≤
        (⌈(2 : ℝ) ^ (d - 1) * Real.logb 2 ((R : ℝ) + 1)⌉₊ : ℝ) := Nat.le_ceil _
    have hpow : ((R : ℝ) + 1) ^ (2 ^ (d - 1)) ≤
        (2 : ℝ) ^ (⌈(2 : ℝ) ^ (d - 1) * Real.logb 2 ((R : ℝ) + 1)⌉₊ : ℕ) := by
      have hlog_eq : Real.logb 2 (((R : ℝ) + 1) ^ (2 ^ (d - 1))) =
          (2 : ℝ) ^ (d - 1) * Real.logb 2 ((R : ℝ) + 1) := by
        rw [Real.logb_pow]; push_cast; rfl
      have hmono := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hceil
      rw [← hlog_eq, Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
        Real.rpow_natCast, hlog_eq] at hmono
      exact hmono
    have hcast : (Module.finrank ℝ (iterSubspace W₀ h) : ℝ) ≤
        (2 : ℝ) ^ (⌈(2 : ℝ) ^ (d - 1) * Real.logb 2 ((R : ℝ) + 1)⌉₊ : ℕ) :=
      (by exact_mod_cast hdim_le : (Module.finrank ℝ (iterSubspace W₀ h) : ℝ) ≤ ((R : ℝ) + 1) ^ (2 ^ (d - 1))).trans hpow
    exact_mod_cast hcast
  -- Bounded-error correctness (< 1/3)
  have hcorrect : ∀ x y,
      ∑ o : Option (Hist n (d - 1)),
        (if (phase2Output W₀ (f x) (hdeg x) hd y o).getD 0 ≠ f x y
         then actualHistDist W₀ η (f x) y (d - 1) o else 0) < 1 / 3 := by
    intro x y
    let bad : Option (Hist n (d - 1)) → Prop := fun o =>
      (phase2Output W₀ (f x) (hdeg x) hd y o).getD 0 ≠ f x y
    let Q := actualHistDist W₀ η (f x) y (d - 1)
    let P := idealHistDist (f x) y (d - 1)
    have hQ_prob := actualHistDist_isProb W₀ hW₀_one hη0 hη1 (f x) y (d - 1)
    have hP_prob := idealHistDist_isProb (f x) y (d - 1)
    -- Step A: Pr_Q(bad) ≤ Pr_P(bad) + TV(Q, P)
    have htv_event : (∑ o, if bad o then Q o else 0) ≤
        (∑ o, if bad o then P o else 0) + tvDist Q P := by
      have hdiff : (∑ o, if bad o then Q o else 0) - (∑ o, if bad o then P o else 0) =
          ∑ o, if bad o then Q o - P o else 0 := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro o _; split_ifs <;> ring
      have hcompl : (∑ o, if bad o then Q o - P o else 0) =
          -(∑ o, if ¬ bad o then Q o - P o else 0) := by
        have htot : (∑ o, if bad o then Q o - P o else 0) + (∑ o, if ¬ bad o then Q o - P o else 0) = 0 := by
          rw [← Finset.sum_add_distrib]
          have : ∀ o, (if bad o then Q o - P o else 0) + (if ¬ bad o then Q o - P o else 0) = Q o - P o := by
            intro o; by_cases hb : bad o <;> simp [hb]
          simp_rw [this]
          rw [Finset.sum_sub_distrib, hQ_prob.2, hP_prob.2, sub_self]
        linarith
      have h1 : (∑ o, if bad o then Q o - P o else 0) ≤ ∑ o, if bad o then |Q o - P o| else 0 := by
        apply Finset.sum_le_sum; intro o _; split_ifs
        · exact le_abs_self _
        · exact le_rfl
      have h2 : (∑ o, if bad o then Q o - P o else 0) ≤ ∑ o, if ¬ bad o then |Q o - P o| else 0 := by
        rw [hcompl, ← Finset.sum_neg_distrib]
        apply Finset.sum_le_sum; intro o _
        by_cases hb : bad o
        · simp [hb]
        · simp only [hb, not_false_eq_true, ite_true]
          exact neg_le_abs _
      have hadd : (∑ o, if bad o then |Q o - P o| else 0) +
          (∑ o, if ¬ bad o then |Q o - P o| else 0) = ∑ o, |Q o - P o| := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro o _; by_cases hb : bad o <;> simp [hb]
      unfold tvDist
      linarith
    -- Step B: Under P, bad(some h) implies projectionError > 1/2
    have hP_bad : ∑ o, (if bad o then P o else 0) ≤
        (2 : ℝ) ^ d * projectionError W₀ (iterSignRow (f x) (Fin.elim0 : Hist n 0)) := by
      rw [Fintype.sum_option]
      have hnone0 : (if bad none then P none else 0) = 0 := by
        simp [P, idealHistDist_none]
      rw [hnone0, zero_add]
      have hmarkov : ∀ h : Hist n (d - 1),
          (if bad (some h) then P (some h) else 0) ≤
            2 * (P (some h) * projectionError (iterSubspace W₀ h) (iterSignRow (f x) h)) := by
        intro h
        by_cases hb : bad (some h)
        · simp only [hb, ite_true]
          by_cases hP0 : P (some h) = 0
          · simp [hP0]
          · -- Since P(some h) ≠ 0, signs are exact; if e_{d-1} ≤ 1/2 then output = f x y, contradiction
            have herr_gt : (1 / 2 : ℝ) < projectionError (iterSubspace W₀ h) (iterSignRow (f x) h) := by
              by_contra hle
              push Not at hle
              apply hb
              dsimp only [phase2Output]
              have hdeg1 : iterBoolRow (f x) h ∈ booleanDegreeSpace n 1 := by
                have := iterBoolRow_degree (hdeg x) h
                rwa [show d - (d - 1) = 1 by omega] at this
              let c := (degree_one_scalar_sign_character hdeg1).choose
              let a := (degree_one_scalar_sign_character hdeg1).choose_spec.choose
              have hchar : ∀ z, binarySign (iterBoolRow (f x) h z) =
                  binarySign c * walshCharacter a z :=
                (degree_one_scalar_sign_character hdeg1).choose_spec.choose_spec
              have hrow : iterSignRow (f x) h = binarySign c • walshRow a := by
                ext z; exact hchar z
              have hmem : a ∈ walshList (iterSubspace W₀ h) (1 / 2 : ℝ) := by
                have h1 := (walshList_mem_iff_error (iterSubspace W₀ h) c a (1 / 2 : ℝ)).mpr
                  (hrow ▸ hle)
                rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h1
              change (if (binarySign (if a ∈ walshList (iterSubspace W₀ h) (1 / 2) then c else 0) *
                  walshCharacter (if a ∈ walshList (iterSubspace W₀ h) (1 / 2) then a else 0) y *
                  ∏ j : Fin (d - 1), outcomeSign (h j).2) = 1 then (0 : ZMod 2) else 1) = f x y
              simp only [hmem, ite_true]
              -- Telescope: binarySign c * walshCharacter a y * ∏ b_j = binarySign (f x y)
              have hexact := idealHistDist_signs_exact (f x) y h hP0
              have hprod : (∏ j : Fin (d - 1), outcomeSign (h j).2) =
                  ∏ j : Fin (d - 1),
                    iterSignRow (f x) (fun i : Fin j.val => h (Fin.castLE (by omega) i)) (y + (h j).1) :=
                Finset.prod_congr rfl fun j _ => hexact j
              have htele : binarySign c * walshCharacter a y * (∏ j : Fin (d - 1), outcomeSign (h j).2) =
                  binarySign (f x y) := by
                rw [hprod, ← hchar y]
                exact iterSignRow_telescope (f x) y h
              rw [htele]
              exact decode_binarySign (f x y)
            have hP_pos : 0 < P (some h) := lt_of_le_of_ne (hP_prob.1 (some h)) (Ne.symm hP0)
            nlinarith
        · simp only [hb, ite_false]
          exact mul_nonneg (by norm_num) (mul_nonneg (hP_prob.1 (some h)) (projectionError_nonneg _ _))
      calc ∑ h : Hist n (d - 1), (if bad (some h) then P (some h) else 0)
          ≤ ∑ h : Hist n (d - 1),
              2 * (P (some h) * projectionError (iterSubspace W₀ h) (iterSignRow (f x) h)) :=
            Finset.sum_le_sum fun h _ => hmarkov h
        _ = 2 * ∑ h : Hist n (d - 1),
              P (some h) * projectionError (iterSubspace W₀ h) (iterSignRow (f x) h) := by
            rw [← Finset.mul_sum]
        _ ≤ 2 * ((2 : ℝ) ^ (d - 1) * projectionError W₀ (iterSignRow (f x) (Fin.elim0 : Hist n 0))) :=
            mul_le_mul_of_nonneg_left (idealHistDist_expected_error W₀ (f x) y (d - 1)) (by norm_num)
        _ = (2 : ℝ) ^ d * projectionError W₀ (iterSignRow (f x) (Fin.elim0 : Hist n 0)) := by
            rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hd]
    -- Step C: Combine with hybrid telescoping and numerical budget
    have htele_tv := hybrid_telescoping_tv W₀ hW₀_one hη0 hη1 (f x) y (d - 1)
    have he0_le : projectionError W₀ (iterSignRow (f x) (Fin.elim0 : Hist n 0)) ≤ (2 : ℝ)⁻¹ ^ d / 64 :=
      hW₀_err x
    have h2d_e0 : (2 : ℝ) ^ d * projectionError W₀ (iterSignRow (f x) (Fin.elim0 : Hist n 0)) ≤ 1 / 64 := by
      calc (2 : ℝ) ^ d * projectionError W₀ (iterSignRow (f x) (Fin.elim0 : Hist n 0))
          ≤ (2 : ℝ) ^ d * ((2 : ℝ)⁻¹ ^ d / 64) :=
            mul_le_mul_of_nonneg_left he0_le (by positivity)
        _ = 1 / 64 := by
            rw [← mul_div_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
    have hsum_le : ∑ j ∈ Finset.range (d - 1),
          (3 * η + Real.sqrt ((2 : ℝ) ^ (j + 1) * projectionError W₀ (iterSignRow (f x) (Fin.elim0 : Hist n 0)))) ≤
        3 * ((d - 1 : ℕ) : ℝ) * η +
          ∑ j ∈ Finset.range (d - 1), Real.sqrt ((2 : ℝ) ^ (j + 1) * ((2 : ℝ)⁻¹ ^ d / 64)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h1 : ((d - 1 : ℕ) : ℝ) * (3 * η) = 3 * ((d - 1 : ℕ) : ℝ) * η := by ring
      rw [h1]
      gcongr with j _
    have hbud := parseval_error_budget_lt_third hd
    linarith
  -- Communication cost bound: ≤ 100 * 2^{d-1} * log₂(R + 2)
  have hcomm : ((∑ k ∈ Finset.range (d - 1),
        listSamplingRoundCost ((R + 1) ^ (2 ^ k)) η) +
      bitLen (4 * (R + 1) ^ (2 ^ (d - 1))) : ℝ) ≤
        100 * (2 : ℝ) ^ (d - 1) * Real.logb 2 ((R : ℝ) + 2) := by
    have hlogR2_ge1 : 1 ≤ Real.logb 2 ((R : ℝ) + 2) := by
      rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) R])
    have hlogR1_le : Real.logb 2 ((R : ℝ) + 1) ≤ Real.logb 2 ((R : ℝ) + 2) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    -- Bound each round k: listSamplingRoundCost D_k η ≤ 3 * 2^k * logb 2 (R+2) + 4 * logb 2 (300*d) + 8
    have hround : ∀ k : ℕ,
        (listSamplingRoundCost ((R + 1) ^ (2 ^ k)) η : ℝ) ≤
          3 * (2 : ℝ) ^ k * Real.logb 2 ((R : ℝ) + 2) + 4 * Real.logb 2 (300 * (d : ℝ)) + 8 := by
      intro k
      let Dk := (R + 1) ^ (2 ^ k)
      have hDk_ge1 : 1 ≤ Dk := Nat.one_le_pow _ _ (by omega)
      have hDk_r : (1 : ℝ) ≤ (Dk : ℝ) := by exact_mod_cast hDk_ge1
      have hlogDk : Real.logb 2 (Dk : ℝ) ≤ (2 : ℝ) ^ k * Real.logb 2 ((R : ℝ) + 2) := by
        dsimp [Dk]
        rw [Nat.cast_pow, Real.logb_pow]
        push_cast
        exact mul_le_mul_of_nonneg_left hlogR1_le (by positivity)
      -- bitLen (2*Dk + 1) ≤ logb 2 (4*Dk) + 1 = logb 2 Dk + 3
      have hb1 : (bitLen (2 * Dk + 1) : ℝ) ≤ Real.logb 2 (Dk : ℝ) + 3 := by
        have hle : (bitLen (2 * Dk + 1) : ℝ) ≤ Real.logb 2 ((2 * Dk + 1 : ℕ) : ℝ) + 1 :=
          bitLen_le_logb_add_one (by omega)
        have h21 : ((2 * Dk + 1 : ℕ) : ℝ) ≤ 4 * (Dk : ℝ) := by push_cast; linarith
        have hlog4 : Real.logb 2 ((2 * Dk + 1 : ℕ) : ℝ) ≤ Real.logb 2 (4 * (Dk : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h21
        have hlog4_eq : Real.logb 2 (4 * (Dk : ℝ)) = 2 + Real.logb 2 (Dk : ℝ) := by
          rw [Real.logb_mul (by norm_num) (by positivity)]
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]
          ring
        linarith
      -- bitLen (2 * listSize Dk η + 1) ≤ 2 * logb 2 Dk + 4 * logb 2 (300*d) + 5
      have hb2 : (bitLen (2 * listSize Dk η + 1) : ℝ) ≤
          2 * Real.logb 2 (Dk : ℝ) + 4 * Real.logb 2 (300 * (d : ℝ)) + 5 := by
        have hle : (bitLen (2 * listSize Dk η + 1) : ℝ) ≤
            Real.logb 2 ((2 * listSize Dk η + 1 : ℕ) : ℝ) + 1 :=
          bitLen_le_logb_add_one (by omega)
        have hm_le : (listSize Dk η : ℝ) ≤ ((Dk : ℝ) ^ 2) / (η ^ 4) + 1 := by
          unfold listSize
          exact (Nat.ceil_lt_add_one (by positivity)).le
        have hηinv : 1 / (η ^ 4) = (300 * (d : ℝ)) ^ 4 := by
          dsimp [η]; field_simp
        have hval_ge1 : (1 : ℝ) ≤ (Dk : ℝ) ^ 2 * (300 * (d : ℝ)) ^ 4 := by
          have : (1 : ℝ) ≤ 300 * (d : ℝ) := by linarith
          nlinarith [one_le_pow₀ hDk_r (n := 2), one_le_pow₀ this (n := 4)]
        have harg_le : ((2 * listSize Dk η + 1 : ℕ) : ℝ) ≤
            16 * ((Dk : ℝ) ^ 2 * (300 * (d : ℝ)) ^ 4) := by
          push_cast
          have hdiv : ((Dk : ℝ) ^ 2) / (η ^ 4) = (Dk : ℝ) ^ 2 * (300 * (d : ℝ)) ^ 4 := by
            rw [div_eq_mul_one_div, hηinv]
          linarith
        have hlog_le : Real.logb 2 ((2 * listSize Dk η + 1 : ℕ) : ℝ) ≤
            Real.logb 2 (16 * ((Dk : ℝ) ^ 2 * (300 * (d : ℝ)) ^ 4)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) harg_le
        have hlog_eq : Real.logb 2 (16 * ((Dk : ℝ) ^ 2 * (300 * (d : ℝ)) ^ 4)) =
            4 + 2 * Real.logb 2 (Dk : ℝ) + 4 * Real.logb 2 (300 * (d : ℝ)) := by
          rw [Real.logb_mul (by norm_num) (by positivity),
            Real.logb_mul (by positivity) (by positivity),
            Real.logb_pow, Real.logb_pow,
            show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]
          push_cast; ring
        linarith
      unfold listSamplingRoundCost
      push_cast
      linarith
    -- Sum over k ∈ range (d - 1)
    have hsum_rounds : (∑ k ∈ Finset.range (d - 1),
          (listSamplingRoundCost ((R + 1) ^ (2 ^ k)) η : ℝ)) ≤
        3 * (2 : ℝ) ^ (d - 1) * Real.logb 2 ((R : ℝ) + 2) +
          ((d - 1 : ℕ) : ℝ) * (4 * Real.logb 2 (300 * (d : ℝ)) + 8) := by
      calc _ ≤ ∑ k ∈ Finset.range (d - 1),
              (3 * (2 : ℝ) ^ k * Real.logb 2 ((R : ℝ) + 2) + (4 * Real.logb 2 (300 * (d : ℝ)) + 8)) :=
            Finset.sum_le_sum fun k _ => by linarith [hround k]
        _ = (∑ k ∈ Finset.range (d - 1), (2 : ℝ) ^ k) * (3 * Real.logb 2 ((R : ℝ) + 2)) +
              ((d - 1 : ℕ) : ℝ) * (4 * Real.logb 2 (300 * (d : ℝ)) + 8) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              Finset.sum_mul]
            congr 1; apply Finset.sum_congr rfl; intro k _; ring
        _ ≤ (2 : ℝ) ^ (d - 1) * (3 * Real.logb 2 ((R : ℝ) + 2)) +
              ((d - 1 : ℕ) : ℝ) * (4 * Real.logb 2 (300 * (d : ℝ)) + 8) := by
            have hgeo : ∑ k ∈ Finset.range (d - 1), (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (d - 1) := by
              have h := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (d - 1)
              rw [h]; norm_num
            gcongr
        _ = _ := by ring
    -- Final Parseval message bound: ≤ 2^{d-1} * logb 2 (R+2) + 3
    have hfinal_r : (bitLen (4 * (R + 1) ^ (2 ^ (d - 1))) : ℝ) ≤
        (2 : ℝ) ^ (d - 1) * Real.logb 2 ((R : ℝ) + 2) + 3 := by
      have h1 : 1 ≤ (R + 1) ^ (2 ^ (d - 1)) := Nat.one_le_pow _ _ (by omega)
      rw [bitLen_four_mul h1, Nat.cast_add, Nat.cast_ofNat]
      have h2 := bitLen_le_logb_add_one h1
      rw [Nat.cast_pow, Real.logb_pow] at h2
      push_cast at h2
      have h3 : (2 : ℝ) ^ (d - 1) * Real.logb 2 ((R : ℝ) + 1) ≤
          (2 : ℝ) ^ (d - 1) * Real.logb 2 ((R : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left hlogR1_le (by positivity)
      linarith
    -- Elementary bound: (d - 1) * (4 * logb 2 (300 * d) + 8) + 3 ≤ 96 * 2^{d-1}
    have haux : ((d - 1 : ℕ) : ℝ) * (4 * Real.logb 2 (300 * (d : ℝ)) + 8) + 3 ≤
        96 * (2 : ℝ) ^ (d - 1) := by
      -- logb 2 (300 * d) ≤ 9 + d
      have hlog300d : Real.logb 2 (300 * (d : ℝ)) ≤ 9 + (d : ℝ) := by
        have h1 : Real.logb 2 (300 * (d : ℝ)) = Real.logb 2 300 + Real.logb 2 (d : ℝ) :=
          Real.logb_mul (by norm_num) hd_pos.ne'
        have h300 : Real.logb 2 300 ≤ 9 := by
          have : (300 : ℝ) ≤ 2 ^ (9 : ℕ) := by norm_num
          have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) this
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
          norm_num at h; exact h
        have hd_log : Real.logb 2 (d : ℝ) ≤ (d : ℝ) := by
          have hlt : (d : ℕ) ≤ 2 ^ d := Nat.le_of_lt (Nat.lt_two_pow_self)
          have hlt_r : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hlt
          have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) hd_pos hlt_r
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
          linarith
        linarith
      -- (d - 1) * (4 * (9 + d) + 8) + 3 = (d - 1) * (44 + 4d) + 3 ≤ 96 * 2^{d-1}
      -- Since (d - 1) * d ≤ 2 * 2^{d-1} and d - 1 ≤ 2^{d-1} for all d ≥ 1!
      have hd1_le : ((d - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by
        have : d - 1 ≤ 2 ^ (d - 1) := Nat.le_of_lt Nat.lt_two_pow_self
        exact_mod_cast this
      have hsq_le : ((d - 1 : ℕ) : ℝ) * (d : ℝ) ≤ 2 * (2 : ℝ) ^ (d - 1) := by
        have hm : ∀ m : ℕ, m * (m + 1) ≤ 2 * 2 ^ m := by
          intro m
          induction m with
          | zero => norm_num
          | succ m ihm =>
            cases m with
            | zero => norm_num
            | succ m =>
              cases m with
              | zero => norm_num
              | succ m =>
                have hstep : (m + 3) * (m + 4) ≤ 2 * ((m + 2) * (m + 3)) := by nlinarith
                calc (m + 2 + 1) * (m + 2 + 1 + 1)
                    = (m + 3) * (m + 4) := by ring
                  _ ≤ 2 * ((m + 2) * (m + 3)) := hstep
                  _ ≤ 2 * (2 * 2 ^ (m + 2)) := Nat.mul_le_mul_left 2 ihm
                  _ = 2 * 2 ^ (m + 2 + 1) := by rw [pow_succ]; ring
        have hnat := hm (d - 1)
        have hadd : d - 1 + 1 = d := Nat.sub_add_cancel hd
        rw [hadd] at hnat
        exact_mod_cast hnat
      have h1_le_pow : (1 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := one_le_pow₀ (by norm_num)
      have hnn : 0 ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hpow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by positivity
    push_cast
    nlinarith
  exact ⟨hW₀_dim, hfinal_bits, hcorrect, hcomm⟩

/-- Corollary 1(1): Exact-rank zero-error (Las Vegas) protocol.
When `e_0 = 0`, the protocol NEVER outputs a wrong bit (`Pr(output = some b ∧ b ≠ f x y) = 0`),
aborts with probability `< 1/100`, and communicates at most `100 * 2^{d-1} * log₂(R + 2)` qubits. -/
theorem exact_rank_zero_error_protocol {X : Type*} {n d : ℕ} (hd : 1 ≤ d)
    (f : X → Word n → ZMod 2) (hdeg : ∀ x, f x ∈ booleanDegreeSpace n d)
    (V : Submodule ℝ (Rows (Word n)))
    (hexact : ∀ x, projectionError V (WithLp.toLp 2 fun z => binarySign (f x z)) = 0) :
    let W₀ : Submodule ℝ (Rows (Word n)) := V ⊔ Submodule.span ℝ {rowOne}
    let η : ℝ := 1 / (300 * (d : ℝ))
    let R : ℕ := Module.finrank ℝ V
    -- 1. Zero wrong-bit probability on every input (Las Vegas)
    (∀ x y,
      ∑ o : Option (Hist n (d - 1)),
        (match phase2Output W₀ (f x) (hdeg x) hd y o with
         | some b => if b ≠ f x y then actualHistDist W₀ η (f x) y (d - 1) o else 0
         | none => 0) = 0) ∧
    -- 2. Abort probability strictly less than 0.01
    (∀ x y, actualHistDist W₀ η (f x) y (d - 1) none < 1 / 100) ∧
    -- 3. Same O(2^{d-1} log₂(R + 2)) communication cost
    ((∑ k ∈ Finset.range (d - 1),
        listSamplingRoundCost ((R + 1) ^ (2 ^ k)) η) +
      bitLen (4 * (R + 1) ^ (2 ^ (d - 1))) : ℝ) ≤
        100 * (2 : ℝ) ^ (d - 1) * Real.logb 2 ((R : ℝ) + 2) := by
  intro W₀ η R
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hη0 : 0 < η := by dsimp [η]; positivity
  have hη1 : η < 1 := by
    dsimp [η]; rw [div_lt_one (by positivity)]; linarith
  have hW₀_one : rowOne ∈ W₀ :=
    Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have hW₀_zero : ∀ x, projectionError W₀ (iterSignRow (f x) (Fin.elim0 : Hist n 0)) = 0 := by
    intro x
    apply le_antisymm _ (projectionError_nonneg _ _)
    have hv_mem : V.starProjection (WithLp.toLp 2 fun z => binarySign (f x z)) ∈ W₀ :=
      Submodule.mem_sup_left (V.starProjection_apply_mem _)
    have h1 := projectionError_le_of_mem W₀ (WithLp.toLp 2 fun z => binarySign (f x z))
      (V.starProjection (WithLp.toLp 2 fun z => binarySign (f x z))) hv_mem
    have h2 : uniformMean (fun z =>
          ((WithLp.toLp 2 fun z => binarySign (f x z)) z -
            (V.starProjection (WithLp.toLp 2 fun z => binarySign (f x z))) z) ^ 2) =
        projectionError V (WithLp.toLp 2 fun z => binarySign (f x z)) := by
      unfold uniformMean projectionError
      rw [EuclideanSpace.real_norm_sq_eq]; rfl
    rw [h2, hexact x] at h1
    exact h1
  -- Deterministic zero error at every round k and every history h
  have hiter_zero : ∀ x, ∀ {k : ℕ} (h : Hist n k),
      projectionError (iterSubspace W₀ h) (iterSignRow (f x) h) = 0 := by
    intro x k
    induction k with
    | zero =>
      intro h
      have heq : h = Fin.elim0 := funext fun i => i.elim0
      subst heq
      exact hW₀_zero x
    | succ k ih =>
      intro h
      have hprev := ih (Fin.init h)
      have hsnoc := iterSignRow_snoc (f x) (Fin.init h) (h (Fin.last k))
      rw [Fin.snoc_init_self] at hsnoc
      rw [hsnoc]
      exact shifted_projectionError_zero _ _ hprev _
  -- Under actualHistDist, every supported non-aborted transcript has exact signs
  have hact_signs : ∀ x y, ∀ {k : ℕ} (h : Hist n k),
      actualHistDist W₀ η (f x) y k (some h) ≠ 0 →
      ∀ j : Fin k, outcomeSign (h j).2 =
        iterSignRow (f x) (fun i : Fin j.val => h (Fin.castLE (by omega) i)) (y + (h j).1) := by
    intro x y k
    induction k with
    | zero => intro h _ j; exact j.elim0
    | succ k ih =>
      intro h hne j
      simp only [actualHistDist, stepDist] at hne
      have hinit_ne : actualHistDist W₀ η (f x) y k (some (Fin.init h)) ≠ 0 := by
        intro h0; exact hne (by simp [h0])
      have hlast_ne : actualKernel W₀ η (f x) y (Fin.init h) (some (h (Fin.last k))) ≠ 0 := by
        intro h0; exact hne (by simp [h0])
      have hlast_eq : outcomeSign (h (Fin.last k)).2 =
          iterSignRow (f x) (Fin.init h) (y + (h (Fin.last k)).1) := by
        by_contra hneq
        have hneg : outcomeSign (h (Fin.last k)).2 =
            -(iterSignRow (f x) (Fin.init h) (y + (h (Fin.last k)).1)) := by
          have h1 := outcomeSign_sq (h (Fin.last k)).2
          have h2 := iterSignRow_sq (f x) (Fin.init h) (y + (h (Fin.last k)).1)
          have : (outcomeSign (h (Fin.last k)).2 - iterSignRow (f x) (Fin.init h) (y + (h (Fin.last k)).1)) *
              (outcomeSign (h (Fin.last k)).2 + iterSignRow (f x) (Fin.init h) (y + (h (Fin.last k)).1)) = 0 := by
            nlinarith
          rcases mul_eq_zero.mp this with ha | ha
          · exact (hneq (sub_eq_zero.mp ha)).elim
          · linarith
        have hzero := ((quantum_list_sampling_tv (iterSubspace W₀ (Fin.init h))
          (iterSubspace_one W₀ hW₀_one (Fin.init h)) hη0 hη1
          (iterSignRow (f x) (Fin.init h)) (iterSignRow_sq (f x) (Fin.init h)) y).2.2
          (hiter_zero x (Fin.init h))).1 (h (Fin.last k)).1 (h (Fin.last k)).2 hneg
        exact hlast_ne hzero
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · exact hlast_eq
      · exact ih (Fin.init h) hinit_ne j'
  -- Abort probability bound by union bound: actualHistDist k none ≤ 3 * k * η
  have habort_le : ∀ x y, ∀ k : ℕ, actualHistDist W₀ η (f x) y k none ≤ 3 * (k : ℝ) * η := by
    intro x y k
    induction k with
    | zero => simp [actualHistDist, initDist]
    | succ k ih =>
      simp only [actualHistDist, stepDist]
      have hQ := actualHistDist_isProb W₀ hW₀_one hη0 hη1 (f x) y k
      have hsum_le : ∑ h : Hist n k, actualHistDist W₀ η (f x) y k (some h) ≤ 1 := by
        have htot := hQ.2
        rw [Fintype.sum_option] at htot
        linarith [hQ.1 none]
      have hstep : ∑ h : Hist n k, actualHistDist W₀ η (f x) y k (some h) *
            actualKernel W₀ η (f x) y h none ≤ 3 * η := by
        calc _ ≤ ∑ h : Hist n k, actualHistDist W₀ η (f x) y k (some h) * (3 * η) := by
              apply Finset.sum_le_sum; intro h _
              apply mul_le_mul_of_nonneg_left _ (hQ.1 (some h))
              exact ((quantum_list_sampling_tv (iterSubspace W₀ h) (iterSubspace_one W₀ hW₀_one h)
                hη0 hη1 (iterSignRow (f x) h) (iterSignRow_sq (f x) h) y).2.2 (hiter_zero x h)).2
          _ = (∑ h : Hist n k, actualHistDist W₀ η (f x) y k (some h)) * (3 * η) := by
              rw [← Finset.sum_mul]
          _ ≤ 1 * (3 * η) := mul_le_mul_of_nonneg_right hsum_le (by positivity)
          _ = 3 * η := one_mul _
      push_cast
      linarith
  have hthm1 := parseval_last_step_collapse hd f hdeg V (fun x => by rw [hexact x]; positivity)
  refine ⟨?_, ?_, hthm1.2.2.2⟩
  · -- Zero wrong-bit probability
    intro x y
    rw [Fintype.sum_option]
    simp only [phase2Output, zero_add]
    apply Finset.sum_eq_zero
    intro h _
    by_cases h0 : actualHistDist W₀ η (f x) y (d - 1) (some h) = 0
    · simp [h0]
    · have hdeg1 : iterBoolRow (f x) h ∈ booleanDegreeSpace n 1 := by
        have := iterBoolRow_degree (hdeg x) h
        rwa [show d - (d - 1) = 1 by omega] at this
      let c := (degree_one_scalar_sign_character hdeg1).choose
      let a := (degree_one_scalar_sign_character hdeg1).choose_spec.choose
      have hchar : ∀ z, binarySign (iterBoolRow (f x) h z) =
          binarySign c * walshCharacter a z :=
        (degree_one_scalar_sign_character hdeg1).choose_spec.choose_spec
      have hrow : iterSignRow (f x) h = binarySign c • walshRow a := by
        ext z; exact hchar z
      have hmem : a ∈ walshList (iterSubspace W₀ h) (1 / 2 : ℝ) := by
        have hle : projectionError (iterSubspace W₀ h) (iterSignRow (f x) h) ≤ 1 / 2 := by
          rw [hiter_zero x h]; norm_num
        have h1 := (walshList_mem_iff_error (iterSubspace W₀ h) c a (1 / 2 : ℝ)).mpr (hrow ▸ hle)
        rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h1
      have hexact_s := hact_signs x y h h0
      have hprod : (∏ j : Fin (d - 1), outcomeSign (h j).2) =
          ∏ j : Fin (d - 1),
            iterSignRow (f x) (fun i : Fin j.val => h (Fin.castLE (by omega) i)) (y + (h j).1) :=
        Finset.prod_congr rfl fun j _ => hexact_s j
      have htele : binarySign c * walshCharacter a y * (∏ j : Fin (d - 1), outcomeSign (h j).2) =
          binarySign (f x y) := by
        rw [hprod, ← hchar y]
        exact iterSignRow_telescope (f x) y h
      have heq : (if (binarySign (if a ∈ walshList (iterSubspace W₀ h) (1 / 2) then c else 0) *
            walshCharacter (if a ∈ walshList (iterSubspace W₀ h) (1 / 2) then a else 0) y *
            ∏ j : Fin (d - 1), outcomeSign (h j).2) = 1 then (0 : ZMod 2) else 1) = f x y := by
        simp only [hmem, ite_true, htele]
        exact decode_binarySign (f x y)
      change (if (if (binarySign (if a ∈ walshList (iterSubspace W₀ h) (1 / 2) then c else 0) *
            walshCharacter (if a ∈ walshList (iterSubspace W₀ h) (1 / 2) then a else 0) y *
            ∏ j : Fin (d - 1), outcomeSign (h j).2) = 1 then (0 : ZMod 2) else 1) ≠ f x y
        then actualHistDist W₀ η (f x) y (d - 1) (some h) else 0) = 0
      rw [heq]
      simp
  · -- Abort probability < 1/100
    intro x y
    have h := habort_le x y (d - 1)
    have hlt : 3 * ((d - 1 : ℕ) : ℝ) * η < 1 / 100 := by
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
      rw [hcast]
      dsimp [η]
      rw [show 3 * ((d : ℝ) - 1) * (1 / (300 * (d : ℝ))) = ((d : ℝ) - 1) / (100 * (d : ℝ)) by
        field_simp [hd_pos.ne']; ring]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith

/-- Corollary 1(3): Degree `d = 2` specialization (`1` quantum round, tolerance `1/256`,
cost `≤ 200 * log₂(R + 2)`). -/
theorem degreeTwo_single_round_protocol {X : Type*} {n : ℕ}
    (f : X → Word n → ZMod 2) (hdeg : ∀ x, f x ∈ booleanDegreeSpace n 2)
    (V : Submodule ℝ (Rows (Word n)))
    (herror : ∀ x, projectionError V (WithLp.toLp 2 fun z => binarySign (f x z)) ≤ 1 / 256) :
    let W₀ : Submodule ℝ (Rows (Word n)) := V ⊔ Submodule.span ℝ {rowOne}
    let η : ℝ := 1 / 600
    let R : ℕ := Module.finrank ℝ V
    (∀ x y,
      ∑ o : Option (Hist n 1),
        (if (phase2Output W₀ (f x) (hdeg x) (by omega) y o).getD 0 ≠ f x y
         then actualHistDist W₀ η (f x) y 1 o else 0) < 1 / 3) ∧
    ((listSamplingRoundCost (R + 1) η + bitLen (4 * (R + 1) ^ 2) : ℕ) : ℝ) ≤
      200 * Real.logb 2 ((R : ℝ) + 2) := by
  have htol : ∀ x, projectionError V (WithLp.toLp 2 fun z => binarySign (f x z)) ≤
      (2 : ℝ)⁻¹ ^ 2 / 64 := fun x => by
    have := herror x; norm_num at this ⊢; exact this
  have h := parseval_last_step_collapse (d := 2) (by omega) f hdeg V htol
  have hη : (1 : ℝ) / (300 * ((2 : ℕ) : ℝ)) = 1 / 600 := by norm_num
  refine ⟨?_, ?_⟩
  · intro x y
    have hxy := h.2.2.1 x y
    rw [hη] at hxy
    exact hxy
  · have hcost := h.2.2.2
    rw [hη] at hcost
    simp only [Nat.reduceSub, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one] at hcost
    norm_num at hcost ⊢
    exact hcost

end MultiRound

/-! ### Abstract entanglement-assisted quantum communication complexity interface -/

/-- Axiomatic interface for bounded-error entanglement-assisted quantum communication
complexity `Q*(f)` used to connect Theorems 1--3 and Corollaries 1--2 uniformly. -/
structure QuantumCommModel where
  QStar : ∀ {X Y : Type} [Fintype X] [Fintype Y], (X → Y → ZMod 2) → ℝ
  nonneg : ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → ZMod 2), 0 ≤ QStar f
  /-- Classical deterministic one-way protocols are valid quantum protocols. -/
  le_D1Way : ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → ZMod 2),
    QStar f ≤ (D1Way f : ℝ)
  /-- Input restriction cannot increase quantum communication complexity. -/
  mono_restrict : ∀ {X₁ Y₁ X₂ Y₂ : Type} [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
    (f : X₂ → Y₂ → ZMod 2) (φ : X₁ → X₂) (ψ : Y₁ → Y₂),
    QStar (fun x y => f (φ x) (ψ y)) ≤ QStar f
  /-- The modeled list-sampling and Parseval protocol bounds `Q*(f)` when its output law
  has error below `1/3` on every input. The caller must prove this error inequality. -/
  le_of_parseval_error : ∀ {X : Type} [Fintype X] {n d : ℕ} (hd : 1 ≤ d)
    (f : X → Word n → ZMod 2) (hdeg : ∀ x, f x ∈ booleanDegreeSpace n d)
    (V : Submodule ℝ (Rows (Word n))),
    let W₀ : Submodule ℝ (Rows (Word n)) := V ⊔ Submodule.span ℝ {rowOne}
    let R := Module.finrank ℝ V
    let η : ℝ := 1 / (300 * (d : ℝ))
    (∀ x y,
      ∑ o : Option (Hist n (d - 1)),
        (if (phase2Output W₀ (f x) (hdeg x) hd y o).getD 0 ≠ f x y
         then actualHistDist W₀ η (f x) y (d - 1) o else 0) < 1 / 3) →
    QStar f ≤ ((∑ k ∈ Finset.range (d - 1),
      listSamplingRoundCost ((R + 1) ^ (2 ^ k)) η) +
      bitLen (4 * (R + 1) ^ (2 ^ (d - 1))) : ℝ)

theorem QuantumCommModel.theorem1_bound (M : QuantumCommModel)
    {X : Type} [Fintype X] {n d : ℕ} (hd : 1 ≤ d)
    (f : X → Word n → ZMod 2) (hdeg : ∀ x, f x ∈ booleanDegreeSpace n d)
    (V : Submodule ℝ (Rows (Word n)))
    (herror : ∀ x, projectionError V (WithLp.toLp 2 fun z => binarySign (f x z)) ≤
      (2 : ℝ)⁻¹ ^ d / 64) :
    M.QStar f ≤ 100 * (2 : ℝ) ^ (d - 1) * Real.logb 2 ((Module.finrank ℝ V : ℝ) + 2) :=
  let verified := parseval_last_step_collapse hd f hdeg V herror
  (M.le_of_parseval_error hd f hdeg V verified.2.2.1).trans verified.2.2.2

theorem QuantumCommModel.corollary1_degreeOne (M : QuantumCommModel)
    {X : Type} [Fintype X] {n : ℕ}
    (f : X → Word n → ZMod 2) (hdeg : ∀ x, f x ∈ booleanDegreeSpace n 1)
    (V : Submodule ℝ (Rows (Word n))) {τ : ℝ} (hτ : τ < 1)
    (herror : ∀ x, projectionError V (WithLp.toLp 2 fun z => binarySign (f x z)) ≤ τ) :
    M.QStar f ≤ (D1Way f : ℝ) ∧
    (D1Way f : ℝ) ≤ (⌈Real.logb 2 (2 * (Module.finrank ℝ V : ℝ) / (1 - τ))⌉₊ : ℝ) := by
  obtain ⟨_, _, hD⟩ := degreeOne_detOneWay_protocol f hdeg V hτ herror
  exact ⟨M.le_D1Way f, by exact_mod_cast hD⟩

end InfoTheory.PaperProofs.QuantumLogRankDegreeSignRank

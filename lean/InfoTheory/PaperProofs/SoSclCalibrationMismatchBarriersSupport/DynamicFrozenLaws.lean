module
public import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.FiniteLengthCalibration
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi

/-! Dynamic frozen rows, represented in pivot coordinates. Fix any information
coordinate whose value on the pruned prefix is one. Each future row has one
fresh coefficient at this coordinate. The other coefficients may be fixed or
averaged independently. -/

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers
open MeasureTheory Filter
open scoped Classical
namespace Dynamic

variable {F S D : Type*} [Fintype F] [Fintype S] [Fintype D]

/-- A valid wrong prefix given the earlier coefficients has a pivot among
its information coordinates. Here `out` gives the earlier frozen coordinates. -/
theorem pivot {I J : Type*} [Fintype I] (M : J → I → ZMod 2)
    (v : I → ZMod 2) (out : J → ZMod 2) (hv : ∀ j, out j = ∑ i, M j i * v i)
    (wrong : v ≠ 0 ∨ out ≠ 0) : ∃ i, v i = 1 := by
  by_contra! h
  have h0 : v = 0 := by
    funext i
    have h' : ∀ t : ZMod 2, t ≠ 1 → t = 0 := by decide
    exact h' (v i) (h i)
  have h1 : out = 0 := by
    funext j
    simp [hv, h0]
  simp [h0, h1] at wrong

/-- All suffixes s are weighted by their unrestricted likelihood. F is the
set of future rows, D the product of the remaining coefficient spaces.
The contribution from the pivot is its coefficient since the pivot bit is 1. -/
def validMass (target : S → F → ZMod 2) (other : D → S → F → ZMod 2)
    (w : S → ℝ) (d : D) (pivotBits : F → ZMod 2) :=
  ∑ s, if ∀ j, target s j = pivotBits j + other d s j then w s else 0

omit [Fintype D] in
theorem pivot_sum (target : S → F → ZMod 2) (other : D → S → F → ZMod 2)
    (w : S → ℝ) (d : D) :
    (∑ b, validMass target other w d b) = ∑ s, w s := by
  unfold validMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  have he (b : F → ZMod 2) :
      (∀ j, target s j = b j + other d s j) ↔ (target s - other d s = b) := by
    simp only [funext_iff, Pi.add_apply, sub_eq_iff_eq_add]
  simp [he]

theorem wrong_prefix [Nonempty D] (target : S → F → ZMod 2)
    (other : D → S → F → ZMod 2) (w : S → ℝ) :
    (∑ d, ∑ b, validMass target other w d b) /
      ((Fintype.card D : ℝ) * Fintype.card (F → ZMod 2)) =
      (2 : ℝ)⁻¹ ^ Fintype.card F * ∑ s, w s := by
  simp_rw [pivot_sum]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, ZMod.card,
    Nat.cast_pow, Nat.cast_ofNat, inv_pow, div_mul_eq_div_div,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), div_eq_inv_mul]


section CRC

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- For each trailing CRC row the stopped event equals the full miss event.
Here h is entropy in bits and l is the positive nats-per-bit factor. -/
theorem crc_row [IsFiniteMeasure μ] {h : Ω → ℝ}
    (hi : Integrable h μ) (hn : ∀ y, 0 ≤ h y)
    (s : Set Ω) (_hs : MeasurableSet s) (l : ℝ) (hl : 0 ≤ l) :
    (μ.real s - ∫ y, h y ∂μ) * l ≤ ∫ y in s, (1-h y) * l ∂μ := by
  rw [integral_mul_const, integral_sub (integrable_const _) hi.integrableOn,
    setIntegral_const, smul_eq_mul, mul_one]
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_left (setIntegral_le_integral hi (Eventually.of_forall hn)) _) hl

theorem crc [IsFiniteMeasure μ] (h : F → Ω → ℝ)
    (hi : ∀ j, Integrable (h j) μ) (hbox : ∀ j y, h j y ∈ Set.Icc (0:ℝ) 1)
    (stop : F → Set Ω) (s : Set Ω) (_hs : MeasurableSet s) (l : ℝ) (hl : 0 ≤ l)
    (crcRows : Finset F) (tail : ∀ j ∈ crcRows, stop j = s) :
    ((crcRows.card : ℝ) * μ.real s - ∑ j ∈ crcRows, ∫ y, h j y ∂μ) * l ≤
      ∑ j, ∫ y in stop j, (1-h j y) * l ∂μ := by
  have he : (crcRows.card : ℝ) * μ.real s = ∑ _j ∈ crcRows, μ.real s := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [he, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ crcRows) ?_)
  · apply Finset.sum_le_sum
    intro j hj
    rw [tail j hj]
    exact crc_row (hi j) (fun y => (hbox j y).1) s _hs l hl
  · intro j _ _
    exact integral_nonneg fun y => mul_nonneg (sub_nonneg.mpr (hbox j y).2) hl

end CRC
section SingleList
variable {I Ω C : Type*} [LinearOrder I]

/-- Branch likelihoods are evaluated along the true path. A tie goes to bit zero. -/
def wrong (score : I → Bool → ℝ) (u : I → Bool) (i : I) : Prop :=
  score i (u i) < score i (!(u i)) ∨
  (score i (u i) = score i (!(u i)) ∧ u i = true)

/-- First pruning in a single list is the earliest genie-aided error on information bits. -/
def first (info : Set I) (err : I → Prop) (i : I) : Prop :=
  i ∈ info ∧ err i ∧ ∀ j < i, j ∈ info → ¬err j

def gain (g : ℝ → ℝ) (score : I → Bool → ℝ) (i : I) :=
  g (score i false / (score i false + score i true))

/-- A single transmission is represented by the all-zero noise sample and
the information vector. The unrestricted SC scores at a translated output
are permuted by the transmitted bit. This need only hold at the true prefix. -/
structure Coupled (Ω C I : Type*) (info : Set I) (bits : C → I → Bool)
    (base : Ω → I → Bool → ℝ) where
  u : C → I → Bool
  agrees : ∀ c i, i ∈ info → u c i = bits c i
  score : C → Ω → I → Bool → ℝ
  correct : ∀ c y i, score c y i (u c i) = base y i false
  opposite : ∀ c y i, score c y i (!(u c i)) = base y i true

namespace Coupled
variable {info : Set I} {bits : C → I → Bool} {base : Ω → I → Bool → ℝ}
  (d : Coupled Ω C I info bits base)

def observation (g : ℝ → ℝ) (c : C) (y : Ω) :=
  (first info (wrong (d.score c y) (d.u c)), gain g (d.score c y))

theorem first_eq (c : C) (y : Ω) :
    first info (wrong (d.score c y) (d.u c)) =
    first info (fun i => base y i false < base y i true ∨
      (base y i false = base y i true ∧ bits c i = true)) := by
  funext i
  simp only [first, wrong, d.correct, d.opposite]
  by_cases hi : i ∈ info
  · simp only [hi, true_and, d.agrees c i hi]
    congr 1
    apply propext
    constructor
    · intro h j hj hm
      simpa only [d.agrees c j hm] using h j hj hm
    · intro h j hj hm
      simpa only [d.agrees c j hm] using h j hj hm
  · simp [hi]

omit [LinearOrder I] in
theorem gain_eq (c : C) (y : Ω) (g : ℝ → ℝ) (sym : ∀ t, g t = g (1-t)) :
    gain g (d.score c y) = gain g (base y) := by
  funext i
  have hl := d.correct c y i
  have hr := d.opposite c y i
  unfold gain
  cases h : d.u c i with
  | false =>
    simp only [h, Bool.not_false] at hl hr
    rw [hl, hr]
  | true =>
    simp only [h, Bool.not_true] at hl hr
    rw [hl, hr, add_comm]
    by_cases hz : base y i false + base y i true = 0
    · simp [hz]
    rw [sym (base y i false / _)]
    congr 1
    field_simp
    ring

theorem invariant (e : Coupled Ω C I info bits base) (g : ℝ → ℝ)
    (sym : ∀ t, g t = g (1-t)) (c : C) (y : Ω) :
    d.observation g c y = e.observation g c y := by
  unfold observation
  rw [d.first_eq, e.first_eq, d.gain_eq c y g sym, e.gain_eq c y g sym]

theorem invariant_law [MeasurableSpace Ω] [MeasurableSpace ((I → Prop) × (I → ℝ))]
    (e : Coupled Ω C I info bits base) (g : ℝ → ℝ)
    (sym : ∀ t, g t = g (1-t)) (ν : Measure Ω) (c : C) :
    ν.map (d.observation g c) = ν.map (e.observation g c) :=
  congrArg (fun f => ν.map f) (funext (d.invariant e g sym c))

end Coupled

/-- XOR with a fixed transmitted vector is its own inverse. -/
def toggle (u : I → Bool) : (I → Bool) ≃ (I → Bool) where
  toFun v j := xor (v j) (u j)
  invFun v j := xor (v j) (u j)
  left_inv v := by funext j; change xor (xor (v j) (u j)) (u j) = v j; cases v j <;> cases u j <;> rfl
  right_inv v := by funext j; change xor (xor (v j) (u j)) (u j) = v j; cases v j <;> cases u j <;> rfl

variable [Fintype I]

def sc (w : (I → Bool) → Ω → ℝ) (u : I → Bool) (y : Ω) (i : I) (b : Bool) :=
  ∑ v : I → Bool, if (∀ j < i, v j = u j) ∧ v i = b then w v y else 0

/-- The channel symmetry acts on full-word likelihoods. Summing over all
suffixes derives the branch-score symmetry even when some masses vanish. -/
theorem sc_shift (w : (I → Bool) → Ω → ℝ) (u : I → Bool) (shift : Ω → Ω)
    (hw : ∀ v y, w (toggle u v) (shift y) = w v y)
    (y : Ω) (i : I) (b : Bool) :
    sc w u (shift y) i (xor b (u i)) = sc w (fun _ => false) y i b := by
  unfold sc
  rw [← Equiv.sum_comp (toggle u)]
  apply Finset.sum_congr rfl
  intro v _
  have he (j : I) : toggle u v j = u j ↔ v j = false := by
    change xor (v j) (u j) = u j ↔ _
    cases v j <;> cases u j <;> decide
  have he' : toggle u v i = xor b (u i) ↔ v i = b := by
    change xor (v i) (u i) = xor b (u i) ↔ _
    cases v i <;> cases u i <;> cases b <;> decide
  simp only [he, he', hw]

def coupledOfChannel (w : (I → Bool) → Ω → ℝ) (info : Set I) (bits : C → I → Bool)
    (u : C → I → Bool) (agrees : ∀ c i, i ∈ info → u c i = bits c i)
    (shift : C → Ω → Ω) (hw : ∀ c v y, w (toggle (u c) v) (shift c y) = w v y) :
    Coupled Ω C I info bits (sc w (fun _ => false)) where
  u := u
  agrees := agrees
  score c y := sc w (u c) (shift c y)
  correct c y i := by simpa using sc_shift w (u c) (shift c) (hw c) y i false
  opposite c y i := by simpa using sc_shift w (u c) (shift c) (hw c) y i true

end SingleList
end Dynamic
end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers

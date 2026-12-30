import InfoTheory.Problems.VonNeumannNoisyCircuitThreshold
import InfoTheory.Bridge.CoverThomas
import InfoTheory.Bridge.Coding

/-!
# Core Definitions and Output-Flip Jensen Monotonicity

Defines the noisy Boolean circuit classes (unlayered, strictly layered, gate-restricted,
`G_208`, weak-input-skip-free, `D`-skip-bounded, exceptional `f_25` count), information
measures in nats (`klNats`, `miNats`, `condMiNats`), finite channels (`Channel`, `bscChannel`,
`effectiveGateChannel`), and proves **Proposition 1** (`prop:jensen-mono`, Output-Flip
Jensen Monotonicity).
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-! ## Circuit Heights, Layering, Gate Classes, and Thresholds -/

/-- DAG height of wire `w < n + G` in a circuit `C`: primary inputs have height `0`,
and each gate has height `1 + max_{j} h(inputs_g(j))`. -/
def wireHeight {n K G : ℕ} (C : BoolCircuit n K G) : (w : ℕ) → w < n + G → ℕ
  | w, hw =>
    if h : w < n then
      0
    else
      let g : Fin G := ⟨w - n, by omega⟩
      1 + Finset.univ.sup (fun j : Fin K =>
        wireHeight C (C.inputs g j).1 (by have := (C.inputs g j).2; omega))
termination_by w => w
decreasing_by
  have := (C.inputs g j).2
  omega

lemma wireHeight_primary {n K G : ℕ} (C : BoolCircuit n K G) (w : ℕ) (hw : w < n) :
    wireHeight C w (by omega) = 0 := by
  unfold wireHeight
  simp [hw]

lemma wireHeight_gate {n K G : ℕ} (C : BoolCircuit n K G) (g : Fin G) :
    wireHeight C (n + g.1) (by omega) =
      1 + Finset.univ.sup (fun j : Fin K =>
        wireHeight C (C.inputs g j).1 (by have := (C.inputs g j).2; omega)) := by
  conv_lhs => unfold wireHeight
  have hnot : ¬ (n + g.1 < n) := by omega
  simp only [hnot, ↓reduceDIte]
  congr 1
  apply Finset.sup_congr rfl
  intro j _
  have hg : (⟨n + g.1 - n, by omega⟩ : Fin G) = g := Fin.ext (by simp)
  congr 1
  have hfin : ∀ g₁ g₂ : Fin G, g₁ = g₂ → (C.inputs g₁ j).1 = (C.inputs g₂ j).1 := by
    intro g₁ g₂ h; subst h; rfl
  exact hfin _ _ hg

lemma wireHeight_input_lt {n K G : ℕ} (C : BoolCircuit n K G) (g : Fin G) (j : Fin K) :
    wireHeight C (C.inputs g j).1 (by have := (C.inputs g j).2; omega) <
      wireHeight C (n + g.1) (by omega) := by
  rw [wireHeight_gate]
  have hle : wireHeight C (C.inputs g j).1 (by have := (C.inputs g j).2; omega) ≤
      Finset.univ.sup (fun j' : Fin K =>
        wireHeight C (C.inputs g j').1 (by have := (C.inputs g j').2; omega)) :=
    Finset.le_sup (f := fun j' : Fin K =>
      wireHeight C (C.inputs g j').1 (by have := (C.inputs g j').2; omega)) (Finset.mem_univ j)
  omega

/-- A circuit is strictly layered (synchronous) if every parent of every gate has height
strictly one less than the gate's height. -/
def IsStrictlyLayered {n K G : ℕ} (C : BoolCircuit n K G) : Prop :=
  ∀ (g : Fin G) (j : Fin K),
    wireHeight C (C.inputs g j).1 (by have := (C.inputs g j).2; omega) + 1 =
      wireHeight C (n + g.1) (by omega)

/-- A gate family `Gset` is closed under output negation. -/
def ClosedUnderOutputNeg (K : ℕ) (Gset : Set ((Fin K → Bool) → Bool)) : Prop :=
  ∀ φ ∈ Gset, (fun u => !φ u) ∈ Gset

/-- A circuit uses only gates from `Gset`. -/
def UsesGates {n K G : ℕ} (C : BoolCircuit n K G) (Gset : Set ((Fin K → Bool) → Bool)) : Prop :=
  ∀ g : Fin G, C.gateFn g ∈ Gset

/-- Replace each gate function `φ_g` by `φ_g ⊕ e_g`. -/
def flipGates {n K G : ℕ} (C : BoolCircuit n K G) (e : Fin G → Bool) : BoolCircuit n K G where
  inputs := C.inputs
  gateFn := fun g u => xor (C.gateFn g u) (e g)
  outWire := C.outWire

lemma wireHeight_flipGates {n K G : ℕ} (C : BoolCircuit n K G) (e : Fin G → Bool)
    (w : ℕ) (hw : w < n + G) :
    wireHeight (flipGates C e) w hw = wireHeight C w hw := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    unfold wireHeight
    split_ifs with h
    · rfl
    · dsimp only
      congr 1
      apply Finset.sup_congr rfl
      intro j _
      have hlt := (C.inputs ⟨w - n, by omega⟩ j).2
      dsimp only at hlt
      exact ih (C.inputs ⟨w - n, by omega⟩ j).1 (by omega) (by omega)

lemma isStrictlyLayered_flipGates {n K G : ℕ} (C : BoolCircuit n K G) (e : Fin G → Bool)
    (h : IsStrictlyLayered C) : IsStrictlyLayered (flipGates C e) := by
  intro g j
  rw [wireHeight_flipGates, wireHeight_flipGates]
  exact h g j

lemma usesGates_flipGates {n K G : ℕ} {Gset : Set ((Fin K → Bool) → Bool)}
    (hneg : ClosedUnderOutputNeg K Gset) (C : BoolCircuit n K G) (hC : UsesGates C Gset)
    (e : Fin G → Bool) : UsesGates (flipGates C e) Gset := by
  intro g
  simp only [flipGates]
  cases h : e g
  · simpa [Bool.xor_false] using hC g
  · simpa [Bool.xor_true] using hneg (C.gateFn g) (hC g)

/-- A circuit class is a predicate on fan-in-`K` circuits of all input sizes and gate counts. -/
abbrev CircuitClass (K : ℕ) := ∀ (n G : ℕ), BoolCircuit n K G → Prop

/-- Invariance of a circuit class under flipping gate outputs (`φ_g ↦ φ_g ⊕ e_g`). -/
def InvariantUnderGateFlip {K : ℕ} (Cclass : CircuitClass K) : Prop :=
  ∀ (n G : ℕ) (C : BoolCircuit n K G), Cclass n G C → ∀ e : Fin G → Bool, Cclass n G (flipGates C e)

/-- Reliable computation at noise rate `δ ∈ [0, 1/2)` by a circuit class `Cclass`. -/
def IsReliablyComputableIn (K : ℕ) (Cclass : CircuitClass K) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ δ < 1 / 2 ∧
  ∃ ε₀ > 0, ∀ (n : ℕ), 1 ≤ n → ∀ (f : (Fin n → Bool) → Bool),
    ∃ (G : ℕ) (C : BoolCircuit n K G), Cclass n G C ∧
      ∀ x : Fin n → Bool,
        |circuitOutputProb C δ x - (if f x then (1 : ℝ) else 0)| ≤ 1 / 2 - ε₀

/-- Noise threshold `δ*_C` of a circuit class `Cclass`. -/
noncomputable def noisyCircuitThresholdIn (K : ℕ) (Cclass : CircuitClass K) : ℝ :=
  sSup { δ : ℝ | IsReliablyComputableIn K Cclass δ }

/-- All unrestricted fan-in-`K` circuits. -/
def allCircuits (K : ℕ) : CircuitClass K := fun _ _ _ => True

/-- All unrestricted circuits over a gate family `Gset`. -/
def circuitsOver {K : ℕ} (Gset : Set ((Fin K → Bool) → Bool)) : CircuitClass K :=
  fun _ _ C => UsesGates C Gset

/-- All strictly layered circuits over a gate family `Gset`. -/
def layeredCircuitsOver {K : ℕ} (Gset : Set ((Fin K → Bool) → Bool)) : CircuitClass K :=
  fun _ _ C => IsStrictlyLayered C ∧ UsesGates C Gset

lemma isReliablyComputableIn_all_iff (K : ℕ) (δ : ℝ) :
    IsReliablyComputableIn K (allCircuits K) δ ↔ IsReliablyComputable K δ := by
  simp [IsReliablyComputableIn, IsReliablyComputable, allCircuits]

lemma noisyCircuitThresholdIn_all (K : ℕ) :
    noisyCircuitThresholdIn K (allCircuits K) = noisyCircuitThreshold K := by
  simp [noisyCircuitThresholdIn, noisyCircuitThreshold, isReliablyComputableIn_all_iff]

/-! ## Input Flipping, Parity, and Squared Sensitivity -/

/-- Flip coordinate `i` of `x : Fin n → Bool`. -/
def flipInput {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!x i)

/-- Total squared sensitivity `∑_i (p_C(δ, x) - p_C(δ, x^(i)))^2`. -/
noncomputable def squaredSensitivity {n K G : ℕ} (C : BoolCircuit n K G) (δ : ℝ)
    (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, (circuitOutputProb C δ x - circuitOutputProb C δ (flipInput x i)) ^ 2

/-- `n`-bit parity function: `true` iff an odd number of bits are `true`. -/
def parityFn {n : ℕ} (x : Fin n → Bool) : Bool :=
  decide (Odd (Finset.univ.filter (fun i : Fin n => x i = true)).card)

lemma parityFn_flipInput {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    parityFn (flipInput x i) = !parityFn x := by
  unfold parityFn flipInput
  set s := Finset.univ.filter (fun j : Fin n => x j = true)
  set s' := Finset.univ.filter (fun j : Fin n => Function.update x i (!x i) j = true)
  cases hxi : x i
  · have hmem : i ∉ s := by simp [s, hxi]
    have hs' : s' = insert i s := by
      ext j
      by_cases hij : j = i
      · subst hij; simp [s', s, hxi]
      · simp [s', s, hij]
    rw [hs', Finset.card_insert_of_notMem hmem]
    cases hodd : decide (Odd s.card)
    · have hnot : ¬ Odd s.card := by simpa using hodd
      have heven : Even s.card := Nat.not_odd_iff_even.mp hnot
      have : Odd (s.card + 1) := heven.add_one
      simp [this]
    · have hodd' : Odd s.card := by simpa using hodd
      have : ¬ Odd (s.card + 1) := Nat.not_odd_iff_even.mpr (hodd'.add_one)
      simp [this]
  · have hmem : i ∈ s := by simp [s, hxi]
    have hs' : s = insert i s' := by
      ext j
      by_cases hij : j = i
      · subst hij; simp [s', s, hxi]
      · simp [s', s, hij]
    have hnotmem : i ∉ s' := by simp [s', hxi]
    have hcard : s.card = s'.card + 1 := by
      rw [hs', Finset.card_insert_of_notMem hnotmem]
    rw [hcard]
    cases hodd : decide (Odd s'.card)
    · have hnot : ¬ Odd s'.card := by simpa using hodd
      have heven : Even s'.card := Nat.not_odd_iff_even.mp hnot
      have : Odd (s'.card + 1) := heven.add_one
      simp [this]
    · have hodd' : Odd s'.card := by simpa using hodd
      have : ¬ Odd (s'.card + 1) := Nat.not_odd_iff_even.mpr (hodd'.add_one)
      simp [this]

/-! ## Proposition 1: Output-Flip Jensen Monotonicity -/

lemma evalWire_flipGates {n K G : ℕ} (C : BoolCircuit n K G) (x : Fin n → Bool)
    (e η : Fin G → Bool) (w : ℕ) (hw : w < n + G) :
    evalWire (flipGates C e) x η w hw = evalWire C x (fun g => xor (e g) (η g)) w hw := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    unfold evalWire
    split_ifs with h
    · rfl
    · dsimp only
      have hvals : (fun j : Fin K => evalWire (flipGates C e) x η ((flipGates C e).inputs ⟨w - n, by omega⟩ j).1
          (by have := ((flipGates C e).inputs ⟨w - n, by omega⟩ j).2; omega)) =
          (fun j : Fin K => evalWire C x (fun g => xor (e g) (η g))
            (C.inputs ⟨w - n, by omega⟩ j).1
            (by have := (C.inputs ⟨w - n, by omega⟩ j).2; omega)) := by
        funext j
        have hlt := (C.inputs ⟨w - n, by omega⟩ j).2
        dsimp only at hlt
        exact ih (C.inputs ⟨w - n, by omega⟩ j).1 (by omega) (by omega)
      rw [hvals]
      simp only [flipGates, Bool.xor_assoc]

/-- Product Bernoulli weight `∏_g (if η g then d else 1 - d)`. -/
def bernWeight {G : ℕ} (d : ℝ) (η : Fin G → Bool) : ℝ :=
  ∏ g : Fin G, if η g then d else 1 - d

lemma bernWeight_nonneg {G : ℕ} {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (η : Fin G → Bool) :
    0 ≤ bernWeight d η := by
  apply Finset.prod_nonneg
  intro g _
  cases η g <;> simp <;> linarith

lemma sum_bernWeight {G : ℕ} (d : ℝ) : ∑ η : Fin G → Bool, bernWeight d η = 1 := by
  unfold bernWeight
  rw [← Fintype.prod_sum (fun (_ : Fin G) (b : Bool) => if b then d else 1 - d)]
  simp

lemma bernWeight_conv {G : ℕ} (d₁ d₂ : ℝ) (ζ : Fin G → Bool) :
    ∑ e : Fin G → Bool, bernWeight d₁ e * bernWeight d₂ (fun g => xor (e g) (ζ g)) =
      bernWeight (d₁ + d₂ - 2 * d₁ * d₂) ζ := by
  unfold bernWeight
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (g : Fin G) (b : Bool) =>
    (if b then d₁ else 1 - d₁) * (if xor b (ζ g) then d₂ else 1 - d₂))]
  apply Finset.prod_congr rfl
  intro g _
  cases ζ g <;> simp <;> ring

/-- Coupling identity: `p_C(δ, y) = E_e[p_{C^(e)}(δ₀, y)]` when `(1-2d_ex)(1-2δ₀) = 1-2δ`. -/
lemma circuitOutputProb_eq_avg_flipGates {n K G : ℕ} (C : BoolCircuit n K G)
    {δ₀ δ : ℝ} (hδ₀_lt : δ₀ < 1 / 2) (_hδ : δ₀ ≤ δ) (y : Fin n → Bool) :
    let d_ex := (δ - δ₀) / (1 - 2 * δ₀)
    circuitOutputProb C δ y =
      ∑ e : Fin G → Bool, bernWeight d_ex e * circuitOutputProb (flipGates C e) δ₀ y := by
  intro d_ex
  have h1 : 1 - 2 * δ₀ ≠ 0 := by linarith
  have hconv : d_ex + δ₀ - 2 * d_ex * δ₀ = δ := by
    apply (mul_left_inj' h1).mp
    have hmul : d_ex * (1 - 2 * δ₀) = δ - δ₀ := div_mul_cancel₀ _ h1
    calc
      (d_ex + δ₀ - 2 * d_ex * δ₀) * (1 - 2 * δ₀)
          = d_ex * (1 - 2 * δ₀) * (1 - 2 * δ₀) + δ₀ * (1 - 2 * δ₀) := by ring
      _ = (δ - δ₀) * (1 - 2 * δ₀) + δ₀ * (1 - 2 * δ₀) := by rw [hmul]
      _ = δ * (1 - 2 * δ₀) := by ring
  unfold circuitOutputProb
  simp_rw [Finset.mul_sum]
  -- Reindex `η` to `ζ = fun g => xor (e g) (η g)` for each fixed `e`
  have hreindex : ∀ e : Fin G → Bool,
      ∑ η : Fin G → Bool, bernWeight d_ex e *
        ((if evalWire (flipGates C e) y η (flipGates C e).outWire.1 (flipGates C e).outWire.2 then (1 : ℝ) else 0) *
          ∏ g : Fin G, if η g then δ₀ else 1 - δ₀) =
      ∑ ζ : Fin G → Bool,
        (if evalWire C y ζ C.outWire.1 C.outWire.2 then (1 : ℝ) else 0) *
          (bernWeight d_ex e * bernWeight δ₀ (fun g => xor (e g) (ζ g))) := by
    intro e
    let equiv : (Fin G → Bool) ≃ (Fin G → Bool) :=
      { toFun := fun η g => xor (e g) (η g)
        invFun := fun ζ g => xor (e g) (ζ g)
        left_inv := fun η => by funext g; dsimp; cases e g <;> cases η g <;> rfl
        right_inv := fun ζ => by funext g; dsimp; cases e g <;> cases ζ g <;> rfl }
    rw [← equiv.sum_comp]
    apply Finset.sum_congr rfl
    intro η _
    have hev := evalWire_flipGates C y e (equiv η) C.outWire.1 C.outWire.2
    have hinv : (fun g => xor (e g) (equiv η g)) = η := equiv.left_inv η
    change bernWeight d_ex e * ((if evalWire (flipGates C e) y (equiv η) C.outWire.1 C.outWire.2 then (1 : ℝ) else 0) *
      bernWeight δ₀ (equiv η)) = _
    rw [hev, hinv]
    change bernWeight d_ex e * ((if evalWire C y η C.outWire.1 C.outWire.2 then (1 : ℝ) else 0) *
      bernWeight δ₀ (fun g => xor (e g) (η g))) = _
    ring
  rw [Finset.sum_congr rfl (fun e _ => hreindex e)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ζ _
  rw [← Finset.mul_sum, bernWeight_conv, hconv]
  rfl

/-- Weighted Jensen inequality for `t ↦ t^2`: `(∑ w_e f_e)^2 ≤ ∑ w_e f_e^2` when `w_e ≥ 0` and
`∑ w_e = 1`. -/
lemma sq_sum_mul_le {ι : Type*} [Fintype ι] {w f : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    (∑ i, w i * f i) ^ 2 ≤ ∑ i, w i * f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * f i)
  have h1 : ∑ i : ι, Real.sqrt (w i) * (Real.sqrt (w i) * f i) = ∑ i, w i * f i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
  have h2 : ∑ i : ι, Real.sqrt (w i) ^ 2 = 1 := by
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro i _
    exact Real.sq_sqrt (hw i)
  have h3 : ∑ i : ι, (Real.sqrt (w i) * f i) ^ 2 = ∑ i, w i * f i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, Real.sq_sqrt (hw i)]
  rw [h1, h2, h3, one_mul] at h
  exact h

/-- **Proposition 1 (Output-Flip Jensen Monotonicity, Part 1).**
If a circuit class `Cclass` is invariant under gate output flips and every circuit in `Cclass`
satisfies `squaredSensitivity C δ₀ x ≤ M` at `δ₀ ∈ [0, 1/2)`, then the same bound holds at
every `δ ∈ [δ₀, 1/2)`. -/
theorem output_flip_jensen_monotonicity {K : ℕ} {Cclass : CircuitClass K}
    (hinv : InvariantUnderGateFlip Cclass)
    {δ₀ M : ℝ} (_hδ₀_0 : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1 / 2)
    (hbound : ∀ (n G : ℕ) (C : BoolCircuit n K G), Cclass n G C →
      ∀ x : Fin n → Bool, squaredSensitivity C δ₀ x ≤ M)
    {δ : ℝ} (hδ_ge : δ₀ ≤ δ) (hδ_lt : δ < 1 / 2)
    {n G : ℕ} (C : BoolCircuit n K G) (hC : Cclass n G C) (x : Fin n → Bool) :
    squaredSensitivity C δ x ≤ M := by
  set d_ex := (δ - δ₀) / (1 - 2 * δ₀)
  have hdenom : 0 < 1 - 2 * δ₀ := by linarith
  have hd_nonneg : 0 ≤ d_ex := div_nonneg (by linarith) hdenom.le
  have hd_le : d_ex ≤ 1 := by
    rw [div_le_one hdenom]
    linarith
  have hstep : ∀ i : Fin n,
      (circuitOutputProb C δ x - circuitOutputProb C δ (flipInput x i)) ^ 2 ≤
        ∑ e : Fin G → Bool, bernWeight d_ex e *
          (circuitOutputProb (flipGates C e) δ₀ x -
            circuitOutputProb (flipGates C e) δ₀ (flipInput x i)) ^ 2 := by
    intro i
    have hx := circuitOutputProb_eq_avg_flipGates C hδ₀_lt hδ_ge x
    have hxi := circuitOutputProb_eq_avg_flipGates C hδ₀_lt hδ_ge (flipInput x i)
    rw [hx, hxi, ← Finset.sum_sub_distrib]
    have hsub : ∑ e : Fin G → Bool,
        (bernWeight d_ex e * circuitOutputProb (flipGates C e) δ₀ x -
         bernWeight d_ex e * circuitOutputProb (flipGates C e) δ₀ (flipInput x i)) =
        ∑ e : Fin G → Bool, bernWeight d_ex e *
          (circuitOutputProb (flipGates C e) δ₀ x -
           circuitOutputProb (flipGates C e) δ₀ (flipInput x i)) := by
      apply Finset.sum_congr rfl; intro e _; ring
    rw [hsub]
    exact sq_sum_mul_le (bernWeight_nonneg hd_nonneg hd_le) (sum_bernWeight d_ex)
  calc
    squaredSensitivity C δ x
        = ∑ i : Fin n, (circuitOutputProb C δ x - circuitOutputProb C δ (flipInput x i)) ^ 2 := rfl
    _ ≤ ∑ i : Fin n, ∑ e : Fin G → Bool, bernWeight d_ex e *
          (circuitOutputProb (flipGates C e) δ₀ x -
            circuitOutputProb (flipGates C e) δ₀ (flipInput x i)) ^ 2 :=
        Finset.sum_le_sum (fun i _ => hstep i)
    _ = ∑ e : Fin G → Bool, bernWeight d_ex e * squaredSensitivity (flipGates C e) δ₀ x := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro e _
        rw [← Finset.mul_sum]
        rfl
    _ ≤ ∑ e : Fin G → Bool, bernWeight d_ex e * M := by
        apply Finset.sum_le_sum
        intro e _
        exact mul_le_mul_of_nonneg_left
          (hbound n G (flipGates C e) (hinv n G C hC e) x)
          (bernWeight_nonneg hd_nonneg hd_le e)
    _ = M := by
        rw [← Finset.sum_mul, sum_bernWeight, one_mul]

/-- **Proposition 1 (Part 2: Threshold Upper Bound).**
A uniform squared-sensitivity bound at `δ₀` for a gate-flip-invariant class implies
`¬ IsReliablyComputableIn K Cclass δ` for all `δ ∈ [δ₀, 1/2)` and hence
`noisyCircuitThresholdIn K Cclass ≤ δ₀`. -/
theorem not_reliablyComputableIn_of_squaredSensitivity_bound {K : ℕ} {Cclass : CircuitClass K}
    (hinv : InvariantUnderGateFlip Cclass)
    {δ₀ M : ℝ} (hδ₀_0 : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1 / 2)
    (hbound : ∀ (n G : ℕ) (C : BoolCircuit n K G), Cclass n G C →
      ∀ x : Fin n → Bool, squaredSensitivity C δ₀ x ≤ M)
    {δ : ℝ} (hδ_ge : δ₀ ≤ δ) :
    ¬ IsReliablyComputableIn K Cclass δ := by
  intro ⟨_, hδ_lt, ε₀, hε₀, hrel⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (M / (4 * ε₀ ^ 2)))
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn
    exact_mod_cast this.le
  obtain ⟨G, C, hC, hpar⟩ := hrel n hn1 parityFn
  let x₀ : Fin n → Bool := fun _ => false
  have hsens : squaredSensitivity C δ x₀ ≤ M :=
    output_flip_jensen_monotonicity hinv hδ₀_0 hδ₀_lt hbound hδ_ge hδ_lt C hC x₀
  have hlow : ∀ i : Fin n,
      4 * ε₀ ^ 2 ≤ (circuitOutputProb C δ x₀ - circuitOutputProb C δ (flipInput x₀ i)) ^ 2 := by
    intro i
    have h0 := hpar x₀
    have h1 := hpar (flipInput x₀ i)
    rw [parityFn_flipInput] at h1
    cases hp : parityFn x₀
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false, ↓reduceIte] at h0 h1
      have h0' : circuitOutputProb C δ x₀ ≤ 1 / 2 - ε₀ := by
        have := (abs_le.mp h0).2; linarith
      have h1' : 1 / 2 + ε₀ ≤ circuitOutputProb C δ (flipInput x₀ i) := by
        have := (abs_le.mp h1).1; linarith
      have hdiff : 2 * ε₀ ≤ circuitOutputProb C δ (flipInput x₀ i) - circuitOutputProb C δ x₀ := by
        linarith
      nlinarith
    · simp only [hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h0 h1
      have h0' : 1 / 2 + ε₀ ≤ circuitOutputProb C δ x₀ := by
        have := (abs_le.mp h0).1; linarith
      have h1' : circuitOutputProb C δ (flipInput x₀ i) ≤ 1 / 2 - ε₀ := by
        have := (abs_le.mp h1).2; linarith
      have hdiff : 2 * ε₀ ≤ circuitOutputProb C δ x₀ - circuitOutputProb C δ (flipInput x₀ i) := by
        linarith
      nlinarith
  have hsum_low : (n : ℝ) * (4 * ε₀ ^ 2) ≤ squaredSensitivity C δ x₀ := by
    calc
      (n : ℝ) * (4 * ε₀ ^ 2) = ∑ _ : Fin n, (4 * ε₀ ^ 2) := by simp
      _ ≤ ∑ i : Fin n, (circuitOutputProb C δ x₀ - circuitOutputProb C δ (flipInput x₀ i)) ^ 2 :=
        Finset.sum_le_sum (fun i _ => hlow i)
  have hgt : M < (n : ℝ) * (4 * ε₀ ^ 2) := by
    have h1 : M / (4 * ε₀ ^ 2) < n := (le_max_right _ _).trans_lt hn
    exact (div_lt_iff₀ (by positivity)).mp h1
  linarith

theorem threshold_le_of_squaredSensitivity_bound {K : ℕ} {Cclass : CircuitClass K}
    (hinv : InvariantUnderGateFlip Cclass)
    {δ₀ M : ℝ} (hδ₀_0 : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1 / 2)
    (hbound : ∀ (n G : ℕ) (C : BoolCircuit n K G), Cclass n G C →
      ∀ x : Fin n → Bool, squaredSensitivity C δ₀ x ≤ M) :
    noisyCircuitThresholdIn K Cclass ≤ δ₀ := by
  unfold noisyCircuitThresholdIn
  by_cases hne : { δ : ℝ | IsReliablyComputableIn K Cclass δ }.Nonempty
  · apply csSup_le hne
    intro δ hδ
    by_contra hgt
    push Not at hgt
    exact not_reliablyComputableIn_of_squaredSensitivity_bound hinv hδ₀_0 hδ₀_lt hbound hgt.le hδ
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hδ₀_0

/-! ## Standard Boolean Gates and NPN Equivalence -/

/-- `3`-input majority gate. -/
def maj3Fn (u : Fin 3 → Bool) : Bool :=
  decide ((if u 0 then 1 else 0) + (if u 1 then 1 else 0) + (if u 2 then 1 else 0) ≥ 2)

/-- `2`-to-`1` multiplexer (`u 0` selects between `u 1` and `u 2`). -/
def muxFn (u : Fin 3 → Bool) : Bool :=
  if u 0 then u 1 else u 2

/-- `2`-input AND gate. -/
def and2Fn (u : Fin 2 → Bool) : Bool :=
  u 0 && u 1

/-- `2`-input XOR gate. -/
def xor2Fn (u : Fin 2 → Bool) : Bool :=
  xor (u 0) (u 1)

/-- The blocking `tt = 25` representative `f_{25}(x₀, x₁, x₂) = (¬x₀ ∧ ¬x₁) ∨ (x₀ ∧ x₁ ∧ ¬x₂)`. -/
def f25Fn (u : Fin 3 → Bool) : Bool :=
  (!u 0 && !u 1) || (u 0 && u 1 && !u 2)

/-- NPN equivalence of `K`-input Boolean functions (input permutation, input negations,
optional output negation). -/
def NpnEquiv {K : ℕ} (φ ψ : (Fin K → Bool) → Bool) : Prop :=
  ∃ (σ : Equiv.Perm (Fin K)) (inFlip : Fin K → Bool) (outFlip : Bool),
    ∀ u : Fin K → Bool, ψ u = xor (φ (fun j => xor (u (σ j)) (inFlip j))) outFlip

/-- The `MAJ_3` NPN class (`8` gates). -/
def maj3Class : Set ((Fin 3 → Bool) → Bool) :=
  { φ | NpnEquiv maj3Fn φ }

/-- The `f_25` NPN class (`48` gates). -/
def f25Class : Set ((Fin 3 → Bool) → Bool) :=
  { φ | NpnEquiv f25Fn φ }

/-- `G_208`: all `3`-input Boolean functions outside the `f_25` NPN class (`208` gates). -/
def G208 : Set ((Fin 3 → Bool) → Bool) :=
  { φ | ¬ NpnEquiv f25Fn φ }

lemma npnEquiv_output_neg {K : ℕ} {φ ψ : (Fin K → Bool) → Bool} (h : NpnEquiv φ ψ) :
    NpnEquiv φ (fun u => !ψ u) := by
  obtain ⟨σ, inFlip, outFlip, hEq⟩ := h
  refine ⟨σ, inFlip, !outFlip, fun u => ?_⟩
  dsimp only
  rw [hEq u]
  cases φ (fun j => xor (u (σ j)) (inFlip j)) <;> cases outFlip <;> rfl

lemma closedUnderOutputNeg_maj3Class : ClosedUnderOutputNeg 3 maj3Class :=
  fun _ h => npnEquiv_output_neg h

lemma closedUnderOutputNeg_G208 : ClosedUnderOutputNeg 3 G208 := by
  intro φ hφ hneg
  apply hφ
  have := npnEquiv_output_neg hneg
  simpa using this

lemma closedUnderOutputNeg_univ (K : ℕ) :
    ClosedUnderOutputNeg K (Set.univ : Set ((Fin K → Bool) → Bool)) :=
  fun _ _ => trivial

/-! ## Information Measures in Nats and Finite Channels -/

/-- Kullback-Leibler divergence `D_KL(P ‖ Q)` in **nats**. -/
noncomputable def klNats {α : Type*} [Fintype α] (P Q : ProbDist α) : ℝ :=
  Real.log 2 * klDivergence P Q

/-- Mutual information `I(X; Y)` in **nats**. -/
noncomputable def miNats {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) : ℝ :=
  Real.log 2 * mutualInfo P

/-- Conditional mutual information `I(X; Y | Z)` in **nats**. -/
noncomputable def condMiNats {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β × γ)) : ℝ :=
  Real.log 2 * condMutualInfo P

lemma klNats_eq_sum {α : Type*} [Fintype α] (P Q : ProbDist α) :
    klNats P Q = ∑ a : α, if P.pmf a ≤ 0 then 0 else P.pmf a * Real.log (P.pmf a / Q.pmf a) := by
  unfold klNats klDivergence log2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs
  · simp
  · have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    field_simp [hlog2]

/-- A discrete memoryless channel `T : U → ProbDist Y`. -/
abbrev Channel (U Y : Type*) [Fintype U] [Fintype Y] := U → ProbDist Y

/-- Pushforward of `q : ProbDist U` through a channel `T : Channel U Y`. -/
def applyChannel {U Y : Type*} [Fintype U] [Fintype Y] (T : Channel U Y) (q : ProbDist U) :
    ProbDist Y where
  pmf := fun y => ∑ u : U, q.pmf u * (T u).pmf y
  nonneg := fun y => Finset.sum_nonneg (fun u _ => mul_nonneg (q.nonneg u) ((T u).nonneg y))
  sum_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (T _).sum_one, mul_one, q.sum_one]

/-- Joint law of `(X, T(U))` induced by `P : ProbDist (X × U)` and channel `T : Channel U Y`. -/
def jointWithChannel {X U Y : Type*} [Fintype X] [Fintype U] [Fintype Y]
    (P : ProbDist (X × U)) (T : Channel U Y) : ProbDist (X × Y) where
  pmf := fun xy => ∑ u : U, P.pmf (xy.1, u) * (T u).pmf xy.2
  nonneg := fun xy => Finset.sum_nonneg (fun u _ => mul_nonneg (P.nonneg _) ((T u).nonneg _))
  sum_one := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x : X, ∑ y : Y, ∑ u : U, P.pmf (x, u) * (T u).pmf y = ∑ u : U, P.pmf (x, u) := by
      intro x
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.mul_sum, (T u).sum_one, mul_one]
    simp_rw [h1]
    rw [← Fintype.sum_prod_type]
    exact P.sum_one

/-- Binary symmetric channel `BSC(d)` for `d ∈ [0, 1]`. -/
def bscChannel (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) : Channel Bool Bool :=
  fun b => ProbDist.bernoulli (if b then 1 - d else d)
    (by cases b <;> simp <;> linarith)
    (by cases b <;> simp <;> linarith)

/-- Effective `K`-input noisy gate channel `T_{φ, d₁, d₂}^{(F)}`: input coordinates in `F`
experience independent `BSC(d₂)` flips before `φ`, and the output experiences `BSC(d₁)`. -/
def effectiveGateChannel {K : ℕ} (φ : (Fin K → Bool) → Bool) (F : Finset (Fin K))
    (d₁ d₂ : ℝ) (hd₁0 : 0 ≤ d₁) (hd₁1 : d₁ ≤ 1) (hd₂0 : 0 ≤ d₂) (hd₂1 : d₂ ≤ 1) :
    Channel (Fin K → Bool) Bool :=
  fun u =>
    let p1 : ℝ := ∑ e : Fin K → Bool,
      (∏ j : Fin K, if j ∈ F then (if e j then d₂ else 1 - d₂) else (if e j then 0 else 1)) *
      (if φ (fun j => xor (u j) (e j)) then 1 - d₁ else d₁)
    have hsum_w : ∑ e : Fin K → Bool,
        (∏ j : Fin K, if j ∈ F then (if e j then d₂ else 1 - d₂) else (if e j then 0 else 1)) = 1 := by
      rw [← Fintype.prod_sum (fun (j : Fin K) (b : Bool) =>
        if j ∈ F then (if b then d₂ else 1 - d₂) else (if b then 0 else 1))]
      apply Finset.prod_eq_one
      intro j _
      by_cases hj : j ∈ F <;> simp [hj]
    have hw_nn : ∀ e : Fin K → Bool,
        0 ≤ ∏ j : Fin K, if j ∈ F then (if e j then d₂ else 1 - d₂) else (if e j then 0 else 1) := by
      intro e
      apply Finset.prod_nonneg
      intro j _
      by_cases hj : j ∈ F <;> cases e j <;> simp [hj] <;> linarith
    have hp0 : 0 ≤ p1 := by
      apply Finset.sum_nonneg
      intro e _
      apply mul_nonneg (hw_nn e)
      split_ifs <;> linarith
    have hp1 : p1 ≤ 1 := by
      calc
        p1 ≤ ∑ e : Fin K → Bool,
            (∏ j : Fin K, if j ∈ F then (if e j then d₂ else 1 - d₂) else (if e j then 0 else 1)) * 1 := by
          apply Finset.sum_le_sum
          intro e _
          apply mul_le_mul_of_nonneg_left _ (hw_nn e)
          split_ifs <;> linarith
        _ = 1 := by simp [hsum_w]
    ProbDist.bernoulli p1 hp0 hp1

/-- Restriction of a product tuple `u : (j : Fin K) → U j` to a subset `A : Finset (Fin K)`. -/
def restrictTuple {K : ℕ} {U : Fin K → Type*} (A : Finset (Fin K))
    (u : (j : Fin K) → U j) : (j : A) → U j.1 :=
  fun j => u j.1

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

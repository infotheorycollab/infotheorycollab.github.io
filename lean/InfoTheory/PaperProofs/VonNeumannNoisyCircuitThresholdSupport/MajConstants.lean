import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.LayeredConverses
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.Compose

/-!
# Majority Circuits with Constant Inputs (Theorem 7)

Every gate of the `MAJ_3` NPN class is self-dual, so a circuit over this class whose primary inputs are only
`x₀, …, x_{n-1}` computes a self-dual function, and no noise rate admits reliable computation
(`layered_maj3_no_constants`). Theorem 7 therefore supplies the constants `0` and `1` as two further noiseless
primary inputs. This file transfers the sensitivity bound and the converse to that class, and shows that
its threshold set contains `δ = 0`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-! ## Self-duality -/

lemma maj3Fn_not : ∀ u : Fin 3 → Bool, maj3Fn (fun j => !u j) = !maj3Fn u := by decide +kernel

lemma maj3Class_selfDual {φ : (Fin 3 → Bool) → Bool} (h : φ ∈ maj3Class) (u : Fin 3 → Bool) :
    φ (fun j => !u j) = !φ u := by
  obtain ⟨σ, a, b, h⟩ := h
  rw [h, h]
  have : (fun j => xor (!u (σ j)) (a j)) = fun j => !(xor (u (σ j)) (a j)) := by
    funext j; cases u (σ j) <;> cases a j <;> rfl
  rw [this, maj3Fn_not]
  cases maj3Fn (fun j => xor (u (σ j)) (a j)) <;> cases b <;> rfl

lemma wv_not {n G : ℕ} {C : BoolCircuit n 3 G} (hC : UsesGates C maj3Class) (x : Fin n → Bool)
    (e : Fin G → Bool) (w : Fin (n + G)) : wv C (fun i => !x i) e w = !wv C x e w := by
  obtain ⟨m, hm⟩ : ∃ m, w.1 = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing w with
  | ind m ih =>
    rcases wire_cases w with ⟨k, rfl⟩ | ⟨g, rfl⟩
    · rw [wv_prim, wv_prim]
    · rw [wv_gate, wv_gate]
      have : (fun j => wv C (fun i => !x i) e (pw C g j)) = fun j => !wv C x e (pw C g j) := by
        funext j
        refine ih _ ?_ _ rfl
        have := (C.inputs g j).2; simp only [gw] at hm; simp only [pw]; omega
      rw [this, maj3Class_selfDual (hC g)]
      cases C.gateFn g (fun j => wv C x e (pw C g j)) <;> cases e g <;> rfl

lemma circuitOutputProb_not {n G : ℕ} {C : BoolCircuit n 3 G} (hC : UsesGates C maj3Class) (δ : ℝ)
    (x : Fin n → Bool) : circuitOutputProb C δ (fun i => !x i) = 1 - circuitOutputProb C δ x := by
  rw [eq_sub_iff_add_eq, ← sum_bernWeight (G := G) δ]
  unfold circuitOutputProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h : evalWire C (fun i => !x i) e C.outWire.1 C.outWire.2 = !evalWire C x e C.outWire.1 C.outWire.2 :=
    wv_not hC x e C.outWire
  rw [h]
  unfold bernWeight
  cases evalWire C x e C.outWire.1 C.outWire.2 <;> simp

/-- Without constants, circuits over the `MAJ_3` class admit reliable computation at no noise rate. -/
theorem layered_maj3_no_constants (δ : ℝ) :
    ¬ IsReliablyComputableIn 3 (layeredCircuitsOver maj3Class) δ := by
  rintro ⟨_, _, ε, hε, h⟩
  obtain ⟨G, C, hC, h⟩ := h 1 le_rfl (fun _ => true)
  have h0 := h (fun _ => false)
  have h1 := h (fun i => !(fun _ => false) i)
  rw [circuitOutputProb_not hC.2] at h1
  simp only [↓reduceIte] at h0 h1
  have a0 := (abs_le.mp h0).1
  have a1 := (abs_le.mp h1).1
  linarith

/-! ## Circuits with constant inputs -/

/-- The primary input vector `(x, 0, 1)`. -/
def withConst {n : ℕ} (x : Fin n → Bool) : Fin (n + 2) → Bool := Fin.append x ![false, true]

/-- Reliable computation at noise rate `δ` by circuits of the class `Cclass` whose primary inputs are
`x₀, …, x_{n-1}` and the two noiseless constants `0, 1`. -/
def IsReliablyComputableWithConst (K : ℕ) (Cclass : CircuitClass K) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ δ < 1 / 2 ∧
  ∃ ε₀ > 0, ∀ (n : ℕ), 1 ≤ n → ∀ (f : (Fin n → Bool) → Bool),
    ∃ (G : ℕ) (C : BoolCircuit (n + 2) K G), Cclass (n + 2) G C ∧
      ∀ x : Fin n → Bool,
        |circuitOutputProb C δ (withConst x) - (if f x then (1 : ℝ) else 0)| ≤ 1 / 2 - ε₀

/-- Noise threshold of a circuit class with constant inputs. -/
noncomputable def noisyCircuitThresholdWithConst (K : ℕ) (Cclass : CircuitClass K) : ℝ :=
  sSup { δ : ℝ | IsReliablyComputableWithConst K Cclass δ }

/-- Total squared sensitivity in the `n` free inputs of a circuit with constants. -/
noncomputable def freeSensitivity {n K G : ℕ} (C : BoolCircuit (n + 2) K G) (δ : ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, (circuitOutputProb C δ (withConst x) - circuitOutputProb C δ (withConst (flipInput x i))) ^ 2

lemma withConst_flipInput {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    withConst (flipInput x i) = flipInput (withConst x) (Fin.castAdd 2 i) := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · unfold withConst flipInput
    rw [Fin.append_left, Fin.append_left]
    by_cases h : j = i
    · subst h; simp
    · rw [Function.update_of_ne h, Function.update_of_ne (fun h' => h (Fin.castAdd_injective _ _ h')),
        Fin.append_left]
  · unfold withConst flipInput
    rw [Fin.append_right, Function.update_of_ne, Fin.append_right]
    intro h; have := congrArg Fin.val h; simp at this; omega

lemma freeSensitivity_le {n K G : ℕ} (C : BoolCircuit (n + 2) K G) (δ : ℝ) (x : Fin n → Bool) :
    freeSensitivity C δ x ≤ squaredSensitivity C δ (withConst x) := by
  unfold freeSensitivity squaredSensitivity
  rw [Fin.sum_univ_add]
  simp_rw [withConst_flipInput]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- A sensitivity bound in the free inputs rules out reliable computation of parity. -/
lemma not_reliable_of_freeSensitivity {K : ℕ} {Cclass : CircuitClass K} {δ M : ℝ}
    (hb : ∀ (n G : ℕ) (C : BoolCircuit (n + 2) K G), Cclass (n + 2) G C →
      ∀ x : Fin n → Bool, freeSensitivity C δ x ≤ M) :
    ¬ IsReliablyComputableWithConst K Cclass δ := by
  rintro ⟨_, _, ε, hε, hrel⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (M / (4 * ε ^ 2)))
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn
    exact_mod_cast this.le
  obtain ⟨G, C, hC, hpar⟩ := hrel n hn1 parityFn
  let x₀ : Fin n → Bool := fun _ => false
  have hlow : ∀ i : Fin n, 4 * ε ^ 2 ≤
      (circuitOutputProb C δ (withConst x₀) - circuitOutputProb C δ (withConst (flipInput x₀ i))) ^ 2 := by
    intro i
    have h0 := abs_le.mp (hpar x₀)
    have h1 := abs_le.mp (hpar (flipInput x₀ i))
    rw [parityFn_flipInput] at h1
    cases hp : parityFn x₀
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h0 h1
      nlinarith [h0.2, h1.1]
    · simp only [hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at h0 h1
      nlinarith [h0.1, h1.2]
  have hsum : (n : ℝ) * (4 * ε ^ 2) ≤ freeSensitivity C δ x₀ := by
    calc (n : ℝ) * (4 * ε ^ 2) = ∑ _ : Fin n, (4 * ε ^ 2) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hlow i
  have h1 : M / (4 * ε ^ 2) < n := (le_max_right _ _).trans_lt hn
  have h2 := (div_lt_iff₀ (by positivity)).mp h1
  linarith [hb n G C hC x₀]

/-! ## Reliable computation at noise rate zero -/

section noiseless
variable {n : ℕ}

/-- `C` is a strictly layered circuit over the `MAJ_3` class. -/
def LM {G : ℕ} (C : BoolCircuit (n + 2) 3 G) : Prop := IsStrictlyLayered C ∧ UsesGates C maj3Class

/-- Some wire of `C` at height `d` carries `f` when there is no noise. -/
def Has {G : ℕ} (C : BoolCircuit (n + 2) 3 G) (f : (Fin n → Bool) → Bool) (d : ℕ) : Prop :=
  ∃ w, wht C w = d ∧ ∀ x, wv C (withConst x) (fun _ => false) w = f x

/-- The one-gate circuit with gate `φ`. -/
def oneGate (φ : (Fin 3 → Bool) → Bool) : BoolCircuit 3 3 1 where
  inputs := fun _ j => ⟨j.1, by omega⟩
  gateFn := fun _ => φ
  outWire := gw 0

lemma pw_oneGate (φ : (Fin 3 → Bool) → Bool) (g : Fin 1) (j : Fin 3) : pw (oneGate φ) g j = primW j := rfl

/-- Adding one gate at height `d + 1`. -/
lemma add_gate {G : ℕ} {C : BoolCircuit (n + 2) 3 G} (hC : LM C) {φ : (Fin 3 → Bool) → Bool}
    (hφ : φ ∈ maj3Class) {f : Fin 3 → (Fin n → Bool) → Bool} {d : ℕ} (h : ∀ j, Has C (f j) d) :
    ∃ C' : BoolCircuit (n + 2) 3 (G + 1), LM C' ∧ (∀ g e, Has C g e → Has C' g e) ∧
      wht C' C'.outWire = d + 1 ∧
      ∀ x, wv C' (withConst x) (fun _ => false) C'.outWire = φ fun j => f j x := by
  choose μ hμ hf using h
  have hp : ∀ j, pw (appendC C (oneGate φ) μ) (Fin.natAdd G 0) j = castW 1 (μ j) := fun j => by
    rw [pw_append_right, pw_oneGate, embW_prim]
  have hh : wht (appendC C (oneGate φ) μ) (gw (Fin.natAdd G 0)) = d + 1 := by
    rw [wht_gw]
    simp_rw [hp, wht_append_left, hμ]
    rw [Finset.sup_const Finset.univ_nonempty, add_comm]
  have ho : (appendC C (oneGate φ) μ).outWire = gw (Fin.natAdd G 0) := embW_gw μ 0
  refine ⟨appendC C (oneGate φ) μ, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro g j
    change wht _ (pw (appendC C (oneGate φ) μ) g j) + 1 = wht _ (gw g)
    refine Fin.addCases (fun g => ?_) (fun g => ?_) g
    · rw [pw_append_left, wht_append_left, ← castW_gw, wht_append_left]
      exact hC.1 g j
    · obtain rfl : g = 0 := Subsingleton.elim _ _
      rw [hp, wht_append_left, hμ, hh]
  · intro g
    refine Fin.addCases (fun g => ?_) (fun g => ?_) g
    · rw [gateFn_append_left]; exact hC.2 g
    · rw [gateFn_append_right]; exact hφ
  · rintro g e ⟨w, h1, h2⟩
    exact ⟨castW 1 w, by rw [wht_append_left, h1], fun x => by rw [wv_append_left]; exact h2 x⟩
  · rw [ho, hh]
  · intro x
    rw [ho, wv_gate, gateFn_append_right, Bool.xor_false]
    simp_rw [hp, wv_append_left]
    change φ _ = _
    congr 1; funext j; exact hf j x

/-- Every circuit of the class can be extended by a wire at height `d` that carries `f`. -/
def Comp (f : (Fin n → Bool) → Bool) (d : ℕ) : Prop :=
  ∀ (G : ℕ) (C : BoolCircuit (n + 2) 3 G), LM C →
    ∃ (G' : ℕ) (C' : BoolCircuit (n + 2) 3 G'), LM C' ∧ (∀ g e, Has C g e → Has C' g e) ∧ Has C' f d

lemma comp_prim (k : Fin (n + 2)) : Comp (fun x : Fin n → Bool => withConst x k) 0 := fun G C hC =>
  ⟨G, C, hC, fun _ _ h => h, primW k, wht_prim C k, fun x => wv_prim C _ _ k⟩

lemma comp_gate {φ : (Fin 3 → Bool) → Bool} (hφ : φ ∈ maj3Class) {f : Fin 3 → (Fin n → Bool) → Bool} {d : ℕ}
    (h : ∀ j, Comp (f j) d) : Comp (fun x => φ fun j => f j x) (d + 1) := by
  intro G C hC
  obtain ⟨G₀, C₀, h0, m0, a0⟩ := h 0 G C hC
  obtain ⟨G₁, C₁, h1, m1, a1⟩ := h 1 G₀ C₀ h0
  obtain ⟨G₂, C₂, h2, m2, a2⟩ := h 2 G₁ C₁ h1
  obtain ⟨C₃, h3, m3, a3, b3⟩ := add_gate h2 hφ (f := f) (d := d) (fun j => by
    fin_cases j
    · exact m2 _ _ (m1 _ _ a0)
    · exact m2 _ _ a1
    · exact a2)
  exact ⟨_, C₃, h3, fun g e hg => m3 _ _ (m2 _ _ (m1 _ _ (m0 _ _ hg))), C₃.outWire, a3, b3⟩

lemma maj3Fn_mem : maj3Fn ∈ maj3Class := ⟨1, fun _ => false, false, fun u => by simp⟩

lemma comp_succ {f : (Fin n → Bool) → Bool} {d : ℕ} (h : Comp f d) : Comp f (d + 1) := by
  have := comp_gate maj3Fn_mem (f := fun _ => f) fun _ => h
  convert this using 2 with x
  unfold maj3Fn; cases f x <;> decide

lemma comp_mono {f : (Fin n → Bool) → Bool} {d d' : ℕ} (h : Comp f d) (hd : d ≤ d') : Comp f d' := by
  induction d', hd using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact comp_succ ih

/-- Functions computed at some height. -/
def Cpt (f : (Fin n → Bool) → Bool) : Prop := ∃ d, Comp f d

lemma cpt_const (b : Bool) : Cpt (fun _ : Fin n → Bool => b) := by
  cases b
  · refine ⟨0, ?_⟩; convert comp_prim (n := n) (Fin.natAdd n 0) using 2; simp [withConst]
  · refine ⟨0, ?_⟩; convert comp_prim (n := n) (Fin.natAdd n 1) using 2; simp [withConst]

lemma cpt_coord (i : Fin n) : Cpt (fun x : Fin n → Bool => x i) := by
  refine ⟨0, ?_⟩; convert comp_prim (n := n) (Fin.castAdd 2 i) using 2; simp [withConst]

lemma cpt_not {f : (Fin n → Bool) → Bool} (h : Cpt f) : Cpt fun x => !f x := by
  obtain ⟨d, h⟩ := h
  have := comp_gate (closedUnderOutputNeg_maj3Class _ maj3Fn_mem) (f := fun _ => f) fun _ => h
  refine ⟨d + 1, ?_⟩
  convert this using 2 with x
  unfold maj3Fn; cases f x <;> decide

lemma cpt_and {f g : (Fin n → Bool) → Bool} (hf : Cpt f) (hg : Cpt g) : Cpt fun x => f x && g x := by
  obtain ⟨a, hf⟩ := hf
  obtain ⟨b, hg⟩ := hg
  obtain ⟨c, h0⟩ := cpt_const (n := n) false
  have := comp_gate maj3Fn_mem (f := ![f, g, fun _ => false]) (d := max a (max b c)) (fun j => by
    fin_cases j
    · exact comp_mono hf (le_max_left _ _)
    · exact comp_mono hg ((le_max_left _ _).trans (le_max_right _ _))
    · exact comp_mono h0 ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨max a (max b c) + 1, ?_⟩
  convert this using 2 with x
  have e : ∀ a b : Bool, (a && b) = maj3Fn ![a, b, false] := by decide +kernel
  rw [e]
  congr 1; funext j; fin_cases j <;> rfl

lemma cpt_point (y : Fin n → Bool) (s : Finset (Fin n)) :
    Cpt fun x : Fin n → Bool => decide (∀ i ∈ s, x i = y i) := by
  induction s using Finset.induction_on with
  | empty => simpa using cpt_const (n := n) true
  | insert i s _ ih =>
    have h1 : Cpt fun x : Fin n → Bool => decide (x i = y i) := by
      cases h : y i
      · convert cpt_not (cpt_coord i) using 2 with x; cases x i <;> decide
      · convert cpt_coord i using 2 with x; cases x i <;> decide
    convert cpt_and h1 ih using 2 with x
    simp [Finset.forall_mem_insert]

/-- Every Boolean function is computed without noise by a strictly layered circuit of `MAJ_3`-type gates
with constant inputs. -/
theorem cpt_all (f : (Fin n → Bool) → Bool) : Cpt f := by
  classical
  have key : ∀ t : Finset (Fin n → Bool), Cpt fun x : Fin n → Bool => !decide (x ∈ t) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using cpt_const (n := n) true
    | insert y t _ ih =>
      convert cpt_and (cpt_not (cpt_point y Finset.univ)) ih using 2 with x
      rw [← Bool.not_or, ← Bool.decide_or]
      congr 1
      simp [Finset.mem_insert, funext_iff]
  have := key (Finset.univ.filter fun x => f x = false)
  convert this using 2 with x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases f x <;> decide

end noiseless

lemma circuitOutputProb_zero {n K G : ℕ} (C : BoolCircuit n K G) (x : Fin n → Bool) :
    circuitOutputProb C 0 x = if wv C x (fun _ => false) C.outWire then 1 else 0 := by
  unfold circuitOutputProb
  rw [Finset.sum_eq_single fun _ => false]
  · simp only [wv, Bool.false_eq_true, ↓reduceIte, sub_zero, Finset.prod_const_one, mul_one]
    first | rfl | congr | (split_ifs <;> rfl)
  · intro e _ he
    obtain ⟨g, hg⟩ : ∃ g, e g = true := by
      by_contra h; push Not at h
      exact he (funext fun g => by simpa using h g)
    rw [Finset.prod_eq_zero (Finset.mem_univ g) (by simp [hg]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Noise rate `0` admits reliable computation by strictly layered `MAJ_3` circuits with constants. -/
theorem layered_maj3_const_zero : IsReliablyComputableWithConst 3 (layeredCircuitsOver maj3Class) 0 := by
  refine ⟨le_rfl, by norm_num, 1 / 2, by norm_num, fun n hn f => ?_⟩
  obtain ⟨d, hd⟩ := cpt_all f
  let E : BoolCircuit (n + 2) 3 0 := ⟨fun g => g.elim0, fun g => g.elim0, ⟨0, by omega⟩⟩
  obtain ⟨G, C, hC, _, hf⟩ := hd 0 E ⟨fun g => g.elim0, fun g => g.elim0⟩
  obtain ⟨C', hC', _, _, hv⟩ := add_gate hC maj3Fn_mem (f := fun _ => f) (d := d) fun _ => hf
  refine ⟨_, C', hC', fun x => ?_⟩
  rw [circuitOutputProb_zero, hv x]
  have : maj3Fn (fun _ => f x) = f x := by unfold maj3Fn; cases f x <;> decide
  rw [this]; simp

/-! ## Theorem 7 -/

/-- **Theorem 7.** For strictly layered circuits over the `MAJ_3` NPN class whose primary inputs are
`x₀, …, x_{n-1}` and the constants `0, 1`, and every `δ ∈ [3689/20000, 1/2)`, the squared sensitivity in `x` is
at most `18 ln 2` and reliable computation fails. The set of noise rates that admit reliable computation
contains `0`, and its supremum is at most `3689/20000`. -/
theorem layered_maj3_const_converse :
    (∀ (n G : ℕ) (C : BoolCircuit (n + 2) 3 G), IsStrictlyLayered C → UsesGates C maj3Class →
      ∀ δ : ℝ, 3689 / 20000 ≤ δ → δ < 1 / 2 →
      ∀ x : Fin n → Bool, freeSensitivity C δ x ≤ 18 * Real.log 2) ∧
    (∀ δ : ℝ, 3689 / 20000 ≤ δ → ¬ IsReliablyComputableWithConst 3 (layeredCircuitsOver maj3Class) δ) ∧
    IsReliablyComputableWithConst 3 (layeredCircuitsOver maj3Class) 0 ∧
    0 ≤ noisyCircuitThresholdWithConst 3 (layeredCircuitsOver maj3Class) ∧
    noisyCircuitThresholdWithConst 3 (layeredCircuitsOver maj3Class) ≤ 3689 / 20000 := by
  have h1 : ∀ (n G : ℕ) (C : BoolCircuit (n + 2) 3 G), IsStrictlyLayered C → UsesGates C maj3Class →
      ∀ δ : ℝ, 3689 / 20000 ≤ δ → δ < 1 / 2 → ∀ x : Fin n → Bool, freeSensitivity C δ x ≤ 18 * Real.log 2 :=
    fun n G C hL hU δ a b x =>
      (freeSensitivity_le C δ x).trans (layered_maj3_converse.1 (n + 2) G C hL hU δ a b _)
  have h2 : ∀ δ : ℝ, 3689 / 20000 ≤ δ → ¬ IsReliablyComputableWithConst 3 (layeredCircuitsOver maj3Class) δ :=
    fun δ a hr => not_reliable_of_freeSensitivity (fun n G C hC x => h1 n G C hC.1 hC.2 δ a hr.2.1 x) hr
  have hle : ∀ δ ∈ { δ : ℝ | IsReliablyComputableWithConst 3 (layeredCircuitsOver maj3Class) δ },
      δ ≤ 3689 / 20000 := fun δ hδ => by
    by_contra h; push Not at h
    exact h2 δ h.le hδ
  exact ⟨h1, h2, layered_maj3_const_zero, le_csSup ⟨_, hle⟩ layered_maj3_const_zero,
    csSup_le ⟨0, layered_maj3_const_zero⟩ hle⟩

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

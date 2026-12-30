import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.Defs
import InfoTheory.PaperProofs.NoisyCircuitLinearResponse
import InfoTheory.Solutions.VonNeumannNoisyCircuitThresholdSupport.ReliabilitySlope

/-!
# Linear-Response Lemmas and the Pairwise-Marginal Construction

Ingredients of Theorem 10 (mixture reliability forces a fixed circuit with slope above `1`, dual circuits, downward
closure, continuity and openness of the slope condition, and the integer form of `Γ_C(1/6) ≤ 1`) and the explicit
10-bit, 8-word construction behind Proposition 3. The full Theorem 10 is in `SlopeEquivalence`, Proposition 2 in
`SlopeL2`, and Proposition 3 in `ClassicalComplements`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold
open InfoTheory.PaperProofs.NoisyCircuitLinearResponse (spinSum majority pointwise_correlation
  reliable_majority_correlation symmetrized_slope)
open InfoTheory.Solutions.VonNeumannNoisyCircuitThresholdSupport (spinSum_abs_lower
  uniformInputSlope biasedContrast hasDerivAt_biasedContrast exists_slope_gt_of_reliable)

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

private lemma sum_fin3_bool (f : (Fin 3 → Bool) → ℝ) :
    ∑ u : Fin 3 → Bool, f u =
      f (fun i => match i with | 0 => false | 1 => false | 2 => false) +
      f (fun i => match i with | 0 => false | 1 => false | 2 => true) +
      f (fun i => match i with | 0 => false | 1 => true | 2 => false) +
      f (fun i => match i with | 0 => false | 1 => true | 2 => true) +
      f (fun i => match i with | 0 => true | 1 => false | 2 => false) +
      f (fun i => match i with | 0 => true | 1 => false | 2 => true) +
      f (fun i => match i with | 0 => true | 1 => true | 2 => false) +
      f (fun i => match i with | 0 => true | 1 => true | 2 => true) := by
  let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun u => (u 0, u 1, u 2)
      invFun := fun t i => match i with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2
      left_inv := fun u => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_symm_mk]
  ring

/-! ## Theorem 10 (Part 1): Mixture Necessity `(a) ⇒ (b) ⇒ (c)` -/

/-- Reliable computation at noise rate `δ` by arbitrary finite input-independent mixtures of
`3`-input circuits. -/
def IsReliablyComputableByMixture (δ : ℝ) : Prop :=
  0 ≤ δ ∧ δ < 1 / 2 ∧
  ∃ ε₀ > 0, ∀ (n : ℕ), 1 ≤ n → ∀ (f : (Fin n → Bool) → Bool),
    ∃ (m : ℕ) (w : Fin m → ℝ) (G : Fin m → ℕ) (C : (k : Fin m) → BoolCircuit n 3 (G k)),
      (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧
      ∀ x : Fin n → Bool,
        |(∑ k, w k * circuitOutputProb (C k) δ x) - (if f x then (1 : ℝ) else 0)| ≤ 1 / 2 - ε₀

/-- **Theorem 10(1), `(a) ⇒ (b)`:** Ordinary reliable computation implies mixture reliability. -/
theorem reliable_imp_mixture_reliable {δ : ℝ} (h : IsReliablyComputable 3 δ) :
    IsReliablyComputableByMixture δ := by
  obtain ⟨hδ0, hδ1, ε₀, hε₀, hrel⟩ := h
  refine ⟨hδ0, hδ1, ε₀, hε₀, fun n hn f => ?_⟩
  obtain ⟨G, C, hC⟩ := hrel n hn f
  refine ⟨1, fun _ => 1, fun _ => G, fun _ => C, fun _ => by norm_num, by simp, fun x => ?_⟩
  simpa using hC x

/-- **Theorem 10(1), `(b) ⇒ (c)`:** Mixture reliability forces a finite fixed `3`-input circuit
with uniform-input slope `Γ_C(δ) > 1`. -/
theorem mixture_reliable_imp_exists_slope_gt_one {δ : ℝ} (h : IsReliablyComputableByMixture δ) :
    ∃ (n G : ℕ) (C : BoolCircuit n 3 G), 1 ≤ n ∧ 1 < uniformInputSlope C δ := by
  obtain ⟨_, _, ε₀, hε₀, hrel⟩ := h
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε₀)
  have hk0 : 0 < k := by
    have hpos : (0 : ℝ) < 1 / ε₀ := by positivity
    exact_mod_cast hpos.trans hk
  have hn : 1 ≤ k ^ 2 := one_le_pow₀ hk0
  obtain ⟨m, w, G, C, hw_nn, hw_sum, hmix⟩ := hrel (k ^ 2) hn majority
  -- Show the mixture's expected slope exceeds `1`.
  have havg_gt : 1 < ∑ j : Fin m, w j * uniformInputSlope (C j) δ := by
    have hpw : ∀ x : Fin (k ^ 2) → Bool,
        2 * ε₀ * |spinSum x| ≤
          (2 * (∑ j : Fin m, w j * circuitOutputProb (C j) δ x) - 1) * spinSum x :=
      fun x => pointwise_correlation (hmix x)
    have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hpw x)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k ^ 2) := by positivity
    have hLHS : 2 * ε₀ * ((k : ℝ) / 2) ≤
        (∑ x : Fin (k ^ 2) → Bool, 2 * ε₀ * |spinSum x|) / (2 : ℝ) ^ (k ^ 2) := by
      rw [← Finset.mul_sum, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (spinSum_abs_lower k hk0) (by positivity)
    have hRHS_eq : (∑ x : Fin (k ^ 2) → Bool,
          (2 * (∑ j : Fin m, w j * circuitOutputProb (C j) δ x) - 1) * spinSum x) / (2 : ℝ) ^ (k ^ 2) =
        ∑ j : Fin m, w j * uniformInputSlope (C j) δ := by
      unfold uniformInputSlope
      simp_rw [← mul_div_assoc, ← Finset.sum_div]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      have h1 : (2 * (∑ j : Fin m, w j * circuitOutputProb (C j) δ x) - 1) * spinSum x =
          ∑ j : Fin m, w j * ((2 * circuitOutputProb (C j) δ x - 1) * spinSum x) := by
        have h2 : 2 * (∑ j : Fin m, w j * circuitOutputProb (C j) δ x) - 1 =
            ∑ j : Fin m, w j * (2 * circuitOutputProb (C j) δ x - 1) := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hw_sum, Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro j _; ring
        rw [h2, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [← Finset.mul_sum]
      exact h1
    have hdiv : (∑ x : Fin (k ^ 2) → Bool, 2 * ε₀ * |spinSum x|) / (2 : ℝ) ^ (k ^ 2) ≤
        (∑ x : Fin (k ^ 2) → Bool,
          (2 * (∑ j : Fin m, w j * circuitOutputProb (C j) δ x) - 1) * spinSum x) / (2 : ℝ) ^ (k ^ 2) :=
      div_le_div_of_nonneg_right hsum hpow_pos.le
    have h1lt : 1 < 2 * ε₀ * ((k : ℝ) / 2) := by
      have : 1 < ε₀ * (k : ℝ) := (div_lt_iff₀ hε₀).mp hk |> fun h => by linarith
      linarith
    linarith
  -- Some component `j` must have `uniformInputSlope (C j) δ > 1`.
  by_contra hall; push Not at hall
  have hle : ∑ j : Fin m, w j * uniformInputSlope (C j) δ ≤ 1 := by
    calc ∑ j : Fin m, w j * uniformInputSlope (C j) δ
        ≤ ∑ j : Fin m, w j * 1 :=
          Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hall (k ^ 2) (G j) (C j) hn) (hw_nn j))
      _ = 1 := by simp only [mul_one, hw_sum]
  linarith

/-! ## Circuit Dualization (`C^d`), Symmetrization (`G = MAJ_3(R, R^d, x')`), and `MUX` Tree -/

/-- Dual circuit `C^d`: replaces each gate `φ_g(u)` by `!φ_g(!u)`. -/
def dualCircuit {n K G : ℕ} (C : BoolCircuit n K G) : BoolCircuit n K G where
  inputs := C.inputs
  gateFn := fun g u => !(C.gateFn g (fun j => !u j))
  outWire := C.outWire

lemma evalWire_dualCircuit {n K G : ℕ} (C : BoolCircuit n K G)
    (x : Fin n → Bool) (e : Fin G → Bool) (w : ℕ) (hw : w < n + G) :
    evalWire (dualCircuit C) (fun i => !x i) e w hw = !evalWire C x e w hw := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    unfold evalWire
    split_ifs with h
    · rfl
    · dsimp only [dualCircuit]
      have harg : (fun j : Fin K => evalWire (dualCircuit C) (fun i => !x i) e
          ((dualCircuit C).inputs ⟨w - n, by omega⟩ j).1
          (by have := ((dualCircuit C).inputs ⟨w - n, by omega⟩ j).2; omega)) =
          (fun j : Fin K => !evalWire C x e (C.inputs ⟨w - n, by omega⟩ j).1
            (by have := (C.inputs ⟨w - n, by omega⟩ j).2; omega)) := by
        ext j
        have hlt := (C.inputs ⟨w - n, by omega⟩ j).2
        dsimp only [dualCircuit] at hlt ⊢
        exact ih _ (by omega) (by omega)
      have hfn : (!(C.gateFn ⟨w - n, by omega⟩ (fun j => !evalWire (dualCircuit C) (fun i => !x i) e
          ((dualCircuit C).inputs ⟨w - n, by omega⟩ j).1
          (by have := ((dualCircuit C).inputs ⟨w - n, by omega⟩ j).2; omega)))) =
          (!(C.gateFn ⟨w - n, by omega⟩ (fun j => evalWire C x e
            (C.inputs ⟨w - n, by omega⟩ j).1
            (by have := (C.inputs ⟨w - n, by omega⟩ j).2; omega)))) := by
        congr 1; congr 1; ext j
        have := congrFun harg j
        dsimp only at this
        rw [this, Bool.not_not]
      change ((!(C.gateFn ⟨w - n, by omega⟩ (fun j => !evalWire (dualCircuit C) (fun i => !x i) e
          ((dualCircuit C).inputs ⟨w - n, by omega⟩ j).1
          (by have := ((dualCircuit C).inputs ⟨w - n, by omega⟩ j).2; omega)))) ^^ e ⟨w - n, by omega⟩) = _
      rw [hfn]
      cases C.gateFn ⟨w - n, by omega⟩ _ <;> cases e ⟨w - n, by omega⟩ <;> rfl

lemma circuitOutputProb_dualCircuit {n K G : ℕ} (C : BoolCircuit n K G)
    (δ : ℝ) (x : Fin n → Bool) :
    circuitOutputProb (dualCircuit C) δ (fun i => !x i) = 1 - circuitOutputProb C δ x := by
  unfold circuitOutputProb
  have hsum1 : ∑ e : Fin G → Bool, (∏ g : Fin G, if e g then δ else 1 - δ) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin G) (b : Bool) => if b then δ else 1 - δ)]
    apply Finset.prod_eq_one; intro g _; simp
  have hadd : (∑ e : Fin G → Bool,
        (if evalWire (dualCircuit C) (fun i => !x i) e (dualCircuit C).outWire.1 (dualCircuit C).outWire.2
          then (1 : ℝ) else 0) * (∏ g : Fin G, if e g then δ else 1 - δ)) +
      (∑ e : Fin G → Bool,
        (if evalWire C x e C.outWire.1 C.outWire.2 then (1 : ℝ) else 0) *
          (∏ g : Fin G, if e g then δ else 1 - δ)) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc _ = ∑ e : Fin G → Bool, (∏ g : Fin G, if e g then δ else 1 - δ) := by
          apply Finset.sum_congr rfl; intro e _
          change (if evalWire (dualCircuit C) (fun i => !x i) e C.outWire.1 C.outWire.2 then 1 else 0) * _ + _ = _
          rw [evalWire_dualCircuit]
          cases evalWire C x e C.outWire.1 C.outWire.2 <;> simp
      _ = 1 := hsum1
  exact eq_sub_of_add_eq hadd

lemma biasedContrast_dualCircuit {n K G : ℕ} (C : BoolCircuit n K G) (δ t : ℝ) :
    biasedContrast (dualCircuit C) δ t = -biasedContrast C δ (-t) := by
  unfold biasedContrast
  rw [← neg_div]
  congr 1
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x i => !x i
      invFun := fun x i => !x i
      left_inv := fun x => by ext i; simp
      right_inv := fun x => by ext i; simp }
  rw [← Equiv.sum_comp e, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro x _
  dsimp [e]
  rw [circuitOutputProb_dualCircuit]
  have hprod : (∏ i : Fin n, (1 + t * if (!x i) = true then (1 : ℝ) else -1)) =
      ∏ i : Fin n, (1 + (-t) * if x i = true then (1 : ℝ) else -1) := by
    apply Finset.prod_congr rfl; intro i _
    rcases Bool.eq_false_or_eq_true (x i) with h | h <;> simp [h] <;> ring
  rw [hprod]; ring

lemma uniformInputSlope_dualCircuit {n K G : ℕ} (C : BoolCircuit n K G) (δ : ℝ) :
    uniformInputSlope (dualCircuit C) δ = uniformInputSlope C δ := by
  have h1 := hasDerivAt_biasedContrast (dualCircuit C) δ
  have h2 := hasDerivAt_biasedContrast C δ
  have h3 : HasDerivAt (fun t => -biasedContrast C δ (-t)) (uniformInputSlope C δ) 0 := by
    have ha : HasDerivAt (fun t : ℝ => -t) (-1) 0 := hasDerivAt_neg' 0
    have hb : HasDerivAt (biasedContrast C δ) (uniformInputSlope C δ) (-(0 : ℝ)) := by simpa using h2
    have hc := (HasDerivAt.comp (0 : ℝ) hb ha).neg
    have hmul : -(uniformInputSlope C δ * (-1)) = uniformInputSlope C δ := by ring
    rwa [hmul] at hc
  have heq : biasedContrast (dualCircuit C) δ = fun t => -biasedContrast C δ (-t) :=
    funext (biasedContrast_dualCircuit C δ)
  rw [heq] at h1
  exact h1.unique h3

/-- **Theorem 10(2): Downward closure of `Γ_C(δ) > 1`** via the output-flip coupling
`d_ex = (δ - δ') / (1 - 2δ')` and `flipGates`. -/
theorem slope_gt_one_antitone {n K G : ℕ} (C : BoolCircuit n K G)
    {δ' δ : ℝ} (hδ'0 : 0 ≤ δ') (hδ'_le : δ' ≤ δ) (hδ1 : δ < 1 / 2)
    (hgt : 1 < uniformInputSlope C δ) :
    ∃ e : Fin G → Bool, 1 < uniformInputSlope (flipGates C e) δ' := by
  have hdex_den : 0 < 1 - 2 * δ' := by linarith
  let d_ex : ℝ := (δ - δ') / (1 - 2 * δ')
  have hdex0 : 0 ≤ d_ex := div_nonneg (by linarith) hdex_den.le
  have hdex1 : d_ex ≤ 1 := by
    rw [div_le_one hdex_den]; linarith
  have havg : uniformInputSlope C δ =
      ∑ e : Fin G → Bool, bernWeight d_ex e *
        uniformInputSlope (flipGates C e) δ' := by
    have hcomp : ∀ x : Fin n → Bool,
        circuitOutputProb C δ x =
          ∑ e : Fin G → Bool, bernWeight d_ex e *
            circuitOutputProb (flipGates C e) δ' x := by
      intro x
      exact circuitOutputProb_eq_avg_flipGates C (lt_of_le_of_lt hδ'_le hδ1) hδ'_le x
    have hsum1 : ∑ e : Fin G → Bool, bernWeight d_ex e = 1 := sum_bernWeight d_ex
    unfold uniformInputSlope
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    rw [hcomp x]
    have h2 : 2 * (∑ e : Fin G → Bool, bernWeight d_ex e *
          circuitOutputProb (flipGates C e) δ' x) - 1 =
        ∑ e : Fin G → Bool, bernWeight d_ex e *
          (2 * circuitOutputProb (flipGates C e) δ' x - 1) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum1, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro e _; ring
    rw [h2, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro e _; ring
  by_contra hall; push Not at hall
  have hsum1 : ∑ e : Fin G → Bool, bernWeight d_ex e = 1 := sum_bernWeight d_ex
  have hle : uniformInputSlope C δ ≤ 1 := by
    rw [havg]
    calc _ ≤ ∑ e : Fin G → Bool, bernWeight d_ex e * 1 := by
          apply Finset.sum_le_sum; intro e _
          exact mul_le_mul_of_nonneg_left (hall e) (bernWeight_nonneg hdex0 hdex1 e)
      _ = 1 := by simp only [mul_one, hsum1]
  linarith

/-- Continuity of `δ ↦ uniformInputSlope C δ` (it is a polynomial in `δ`). -/
lemma continuous_uniformInputSlope {n K G : ℕ} (C : BoolCircuit n K G) :
    Continuous (uniformInputSlope C) := by
  have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun x => ∑ i ∈ s, f i x) := by
    intro ι s f hf
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s ha ih =>
      simp_rw [Finset.sum_cons]
      exact (hf a (Finset.mem_cons_self a s)).add (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)))
  have hprod : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun x => ∏ i ∈ s, f i x) := by
    intro ι s f hf
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s ha ih =>
      simp_rw [Finset.prod_cons]
      exact (hf a (Finset.mem_cons_self a s)).mul (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)))
  unfold uniformInputSlope circuitOutputProb
  apply Continuous.div_const
  apply hsum; intro x _
  apply Continuous.mul _ continuous_const
  apply Continuous.sub _ continuous_const
  apply Continuous.mul continuous_const
  apply hsum; intro e _
  apply Continuous.mul continuous_const
  exact hprod Finset.univ (fun g δ => if e g then δ else 1 - δ) (fun g _ => by
    rcases Bool.eq_false_or_eq_true (e g) with h | h <;> simp [h] <;> fun_prop)

/-- **Theorem 10(2): Openness of `{δ | ∃ C, Γ_C(δ) > 1}`** in `ℝ`. -/
theorem isOpen_exists_slope_gt_one :
    IsOpen { δ : ℝ | ∃ (n G : ℕ) (C : BoolCircuit n 3 G), 1 ≤ n ∧ 1 < uniformInputSlope C δ } := by
  rw [isOpen_iff_mem_nhds]
  rintro δ ⟨n, G, C, hn, hgt⟩
  have hcont := continuous_uniformInputSlope C
  have hopen : IsOpen { δ' : ℝ | 1 < uniformInputSlope C δ' } :=
    isOpen_lt continuous_const hcont
  exact Filter.mem_of_superset (hopen.mem_nhds hgt) (fun δ' hδ' => ⟨n, G, C, hn, hδ'⟩)

/-- **Theorem 10(2): Single `MAJ_3` gate has slope `(3/2)(1 - 2δ) > 1` for `δ < 1/6`.** -/
def singleMaj3Circuit : BoolCircuit 3 3 1 where
  inputs := fun _ j => ⟨j.1, by omega⟩
  gateFn := fun _ u => maj3Fn u
  outWire := ⟨3, by omega⟩

theorem uniformInputSlope_singleMaj3 (δ : ℝ) :
    uniformInputSlope singleMaj3Circuit δ = (3 / 2) * (1 - 2 * δ) := by
  unfold uniformInputSlope circuitOutputProb
  let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun x => (x 0, x 1, x 2)
      invFun := fun t i => match i with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2
      left_inv := fun x => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let e1 : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun f => f 0
      invFun := fun b _ => b
      left_inv := fun f => by ext i; fin_cases i; rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_symm_mk]
  have heval : ∀ (x : Fin 3 → Bool),
      (∑ f : Fin 1 → Bool,
        (if evalWire singleMaj3Circuit x f singleMaj3Circuit.outWire.1 singleMaj3Circuit.outWire.2
          then (1 : ℝ) else 0) * (∏ g : Fin 1, if f g then δ else 1 - δ)) =
      if maj3Fn x then 1 - δ else δ := by
    intro x
    rw [← Equiv.sum_comp e1.symm]
    simp only [Fintype.sum_bool, e1, Equiv.coe_fn_symm_mk, Fin.prod_univ_one]
    have h0 : evalWire singleMaj3Circuit x (fun _ => false) 3 (by omega) = maj3Fn x := by
      unfold evalWire; simp [singleMaj3Circuit]; congr 1; ext j; unfold evalWire; simp
    have h1 : evalWire singleMaj3Circuit x (fun _ => true) 3 (by omega) = !maj3Fn x := by
      unfold evalWire; simp [singleMaj3Circuit]; congr 1; ext j; unfold evalWire; simp
    change (if evalWire singleMaj3Circuit x (fun _ => true) 3 (by omega) then 1 else 0) * (if true then δ else 1 - δ) +
      (if evalWire singleMaj3Circuit x (fun _ => false) 3 (by omega) then 1 else 0) * (if false then δ else 1 - δ) = _
    rw [h0, h1]
    cases maj3Fn x <;> simp
  simp only [heval, spinSum, Fin.sum_univ_three, maj3Fn]
  norm_num; ring

/-- **Theorem 10(2): Exact equivalence of `Γ_C(1/6) ≤ 1` with the universal integer inequality
`∑_x ∑_e S(x) C(x; e) 5^{G - |e|} ≤ 2^n 6^G`.** -/
theorem slope_le_one_at_sixth_iff_integer_ineq {n G : ℕ} (C : BoolCircuit n 3 G) :
    uniformInputSlope C (1 / 6) ≤ 1 ↔
      ∑ x : Fin n → Bool, ∑ e : Fin G → Bool,
        spinSum x * (if evalWire C x e C.outWire.1 C.outWire.2 then (1 : ℝ) else -1) *
          (5 : ℝ) ^ (G - (Finset.univ.filter (fun g : Fin G => e g)).card) ≤
        (2 : ℝ) ^ n * (6 : ℝ) ^ G := by
  have h6G : (0 : ℝ) < (6 : ℝ) ^ G := by positivity
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hprod_eq : ∀ e : Fin G → Bool,
      (∏ g : Fin G, if e g then (1 / 6 : ℝ) else 1 - 1 / 6) =
        (5 : ℝ) ^ (G - (Finset.univ.filter (fun g : Fin G => e g)).card) / (6 : ℝ) ^ G := by
    intro e
    have h1 : ∀ g : Fin G, (if e g then (1 / 6 : ℝ) else 1 - 1 / 6) =
        (if e g then (1 : ℝ) else 5) / 6 := fun g => by cases e g <;> norm_num
    simp_rw [h1, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have hsplit : (∏ g : Fin G, if e g then (1 : ℝ) else 5) =
        (∏ g ∈ Finset.univ.filter (fun g : Fin G => e g), (1 : ℝ)) *
        (∏ g ∈ Finset.univ.filter (fun g : Fin G => ¬ e g), (5 : ℝ)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun g : Fin G => e g)]
      congr 1
      · apply Finset.prod_congr rfl; intro g hg; rw [Finset.mem_filter] at hg; simp [hg.2]
      · apply Finset.prod_congr rfl; intro g hg; rw [Finset.mem_filter] at hg; simp [hg.2]
    rw [hsplit, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    have hcard : (Finset.univ.filter (fun g : Fin G => e g)).card +
        (Finset.univ.filter (fun g : Fin G => ¬ e g)).card = G := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
      have hunion : Finset.univ.filter (fun g : Fin G => e g) ∪
          Finset.univ.filter (fun g : Fin G => ¬ e g) = Finset.univ := by
        ext g; simp
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    omega
  have hsum1 : ∑ e : Fin G → Bool, (∏ g : Fin G, if e g then (1 / 6 : ℝ) else 1 - 1 / 6) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin G) (b : Bool) => if b then (1 / 6 : ℝ) else 1 - 1 / 6)]
    apply Finset.prod_eq_one; intro g _; simp
  have hLHS : uniformInputSlope C (1 / 6) =
      (∑ x : Fin n → Bool, ∑ e : Fin G → Bool,
        spinSum x * (if evalWire C x e C.outWire.1 C.outWire.2 then (1 : ℝ) else -1) *
          (5 : ℝ) ^ (G - (Finset.univ.filter (fun g : Fin G => e g)).card)) /
        ((2 : ℝ) ^ n * (6 : ℝ) ^ G) := by
    unfold uniformInputSlope circuitOutputProb
    rw [div_eq_div_iff h2n.ne' (mul_pos h2n h6G).ne']
    have hterm : ∀ x : Fin n → Bool,
        (2 * (∑ e : Fin G → Bool,
          (if evalWire C x e C.outWire.1 C.outWire.2 then (1 : ℝ) else 0) *
            (∏ g : Fin G, if e g then (1 / 6 : ℝ) else 1 - 1 / 6)) - 1) * spinSum x * (6 : ℝ) ^ G =
        ∑ e : Fin G → Bool,
          spinSum x * (if evalWire C x e C.outWire.1 C.outWire.2 then (1 : ℝ) else -1) *
            (5 : ℝ) ^ (G - (Finset.univ.filter (fun g : Fin G => e g)).card) := by
      intro x
      have h2 : 2 * (∑ e : Fin G → Bool,
            (if evalWire C x e C.outWire.1 C.outWire.2 then (1 : ℝ) else 0) *
              (∏ g : Fin G, if e g then (1 / 6 : ℝ) else 1 - 1 / 6)) - 1 =
          ∑ e : Fin G → Bool, (∏ g : Fin G, if e g then (1 / 6 : ℝ) else 1 - 1 / 6) *
            (if evalWire C x e C.outWire.1 C.outWire.2 then (1 : ℝ) else -1) := by
        calc 2 * (∑ e : Fin G → Bool,
              (if evalWire C x e C.outWire.1 C.outWire.2 then (1 : ℝ) else 0) *
                (∏ g : Fin G, if e g then (1 / 6 : ℝ) else 1 - 1 / 6)) - 1
            = 2 * (∑ e : Fin G → Bool,
                (if evalWire C x e C.outWire.1 C.outWire.2 then (1 : ℝ) else 0) *
                  (∏ g : Fin G, if e g then (1 / 6 : ℝ) else 1 - 1 / 6)) -
              ∑ e : Fin G → Bool, (∏ g : Fin G, if e g then (1 / 6 : ℝ) else 1 - 1 / 6) := by
              rw [hsum1]
          _ = ∑ e : Fin G → Bool, (∏ g : Fin G, if e g then (1 / 6 : ℝ) else 1 - 1 / 6) *
                (if evalWire C x e C.outWire.1 C.outWire.2 then (1 : ℝ) else -1) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro e _
              cases evalWire C x e C.outWire.1 C.outWire.2 <;> simp <;> ring
      rw [h2, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro e _
      rw [hprod_eq e]
      field_simp [h6G.ne']
    rw [← mul_assoc, mul_right_comm _ ((2 : ℝ) ^ n) ((6 : ℝ) ^ G), Finset.sum_mul]
    simp_rw [hterm]
  rw [hLHS, div_le_one (mul_pos h2n h6G)]

/-! ## Proposition 3: Explicit 10-Bit 8-Word Pairwise-Marginal Obstruction at `δ = 1/6` -/

/-- The four Hamming-weight-6 words `w^{(1)}, ..., w^{(4)} ∈ {0,1}^{10}` of Proposition 3. -/
def obsWord (k : Fin 4) : Fin 10 → Bool :=
  match k with
  | 0 => fun i => match i.1 with
    | 0 => true | 1 => true | 2 => false
    | 3 => true | 4 => true | 5 => false
    | 6 => true | 7 => true | 8 => false
    | _ => false
  | 1 => fun i => match i.1 with
    | 0 => true | 1 => true | 2 => true
    | 3 => true | 4 => false | 5 => false
    | 6 => true | 7 => false | 8 => false
    | _ => true
  | 2 => fun i => match i.1 with
    | 0 => true | 1 => false | 2 => false
    | 3 => true | 4 => true | 5 => true
    | 6 => true | 7 => false | 8 => false
    | _ => true
  | 3 => fun i => match i.1 with
    | 0 => true | 1 => false | 2 => false
    | 3 => true | 4 => false | 5 => false
    | 6 => true | 7 => true | 8 => true
    | _ => true

/-- Whether `x ∈ {0,1}^{10}` is one of the 8 modified words `±w^{(1)}, ..., ±w^{(4)}`. -/
def isModifiedWord (x : Fin 10 → Bool) : Bool :=
  decide (∃ k : Fin 4, x = obsWord k ∨ x = (fun i => !obsWord k i))

/-- Three disjoint noiseless `MAJ_3` gates `U^{(0)} = (M_1, M_2, M_3)` on blocks `(0,1,2)`,
`(3,4,5)`, `(6,7,8)` of `x ∈ {0,1}^{10}`. -/
def baseMaj3Triple (a : Fin 3) (x : Fin 10 → Bool) : Bool :=
  match a with
  | 0 => maj3Fn (fun j => x ⟨j.1, by omega⟩)
  | 1 => maj3Fn (fun j => x ⟨j.1 + 3, by omega⟩)
  | 2 => maj3Fn (fun j => x ⟨j.1 + 6, by omega⟩)

/-- The perturbed triple `U(x) = -U^{(0)}(x)` on the 8 modified words and `U^{(0)}(x)` elsewhere. -/
def perturbedTriple (a : Fin 3) (x : Fin 10 → Bool) : Bool :=
  xor (baseMaj3Triple a x) (isModifiedWord x)

/-- Hamming weight of `x ∈ {0,1}^{10}`. -/
def hammingWt10 (x : Fin 10 → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin 10 => x i)).card

/-- **Proposition 3 (`prop:pairwise-obstruction`, Pairwise-Marginal Obstruction at `δ = 1/6`).**
1. For every pair `0 ≤ a < b < 3`, every Hamming weight `w ∈ {0, ..., 10}`, and every pair of
   output bits `(y_a, y_b) ∈ {0,1}^2`, the number of `x ∈ {0,1}^{10}` of weight `w` with
   `(U_a(x), U_b(x)) = (y_a, y_b)` equals the corresponding count for `(U^{(0)}_a, U^{(0)}_b)`
   (hence all pairwise laws coincide identically for every i.i.d. bias `t ∈ [-1, 1]`).
2. Passing `(U_0, U_1, U_2)` through independent `BSC(1/6)` flips into a `1/6`-noisy `MAJ_3` gate
   yields exact uniform-input slope `325 / 324 > 1`. -/
theorem pairwise_marginal_obstruction :
    (∀ (a b : Fin 3), a ≠ b → ∀ (w : Fin 11) (ya yb : Bool),
      (Finset.univ.filter (fun x : Fin 10 → Bool =>
        hammingWt10 x = w.1 ∧ perturbedTriple a x = ya ∧ perturbedTriple b x = yb)).card =
      (Finset.univ.filter (fun x : Fin 10 → Bool =>
        hammingWt10 x = w.1 ∧ baseMaj3Triple a x = ya ∧ baseMaj3Triple b x = yb)).card) ∧
    (let ρ : ℝ := 2 / 3
     (1 / (2 : ℝ) ^ 10) * ∑ x : Fin 10 → Bool,
       ((ρ / 2) * (ρ * ((if perturbedTriple 0 x then (1 : ℝ) else -1) +
                         (if perturbedTriple 1 x then 1 else -1) +
                         (if perturbedTriple 2 x then 1 else -1)) -
                   ρ ^ 3 * ((if perturbedTriple 0 x then (1 : ℝ) else -1) *
                            (if perturbedTriple 1 x then 1 else -1) *
                            (if perturbedTriple 2 x then 1 else -1)))) * spinSum x =
       325 / 324) := by
  -- Both claims are exact finite identities! For speed and cleanliness, prove them directly from
  -- the 8 modified words (never enumerating all 1024 words in the kernel!).
  let W8 : Finset (Fin 10 → Bool) :=
    Finset.univ.image obsWord ∪ Finset.univ.image (fun k i => !obsWord k i)
  have hmem_W8 : ∀ x : Fin 10 → Bool, isModifiedWord x = true ↔ x ∈ W8 := by
    intro x
    unfold isModifiedWord
    rw [decide_eq_true_eq]
    dsimp [W8]
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨k, rfl | rfl⟩
      · exact Or.inl ⟨k, Finset.mem_univ _, rfl⟩
      · exact Or.inr ⟨k, Finset.mem_univ _, rfl⟩
    · rintro (⟨k, _, rfl⟩ | ⟨k, _, rfl⟩)
      · exact ⟨k, Or.inl rfl⟩
      · exact ⟨k, Or.inr rfl⟩
  have hwt_pos : ∀ k : Fin 4, hammingWt10 (obsWord k) = 6 := by
    intro k; fin_cases k <;> decide
  have hwt_neg : ∀ k : Fin 4, hammingWt10 (fun i => !obsWord k i) = 4 := by
    intro k; fin_cases k <;> decide
  have hdisj : Disjoint (Finset.univ.image obsWord) (Finset.univ.image (fun k i => !obsWord k i)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    obtain ⟨k1, _, rfl⟩ := hx1
    obtain ⟨k2, _, h2⟩ := hx2
    have h6 := hwt_pos k1
    have h4 := hwt_neg k2
    rw [← h2] at h6; omega
  have hinj1 : Function.Injective obsWord := by
    intro k1 k2 h; fin_cases k1 <;> fin_cases k2 <;> try rfl
    all_goals (exfalso; have := congrFun h 2; simp [obsWord] at this; try (have := congrFun h 5; simp [obsWord] at this); try (have := congrFun h 8; simp [obsWord] at this))
  have hinj2 : Function.Injective (fun (k : Fin 4) (i : Fin 10) => !obsWord k i) := by
    intro k1 k2 h; apply hinj1; ext i; have := congrFun h i; simpa using this
  constructor
  · -- Part 1: On `W8ᶜ`, `perturbedTriple = baseMaj3Triple`. On `W8`, the 4 words of weight 6 (and
    -- 4 words of weight 4) project bijectively onto `Bool × Bool` under both `baseMaj3Triple` and `perturbedTriple`!
    intro a b hab w ya yb
    have hsplit : ∀ (P : (Fin 10 → Bool) → Prop) [DecidablePred P],
        (Finset.univ.filter P).card =
        (W8.filter P).card + ((Finset.univ \ W8).filter P).card := by
      intro P _
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_sdiff_self_right)]
      congr 1; ext x; simp; tauto
    rw [hsplit, hsplit]
    have hout : ((Finset.univ \ W8).filter (fun x => hammingWt10 x = w.1 ∧ perturbedTriple a x = ya ∧ perturbedTriple b x = yb)) =
        ((Finset.univ \ W8).filter (fun x => hammingWt10 x = w.1 ∧ baseMaj3Triple a x = ya ∧ baseMaj3Triple b x = yb)) := by
      apply Finset.filter_congr; intro x hx
      rw [Finset.mem_sdiff] at hx
      have hnot : isModifiedWord x = false := by
        cases h : isModifiedWord x
        · rfl
        · exact absurd ((hmem_W8 x).mp h) hx.2
      simp [perturbedTriple, hnot]
    rw [hout]; congr 1
    -- Now just compare on the 8-element set `W8`!
    have hW8_eq : ∀ (f : (Fin 10 → Bool) → Bool × Bool),
        (W8.filter (fun x => hammingWt10 x = w.1 ∧ (f x).1 = ya ∧ (f x).2 = yb)).card =
        (Finset.univ.filter (fun k : Fin 4 => hammingWt10 (obsWord k) = w.1 ∧ (f (obsWord k)).1 = ya ∧ (f (obsWord k)).2 = yb)).card +
        (Finset.univ.filter (fun k : Fin 4 => hammingWt10 (fun i => !obsWord k i) = w.1 ∧ (f (fun i => !obsWord k i)).1 = ya ∧ (f (fun i => !obsWord k i)).2 = yb)).card := by
      intro f
      dsimp [W8]
      rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      congr 1
      · rw [Finset.filter_image, Finset.card_image_of_injective _ hinj1]
      · rw [Finset.filter_image, Finset.card_image_of_injective _ hinj2]
    have hL := hW8_eq (fun x => (perturbedTriple a x, perturbedTriple b x))
    have hR := hW8_eq (fun x => (baseMaj3Triple a x, baseMaj3Triple b x))
    dsimp only at hL hR
    rw [hL, hR]
    -- On `Fin 4`, `isModifiedWord (obsWord k) = true` and `isModifiedWord (!obsWord k) = true`, so both sides are finite `decide` checks on `Fin 3 × Fin 3 × Fin 11 × Bool × Bool`!
    have hm1 : ∀ k : Fin 4, isModifiedWord (obsWord k) = true := fun k => by
      unfold isModifiedWord; rw [decide_eq_true_eq]; exact ⟨k, Or.inl rfl⟩
    have hm2 : ∀ k : Fin 4, isModifiedWord (fun i => !obsWord k i) = true := fun k => by
      unfold isModifiedWord; rw [decide_eq_true_eq]; exact ⟨k, Or.inr rfl⟩
    simp only [perturbedTriple, hm1, hm2, Bool.xor_true]
    have hcheck1 : ∀ (a b : Fin 3), a ≠ b → ∀ (ya yb : Bool),
        (Finset.univ.filter (fun k : Fin 4 => (!baseMaj3Triple a (obsWord k)) = ya ∧ (!baseMaj3Triple b (obsWord k)) = yb)).card =
        (Finset.univ.filter (fun k : Fin 4 => baseMaj3Triple a (obsWord k) = ya ∧ baseMaj3Triple b (obsWord k) = yb)).card := by
      decide
    have hcheck2 : ∀ (a b : Fin 3), a ≠ b → ∀ (ya yb : Bool),
        (Finset.univ.filter (fun k : Fin 4 => (!baseMaj3Triple a (fun i => !obsWord k i)) = ya ∧ (!baseMaj3Triple b (fun i => !obsWord k i)) = yb)).card =
        (Finset.univ.filter (fun k : Fin 4 => baseMaj3Triple a (fun i => !obsWord k i) = ya ∧ baseMaj3Triple b (fun i => !obsWord k i) = yb)).card := by
      decide
    simp only [hwt_pos, hwt_neg]
    by_cases hw6 : 6 = w.1 <;> by_cases hw4 : 4 = w.1
    · omega
    · simp only [hw6, hw4, true_and, false_and, Finset.filter_false, Finset.card_empty, add_zero]
      exact hcheck1 a b hab ya yb
    · simp only [hw6, hw4, true_and, false_and, Finset.filter_false, Finset.card_empty, zero_add]
      exact hcheck2 a b hab ya yb
    · simp only [hw6, hw4, false_and, Finset.filter_false, Finset.card_empty, add_zero]
  · -- Part 2: Exact slope `325 / 324`.
    -- Decompose `perturbedTriple = baseMaj3Triple` + correction on `W8`!
    dsimp only
    let g : (Fin 3 → Bool) → ℝ := fun u =>
      ((2 / 3 : ℝ) / 2) * ((2 / 3) * ((if u 0 then (1 : ℝ) else -1) + (if u 1 then 1 else -1) + (if u 2 then 1 else -1)) -
        (2 / 3) ^ 3 * ((if u 0 then (1 : ℝ) else -1) * (if u 1 then 1 else -1) * (if u 2 then 1 else -1)))
    have hsplit_sum :
        (∑ x : Fin 10 → Bool, g (fun a => perturbedTriple a x) * spinSum x) =
        (∑ x : Fin 10 → Bool, g (fun a => baseMaj3Triple a x) * spinSum x) +
        (∑ x ∈ W8, (g (fun a => perturbedTriple a x) - g (fun a => baseMaj3Triple a x)) * spinSum x) := by
      have h1 : ∀ x : Fin 10 → Bool,
          g (fun a => perturbedTriple a x) * spinSum x =
          g (fun a => baseMaj3Triple a x) * spinSum x +
          if x ∈ W8 then (g (fun a => perturbedTriple a x) - g (fun a => baseMaj3Triple a x)) * spinSum x else 0 := by
        intro x; by_cases hx : x ∈ W8
        · simp [hx]; ring
        · have hnot : isModifiedWord x = false := by
            cases h : isModifiedWord x
            · rfl
            · exact absurd ((hmem_W8 x).mp h) hx
          simp [hx, perturbedTriple, hnot]
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    -- Compute the `W8` correction directly on the 8 words (`= 32 / 81 * 8`? Let's compute!).
    have hW8_corr : ∑ x ∈ W8, (g (fun a => perturbedTriple a x) - g (fun a => baseMaj3Triple a x)) * spinSum x =
        32 / 81 * (2 : ℝ) ^ 10 / 128 := by
      dsimp [W8]
      rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => hinj1 h),
          Finset.sum_image (fun _ _ _ _ h => hinj2 h)]
      have hm1 : ∀ k : Fin 4, isModifiedWord (obsWord k) = true := fun k => by
        unfold isModifiedWord; rw [decide_eq_true_eq]; exact ⟨k, Or.inl rfl⟩
      have hm2 : ∀ k : Fin 4, isModifiedWord (fun i => !obsWord k i) = true := fun k => by
        unfold isModifiedWord; rw [decide_eq_true_eq]; exact ⟨k, Or.inr rfl⟩
      simp only [perturbedTriple, hm1, hm2, Bool.xor_true]
      simp only [Fin.sum_univ_four, g, baseMaj3Triple, obsWord, maj3Fn, spinSum,
        Fin.sum_univ_succ, Fin.sum_univ_zero]
      norm_num
    -- Compute the base `MAJ_3` sum `∑ x, g (baseMaj3Triple x) * spinSum x = 2^10`!
    -- Since `baseMaj3Triple` depends on 3 disjoint blocks of 3 bits (ignoring `x 9`), the linear terms
    -- sum to `3 * (2/3)^2 / 2 * (3/2) * 2^10 = 1 * 2^10`, and the cubic term `M_1 M_2 M_3 * S(x)` has sum `0`!
    have hbase : (1 / (2 : ℝ) ^ 10) * ∑ x : Fin 10 → Bool, g (fun a => baseMaj3Triple a x) * spinSum x = 1 := by
      -- Factor `Fin 10 → Bool ≃ (Fin 3 → Bool) × (Fin 3 → Bool) × (Fin 3 → Bool) × Bool`!
      let e10 : (Fin 10 → Bool) ≃ (Fin 3 → Bool) × (Fin 3 → Bool) × (Fin 3 → Bool) × Bool :=
        { toFun := fun x => (fun j => x ⟨j.1, by omega⟩, fun j => x ⟨j.1 + 3, by omega⟩,
                             fun j => x ⟨j.1 + 6, by omega⟩, x 9)
          invFun := fun t i =>
            if h0 : i.1 < 3 then t.1 ⟨i.1, h0⟩
            else if h1 : i.1 < 6 then t.2.1 ⟨i.1 - 3, by omega⟩
            else if h2 : i.1 < 9 then t.2.2.1 ⟨i.1 - 6, by omega⟩
            else t.2.2.2
          left_inv := fun x => by
            ext i; fin_cases i <;> rfl
          right_inv := fun ⟨a, b, c, d⟩ => by
            ext i <;> try (fin_cases i <;> rfl)
            rfl }
      rw [← Equiv.sum_comp e10.symm]
      simp only [Fintype.sum_prod_type]
      have hM : ∀ (u : Fin 3 → Bool),
          ∑ v : Fin 3 → Bool, (if maj3Fn v then (1 : ℝ) else -1) = 0 := by
        intro _; rw [sum_fin3_bool]; simp [maj3Fn]
      have hMS : ∑ v : Fin 3 → Bool, (if maj3Fn v then (1 : ℝ) else -1) * spinSum v = 12 := by
        rw [sum_fin3_bool]; simp [maj3Fn, spinSum, Fin.sum_univ_three]; norm_num
      have hS0 : ∑ v : Fin 3 → Bool, spinSum v = 0 := by
        rw [sum_fin3_bool]; simp [spinSum, Fin.sum_univ_three]; norm_num
      have hcard3 : (∑ _ : Fin 3 → Bool, (1 : ℝ)) = 8 := by norm_num
      -- Compute directly by expanding `g` and `spinSum` on `(a, b, c, d)`!
      have hspin : ∀ (a b c : Fin 3 → Bool) (d : Bool),
          spinSum (e10.symm (a, b, c, d)) = spinSum a + spinSum b + spinSum c + (if d then 1 else -1) := by
        intro a b c d
        simp only [spinSum, e10, Equiv.coe_fn_symm_mk, Fin.sum_univ_succ, Fin.sum_univ_zero]
        dsimp; ring
      have hbase_arg : ∀ (a b c : Fin 3 → Bool) (d : Bool),
          (fun k => baseMaj3Triple k (e10.symm (a, b, c, d))) =
            fun k => match k with | 0 => maj3Fn a | 1 => maj3Fn b | 2 => maj3Fn c := by
        intro a b c d; ext k
        fin_cases k
        · change maj3Fn _ = maj3Fn a; congr 1
        · change maj3Fn _ = maj3Fn b; congr 1
        · change maj3Fn _ = maj3Fn c; congr 1
      have hd_sum : ∀ (a b c : Fin 3 → Bool),
          ∑ d : Bool, g (fun k => baseMaj3Triple k (e10.symm (a, b, c, d))) *
            spinSum (e10.symm (a, b, c, d)) =
          2 * g (fun k => match k with | 0 => maj3Fn a | 1 => maj3Fn b | 2 => maj3Fn c) *
            (spinSum a + spinSum b + spinSum c) := by
        intro a b c
        simp_rw [hbase_arg, hspin]
        rw [Fintype.sum_bool]
        simp; ring
      simp_rw [hd_sum]
      -- Now each of the 3 blocks `(a, b, c)` factors cleanly by `hM`, `hMS`, `hS0`, `hcard3`!
      have hM0 : ∑ v : Fin 3 → Bool, (if maj3Fn v then (1 : ℝ) else -1) = 0 := hM (fun _ => false)
      have htot : ∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Fin 3 → Bool,
          2 * g (fun k => match k with | 0 => maj3Fn a | 1 => maj3Fn b | 2 => maj3Fn c) *
            (spinSum a + spinSum b + spinSum c) = 1024 := by
        -- Expand `g` and split into 4 terms (3 linear + 1 cubic).
        have hexp : ∀ a b c : Fin 3 → Bool,
            2 * g (fun k => match k with | 0 => maj3Fn a | 1 => maj3Fn b | 2 => maj3Fn c) *
              (spinSum a + spinSum b + spinSum c) =
            (4 / 9 : ℝ) * (if maj3Fn a then 1 else -1) * (spinSum a + spinSum b + spinSum c) +
            (4 / 9 : ℝ) * (if maj3Fn b then 1 else -1) * (spinSum a + spinSum b + spinSum c) +
            (4 / 9 : ℝ) * (if maj3Fn c then 1 else -1) * (spinSum a + spinSum b + spinSum c) -
            (16 / 81 : ℝ) * ((if maj3Fn a then 1 else -1) * (if maj3Fn b then 1 else -1) *
              (if maj3Fn c then 1 else -1)) * (spinSum a + spinSum b + spinSum c) := by
          intro a b c; dsimp [g]; ring
        simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        -- Term 1: `a`
        have t1 : ∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Fin 3 → Bool,
            (4 / 9 : ℝ) * (if maj3Fn a then 1 else -1) * (spinSum a + spinSum b + spinSum c) =
            (4 / 9 : ℝ) * 12 * 8 * 8 := by
          have h1 : ∀ a b : Fin 3 → Bool, ∑ c : Fin 3 → Bool,
              (4 / 9 : ℝ) * (if maj3Fn a then 1 else -1) * (spinSum a + spinSum b + spinSum c) =
              (4 / 9 : ℝ) * (if maj3Fn a then 1 else -1) * (8 * (spinSum a + spinSum b)) := by
            intro a b
            have : ∀ c : Fin 3 → Bool,
                (4 / 9 : ℝ) * (if maj3Fn a then 1 else -1) * (spinSum a + spinSum b + spinSum c) =
                (4 / 9 : ℝ) * (if maj3Fn a then 1 else -1) * (spinSum a + spinSum b) * 1 +
                (4 / 9 : ℝ) * (if maj3Fn a then 1 else -1) * spinSum c := fun c => by ring
            simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hcard3, hS0]; ring
          simp_rw [h1]
          have h2 : ∀ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool,
              (4 / 9 : ℝ) * (if maj3Fn a then 1 else -1) * (8 * (spinSum a + spinSum b)) =
              ((4 / 9 : ℝ) * 8 * 8) * ((if maj3Fn a then 1 else -1) * spinSum a) := by
            intro a
            have : ∀ b : Fin 3 → Bool,
                (4 / 9 : ℝ) * (if maj3Fn a then 1 else -1) * (8 * (spinSum a + spinSum b)) =
                (4 / 9 : ℝ) * (if maj3Fn a then 1 else -1) * (8 * spinSum a) * 1 +
                (4 / 9 : ℝ) * (if maj3Fn a then 1 else -1) * 8 * spinSum b := fun b => by ring
            simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hcard3, hS0]; ring
          simp_rw [h2, ← Finset.mul_sum, hMS]; ring
        -- Term 2: `b`
        have t2 : ∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Fin 3 → Bool,
            (4 / 9 : ℝ) * (if maj3Fn b then 1 else -1) * (spinSum a + spinSum b + spinSum c) =
            (4 / 9 : ℝ) * 12 * 8 * 8 := by
          rw [Finset.sum_comm]
          have h1 : ∀ b a : Fin 3 → Bool, ∑ c : Fin 3 → Bool,
              (4 / 9 : ℝ) * (if maj3Fn b then 1 else -1) * (spinSum a + spinSum b + spinSum c) =
              (4 / 9 : ℝ) * (if maj3Fn b then 1 else -1) * (8 * (spinSum a + spinSum b)) := by
            intro b a
            have : ∀ c : Fin 3 → Bool,
                (4 / 9 : ℝ) * (if maj3Fn b then 1 else -1) * (spinSum a + spinSum b + spinSum c) =
                (4 / 9 : ℝ) * (if maj3Fn b then 1 else -1) * (spinSum a + spinSum b) * 1 +
                (4 / 9 : ℝ) * (if maj3Fn b then 1 else -1) * spinSum c := fun c => by ring
            simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hcard3, hS0]; ring
          simp_rw [h1]
          have h2 : ∀ b : Fin 3 → Bool, ∑ a : Fin 3 → Bool,
              (4 / 9 : ℝ) * (if maj3Fn b then 1 else -1) * (8 * (spinSum a + spinSum b)) =
              ((4 / 9 : ℝ) * 8 * 8) * ((if maj3Fn b then 1 else -1) * spinSum b) := by
            intro b
            have : ∀ a : Fin 3 → Bool,
                (4 / 9 : ℝ) * (if maj3Fn b then 1 else -1) * (8 * (spinSum a + spinSum b)) =
                (4 / 9 : ℝ) * (if maj3Fn b then 1 else -1) * (8 * spinSum b) * 1 +
                (4 / 9 : ℝ) * (if maj3Fn b then 1 else -1) * 8 * spinSum a := fun a => by ring
            simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hcard3, hS0]; ring
          simp_rw [h2, ← Finset.mul_sum, hMS]; ring
        -- Term 3: `c`
        have t3 : ∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Fin 3 → Bool,
            (4 / 9 : ℝ) * (if maj3Fn c then 1 else -1) * (spinSum a + spinSum b + spinSum c) =
            (4 / 9 : ℝ) * 12 * 8 * 8 := by
          have h1 : ∀ a b : Fin 3 → Bool, ∑ c : Fin 3 → Bool,
              (4 / 9 : ℝ) * (if maj3Fn c then 1 else -1) * (spinSum a + spinSum b + spinSum c) =
              (4 / 9 : ℝ) * 12 := by
            intro a b
            have : ∀ c : Fin 3 → Bool,
                (4 / 9 : ℝ) * (if maj3Fn c then 1 else -1) * (spinSum a + spinSum b + spinSum c) =
                (4 / 9 : ℝ) * (spinSum a + spinSum b) * (if maj3Fn c then 1 else -1) +
                (4 / 9 : ℝ) * ((if maj3Fn c then 1 else -1) * spinSum c) := fun c => by ring
            simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hM0, hMS]; ring
          simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]; norm_num
        -- Term 4: cubic term = 0 (at least one block has `∑ maj3 = 0`!)
        have t4 : ∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Fin 3 → Bool,
            (16 / 81 : ℝ) * ((if maj3Fn a then 1 else -1) * (if maj3Fn b then 1 else -1) *
              (if maj3Fn c then 1 else -1)) * (spinSum a + spinSum b + spinSum c) = 0 := by
          have h1 : ∀ a b : Fin 3 → Bool, ∑ c : Fin 3 → Bool,
              (16 / 81 : ℝ) * ((if maj3Fn a then 1 else -1) * (if maj3Fn b then 1 else -1) *
                (if maj3Fn c then 1 else -1)) * (spinSum a + spinSum b + spinSum c) =
              (16 / 81 : ℝ) * (if maj3Fn a then 1 else -1) * (if maj3Fn b then 1 else -1) * 12 := by
            intro a b
            have : ∀ c : Fin 3 → Bool,
                (16 / 81 : ℝ) * ((if maj3Fn a then 1 else -1) * (if maj3Fn b then 1 else -1) *
                  (if maj3Fn c then 1 else -1)) * (spinSum a + spinSum b + spinSum c) =
                (16 / 81 : ℝ) * (if maj3Fn a then 1 else -1) * (if maj3Fn b then 1 else -1) * (spinSum a + spinSum b) *
                  (if maj3Fn c then 1 else -1) +
                (16 / 81 : ℝ) * (if maj3Fn a then 1 else -1) * (if maj3Fn b then 1 else -1) *
                  ((if maj3Fn c then 1 else -1) * spinSum c) := fun c => by ring
            simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hM0, hMS]; ring
          simp_rw [h1]
          have h2 : ∀ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool,
              (16 / 81 : ℝ) * (if maj3Fn a then 1 else -1) * (if maj3Fn b then 1 else -1) * 12 = 0 := by
            intro a
            have : ∀ b : Fin 3 → Bool,
                (16 / 81 : ℝ) * (if maj3Fn a then 1 else -1) * (if maj3Fn b then 1 else -1) * 12 =
                ((16 / 81 : ℝ) * (if maj3Fn a then 1 else -1) * 12) * (if maj3Fn b then 1 else -1) := fun b => by ring
            simp_rw [this, ← Finset.mul_sum, hM0, mul_zero]
          simp_rw [h2]; simp
        rw [t1, t2, t3, t4]; norm_num
      rw [htot]; norm_num
    change (1 / (2 : ℝ) ^ 10) * ∑ x : Fin 10 → Bool, g (fun a => perturbedTriple a x) * spinSum x = 325 / 324
    rw [hsplit_sum, mul_add, hbase, hW8_corr]
    norm_num

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

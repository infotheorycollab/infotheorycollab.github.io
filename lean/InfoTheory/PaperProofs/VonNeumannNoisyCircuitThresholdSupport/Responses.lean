import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.ComposeLaw
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.LinearResponse
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Response Polynomials

Single noisy gates, noisy selection trees with exact spin mean `f(x) ρ^{n+1}`, and the polynomials `r` for
which replacing a spin mean `u` by `r(u)` is a legal circuit operation. A circuit with uniform-input slope
larger than one yields an odd response polynomial of slope larger than one.
-/

open scoped BigOperators Polynomial
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold
open InfoTheory.PaperProofs.NoisyCircuitLinearResponse (spinSum)
open InfoTheory.Solutions.VonNeumannNoisyCircuitThresholdSupport (uniformInputSlope biasedContrast
  hasDerivAt_biasedContrast)

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-! ## Single gates -/

/-- One gate reading three distinct primary inputs. -/
def gate3 (φ : (Fin 3 → Bool) → Bool) : BoolCircuit 3 3 1 where
  inputs := fun _ j => ⟨j.1, by omega⟩
  gateFn := fun _ => φ
  outWire := gw 0

lemma pw_gate3 (φ : (Fin 3 → Bool) → Bool) (g : Fin 1) (j : Fin 3) : pw (gate3 φ) g j = primW j := rfl

lemma wht_gate3 (φ : (Fin 3 → Bool) → Bool) : wht (gate3 φ) (gate3 φ).outWire = 1 := by
  change wht (gate3 φ) (gw 0) = 1
  rw [wht_gw]
  simp only [pw_gate3, wht_prim]; simp

lemma readOnce_gate3 (φ : (Fin 3 → Bool) → Bool) : ReadOnce (gate3 φ) := by
  intro w
  rcases wire_cases w with ⟨k, rfl⟩ | ⟨g, rfl⟩
  · have h1 : fanout (gate3 φ) (primW k) ≤ 1 := by
      unfold fanout; exact (Finset.card_le_univ _).trans (by simp)
    have h2 : (gate3 φ).outWire ≠ primW k := by
      intro h; have := congrArg Fin.val h
      simp only [gate3, gw, primW] at this; omega
    rw [if_neg h2]; omega
  · have h1 : fanout (gate3 φ) (gw g) = 0 := by
      unfold fanout
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      rintro h - ⟨j, hj⟩
      rw [pw_gate3] at hj
      have := congrArg Fin.val hj; simp only [gw, primW] at this; omega
    rw [h1]; split_ifs <;> omega

lemma prob_gate3 (φ : (Fin 3 → Bool) → Bool) (δ : ℝ) (b : Fin 3 → Bool) :
    2 * circuitOutputProb (gate3 φ) δ b - 1 = (1 - 2 * δ) * sgn (φ b) := by
  rw [circuitOutputProb_eq]
  have h : ∀ e : Fin 1 → Bool, evalWire (gate3 φ) b e (gate3 φ).outWire.1 (gate3 φ).outWire.2 = xor (φ b) (e 0) := by
    intro e
    have h1 := wv_gate (gate3 φ) b e 0
    have h2 : (fun j => wv (gate3 φ) b e (pw (gate3 φ) 0 j)) = b := by
      funext j; rw [pw_gate3]; exact wv_prim _ _ _ _
    rw [h2] at h1; exact h1
  simp only [h]
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  simp only [pwt, nwt, Finset.univ_unique, Finset.prod_singleton, Equiv.funUnique_symm_apply, uniqueElim_const]
  cases φ b <;> simp <;> ring

lemma sum_bits3 (f : (Fin 3 → Bool) → ℝ) :
    ∑ b, f b = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f ![a, b, c] := by
  let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun x => (x 0, x 1, x 2)
      invFun := fun t => ![t.1, t.2.1, t.2.2]
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  rw [Fintype.sum_prod_type]
  rfl

/-- A noisy gate applied to independent replicas. -/
lemma ach_gate {T : Prop} {δ : ℝ} {n D : ℕ} (hn : 0 < n) (φ : (Fin 3 → Bool) → Bool)
    {u : Fin 3 → (Fin n → Bool) → ℝ} (hu : ∀ k, Ach T δ n D (u k)) :
    Ach T δ n (D + 1) (fun x => ∑ b, (∏ k, bpr (u k x) (b k)) * ((1 - 2 * δ) * sgn (φ b))) := by
  have h := ach_comp hn (gate3 φ) (fun _ => readOnce_gate3 φ) hu
  rw [wht_gate3] at h
  exact h.congr fun x => Finset.sum_congr rfl fun b _ => by rw [prob_gate3]

lemma ach_const (T : Prop) (δ : ℝ) {n : ℕ} (hn : 0 < n) (c : Bool) :
    Ach T δ n 1 (fun _ => (1 - 2 * δ) * sgn c) := by
  have h := ach_gate (T := T) (δ := δ) hn (fun _ => c) (u := fun _ x => sgn (x ⟨0, hn⟩))
    (fun _ => ach_prim T δ ⟨0, hn⟩)
  refine h.congr fun x => ?_
  rw [← Finset.sum_mul, ← Fintype.prod_sum (fun _ b => bpr (sgn (x ⟨0, hn⟩)) b)]
  rw [Finset.prod_eq_one, one_mul]
  intro k _; rw [Fintype.sum_bool]; exact bpr_sum _

/-- Noisy selection of one of two signals by a primary input. -/
lemma ach_mux {T : Prop} {δ : ℝ} {n D : ℕ} (i : Fin n) {v w : (Fin n → Bool) → ℝ}
    (hv : Ach T δ n D v) (hw : Ach T δ n D w) :
    Ach T δ n (D + 1) (fun x => (1 - 2 * δ) * if x i then v x else w x) := by
  have h := ach_gate (T := T) (δ := δ) (D := D) i.pos (fun b => if b 0 then b 1 else b 2)
    (u := ![fun x => sgn (x i), v, w]) (fun k => by
      fin_cases k
      · exact (ach_prim T δ i).mono (Nat.zero_le _)
      · exact hv
      · exact hw)
  refine h.congr fun x => ?_
  rw [sum_bits3]
  simp only [Fintype.sum_bool, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  unfold bpr
  cases x i <;> simp [sgn] <;> ring

/-- **Noisy selection tree.** Every Boolean function of the first `j` inputs is realized with exact spin
mean `f(x) ρ^{j+1}` in depth `j + 1`. -/
theorem ach_table (T : Prop) (δ : ℝ) {n : ℕ} (hn : 0 < n) : ∀ j ≤ n, ∀ f : (Fin n → Bool) → Bool,
    (∀ x y, (∀ i, i.1 < j → x i = y i) → f x = f y) →
      Ach T δ n (j + 1) (fun x => sgn (f x) * (1 - 2 * δ) ^ (j + 1)) := by
  intro j
  induction j with
  | zero =>
    intro _ f hf
    refine (ach_const T δ hn (f fun _ => false)).congr fun x => ?_
    rw [hf x (fun _ => false) (fun i hi => absurd hi (Nat.not_lt_zero _))]; ring
  | succ j ih =>
    intro hj f hf
    let i : Fin n := ⟨j, by omega⟩
    have key : ∀ c : Bool, Ach T δ n (j + 1) (fun x => sgn (f (Function.update x i c)) * (1 - 2 * δ) ^ (j + 1)) := by
      intro c
      refine ih (by omega) (fun x => f (Function.update x i c)) fun x y hxy => hf _ _ fun k hk => ?_
      by_cases hki : k = i
      · subst hki; simp
      · rw [Function.update_of_ne hki, Function.update_of_ne hki]
        apply hxy
        have : k.1 ≠ j := fun h => hki (Fin.ext h)
        omega
    refine (ach_mux i (key true) (key false)).congr fun x => ?_
    have hx : Function.update x i (x i) = x := Function.update_eq_self i x
    cases hc : x i <;> rw [hc] at hx <;> simp only [hx, if_true, Bool.false_eq_true, if_false] <;> ring

/-! ## Response polynomials -/

/-- `r` is a legal response: spin mean `u` can be replaced by `r(u)` at additional depth `D`. -/
def Resp (T : Prop) (δ : ℝ) (D : ℕ) (r : ℝ[X]) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (D' : ℕ) (u : (Fin n → Bool) → ℝ), Ach T δ n D' u → Ach T δ n (D' + D) (fun x => r.eval (u x))

lemma Resp.mono {T : Prop} {δ : ℝ} {D D' : ℕ} {r : ℝ[X]} (h : Resp T δ D r) (hD : D ≤ D') : Resp T δ D' r :=
  fun n hn E u hu => (h n hn E u hu).mono (by omega)

lemma resp_X (T : Prop) (δ : ℝ) : Resp T δ 0 Polynomial.X := fun _ _ _ _ hu => hu.congr fun x => by simp

/-- Response of the circuit `C` fed with replicas of responses `r k`. -/
noncomputable def rpoly {m G : ℕ} (C : BoolCircuit m 3 G) (δ : ℝ) (r : Fin m → ℝ[X]) : ℝ[X] :=
  ∑ b : Fin m → Bool, (∏ k, (Polynomial.C (1 / 2) * (1 + Polynomial.C (sgn (b k)) * r k))) *
    Polynomial.C (2 * circuitOutputProb C δ b - 1)

lemma eval_rpoly {m G : ℕ} (C : BoolCircuit m 3 G) (δ : ℝ) (r : Fin m → ℝ[X]) (t : ℝ) :
    (rpoly C δ r).eval t = ∑ b, (∏ k, bpr ((r k).eval t) (b k)) * (2 * circuitOutputProb C δ b - 1) := by
  unfold rpoly bpr
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl; intro b _
  rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_C]
  congr 1
  apply Finset.prod_congr rfl; intro k _
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_one]; ring

lemma resp_rpoly {T : Prop} {m G D : ℕ} {δ : ℝ} (C : BoolCircuit m 3 G) (hC : T → ReadOnce C)
    {r : Fin m → ℝ[X]} (hr : ∀ k, Resp T δ D (r k)) : Resp T δ (D + wht C C.outWire) (rpoly C δ r) := by
  intro n hn D' u hu
  have h := ach_comp hn C hC (fun k => hr k n hn D' u hu)
  exact (h.mono (by omega)).congr fun x => (eval_rpoly C δ r (u x)).symm

/-- The dual polynomial `t ↦ -r(-t)`. -/
noncomputable def pdual (r : ℝ[X]) : ℝ[X] := -r.comp (-Polynomial.X)

lemma eval_pdual (r : ℝ[X]) (t : ℝ) : (pdual r).eval t = -r.eval (-t) := by
  unfold pdual; simp

lemma pdual_X : pdual Polynomial.X = Polynomial.X := by unfold pdual; simp

lemma pdual_pdual (r : ℝ[X]) : pdual (pdual r) = r := by
  apply Polynomial.funext; intro t; rw [eval_pdual, eval_pdual]; simp

lemma eval_derivative_pdual (r : ℝ[X]) : (pdual r).derivative.eval 0 = r.derivative.eval 0 := by
  unfold pdual
  simp [Polynomial.derivative_comp]

lemma pdual_rpoly {m G : ℕ} (C : BoolCircuit m 3 G) (δ : ℝ) (r : Fin m → ℝ[X]) :
    pdual (rpoly C δ r) = rpoly (dualCircuit C) δ (fun k => pdual (r k)) := by
  apply Polynomial.funext; intro t
  rw [eval_pdual, eval_rpoly, eval_rpoly, ← Finset.sum_neg_distrib]
  let e : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun x i => !x i
      invFun := fun x i => !x i
      left_inv := fun x => by funext i; simp
      right_inv := fun x => by funext i; simp }
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl; intro b _
  change -((∏ k, bpr ((r k).eval (-t)) (!b k)) * (2 * circuitOutputProb C δ (fun i => !b i) - 1)) = _
  have h1 := circuitOutputProb_dualCircuit C δ (fun i => !b i)
  simp only [Bool.not_not] at h1
  have h2 : ∀ k, bpr ((pdual (r k)).eval t) (b k) = bpr ((r k).eval (-t)) (!b k) := by
    intro k; rw [eval_pdual]; unfold bpr; cases b k <;> simp
  simp only [h2]
  have h3 : circuitOutputProb (dualCircuit C) δ b = 1 - circuitOutputProb C δ (fun i => !b i) := by
    simpa using h1
  rw [h3]; ring

lemma wht_dualCircuit {m G : ℕ} (C : BoolCircuit m 3 G) (w : Fin (m + G)) : wht (dualCircuit C) w = wht C w := by
  obtain ⟨m', hm⟩ : ∃ m', w.1 = m' := ⟨_, rfl⟩
  induction m' using Nat.strong_induction_on generalizing w with
  | ind m' ih =>
    rcases wire_cases w with ⟨k, rfl⟩ | ⟨g, rfl⟩
    · rw [wht_prim, wht_prim]
    · rw [wht_gw, wht_gw]
      congr 1
      apply Finset.sup_congr rfl; intro j _
      refine ih _ ?_ (pw C g j) rfl
      have := (C.inputs g j).2; simp only [gw] at hm; simp only [pw]; omega

/-- A response together with its dual. -/
def Resp2 (δ : ℝ) (D : ℕ) (r : ℝ[X]) : Prop := Resp False δ D r ∧ Resp False δ D (pdual r)

lemma resp2_rpoly {m G D : ℕ} {δ : ℝ} (C : BoolCircuit m 3 G) {r : Fin m → ℝ[X]}
    (hr : ∀ k, Resp2 δ D (r k)) : Resp2 δ (D + wht C C.outWire) (rpoly C δ r) := by
  refine ⟨resp_rpoly C (fun h => h.elim) fun k => (hr k).1, ?_⟩
  rw [pdual_rpoly]
  have h := resp_rpoly (T := False) (δ := δ) (dualCircuit C) (fun h => h.elim) fun k => (hr k).2
  have e : wht (dualCircuit C) (dualCircuit C).outWire = wht C C.outWire := wht_dualCircuit C C.outWire
  rwa [e] at h

lemma biasedContrast_eq {m G : ℕ} (C : BoolCircuit m 3 G) (δ t : ℝ) :
    biasedContrast C δ t = ∑ b, (∏ k, bpr t (b k)) * (2 * circuitOutputProb C δ b - 1) := by
  unfold biasedContrast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro b _
  have h : ∏ k, bpr t (b k) = (∏ k, (1 + t * (if b k then (1 : ℝ) else -1))) / 2 ^ m := by
    unfold bpr sgn
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    apply Finset.prod_congr rfl; intro k _; ring
  rw [h]; ring

/-- Random dualization of the inputs, averaged: the response of `C` at the odd part of `r`. -/
lemma sum_rpoly_dual {m G : ℕ} (C : BoolCircuit m 3 G) (δ : ℝ) (r : ℝ[X]) (t : ℝ) :
    ∑ σ : Fin m → Bool, (rpoly C δ (fun k => if σ k then r else pdual r)).eval t =
      2 ^ m * biasedContrast C δ ((r.eval t - r.eval (-t)) / 2) := by
  simp only [eval_rpoly]
  rw [Finset.sum_comm, biasedContrast_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [← Finset.sum_mul, ← mul_assoc]
  congr 1
  refine (Fintype.prod_sum (fun (k : Fin m) (c : Bool) =>
    bpr ((if c = true then r else pdual r).eval t) (b k))).symm.trans ?_
  have h : (2 : ℝ) ^ m = ∏ _k : Fin m, 2 := by simp
  rw [h, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro k _
  rw [Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [eval_pdual]; unfold bpr; ring

/-- A circuit of slope `Γ` multiplies the slope of some dualized response by at least `Γ`. -/
lemma exists_dual_slope {m G : ℕ} (C : BoolCircuit m 3 G) (δ : ℝ) (r : ℝ[X]) :
    ∃ σ : Fin m → Bool, uniformInputSlope C δ * r.derivative.eval 0 ≤
      (rpoly C δ (fun k => if σ k then r else pdual r)).derivative.eval 0 := by
  by_contra hcon
  push Not at hcon
  have h1 : HasDerivAt (fun t => ∑ σ : Fin m → Bool, (rpoly C δ (fun k => if σ k then r else pdual r)).eval t)
      (∑ σ : Fin m → Bool, (rpoly C δ (fun k => if σ k then r else pdual r)).derivative.eval 0) 0 :=
    HasDerivAt.fun_sum fun σ _ => Polynomial.hasDerivAt _ _
  have hr := Polynomial.hasDerivAt r 0
  have hrn : HasDerivAt (fun t : ℝ => r.eval (-t)) (-(r.derivative.eval 0)) 0 := by
    have ha : HasDerivAt (fun t : ℝ => -t) (-1) 0 := hasDerivAt_neg' 0
    have hb : HasDerivAt (fun t => r.eval t) (r.derivative.eval 0) (-(0 : ℝ)) := by simpa using hr
    have hc := HasDerivAt.comp (0 : ℝ) hb ha
    have e : (fun t : ℝ => r.eval (-t)) = (fun t => r.eval t) ∘ fun t : ℝ => -t := rfl
    rw [e, show -(r.derivative.eval 0) = r.derivative.eval 0 * -1 by ring]
    exact hc
  have hh : HasDerivAt (fun t : ℝ => (r.eval t - r.eval (-t)) / 2) (r.derivative.eval 0) 0 := by
    have := (hr.sub hrn).div_const 2
    convert this using 1; ring
  have hb : HasDerivAt (biasedContrast C δ) (uniformInputSlope C δ)
      ((fun t : ℝ => (r.eval t - r.eval (-t)) / 2) 0) := by simpa using hasDerivAt_biasedContrast C δ
  have h2 := (HasDerivAt.comp (0 : ℝ) hb hh).const_mul ((2 : ℝ) ^ m)
  have h3 : (fun t => ∑ σ : Fin m → Bool, (rpoly C δ (fun k => if σ k then r else pdual r)).eval t) =
      fun t => (2 : ℝ) ^ m * (biasedContrast C δ ∘ fun t : ℝ => (r.eval t - r.eval (-t)) / 2) t :=
    funext fun t => sum_rpoly_dual C δ r t
  rw [h3] at h1
  have h4 := h1.unique h2
  have h5 := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin m → Bool)))
    ⟨fun _ => true, Finset.mem_univ _⟩ fun σ _ => hcon σ
  rw [h4, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul] at h5
  push_cast at h5
  exact lt_irrefl _ h5

/-- Slopes `≥ Γ^k` are realized by fixed circuits. -/
lemma exists_resp_slope {m G : ℕ} (C : BoolCircuit m 3 G) {δ : ℝ} (hΓ : 0 ≤ uniformInputSlope C δ) (k : ℕ) :
    ∃ (D : ℕ) (r : ℝ[X]), Resp2 δ D r ∧ uniformInputSlope C δ ^ k ≤ r.derivative.eval 0 := by
  induction k with
  | zero => exact ⟨0, Polynomial.X, ⟨resp_X _ _, by rw [pdual_X]; exact resp_X _ _⟩, by simp⟩
  | succ k ih =>
    obtain ⟨D, r, hr, hs⟩ := ih
    obtain ⟨σ, hσ⟩ := exists_dual_slope C δ r
    refine ⟨_, _, resp2_rpoly C (D := D) (δ := δ) (r := fun k => if σ k then r else pdual r) fun k => ?_, ?_⟩
    · split_ifs
      · exact hr
      · exact ⟨hr.2, by rw [pdual_pdual]; exact hr.1⟩
    · refine le_trans ?_ hσ
      rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hs hΓ

/-! ## Odd amplifiers -/

lemma eval_maj (δ : ℝ) (r : Fin 3 → ℝ[X]) (t : ℝ) : (rpoly (gate3 maj3Fn) δ r).eval t =
    (1 - 2 * δ) / 2 * ((r 0).eval t + (r 1).eval t + (r 2).eval t -
      (r 0).eval t * (r 1).eval t * (r 2).eval t) := by
  rw [eval_rpoly]
  simp only [prob_gate3]
  rw [sum_bits3]
  simp only [Fintype.sum_bool, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h : ∀ a b c, maj3Fn ![a, b, c] = ((a && b) || (a && c) || (b && c)) := by decide
  simp only [h]
  unfold bpr
  simp [sgn]; ring

/-- An odd response polynomial with slope larger than one. -/
def Amplifier (T : Prop) (δ : ℝ) (D : ℕ) (g : ℝ[X]) : Prop :=
  Resp T δ D g ∧ (∀ t, g.eval (-t) = -g.eval t) ∧ 1 < g.derivative.eval 0

/-- **Symmetrization.** A circuit of uniform-input slope larger than one gives an odd amplifier. -/
theorem exists_amplifier {m G : ℕ} (C : BoolCircuit m 3 G) {δ : ℝ} (h1 : δ < 1 / 2)
    (hΓ : 1 < uniformInputSlope C δ) : ∃ (D : ℕ) (g : ℝ[X]), Amplifier False δ D g := by
  have hρ : 0 < 1 - 2 * δ := by linarith
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hΓ).eventually_gt_atTop (1 / (1 - 2 * δ))).exists
  obtain ⟨D, r, hr, hs⟩ := exists_resp_slope C (by linarith) k
  let v : Fin 3 → ℝ[X] := ![r, pdual r, Polynomial.X]
  have hev : ∀ t, (rpoly (gate3 maj3Fn) δ v).eval t =
      (1 - 2 * δ) / 2 * (r.eval t + -r.eval (-t) + t - r.eval t * -r.eval (-t) * t) := by
    intro t
    rw [eval_maj]
    have e0 : v 0 = r := rfl
    have e1 : v 1 = pdual r := rfl
    have e2 : v 2 = Polynomial.X := rfl
    rw [e0, e1, e2, eval_pdual, Polynomial.eval_X]
  refine ⟨_, rpoly (gate3 maj3Fn) δ v, resp_rpoly (T := False) (D := D) _ (fun h => h.elim) fun j => ?_, ?_, ?_⟩
  · fin_cases j
    · exact hr.1
    · exact hr.2
    · exact (resp_X _ _).mono (Nat.zero_le _)
  · intro t; rw [hev, hev]; simp only [neg_neg]; ring
  · have hd := NoisyCircuitLinearResponse.symmetrized_slope (ρ := 1 - 2 * δ) (Polynomial.hasDerivAt r 0) rfl
    have h2 := Polynomial.hasDerivAt (rpoly (gate3 maj3Fn) δ v) 0
    have h3 : (fun t => (rpoly (gate3 maj3Fn) δ v).eval t) = fun t =>
        (1 - 2 * δ) / 2 * (r.eval t + -r.eval (-t) + t - r.eval t * -r.eval (-t) * t) := funext hev
    rw [h3] at h2
    rw [h2.unique hd.2]
    rw [div_lt_iff₀ hρ] at hk
    have h4 : 1 < (1 - 2 * δ) * r.derivative.eval 0 := by nlinarith
    have h5 : 0 ≤ (1 - 2 * δ) * (1 + (r.eval 0) ^ 2) / 2 := by positivity
    linarith

/-- For `δ < 1/6` the noisy majority gate itself is an amplifier, and it is a formula. -/
theorem maj_amplifier (T : Prop) {δ : ℝ} (h1 : δ < 1 / 6) :
    ∃ (D : ℕ) (g : ℝ[X]), Amplifier T δ D g := by
  have hev : ∀ t, (rpoly (gate3 maj3Fn) δ fun _ => Polynomial.X).eval t =
      (1 - 2 * δ) / 2 * (3 * t - t ^ 3) := by
    intro t; rw [eval_maj]; simp only [Polynomial.eval_X]; ring
  refine ⟨_, _, resp_rpoly (T := T) (D := 0) (gate3 maj3Fn) (fun _ => readOnce_gate3 _) (fun _ => resp_X _ _), ?_, ?_⟩
  · intro t; rw [hev, hev]; ring
  · have h2 := Polynomial.hasDerivAt (rpoly (gate3 maj3Fn) δ fun _ => Polynomial.X) 0
    have h3 : (fun t => (rpoly (gate3 maj3Fn) δ fun _ => Polynomial.X).eval t) =
        fun t => (1 - 2 * δ) / 2 * (3 * t - t ^ 3) := funext hev
    rw [h3] at h2
    have h4 : HasDerivAt (fun t : ℝ => (1 - 2 * δ) / 2 * (3 * t - t ^ 3)) ((1 - 2 * δ) / 2 * (3 * 1 - 3 * 0 ^ 2)) 0 := by
      have a := (hasDerivAt_id (0 : ℝ)).const_mul 3
      have b := hasDerivAt_pow 3 (0 : ℝ)
      have := (a.sub b).const_mul ((1 - 2 * δ) / 2)
      convert this using 1
      norm_num
    rw [h2.unique h4]; linarith

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

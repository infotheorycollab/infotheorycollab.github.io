import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.Responses
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Uniform Reliable Computation from an Odd Amplifier

Iterating an odd response of slope larger than one restores every signal of the correct sign to a fixed
contrast (`exists_restore`). With the noisy selection tree this gives reliable computation
(`reliable_of_amplifier`).
-/

open scoped BigOperators Polynomial
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-- Local expansion of an odd polynomial of slope larger than one: on `[0,c]` it is increasing, grows by a
factor `λ`, and its growth factors at two points differ by at most `1 - K u`. -/
lemma local_growth {g : ℝ[X]} (h0 : g.eval 0 = 0) (h1 : 1 < g.derivative.eval 0) :
    ∃ c lam K : ℝ, 0 < c ∧ c < 1 ∧ 1 < lam ∧ 0 ≤ K ∧ K * (c * (1 + 1 / (lam - 1))) ≤ 1 / 2 ∧
      MonotoneOn (fun t => g.eval t) (Set.Icc 0 c) ∧ (∀ t ∈ Set.Icc 0 c, lam * t ≤ g.eval t) ∧
      ∀ u v, 0 ≤ v → v ≤ u → u ≤ c → 0 < u → v / u * (1 - K * u) * g.eval u ≤ g.eval v := by
  set q := g.divX with hq
  have hg : ∀ t, g.eval t = t * q.eval t := by
    intro t
    have h := congrArg (fun p => Polynomial.eval t p) (Polynomial.divX_mul_X_add g)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at h
    have h' : g.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; exact h0
    rw [h', add_zero] at h
    rw [← h, mul_comm]
  have hq0 : q.eval 0 = g.derivative.eval 0 := by
    have h2 : HasDerivAt (fun t => t * q.eval t) (1 * q.eval 0 + 0 * q.derivative.eval 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul (Polynomial.hasDerivAt q 0)
    have h3 := Polynomial.hasDerivAt g 0
    rw [show (fun t => g.eval t) = fun t => t * q.eval t from funext hg] at h3
    have := h3.unique h2; linarith
  set lam := (1 + q.eval 0) / 2 with hl
  have hl1 : 1 < lam := by rw [hl, hq0]; linarith
  have hlq : lam < q.eval 0 := by rw [hl]; rw [hq0]; linarith
  obtain ⟨M, hM⟩ : ∃ M, ∀ t ∈ Set.Icc (0 : ℝ) 1, |q.divX.eval t| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (f := fun t => q.divX.eval t) (Polynomial.continuous _).continuousOn
    exact ⟨M, fun t ht => by simpa using hM t ht⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_refl _, zero_le_one⟩)
  have hqe : ∀ t, q.eval t = q.eval 0 + t * q.divX.eval t := by
    intro t
    have h := congrArg (fun p => Polynomial.eval t p) (Polynomial.divX_mul_X_add q)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at h
    rw [Polynomial.coeff_zero_eq_eval_zero] at h; linarith
  -- neighbourhoods
  have hn1 : ∀ᶠ t in nhds (0 : ℝ), lam < q.eval t :=
    (Polynomial.continuous q).continuousAt.eventually (lt_mem_nhds hlq)
  have hn2 : ∀ᶠ t in nhds (0 : ℝ), 0 < g.derivative.eval t :=
    (Polynomial.continuous g.derivative).continuousAt.eventually (lt_mem_nhds (by linarith))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hn1.and hn2)
  set A := 2 * M * (1 + 1 / (lam - 1)) with hA
  have hA0 : 0 ≤ A := by
    have : 0 ≤ 1 / (lam - 1) := by apply div_nonneg <;> linarith
    positivity
  set c := min (r / 2) (min (1 / 2) (1 / (2 * (A + 1)))) with hc
  have hc0 : 0 < c := by
    have : 0 < A + 1 := by linarith
    exact lt_min (by linarith) (lt_min (by norm_num) (by positivity))
  have hcr : c < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hc2 : c ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hcA : c ≤ 1 / (2 * (A + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hb : ∀ t ∈ Set.Icc 0 c, lam < q.eval t ∧ 0 < g.derivative.eval t := by
    intro t ht
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
  refine ⟨c, lam, 2 * M, hc0, by linarith, hl1, by linarith, ?_, ?_, ?_, ?_⟩
  · have h1 : 2 * M * (c * (1 + 1 / (lam - 1))) = c * A := by rw [hA]; ring
    rw [h1]
    have hA1 : 0 < A + 1 := by linarith
    calc c * A ≤ 1 / (2 * (A + 1)) * (A + 1) :=
          mul_le_mul hcA (by linarith) hA0 (by positivity)
      _ = 1 / 2 := by field_simp
  · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 c) (Polynomial.continuous g).continuousOn
      (Polynomial.differentiable g).differentiableOn fun t ht => ?_
    rw [interior_Icc] at ht
    rw [Polynomial.deriv]
    exact (hb t ⟨ht.1.le, ht.2.le⟩).2.le
  · intro t ht
    rw [hg, mul_comm t]
    exact mul_le_mul_of_nonneg_right (hb t ht).1.le ht.1
  · intro u v hv hvu huc hu
    have hv' := abs_le.mp (hM v ⟨hv, by linarith⟩)
    have hu' := abs_le.mp (hM u ⟨hu.le, by linarith⟩)
    have hqu := (hb u ⟨hu.le, huc⟩).1
    rw [hg u, hg v]
    have e : v / u * (1 - 2 * M * u) * (u * q.eval u) = v * ((1 - 2 * M * u) * q.eval u) := by field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_left _ hv
    have h3 : q.eval u - q.eval v ≤ 2 * M * u := by
      rw [hqe u, hqe v]
      have h4 : u * q.divX.eval u ≤ u * M := mul_le_mul_of_nonneg_left hu'.2 hu.le
      have h5 : -(v * M) ≤ v * q.divX.eval v := by
        have := mul_le_mul_of_nonneg_left hv'.1 hv; linarith
      have h6 : v * M ≤ u * M := mul_le_mul_of_nonneg_right hvu hM0
      linarith
    have h4 : 0 ≤ 2 * M * u := by positivity
    have h5 : 2 * M * u * 1 ≤ 2 * M * u * q.eval u := mul_le_mul_of_nonneg_left (by linarith) h4
    linarith

/-- **Restoration.** There is a target contrast `c > 0` such that every starting value `u₀ > 0` has a
number of stages after which all signals in `[u₀/2, u₀]` are at least `c/4`. -/
theorem exists_restore {g : ℝ[X]} (hodd : ∀ t, g.eval (-t) = -g.eval t) (h1 : 1 < g.derivative.eval 0) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ u₀ : ℝ, 0 < u₀ → ∃ j : ℕ, c ≤ (fun t => g.eval t)^[j] u₀ ∧
      ∀ v₀, u₀ / 2 ≤ v₀ → v₀ ≤ u₀ → c / 4 ≤ (fun t => g.eval t)^[j] v₀ := by
  have h0 : g.eval 0 = 0 := by have := hodd 0; rw [neg_zero] at this; linarith
  obtain ⟨c, lam, K, hc0, hc1, hl, hK0, hK, hmono, hgrow, hratio⟩ := local_growth h0 h1
  refine ⟨c, hc0, hc1, fun u₀ hu₀ => ?_⟩
  set f : ℝ → ℝ := fun t => g.eval t with hf
  have hlam : 0 < lam - 1 := by linarith
  have hex : ∃ j, c ≤ f^[j] u₀ := by
    by_contra hcon
    push Not at hcon
    have hge : ∀ j, lam ^ j * u₀ ≤ f^[j] u₀ := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply', pow_succ]
        have h2 : 0 ≤ f^[j] u₀ := le_trans (by positivity) ih
        have h3 := hgrow _ ⟨h2, (hcon j).le⟩
        have h4 : lam * (lam ^ j * u₀) ≤ lam * f^[j] u₀ := mul_le_mul_of_nonneg_left ih (by linarith)
        calc lam ^ j * lam * u₀ = lam * (lam ^ j * u₀) := by ring
          _ ≤ _ := h4.trans h3
    obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hl).eventually_gt_atTop (c / u₀)).exists
    rw [div_lt_iff₀ hu₀] at hj
    linarith [hge j, hcon j]
  classical
  set j := Nat.find hex with hj
  have hjc : c ≤ f^[j] u₀ := Nat.find_spec hex
  have hlt : ∀ i < j, f^[i] u₀ < c := fun i hi => not_le.mp (Nat.find_min hex hi)
  have hpos : ∀ i ≤ j, 0 < f^[i] u₀ := by
    intro i
    induction i with
    | zero => intro _; simpa using hu₀
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply']
      have h2 := ih (by omega)
      have h3 := hgrow _ ⟨h2.le, (hlt i (by omega)).le⟩
      exact lt_of_lt_of_le (by positivity) h3
  have hsum : ∀ i ≤ j, (lam - 1) * ∑ l ∈ Finset.range i, f^[l] u₀ ≤ f^[i] u₀ := by
    intro i
    induction i with
    | zero => intro _; simpa using hu₀.le
    | succ i ih =>
      intro hi
      rw [Finset.sum_range_succ, Function.iterate_succ_apply']
      have h2 := ih (by omega)
      have h3 := hgrow _ ⟨(hpos i (by omega)).le, (hlt i (by omega)).le⟩
      change _ ≤ f (f^[i] u₀)
      have h4 : lam * f^[i] u₀ ≤ f (f^[i] u₀) := h3
      nlinarith
  refine ⟨j, hjc, fun v₀ hv1 hv2 => ?_⟩
  have hinv : ∀ i ≤ j, f^[i] v₀ ≤ f^[i] u₀ ∧
      f^[i] u₀ / 2 * (1 - K * ∑ l ∈ Finset.range i, f^[l] u₀) ≤ f^[i] v₀ ∧ 0 ≤ f^[i] v₀ ∧
      K * ∑ l ∈ Finset.range i, f^[l] u₀ ≤ 1 / 2 := by
    intro i
    induction i with
    | zero => intro _; refine ⟨by simpa using hv2, by simpa using hv1, ?_, by simp⟩; simp; linarith
    | succ i ih =>
      intro hi
      obtain ⟨a1, a2, a3, a4⟩ := ih (by omega)
      have hu := hpos i (by omega)
      have huc := (hlt i (by omega)).le
      have hr := hratio _ _ a3 a1 huc hu
      have hgu : 0 < f (f^[i] u₀) := by
        have := hpos (i + 1) hi; rwa [Function.iterate_succ_apply'] at this
      have hS : ∑ l ∈ Finset.range (i + 1), f^[l] u₀ ≤ c * (1 + 1 / (lam - 1)) := by
        rw [Finset.sum_range_succ]
        have h5 := hsum i (by omega)
        have h6 : ∑ l ∈ Finset.range i, f^[l] u₀ ≤ f^[i] u₀ / (lam - 1) := by
          rw [le_div_iff₀ hlam]; linarith
        have h7 : f^[i] u₀ / (lam - 1) ≤ c / (lam - 1) := div_le_div_of_nonneg_right huc hlam.le
        have h8 : c * (1 + 1 / (lam - 1)) = c + c / (lam - 1) := by ring
        rw [h8]; linarith
      have hKS : K * ∑ l ∈ Finset.range (i + 1), f^[l] u₀ ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left hS hK0).trans hK
      have hlow : f (f^[i] u₀) / 2 * (1 - K * ∑ l ∈ Finset.range (i + 1), f^[l] u₀) ≤ f (f^[i] v₀) := by
        refine le_trans ?_ hr
        set S := K * ∑ l ∈ Finset.range i, f^[l] u₀ with hSd
        set y := K * f^[i] u₀ with hy
        have e1 : K * ∑ l ∈ Finset.range (i + 1), f^[l] u₀ = S + y := by
          rw [Finset.sum_range_succ, mul_add]
        rw [e1] at hKS ⊢
        have hy0 : 0 ≤ y := mul_nonneg hK0 hu.le
        have hS0 : 0 ≤ S := mul_nonneg hK0 (Finset.sum_nonneg fun l hl =>
          (hpos l (by have := Finset.mem_range.mp hl; omega)).le)
        have h2 : (1 - S) / 2 ≤ f^[i] v₀ / f^[i] u₀ := by
          rw [le_div_iff₀ hu]; linarith
        have h3 : (1 - S) / 2 * (1 - y) ≤ f^[i] v₀ / f^[i] u₀ * (1 - y) :=
          mul_le_mul_of_nonneg_right h2 (by linarith)
        have h4 : (1 - (S + y)) / 2 ≤ (1 - S) / 2 * (1 - y) := by nlinarith [mul_nonneg hS0 hy0]
        have h5 := mul_le_mul_of_nonneg_right (h4.trans h3) hgu.le
        calc f (f^[i] u₀) / 2 * (1 - (S + y)) = (1 - (S + y)) / 2 * f (f^[i] u₀) := by ring
          _ ≤ _ := h5
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine ⟨hmono ⟨a3, a1.trans huc⟩ ⟨hu.le, huc⟩ a1, hlow, ?_, hKS⟩
      refine le_trans ?_ hlow
      apply mul_nonneg (by linarith); linarith
  obtain ⟨-, b2, -, b4⟩ := hinv j le_rfl
  have hu := hpos j le_rfl
  have h9 : f^[j] u₀ / 4 ≤ f^[j] u₀ / 2 * (1 - K * ∑ l ∈ Finset.range j, f^[l] u₀) := by nlinarith
  linarith

/-! ## Iterating a response -/

lemma ach_iterate {T : Prop} {δ : ℝ} {D : ℕ} {g : ℝ[X]} (hg : Resp T δ D g) {n : ℕ} (hn : 0 < n) {D' : ℕ}
    {u : (Fin n → Bool) → ℝ} (hu : Ach T δ n D' u) (j : ℕ) :
    Ach T δ n (D' + j * D) (fun x => (fun t => g.eval t)^[j] (u x)) := by
  induction j with
  | zero => simpa using hu
  | succ j ih =>
    have h := hg n hn _ _ ih
    refine (h.mono (by rw [Nat.succ_mul]; omega)).congr fun x => ?_
    rw [Function.iterate_succ_apply']

lemma iterate_odd {g : ℝ[X]} (hodd : ∀ t, g.eval (-t) = -g.eval t) (j : ℕ) (b : Bool) (t : ℝ) :
    (fun t => g.eval t)^[j] (sgn b * t) = sgn b * (fun t => g.eval t)^[j] t := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    cases b
    · simp only [sgn_false, neg_mul, one_mul]; exact hodd _
    · simp

lemma ach_mem {T : Prop} {δ : ℝ} {n D : ℕ} {u : (Fin n → Bool) → ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (hu : Ach T δ n D u) (x : Fin n → Bool) : -1 ≤ u x ∧ u x ≤ 1 := by
  obtain ⟨G, C, -, -, h⟩ := hu
  have := circuitOutputProb_mem C h0 h1 x
  rw [← h x]; constructor <;> linarith

/-- A correct-sign spin mean of size at least `c` is an error margin `c/2`. -/
lemma margin_of_spin {p : ℝ} {b : Bool} {c : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : c ≤ sgn b * (2 * p - 1)) :
    |p - (if b then (1 : ℝ) else 0)| ≤ 1 / 2 - c / 2 := by
  cases b
  · simp only [sgn_false, Bool.false_eq_true, if_false, sub_zero] at h ⊢
    rw [abs_of_nonneg hp0]; linarith
  · simp only [sgn_true, if_true] at h ⊢
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith

/-- **Uniform reliable computation.** From an odd amplifier, every Boolean function of every number of
inputs is computed with one common margin; the circuits are formulas if the amplifier is one. -/
theorem reliable_of_amplifier {T : Prop} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1 / 2) {D : ℕ} {g : ℝ[X]}
    (hg : Amplifier T δ D g) : ∃ ε₀ > 0, ∀ n : ℕ, 1 ≤ n → ∀ f : (Fin n → Bool) → Bool,
      ∃ (G : ℕ) (C : BoolCircuit n 3 G), (T → TreeOut C (fun _ : Fin 1 => C.outWire)) ∧
        ∀ x, |circuitOutputProb C δ x - (if f x then (1 : ℝ) else 0)| ≤ 1 / 2 - ε₀ := by
  obtain ⟨hr, hodd, hs⟩ := hg
  obtain ⟨c, hc0, -, hrest⟩ := exists_restore hodd hs
  refine ⟨c / 2, by linarith, fun n hn f => ?_⟩
  have hρ : 0 < (1 - 2 * δ) ^ (n + 1) := pow_pos (by linarith) _
  obtain ⟨j, hj, -⟩ := hrest _ hρ
  have ht := ach_table T δ hn n le_rfl f (fun x y h => by rw [funext fun i => h i i.2])
  obtain ⟨G, C, -, hT, hC⟩ := ach_iterate hr hn ht j
  refine ⟨G, C, hT, fun x => ?_⟩
  have hm := circuitOutputProb_mem C h0 (by linarith) x
  apply margin_of_spin hm.1 hm.2
  rw [hC x]
  change c ≤ sgn (f x) * (fun t => g.eval t)^[j] (sgn (f x) * (1 - 2 * δ) ^ (n + 1))
  rw [iterate_odd hodd]
  cases f x <;> simpa [sgn] using hj

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

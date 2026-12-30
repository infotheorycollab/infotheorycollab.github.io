import InfoTheory.PaperProofs.DuplicationYuleSemigroup
import InfoTheory.Known.Certificates.BinaryDuplicationChannel
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Relative entropy of countable laws and the run-length channel

Zero-based indexing: input index `r` is an input run of length `r + 1`, output index `s` an output
run of length `s + 1`.  The kernel is the frozen `dupRunTrans`, input laws are the frozen
`PosIntDist`.  Relative entropy is the extended-real sum of the nonnegative terms
`u log (u / v) - u + v`, which is the usual relative entropy when both laws have mass one.
-/

open scoped BigOperators ENNReal
open Finset

namespace InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity

open InfoTheory.Problems.BinaryDuplicationChannel
open InfoTheory.Known.Certificates.BinaryDuplicationChannel

/-- The nonnegative divergence term `u log (u / v) - u + v`. -/
noncomputable def klt (u v : ℝ) : ℝ := u * Real.log (u / v) - u + v

/-- Extended divergence term (`⊤` when `u ≠ 0 = v`). -/
noncomputable def kt (u v : ℝ) : ℝ≥0∞ := if v = 0 ∧ u ≠ 0 then ⊤ else ENNReal.ofReal (klt u v)

/-- Relative entropy in nats of two laws on `ℕ`. -/
noncomputable def D (U V : ℕ → ℝ) : ℝ≥0∞ := ∑' s, kt (U s) (V s)

/-- tangent-line bound: `u log a - a v + v ≤ u log (u / v) - u + v`. -/
lemma klt_tangent {u v a : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (ha : 0 < a) :
    u * Real.log a - a * v + v ≤ klt u v := by
  unfold klt
  rcases hu.eq_or_lt with rfl | hu
  · simp; positivity
  · have h1 : Real.log (a * v / u) ≤ a * v / u - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h2 : Real.log (a * v / u) = Real.log a - Real.log (u / v) := by
      rw [Real.log_div (by positivity) hu.ne', Real.log_mul ha.ne' hv.ne',
        Real.log_div hu.ne' hv.ne']; ring
    have h3 : u * (a * v / u) = a * v := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 hu.le]

lemma klt_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) : 0 ≤ klt u v := by
  have := klt_tangent hu hv one_pos
  simpa using this

@[simp] lemma klt_zero_left (v : ℝ) : klt 0 v = v := by simp [klt]

lemma kt_of_pos {u v : ℝ} (hv : 0 < v) : kt u v = ENNReal.ofReal (klt u v) := by
  simp [kt, hv.ne']

@[simp] lemma kt_zero_left (v : ℝ) : kt 0 v = ENNReal.ofReal v := by simp [kt]

@[simp] lemma kt_self (u : ℝ) : kt u u = 0 := by
  unfold kt klt
  by_cases h : u = 0
  · simp [h]
  · simp [h]

lemma kt_eq_top {u : ℝ} (hu : u ≠ 0) : kt u 0 = ⊤ := by simp [kt, hu]

/-- Strict positivity off the diagonal. -/
lemma eq_of_kt_eq_zero {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : kt u v = 0) : u = v := by
  rcases hv.eq_or_lt with rfl | hv
  · by_contra hne
    rw [kt_eq_top hne] at h
    exact absurd h (by simp)
  · rw [kt_of_pos hv, ENNReal.ofReal_eq_zero] at h
    rcases hu.eq_or_lt with rfl | hu
    · rw [klt_zero_left] at h; linarith
    · by_contra hne
      have hx : 0 < v / u := by positivity
      have hx1 : v / u ≠ 1 := by
        intro h1; rw [div_eq_one_iff_eq hu.ne'] at h1; exact hne h1.symm
      have h1 := Real.log_lt_sub_one_of_pos hx hx1
      have h2 : Real.log (v / u) = - Real.log (u / v) := by
        rw [← Real.log_inv, inv_div]
      have h3 : u * (v / u) = v := by field_simp
      unfold klt at h
      nlinarith [mul_lt_mul_of_pos_left h1 hu]

lemma eq_of_D_eq_zero {U V : ℕ → ℝ} (hU : ∀ s, 0 ≤ U s) (hV : ∀ s, 0 ≤ V s) (h : D U V = 0) :
    U = V := by
  funext s
  exact eq_of_kt_eq_zero (hU s) (hV s) (ENNReal.tsum_eq_zero.1 h s)

lemma D_ne_top_pos {U V : ℕ → ℝ} (hV : ∀ s, 0 ≤ V s) (h : D U V ≠ ⊤) {s : ℕ}
    (hs : U s ≠ 0) : 0 < V s := by
  refine (hV s).lt_of_ne' fun h0 => h ?_
  exact ENNReal.tsum_eq_top_of_eq_top ⟨s, by rw [h0, kt_eq_top hs]⟩

/-- Domination `V ≥ a U` bounds the divergence by `- log a`. -/
lemma D_le_of_dom {U V : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hU : ∀ s, 0 ≤ U s) (hU1 : HasSum U 1)
    (hV0 : ∀ s, 0 ≤ V s) (hV1 : HasSum V 1) (h : ∀ s, a * U s ≤ V s) :
    D U V ≤ ENNReal.ofReal (-Real.log a) := by
  have hsum : HasSum (fun s => U s * (-Real.log a) - U s + V s) (-Real.log a) := by
    simpa using ((hU1.mul_right (-Real.log a)).sub hU1).add hV1
  have hpt : ∀ s, kt (U s) (V s) ≤ ENNReal.ofReal (U s * (-Real.log a) - U s + V s) ∧
      0 ≤ U s * (-Real.log a) - U s + V s := by
    intro s
    rcases (hU s).eq_or_lt with h0 | h0
    · simp [← h0, hV0 s]
    · have hv : 0 < V s := lt_of_lt_of_le (by positivity) (h s)
      have h1 : Real.log (U s / V s) ≤ -Real.log a := by
        rw [← Real.log_inv]
        apply Real.log_le_log (by positivity)
        rw [div_le_iff₀ hv, ← div_eq_inv_mul, le_div_iff₀ ha]
        linarith [h s]
      have h2 : klt (U s) (V s) ≤ U s * (-Real.log a) - U s + V s := by
        unfold klt; nlinarith [mul_le_mul_of_nonneg_left h1 h0.le]
      exact ⟨by rw [kt_of_pos hv]; exact ENNReal.ofReal_le_ofReal h2,
        (klt_nonneg h0.le hv).trans h2⟩
  unfold D
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun s => (hpt s).2) hsum.summable]
  exact ENNReal.tsum_le_tsum fun s => (hpt s).1

lemma ofReal_tsum_le {f : ℕ → ℝ} (hf : Summable f) :
    ENNReal.ofReal (∑' s, f s) ≤ ∑' s, ENNReal.ofReal (f s) := by
  have hg : Summable fun s => max (f s) 0 := by
    refine Summable.of_nonneg_of_le (fun s => le_max_right _ _) (fun s => ?_) hf.abs
    exact max_le (le_abs_self _) (abs_nonneg _)
  calc ENNReal.ofReal (∑' s, f s) ≤ ENNReal.ofReal (∑' s, max (f s) 0) :=
        ENNReal.ofReal_le_ofReal (hf.tsum_le_tsum (fun s => le_max_left _ _) hg)
    _ = ∑' s, ENNReal.ofReal (max (f s) 0) :=
        ENNReal.ofReal_tsum_of_nonneg (fun s => le_max_right _ _) hg
    _ = ∑' s, ENNReal.ofReal (f s) := tsum_congr fun s => by
        rcases le_total (f s) 0 with h | h
        · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
        · rw [max_eq_left h]

/-- Lower bound for divergences by a log-likelihood ratio: `D(U‖V) ≥ E_U ℓ + 1 - Σ e^ℓ V`. -/
lemma le_D_of_ratio {U V R : ℕ → ℝ} {ℓ : ℕ → ℝ} {m c : ℝ} (hU : ∀ s, 0 ≤ U s)
    (hV0 : ∀ s, 0 ≤ V s) (hV1 : HasSum V 1) (hR : HasSum R c)
    (hdom : ∀ s, Real.exp (ℓ s) * V s ≤ R s) (hm : HasSum (fun s => U s * ℓ s) m) :
    ENNReal.ofReal (m + 1 - c) ≤ D U V := by
  have hs : HasSum (fun s => U s * ℓ s + V s - R s) (m + 1 - c) := by
    have := (hm.add hV1).sub hR
    exact this
  have hpt : ∀ s, ENNReal.ofReal (U s * ℓ s + V s - R s) ≤ kt (U s) (V s) := by
    intro s
    rcases (hV0 s).eq_or_lt with h0 | h0
    · by_cases hu : U s = 0
      · rw [hu, ← h0]
        have := hdom s
        rw [← h0] at this
        simp; linarith
      · rw [← h0, kt_eq_top hu]; exact le_top
    · rw [kt_of_pos h0]
      apply ENNReal.ofReal_le_ofReal
      have h1 := hdom s
      unfold klt
      rcases (hU s).eq_or_lt with hu | hu
      · rw [← hu]; simp only [zero_mul, zero_add, sub_zero, zero_sub]
        have := mul_nonneg (Real.exp_pos (ℓ s)).le h0.le
        linarith
      · have hr : 0 < Real.exp (ℓ s) * V s / U s := by positivity
        have h2 := Real.log_le_sub_one_of_pos hr
        have h3 : Real.log (Real.exp (ℓ s) * V s / U s) = ℓ s - Real.log (U s / V s) := by
          rw [Real.log_div (by positivity) hu.ne', Real.log_mul (Real.exp_pos _).ne' h0.ne',
            Real.log_exp, Real.log_div hu.ne' h0.ne']; ring
        have h4 : U s * (Real.exp (ℓ s) * V s / U s) = Real.exp (ℓ s) * V s := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left h2 hu.le]
  calc ENNReal.ofReal (m + 1 - c) = ENNReal.ofReal (∑' s, (U s * ℓ s + V s - R s)) := by
        rw [hs.tsum_eq]
    _ ≤ ∑' s, ENNReal.ofReal (U s * ℓ s + V s - R s) := ofReal_tsum_le hs.summable
    _ ≤ D U V := ENNReal.tsum_le_tsum hpt

/-! ## The channel -/

/-- Kernel of the geometric duplication run channel. -/
noncomputable abbrev W (p : ℝ) (r s : ℕ) : ℝ := dupRunTrans p r s

lemma W_zero {p : ℝ} {r s : ℕ} (h : s < r) : W p r s = 0 :=
  DuplicationYuleSemigroup.dupRunTrans_of_lt h

lemma W_eq {p : ℝ} {r s : ℕ} (h : r ≤ s) :
    W p r s = (s.choose r : ℝ) * (1 - p) ^ (r + 1) * p ^ (s - r) := by
  simp only [W, dupRunTrans, binomR, chooseNat_eq, h, if_true]

lemma W_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {r s : ℕ} (h : r ≤ s) : 0 < W p r s := by
  rw [W_eq h]
  have : 0 < 1 - p := by linarith
  have : 0 < (s.choose r : ℝ) := by exact_mod_cast Nat.choose_pos h
  positivity

lemma W_nonneg {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (r s : ℕ) : 0 ≤ W p r s :=
  dupRunTrans_nonneg h0.le h1.le r s

lemma W_hasSum {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (r : ℕ) : HasSum (W p r) 1 :=
  hasSum_dupRunTrans h0.le h1 r

/-- Output law `P W_p`. -/
noncomputable def out (p : ℝ) (P : PosIntDist) (s : ℕ) : ℝ :=
  ∑ r ∈ range (s + 1), P.pmf r * W p r s

lemma out_hasSum (p : ℝ) (P : PosIntDist) (s : ℕ) :
    HasSum (fun r => P.pmf r * W p r s) (out p P s) := by
  apply hasSum_sum_of_ne_finset_zero
  intro r hr
  rw [W_zero (by simpa using hr), mul_zero]

lemma out_nonneg {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (P : PosIntDist) (s : ℕ) : 0 ≤ out p P s :=
  sum_nonneg fun r _ => mul_nonneg (P.nonneg r) (W_nonneg h0 h1 r s)

lemma le_out {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (P : PosIntDist) (r s : ℕ) :
    P.pmf r * W p r s ≤ out p P s :=
  le_hasSum (out_hasSum p P s) r fun j _ => mul_nonneg (P.nonneg j) (W_nonneg h0 h1 j s)

lemma P_hasSum (P : PosIntDist) : HasSum P.pmf 1 := by
  simpa [P.tsum_one] using P.summable.hasSum

lemma mean_hasSum (P : PosIntDist) :
    HasSum (fun r : ℕ => ((r + 1 : ℕ) : ℝ) * P.pmf r) (meanRunLen P) := P.mean_summable.hasSum

lemma one_le_mean (P : PosIntDist) : 1 ≤ meanRunLen P := by
  refine hasSum_le (fun r => ?_) (P_hasSum P) (mean_hasSum P)
  have : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r)
  nlinarith [P.nonneg r]

/-- Tonelli for real double series with nonnegative terms. -/
lemma tonelli {G : ℕ → ℕ → ℝ} {A B : ℕ → ℝ} {m : ℝ} (hG : ∀ r s, 0 ≤ G r s)
    (hA : ∀ r, HasSum (G r) (A r)) (hB : ∀ s, HasSum (fun r => G r s) (B s)) (hm : HasSum A m) :
    HasSum B m := by
  let g : ℕ × ℕ → ℝ := fun x => G x.1 x.2
  have hs : Summable g := by
    apply (summable_prod_of_nonneg (f := g) (fun x => hG x.1 x.2)).2
    refine ⟨fun r => (hA r).summable, ?_⟩
    have : (fun r => ∑' s, g (r, s)) = A := funext fun r => (hA r).tsum_eq
    rw [this]; exact hm.summable
  obtain ⟨M, hM⟩ := hs
  have e : M = m := (hM.prod_fiberwise (fun r => hA r)).unique hm
  rw [e] at hM
  have h3 : HasSum (fun x : ℕ × ℕ => G x.2 x.1) m := (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hM
  exact h3.prod_fiberwise (fun s => hB s)

/-- Interchange of a mixture and a sum over outputs, nonnegative case. -/
lemma mix_hasSum {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (P : PosIntDist) {f : ℕ → ℝ} {F : ℕ → ℝ}
    (hf : ∀ s, 0 ≤ f s) (hF : ∀ r, HasSum (fun s => W p r s * f s) (F r)) {m : ℝ}
    (hm : HasSum (fun r => P.pmf r * F r) m) : HasSum (fun s => out p P s * f s) m :=
  tonelli (G := fun r s => P.pmf r * (W p r s * f s))
    (fun r s => mul_nonneg (P.nonneg _) (mul_nonneg (W_nonneg h0 h1 _ _) (hf _)))
    (fun r => (hF r).mul_left _)
    (fun s => by simpa [mul_assoc] using (out_hasSum p P s).mul_right (f s)) hm

lemma out_hasSum_one {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (P : PosIntDist) : HasSum (out p P) 1 := by
  have := mix_hasSum h0 h1 P (f := fun _ => 1) (F := fun _ => 1) (fun _ => zero_le_one)
    (fun r => by simpa using W_hasSum h0 h1 r) (m := 1) (by simpa using P_hasSum P)
  simpa using this

/-- Mutual information `I(R; S)` in nats, `Σ_r P(r) D(W_r ‖ P W_p)`. -/
noncomputable def info (p : ℝ) (P : PosIntDist) : ℝ≥0∞ :=
  ∑' r, ENNReal.ofReal (P.pmf r) * D (W p r) (out p P)

/-- Averaged divergence to a reference output law. -/
noncomputable def avgD (p : ℝ) (P : PosIntDist) (Q : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' r, ENNReal.ofReal (P.pmf r) * D (W p r) Q

/-- **Golden formula** (divergence chain rule): `Σ_r P(r) D(W_r‖Q) = I(P) + D(P W‖Q)`. -/
theorem golden {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (P : PosIntDist) {Q : ℕ → ℝ}
    (hQ : ∀ s, 0 ≤ Q s) : avgD p P Q = info p P + D (out p P) Q := by
  unfold avgD info D
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm, ENNReal.tsum_comm (f := fun r s =>
    ENNReal.ofReal (P.pmf r) * kt (W p r s) (out p P s)), ← ENNReal.tsum_add]
  refine tsum_congr fun s => ?_
  have ho := out_nonneg h0 h1 P s
  have hzero : out p P s = 0 → ∀ r, P.pmf r = 0 ∨ W p r s = 0 := by
    intro h r
    have := le_out h0 h1 P r s
    rw [h] at this
    have h2 := mul_nonneg (P.nonneg r) (W_nonneg h0 h1 r s)
    exact mul_eq_zero.1 (le_antisymm this h2)
  rcases ho.eq_or_lt with ho | ho
  · have hz := hzero ho.symm
    rw [← ho]
    have e1 : ∀ r, ENNReal.ofReal (P.pmf r) * kt (W p r s) 0 = 0 := by
      intro r; rcases hz r with h | h <;> simp [h]
    have e2 : ∀ r, ENNReal.ofReal (P.pmf r) * kt (W p r s) (Q s) =
        ENNReal.ofReal (P.pmf r) * ENNReal.ofReal (Q s) := by
      intro r; rcases hz r with h | h <;> simp [h]
    simp only [e1, e2, tsum_zero, zero_add, kt_zero_left]
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg P.nonneg P.summable, P.tsum_one]
    simp
  rcases (hQ s).eq_or_lt with hq | hq
  · rw [← hq, kt_eq_top ho.ne', add_top]
    obtain ⟨r, -, hr⟩ : ∃ r ∈ range (s + 1), P.pmf r * W p r s ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact ho.ne' (sum_eq_zero hcon)
    refine ENNReal.tsum_eq_top_of_eq_top ⟨r, ?_⟩
    rw [kt_eq_top (right_ne_zero_of_mul hr), ENNReal.mul_top]
    have := (P.nonneg r).lt_of_ne' (left_ne_zero_of_mul hr)
    simpa using this
  · have hterm : ∀ (v : ℝ), 0 < v → ∀ r, ENNReal.ofReal (P.pmf r) * kt (W p r s) v =
        ENNReal.ofReal (P.pmf r * klt (W p r s) v) := fun v hv r => by
      rw [kt_of_pos hv, ENNReal.ofReal_mul (P.nonneg r)]
    have hnn : ∀ (v : ℝ), 0 < v → ∀ r, 0 ≤ P.pmf r * klt (W p r s) v := fun v hv r =>
      mul_nonneg (P.nonneg r) (klt_nonneg (W_nonneg h0 h1 r s) hv)
    have hA : Summable fun r => P.pmf r * klt (W p r s) (out p P s) := by
      have : Summable fun r => P.pmf r * (W p r s * Real.log (W p r s / out p P s)) := by
        apply summable_of_ne_finset_zero (s := range (s + 1))
        intro r hr
        rw [W_zero (by simpa using hr)]; simp
      have h := (this.sub (out_hasSum p P s).summable).add (P.summable.mul_right (out p P s))
      refine h.congr fun r => ?_
      unfold klt; ring
    have hB : HasSum (fun r => P.pmf r * W p r s * Real.log (out p P s / Q s)
        + P.pmf r * (Q s - out p P s)) (klt (out p P s) (Q s)) := by
      have := ((out_hasSum p P s).mul_right (Real.log (out p P s / Q s))).add
        ((P_hasSum P).mul_right (Q s - out p P s))
      convert this using 1
      unfold klt; ring
    have hC := hA.hasSum.add hB
    have hC' : HasSum (fun r => P.pmf r * klt (W p r s) (Q s))
        ((∑' r, P.pmf r * klt (W p r s) (out p P s)) + klt (out p P s) (Q s)) := by
      refine hC.congr_fun ?_ |> fun h => h
      intro r
      unfold klt
      rcases (W_nonneg h0 h1 r s).eq_or_lt with hw | hw
      · rw [← hw]; simp; ring
      · rw [Real.log_div hw.ne' hq.ne', Real.log_div hw.ne' ho.ne', Real.log_div ho.ne' hq.ne']
        ring
    simp only [hterm _ hq, hterm _ ho]
    rw [← ENNReal.ofReal_tsum_of_nonneg (hnn _ hq) hC'.summable,
      ← ENNReal.ofReal_tsum_of_nonneg (hnn _ ho) hA, hC'.tsum_eq, kt_of_pos hq,
      ENNReal.ofReal_add (tsum_nonneg (hnn _ ho)) (klt_nonneg ho.le hq)]

lemma info_le_avgD {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (P : PosIntDist) {Q : ℕ → ℝ}
    (hQ : ∀ s, 0 ≤ Q s) : info p P ≤ avgD p P Q := by
  rw [golden h0 h1 P hQ]; exact le_self_add

/-- A linear bound on row divergences bounds the averaged divergence. -/
lemma avgD_le {p : ℝ} (P : PosIntDist) {Q : ℕ → ℝ} {c κ : ℝ}
    (hc : ∀ r : ℕ, 0 ≤ c * ((r + 1 : ℕ) : ℝ) - κ)
    (h : ∀ r : ℕ, D (W p r) Q ≤ ENNReal.ofReal (c * ((r + 1 : ℕ) : ℝ) - κ)) :
    avgD p P Q ≤ ENNReal.ofReal (c * meanRunLen P - κ) := by
  have hs : HasSum (fun r : ℕ => P.pmf r * (c * ((r + 1 : ℕ) : ℝ) - κ)) (c * meanRunLen P - κ) := by
    have := ((mean_hasSum P).mul_left c).sub ((P_hasSum P).mul_right κ)
    simp only [one_mul] at this
    refine this.congr_fun fun r => by ring
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun r => mul_nonneg (P.nonneg r) (hc r))
    hs.summable]
  refine ENNReal.tsum_le_tsum fun r => ?_
  rw [ENNReal.ofReal_mul (P.nonneg r)]
  exact mul_le_mul_right (h r) _

/-- Rate in nats per input symbol, with the extra `κ` nats per run carried by the run symbols
(`κ = log (m - 1)` for an alphabet of size `m`, `κ = 0` in the binary case). -/
noncomputable def rate (κ p : ℝ) (P : PosIntDist) : ℝ := ((info p P).toReal + κ) / meanRunLen P

/-- Capacity in nats per input symbol. -/
noncomputable def cap (κ p : ℝ) : ℝ := sSup (Set.range (rate κ p))

end InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity

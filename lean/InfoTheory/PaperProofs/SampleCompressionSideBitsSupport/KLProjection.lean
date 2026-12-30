import InfoTheory.Core.Entropy
import InfoTheory.PaperProofs.SampleCompressionSideBitsSupport.Schemes
import InfoTheory.PaperProofs.SampleCompressionSideBitsSupport.VolumeFrontier
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Compactness.Compact

/-! Lemma 2: Support containment, Csiszár's Pythagorean inequality, and exact
binary-KL step progress `D(v ‖ p_W) - D(r ‖ p_W) ≥ D(v ‖ r) ≥ d_KL(1/2 - γ ‖ 1/2) > 2γ²`. -/

namespace InfoTheory.PaperProofs.SampleCompressionSideBits

open Finset Filter Topology
open scoped BigOperators

private lemma continuous_sum_finset {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun x => ∑ i ∈ s, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (hfa.add hfs).congr fun x => (Finset.sum_insert ha).symm

private lemma tendsto_sum_finset {ι α : Type*} {l : Filter α}
    (s : Finset ι) (f : ι → α → ℝ) (L : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (L i))) :
    Tendsto (fun a => ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using hfa.add hfs

/-- Support containment `supp(q) ⊆ supp(p)` for finite probability distributions. -/
def SuppSubset {H : Type*} [Fintype H] (q p : ProbDist H) : Prop :=
  ∀ h : H, q.pmf h ≠ 0 → 0 < p.pmf h

/-- KL divergence `D(q ‖ p)` in nats for finite probability distributions. -/
noncomputable def klNats {H : Type*} [Fintype H] (q p : ProbDist H) : ℝ :=
  ∑ h : H, if q.pmf h = 0 then 0 else q.pmf h * Real.log (q.pmf h / p.pmf h)

/-- Binary KL divergence `d_KL(u ‖ v)` in nats for `u ∈ [0, 1]` and `v ∈ (0, 1)`. -/
noncomputable def binKL (u v : ℝ) : ℝ :=
  (if u = 0 then 0 else u * Real.log (u / v)) +
  (if u = 1 then 0 else (1 - u) * Real.log ((1 - u) / (1 - v)))

/-- Pointwise error probability `Pr_{h ~ r}[h(x) ≠ y]`. -/
noncomputable def errorProb {X H : Type*} [Fintype H] (eval : H → X → Bool)
    (r : ProbDist H) (x : X) (y : Bool) : ℝ :=
  ∑ h : H, if eval h x ≠ y then r.pmf h else 0

/-- Feasible polytope `F_U` of distributions in `Δ(supp(p))` with error `≤ 1/2 - γ` on `U`. -/
def Feasible {X H : Type*} [Fintype H] (eval : H → X → Bool)
    (p : ProbDist H) (γ : ℝ) (U : Sample X) (r : ProbDist H) : Prop :=
  SuppSubset r p ∧ ∀ z : U.points, errorProb eval r z.1 (U.label z) ≤ 1 / 2 - γ

/-- `d_KL(0 ‖ 1/2) = ln 2`. -/
theorem binKL_zero_half : binKL 0 (1 / 2) = Real.log 2 := by
  unfold binKL
  norm_num [Real.log_inv]

/-- `klNats q p ≥ 0` whenever `SuppSubset q p` (Gibbs' inequality in nats). -/
theorem klNats_nonneg {H : Type*} [Fintype H] {q p : ProbDist H} (hsupp : SuppSubset q p) :
    0 ≤ klNats q p := by
  have hterm : ∀ h : H, q.pmf h - p.pmf h ≤
      if q.pmf h = 0 then 0 else q.pmf h * Real.log (q.pmf h / p.pmf h) := by
    intro h
    by_cases hq : q.pmf h = 0
    · simp only [hq, ↓reduceIte, zero_sub]
      linarith [p.nonneg h]
    · simp only [hq, ↓reduceIte]
      have hqpos : 0 < q.pmf h := lt_of_le_of_ne (q.nonneg h) (Ne.symm hq)
      have hppos : 0 < p.pmf h := hsupp h hq
      have hlog := Real.log_le_sub_one_of_pos (div_pos hppos hqpos)
      have hneg : -Real.log (p.pmf h / q.pmf h) = Real.log (q.pmf h / p.pmf h) := by
        rw [← Real.log_inv, inv_div]
      have hmul := mul_le_mul_of_nonneg_left hlog hqpos.le
      have hsimp : q.pmf h * (p.pmf h / q.pmf h - 1) = p.pmf h - q.pmf h := by
        field_simp [ne_of_gt hqpos]
      rw [hsimp] at hmul
      linarith [show q.pmf h * Real.log (q.pmf h / p.pmf h) =
        -(q.pmf h * Real.log (p.pmf h / q.pmf h)) by rw [← hneg]; ring]
  have hsum := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) => hterm h
  rw [Finset.sum_sub_distrib, q.sum_one, p.sum_one, sub_self] at hsum
  exact hsum

/-- Data processing / log-sum inequality for a binary partition `{E, Eᶜ}`:
`d_KL(v(E) ‖ r(E)) ≤ D(v ‖ r)`. -/
theorem klNats_ge_binKL {H : Type*} [Fintype H] {v r : ProbDist H}
    (hsupp : SuppSubset v r) (E : Finset H)
    (hα0 : 0 < ∑ h ∈ E, r.pmf h) (hα1 : ∑ h ∈ E, r.pmf h < 1) :
    binKL (∑ h ∈ E, v.pmf h) (∑ h ∈ E, r.pmf h) ≤ klNats v r := by
  classical
  let β := ∑ h ∈ E, v.pmf h
  let α := ∑ h ∈ E, r.pmf h
  have hβc : ∑ h ∈ Eᶜ, v.pmf h = 1 - β := by
    have h := Finset.sum_add_sum_compl E v.pmf
    rw [v.sum_one] at h
    linarith
  have hαc : ∑ h ∈ Eᶜ, r.pmf h = 1 - α := by
    have h := Finset.sum_add_sum_compl E r.pmf
    rw [r.sum_one] at h
    linarith
  have hpart : ∀ (S : Finset H), 0 < ∑ h ∈ S, r.pmf h →
      (if (∑ h ∈ S, v.pmf h) = 0 then 0
        else (∑ h ∈ S, v.pmf h) * Real.log ((∑ h ∈ S, v.pmf h) / (∑ h ∈ S, r.pmf h))) ≤
      ∑ h ∈ S, if v.pmf h = 0 then 0 else v.pmf h * Real.log (v.pmf h / r.pmf h) := by
    intro S hRpos
    let V := ∑ h ∈ S, v.pmf h
    let R := ∑ h ∈ S, r.pmf h
    by_cases hV0 : V = 0
    · have hV0' : (∑ h ∈ S, v.pmf h) = 0 := hV0
      rw [if_pos hV0']
      have hzero : ∀ h ∈ S, v.pmf h = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun h _ => v.nonneg h)).mp hV0'
      have hsum0 : ∑ h ∈ S, (if v.pmf h = 0 then 0 else v.pmf h * Real.log (v.pmf h / r.pmf h)) = 0 :=
        Finset.sum_eq_zero fun h hh => by simp [hzero h hh]
      linarith
    · have hV0' : (∑ h ∈ S, v.pmf h) ≠ 0 := hV0
      rw [if_neg hV0']
      have hVpos : 0 < V := lt_of_le_of_ne (Finset.sum_nonneg fun h _ => v.nonneg h) (Ne.symm hV0)
      have hterm : ∀ h ∈ S,
          v.pmf h * Real.log (V / R) + (v.pmf h - (V / R) * r.pmf h) ≤
          if v.pmf h = 0 then 0 else v.pmf h * Real.log (v.pmf h / r.pmf h) := by
        intro h _
        by_cases hv : v.pmf h = 0
        · simp only [hv, ↓reduceIte, zero_mul, zero_add, zero_sub]
          have : 0 ≤ (V / R) * r.pmf h := mul_nonneg (div_nonneg hVpos.le hRpos.le) (r.nonneg h)
          linarith
        · simp only [hv, ↓reduceIte]
          have hvpos : 0 < v.pmf h := lt_of_le_of_ne (v.nonneg h) (Ne.symm hv)
          have hrpos : 0 < r.pmf h := hsupp h hv
          have hlog := Real.log_le_sub_one_of_pos (show 0 < (r.pmf h * V) / (v.pmf h * R) by positivity)
          have hmul := mul_le_mul_of_nonneg_left hlog hvpos.le
          have hsimp : v.pmf h * ((r.pmf h * V) / (v.pmf h * R) - 1) =
              (V / R) * r.pmf h - v.pmf h := by
            field_simp [ne_of_gt hvpos, ne_of_gt hRpos]
          rw [hsimp] at hmul
          have hlog_eq : Real.log ((r.pmf h * V) / (v.pmf h * R)) =
              Real.log (V / R) - Real.log (v.pmf h / r.pmf h) := by
            rw [Real.log_div (by positivity) (by positivity),
              Real.log_mul (ne_of_gt hrpos) (ne_of_gt hVpos),
              Real.log_mul (ne_of_gt hvpos) (ne_of_gt hRpos),
              Real.log_div (ne_of_gt hVpos) (ne_of_gt hRpos),
              Real.log_div (ne_of_gt hvpos) (ne_of_gt hrpos)]
            ring
          rw [hlog_eq] at hmul
          linarith
      have hsum := Finset.sum_le_sum hterm
      have hlhs : ∑ h ∈ S, (v.pmf h * Real.log (V / R) + (v.pmf h - (V / R) * r.pmf h)) =
          V * Real.log (V / R) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        have hRne : R ≠ 0 := ne_of_gt hRpos
        have hcancel : V - V / R * R = 0 := by rw [div_mul_cancel₀ _ hRne, sub_self]
        change V * Real.log (V / R) + (V - V / R * R) = V * Real.log (V / R)
        rw [hcancel, add_zero]
      rwa [hlhs] at hsum
  have h1 := hpart E hα0
  have h2 := hpart Eᶜ (by rw [hαc]; linarith)
  have hsplit : klNats v r =
      (∑ h ∈ E, if v.pmf h = 0 then 0 else v.pmf h * Real.log (v.pmf h / r.pmf h)) +
      (∑ h ∈ Eᶜ, if v.pmf h = 0 then 0 else v.pmf h * Real.log (v.pmf h / r.pmf h)) :=
    (Finset.sum_add_sum_compl E _).symm
  rw [hsplit]
  unfold binKL
  rw [hβc, hαc] at h2
  have h1β : (1 - β = 0) ↔ (β = 1) := by constructor <;> intro h <;> linarith
  simp only [h1β] at h2
  linarith

/-- Appendix A.2 (left monotonicity): for `0 ≤ β ≤ u < α < 1`, `d_KL(u ‖ α) ≤ d_KL(β ‖ α)`. -/
theorem binKL_mono_left {β u α : ℝ} (hβ0 : 0 ≤ β) (hβu : β ≤ u) (huα : u < α) (hα1 : α < 1) :
    binKL u α ≤ binKL β α := by
  have hα0 : 0 < α := lt_of_le_of_lt (hβ0.trans hβu) huα
  have h1α : 0 < 1 - α := by linarith
  let f : ℝ → ℝ := fun t =>
    t * Real.log t - t * Real.log α + (1 - t) * Real.log (1 - t) - (1 - t) * Real.log (1 - α)
  have hf_eq : ∀ t ∈ Set.Icc (0 : ℝ) α, binKL t α = f t := by
    intro t ht
    unfold binKL f
    have ht1 : t ≠ 1 := ne_of_lt (lt_of_le_of_lt ht.2 hα1)
    have h1t : 0 < 1 - t := by linarith [ht.2]
    simp only [ht1, ↓reduceIte]
    by_cases ht0 : t = 0
    · simp only [ht0, ↓reduceIte, zero_mul, sub_zero, one_mul, Real.log_one, zero_add]
      rw [Real.log_div (by norm_num) (ne_of_gt h1α), Real.log_one]
    · simp only [ht0, ↓reduceIte]
      have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      rw [Real.log_div (ne_of_gt htpos) (ne_of_gt hα0),
        Real.log_div (ne_of_gt h1t) (ne_of_gt h1α)]
      ring
  have hcont : ContinuousOn f (Set.Icc 0 α) := by
    have hc1 : Continuous (fun t : ℝ => t * Real.log t) := Real.continuous_mul_log
    have hc2 : Continuous (fun t : ℝ => (1 - t) * Real.log (1 - t)) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    have hc3 : Continuous (fun t : ℝ => -t * Real.log α - (1 - t) * Real.log (1 - α)) := by fun_prop
    have : f = fun t => t * Real.log t + (1 - t) * Real.log (1 - t) +
        (-t * Real.log α - (1 - t) * Real.log (1 - α)) := by ext t; dsimp only [f]; ring
    rw [this]
    exact ((hc1.add hc2).add hc3).continuousOn
  have hderiv : ∀ t ∈ interior (Set.Icc (0 : ℝ) α),
      HasDerivAt f (Real.log ((t * (1 - α)) / ((1 - t) * α))) t := by
    intro t ht
    rw [interior_Icc] at ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s => s * Real.log s) (Real.log t + 1) t := by
      have h := (hasDerivAt_id' t).mul (Real.hasDerivAt_log (ne_of_gt ht.1))
      have hval : 1 * Real.log t + t * t⁻¹ = Real.log t + 1 := by field_simp [ne_of_gt ht.1]
      rwa [hval] at h
    have hd2 : HasDerivAt (fun s => (1 - s) * Real.log (1 - s)) (-(Real.log (1 - t) + 1)) t := by
      have hsub : HasDerivAt (fun s => 1 - s) (-1) t := (hasDerivAt_id' t).const_sub (1 : ℝ)
      have hlogsub : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t :=
        hsub.log (ne_of_gt h1t)
      have h := hsub.mul hlogsub
      have hval : -1 * Real.log (1 - t) + (1 - t) * (-1 / (1 - t)) = -(Real.log (1 - t) + 1) := by
        field_simp [ne_of_gt h1t]; ring
      rwa [hval] at h
    have hd3 : HasDerivAt (fun s => s * Real.log α) (Real.log α) t := by
      simpa using (hasDerivAt_id' t).mul_const (Real.log α)
    have hd4 : HasDerivAt (fun s => (1 - s) * Real.log (1 - α)) (-Real.log (1 - α)) t := by
      have hsub : HasDerivAt (fun s => 1 - s) (-1) t := (hasDerivAt_id' t).const_sub (1 : ℝ)
      simpa using hsub.mul_const (Real.log (1 - α))
    have htot := ((hd1.sub hd3).add hd2).sub hd4
    have hval : Real.log t + 1 - Real.log α + -(Real.log (1 - t) + 1) - -Real.log (1 - α) =
        Real.log ((t * (1 - α)) / ((1 - t) * α)) := by
      have ht0 : 0 < t := ht.1
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (ne_of_gt ht0) (ne_of_gt h1α),
        Real.log_mul (ne_of_gt h1t) (ne_of_gt hα0)]
      ring
    rwa [hval] at htot
  have hanti : AntitoneOn f (Set.Icc 0 α) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 α) hcont
    · intro t ht; exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t ht).deriv]
      rw [interior_Icc] at ht
      have ht0 : 0 < t := ht.1
      have h1t : 0 < 1 - t := by linarith [ht.2]
      apply Real.log_nonpos (by positivity)
      rw [div_le_one (by positivity)]
      nlinarith [ht.2]
  rw [hf_eq u ⟨hβ0.trans hβu, huα.le⟩, hf_eq β ⟨hβ0, (hβu.trans huα.le)⟩]
  exact hanti ⟨hβ0, hβu.trans huα.le⟩ ⟨hβ0.trans hβu, huα.le⟩ hβu

/-- Appendix A.2 (right monotonicity): for `0 ≤ u < α₁ ≤ α₂ < 1`, `d_KL(u ‖ α₁) ≤ d_KL(u ‖ α₂)`. -/
theorem binKL_mono_right {u α₁ α₂ : ℝ} (hu0 : 0 ≤ u) (huα1 : u < α₁)
    (hα12 : α₁ ≤ α₂) (hα2 : α₂ < 1) :
    binKL u α₁ ≤ binKL u α₂ := by
  have hu1 : u < 1 := lt_trans huα1 (lt_of_le_of_lt hα12 hα2)
  have h1u : 0 < 1 - u := by linarith
  let f : ℝ → ℝ := fun a =>
    (if u = 0 then 0 else u * Real.log u) - u * Real.log a +
    (1 - u) * Real.log (1 - u) - (1 - u) * Real.log (1 - a)
  have hf_eq : ∀ a ∈ Set.Icc α₁ α₂, binKL u a = f a := by
    intro a ha
    have ha0 : 0 < a := lt_of_le_of_lt hu0 (lt_of_lt_of_le huα1 ha.1)
    have h1a : 0 < 1 - a := by linarith [ha.2]
    unfold binKL f
    simp only [ne_of_lt hu1, ↓reduceIte]
    by_cases h0 : u = 0
    · simp only [h0, ↓reduceIte, zero_mul, sub_zero, one_mul, Real.log_one, zero_add]
      rw [Real.log_div (by norm_num) (ne_of_gt h1a), Real.log_one]
    · simp only [h0, ↓reduceIte]
      have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm h0)
      rw [Real.log_div (ne_of_gt hupos) (ne_of_gt ha0),
        Real.log_div (ne_of_gt h1u) (ne_of_gt h1a)]
      ring
  have hderiv : ∀ a ∈ Set.Icc α₁ α₂,
      HasDerivAt f ((a - u) / (a * (1 - a))) a := by
    intro a ha
    have ha0 : 0 < a := lt_of_le_of_lt hu0 (lt_of_lt_of_le huα1 ha.1)
    have h1a : 0 < 1 - a := by linarith [ha.2]
    have hd1 : HasDerivAt (fun s => u * Real.log s) (u / a) a := by
      simpa [div_eq_mul_inv] using (Real.hasDerivAt_log (ne_of_gt ha0)).const_mul u
    have hd2 : HasDerivAt (fun s => (1 - u) * Real.log (1 - s)) ((1 - u) * (-1 / (1 - a))) a := by
      have hsub : HasDerivAt (fun s => 1 - s) (-1) a := (hasDerivAt_id' a).const_sub (1 : ℝ)
      have hlog : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - a)) a :=
        hsub.log (ne_of_gt h1a)
      exact hlog.const_mul (1 - u)
    have htot := (((hasDerivAt_const a (if u = 0 then 0 else u * Real.log u)).sub hd1).add
      (hasDerivAt_const a ((1 - u) * Real.log (1 - u)))).sub hd2
    have hval : 0 - u / a + 0 - (1 - u) * (-1 / (1 - a)) = (a - u) / (a * (1 - a)) := by
      field_simp [ne_of_gt ha0, ne_of_gt h1a]
      ring
    rwa [hval] at htot
  have hcont : ContinuousOn f (Set.Icc α₁ α₂) := fun a ha =>
    (hderiv a ha).continuousAt.continuousWithinAt
  have hmono : MonotoneOn f (Set.Icc α₁ α₂) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc α₁ α₂) hcont
    · intro a ha; exact (hderiv a (interior_subset ha)).differentiableAt.differentiableWithinAt
    · intro a ha
      have ha' := interior_subset ha
      rw [(hderiv a ha').deriv]
      have ha0 : 0 < a := lt_of_le_of_lt hu0 (lt_of_lt_of_le huα1 ha'.1)
      have h1a : 0 < 1 - a := by linarith [ha'.2]
      have hnum : 0 ≤ a - u := by linarith [ha'.1]
      positivity
  rw [hf_eq α₁ ⟨le_rfl, hα12⟩, hf_eq α₂ ⟨hα12, le_rfl⟩]
  exact hmono ⟨le_rfl, hα12⟩ ⟨hα12, le_rfl⟩ hα12

/-- Appendix A.2 (strict Pinsker improvement): for all `γ ∈ (0, 1/2]`,
`2 γ² < d_KL(1/2 - γ ‖ 1/2)`. -/
theorem binKL_half_gt_two_sq {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    2 * γ ^ 2 < binKL (1 / 2 - γ) (1 / 2) := by
  by_cases hhalf : γ = 1 / 2
  · subst hhalf
    rw [show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num, binKL_zero_half]
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  · have hγlt : γ < 1 / 2 := lt_of_le_of_ne hγ1 hhalf
    let g : ℝ → ℝ := fun t =>
      (1 / 2 - t) * Real.log (1 - 2 * t) + (1 / 2 + t) * Real.log (1 + 2 * t) - 2 * t ^ 2
    have hg_eq : ∀ t ∈ Set.Icc (0 : ℝ) γ, binKL (1 / 2 - t) (1 / 2) - 2 * t ^ 2 = g t := by
      intro t ht
      have h1 : 1 / 2 - t ≠ 0 := by linarith [ht.2]
      have h2 : 1 / 2 - t ≠ 1 := by linarith [ht.1]
      unfold binKL g
      simp only [h1, h2, ↓reduceIte]
      have ha : (1 / 2 - t) / (1 / 2 : ℝ) = 1 - 2 * t := by ring
      have hb : (1 - (1 / 2 - t)) / (1 - (1 / 2 : ℝ)) = 1 + 2 * t := by ring
      have hc : 1 - (1 / 2 - t) = 1 / 2 + t := by ring
      rw [ha, hb, hc]
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) γ,
        HasDerivAt g (Real.log ((1 + 2 * t) / (1 - 2 * t)) - 4 * t) t := by
      intro t ht
      have h1m : 0 < 1 - 2 * t := by linarith [ht.2]
      have h1p : 0 < 1 + 2 * t := by linarith [ht.1]
      have ha1 : HasDerivAt (fun s => 1 / 2 - s) (-1) t := (hasDerivAt_id' t).const_sub (1 / 2 : ℝ)
      have ha2 : HasDerivAt (fun s => Real.log (1 - 2 * s)) (-2 / (1 - 2 * t)) t := by
        have hlin : HasDerivAt (fun s => 1 - 2 * s) (-2) t := by
          simpa using ((hasDerivAt_id' t).const_mul 2).const_sub (1 : ℝ)
        exact hlin.log (ne_of_gt h1m)
      have hb1 : HasDerivAt (fun s => 1 / 2 + s) 1 t := (hasDerivAt_id' t).const_add (1 / 2 : ℝ)
      have hb2 : HasDerivAt (fun s => Real.log (1 + 2 * s)) (2 / (1 + 2 * t)) t := by
        have hlin : HasDerivAt (fun s => 1 + 2 * s) 2 t := by
          simpa using ((hasDerivAt_id' t).const_mul 2).const_add (1 : ℝ)
        exact hlin.log (ne_of_gt h1p)
      have hc : HasDerivAt (fun s : ℝ => 2 * s ^ 2) (4 * t) t := by
        have h := (hasDerivAt_pow 2 t).const_mul (2 : ℝ)
        rw [show 2 * ((2 : ℕ) * t ^ (2 - 1)) = 4 * t by norm_num; ring] at h
        exact h
      have htot := ((ha1.mul ha2).add (hb1.mul hb2)).sub hc
      have hval : (-1 * Real.log (1 - 2 * t) + (1 / 2 - t) * (-2 / (1 - 2 * t))) +
          (1 * Real.log (1 + 2 * t) + (1 / 2 + t) * (2 / (1 + 2 * t))) - 4 * t =
          Real.log ((1 + 2 * t) / (1 - 2 * t)) - 4 * t := by
        rw [Real.log_div (ne_of_gt h1p) (ne_of_gt h1m)]
        field_simp [ne_of_gt h1m, ne_of_gt h1p]
        ring
      rwa [hval] at htot
    have hcont : ContinuousOn g (Set.Icc 0 γ) := fun t ht =>
      (hderiv t ht).continuousAt.continuousWithinAt
    have hstrict : StrictMonoOn g (Set.Icc 0 γ) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 γ) hcont
      intro t ht
      rw [(hderiv t (interior_subset ht)).deriv]
      rw [interior_Icc] at ht
      have h2t0 : 0 < 2 * t := by linarith [ht.1]
      have h2t1 : 2 * t < 1 := by linarith [ht.2]
      let φ : ℝ → ℝ := fun s => Real.log ((1 + s) / (1 - s)) - 2 * s
      have hφd : ∀ s ∈ Set.Icc (0 : ℝ) (2 * t),
          HasDerivAt φ (2 * s ^ 2 / ((1 + s) * (1 - s))) s := by
        intro s hs
        have hs1 : 0 < 1 + s := by linarith [hs.1]
        have hs2 : 0 < 1 - s := by linarith [hs.2]
        have hd1 : HasDerivAt (fun r => Real.log (1 + r)) (1 / (1 + s)) s :=
          ((hasDerivAt_id' s).const_add (1 : ℝ)).log (ne_of_gt hs1)
        have hd2 : HasDerivAt (fun r => Real.log (1 - r)) (-1 / (1 - s)) s :=
          ((hasDerivAt_id' s).const_sub (1 : ℝ)).log (ne_of_gt hs2)
        have heq : (fun r => Real.log ((1 + r) / (1 - r))) =ᶠ[𝓝 s]
            fun r => Real.log (1 + r) - Real.log (1 - r) := by
          filter_upwards [Ioo_mem_nhds (show -1 < s by linarith) (show s < 1 by linarith)] with r hr
          exact Real.log_div (ne_of_gt (by linarith [hr.1])) (ne_of_gt (by linarith [hr.2]))
        have hdlog := (hd1.sub hd2).congr_of_eventuallyEq heq
        have hdlin : HasDerivAt (fun r : ℝ => 2 * r) 2 s := by
          simpa using (hasDerivAt_id' s).const_mul (2 : ℝ)
        have htot := hdlog.sub hdlin
        have hval : 1 / (1 + s) - -1 / (1 - s) - 2 = 2 * s ^ 2 / ((1 + s) * (1 - s)) := by
          field_simp [ne_of_gt hs1, ne_of_gt hs2]
          ring
        rwa [hval] at htot
      have hφstrict : StrictMonoOn φ (Set.Icc 0 (2 * t)) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc 0 (2 * t))
          (fun s hs => (hφd s hs).continuousAt.continuousWithinAt)
        intro s hs
        rw [(hφd s (interior_subset hs)).deriv]
        rw [interior_Icc] at hs
        have hs0 : 0 < s := hs.1
        have hs1 : 0 < 1 + s := by linarith [hs.1]
        have hs2 : 0 < 1 - s := by linarith [hs.2]
        positivity
      have h0lt := hφstrict ⟨le_rfl, h2t0.le⟩ ⟨h2t0.le, le_rfl⟩ h2t0
      simp only [φ, add_zero, sub_zero, div_one, Real.log_one, mul_zero] at h0lt
      linarith
    have hg0 : g 0 = 0 := by simp [g]
    have hgt := hstrict ⟨le_rfl, hγ0.le⟩ ⟨hγ0.le, le_rfl⟩ hγ0
    rw [hg0, ← hg_eq γ ⟨hγ0.le, le_rfl⟩] at hgt
    linarith

/-- Convex combination of two probability distributions. -/
def mixDist {H : Type*} [Fintype H] (r v : ProbDist H) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ProbDist H where
  pmf := fun h => (1 - t) * r.pmf h + t * v.pmf h
  nonneg := fun h => add_nonneg (mul_nonneg (by linarith) (r.nonneg h))
    (mul_nonneg ht0 (v.nonneg h))
  sum_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, r.sum_one, v.sum_one]
    ring

lemma feasible_mix {X H : Type*} [Fintype H] {eval : H → X → Bool}
    {p : ProbDist H} {γ : ℝ} {U : Sample X} {r v : ProbDist H}
    (hr : Feasible eval p γ U r) (hv : Feasible eval p γ U v)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Feasible eval p γ U (mixDist r v t ht0 ht1) := by
  refine ⟨?_, ?_⟩
  · intro h hne
    by_contra hnot
    have hr0 : r.pmf h = 0 := by
      by_contra h1; exact hnot (hr.1 h h1)
    have hv0 : v.pmf h = 0 := by
      by_contra h1; exact hnot (hv.1 h h1)
    apply hne
    simp [mixDist, hr0, hv0]
  · intro z
    unfold errorProb mixDist
    have hsplit : (∑ h : H, if eval h z.1 ≠ U.label z then (1 - t) * r.pmf h + t * v.pmf h else 0) =
        (1 - t) * errorProb eval r z.1 (U.label z) + t * errorProb eval v z.1 (U.label z) := by
      unfold errorProb
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro h _
      split_ifs <;> ring
    rw [hsplit]
    have h1 := hr.2 z
    have h2 := hv.2 z
    nlinarith

/-- Existence and uniqueness of the KL-projection minimizer on any nonempty feasible polytope `F_U`. -/
theorem exists_unique_kl_minimizer {X H : Type*} [Fintype H]
    (eval : H → X → Bool) (p : ProbDist H) (γ : ℝ) (U : Sample X)
    (hne : ∃ r : ProbDist H, Feasible eval p γ U r) :
    ∃! r : ProbDist H, Feasible eval p γ U r ∧
      ∀ r' : ProbDist H, Feasible eval p γ U r' → klNats r p ≤ klNats r' p := by
  classical
  let S : Set (H → ℝ) :=
    { f | (∀ h, 0 ≤ f h) ∧ (∑ h : H, f h = 1) ∧
          (∀ h, f h ≠ 0 → 0 < p.pmf h) ∧
          (∀ z : U.points, (∑ h : H, if eval h z.1 ≠ U.label z then f h else 0) ≤ 1 / 2 - γ) }
  let F : (H → ℝ) → ℝ := fun f =>
    ∑ h : H, if p.pmf h = 0 then 0 else f h * Real.log (f h) - f h * Real.log (p.pmf h)
  have hF_eq : ∀ r : ProbDist H, SuppSubset r p → F r.pmf = klNats r p := by
    intro r hsupp
    unfold F klNats
    apply Finset.sum_congr rfl
    intro h _
    by_cases hr : r.pmf h = 0
    · by_cases hp : p.pmf h = 0 <;> simp [hr, hp]
    · have hp_pos : 0 < p.pmf h := hsupp h hr
      have hr_pos : 0 < r.pmf h := lt_of_le_of_ne (r.nonneg h) (Ne.symm hr)
      simp only [ne_of_gt hp_pos, hr, ↓reduceIte]
      rw [Real.log_div (ne_of_gt hr_pos) (ne_of_gt hp_pos)]
      ring
  have hS_sub : S ⊆ Set.pi Set.univ (fun _ : H => Set.Icc (0 : ℝ) 1) := by
    intro f hf h _
    refine ⟨hf.1 h, ?_⟩
    have hle : f h ≤ ∑ h' : H, f h' :=
      Finset.single_le_sum (fun h' _ => hf.1 h') (Finset.mem_univ h)
    linarith [hf.2.1]
  have hS_closed : IsClosed S := by
    have h1 : IsClosed { f : H → ℝ | ∀ h, 0 ≤ f h } := by
      have : { f : H → ℝ | ∀ h, 0 ≤ f h } = ⋂ h : H, { f : H → ℝ | (0 : ℝ) ≤ f h } := by
        ext f; simp
      rw [this]
      exact isClosed_iInter fun h => isClosed_le continuous_const (continuous_apply h)
    have h2 : IsClosed { f : H → ℝ | ∑ h : H, f h = 1 } :=
      isClosed_eq (continuous_sum_finset Finset.univ _ fun h _ => continuous_apply h) continuous_const
    have h3 : IsClosed { f : H → ℝ | ∀ h, f h ≠ 0 → 0 < p.pmf h } := by
      have : { f : H → ℝ | ∀ h, f h ≠ 0 → 0 < p.pmf h } =
          ⋂ h : H, if 0 < p.pmf h then Set.univ else { f : H → ℝ | f h = 0 } := by
        ext f
        simp only [Set.mem_setOf_eq, Set.mem_iInter]
        constructor
        · intro hf h; split_ifs with hp
          · trivial
          · by_contra hne; exact hp (hf h hne)
        · intro hf h hne
          have := hf h
          split_ifs at this with hp
          · exact hp
          · exact (hne this).elim
      rw [this]
      refine isClosed_iInter fun h => ?_
      split_ifs
      · exact isClosed_univ
      · exact isClosed_eq (continuous_apply h) continuous_const
    have h4 : IsClosed { f : H → ℝ | ∀ z : U.points,
        (∑ h : H, if eval h z.1 ≠ U.label z then f h else 0) ≤ 1 / 2 - γ } := by
      have : { f : H → ℝ | ∀ z : U.points,
          (∑ h : H, if eval h z.1 ≠ U.label z then f h else 0) ≤ 1 / 2 - γ } =
          ⋂ z : U.points, { f : H → ℝ |
            (∑ h : H, if eval h z.1 ≠ U.label z then f h else 0) ≤ 1 / 2 - γ } := by
        ext f; simp
      rw [this]
      refine isClosed_iInter fun z => isClosed_le ?_ continuous_const
      refine continuous_sum_finset Finset.univ (fun h (f : H → ℝ) => if eval h z.1 ≠ U.label z then f h else 0) fun h _ => ?_
      by_cases he : eval h z.1 ≠ U.label z
      · exact (continuous_apply h).congr fun f => by simp [he]
      · exact (continuous_const (y := (0 : ℝ))).congr fun f => by simp [he]
    exact h1.inter (h2.inter (h3.inter h4))
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  have hS_ne : S.Nonempty := by
    obtain ⟨r0, hr0⟩ := hne
    exact ⟨r0.pmf, r0.nonneg, r0.sum_one, hr0.1, hr0.2⟩
  have hF_cont : Continuous F :=
    continuous_sum_finset Finset.univ _ fun h _ => by
      by_cases hp : p.pmf h = 0
      · simp only [hp, ↓reduceIte]; exact continuous_const
      · simp only [hp, ↓reduceIte]
        exact (Real.continuous_mul_log.comp (continuous_apply h)).sub
          ((continuous_apply h).mul continuous_const)
  obtain ⟨fstar, hfstar_mem, hfstar_min⟩ := hS_compact.exists_isMinOn hS_ne hF_cont.continuousOn
  let rstar : ProbDist H := ⟨fstar, hfstar_mem.1, hfstar_mem.2.1⟩
  have hrstar_feas : Feasible eval p γ U rstar := ⟨hfstar_mem.2.2.1, hfstar_mem.2.2.2⟩
  have hrstar_min : ∀ r' : ProbDist H, Feasible eval p γ U r' → klNats rstar p ≤ klNats r' p := by
    intro r' hr'
    rw [← hF_eq rstar hrstar_feas.1, ← hF_eq r' hr'.1]
    exact hfstar_min ⟨r'.nonneg, r'.sum_one, hr'.1, hr'.2⟩
  refine ⟨rstar, ⟨hrstar_feas, hrstar_min⟩, ?_⟩
  intro r' ⟨hr'_feas, hr'_min⟩
  by_contra hne_r
  have hne_pmf : ∃ h : H, r'.pmf h ≠ rstar.pmf h := by
    by_contra hall
    push_neg at hall
    apply hne_r
    cases r'
    dsimp only [rstar] at hall ⊢
    congr
    funext h
    exact hall h
  obtain ⟨h0, hh0⟩ := hne_pmf
  have hp0 : 0 < p.pmf h0 := by
    by_cases h1 : r'.pmf h0 = 0
    · have h2 : rstar.pmf h0 ≠ 0 := by intro hz; exact hh0 (h1.trans hz.symm)
      exact hrstar_feas.1 h0 h2
    · exact hr'_feas.1 h0 h1
  let rmid := mixDist rstar r' (1 / 2) (by norm_num) (by norm_num)
  have hmid_feas : Feasible eval p γ U rmid :=
    feasible_mix hrstar_feas hr'_feas (by norm_num) (by norm_num)
  have hmid_lt : F rmid.pmf < (1 / 2 : ℝ) * F rstar.pmf + (1 / 2 : ℝ) * F r'.pmf := by
    unfold F
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_lt_sum
    · intro h _
      by_cases hp : p.pmf h = 0
      · simp [hp]
      · simp only [hp, ↓reduceIte]
        have hconv := Real.strictConvexOn_mul_log.convexOn
        have hle := hconv.2 (Set.mem_Ici.mpr (rstar.nonneg h)) (Set.mem_Ici.mpr (r'.nonneg h))
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at hle
        have hmid_pmf : rmid.pmf h = (1 / 2 : ℝ) * rstar.pmf h + (1 / 2 : ℝ) * r'.pmf h := by
          dsimp only [rmid, mixDist]; ring
        rw [hmid_pmf]
        linarith
    · refine ⟨h0, Finset.mem_univ h0, ?_⟩
      simp only [ne_of_gt hp0, ↓reduceIte]
      have hlt := Real.strictConvexOn_mul_log.2 (Set.mem_Ici.mpr (rstar.nonneg h0))
        (Set.mem_Ici.mpr (r'.nonneg h0)) (Ne.symm hh0)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hlt
      have hmid_pmf : rmid.pmf h0 = (1 / 2 : ℝ) * rstar.pmf h0 + (1 / 2 : ℝ) * r'.pmf h0 := by
        dsimp only [rmid, mixDist]; ring
      rw [hmid_pmf]
      linarith
  have heq_min : klNats rstar p = klNats r' p :=
    le_antisymm (hrstar_min r' hr'_feas) (hr'_min rstar hrstar_feas)
  have hmid_ge : klNats rstar p ≤ klNats rmid p := hrstar_min rmid hmid_feas
  rw [← hF_eq rstar hrstar_feas.1, ← hF_eq r' hr'_feas.1] at heq_min
  rw [← hF_eq rstar hrstar_feas.1, ← hF_eq rmid hmid_feas.1] at hmid_ge
  linarith

/-- Support containment and Csiszár's Pythagorean inequality for the KL-projection minimizer:
if `r` minimizes `D(· ‖ p)` on `F_U` and `v ∈ F_U`, then `supp(v) ⊆ supp(r)` and
`D(v ‖ p) - D(r ‖ p) ≥ D(v ‖ r)`. -/
theorem kl_minimizer_pythagorean {X H : Type*} [Fintype H]
    {eval : H → X → Bool} {p : ProbDist H} {γ : ℝ} {U : Sample X}
    {r v : ProbDist H}
    (hr_feas : Feasible eval p γ U r)
    (hr_min : ∀ r' : ProbDist H, Feasible eval p γ U r' → klNats r p ≤ klNats r' p)
    (hv_feas : Feasible eval p γ U v) :
    SuppSubset v r ∧ klNats v r ≤ klNats v p - klNats r p := by
  classical
  have hdiff_nonneg : ∀ (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1),
      0 ≤ (klNats (mixDist r v t ht0.le ht1) p - klNats r p) / t := by
    intro t ht0 ht1
    have hfeas := feasible_mix hr_feas hv_feas ht0.le ht1
    exact div_nonneg (sub_nonneg.mpr (hr_min _ hfeas)) ht0.le
  let dqTerm (h : H) (t : ℝ) : ℝ :=
    if r.pmf h = 0 then
      if v.pmf h = 0 then 0 else v.pmf h * Real.log (t * v.pmf h / p.pmf h)
    else
      let rt := (1 - t) * r.pmf h + t * v.pmf h
      (rt * Real.log (rt / p.pmf h) - r.pmf h * Real.log (r.pmf h / p.pmf h)) / t
  have hsum_dq : ∀ (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1),
      (klNats (mixDist r v t ht0.le ht1) p - klNats r p) / t = ∑ h : H, dqTerm h t := by
    intro t ht0 ht1
    unfold klNats
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro h _
    dsimp only [dqTerm, mixDist]
    by_cases hr0 : r.pmf h = 0
    · by_cases hv0 : v.pmf h = 0
      · simp [hr0, hv0]
      · have hvpos : 0 < v.pmf h := lt_of_le_of_ne (v.nonneg h) (Ne.symm hv0)
        simp only [hr0, hv0, ↓reduceIte, mul_zero, zero_add, sub_zero]
        have hmul_ne : t * v.pmf h ≠ 0 := ne_of_gt (mul_pos ht0 hvpos)
        simp only [hmul_ne, ↓reduceIte]
        field_simp [ne_of_gt ht0]
    · have hrpos : 0 < r.pmf h := lt_of_le_of_ne (r.nonneg h) (Ne.symm hr0)
      by_cases ht1' : t = 1
      · subst ht1'
        by_cases hv0 : v.pmf h = 0
        · simp [hr0, hv0]
        · simp [hr0, hv0]
      · have hrt_pos : 0 < (1 - t) * r.pmf h + t * v.pmf h :=
          add_pos_of_pos_of_nonneg (mul_pos (by linarith [lt_of_le_of_ne ht1 ht1']) hrpos)
            (mul_nonneg ht0.le (v.nonneg h))
        simp [hr0, ne_of_gt hrt_pos]
  have hlim_pos : ∀ h : H, r.pmf h ≠ 0 →
      Tendsto (dqTerm h) (𝓝[>] 0)
        (nhds ((v.pmf h - r.pmf h) * (1 + Real.log (r.pmf h / p.pmf h)))) := by
    intro h hr0
    have hrpos : 0 < r.pmf h := lt_of_le_of_ne (r.nonneg h) (Ne.symm hr0)
    have hppos : 0 < p.pmf h := hr_feas.1 h hr0
    let φ : ℝ → ℝ := fun t =>
      ((1 - t) * r.pmf h + t * v.pmf h) * Real.log (((1 - t) * r.pmf h + t * v.pmf h) / p.pmf h)
    have hderiv : HasDerivAt φ ((v.pmf h - r.pmf h) * (1 + Real.log (r.pmf h / p.pmf h))) 0 := by
      have hlin : HasDerivAt (fun t => (1 - t) * r.pmf h + t * v.pmf h) (v.pmf h - r.pmf h) 0 := by
        have h1 : HasDerivAt (fun t => (1 - t) * r.pmf h) (-r.pmf h) 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).const_sub (1 : ℝ)).mul_const (r.pmf h)
        have h2 : HasDerivAt (fun t => t * v.pmf h) (v.pmf h) 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (v.pmf h)
        have hadd := h1.add h2
        rw [show -r.pmf h + v.pmf h = v.pmf h - r.pmf h by ring] at hadd
        exact hadd
      have hdiv : HasDerivAt (fun t => ((1 - t) * r.pmf h + t * v.pmf h) / p.pmf h)
          ((v.pmf h - r.pmf h) / p.pmf h) 0 := hlin.div_const (p.pmf h)
      have hval0 : ((1 - (0 : ℝ)) * r.pmf h + 0 * v.pmf h) / p.pmf h = r.pmf h / p.pmf h := by ring
      have hlog : HasDerivAt (fun t => Real.log (((1 - t) * r.pmf h + t * v.pmf h) / p.pmf h))
          (((v.pmf h - r.pmf h) / p.pmf h) / (r.pmf h / p.pmf h)) 0 := by
        have := hdiv.log (by rw [hval0]; exact ne_of_gt (div_pos hrpos hppos))
        rwa [hval0] at this
      have hmul := hlin.mul hlog
      have h0' : (1 - (0 : ℝ)) * r.pmf h + 0 * v.pmf h = r.pmf h := by ring
      have hval : (v.pmf h - r.pmf h) * Real.log (((1 - (0 : ℝ)) * r.pmf h + 0 * v.pmf h) / p.pmf h) +
          ((1 - (0 : ℝ)) * r.pmf h + 0 * v.pmf h) * (((v.pmf h - r.pmf h) / p.pmf h) / (r.pmf h / p.pmf h)) =
          (v.pmf h - r.pmf h) * (1 + Real.log (r.pmf h / p.pmf h)) := by
        rw [h0']
        field_simp [ne_of_gt hrpos, ne_of_gt hppos]
        ring
      rwa [hval] at hmul
    have hslope := hderiv.tendsto_slope_zero_right
    simp only [zero_add] at hslope
    have heq : (fun t => (t)⁻¹ • (φ t - φ 0)) = dqTerm h := by
      ext t
      simp only [smul_eq_mul, dqTerm, hr0, ↓reduceIte, φ, sub_zero, one_mul, zero_mul, add_zero]
      ring
    rwa [heq] at hslope
  -- Step 1: Prove SuppSubset v r by contradiction
  have hsupp : SuppSubset v r := by
    intro h0 hv0
    by_contra hnot
    have hr0 : r.pmf h0 = 0 := le_antisymm (le_of_not_gt hnot) (r.nonneg h0)
    have hvpos : 0 < v.pmf h0 := lt_of_le_of_ne (v.nonneg h0) (Ne.symm hv0)
    have hppos : 0 < p.pmf h0 := hv_feas.1 h0 hv0
    have hpos_bdd : ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (∑ h ∈ Finset.univ.filter (fun h : H => r.pmf h ≠ 0), dqTerm h t) ≤ M := by
      let L := ∑ h ∈ Finset.univ.filter (fun h : H => r.pmf h ≠ 0),
        (v.pmf h - r.pmf h) * (1 + Real.log (r.pmf h / p.pmf h))
      refine ⟨L + 1, ?_⟩
      have hlim_sum : Tendsto (fun t => ∑ h ∈ Finset.univ.filter (fun h : H => r.pmf h ≠ 0), dqTerm h t)
          (𝓝[>] 0) (nhds L) :=
        tendsto_sum_finset _ _ _ fun h hh => hlim_pos h (Finset.mem_filter.mp hh).2
      exact (hlim_sum.eventually (Iio_mem_nhds (by linarith))).mono fun _ h => h.le
    obtain ⟨M, hM⟩ := hpos_bdd
    let δ1 : ℝ := min 1 (Real.exp ((-M - 1) / v.pmf h0) * p.pmf h0 / v.pmf h0)
    have hδ1 : 0 < δ1 := lt_min one_pos (by positivity)
    let badZero := Finset.univ.filter (fun h : H => r.pmf h = 0 ∧ v.pmf h ≠ 0)
    have hzero_le : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ∀ h ∈ badZero, dqTerm h t ≤ 0 := by
      have hall : ∀ h ∈ badZero, ∀ᶠ t in 𝓝[>] (0 : ℝ), dqTerm h t ≤ 0 := by
        intro h hh
        have ⟨hrh, hvh⟩ := (Finset.mem_filter.mp hh).2
        have hvp : 0 < v.pmf h := lt_of_le_of_ne (v.nonneg h) (Ne.symm hvh)
        have hpp : 0 < p.pmf h := hv_feas.1 h hvh
        have hmem : Set.Ioo (0 : ℝ) (p.pmf h / v.pmf h) ∈ 𝓝[>] (0 : ℝ) :=
          Ioo_mem_nhdsGT (div_pos hpp hvp)
        filter_upwards [hmem] with t ht
        simp only [dqTerm, hrh, hvh, ↓reduceIte]
        have hle1 : t * v.pmf h / p.pmf h ≤ 1 := by
          rw [div_le_one hpp]
          exact ((lt_div_iff₀ hvp).mp ht.2).le
        have ht0 : 0 < t := ht.1
        exact mul_nonpos_of_nonneg_of_nonpos hvp.le (Real.log_nonpos (by positivity) hle1)
      exact (eventually_all_finset badZero).mpr hall
    have hh0_lt : ∀ᶠ t in 𝓝[>] (0 : ℝ), dqTerm h0 t < -M := by
      have hmem : Set.Ioo (0 : ℝ) δ1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ1
      filter_upwards [hmem] with t ht
      simp only [dqTerm, hr0, hv0, ↓reduceIte]
      have ht0 : 0 < t := ht.1
      have ht_lt : t < Real.exp ((-M - 1) / v.pmf h0) * p.pmf h0 / v.pmf h0 :=
        lt_of_lt_of_le ht.2 (min_le_right _ _)
      have hratio : t * v.pmf h0 / p.pmf h0 < Real.exp ((-M - 1) / v.pmf h0) := by
        rw [div_lt_iff₀ hppos]
        have := (lt_div_iff₀ hvpos).mp ht_lt
        linarith
      have hlog : Real.log (t * v.pmf h0 / p.pmf h0) < (-M - 1) / v.pmf h0 := by
        have := Real.log_lt_log (by positivity) hratio
        rwa [Real.log_exp] at this
      have hmul := mul_lt_mul_of_pos_left hlog hvpos
      rw [mul_div_cancel₀ _ (ne_of_gt hvpos)] at hmul
      linarith
    have hcomb : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (0 < t ∧ t ≤ 1) ∧
        (∑ h ∈ Finset.univ.filter (fun h : H => r.pmf h ≠ 0), dqTerm h t) ≤ M ∧
        (∀ h ∈ badZero, dqTerm h t ≤ 0) ∧
        dqTerm h0 t < -M := by
      filter_upwards [Ioc_mem_nhdsGT one_pos, hM, hzero_le, hh0_lt] with t ht h1 h2 h3
      exact ⟨ht, h1, h2, h3⟩
    obtain ⟨t, ⟨ht0, ht1⟩, hpos_le, hbad_le, hh0_neg⟩ := hcomb.exists
    have htot_nonneg : 0 ≤ ∑ h : H, dqTerm h t := by
      rw [← hsum_dq t ht0 ht1]
      exact hdiff_nonneg t ht0 ht1
    have hsplit : (∑ h : H, dqTerm h t) =
        (∑ h ∈ Finset.univ.filter (fun h : H => r.pmf h ≠ 0), dqTerm h t) +
        (∑ h ∈ Finset.univ.filter (fun h : H => r.pmf h = 0), dqTerm h t) := by
      have := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset H)
        (fun h => r.pmf h ≠ 0) (fun h => dqTerm h t)).symm
      simpa using this
    have hzero_sum_lt : (∑ h ∈ Finset.univ.filter (fun h : H => r.pmf h = 0), dqTerm h t) < -M := by
      have hh0_in : h0 ∈ Finset.univ.filter (fun h : H => r.pmf h = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0⟩
      have hle_single : (∑ h ∈ Finset.univ.filter (fun h : H => r.pmf h = 0), dqTerm h t) ≤
          dqTerm h0 t := by
        rw [← Finset.add_sum_erase _ _ hh0_in]
        have hrest : ∑ h ∈ (Finset.univ.filter (fun h : H => r.pmf h = 0)).erase h0, dqTerm h t ≤ 0 := by
          apply Finset.sum_nonpos
          intro h hh
          have hrh : r.pmf h = 0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hh)).2
          by_cases hvh : v.pmf h = 0
          · simp [dqTerm, hrh, hvh]
          · exact hbad_le h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrh, hvh⟩)
        linarith
      linarith
    linarith
  -- Step 2: Take the right derivative at t = 0
  refine ⟨hsupp, ?_⟩
  let derivSum := ∑ h : H,
    if r.pmf h = 0 then 0 else (v.pmf h - r.pmf h) * (1 + Real.log (r.pmf h / p.pmf h))
  have hlim_all : Tendsto (fun t => ∑ h : H, dqTerm h t) (𝓝[>] 0) (nhds derivSum) :=
    tendsto_sum_finset Finset.univ _ _ fun h _ => by
      by_cases hr0 : r.pmf h = 0
      · have hv0 : v.pmf h = 0 := by
          by_contra hv; exact not_lt_of_ge (le_of_eq hr0) (hsupp h hv)
        simp only [dqTerm, hr0, hv0, ↓reduceIte]
        exact tendsto_const_nhds
      · simp only [hr0, ↓reduceIte]
        exact hlim_pos h hr0
  have hderiv_nonneg : 0 ≤ derivSum := by
    apply ge_of_tendsto hlim_all
    filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
    rw [← hsum_dq t ht.1 ht.2]
    exact hdiff_nonneg t ht.1 ht.2
  have hsum_vr : (∑ h : H, if r.pmf h = 0 then 0 else (v.pmf h - r.pmf h)) = 0 := by
    have heq : (∑ h : H, if r.pmf h = 0 then 0 else (v.pmf h - r.pmf h)) =
        ∑ h : H, (v.pmf h - r.pmf h) := by
      apply Finset.sum_congr rfl
      intro h _
      by_cases hr0 : r.pmf h = 0
      · have hv0 : v.pmf h = 0 := by
          by_contra hv; exact not_lt_of_ge (le_of_eq hr0) (hsupp h hv)
        simp [hr0, hv0]
      · simp [hr0]
    rw [heq, Finset.sum_sub_distrib, v.sum_one, r.sum_one, sub_self]
  have halg : klNats v p - klNats r p = klNats v r + derivSum := by
    have hsplit : derivSum =
        (∑ h : H, if r.pmf h = 0 then 0 else (v.pmf h - r.pmf h)) +
        (∑ h : H, if r.pmf h = 0 then 0 else (v.pmf h - r.pmf h) * Real.log (r.pmf h / p.pmf h)) := by
      dsimp only [derivSum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro h _
      split_ifs <;> ring
    rw [hsplit, hsum_vr, zero_add]
    unfold klNats
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro h _
    by_cases hr0 : r.pmf h = 0
    · have hv0 : v.pmf h = 0 := by
        by_contra hv; exact not_lt_of_ge (le_of_eq hr0) (hsupp h hv)
      simp [hr0, hv0]
    · have hrpos : 0 < r.pmf h := lt_of_le_of_ne (r.nonneg h) (Ne.symm hr0)
      have hppos : 0 < p.pmf h := hr_feas.1 h hr0
      by_cases hv0 : v.pmf h = 0
      · simp [hr0, hv0]
      · have hvpos : 0 < v.pmf h := lt_of_le_of_ne (v.nonneg h) (Ne.symm hv0)
        simp only [hr0, hv0, ↓reduceIte]
        rw [Real.log_div (ne_of_gt hvpos) (ne_of_gt hppos),
          Real.log_div (ne_of_gt hrpos) (ne_of_gt hppos),
          Real.log_div (ne_of_gt hvpos) (ne_of_gt hrpos)]
        ring
  linarith

/-- Lemma 2 (complete): support containment, Csiszár's Pythagorean inequality, and exact
binary-KL step progress when adding a violated point `z = (x*, y*)` with error `α ≥ 1/2`. -/
theorem kl_projection_step {X H : Type*} [Fintype H]
    (eval : H → X → Bool) (p : ProbDist H) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2)
    (U U' : Sample X) (hsub : Subsample U U')
    (z : U'.points) (hne' : ∃ q : ProbDist H, Feasible eval p γ U' q) :
    let hne : ∃ q : ProbDist H, Feasible eval p γ U q := by
      obtain ⟨q, hq⟩ := hne'
      refine ⟨q, hq.1, fun w => ?_⟩
      have hw := hq.2 ⟨w.1, hsub.1 w.2⟩
      rwa [← hsub.2 w] at hw
    let r := Classical.choose (exists_unique_kl_minimizer eval p γ U hne)
    let v := Classical.choose (exists_unique_kl_minimizer eval p γ U' hne')
    SuppSubset v r ∧
    klNats v r ≤ klNats v p - klNats r p ∧
    (1 / 2 ≤ errorProb eval r z.1 (U'.label z) →
      errorProb eval r z.1 (U'.label z) < 1 ∧
      binKL (1 / 2 - γ) (1 / 2) ≤ klNats v r ∧
      2 * γ ^ 2 < binKL (1 / 2 - γ) (1 / 2) ∧
      binKL (1 / 2 - γ) (1 / 2) ≤ klNats v p - klNats r p) := by
  classical
  dsimp only
  have hne : ∃ q : ProbDist H, Feasible eval p γ U q := by
    obtain ⟨q, hq⟩ := hne'
    refine ⟨q, hq.1, fun w => ?_⟩
    have hw := hq.2 ⟨w.1, hsub.1 w.2⟩
    rwa [← hsub.2 w] at hw
  let r := Classical.choose (exists_unique_kl_minimizer eval p γ U hne)
  let v := Classical.choose (exists_unique_kl_minimizer eval p γ U' hne')
  have hr_spec := (Classical.choose_spec (exists_unique_kl_minimizer eval p γ U hne)).1
  have hv_spec := (Classical.choose_spec (exists_unique_kl_minimizer eval p γ U' hne')).1
  have hv_feas_U : Feasible eval p γ U v := by
    refine ⟨hv_spec.1.1, fun w => ?_⟩
    have hw := hv_spec.1.2 ⟨w.1, hsub.1 w.2⟩
    rwa [← hsub.2 w] at hw
  obtain ⟨hsupp, hpyth⟩ := kl_minimizer_pythagorean hr_spec.1 hr_spec.2 hv_feas_U
  refine ⟨hsupp, hpyth, fun hα_ge => ?_⟩
  let E : Finset H := Finset.univ.filter (fun h => eval h z.1 ≠ U'.label z)
  have hα_eq : errorProb eval r z.1 (U'.label z) = ∑ h ∈ E, r.pmf h := by
    unfold errorProb
    rw [Finset.sum_filter]
  have hβ_eq : errorProb eval v z.1 (U'.label z) = ∑ h ∈ E, v.pmf h := by
    unfold errorProb
    rw [Finset.sum_filter]
  let α := ∑ h ∈ E, r.pmf h
  let β := ∑ h ∈ E, v.pmf h
  have hα_ge' : 1 / 2 ≤ α := by dsimp only [α]; rw [← hα_eq]; exact hα_ge
  have hβ_le : β ≤ 1 / 2 - γ := by dsimp only [β]; rw [← hβ_eq]; exact hv_spec.1.2 z
  have hβ0 : 0 ≤ β := Finset.sum_nonneg fun h _ => v.nonneg h
  have hα_le1 : α ≤ 1 := by
    have := Finset.sum_le_univ_sum_of_nonneg (s := E) (f := r.pmf) r.nonneg
    rwa [r.sum_one] at this
  have hα_lt1 : α < 1 := by
    by_contra hge
    have hα1 : α = 1 := le_antisymm hα_le1 (le_of_not_gt hge)
    have hcompl_r : ∑ h ∈ Eᶜ, r.pmf h = 0 := by
      have := Finset.sum_add_sum_compl E r.pmf
      rw [r.sum_one] at this
      linarith
    have hcompl_v : ∑ h ∈ Eᶜ, v.pmf h = 0 := by
      apply Finset.sum_eq_zero
      intro h hh
      have hrh0 : r.pmf h = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun h' _ => r.nonneg h')).mp hcompl_r h hh
      by_contra hvh
      exact not_lt_of_ge (le_of_eq hrh0) (hsupp h hvh)
    have hβ1 : β = 1 := by
      have := Finset.sum_add_sum_compl E v.pmf
      rw [v.sum_one] at this
      linarith
    linarith
  have hα0 : 0 < α := by linarith
  have hdp := klNats_ge_binKL hsupp E hα0 hα_lt1
  have hmono1 := binKL_mono_left hβ0 hβ_le (by linarith) hα_lt1
  have hmono2 := binKL_mono_right (u := 1 / 2 - γ) (α₁ := 1 / 2) (α₂ := α)
    (by linarith) (by linarith) hα_ge' hα_lt1
  have hkl_ge : binKL (1 / 2 - γ) (1 / 2) ≤ klNats v r := hmono2.trans (hmono1.trans hdp)
  have hp_strict := binKL_half_gt_two_sq hγ0 hγ1
  exact ⟨by rwa [hα_eq], hkl_ge, hp_strict, hkl_ge.trans hpyth⟩

end InfoTheory.PaperProofs.SampleCompressionSideBits

import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Classical KL–Fisher Identity, Binary-Output SDPI, and Copositive KL-SDPI

Proves:
- **Lemma 1** (`lem:kl-fisher`): `kl_fisher_integral_identity`, `global_mi_of_local_fisher`,
  `local_fisher_of_global_mi`, `global_mi_iff_local_fisher`
- **Lemma 2** (`lem:eta-bin`): `binary_output_kl_sdpi`, `bsc_kl_sdpi`
- **Theorem 1** (`thm:copos-sdpi`): `copositive_kl_sdpi`, `copositive_of_psd_add_nonneg`
-/

open scoped BigOperators
open InfoTheory MeasureTheory
open InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-! ## Interval Integral & Continuity Helpers -/

private lemma intervalIntegrable_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert i s hi ih =>
    have h1 : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      funext x; exact Finset.sum_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma integral_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum' s f (fun j hj => hf j (Finset.mem_insert_of_mem hj)))]
    rw [ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private lemma continuousOn_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (t : Set ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert i s hi ih =>
    have h1 : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      funext x; exact Finset.sum_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-! ## Conditional Distributions and Mutual Information in Nats -/

lemma map_pmf_eq_zero_imp {U V : Type*} [Fintype U] [Fintype V]
    (q : ProbDist U) (f : U → V) {v : V} (hv : (q.map f).pmf v = 0) {u : U} (hfu : f u = v) :
    q.pmf u = 0 := by
  classical
  simp only [ProbDist.map] at hv
  have hle : (if f u = v then q.pmf u else 0) ≤ ∑ a : U, if f a = v then q.pmf a else 0 :=
    Finset.single_le_sum (f := fun a => if f a = v then q.pmf a else 0)
      (fun a _ => by split_ifs; exact q.nonneg a; exact le_rfl) (Finset.mem_univ u)
  simp only [hfu, ↓reduceIte] at hle
  have hsum_eq : (∑ a : U, if f a = v then q.pmf a else 0) = 0 := by
    convert hv
  linarith [q.nonneg u]

/-- Conditional distribution `P_{U | X = x}` when `P.fst.pmf x > 0` (fallback `P.snd`). -/
noncomputable def condDist {X U : Type*} [Fintype X] [Fintype U]
    (P : ProbDist (X × U)) (x : X) : ProbDist U :=
  if hx : 0 < P.fst.pmf x then
    { pmf := fun u => P.pmf (x, u) / P.fst.pmf x
      nonneg := fun u => div_nonneg (P.nonneg (x, u)) hx.le
      sum_one := by
        rw [← Finset.sum_div]
        exact div_self hx.ne' }
  else
    P.snd

lemma absCont_condDist_snd {X U : Type*} [Fintype X] [Fintype U]
    (P : ProbDist (X × U)) (x : X) : AbsCont (condDist P x) P.snd := by
  intro u hu
  unfold condDist
  split_ifs with hx
  · have hxu : P.pmf (x, u) = 0 := by
      have hle : P.pmf (x, u) ≤ ∑ x' : X, P.pmf (x', u) :=
        Finset.single_le_sum (fun x' _ => P.nonneg (x', u)) (Finset.mem_univ x)
      change P.pmf (x, u) ≤ P.snd.pmf u at hle
      linarith [P.nonneg (x, u)]
    simp [hxu]
  · exact hu

private lemma mul_log2_sum_negPLogP {α : Type*} [Fintype α] (f : α → ℝ) :
    Real.log 2 * ∑ a : α, (if f a ≤ 0 then 0 else -f a * (Real.log (f a) / Real.log 2)) =
    ∑ a : α, (if f a ≤ 0 then 0 else -f a * Real.log (f a)) := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  split_ifs
  · simp
  · field_simp [hlog2]

/-- `I(X; U) = ∑_x P_X(x) D_KL(P_{U|X=x} ‖ P_U)` in nats. -/
theorem miNats_eq_sum_klNats {X U : Type*} [Fintype X] [Fintype U]
    (P : ProbDist (X × U)) :
    miNats P = ∑ x : X, P.fst.pmf x * klNats (condDist P x) P.snd := by
  unfold miNats mutualInfo shannonEntropy negPLogP log2
  simp_rw [klNats_eq_sum, Finset.mul_sum]
  rw [mul_sub, mul_add]
  rw [mul_log2_sum_negPLogP P.fst.pmf, mul_log2_sum_negPLogP P.snd.pmf,
      mul_log2_sum_negPLogP P.pmf, Fintype.sum_prod_type]
  have hfst : ∑ x : X, (if P.fst.pmf x ≤ 0 then 0 else -P.fst.pmf x * Real.log (P.fst.pmf x)) =
      ∑ x : X, ∑ u : U, if P.pmf (x, u) ≤ 0 then 0 else -P.pmf (x, u) * Real.log (P.fst.pmf x) := by
    apply Finset.sum_congr rfl; intro x _
    by_cases hx : P.fst.pmf x ≤ 0
    · have hx0 : P.fst.pmf x = 0 := le_antisymm hx (P.fst.nonneg x)
      simp only [hx, ↓reduceIte]; symm
      apply Finset.sum_eq_zero; intro u _
      have hxu0 : P.pmf (x, u) = 0 := by
        have hle : P.pmf (x, u) ≤ P.fst.pmf x :=
          Finset.single_le_sum (fun u' _ => P.nonneg (x, u')) (Finset.mem_univ u)
        linarith [P.nonneg (x, u)]
      simp [hxu0]
    · simp only [hx, ↓reduceIte]
      have hsum : ∑ u : U, (if P.pmf (x, u) ≤ 0 then 0 else -P.pmf (x, u) * Real.log (P.fst.pmf x)) =
          -(∑ u : U, P.pmf (x, u)) * Real.log (P.fst.pmf x) := by
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro u _
        by_cases hxu : P.pmf (x, u) ≤ 0
        · have hxu0 : P.pmf (x, u) = 0 := le_antisymm hxu (P.nonneg (x, u))
          simp [hxu, hxu0]
        · simp [hxu]
      rw [hsum]; rfl
  have hsnd : ∑ u : U, (if P.snd.pmf u ≤ 0 then 0 else -P.snd.pmf u * Real.log (P.snd.pmf u)) =
      ∑ x : X, ∑ u : U, if P.pmf (x, u) ≤ 0 then 0 else -P.pmf (x, u) * Real.log (P.snd.pmf u) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _
    by_cases hu : P.snd.pmf u ≤ 0
    · have hu0 : P.snd.pmf u = 0 := le_antisymm hu (P.snd.nonneg u)
      simp only [hu, ↓reduceIte]; symm
      apply Finset.sum_eq_zero; intro x _
      have hxu0 : P.pmf (x, u) = 0 := by
        have hle : P.pmf (x, u) ≤ P.snd.pmf u :=
          Finset.single_le_sum (fun x' _ => P.nonneg (x', u)) (Finset.mem_univ x)
        linarith [P.nonneg (x, u)]
      simp [hxu0]
    · simp only [hu, ↓reduceIte]
      have hsum : ∑ x : X, (if P.pmf (x, u) ≤ 0 then 0 else -P.pmf (x, u) * Real.log (P.snd.pmf u)) =
          -(∑ x : X, P.pmf (x, u)) * Real.log (P.snd.pmf u) := by
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro x _
        by_cases hxu : P.pmf (x, u) ≤ 0
        · have hxu0 : P.pmf (x, u) = 0 := le_antisymm hxu (P.nonneg (x, u))
          simp [hxu, hxu0]
        · simp [hxu]
      rw [hsum]; rfl
  rw [hfst, hsnd, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro x _
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro u _
  unfold condDist
  by_cases hxu : P.pmf (x, u) ≤ 0
  · have hxu0 : P.pmf (x, u) = 0 := le_antisymm hxu (P.nonneg (x, u))
    by_cases hx : 0 < P.fst.pmf x
    · simp [hxu0, hx]
    · have hx0 : P.fst.pmf x = 0 := le_antisymm (not_lt.mp hx) (P.fst.nonneg x)
      simp [hxu0, hx, hx0]
  · have hxu_pos : 0 < P.pmf (x, u) := lt_of_not_ge hxu
    have hx_pos : 0 < P.fst.pmf x := lt_of_lt_of_le hxu_pos
      (Finset.single_le_sum (fun u' _ => P.nonneg (x, u')) (Finset.mem_univ u))
    have hu_pos : 0 < P.snd.pmf u := lt_of_lt_of_le hxu_pos
      (Finset.single_le_sum (fun x' _ => P.nonneg (x', u)) (Finset.mem_univ x))
    have hdiv_pos : 0 < P.pmf (x, u) / P.fst.pmf x := div_pos hxu_pos hx_pos
    have hnotdiv : ¬ P.pmf (x, u) / P.fst.pmf x ≤ 0 := not_le.mpr hdiv_pos
    simp only [hxu, hx_pos, hnotdiv, ↓reduceIte, ↓reduceDIte]
    rw [Real.log_div hdiv_pos.ne' hu_pos.ne', Real.log_div hxu_pos.ne' hx_pos.ne']
    have hcancel : P.fst.pmf x * (P.pmf (x, u) / P.fst.pmf x) = P.pmf (x, u) :=
      mul_div_cancel₀ _ hx_pos.ne'
    calc
      -P.pmf (x, u) * Real.log (P.fst.pmf x) + -P.pmf (x, u) * Real.log (P.snd.pmf u) -
          -P.pmf (x, u) * Real.log (P.pmf (x, u))
          = P.pmf (x, u) * (Real.log (P.pmf (x, u)) - Real.log (P.fst.pmf x) - Real.log (P.snd.pmf u)) := by ring
      _ = P.fst.pmf x * (P.pmf (x, u) / P.fst.pmf x *
            (Real.log (P.pmf (x, u)) - Real.log (P.fst.pmf x) - Real.log (P.snd.pmf u))) := by
        rw [← mul_assoc, hcancel]

/-! ## Lemma 1: Classical KL–Fisher Integral Identity -/

private lemma ae_ne_one_on_Ioc : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Set.uIoc (0 : ℝ) 1 → s ≠ 1 := by
  have h : ∀ᵐ s ∂(volume : Measure ℝ), s ∉ ({1} : Set ℝ) :=
    compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))
  filter_upwards [h] with s hs _
  exact hs

private lemma kl_fisher_term_ae_zero {q : ℝ} (hq_pos : 0 < q) :
    ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Set.uIoc (0 : ℝ) 1 →
      (if 0 < (1 - s) * q + s * 0 then (1 - s) * (0 - q) ^ 2 / ((1 - s) * q + s * 0) else 0) = q := by
  filter_upwards [ae_ne_one_on_Ioc] with s hs hmem
  have hne1 : s ≠ 1 := hs hmem
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hmem
  have h1s : 0 < 1 - s := by linarith [lt_of_le_of_ne hmem.2 hne1]
  have hpos : 0 < (1 - s) * q + s * 0 := by
    rw [mul_zero, add_zero]; exact mul_pos h1s hq_pos
  simp only [hpos, ↓reduceIte]
  field_simp [h1s.ne', hq_pos.ne']
  ring

private lemma kl_fisher_term_integrable {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hac : q = 0 → p = 0) :
    IntervalIntegrable
      (fun s : ℝ => if 0 < (1 - s) * q + s * p then
        (1 - s) * (p - q) ^ 2 / ((1 - s) * q + s * p) else 0) volume 0 1 := by
  by_cases hq : q = 0
  · have hp : p = 0 := hac hq
    subst hq hp; simp
  · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq)
    by_cases hp : p = 0
    · subst hp
      refine ⟨?_, ?_⟩
      · refine (integrableOn_const (C := q) (hs := measure_Ioc_lt_top.ne)).congr_fun_ae ?_
        change ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) 1), _
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [kl_fisher_term_ae_zero hq_pos] with s hs hmem
        exact (hs (by rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact hmem)).symm
      · simp [Set.Ioc_eq_empty_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
      apply ContinuousOn.intervalIntegrable
      have hps_pos : ∀ s ∈ Set.uIcc (0 : ℝ) 1, 0 < (1 - s) * q + s * p := by
        intro s hs
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
        by_cases hs0 : s = 0
        · subst hs0; linarith
        · have : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
          have : 0 ≤ (1 - s) * q := mul_nonneg (by linarith [hs.2]) hq_pos.le
          linarith [mul_pos ‹0 < s› hp_pos]
      have hnum_cont : ContinuousOn (fun s : ℝ => (1 - s) * (p - q) ^ 2) (Set.uIcc 0 1) :=
        (continuousOn_const.sub continuousOn_id).mul continuousOn_const
      have hden_cont : ContinuousOn (fun s : ℝ => (1 - s) * q + s * p) (Set.uIcc 0 1) :=
        ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
          (continuousOn_id.mul continuousOn_const)
      apply ContinuousOn.congr (f := fun s => (1 - s) * (p - q) ^ 2 / ((1 - s) * q + s * p))
      · exact hnum_cont.div hden_cont (fun s hs => (hps_pos s hs).ne')
      · intro s hs; simp [hps_pos s hs]

private lemma kl_fisher_term {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hac : q = 0 → p = 0) :
    (if p ≤ 0 then 0 else p * Real.log (p / q)) - (p - q) =
      ∫ s in (0 : ℝ)..1,
        if 0 < (1 - s) * q + s * p then (1 - s) * (p - q) ^ 2 / ((1 - s) * q + s * p) else 0 := by
  by_cases hq : q = 0
  · have hp : p = 0 := hac hq
    subst hq hp; simp
  · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq)
    by_cases hp : p = 0
    · subst hp
      have hint : ∫ s in (0 : ℝ)..1,
          (if 0 < (1 - s) * q + s * 0 then (1 - s) * (0 - q) ^ 2 / ((1 - s) * q + s * 0) else 0) =
          ∫ _ in (0 : ℝ)..1, q :=
        intervalIntegral.integral_congr_ae (kl_fisher_term_ae_zero hq_pos)
      rw [hint, intervalIntegral.integral_const]
      simp
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
      have hnotp : ¬ p ≤ 0 := not_le.mpr hp_pos
      simp only [hnotp, ↓reduceIte]
      have hps_pos : ∀ s ∈ Set.uIcc (0 : ℝ) 1, 0 < (1 - s) * q + s * p := by
        intro s hs
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
        by_cases hs0 : s = 0
        · subst hs0; linarith
        · have : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
          have : 0 ≤ (1 - s) * q := mul_nonneg (by linarith [hs.2]) hq_pos.le
          linarith [mul_pos ‹0 < s› hp_pos]
      let F : ℝ → ℝ := fun s => -p * Real.log (p / ((1 - s) * q + s * p)) + (1 - s) * (p - q)
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt F
            (if 0 < (1 - s) * q + s * p then (1 - s) * (p - q) ^ 2 / ((1 - s) * q + s * p) else 0) s := by
        intro s hs
        have hpos := hps_pos s hs
        simp only [hpos, ↓reduceIte]
        have h1mt : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := by
          have h : HasDerivAt (fun t : ℝ => (1 : ℝ) + -t) (-1) s := by
            simpa using ((hasDerivAt_id s).neg).const_add (1 : ℝ)
          have heq : (fun t : ℝ => (1 : ℝ) + -t) = (fun t : ℝ => 1 - t) := by
            funext t; ring
          rwa [heq] at h
        have hPs : HasDerivAt (fun t : ℝ => (1 - t) * q + t * p) (p - q) s := by
          have h := (h1mt.mul_const q).fun_add ((hasDerivAt_id s).mul_const p)
          convert h using 1
          · funext t; simp
          · ring
        have hlog : HasDerivAt (fun t : ℝ => Real.log ((1 - t) * q + t * p))
            ((p - q) / ((1 - s) * q + s * p)) s :=
          hPs.log hpos.ne'
        have hF_loc : F =ᶠ[nhds s]
            fun t => p * Real.log ((1 - t) * q + t * p) - p * Real.log p + (1 - t) * (p - q) := by
          have hcont : Continuous (fun t : ℝ => (1 - t) * q + t * p) :=
            ((continuous_const.sub continuous_id).mul continuous_const).add
              (continuous_id.mul continuous_const)
          have hopen : IsOpen { t : ℝ | 0 < (1 - t) * q + t * p } :=
            isOpen_lt continuous_const hcont
          filter_upwards [hopen.mem_nhds hpos] with t ht
          dsimp [F]
          rw [Real.log_div hp_pos.ne' ht.ne']
          ring
        have h1 : HasDerivAt
            (fun t : ℝ => p * Real.log ((1 - t) * q + t * p) - p * Real.log p + (1 - t) * (p - q))
            (p * ((p - q) / ((1 - s) * q + s * p)) - (p - q)) s := by
          have ha := (hlog.const_mul p).sub (hasDerivAt_const s (p * Real.log p))
          have hb := h1mt.mul_const (p - q)
          convert ha.add hb using 1; ring
        have hval : p * ((p - q) / ((1 - s) * q + s * p)) - (p - q) =
            (1 - s) * (p - q) ^ 2 / ((1 - s) * q + s * p) := by
          rw [eq_div_iff hpos.ne', sub_mul, mul_assoc, div_mul_cancel₀ _ hpos.ne']
          ring
        rw [hval] at h1
        exact h1.congr_of_eventuallyEq hF_loc
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (kl_fisher_term_integrable hp0 hq0 hac)
      rw [hint]
      dsimp [F]
      simp [div_self hp_pos.ne']
      ring

/-- **Lemma 1 (Part 1: Classical KL–Fisher Integral Identity).** -/
theorem kl_fisher_integral_identity {U : Type*} [Fintype U]
    (P Q : ProbDist U) (hac : AbsCont P Q) :
    klNats P Q = ∫ s in (0 : ℝ)..1,
      (1 - s) * ∑ u : U,
        let ps := (1 - s) * Q.pmf u + s * P.pmf u
        if 0 < ps then (P.pmf u - Q.pmf u) ^ 2 / ps else 0 := by
  have hsum_v : ∑ u : U, (P.pmf u - Q.pmf u) = 0 := by
    rw [Finset.sum_sub_distrib, P.sum_one, Q.sum_one, sub_self]
  rw [klNats_eq_sum]
  have h1 : (∑ u : U, if P.pmf u ≤ 0 then 0 else P.pmf u * Real.log (P.pmf u / Q.pmf u)) =
      ∑ u : U, ((if P.pmf u ≤ 0 then 0 else P.pmf u * Real.log (P.pmf u / Q.pmf u)) -
        (P.pmf u - Q.pmf u)) := by
    rw [Finset.sum_sub_distrib, hsum_v, sub_zero]
  rw [h1]
  simp_rw [fun u => kl_fisher_term (P.nonneg u) (Q.nonneg u) (hac u)]
  rw [← integral_finset_sum' Finset.univ _
    (fun u _ => kl_fisher_term_integrable (P.nonneg u) (Q.nonneg u) (hac u))]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro u _
  split_ifs <;> ring

/-- Local Fisher information quadratic form `∑_{u : q(u) > 0} v(u)^2 / q(u)`. -/
noncomputable def fisherQuad {U : Type*} [Fintype U] (q v : U → ℝ) : ℝ :=
  ∑ u : U, if 0 < q u then (v u) ^ 2 / q u else 0

/-- Pushforward of a signed vector `v : U → ℝ` through a channel `T : Channel U Y`. -/
def pushVec {U Y : Type*} [Fintype U] [Fintype Y] (T : Channel U Y) (v : U → ℝ) : Y → ℝ :=
  fun y => ∑ u : U, v u * (T u).pmf y

/-- Marginal of a signed vector `v : ((j : Fin K) → U j) → ℝ` on subset `A : Finset (Fin K)`. -/
noncomputable def margVec {K : ℕ} {U : Fin K → Type*} [∀ j, Fintype (U j)]
    (A : Finset (Fin K)) (v : ((j : Fin K) → U j) → ℝ) : ((j : A) → U j.1) → ℝ := by
  classical
  exact fun uA => ∑ u : (j : Fin K) → U j, if restrictTuple A u = uA then v u else 0

/-- Local Fisher inequality for channel `T` and subset family `(F, α)`. -/
def LocalFisherIneq {K : ℕ} {U : Fin K → Type*} [∀ j, Fintype (U j)]
    {Y : Type*} [Fintype Y]
    (T : Channel ((j : Fin K) → U j) Y) (F : Finset (Finset (Fin K))) (α : Finset (Fin K) → ℝ) : Prop :=
  ∀ (q : ProbDist ((j : Fin K) → U j)) (v : ((j : Fin K) → U j) → ℝ),
    (∑ u, v u = 0) → (∀ u, q.pmf u = 0 → v u = 0) →
    fisherQuad (applyChannel T q).pmf (pushVec T v) ≤
      ∑ A ∈ F, α A * fisherQuad (q.map (restrictTuple A)).pmf (margVec A v)

/-- Global mutual-information inequality for channel `T` and subset family `(F, α)`. -/
def GlobalMiIneq {K : ℕ} {U : Fin K → Type*} [∀ j, Fintype (U j)]
    {Y : Type*} [Fintype Y]
    (T : Channel ((j : Fin K) → U j) Y) (F : Finset (Finset (Fin K))) (α : Finset (Fin K) → ℝ) : Prop :=
  ∀ (X : Type) [Fintype X] (P : ProbDist (X × ((j : Fin K) → U j))),
    miNats (jointWithChannel P T) ≤
      ∑ A ∈ F, α A * miNats (P.map (fun xu => (xu.1, restrictTuple A xu.2)))

private lemma kl_fisher_integrand_integrable {U : Type*} [Fintype U]
    (P Q : ProbDist U) (hac : AbsCont P Q) :
    IntervalIntegrable
      (fun s : ℝ => (1 - s) * ∑ u : U,
        let ps := (1 - s) * Q.pmf u + s * P.pmf u
        if 0 < ps then (P.pmf u - Q.pmf u) ^ 2 / ps else 0) volume 0 1 := by
  have h := intervalIntegrable_finset_sum' Finset.univ
    (fun u s => if 0 < (1 - s) * Q.pmf u + s * P.pmf u then
      (1 - s) * (P.pmf u - Q.pmf u) ^ 2 / ((1 - s) * Q.pmf u + s * P.pmf u) else 0)
    (fun u _ => kl_fisher_term_integrable (P.nonneg u) (Q.nonneg u) (hac u))
  have heq : (fun s : ℝ => ∑ u : U, if 0 < (1 - s) * Q.pmf u + s * P.pmf u then
        (1 - s) * (P.pmf u - Q.pmf u) ^ 2 / ((1 - s) * Q.pmf u + s * P.pmf u) else 0) =
      (fun s : ℝ => (1 - s) * ∑ u : U,
        let ps := (1 - s) * Q.pmf u + s * P.pmf u
        if 0 < ps then (P.pmf u - Q.pmf u) ^ 2 / ps else 0) := by
    funext s; dsimp only; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; split_ifs <;> ring
  rw [← heq]; exact h

lemma absCont_applyChannel {U Y : Type*} [Fintype U] [Fintype Y]
    (T : Channel U Y) {P Q : ProbDist U} (hac : AbsCont P Q) :
    AbsCont (applyChannel T P) (applyChannel T Q) := by
  intro y hy
  simp only [applyChannel] at hy ⊢
  apply Finset.sum_eq_zero; intro u _
  have hterm : Q.pmf u * (T u).pmf y = 0 := by
    have hle : Q.pmf u * (T u).pmf y ≤ ∑ u' : U, Q.pmf u' * (T u').pmf y :=
      Finset.single_le_sum (fun u' _ => mul_nonneg (Q.nonneg u') ((T u').nonneg y)) (Finset.mem_univ u)
    linarith [mul_nonneg (Q.nonneg u) ((T u).nonneg y)]
  rcases mul_eq_zero.mp hterm with hq0 | ht0
  · simp [hac u hq0]
  · simp [ht0]

lemma absCont_map' {U V : Type*} [Fintype U] [Fintype V]
    (f : U → V) {P Q : ProbDist U} (hac : AbsCont P Q) :
    AbsCont (P.map f) (Q.map f) := by
  classical
  intro v hv
  simp only [ProbDist.map] at hv ⊢
  apply Finset.sum_eq_zero; intro u _
  split_ifs with hfu
  · have hq0 : Q.pmf u = 0 := by
      have hle : (if f u = v then Q.pmf u else 0) ≤ ∑ u' : U, if f u' = v then Q.pmf u' else 0 :=
        Finset.single_le_sum (f := fun u' => if f u' = v then Q.pmf u' else 0)
          (fun u' _ => by split_ifs; exact Q.nonneg u'; exact le_rfl) (Finset.mem_univ u)
      simp only [hfu, ↓reduceIte] at hle
      linarith [Q.nonneg u]
    exact hac u hq0
  · rfl

/-- **Lemma 1 (Part 2a: Local Fisher implies Global KL-SDPI).** -/
theorem global_kl_of_local_fisher {K : ℕ} {U : Fin K → Type*} [∀ j, Fintype (U j)]
    {Y : Type*} [Fintype Y]
    (T : Channel ((j : Fin K) → U j) Y) (F : Finset (Finset (Fin K))) (α : Finset (Fin K) → ℝ)
    (_hα : ∀ A ∈ F, 0 ≤ α A)
    (hloc : LocalFisherIneq T F α)
    (P Q : ProbDist ((j : Fin K) → U j)) (hac : AbsCont P Q) :
    klNats (applyChannel T P) (applyChannel T Q) ≤
      ∑ A ∈ F, α A * klNats (P.map (restrictTuple A)) (Q.map (restrictTuple A)) := by
  rw [kl_fisher_integral_identity _ _ (absCont_applyChannel T hac)]
  have hR : ∑ A ∈ F, α A * klNats (P.map (restrictTuple A)) (Q.map (restrictTuple A)) =
      ∫ s in (0 : ℝ)..1,
        ∑ A ∈ F, α A * ((1 - s) * ∑ uA,
          let ps := (1 - s) * (Q.map (restrictTuple A)).pmf uA + s * (P.map (restrictTuple A)).pmf uA
          if 0 < ps then ((P.map (restrictTuple A)).pmf uA - (Q.map (restrictTuple A)).pmf uA) ^ 2 / ps
          else 0) := by
    rw [integral_finset_sum' F]
    · apply Finset.sum_congr rfl; intro A _
      rw [kl_fisher_integral_identity _ _ (absCont_map' _ hac), intervalIntegral.integral_const_mul]
    · intro A _
      exact (kl_fisher_integrand_integrable _ _ (absCont_map' _ hac)).const_mul (α A)
  rw [hR]
  apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (kl_fisher_integrand_integrable _ _ (absCont_applyChannel T hac))
    (intervalIntegrable_finset_sum' F _ (fun A _ => (kl_fisher_integrand_integrable _ _ (absCont_map' _ hac)).const_mul (α A)))
  intro s hs
  rcases hs with ⟨hs0, hs1⟩
  let Ps : ProbDist ((j : Fin K) → U j) :=
    { pmf := fun u => (1 - s) * Q.pmf u + s * P.pmf u
      nonneg := fun u => add_nonneg (mul_nonneg (by linarith) (Q.nonneg u)) (mul_nonneg hs0 (P.nonneg u))
      sum_one := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Q.sum_one, P.sum_one]
        ring }
  let v : ((j : Fin K) → U j) → ℝ := fun u => P.pmf u - Q.pmf u
  have hv_sum : ∑ u, v u = 0 := by
    simp only [v, Finset.sum_sub_distrib, P.sum_one, Q.sum_one, sub_self]
  by_cases hs1' : s = 1
  · subst hs1'; simp
  · have h1s : 0 < 1 - s := by linarith [lt_of_le_of_ne hs1 hs1']
    have hv_supp : ∀ u, Ps.pmf u = 0 → v u = 0 := by
      intro u hu
      have h1 : 0 ≤ (1 - s) * Q.pmf u := mul_nonneg h1s.le (Q.nonneg u)
      have h2 : 0 ≤ s * P.pmf u := mul_nonneg hs0 (P.nonneg u)
      have hq0 : Q.pmf u = 0 := by
        have : (1 - s) * Q.pmf u = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left h1s.ne'
      simp [v, hq0, hac u hq0]
    have hloc_s := hloc Ps v hv_sum hv_supp
    have hT_ps : ∀ y, (1 - s) * (applyChannel T Q).pmf y + s * (applyChannel T P).pmf y =
        (applyChannel T Ps).pmf y := fun y => by
      simp only [applyChannel, Ps, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _; ring
    have hT_v : ∀ y, (applyChannel T P).pmf y - (applyChannel T Q).pmf y = pushVec T v y := fun y => by
      simp only [applyChannel, pushVec, v, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro u _; ring
    have hM_ps : ∀ A uA, (1 - s) * (Q.map (restrictTuple A)).pmf uA + s * (P.map (restrictTuple A)).pmf uA =
        (Ps.map (restrictTuple A)).pmf uA := fun A uA => by
      classical
      simp only [ProbDist.map, Ps, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _; split_ifs <;> ring
    have hM_v : ∀ A uA, (P.map (restrictTuple A)).pmf uA - (Q.map (restrictTuple A)).pmf uA =
        margVec A v uA := fun A uA => by
      classical
      simp only [ProbDist.map, margVec, v, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro u _; split_ifs <;> ring
    have hLHS : ((1 - s) * ∑ y : Y,
        let ps := (1 - s) * (applyChannel T Q).pmf y + s * (applyChannel T P).pmf y
        if 0 < ps then ((applyChannel T P).pmf y - (applyChannel T Q).pmf y) ^ 2 / ps else 0) =
        (1 - s) * fisherQuad (applyChannel T Ps).pmf (pushVec T v) := by
      congr 1; apply Finset.sum_congr rfl; intro y _; simp only [hT_ps y, hT_v y]
    have hRHS : (∑ A ∈ F, α A * ((1 - s) * ∑ uA,
        let ps := (1 - s) * (Q.map (restrictTuple A)).pmf uA + s * (P.map (restrictTuple A)).pmf uA
        if 0 < ps then ((P.map (restrictTuple A)).pmf uA - (Q.map (restrictTuple A)).pmf uA) ^ 2 / ps
        else 0)) =
        (1 - s) * ∑ A ∈ F, α A * fisherQuad (Ps.map (restrictTuple A)).pmf (margVec A v) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro A _
      have hsum : (∑ uA,
          let ps := (1 - s) * (Q.map (restrictTuple A)).pmf uA + s * (P.map (restrictTuple A)).pmf uA
          if 0 < ps then ((P.map (restrictTuple A)).pmf uA - (Q.map (restrictTuple A)).pmf uA) ^ 2 / ps
          else 0) = fisherQuad (Ps.map (restrictTuple A)).pmf (margVec A v) := by
        apply Finset.sum_congr rfl; intro uA _; simp only [hM_ps A uA, hM_v A uA]
      rw [hsum]; ring
    rw [hLHS, hRHS]
    exact mul_le_mul_of_nonneg_left hloc_s h1s.le

lemma jointWithChannel_fst {X U Y : Type*} [Fintype X] [Fintype U] [Fintype Y]
    (P : ProbDist (X × U)) (T : Channel U Y) :
    (jointWithChannel P T).fst = P.fst := by
  cases P with | mk pmf hnn hsum =>
  simp only [ProbDist.fst, jointWithChannel]
  congr 1; funext x
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u _
  rw [← Finset.mul_sum, (T u).sum_one, mul_one]

lemma jointWithChannel_snd {X U Y : Type*} [Fintype X] [Fintype U] [Fintype Y]
    (P : ProbDist (X × U)) (T : Channel U Y) :
    (jointWithChannel P T).snd = applyChannel T P.snd := by
  simp only [ProbDist.snd, applyChannel, jointWithChannel]
  congr 1; funext y
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u _
  rw [Finset.sum_mul]

lemma condDist_jointWithChannel {X U Y : Type*} [Fintype X] [Fintype U] [Fintype Y]
    (P : ProbDist (X × U)) (T : Channel U Y) (x : X) :
    condDist (jointWithChannel P T) x = applyChannel T (condDist P x) := by
  simp only [condDist, jointWithChannel_fst, jointWithChannel_snd]
  split_ifs with hx
  · simp only [applyChannel, jointWithChannel]
    congr 1; funext y
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro u _; ring
  · rfl

lemma map_pair_fst {X U V : Type*} [Fintype X] [Fintype U] [Fintype V]
    (P : ProbDist (X × U)) (f : U → V) :
    (P.map (fun xu => (xu.1, f xu.2))).fst = P.fst := by
  classical
  simp only [ProbDist.fst, ProbDist.map]
  congr 1; funext x
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  have h1 : ∀ x' : X, ∑ u : U, ∑ v : V, (if (x', f u) = (x, v) then P.pmf (x', u) else 0) =
      if x' = x then ∑ u : U, P.pmf (x', u) else 0 := by
    intro x'
    by_cases hxx : x' = x
    · subst hxx
      have : ∀ u : U, ∑ v : V, (if (x', f u) = (x', v) then P.pmf (x', u) else 0) = P.pmf (x', u) := by
        intro u
        rw [Finset.sum_eq_single (f u)]
        · simp
        · intro v _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp [this]
    · simp [hxx]
  trans (∑ x' : X, if x' = x then ∑ u : U, P.pmf (x', u) else 0)
  · apply Finset.sum_congr rfl; intro x' _
    rw [← h1 x']
    congr!
  · simp

lemma map_pair_snd {X U V : Type*} [Fintype X] [Fintype U] [Fintype V]
    (P : ProbDist (X × U)) (f : U → V) :
    (P.map (fun xu => (xu.1, f xu.2))).snd = P.snd.map f := by
  classical
  simp only [ProbDist.snd, ProbDist.map]
  congr 1; funext v
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  have h1 : ∀ x : X, ∑ u : U, ∑ x' : X, (if (x, f u) = (x', v) then P.pmf (x, u) else 0) =
      ∑ u : U, if f u = v then P.pmf (x, u) else 0 := by
    intro x; apply Finset.sum_congr rfl; intro u _
    by_cases hfv : f u = v
    · subst hfv
      rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hfv]
  trans (∑ x : X, ∑ u : U, if f u = v then P.pmf (x, u) else 0)
  · apply Finset.sum_congr rfl; intro x _
    rw [← h1 x]
    congr!
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _
    by_cases hfv : f u = v <;> simp [hfv]

lemma condDist_map_pair {X U V : Type*} [Fintype X] [Fintype U] [Fintype V]
    (P : ProbDist (X × U)) (f : U → V) (x : X) :
    condDist (P.map (fun xu => (xu.1, f xu.2))) x = (condDist P x).map f := by
  classical
  simp only [condDist, map_pair_fst, map_pair_snd]
  split_ifs with hx
  · simp only [ProbDist.map]
    congr 1; funext v
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x' : X, ∑ u : U, (if (x', f u) = (x, v) then P.pmf (x', u) else 0) =
        if x' = x then ∑ u : U, (if f u = v then P.pmf (x', u) else 0) else 0 := by
      intro x'; by_cases hxx : x' = x
      · subst hxx; simp
      · simp [hxx]
    trans ((∑ x' : X, if x' = x then ∑ u : U, (if f u = v then P.pmf (x', u) else 0) else 0) / P.fst.pmf x)
    · congr 1; apply Finset.sum_congr rfl; intro x' _; rw [← h1 x']; congr!
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_div]
      apply Finset.sum_congr rfl; intro u _
      by_cases hfv : f u = v
      · simp only [hfv, ↓reduceIte]
      · simp only [hfv, ↓reduceIte, zero_div]
  · rfl

/-- **Lemma 1 (Part 2b: Local Fisher implies Global Mutual-Information SDPI).** -/
theorem global_mi_of_local_fisher {K : ℕ} {U : Fin K → Type*} [∀ j, Fintype (U j)]
    {Y : Type*} [Fintype Y]
    (T : Channel ((j : Fin K) → U j) Y) (F : Finset (Finset (Fin K))) (α : Finset (Fin K) → ℝ)
    (hα : ∀ A ∈ F, 0 ≤ α A)
    (hloc : LocalFisherIneq T F α) :
    GlobalMiIneq T F α := by
  intro X _ P
  rw [miNats_eq_sum_klNats, jointWithChannel_fst, jointWithChannel_snd]
  simp_rw [condDist_jointWithChannel]
  have hR : ∑ A ∈ F, α A * miNats (P.map (fun xu => (xu.1, restrictTuple A xu.2))) =
      ∑ x : X, P.fst.pmf x *
        ∑ A ∈ F, α A * klNats ((condDist P x).map (restrictTuple A)) (P.snd.map (restrictTuple A)) := by
    simp_rw [miNats_eq_sum_klNats, map_pair_fst, map_pair_snd, condDist_map_pair, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro A _; ring
  rw [hR]
  apply Finset.sum_le_sum; intro x _
  exact mul_le_mul_of_nonneg_left
    (global_kl_of_local_fisher T F α hα hloc (condDist P x) P.snd (absCont_condDist_snd P x))
    (P.fst.nonneg x)

private lemma klNats_perturb_tendsto {U : Type*} [Fintype U]
    (q : ProbDist U) (v : U → ℝ) (hv_sum : ∑ u, v u = 0) (hv_supp : ∀ u, q.pmf u = 0 → v u = 0) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      (∀ u, 0 ≤ q.pmf u + ε * v u) ∧
      ∃ (Pε : ProbDist U), Pε.pmf = (fun u => q.pmf u + ε * v u) ∧
        ∀ δ > 0, ∃ ε₁ > 0, ∀ t, 0 < t → t < ε₁ →
          |(∫ s in (0 : ℝ)..1, (1 - s) * ∑ u : U,
            (let ps := q.pmf u + s * t * v u
             if 0 < ps then (v u) ^ 2 / ps else 0)) - (1 / 2) * fisherQuad q.pmf v| < δ := by
  let M : ℝ := 1 + ∑ u : U, |v u|
  have hM : 0 < M := by positivity
  let posSet : Finset U := Finset.univ.filter (fun u => 0 < q.pmf u)
  let qmin : ℝ := if h : posSet.Nonempty then posSet.inf' h (fun u => q.pmf u) else 1
  have hqmin_pos : 0 < qmin := by
    dsimp [qmin]; split_ifs with h
    · rw [Finset.lt_inf'_iff]; intro u hu; exact (Finset.mem_filter.mp hu).2
    · norm_num
  have hqmin_le : ∀ u, 0 < q.pmf u → qmin ≤ q.pmf u := by
    intro u hu
    have hmem : u ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
    dsimp [qmin]; rw [dif_pos ⟨u, hmem⟩]
    exact Finset.inf'_le (fun u => q.pmf u) hmem
  refine ⟨qmin / (2 * M), by positivity, fun ε hε0 hε1 => ?_⟩
  have hnn : ∀ u, 0 ≤ q.pmf u + ε * v u := by
    intro u
    by_cases hqu : q.pmf u = 0
    · simp [hqu, hv_supp u hqu]
    · have hq_pos : 0 < q.pmf u := lt_of_le_of_ne (q.nonneg u) (Ne.symm hqu)
      have hv_le : |v u| ≤ M := by
        have : |v u| ≤ ∑ u' : U, |v u'| :=
          Finset.single_le_sum (fun u' _ => abs_nonneg (v u')) (Finset.mem_univ u)
        linarith
      have hbound : ε * |v u| ≤ qmin / 2 := by
        calc ε * |v u| ≤ (qmin / (2 * M)) * M :=
              mul_le_mul hε1.le hv_le (abs_nonneg _) (by positivity)
          _ = qmin / 2 := by field_simp [hM.ne']
      have h1 : -(ε * |v u|) ≤ ε * v u := by have := neg_abs_le (v u); nlinarith
      linarith [hqmin_le u hq_pos]
  let Pε : ProbDist U :=
    { pmf := fun u => q.pmf u + ε * v u
      nonneg := hnn
      sum_one := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, q.sum_one, hv_sum, mul_zero, add_zero] }
  refine ⟨hnn, Pε, rfl, fun δ hδ => ?_⟩
  let C : ℝ := ∑ u : U, (if 0 < q.pmf u then (v u) ^ 2 / q.pmf u else 0)
  have hC_nn : 0 ≤ C := Finset.sum_nonneg (fun u _ => by split_ifs; positivity; exact le_rfl)
  let ε₁ := min (qmin / (2 * M)) (δ * qmin / (2 * M * (C + 1)))
  refine ⟨ε₁, lt_min (by positivity) (by positivity), fun t ht0 ht1 => ?_⟩
  have ht_a : t < qmin / (2 * M) := lt_of_lt_of_le ht1 (min_le_left _ _)
  have ht_b : t < δ * qmin / (2 * M * (C + 1)) := lt_of_lt_of_le ht1 (min_le_right _ _)
  have hhalf : (1 / 2 : ℝ) * fisherQuad q.pmf v =
      ∫ s in (0 : ℝ)..1, (1 - s) * fisherQuad q.pmf v := by
    rw [intervalIntegral.integral_mul_const]
    have : ∫ s in (0 : ℝ)..1, (1 - s) = 1 / 2 := by
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - s) s := by
        intro s _
        have h1 := hasDerivAt_id s
        have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) s s := by
          have := (hasDerivAt_pow 2 s).div_const 2
          convert this using 1; norm_num
        exact h1.sub h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuousOn_const.sub continuousOn_id).intervalIntegrable)]
      norm_num
    rw [this]
  rw [hhalf]
  have hint1 : IntervalIntegrable (fun s : ℝ => (1 - s) * ∑ u : U,
      if 0 < q.pmf u + s * t * v u then (v u) ^ 2 / (q.pmf u + s * t * v u) else 0) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply (continuousOn_const.sub continuousOn_id).mul
    apply continuousOn_finset_sum' Finset.univ
    intro u _
    by_cases hqu : q.pmf u = 0
    · simp only [hqu, hv_supp u hqu, mul_zero, add_zero, lt_self_iff_false, ↓reduceIte]
      exact continuousOn_const
    · have hq_pos : 0 < q.pmf u := lt_of_le_of_ne (q.nonneg u) (Ne.symm hqu)
      have hps_pos : ∀ s ∈ Set.uIcc (0 : ℝ) 1, 0 < q.pmf u + s * t * v u := by
        intro s hs
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
        have hv_le : |v u| ≤ M := by
          have : |v u| ≤ ∑ u' : U, |v u'| :=
            Finset.single_le_sum (fun u' _ => abs_nonneg (v u')) (Finset.mem_univ u)
          linarith
        have hst : s * t * |v u| ≤ qmin / 2 := by
          calc s * t * |v u| ≤ 1 * (qmin / (2 * M)) * M :=
                mul_le_mul (mul_le_mul hs.2 ht_a.le ht0.le (by norm_num)) hv_le (abs_nonneg _) (by positivity)
            _ = qmin / 2 := by field_simp [hM.ne']
        have : -(s * t * |v u|) ≤ s * t * v u := by
          have := neg_abs_le (v u); have hst0 : 0 ≤ s * t := mul_nonneg hs.1 ht0.le; nlinarith
        linarith [hqmin_le u hq_pos]
      have hden_cont : ContinuousOn (fun s : ℝ => q.pmf u + s * t * v u) (Set.uIcc 0 1) :=
        continuousOn_const.add ((continuousOn_id.mul continuousOn_const).mul continuousOn_const)
      apply ContinuousOn.congr (f := fun s => (v u) ^ 2 / (q.pmf u + s * t * v u))
      · exact continuousOn_const.div hden_cont (fun s hs => (hps_pos s hs).ne')
      · intro s hs; simp [hps_pos s hs]
  have hint2 : IntervalIntegrable (fun s : ℝ => (1 - s) * fisherQuad q.pmf v) volume 0 1 :=
    ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).intervalIntegrable
  have hsub := intervalIntegral.integral_sub hint1 hint2
  have hgoal_eq : (∫ s in (0 : ℝ)..1, (1 - s) * ∑ u : U,
      (let ps := q.pmf u + s * t * v u
       if 0 < ps then (v u) ^ 2 / ps else 0)) -
      ∫ s in (0 : ℝ)..1, (1 - s) * fisherQuad q.pmf v =
      ∫ s in (0 : ℝ)..1,
        ((1 - s) * (∑ u : U, if 0 < q.pmf u + s * t * v u then (v u) ^ 2 / (q.pmf u + s * t * v u) else 0) -
          (1 - s) * fisherQuad q.pmf v) := hsub.symm
  rw [hgoal_eq]
  have hpoint : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      |(1 - s) * (∑ u : U, if 0 < q.pmf u + s * t * v u then (v u) ^ 2 / (q.pmf u + s * t * v u) else 0) -
        (1 - s) * fisherQuad q.pmf v| ≤ (2 * M * t / qmin) * C := by
    intro s hs
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith [hs.2])]
    calc
      (1 - s) * |(∑ u : U, if 0 < q.pmf u + s * t * v u then (v u) ^ 2 / (q.pmf u + s * t * v u) else 0) -
          fisherQuad q.pmf v|
          ≤ 1 * |(∑ u : U, if 0 < q.pmf u + s * t * v u then (v u) ^ 2 / (q.pmf u + s * t * v u) else 0) -
          fisherQuad q.pmf v| :=
        mul_le_mul_of_nonneg_right (by linarith [hs.1]) (abs_nonneg _)
      _ = |∑ u : U, ((if 0 < q.pmf u + s * t * v u then (v u) ^ 2 / (q.pmf u + s * t * v u) else 0) -
          (if 0 < q.pmf u then (v u) ^ 2 / q.pmf u else 0))| := by
        rw [one_mul]; unfold fisherQuad; rw [← Finset.sum_sub_distrib]
      _ ≤ ∑ u : U, |(if 0 < q.pmf u + s * t * v u then (v u) ^ 2 / (q.pmf u + s * t * v u) else 0) -
          (if 0 < q.pmf u then (v u) ^ 2 / q.pmf u else 0)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u : U, (2 * M * t / qmin) * (if 0 < q.pmf u then (v u) ^ 2 / q.pmf u else 0) := by
        apply Finset.sum_le_sum; intro u _
        by_cases hqu : q.pmf u = 0
        · simp [hqu, hv_supp u hqu]
        · have hq_pos : 0 < q.pmf u := lt_of_le_of_ne (q.nonneg u) (Ne.symm hqu)
          have hv_le : |v u| ≤ M := by
            have : |v u| ≤ ∑ u' : U, |v u'| :=
              Finset.single_le_sum (fun u' _ => abs_nonneg (v u')) (Finset.mem_univ u)
            linarith
          have hst : s * t * |v u| ≤ qmin / 2 := by
            calc s * t * |v u| ≤ 1 * (qmin / (2 * M)) * M :=
                  mul_le_mul (mul_le_mul hs.2 ht_a.le ht0.le (by norm_num)) hv_le (abs_nonneg _) (by positivity)
              _ = qmin / 2 := by field_simp [hM.ne']
          have hps_ge : q.pmf u / 2 ≤ q.pmf u + s * t * v u := by
            have : -(s * t * |v u|) ≤ s * t * v u := by
              have := neg_abs_le (v u); have : 0 ≤ s * t := mul_nonneg hs.1 ht0.le; nlinarith
            linarith [hqmin_le u hq_pos]
          have hps_pos : 0 < q.pmf u + s * t * v u := by linarith
          simp only [hps_pos, hq_pos, ↓reduceIte]
          have hdiff : (v u) ^ 2 / (q.pmf u + s * t * v u) - (v u) ^ 2 / q.pmf u =
              -((v u) ^ 2 / q.pmf u) * (s * t * v u / (q.pmf u + s * t * v u)) := by
            rw [div_sub_div _ _ hps_pos.ne' hq_pos.ne', neg_mul, div_mul_div_comm, ← neg_div]
            congr 1 <;> ring
          rw [hdiff, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (v u) ^ 2 / q.pmf u),
              mul_comm ((v u) ^ 2 / q.pmf u)]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [abs_div, abs_of_pos hps_pos, abs_mul, abs_mul, abs_of_nonneg hs.1, abs_of_pos ht0]
          calc
            s * t * |v u| / (q.pmf u + s * t * v u)
                ≤ 1 * t * M / (qmin / 2) := by
              apply div_le_div₀ (by positivity)
              · exact mul_le_mul (mul_le_mul_of_nonneg_right hs.2 ht0.le) hv_le (abs_nonneg _) (by positivity)
              · positivity
              · linarith [hqmin_le u hq_pos]
            _ = 2 * M * t / qmin := by ring
      _ = (2 * M * t / qmin) * C := by rw [← Finset.mul_sum]
  have hnorm : |∫ s in (0 : ℝ)..1,
      ((1 - s) * (∑ u : U, if 0 < q.pmf u + s * t * v u then (v u) ^ 2 / (q.pmf u + s * t * v u) else 0) -
        (1 - s) * fisherQuad q.pmf v)| ≤ (2 * M * t / qmin) * C * |1 - 0| := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s : ℝ => (1 - s) * (∑ u : U, if 0 < q.pmf u + s * t * v u then (v u) ^ 2 / (q.pmf u + s * t * v u) else 0) -
        (1 - s) * fisherQuad q.pmf v)
      (C := (2 * M * t / qmin) * C)
      (fun s hs => by rw [Real.norm_eq_abs]; exact hpoint s (Set.uIoc_subset_uIcc hs))
    rwa [Real.norm_eq_abs] at h1
  have hfinal : (2 * M * t / qmin) * C < δ := by
    have hlt : t * (2 * M * (C + 1)) < δ * qmin := (lt_div_iff₀ (by positivity)).mp ht_b
    have hle : (2 * M * t) * C ≤ t * (2 * M * (C + 1)) := by nlinarith
    have h1 : (2 * M * t) * C / qmin < δ := (div_lt_iff₀ hqmin_pos).mpr (lt_of_le_of_lt hle hlt)
    linarith [show (2 * M * t / qmin) * C = (2 * M * t) * C / qmin by ring]
  have h10 : |(1 : ℝ) - 0| = 1 := by norm_num
  linarith [hnorm, h10]

private lemma klNats_perturb_scale {W : Type*} [Fintype W] (t : ℝ)
    (Q' : ProbDist W) (w : W → ℝ) (P' : ProbDist W)
    (hP' : ∀ y, P'.pmf y = Q'.pmf y + t * w y) (hac' : AbsCont P' Q') :
    klNats P' Q' = t ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * ∑ y : W,
      let ps := Q'.pmf y + s * t * w y
      if 0 < ps then (w y) ^ 2 / ps else 0 := by
  rw [kl_fisher_integral_identity P' Q' hac', ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro s _
  have h1 : ∀ y : W, (1 - s) * Q'.pmf y + s * P'.pmf y = Q'.pmf y + s * t * w y := fun y => by rw [hP' y]; ring
  have h2 : ∀ y : W, (P'.pmf y - Q'.pmf y) ^ 2 = t ^ 2 * (w y) ^ 2 := fun y => by rw [hP' y]; ring
  dsimp only
  simp_rw [h1, h2]; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y _; split_ifs <;> ring

/-- **Lemma 1 (Part 2c: Global Mutual-Information SDPI implies Local Fisher).** -/
theorem local_fisher_of_global_mi {K : ℕ} {U : Fin K → Type*} [∀ j, Fintype (U j)]
    {Y : Type*} [Fintype Y]
    (T : Channel ((j : Fin K) → U j) Y) (F : Finset (Finset (Fin K))) (α : Finset (Fin K) → ℝ)
    (hglob : GlobalMiIneq T F α) :
    LocalFisherIneq T F α := by
  intro q v hv_sum hv_supp
  obtain ⟨ε₀p, hε₀p, hplus⟩ := klNats_perturb_tendsto q v hv_sum hv_supp
  obtain ⟨ε₀m, hε₀m, hminus⟩ := klNats_perturb_tendsto q (fun u => -v u)
    (by simp [hv_sum]) (fun u hu => by simp [hv_supp u hu])
  have hTv_sum : ∑ y, pushVec T v y = 0 := by
    simp only [pushVec]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (T _).sum_one, mul_one, hv_sum]
  have hTv_supp : ∀ y, (applyChannel T q).pmf y = 0 → pushVec T v y = 0 := by
    intro y hy; simp only [applyChannel] at hy; simp only [pushVec]
    apply Finset.sum_eq_zero; intro u _
    have hterm : q.pmf u * (T u).pmf y = 0 := by
      have hle : q.pmf u * (T u).pmf y ≤ ∑ u', q.pmf u' * (T u').pmf y :=
        Finset.single_le_sum (fun u' _ => mul_nonneg (q.nonneg u') ((T u').nonneg y)) (Finset.mem_univ u)
      linarith [mul_nonneg (q.nonneg u) ((T u).nonneg y)]
    rcases mul_eq_zero.mp hterm with hq0 | ht0
    · simp [hv_supp u hq0]
    · simp [ht0]
  obtain ⟨εTp, hεTp, hTplus⟩ := klNats_perturb_tendsto (applyChannel T q) (pushVec T v) hTv_sum hTv_supp
  obtain ⟨εTm, hεTm, hTminus⟩ := klNats_perturb_tendsto (applyChannel T q) (fun y => -pushVec T v y)
    (by simp [hTv_sum]) (fun y hy => by simp [hTv_supp y hy])
  by_contra hlt
  push Not at hlt
  set gap := fisherQuad (applyChannel T q).pmf (pushVec T v) -
    ∑ A ∈ F, α A * fisherQuad (q.map (restrictTuple A)).pmf (margVec A v)
  have hgap : 0 < gap := sub_pos.mpr hlt
  have hSabs_nn : 0 ≤ ∑ A' ∈ F, |α A'| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hMA : ∀ A ∈ F, ∃ εA > 0, ∀ t, 0 < t → t < εA →
      |(∫ s in (0 : ℝ)..1, (1 - s) * ∑ uA,
        (let ps := (q.map (restrictTuple A)).pmf uA + s * t * margVec A v uA
         if 0 < ps then (margVec A v uA) ^ 2 / ps else 0)) -
        (1 / 2) * fisherQuad (q.map (restrictTuple A)).pmf (margVec A v)| <
      gap / (8 * (∑ A' ∈ F, |α A'| + 1)) := by
    intro A _; classical
    have hMv_sum : ∑ uA, margVec A v uA = 0 := by simp only [margVec]; rw [Finset.sum_comm]; simp [hv_sum]
    have hMv_supp : ∀ uA, (q.map (restrictTuple A)).pmf uA = 0 → margVec A v uA = 0 := by
      intro uA huA; simp only [margVec]
      apply Finset.sum_eq_zero; intro u _
      split_ifs with hru
      · exact hv_supp u (map_pmf_eq_zero_imp q (restrictTuple A) huA hru)
      · rfl
    obtain ⟨εM, hεM, hMlim⟩ := klNats_perturb_tendsto (q.map (restrictTuple A)) (margVec A v) hMv_sum hMv_supp
    obtain ⟨_, _, _, hlim⟩ := hMlim (εM / 2) (by positivity) (by linarith)
    exact hlim (gap / (8 * (∑ A' ∈ F, |α A'| + 1))) (by positivity)
  have hMAm : ∀ A ∈ F, ∃ εA > 0, ∀ t, 0 < t → t < εA →
      |(∫ s in (0 : ℝ)..1, (1 - s) * ∑ uA,
        (let ps := (q.map (restrictTuple A)).pmf uA + s * t * (-margVec A v uA)
         if 0 < ps then (-margVec A v uA) ^ 2 / ps else 0)) -
        (1 / 2) * fisherQuad (q.map (restrictTuple A)).pmf (fun uA => -margVec A v uA)| <
      gap / (8 * (∑ A' ∈ F, |α A'| + 1)) := by
    intro A _; classical
    have hMv_sum : ∑ uA, (-margVec A v uA) = 0 := by
      simp only [Finset.sum_neg_distrib, margVec]; rw [Finset.sum_comm]; simp [hv_sum]
    have hMv_supp : ∀ uA, (q.map (restrictTuple A)).pmf uA = 0 → -margVec A v uA = 0 := by
      intro uA huA; simp only [neg_eq_zero, margVec]
      apply Finset.sum_eq_zero; intro u _
      split_ifs with hru
      · exact hv_supp u (map_pmf_eq_zero_imp q (restrictTuple A) huA hru)
      · rfl
    obtain ⟨εM, hεM, hMlim⟩ := klNats_perturb_tendsto (q.map (restrictTuple A)) (fun uA => -margVec A v uA) hMv_sum hMv_supp
    obtain ⟨_, _, _, hlim⟩ := hMlim (εM / 2) (by positivity) (by linarith)
    exact hlim (gap / (8 * (∑ A' ∈ F, |α A'| + 1))) (by positivity)
  obtain ⟨_, _, _, hTlimP⟩ := hTplus (εTp / 2) (by positivity) (by linarith)
  obtain ⟨_, _, _, hTlimM⟩ := hTminus (εTm / 2) (by positivity) (by linarith)
  obtain ⟨ε₁, hε₁, hT1⟩ := hTlimP (gap / 8) (by positivity)
  obtain ⟨ε₂, hε₂, hT2⟩ := hTlimM (gap / 8) (by positivity)
  classical
  choose fεp hfεp_pos hfεp using hMA
  choose fεm hfεm_pos hfεm using hMAm
  let εMinM : ℝ :=
    if hF : F.Nonempty then
      F.attach.inf' (by obtain ⟨A, hA⟩ := hF; exact ⟨⟨A, hA⟩, Finset.mem_attach _ _⟩)
        (fun A => min (fεp A.1 A.2) (fεm A.1 A.2))
    else 1
  have hεMinM_pos : 0 < εMinM := by
    dsimp [εMinM]; split_ifs with hF
    · rw [Finset.lt_inf'_iff]; intro A _; exact lt_min (hfεp_pos A.1 A.2) (hfεm_pos A.1 A.2)
    · norm_num
  let m0 := min (min ε₀p ε₀m) (min (min ε₁ ε₂) εMinM)
  have hm0_pos : 0 < m0 := lt_min (lt_min hε₀p hε₀m) (lt_min (lt_min hε₁ hε₂) hεMinM_pos)
  let t : ℝ := m0 / 2
  have ht_pos : 0 < t := by dsimp [t]; linarith
  have ht_lt_m0 : t < m0 := by dsimp [t]; linarith
  have ht_lt_p : t < ε₀p := lt_of_lt_of_le ht_lt_m0 ((min_le_left _ _).trans (min_le_left _ _))
  have ht_lt_m : t < ε₀m := lt_of_lt_of_le ht_lt_m0 ((min_le_left _ _).trans (min_le_right _ _))
  have ht_lt_1 : t < ε₁ := lt_of_lt_of_le ht_lt_m0 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have ht_lt_2 : t < ε₂ := lt_of_lt_of_le ht_lt_m0 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have ht_lt_M : ∀ A (hA : A ∈ F), t < fεp A hA ∧ t < fεm A hA := by
    intro A hA
    have h1 : t < εMinM := lt_of_lt_of_le ht_lt_m0 ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : εMinM ≤ min (fεp A hA) (fεm A hA) := by
      dsimp [εMinM]; rw [dif_pos ⟨A, hA⟩]
      exact Finset.inf'_le (fun B : {x // x ∈ F} => min (fεp B.1 B.2) (fεm B.1 B.2)) (Finset.mem_attach _ ⟨A, hA⟩)
    have h3 : t < min (fεp A hA) (fεm A hA) := lt_of_lt_of_le h1 h2
    exact ⟨lt_of_lt_of_le h3 (min_le_left _ _), lt_of_lt_of_le h3 (min_le_right _ _)⟩
  obtain ⟨_, Pplus, hPplus_pmf, _⟩ := hplus t ht_pos ht_lt_p
  obtain ⟨_, Pminus, hPminus_pmf, _⟩ := hminus t ht_pos ht_lt_m
  let P : ProbDist (Bool × ((j : Fin K) → U j)) :=
    { pmf := fun xu => (1 / 2 : ℝ) * (if xu.1 then Pplus.pmf xu.2 else Pminus.pmf xu.2)
      nonneg := fun xu => mul_nonneg (by norm_num) (by split_ifs; exact Pplus.nonneg _; exact Pminus.nonneg _)
      sum_one := by
        rw [Fintype.sum_prod_type, Fintype.univ_bool]
        simp only [Finset.sum_insert, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
          Finset.sum_singleton, ↓reduceIte, Bool.false_eq_true]
        rw [← Finset.mul_sum, ← Finset.mul_sum, Pplus.sum_one, Pminus.sum_one]; norm_num }
  have hPfst : ∀ b : Bool, P.fst.pmf b = 1 / 2 := by
    intro b; cases b <;> simp [ProbDist.fst, P, ← Finset.mul_sum, Pplus.sum_one, Pminus.sum_one]
  have hPsnd : P.snd = q := by
    cases q with | mk qpmf hqnn hqsum =>
    simp only [ProbDist.snd, P]; congr 1; funext u
    rw [Fintype.univ_bool]
    simp only [Finset.sum_insert, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
      Finset.sum_singleton, ↓reduceIte, Bool.false_eq_true, hPplus_pmf, hPminus_pmf]
    ring
  have hPcond_t : condDist P true = Pplus := by
    simp only [condDist, hPfst true]
    simp only [one_div, inv_pos, Nat.ofNat_pos, ↓reduceDIte]
    cases Pplus with | mk pmf nn sum => congr 1; funext u; simp [P]; ring
  have hPcond_f : condDist P false = Pminus := by
    simp only [condDist, hPfst false]
    simp only [one_div, inv_pos, Nat.ofNat_pos, ↓reduceDIte]
    cases Pminus with | mk pmf nn sum => congr 1; funext u; simp [P]; ring
  have hLHS_eq : miNats (jointWithChannel P T) =
      (1 / 2 : ℝ) * (klNats (applyChannel T Pplus) (applyChannel T q) +
        klNats (applyChannel T Pminus) (applyChannel T q)) := by
    rw [miNats_eq_sum_klNats, jointWithChannel_fst, jointWithChannel_snd, hPsnd, Fintype.univ_bool]
    simp only [Finset.sum_insert, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
      Finset.sum_singleton, hPfst, condDist_jointWithChannel, hPcond_t, hPcond_f]; ring
  have hTPp : ∀ y, (applyChannel T Pplus).pmf y = (applyChannel T q).pmf y + t * pushVec T v y := fun y => by
    simp only [applyChannel, pushVec, hPplus_pmf, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _; ring
  have hTPm : ∀ y, (applyChannel T Pminus).pmf y = (applyChannel T q).pmf y + t * (-pushVec T v y) := fun y => by
    simp only [applyChannel, pushVec, hPminus_pmf, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _; ring
  have hacP : AbsCont Pplus q := fun u hu => by
    have h1 := congr_fun hPplus_pmf u; rw [h1, hu, hv_supp u hu]; ring
  have hacM : AbsCont Pminus q := fun u hu => by
    have h1 := congr_fun hPminus_pmf u; rw [h1, hu, hv_supp u hu]; ring
  have hT_low : t ^ 2 * ((1 / 2) * fisherQuad (applyChannel T q).pmf (pushVec T v) - gap / 8) ≤
      miNats (jointWithChannel P T) := by
    have hP1 := klNats_perturb_scale t (applyChannel T q) (pushVec T v) (applyChannel T Pplus) hTPp (absCont_applyChannel T hacP)
    have hP2 := klNats_perturb_scale t (applyChannel T q) (fun y => -pushVec T v y) (applyChannel T Pminus) hTPm (absCont_applyChannel T hacM)
    rw [hLHS_eq, hP1, hP2]
    have h1 := (abs_lt.mp (hT1 t ht_pos ht_lt_1)).1
    have h2 := (abs_lt.mp (hT2 t ht_pos ht_lt_2)).1
    have hfq_neg : fisherQuad (applyChannel T q).pmf (fun y => -pushVec T v y) =
        fisherQuad (applyChannel T q).pmf (pushVec T v) := by
      unfold fisherQuad; apply Finset.sum_congr rfl; intro y _; split_ifs <;> ring
    rw [hfq_neg] at h2
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith
  have hRHS_up : ∑ A ∈ F, α A * miNats (P.map (fun xu => (xu.1, restrictTuple A xu.2))) ≤
      t ^ 2 * ((1 / 2) * (∑ A ∈ F, α A * fisherQuad (q.map (restrictTuple A)).pmf (margVec A v)) + gap / 8) := by
    have hterm_bound : ∀ A (hA : A ∈ F),
        α A * miNats (P.map (fun xu => (xu.1, restrictTuple A xu.2))) ≤
        t ^ 2 * ((1 / 2) * (α A * fisherQuad (q.map (restrictTuple A)).pmf (margVec A v)) +
          |α A| * (gap / (8 * (∑ A' ∈ F, |α A'| + 1)))) := by
      intro A hA
      have hmiA : miNats (P.map (fun xu => (xu.1, restrictTuple A xu.2))) =
          (1 / 2 : ℝ) * (klNats (Pplus.map (restrictTuple A)) (q.map (restrictTuple A)) +
            klNats (Pminus.map (restrictTuple A)) (q.map (restrictTuple A))) := by
        rw [miNats_eq_sum_klNats, map_pair_fst, map_pair_snd, hPsnd, Fintype.univ_bool]
        simp only [Finset.sum_insert, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
          Finset.sum_singleton, hPfst, condDist_map_pair, hPcond_t, hPcond_f]; ring
      have hMp : ∀ uA, (Pplus.map (restrictTuple A)).pmf uA =
          (q.map (restrictTuple A)).pmf uA + t * margVec A v uA := fun uA => by
        simp only [ProbDist.map, margVec, hPplus_pmf, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _; split_ifs <;> ring
      have hMm : ∀ uA, (Pminus.map (restrictTuple A)).pmf uA =
          (q.map (restrictTuple A)).pmf uA + t * (-margVec A v uA) := fun uA => by
        simp only [ProbDist.map, margVec, hPminus_pmf, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _; split_ifs <;> ring
      have hMp1 := klNats_perturb_scale t (q.map (restrictTuple A)) (margVec A v) (Pplus.map (restrictTuple A)) hMp (absCont_map' _ hacP)
      have hMm1 := klNats_perturb_scale t (q.map (restrictTuple A)) (fun uA => -margVec A v uA) (Pminus.map (restrictTuple A)) hMm (absCont_map' _ hacM)
      rw [hmiA, hMp1, hMm1]
      have h1 := hfεp A hA t ht_pos (ht_lt_M A hA).1
      have h2 := hfεm A hA t ht_pos (ht_lt_M A hA).2
      have hfq_neg : fisherQuad (q.map (restrictTuple A)).pmf (fun uA => -margVec A v uA) =
          fisherQuad (q.map (restrictTuple A)).pmf (margVec A v) := by
        unfold fisherQuad; apply Finset.sum_congr rfl; intro uA _; split_ifs <;> ring
      rw [hfq_neg] at h2
      set δA := gap / (8 * (∑ A' ∈ F, |α A'| + 1))
      set Ip := ∫ s in (0 : ℝ)..1, (1 - s) * ∑ uA,
        let ps := (q.map (restrictTuple A)).pmf uA + s * t * margVec A v uA
        if 0 < ps then (margVec A v uA) ^ 2 / ps else 0
      set Im := ∫ s in (0 : ℝ)..1, (1 - s) * ∑ uA,
        let ps := (q.map (restrictTuple A)).pmf uA + s * t * (-margVec A v uA)
        if 0 < ps then (-margVec A v uA) ^ 2 / ps else 0
      set Fq := fisherQuad (q.map (restrictTuple A)).pmf (margVec A v)
      have hdiff : |(1 / 2) * (Ip + Im) - (1 / 2) * Fq| < δA := by
        have h1' := abs_lt.mp h1; have h2' := abs_lt.mp h2
        rw [abs_lt]; constructor <;> linarith
      have hmul_le : α A * ((1 / 2) * (Ip + Im) - (1 / 2) * Fq) ≤ |α A| * δA := by
        calc α A * ((1 / 2) * (Ip + Im) - (1 / 2) * Fq)
            ≤ |α A * ((1 / 2) * (Ip + Im) - (1 / 2) * Fq)| := le_abs_self _
          _ = |α A| * |(1 / 2) * (Ip + Im) - (1 / 2) * Fq| := abs_mul _ _
          _ ≤ |α A| * δA := mul_le_mul_of_nonneg_left hdiff.le (abs_nonneg _)
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      nlinarith
    calc
      ∑ A ∈ F, α A * miNats (P.map (fun xu => (xu.1, restrictTuple A xu.2)))
          ≤ ∑ A ∈ F, t ^ 2 * ((1 / 2) * (α A * fisherQuad (q.map (restrictTuple A)).pmf (margVec A v)) +
              |α A| * (gap / (8 * (∑ A' ∈ F, |α A'| + 1)))) :=
        Finset.sum_le_sum (fun A hA => hterm_bound A hA)
      _ = t ^ 2 * ((1 / 2) * (∑ A ∈ F, α A * fisherQuad (q.map (restrictTuple A)).pmf (margVec A v)) +
            (∑ A ∈ F, |α A|) * (gap / (8 * (∑ A' ∈ F, |α A'| + 1)))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ t ^ 2 * ((1 / 2) * (∑ A ∈ F, α A * fisherQuad (q.map (restrictTuple A)).pmf (margVec A v)) + gap / 8) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
        have hden : 0 < 8 * (∑ A' ∈ F, |α A'| + 1) := by linarith
        have hfrac : (∑ A ∈ F, |α A|) * (gap / (8 * (∑ A' ∈ F, |α A'| + 1))) ≤ gap / 8 := by
          rw [mul_div_assoc', div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 8)]; nlinarith
        linarith
  have hglobP := hglob Bool P
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  have : (1 / 2) * fisherQuad (applyChannel T q).pmf (pushVec T v) - gap / 8 ≤
      (1 / 2) * (∑ A ∈ F, α A * fisherQuad (q.map (restrictTuple A)).pmf (margVec A v)) + gap / 8 :=
    le_of_mul_le_mul_left (hT_low.trans (hglobP.trans hRHS_up)) ht2_pos
  dsimp [gap] at this
  linarith

/-- **Lemma 1 (Part 2: Global Mutual-Information SDPI ↔ Local Fisher Inequality).** -/
theorem global_mi_iff_local_fisher {K : ℕ} {U : Fin K → Type*} [∀ j, Fintype (U j)]
    {Y : Type*} [Fintype Y]
    (T : Channel ((j : Fin K) → U j) Y) (F : Finset (Finset (Fin K))) (α : Finset (Fin K) → ℝ)
    (hα : ∀ A ∈ F, 0 ≤ α A) :
    GlobalMiIneq T F α ↔ LocalFisherIneq T F α :=
  ⟨local_fisher_of_global_mi T F α, global_mi_of_local_fisher T F α hα⟩

/-! ## Lemma 2: Binary-Output KL-SDPI (`η_bin` and `BSC`) -/

/-- Binary-output KL-contraction bound `η_bin(a, b) = (√(b(1-a)) - √(a(1-b)))^2`. -/
noncomputable def etaBin (a b : ℝ) : ℝ :=
  (Real.sqrt (b * (1 - a)) - Real.sqrt (a * (1 - b))) ^ 2

private lemma binary_local_fisher {U : Type*} [Fintype U]
    (L : Channel U Bool) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hL : ∀ u, a ≤ (L u).pmf true ∧ (L u).pmf true ≤ b)
    (q : ProbDist U) (v : U → ℝ) (hv_sum : ∑ u, v u = 0) (hv_supp : ∀ u, q.pmf u = 0 → v u = 0) :
    fisherQuad (applyChannel L q).pmf (pushVec L v) ≤ etaBin a b * fisherQuad q.pmf v := by
  let p : U → ℝ := fun u => (L u).pmf true
  have hp_false : ∀ u, (L u).pmf false = 1 - p u := fun u => by
    have hsum := (L u).sum_one; rw [Fintype.univ_bool] at hsum
    simp only [Finset.sum_insert, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
      Finset.sum_singleton] at hsum; linarith
  let pbar : ℝ := ∑ u, q.pmf u * p u
  have hLq_t : (applyChannel L q).pmf true = pbar := rfl
  have hLq_f : (applyChannel L q).pmf false = 1 - pbar := by
    simp only [applyChannel, hp_false]
    have : ∑ u : U, q.pmf u * (1 - p u) = (∑ u, q.pmf u) - ∑ u, q.pmf u * p u := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro u _; ring
    rw [this, q.sum_one]
  have hLv_f : pushVec L v false = -pushVec L v true := by
    simp only [pushVec, hp_false]
    have : ∑ u : U, v u * (1 - p u) = (∑ u, v u) - ∑ u, v u * p u := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro u _; ring
    rw [this, hv_sum, zero_sub]
  have hfq_nn : 0 ≤ fisherQuad q.pmf v :=
    Finset.sum_nonneg (fun u _ => by split_ifs; positivity; exact le_rfl)
  have heta_nn : 0 ≤ etaBin a b := sq_nonneg _
  by_cases hab_eq : a = b
  · have hLv0 : pushVec L v true = 0 := by
      simp only [pushVec]
      have : ∀ u, p u = a := fun u => le_antisymm ((hL u).2.trans hab_eq.symm.le) (hL u).1
      calc ∑ u, v u * p u = ∑ u, v u * a := Finset.sum_congr rfl (fun u _ => by rw [this u])
        _ = (∑ u, v u) * a := by rw [Finset.sum_mul]
        _ = 0 := by rw [hv_sum, zero_mul]
    have hfq0 : fisherQuad (applyChannel L q).pmf (pushVec L v) = 0 := by
      unfold fisherQuad; rw [Fintype.univ_bool]; simp [hLv_f, hLv0]
    rw [hfq0]; exact mul_nonneg heta_nn hfq_nn
  · have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
    have hpbar_ge : a ≤ pbar := by
      calc a = ∑ u, q.pmf u * a := by rw [← Finset.sum_mul, q.sum_one, one_mul]
        _ ≤ ∑ u, q.pmf u * p u := Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hL u).1 (q.nonneg u))
    have hpbar_le : pbar ≤ b := by
      calc ∑ u, q.pmf u * p u ≤ ∑ u, q.pmf u * b :=
            Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hL u).2 (q.nonneg u))
        _ = b := by rw [← Finset.sum_mul, q.sum_one, one_mul]
    by_cases hpbar0 : pbar ≤ 0 ∨ 1 ≤ pbar
    · have hLv0 : pushVec L v true = 0 := by
        rcases hpbar0 with h0 | h1
        · have hp_zero : ∀ u, 0 < q.pmf u → p u = 0 := by
            intro u hu
            have hle : q.pmf u * p u ≤ pbar :=
              Finset.single_le_sum (fun u' _ => mul_nonneg (q.nonneg u') (by linarith [(hL u').1])) (Finset.mem_univ u)
            have hmul0 : q.pmf u * p u = 0 := by linarith [mul_nonneg hu.le (by linarith [(hL u).1] : 0 ≤ p u)]
            exact (mul_eq_zero.mp hmul0).resolve_left hu.ne'
          simp only [pushVec]; apply Finset.sum_eq_zero; intro u _
          by_cases hqu : q.pmf u = 0
          · simp [hv_supp u hqu]
          · change v u * p u = 0; rw [hp_zero u (lt_of_le_of_ne (q.nonneg u) (Ne.symm hqu)), mul_zero]
        · have hp_one : ∀ u, 0 < q.pmf u → p u = 1 := by
            intro u hu
            have hsum1 : ∑ u', q.pmf u' * (1 - p u') = 0 := by
              have : ∑ u', q.pmf u' * (1 - p u') = 1 - pbar := by
                have := hLq_f; simp only [applyChannel, hp_false] at this; exact this
              linarith
            have hle : q.pmf u * (1 - p u) ≤ ∑ u', q.pmf u' * (1 - p u') :=
              Finset.single_le_sum (fun u' _ => mul_nonneg (q.nonneg u') (by linarith [(hL u').2])) (Finset.mem_univ u)
            have hmul0 : q.pmf u * (1 - p u) = 0 := by linarith [mul_nonneg hu.le (by linarith [(hL u).2] : 0 ≤ 1 - p u)]
            linarith [(mul_eq_zero.mp hmul0).resolve_left hu.ne']
          simp only [pushVec]
          have : ∑ u, v u * p u = ∑ u, v u := by
            apply Finset.sum_congr rfl; intro u _
            by_cases hqu : q.pmf u = 0
            · simp [hv_supp u hqu]
            · simp [hp_one u (lt_of_le_of_ne (q.nonneg u) (Ne.symm hqu))]
          rw [this, hv_sum]
      have hfq0 : fisherQuad (applyChannel L q).pmf (pushVec L v) = 0 := by
        unfold fisherQuad; rw [Fintype.univ_bool]; simp [hLv_f, hLv0]
      rw [hfq0]; exact mul_nonneg heta_nn hfq_nn
    · push Not at hpbar0
      rcases hpbar0 with ⟨hpbar_pos, hpbar_lt1⟩
      have h1pbar_pos : 0 < 1 - pbar := by linarith
      have hLHS : fisherQuad (applyChannel L q).pmf (pushVec L v) =
          (pushVec L v true) ^ 2 / (pbar * (1 - pbar)) := by
        unfold fisherQuad; rw [Fintype.univ_bool]
        simp only [Finset.sum_insert, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
          Finset.sum_singleton, hLq_t, hLq_f, hLv_f, hpbar_pos, h1pbar_pos, ↓reduceIte, neg_sq]
        field_simp [hpbar_pos.ne', h1pbar_pos.ne']; ring
      rw [hLHS]
      let r : U → ℝ := fun u => (p u - a) / (b - a)
      let t : ℝ := (pbar - a) / (b - a)
      have hba : 0 < b - a := by linarith
      have hr01 : ∀ u, 0 ≤ r u ∧ r u ≤ 1 := fun u =>
        ⟨div_nonneg (by linarith [(hL u).1]) hba.le, (div_le_one hba).mpr (by linarith [(hL u).2])⟩
      have hEr : ∑ u, q.pmf u * r u = t := by
        simp only [r, t]
        have h1 : ∑ u, q.pmf u * ((p u - a) / (b - a)) = (∑ u, q.pmf u * (p u - a)) / (b - a) := by
          rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro u _; ring
        rw [h1]
        have h2 : ∑ u, q.pmf u * (p u - a) = pbar - a := by
          have : ∑ u, q.pmf u * (p u - a) = (∑ u, q.pmf u * p u) - (∑ u, q.pmf u) * a := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro u _; ring
          rw [this, q.sum_one, one_mul]
        rw [h2]
      have hLv_eq : pushVec L v true = (b - a) * ∑ u, (r u - t) * v u := by
        simp only [pushVec, r]; rw [Finset.mul_sum]
        have h1 : ∑ u, (b - a) * ((p u - a) / (b - a) - t) * v u =
            (∑ u, v u * p u) - a * (∑ u, v u) - (b - a) * t * (∑ u, v u) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro u _
          have hdiv : (b - a) * ((p u - a) / (b - a)) = p u - a := mul_div_cancel₀ _ hba.ne'
          calc (b - a) * ((p u - a) / (b - a) - t) * v u
              = ((b - a) * ((p u - a) / (b - a)) - (b - a) * t) * v u := by ring
            _ = ((p u - a) - (b - a) * t) * v u := by rw [hdiv]
            _ = v u * p u - a * v u - (b - a) * t * v u := by ring
        have h2 : ∑ u, (b - a) * (((p u - a) / (b - a) - t) * v u) =
            ∑ u, (b - a) * ((p u - a) / (b - a) - t) * v u :=
          Finset.sum_congr rfl (fun u _ => by ring)
        rw [h2, h1, hv_sum]; simp only [mul_zero, sub_zero]; rfl
      have hCS : (∑ u, (r u - t) * v u) ^ 2 ≤ (∑ u, q.pmf u * (r u - t) ^ 2) * fisherQuad q.pmf v := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun u => Real.sqrt (q.pmf u) * (r u - t))
          (fun u => if 0 < q.pmf u then v u / Real.sqrt (q.pmf u) else 0)
        have h1 : ∑ u : U, (Real.sqrt (q.pmf u) * (r u - t)) *
            (if 0 < q.pmf u then v u / Real.sqrt (q.pmf u) else 0) = ∑ u, (r u - t) * v u := by
          apply Finset.sum_congr rfl; intro u _
          by_cases hqu : 0 < q.pmf u
          · simp only [hqu, ↓reduceIte]
            have hsq : Real.sqrt (q.pmf u) ≠ 0 := (Real.sqrt_pos.mpr hqu).ne'
            field_simp [hsq]
          · have hq0 : q.pmf u = 0 := le_antisymm (not_lt.mp hqu) (q.nonneg u)
            simp [hqu, hv_supp u hq0]
        have h2 : ∑ u : U, (Real.sqrt (q.pmf u) * (r u - t)) ^ 2 = ∑ u, q.pmf u * (r u - t) ^ 2 := by
          apply Finset.sum_congr rfl; intro u _; rw [mul_pow, Real.sq_sqrt (q.nonneg u)]
        have h3 : ∑ u : U, (if 0 < q.pmf u then v u / Real.sqrt (q.pmf u) else 0) ^ 2 = fisherQuad q.pmf v := by
          unfold fisherQuad; apply Finset.sum_congr rfl; intro u _
          split_ifs with hqu
          · rw [div_pow, Real.sq_sqrt (q.nonneg u)]
          · simp
        rw [h1, h2, h3] at h; exact h
      have hvar : ∑ u, q.pmf u * (r u - t) ^ 2 ≤ t * (1 - t) := by
        have hsq : ∑ u, q.pmf u * (r u) ^ 2 ≤ ∑ u, q.pmf u * r u := by
          apply Finset.sum_le_sum; intro u _
          apply mul_le_mul_of_nonneg_left _ (q.nonneg u)
          nlinarith [(hr01 u).1, (hr01 u).2]
        have hexp : ∑ u, q.pmf u * (r u - t) ^ 2 = (∑ u, q.pmf u * (r u) ^ 2) - t ^ 2 := by
          have : ∑ u, q.pmf u * (r u - t) ^ 2 =
              (∑ u, q.pmf u * (r u) ^ 2) - 2 * t * (∑ u, q.pmf u * r u) + t ^ 2 * (∑ u, q.pmf u) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro u _; ring
          rw [this, hEr, q.sum_one]; ring
        rw [hexp]; linarith
      have hamgm : (b - a) ^ 2 * (t * (1 - t)) ≤ etaBin a b * (pbar * (1 - pbar)) := by
        have hpbar_t : pbar = a * (1 - t) + b * t := by dsimp [t]; field_simp [hba.ne']; ring
        have h1pbar_t : 1 - pbar = (1 - a) * (1 - t) + (1 - b) * t := by rw [hpbar_t]; ring
        have hS1 : 0 ≤ a * (1 - a) := mul_nonneg ha0 (by linarith)
        have hS2 : 0 ≤ b * (1 - b) := mul_nonneg (by linarith) (by linarith)
        have hS3 : 0 ≤ b * (1 - a) := mul_nonneg (by linarith) (by linarith)
        have hS4 : 0 ≤ a * (1 - b) := mul_nonneg ha0 (by linarith)
        have hident : pbar * (1 - pbar) -
            (Real.sqrt (b * (1 - a)) + Real.sqrt (a * (1 - b))) ^ 2 * (t * (1 - t)) =
            (Real.sqrt (a * (1 - a)) * (1 - t) - Real.sqrt (b * (1 - b)) * t) ^ 2 := by
          have hmul_sq1 : Real.sqrt (b * (1 - a)) * Real.sqrt (a * (1 - b)) =
              Real.sqrt (a * (1 - a)) * Real.sqrt (b * (1 - b)) := by
            rw [← Real.sqrt_mul hS3, ← Real.sqrt_mul hS1]; congr 1; ring
          have h1 : Real.sqrt (b * (1 - a)) ^ 2 = b * (1 - a) := Real.sq_sqrt hS3
          have h2 : Real.sqrt (a * (1 - b)) ^ 2 = a * (1 - b) := Real.sq_sqrt hS4
          have h3 : Real.sqrt (a * (1 - a)) ^ 2 = a * (1 - a) := Real.sq_sqrt hS1
          have h4 : Real.sqrt (b * (1 - b)) ^ 2 = b * (1 - b) := Real.sq_sqrt hS2
          rw [h1pbar_t, hpbar_t]
          calc
            (a * (1 - t) + b * t) * ((1 - a) * (1 - t) + (1 - b) * t) -
                (Real.sqrt (b * (1 - a)) + Real.sqrt (a * (1 - b))) ^ 2 * (t * (1 - t))
                = (a * (1 - a)) * (1 - t) ^ 2 + (b * (1 - b)) * t ^ 2 +
                  (b * (1 - a) + a * (1 - b)) * (t * (1 - t)) -
                  (Real.sqrt (b * (1 - a)) ^ 2 + Real.sqrt (a * (1 - b)) ^ 2 +
                    2 * (Real.sqrt (b * (1 - a)) * Real.sqrt (a * (1 - b)))) * (t * (1 - t)) := by ring
            _ = Real.sqrt (a * (1 - a)) ^ 2 * (1 - t) ^ 2 + Real.sqrt (b * (1 - b)) ^ 2 * t ^ 2 -
                  2 * (Real.sqrt (a * (1 - a)) * Real.sqrt (b * (1 - b))) * (t * (1 - t)) := by
                rw [h1, h2, h3, h4, hmul_sq1]; ring
            _ = (Real.sqrt (a * (1 - a)) * (1 - t) - Real.sqrt (b * (1 - b)) * t) ^ 2 := by ring
        have hge : (Real.sqrt (b * (1 - a)) + Real.sqrt (a * (1 - b))) ^ 2 * (t * (1 - t)) ≤
            pbar * (1 - pbar) := by linarith [sq_nonneg (Real.sqrt (a * (1 - a)) * (1 - t) - Real.sqrt (b * (1 - b)) * t)]
        have h1 : (Real.sqrt (b * (1 - a)) + Real.sqrt (a * (1 - b))) *
            (Real.sqrt (b * (1 - a)) - Real.sqrt (a * (1 - b))) = b - a := by
          calc
            (Real.sqrt (b * (1 - a)) + Real.sqrt (a * (1 - b))) *
                (Real.sqrt (b * (1 - a)) - Real.sqrt (a * (1 - b)))
                = Real.sqrt (b * (1 - a)) ^ 2 - Real.sqrt (a * (1 - b)) ^ 2 := by ring
            _ = b * (1 - a) - a * (1 - b) := by rw [Real.sq_sqrt hS3, Real.sq_sqrt hS4]
            _ = b - a := by ring
        have hba_sq : (b - a) ^ 2 = (Real.sqrt (b * (1 - a)) + Real.sqrt (a * (1 - b))) ^ 2 * etaBin a b := by
          unfold etaBin; rw [← mul_pow, h1]
        rw [hba_sq]
        have : (Real.sqrt (b * (1 - a)) + Real.sqrt (a * (1 - b))) ^ 2 * etaBin a b * (t * (1 - t)) =
            etaBin a b * ((Real.sqrt (b * (1 - a)) + Real.sqrt (a * (1 - b))) ^ 2 * (t * (1 - t))) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left hge heta_nn
      rw [div_le_iff₀ (mul_pos hpbar_pos h1pbar_pos), hLv_eq, mul_pow]
      calc
        (b - a) ^ 2 * (∑ u, (r u - t) * v u) ^ 2
            ≤ (b - a) ^ 2 * ((∑ u, q.pmf u * (r u - t) ^ 2) * fisherQuad q.pmf v) :=
          mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
        _ ≤ (b - a) ^ 2 * ((t * (1 - t)) * fisherQuad q.pmf v) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvar hfq_nn) (sq_nonneg _)
        _ = ((b - a) ^ 2 * (t * (1 - t))) * fisherQuad q.pmf v := by ring
        _ ≤ (etaBin a b * (pbar * (1 - pbar))) * fisherQuad q.pmf v :=
          mul_le_mul_of_nonneg_right hamgm hfq_nn
        _ = etaBin a b * fisherQuad q.pmf v * (pbar * (1 - pbar)) := by ring

/-- **Lemma 2 (Binary-Output KL-SDPI).** -/
theorem binary_output_kl_sdpi {X U : Type*} [Fintype X] [Fintype U]
    (L : Channel U Bool) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hL : ∀ u, a ≤ (L u).pmf true ∧ (L u).pmf true ≤ b)
    (P : ProbDist (X × U)) :
    miNats (jointWithChannel P L) ≤ etaBin a b * miNats P := by
  let e : U ≃ (Fin 1 → U) := (Equiv.funUnique (Fin 1) U).symm
  let L' : Channel (Fin 1 → U) Bool := fun f => L (f 0)
  have hloc : LocalFisherIneq L' {Finset.univ} (fun _ => etaBin a b) := by
    intro q v hv_sum hv_supp
    simp only [Finset.sum_singleton]
    let qU : ProbDist U := q.map (fun f => f 0)
    let vU : U → ℝ := fun u => v (fun _ => u)
    have hqU : ∀ u, qU.pmf u = q.pmf (fun _ => u) := by
      classical
      intro u; simp only [qU, ProbDist.map]
      rw [Finset.sum_eq_single (fun _ : Fin 1 => u)]
      · simp
      · intro f _ hne
        have : f 0 ≠ u := fun h => hne (funext fun j => by fin_cases j; exact h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hvU_sum : ∑ u, vU u = 0 := by
      have h1 : ∑ u, vU u = ∑ f : Fin 1 → U, v f := e.sum_comp v
      exact h1.trans hv_sum
    have hvU_supp : ∀ u, qU.pmf u = 0 → vU u = 0 := fun u hu => by rw [hqU] at hu; exact hv_supp _ hu
    have hbin := binary_local_fisher L ha0 hab hb1 hL qU vU hvU_sum hvU_supp
    have hL1 : applyChannel L' q = applyChannel L qU := by
      simp only [applyChannel, L']; congr 1; funext y
      rw [← e.sum_comp]; apply Finset.sum_congr rfl; intro u _
      have he0 : e u 0 = u := rfl
      have heq : q.pmf (e u) = qU.pmf u := (hqU u).symm
      rw [he0, heq]
    have hL2 : pushVec L' v = pushVec L vU := by
      funext y; simp only [pushVec, L']; rw [← e.sum_comp]
      apply Finset.sum_congr rfl; intro u _; rfl
    have hM1 : fisherQuad (q.map (restrictTuple (Finset.univ : Finset (Fin 1)))).pmf
        (margVec (Finset.univ : Finset (Fin 1)) v) = fisherQuad qU.pmf vU := by
      classical
      let eA : U ≃ ((j : (Finset.univ : Finset (Fin 1))) → U) :=
        { toFun := fun u _ => u
          invFun := fun f => f ⟨0, Finset.mem_univ 0⟩
          left_inv := fun _ => rfl
          right_inv := fun f => by funext ⟨j, hj⟩; fin_cases j; rfl }
      unfold fisherQuad; rw [← eA.sum_comp]
      apply Finset.sum_congr rfl; intro u _
      have hmq : (q.map (restrictTuple (Finset.univ : Finset (Fin 1)))).pmf (eA u) = qU.pmf u := by
        rw [hqU]; simp only [ProbDist.map]
        rw [Finset.sum_eq_single (fun _ : Fin 1 => u)]
        · have : restrictTuple (Finset.univ : Finset (Fin 1)) (fun _ : Fin 1 => u) = eA u := rfl
          simp [this]
        · intro f _ hne
          have : restrictTuple (Finset.univ : Finset (Fin 1)) f ≠ eA u := fun h =>
            hne (funext fun j => by fin_cases j; exact congr_fun h ⟨0, Finset.mem_univ 0⟩)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hmv : margVec (Finset.univ : Finset (Fin 1)) v (eA u) = vU u := by
        simp only [margVec, vU]
        rw [Finset.sum_eq_single (fun _ : Fin 1 => u)]
        · have : restrictTuple (Finset.univ : Finset (Fin 1)) (fun _ : Fin 1 => u) = eA u := rfl
          simp [this]
        · intro f _ hne
          have : restrictTuple (Finset.univ : Finset (Fin 1)) f ≠ eA u := fun h =>
            hne (funext fun j => by fin_cases j; exact congr_fun h ⟨0, Finset.mem_univ 0⟩)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hmq, hmv]
    rw [hL1, hL2, hM1]; exact hbin
  rw [miNats_eq_sum_klNats, miNats_eq_sum_klNats, jointWithChannel_fst, jointWithChannel_snd, Finset.mul_sum]
  simp_rw [condDist_jointWithChannel]
  apply Finset.sum_le_sum; intro x _
  rw [← mul_assoc, mul_comm (etaBin a b), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (P.fst.nonneg x)
  have hkl := global_kl_of_local_fisher L' {Finset.univ} (fun _ => etaBin a b)
    (fun _ _ => sq_nonneg _) hloc ((condDist P x).map e) (P.snd.map e)
    (absCont_map' e (absCont_condDist_snd P x))
  simp only [Finset.sum_singleton] at hkl
  have hmap_L : ∀ (R : ProbDist U), applyChannel L' (R.map e) = applyChannel L R := by
    classical
    intro R; simp only [applyChannel, ProbDist.map, L']; congr 1; funext y
    rw [← e.sum_comp]; apply Finset.sum_congr rfl; intro u _
    have hsum : (∑ a : U, if e a = e u then R.pmf a else 0) = R.pmf u := by
      rw [Finset.sum_eq_single u]
      · simp
      · intro u' _ hne; simp [e.injective.ne hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    congr 1; convert hsum
  have hkl_eq : ∀ (R₁ R₂ : ProbDist U),
      klNats ((R₁.map e).map (restrictTuple (Finset.univ : Finset (Fin 1))))
        ((R₂.map e).map (restrictTuple (Finset.univ : Finset (Fin 1)))) = klNats R₁ R₂ := by
    classical
    intro R₁ R₂
    let eA : U ≃ ((j : (Finset.univ : Finset (Fin 1))) → U) :=
      { toFun := fun u _ => u
        invFun := fun f => f ⟨0, Finset.mem_univ 0⟩
        left_inv := fun _ => rfl
        right_inv := fun f => by funext ⟨j, hj⟩; fin_cases j; rfl }
    have hcomp : ∀ R : ProbDist U, ∀ u : U,
        ((R.map e).map (restrictTuple (Finset.univ : Finset (Fin 1)))).pmf (eA u) = R.pmf u := by
      intro R u
      simp only [ProbDist.map]
      rw [Finset.sum_eq_single (e u)]
      · have : restrictTuple (Finset.univ : Finset (Fin 1)) (e u) = eA u := rfl
        simp only [this, ↓reduceIte]
        rw [Finset.sum_eq_single u]
        · simp
        · intro u' _ hne; simp [e.injective.ne hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro f _ hne
        have : restrictTuple (Finset.univ : Finset (Fin 1)) f ≠ eA u := fun h =>
          hne (funext fun j => by fin_cases j; exact congr_fun h ⟨0, Finset.mem_univ 0⟩)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [klNats_eq_sum, klNats_eq_sum, ← eA.sum_comp]
    apply Finset.sum_congr rfl; intro u _; rw [hcomp R₁ u, hcomp R₂ u]
  rw [hmap_L (condDist P x), hmap_L P.snd, hkl_eq] at hkl
  exact hkl

/-- **Lemma 2 (Corollary: BSC KL-SDPI).** -/
theorem bsc_kl_sdpi {X : Type*} [Fintype X] {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2)
    (P : ProbDist (X × Bool)) :
    miNats (jointWithChannel P (bscChannel d hd0 (by linarith))) ≤ (1 - 2 * d) ^ 2 * miNats P := by
  have hL : ∀ b : Bool, d ≤ (bscChannel d hd0 (by linarith) b).pmf true ∧
      (bscChannel d hd0 (by linarith) b).pmf true ≤ 1 - d := fun b => by
    cases b <;> simp [bscChannel, ProbDist.bernoulli] <;> linarith
  have h := binary_output_kl_sdpi (bscChannel d hd0 (by linarith)) hd0 (by linarith) (by linarith) hL P
  have heta : etaBin d (1 - d) = (1 - 2 * d) ^ 2 := by
    unfold etaBin
    have h1 : (1 - d) * (1 - d) = (1 - d) ^ 2 := by ring
    have h2 : d * (1 - (1 - d)) = d ^ 2 := by ring
    rw [h1, h2, Real.sqrt_sq (by linarith), Real.sqrt_sq hd0]; ring
  rw [heta] at h; exact h

/-! ## Theorem 1: Dual Variance-Decomposition Copositive KL-SDPI -/

/-- The `|U| × |U|` symmetric matrix `M` of Theorem 1 (`eq:copos-M`). -/
noncomputable def coposMatrix {K : ℕ} {U : Fin K → Type*} [∀ j, Fintype (U j)]
    (p : ((j : Fin K) → U j) → ℝ)
    (F : Finset (Finset (Fin K))) (α : Finset (Fin K) → ℝ)
    (w : (A : Finset (Fin K)) → ((j : A) → U j.1) → ℝ)
    (u v : (j : Fin K) → U j) : ℝ :=
  (p u + p v) / 2 - p u * p v -
    (1 / 2 : ℝ) * ∑ A ∈ F, (w A (restrictTuple A u) - w A (restrictTuple A v)) ^ 2 / α A

/-- A matrix `M : U → U → ℝ` is copositive if `qᵀ M q ≥ 0` for all `q ≥ 0`. -/
def IsCopositive {U : Type*} [Fintype U] (M : U → U → ℝ) : Prop :=
  ∀ q : U → ℝ, (∀ u, 0 ≤ q u) → 0 ≤ ∑ u : U, ∑ v : U, q u * q v * M u v

/-- A matrix `P : U → U → ℝ` is positive semidefinite if `xᵀ P x ≥ 0` for all `x`. -/
def IsPSD {U : Type*} [Fintype U] (P : U → U → ℝ) : Prop :=
  ∀ x : U → ℝ, 0 ≤ ∑ u : U, ∑ v : U, x u * x v * P u v

/-- Every `PSD + entrywise nonnegative` decomposition `M = P + N` is copositive. -/
theorem copositive_of_psd_add_nonneg {U : Type*} [Fintype U] {M P N : U → U → ℝ}
    (hdec : ∀ u v, M u v = P u v + N u v) (hP : IsPSD P) (hN : ∀ u v, 0 ≤ N u v) :
    IsCopositive M := by
  intro q hq
  have hsplit : ∑ u : U, ∑ v : U, q u * q v * M u v =
      (∑ u : U, ∑ v : U, q u * q v * P u v) + ∑ u : U, ∑ v : U, q u * q v * N u v := by
    simp_rw [hdec, mul_add, Finset.sum_add_distrib]
  rw [hsplit]
  apply add_nonneg (hP q)
  exact Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ =>
    mul_nonneg (mul_nonneg (hq u) (hq v)) (hN u v)))

/-- **Theorem 1 (Dual Variance-Decomposition Copositive KL-SDPI).** -/
theorem copositive_kl_sdpi {K : ℕ} {U : Fin K → Type*} [∀ j, Fintype (U j)]
    (T : Channel ((j : Fin K) → U j) Bool)
    (F : Finset (Finset (Fin K))) (α : Finset (Fin K) → ℝ)
    (hα : ∀ A ∈ F, 0 < α A)
    (w : (A : Finset (Fin K)) → ((j : A) → U j.1) → ℝ) (c₀ : ℝ)
    (hdecomp : ∀ u, ∑ A ∈ F, w A (restrictTuple A u) = (T u).pmf true + c₀)
    (hcop : IsCopositive (coposMatrix (fun u => (T u).pmf true) F α w)) :
    GlobalMiIneq T F α := by
  apply global_mi_of_local_fisher T F α (fun A hA => (hα A hA).le)
  intro q v hv_sum hv_supp
  let p : ((j : Fin K) → U j) → ℝ := fun u => (T u).pmf true
  have hp01 : ∀ u, 0 ≤ p u ∧ p u ≤ 1 := fun u => by
    have hsum := (T u).sum_one; rw [Fintype.univ_bool] at hsum
    simp only [Finset.sum_insert, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
      Finset.sum_singleton] at hsum
    exact ⟨(T u).nonneg true, by linarith [(T u).nonneg false]⟩
  have hp_false : ∀ u, (T u).pmf false = 1 - p u := fun u => by
    have hsum := (T u).sum_one; rw [Fintype.univ_bool] at hsum
    simp only [Finset.sum_insert, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
      Finset.sum_singleton] at hsum; linarith
  let pbar : ℝ := ∑ u, q.pmf u * p u
  have hTq_t : (applyChannel T q).pmf true = pbar := rfl
  have hTq_f : (applyChannel T q).pmf false = 1 - pbar := by
    simp only [applyChannel, hp_false]
    have : ∑ u, q.pmf u * (1 - p u) = (∑ u, q.pmf u) - ∑ u, q.pmf u * p u := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro u _; ring
    rw [this, q.sum_one]
  have hTv_f : pushVec T v false = -pushVec T v true := by
    simp only [pushVec, hp_false]
    have : ∑ u, v u * (1 - p u) = (∑ u, v u) - ∑ u, v u * p u := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro u _; ring
    rw [this, hv_sum, zero_sub]
  have hRHS_nn : 0 ≤ ∑ A ∈ F, α A * fisherQuad (q.map (restrictTuple A)).pmf (margVec A v) :=
    Finset.sum_nonneg (fun A hA => mul_nonneg (hα A hA).le
      (Finset.sum_nonneg (fun uA _ => by split_ifs; positivity; exact le_rfl)))
  by_cases hpbar_bd : pbar ≤ 0 ∨ 1 ≤ pbar
  · have hTv0 : pushVec T v true = 0 := by
      rcases hpbar_bd with h0 | h1
      · have hp0 : ∀ u, 0 < q.pmf u → p u = 0 := by
          intro u hu
          have hle : q.pmf u * p u ≤ pbar :=
            Finset.single_le_sum (fun u' _ => mul_nonneg (q.nonneg u') (hp01 u').1) (Finset.mem_univ u)
          have hmul0 : q.pmf u * p u = 0 := by linarith [mul_nonneg hu.le (hp01 u).1]
          exact (mul_eq_zero.mp hmul0).resolve_left hu.ne'
        simp only [pushVec]; apply Finset.sum_eq_zero; intro u _
        by_cases hqu : q.pmf u = 0
        · simp [hv_supp u hqu]
        · change v u * p u = 0; rw [hp0 u (lt_of_le_of_ne (q.nonneg u) (Ne.symm hqu)), mul_zero]
      · have hp1 : ∀ u, 0 < q.pmf u → p u = 1 := by
          intro u hu
          have hsum0 : ∑ u', q.pmf u' * (1 - p u') = 0 := by
            have : ∑ u', q.pmf u' * (1 - p u') = 1 - pbar := by
              have := hTq_f; simp only [applyChannel, hp_false] at this; exact this
            have hle : pbar ≤ 1 := by
              calc pbar ≤ ∑ u', q.pmf u' * 1 := Finset.sum_le_sum (fun u' _ => mul_le_mul_of_nonneg_left (hp01 u').2 (q.nonneg u'))
                _ = 1 := by simp [q.sum_one]
            linarith
          have hle : q.pmf u * (1 - p u) ≤ ∑ u', q.pmf u' * (1 - p u') :=
            Finset.single_le_sum (fun u' _ => mul_nonneg (q.nonneg u') (by linarith [(hp01 u').2])) (Finset.mem_univ u)
          have hmul0 : q.pmf u * (1 - p u) = 0 := by linarith [mul_nonneg hu.le (by linarith [(hp01 u).2] : 0 ≤ 1 - p u)]
          linarith [(mul_eq_zero.mp hmul0).resolve_left hu.ne']
        simp only [pushVec]
        have : ∑ u, v u * p u = ∑ u, v u := by
          apply Finset.sum_congr rfl; intro u _
          by_cases hqu : q.pmf u = 0
          · simp [hv_supp u hqu]
          · simp [hp1 u (lt_of_le_of_ne (q.nonneg u) (Ne.symm hqu))]
        rw [this, hv_sum]
    have hfq0 : fisherQuad (applyChannel T q).pmf (pushVec T v) = 0 := by
      unfold fisherQuad; rw [Fintype.univ_bool]; simp [hTv_f, hTv0]
    rw [hfq0]; exact hRHS_nn
  · push Not at hpbar_bd
    rcases hpbar_bd with ⟨hpbar_pos, hpbar_lt1⟩
    have h1pbar_pos : 0 < 1 - pbar := by linarith
    have hLHS : fisherQuad (applyChannel T q).pmf (pushVec T v) =
        (pushVec T v true) ^ 2 / (pbar * (1 - pbar)) := by
      unfold fisherQuad; rw [Fintype.univ_bool]
      simp only [Finset.sum_insert, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
        Finset.sum_singleton, hTq_t, hTq_f, hTv_f, hpbar_pos, h1pbar_pos, ↓reduceIte, neg_sq]
      field_simp [hpbar_pos.ne', h1pbar_pos.ne']; ring
    rw [hLHS, div_le_iff₀ (mul_pos hpbar_pos h1pbar_pos)]
    have hqMq := hcop q.pmf q.nonneg
    let mu : (A : Finset (Fin K)) → ℝ := fun A => ∑ u, q.pmf u * w A (restrictTuple A u)
    let varW : (A : Finset (Fin K)) → ℝ := fun A => ∑ u, q.pmf u * (w A (restrictTuple A u) - mu A) ^ 2
    have hquad_p : ∑ u, ∑ u', q.pmf u * q.pmf u' * ((p u + p u') / 2 - p u * p u') = pbar * (1 - pbar) := by
      have h1 : ∑ u, ∑ u', q.pmf u * q.pmf u' * (p u / 2) = pbar / 2 := by
        simp_rw [show ∀ u u', q.pmf u * q.pmf u' * (p u / 2) = (q.pmf u * p u / 2) * q.pmf u' by intros; ring]
        simp_rw [← Finset.mul_sum, q.sum_one, mul_one, ← Finset.sum_div]; rfl
      have h2 : ∑ u, ∑ u', q.pmf u * q.pmf u' * (p u' / 2) = pbar / 2 := by
        rw [Finset.sum_comm]
        simp_rw [show ∀ u' u, q.pmf u * q.pmf u' * (p u' / 2) = (q.pmf u' * p u' / 2) * q.pmf u by intros; ring]
        simp_rw [← Finset.mul_sum, q.sum_one, mul_one, ← Finset.sum_div]; rfl
      have h3 : ∑ u, ∑ u', q.pmf u * q.pmf u' * (p u * p u') = pbar ^ 2 := by
        simp_rw [show ∀ u u', q.pmf u * q.pmf u' * (p u * p u') = (q.pmf u * p u) * (q.pmf u' * p u') by intros; ring]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]; rfl
      have hsplit : ∑ u, ∑ u', q.pmf u * q.pmf u' * ((p u + p u') / 2 - p u * p u') =
          (∑ u, ∑ u', q.pmf u * q.pmf u' * (p u / 2)) +
          (∑ u, ∑ u', q.pmf u * q.pmf u' * (p u' / 2)) -
          (∑ u, ∑ u', q.pmf u * q.pmf u' * (p u * p u')) := by
        simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro u' _; ring
      rw [hsplit, h1, h2, h3]; ring
    have hquad_w : ∀ A, (1 / 2 : ℝ) * ∑ u, ∑ u',
        q.pmf u * q.pmf u' * (w A (restrictTuple A u) - w A (restrictTuple A u')) ^ 2 = varW A := by
      intro A
      have hzero : ∑ u, q.pmf u * (w A (restrictTuple A u) - mu A) = 0 := by
        have : ∑ u, q.pmf u * (w A (restrictTuple A u) - mu A) =
            (∑ u, q.pmf u * w A (restrictTuple A u)) - mu A * ∑ u, q.pmf u := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro u _; ring
        rw [this, q.sum_one, mul_one]; dsimp [mu]; ring
      have h1 : ∑ u, ∑ u', q.pmf u * q.pmf u' * (w A (restrictTuple A u) - mu A) ^ 2 = varW A := by
        simp_rw [show ∀ u u', q.pmf u * q.pmf u' * (w A (restrictTuple A u) - mu A) ^ 2 =
            (q.pmf u * (w A (restrictTuple A u) - mu A) ^ 2) * q.pmf u' by intros; ring]
        simp_rw [← Finset.mul_sum, q.sum_one, mul_one]; rfl
      have h2 : ∑ u, ∑ u', q.pmf u * q.pmf u' * (w A (restrictTuple A u') - mu A) ^ 2 = varW A := by
        rw [Finset.sum_comm]
        simp_rw [show ∀ u' u, q.pmf u * q.pmf u' * (w A (restrictTuple A u') - mu A) ^ 2 =
            (q.pmf u' * (w A (restrictTuple A u') - mu A) ^ 2) * q.pmf u by intros; ring]
        simp_rw [← Finset.mul_sum, q.sum_one, mul_one]; rfl
      have h3 : ∑ u, ∑ u', q.pmf u * q.pmf u' * (2 * (w A (restrictTuple A u) - mu A) * (w A (restrictTuple A u') - mu A)) = 0 := by
        simp_rw [show ∀ u u', q.pmf u * q.pmf u' * (2 * (w A (restrictTuple A u) - mu A) * (w A (restrictTuple A u') - mu A)) =
            2 * (q.pmf u * (w A (restrictTuple A u) - mu A)) * (q.pmf u' * (w A (restrictTuple A u') - mu A)) by intros; ring]
        simp_rw [← Finset.mul_sum, hzero, mul_zero, Finset.sum_const_zero]
      have hsplit : ∑ u, ∑ u', q.pmf u * q.pmf u' * (w A (restrictTuple A u) - w A (restrictTuple A u')) ^ 2 =
          (∑ u, ∑ u', q.pmf u * q.pmf u' * (w A (restrictTuple A u) - mu A) ^ 2) +
          (∑ u, ∑ u', q.pmf u * q.pmf u' * (w A (restrictTuple A u') - mu A) ^ 2) -
          (∑ u, ∑ u', q.pmf u * q.pmf u' * (2 * (w A (restrictTuple A u) - mu A) * (w A (restrictTuple A u') - mu A))) := by
        simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro u' _; ring
      rw [hsplit, h1, h2, h3]; ring
    have hvar_bound : ∑ A ∈ F, varW A / α A ≤ pbar * (1 - pbar) := by
      have hexp : ∑ u, ∑ u', q.pmf u * q.pmf u' * coposMatrix p F α w u u' =
          pbar * (1 - pbar) - ∑ A ∈ F, varW A / α A := by
        unfold coposMatrix
        have h1 : ∑ u, ∑ u', q.pmf u * q.pmf u' *
            ((p u + p u') / 2 - p u * p u' -
              (1 / 2) * ∑ A ∈ F, (w A (restrictTuple A u) - w A (restrictTuple A u')) ^ 2 / α A) =
            (∑ u, ∑ u', q.pmf u * q.pmf u' * ((p u + p u') / 2 - p u * p u')) -
            ∑ A ∈ F, ((1 / 2 : ℝ) * ∑ u, ∑ u', q.pmf u * q.pmf u' *
              (w A (restrictTuple A u) - w A (restrictTuple A u')) ^ 2) / α A := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]; congr 1
          have hswap : ∀ u, ∑ u', q.pmf u * q.pmf u' *
              ((1 / 2) * ∑ A ∈ F, (w A (restrictTuple A u) - w A (restrictTuple A u')) ^ 2 / α A) =
              ∑ A ∈ F, ∑ u', (1 / 2) * (q.pmf u * q.pmf u' * (w A (restrictTuple A u) - w A (restrictTuple A u')) ^ 2) / α A := by
            intro u
            trans (∑ u', ∑ A ∈ F, (1 / 2) * (q.pmf u * q.pmf u' * (w A (restrictTuple A u) - w A (restrictTuple A u')) ^ 2) / α A)
            · apply Finset.sum_congr rfl; intro u' _
              rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro A _; ring
            · exact Finset.sum_comm
          simp_rw [hswap]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro A _
          rw [Finset.mul_sum, Finset.sum_div]; apply Finset.sum_congr rfl; intro u _
          rw [Finset.mul_sum, Finset.sum_div]
        rw [h1, hquad_p]
        congr 1
        apply Finset.sum_congr rfl; intro A _; rw [hquad_w A]
      linarith
    have hTv_decomp : pushVec T v true =
        ∑ A ∈ F, ∑ uA, (w A uA - mu A) * margVec A v uA := by
      classical
      have h1 : pushVec T v true = ∑ u, (p u + c₀) * v u := by
        simp only [pushVec]
        have : ∑ u, (p u + c₀) * v u = (∑ u, v u * p u) + c₀ * ∑ u, v u := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro u _; ring
        rw [this, hv_sum, mul_zero, add_zero]
      rw [h1]
      have h2 : ∑ u, (p u + c₀) * v u = ∑ A ∈ F, ∑ u, (w A (restrictTuple A u) - mu A) * v u := by
        have hmu_v : ∀ A, ∑ u, mu A * v u = 0 := fun A => by rw [← Finset.mul_sum, hv_sum, mul_zero]
        have : ∑ u, (p u + c₀) * v u = ∑ A ∈ F, ∑ u, w A (restrictTuple A u) * v u := by
          calc ∑ u, (p u + c₀) * v u = ∑ u, (∑ A ∈ F, w A (restrictTuple A u)) * v u :=
                Finset.sum_congr rfl (fun u _ => by rw [hdecomp u])
            _ = ∑ u, ∑ A ∈ F, w A (restrictTuple A u) * v u :=
                Finset.sum_congr rfl (fun u _ => Finset.sum_mul _ _ _)
            _ = ∑ A ∈ F, ∑ u, w A (restrictTuple A u) * v u := Finset.sum_comm
        rw [this]; apply Finset.sum_congr rfl; intro A _
        have : ∑ u, (w A (restrictTuple A u) - mu A) * v u =
            (∑ u, w A (restrictTuple A u) * v u) - ∑ u, mu A * v u := by
          rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro u _; ring
        rw [this, hmu_v A, sub_zero]
      rw [h2]; apply Finset.sum_congr rfl; intro A _
      simp only [margVec, Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_eq_single (restrictTuple A u)]
      · simp
      · intro uA _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hvar_marg : ∀ A, varW A =
        ∑ uA, (q.map (restrictTuple A)).pmf uA * (w A uA - mu A) ^ 2 := by
      classical
      intro A; simp only [varW, ProbDist.map, Finset.sum_mul]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_eq_single (restrictTuple A u)]
      · simp
      · intro uA _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hCS_A : ∀ A ∈ F,
        |∑ uA, (w A uA - mu A) * margVec A v uA| ≤
          Real.sqrt (varW A / α A) *
          Real.sqrt (α A * fisherQuad (q.map (restrictTuple A)).pmf (margVec A v)) := by
      classical
      intro A hA; have hαA := hα A hA
      have hqA_supp : ∀ uA, (q.map (restrictTuple A)).pmf uA = 0 → margVec A v uA = 0 := by
        intro uA huA; simp only [margVec]
        apply Finset.sum_eq_zero; intro u _
        split_ifs with hru
        · exact hv_supp u (map_pmf_eq_zero_imp q (restrictTuple A) huA hru)
        · rfl
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun uA => Real.sqrt ((q.map (restrictTuple A)).pmf uA) * (w A uA - mu A))
        (fun uA => if 0 < (q.map (restrictTuple A)).pmf uA then
          margVec A v uA / Real.sqrt ((q.map (restrictTuple A)).pmf uA) else 0)
      have h1 : ∑ uA, (Real.sqrt ((q.map (restrictTuple A)).pmf uA) * (w A uA - mu A)) *
          (if 0 < (q.map (restrictTuple A)).pmf uA then
            margVec A v uA / Real.sqrt ((q.map (restrictTuple A)).pmf uA) else 0) =
          ∑ uA, (w A uA - mu A) * margVec A v uA := by
        apply Finset.sum_congr rfl; intro uA _
        by_cases hquA : 0 < (q.map (restrictTuple A)).pmf uA
        · simp only [hquA, ↓reduceIte]
          have hsq : Real.sqrt ((q.map (restrictTuple A)).pmf uA) ≠ 0 := (Real.sqrt_pos.mpr hquA).ne'
          field_simp [hsq]
        · have hq0 : (q.map (restrictTuple A)).pmf uA = 0 :=
            le_antisymm (not_lt.mp hquA) ((q.map (restrictTuple A)).nonneg uA)
          simp [hquA, hqA_supp uA hq0]
      have h2 : ∑ uA, (Real.sqrt ((q.map (restrictTuple A)).pmf uA) * (w A uA - mu A)) ^ 2 = varW A := by
        rw [hvar_marg A]; apply Finset.sum_congr rfl; intro uA _
        rw [mul_pow, Real.sq_sqrt ((q.map (restrictTuple A)).nonneg uA)]
      have h3 : ∑ uA, (if 0 < (q.map (restrictTuple A)).pmf uA then
          margVec A v uA / Real.sqrt ((q.map (restrictTuple A)).pmf uA) else 0) ^ 2 =
          fisherQuad (q.map (restrictTuple A)).pmf (margVec A v) := by
        unfold fisherQuad; apply Finset.sum_congr rfl; intro uA _
        split_ifs with hquA
        · rw [div_pow, Real.sq_sqrt ((q.map (restrictTuple A)).nonneg uA)]
        · simp
      rw [h1, h2, h3] at hcs
      have hprod : varW A * fisherQuad (q.map (restrictTuple A)).pmf (margVec A v) =
          (varW A / α A) * (α A * fisherQuad (q.map (restrictTuple A)).pmf (margVec A v)) := by
        field_simp [hαA.ne']
      rw [hprod] at hcs
      have hvw_nn : 0 ≤ varW A / α A :=
        div_nonneg (Finset.sum_nonneg (fun u _ => mul_nonneg (q.nonneg u) (sq_nonneg _))) hαA.le
      rw [← Real.sqrt_mul hvw_nn]
      exact Real.abs_le_sqrt hcs
    have hCS_outer := Finset.sum_mul_sq_le_sq_mul_sq F
      (fun A => Real.sqrt (varW A / α A))
      (fun A => Real.sqrt (α A * fisherQuad (q.map (restrictTuple A)).pmf (margVec A v)))
    have hsq_sum : (pushVec T v true) ^ 2 ≤
        (∑ A ∈ F, varW A / α A) *
        (∑ A ∈ F, α A * fisherQuad (q.map (restrictTuple A)).pmf (margVec A v)) := by
      have habs : |pushVec T v true| ≤
          ∑ A ∈ F, Real.sqrt (varW A / α A) *
            Real.sqrt (α A * fisherQuad (q.map (restrictTuple A)).pmf (margVec A v)) := by
        rw [hTv_decomp]; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hCS_A)
      have hsq1 : (pushVec T v true) ^ 2 ≤
          (∑ A ∈ F, Real.sqrt (varW A / α A) *
            Real.sqrt (α A * fisherQuad (q.map (restrictTuple A)).pmf (margVec A v))) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (pushVec T v true)]) habs
      have hL2 : ∑ A ∈ F, (Real.sqrt (varW A / α A)) ^ 2 = ∑ A ∈ F, varW A / α A := by
        apply Finset.sum_congr rfl; intro A hA
        exact Real.sq_sqrt (div_nonneg
          (Finset.sum_nonneg (fun u _ => mul_nonneg (q.nonneg u) (sq_nonneg _))) (hα A hA).le)
      have hR2 : ∑ A ∈ F, (Real.sqrt (α A * fisherQuad (q.map (restrictTuple A)).pmf (margVec A v))) ^ 2 =
          ∑ A ∈ F, α A * fisherQuad (q.map (restrictTuple A)).pmf (margVec A v) := by
        apply Finset.sum_congr rfl; intro A hA
        exact Real.sq_sqrt (mul_nonneg (hα A hA).le
          (Finset.sum_nonneg (fun uA _ => by split_ifs; positivity; exact le_rfl)))
      rw [hL2, hR2] at hCS_outer; exact hsq1.trans hCS_outer
    calc
      (pushVec T v true) ^ 2
          ≤ (∑ A ∈ F, varW A / α A) *
              (∑ A ∈ F, α A * fisherQuad (q.map (restrictTuple A)).pmf (margVec A v)) := hsq_sum
      _ ≤ (pbar * (1 - pbar)) *
              (∑ A ∈ F, α A * fisherQuad (q.map (restrictTuple A)).pmf (margVec A v)) :=
        mul_le_mul_of_nonneg_right hvar_bound hRHS_nn
      _ = (∑ A ∈ F, α A * fisherQuad (q.map (restrictTuple A)).pmf (margVec A v)) * (pbar * (1 - pbar)) := by ring

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

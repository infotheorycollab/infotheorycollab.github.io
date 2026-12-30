import InfoTheory.Problems.DmInterferenceChannelCapacity
import InfoTheory.Bridge.ContinuityAndShearer
import InfoTheory.PaperProofs.IcDepthBaire
import InfoTheory.Known.Certificates.DmInterferenceChannelCapacity

/-!
# Auxiliary-Free Uniform Hausdorff Continuity of the k-Letter Han–Kobayashi Region

Proves Theorem 2 (`thm:hausdorff-cont`) of the paper:
for fixed finite alphabets `X₁, X₂, Y₁, Y₂` with `M = max(|Y₁|, |Y₂|) ≥ 1`, every `k ≥ 1`,
and all two-user DM-ICs `W, W'` with `k * τ(W, W') ≤ 1/2`, the normalized `k`-letter
Han–Kobayashi regions satisfy
  `d_H(H_k(W), H_k(W')) ≤ √2 · (6 k τ log₂ M + 6 h₂(k τ) / k)`
(in bits, matching `InfoTheory.Core`'s `log2` convention; the nats version is identical up
to multiplying both sides by `ln 2`).
-/

open Set Filter Topology InfoTheory InfoTheory.Bridge
open InfoTheory.Problems.DmInterferenceChannelCapacity
open InfoTheory.PaperProofs.IcDepthBaire
open scoped BigOperators

namespace InfoTheory.PaperProofs.DmInterferenceChannelBounds

/-! ### 1. Channel total-variation metric -/

/-- Row distribution `W(· | x)` of a DMC as a `ProbDist`. -/
def dmcRow {α β : Type*} [Fintype α] [Fintype β] (W : DMC α β) (x : α) : ProbDist β where
  pmf := W.trans x
  nonneg := W.nonneg x
  sum_one := W.sum_one x

/-- Worst-case input total-variation distance between two DMCs (or DM-ICs):
    `τ(W, W') = max_x TV(W(·|x), W'(·|x))`. -/
noncomputable def icTvDist {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (W W' : DMC α β) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x => tvDistance (dmcRow W x) (dmcRow W' x))

theorem tvDistance_triangle {α : Type*} [Fintype α] (P Q R : ProbDist α) :
    tvDistance P R ≤ tvDistance P Q + tvDistance Q R := by
  unfold tvDistance
  have h : ∑ a : α, |P.pmf a - R.pmf a| ≤
      ∑ a : α, |P.pmf a - Q.pmf a| + ∑ a : α, |Q.pmf a - R.pmf a| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ => abs_sub_le (P.pmf a) (Q.pmf a) (R.pmf a)
  linarith

theorem tvDistance_le_icTvDist {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (W W' : DMC α β) (x : α) :
    tvDistance (dmcRow W x) (dmcRow W' x) ≤ icTvDist W W' :=
  Finset.le_sup' (fun x => tvDistance (dmcRow W x) (dmcRow W' x)) (Finset.mem_univ x)

theorem icTvDist_le_iff {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (W W' : DMC α β) {c : ℝ} :
    icTvDist W W' ≤ c ↔ ∀ x : α, tvDistance (dmcRow W x) (dmcRow W' x) ≤ c := by
  unfold icTvDist
  simp [Finset.sup'_le_iff]

theorem icTvDist_nonneg {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (W W' : DMC α β) : 0 ≤ icTvDist W W' := by
  obtain ⟨x⟩ := ‹Nonempty α›
  exact (tvDistance_nonneg _ _).trans (tvDistance_le_icTvDist W W' x)

theorem icTvDist_self {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (W : DMC α β) : icTvDist W W = 0 := by
  apply le_antisymm
  · rw [icTvDist_le_iff]
    intro x; simp [tvDistance_self]
  · exact icTvDist_nonneg W W

theorem icTvDist_comm {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (W W' : DMC α β) : icTvDist W W' = icTvDist W' W := by
  unfold icTvDist
  congr 1; funext x; exact tvDistance_comm _ _

theorem icTvDist_triangle {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (W₁ W₂ W₃ : DMC α β) : icTvDist W₁ W₃ ≤ icTvDist W₁ W₂ + icTvDist W₂ W₃ := by
  rw [icTvDist_le_iff]
  intro x
  exact (tvDistance_triangle _ (dmcRow W₂ x) _).trans
    (add_le_add (tvDistance_le_icTvDist W₁ W₂ x) (tvDistance_le_icTvDist W₂ W₃ x))

theorem icTvDist_eq_zero_iff {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (W W' : DMC α β) : icTvDist W W' = 0 ↔ W = W' := by
  constructor
  · intro h
    have hall : ∀ x, tvDistance (dmcRow W x) (dmcRow W' x) = 0 := fun x =>
      le_antisymm ((tvDistance_le_icTvDist W W' x).trans h.le) (tvDistance_nonneg _ _)
    cases W; cases W'
    congr 1
    funext x y
    have hrow := (tvDistance_eq_zero_iff _ _).mp (hall x)
    exact congr_fun (congr_arg ProbDist.pmf hrow) y
  · rintro rfl; exact icTvDist_self W

/-! ### 2. Product-channel TV subadditivity and mixture convexity -/

/-- Product distribution of two independent distributions. -/
def prodProbDist {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (Q : ProbDist β) : ProbDist (α × β) where
  pmf := fun ab => P.pmf ab.1 * Q.pmf ab.2
  nonneg := fun ab => mul_nonneg (P.nonneg ab.1) (Q.nonneg ab.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, Q.sum_one, mul_one, P.sum_one]

/-- Product distribution of `k` independent distributions. -/
def piProbDist {k : ℕ} {α : Type*} [Fintype α]
    (P : Fin k → ProbDist α) : ProbDist (Fin k → α) where
  pmf := fun y => ∏ i : Fin k, (P i).pmf (y i)
  nonneg := fun y => Finset.prod_nonneg fun i _ => (P i).nonneg (y i)
  sum_one := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => (P i).sum_one

theorem tvDistance_prod_le {α β : Type*} [Fintype α] [Fintype β]
    (P₁ Q₁ : ProbDist α) (P₂ Q₂ : ProbDist β) :
    tvDistance (prodProbDist P₁ P₂) (prodProbDist Q₁ Q₂) ≤
      tvDistance P₁ Q₁ + tvDistance P₂ Q₂ := by
  unfold tvDistance
  have hsum : ∑ ab : α × β, |(prodProbDist P₁ P₂).pmf ab - (prodProbDist Q₁ Q₂).pmf ab| ≤
      ∑ a : α, |P₁.pmf a - Q₁.pmf a| + ∑ b : β, |P₂.pmf b - Q₂.pmf b| := by
    rw [Fintype.sum_prod_type]
    calc ∑ a : α, ∑ b : β, |P₁.pmf a * P₂.pmf b - Q₁.pmf a * Q₂.pmf b|
        ≤ ∑ a : α, ∑ b : β, (|P₁.pmf a - Q₁.pmf a| * P₂.pmf b +
            Q₁.pmf a * |P₂.pmf b - Q₂.pmf b|) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          have hsplit : P₁.pmf a * P₂.pmf b - Q₁.pmf a * Q₂.pmf b =
              (P₁.pmf a - Q₁.pmf a) * P₂.pmf b + Q₁.pmf a * (P₂.pmf b - Q₂.pmf b) := by ring
          rw [hsplit]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (P₂.nonneg b), abs_of_nonneg (Q₁.nonneg a)]
      _ = ∑ a : α, (|P₁.pmf a - Q₁.pmf a| * (∑ b : β, P₂.pmf b) +
            Q₁.pmf a * (∑ b : β, |P₂.pmf b - Q₂.pmf b|)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = ∑ a : α, |P₁.pmf a - Q₁.pmf a| +
            (∑ a : α, Q₁.pmf a) * (∑ b : β, |P₂.pmf b - Q₂.pmf b|) := by
          simp_rw [P₂.sum_one, mul_one, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = ∑ a : α, |P₁.pmf a - Q₁.pmf a| + ∑ b : β, |P₂.pmf b - Q₂.pmf b| := by
          rw [Q₁.sum_one, one_mul]
  linarith

theorem tvDistance_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P Q : ProbDist α) (P' Q' : ProbDist β)
    (hP : ∀ a, P'.pmf (e a) = P.pmf a) (hQ : ∀ a, Q'.pmf (e a) = Q.pmf a) :
    tvDistance P' Q' = tvDistance P Q := by
  unfold tvDistance
  congr 1
  exact (Fintype.sum_equiv e _ _ fun a => by rw [hP a, hQ a]).symm

private theorem probDist_ext {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; funext a; exact h a

theorem tvDistance_pi_le {k : ℕ} {α : Type*} [Fintype α]
    (P Q : Fin k → ProbDist α) :
    tvDistance (piProbDist P) (piProbDist Q) ≤ ∑ i : Fin k, tvDistance (P i) (Q i) := by
  induction k with
  | zero =>
    have h0 : piProbDist P = piProbDist Q := probDist_ext fun y => by simp [piProbDist]
    simp [h0, tvDistance_self]
  | succ k ih =>
    let e : (α × (Fin k → α)) ≃ (Fin (k + 1) → α) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun i => f i.succ)
        left_inv := fun ⟨a, f⟩ => by ext <;> simp
        right_inv := fun f => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    have hP : ∀ p : α × (Fin k → α),
        (piProbDist P).pmf (e p) = (prodProbDist (P 0) (piProbDist (fun i => P i.succ))).pmf p := by
      intro ⟨a, f⟩
      simp [e, piProbDist, prodProbDist, Fin.prod_univ_succ]
    have hQ : ∀ p : α × (Fin k → α),
        (piProbDist Q).pmf (e p) = (prodProbDist (Q 0) (piProbDist (fun i => Q i.succ))).pmf p := by
      intro ⟨a, f⟩
      simp [e, piProbDist, prodProbDist, Fin.prod_univ_succ]
    rw [tvDistance_equiv e _ _ (piProbDist P) (piProbDist Q) hP hQ]
    calc tvDistance (prodProbDist (P 0) (piProbDist (fun i => P i.succ)))
            (prodProbDist (Q 0) (piProbDist (fun i => Q i.succ)))
        ≤ tvDistance (P 0) (Q 0) +
            tvDistance (piProbDist (fun i => P i.succ)) (piProbDist (fun i => Q i.succ)) :=
          tvDistance_prod_le _ _ _ _
      _ ≤ tvDistance (P 0) (Q 0) + ∑ i : Fin k, tvDistance (P i.succ) (Q i.succ) :=
          add_le_add le_rfl (ih (fun i => P i.succ) (fun i => Q i.succ))
      _ = ∑ i : Fin (k + 1), tvDistance (P i) (Q i) :=
          (Fin.sum_univ_succ (fun i => tvDistance (P i) (Q i))).symm

/-- Subadditivity of total variation for `k`-fold product interference channels:
    `TV(W^{⊗ k}(·|x), W'^{⊗ k}(·|x)) ≤ k · τ(W, W')`. -/
theorem icPower_tvDistance_le {X₁ X₂ Y₁ Y₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂] [Nonempty X₁] [Nonempty X₂]
    (W W' : InterferenceChannel X₁ X₂ Y₁ Y₂) (k : ℕ)
    (x : (Fin k → X₁) × (Fin k → X₂)) :
    tvDistance (dmcRow (icPower W k) x) (dmcRow (icPower W' k) x) ≤
      (k : ℝ) * icTvDist W W' := by
  let e : (Fin k → Y₁ × Y₂) ≃ ((Fin k → Y₁) × (Fin k → Y₂)) :=
    { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      invFun := fun p i => (p.1 i, p.2 i)
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hP : ∀ f : Fin k → Y₁ × Y₂,
      (dmcRow (icPower W k) x).pmf (e f) =
        (piProbDist (fun i => dmcRow W (x.1 i, x.2 i))).pmf f := fun _ => rfl
  have hQ : ∀ f : Fin k → Y₁ × Y₂,
      (dmcRow (icPower W' k) x).pmf (e f) =
        (piProbDist (fun i => dmcRow W' (x.1 i, x.2 i))).pmf f := fun _ => rfl
  rw [tvDistance_equiv e _ _ (dmcRow (icPower W k) x) (dmcRow (icPower W' k) x) hP hQ]
  calc tvDistance (piProbDist (fun i => dmcRow W (x.1 i, x.2 i)))
          (piProbDist (fun i => dmcRow W' (x.1 i, x.2 i)))
      ≤ ∑ i : Fin k, tvDistance (dmcRow W (x.1 i, x.2 i)) (dmcRow W' (x.1 i, x.2 i)) :=
        tvDistance_pi_le _ _
    _ ≤ ∑ _i : Fin k, icTvDist W W' :=
        Finset.sum_le_sum fun i _ => tvDistance_le_icTvDist W W' (x.1 i, x.2 i)
    _ = (k : ℝ) * icTvDist W W' := by simp

/-- Convexity of TV distance for mixtures of distributions. -/
theorem tvDistance_mixture_le {ι α : Type*} [Fintype ι] [Fintype α]
    (w : ProbDist ι) (P Q : ι → ProbDist α)
    (Pbar Qbar : ProbDist α)
    (hP : ∀ a, Pbar.pmf a = ∑ i, w.pmf i * (P i).pmf a)
    (hQ : ∀ a, Qbar.pmf a = ∑ i, w.pmf i * (Q i).pmf a) :
    tvDistance Pbar Qbar ≤ ∑ i, w.pmf i * tvDistance (P i) (Q i) := by
  unfold tvDistance
  calc (1 / 2 : ℝ) * ∑ a : α, |Pbar.pmf a - Qbar.pmf a|
      = (1 / 2 : ℝ) * ∑ a : α, |∑ i : ι, w.pmf i * ((P i).pmf a - (Q i).pmf a)| := by
        congr 1; refine Finset.sum_congr rfl fun a _ => ?_
        rw [hP a, hQ a, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (1 / 2 : ℝ) * ∑ a : α, ∑ i : ι, w.pmf i * |(P i).pmf a - (Q i).pmf a| := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine Finset.sum_le_sum fun a _ => ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (w.nonneg i)]
    _ = ∑ i : ι, w.pmf i * ((1 / 2 : ℝ) * ∑ a : α, |(P i).pmf a - (Q i).pmf a|) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]; ring

/-! ### 3. Monotonicity of the Audenaert/Zhang entropy modulus -/

/-- The Audenaert–Zhang modulus `t ↦ t · log₂(A - 1) + h₂(t)` is nondecreasing on
    `[0, 1 - 1/A]` for every `A ≥ 2`. -/
theorem audenaert_modulus_monotoneOn {A : ℝ} (hA : 2 ≤ A) :
    MonotoneOn (fun t : ℝ => t * Real.logb 2 (A - 1) + binaryEntropy t)
      (Icc 0 (1 - 1 / A)) := by
  have hApos : 0 < A := by linarith
  have hAm1_pos : 0 < A - 1 := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1mA_lt : 1 - 1 / A < 1 := by
    have : 0 < 1 / A := div_pos one_pos hApos
    linarith
  have hcont : ContinuousOn (fun t : ℝ => t * Real.logb 2 (A - 1) + binaryEntropy t)
      (Icc 0 (1 - 1 / A)) := by
    refine ContinuousOn.add (continuous_id.mul continuous_const).continuousOn ?_
    -- binaryEntropy t = negPLogP t + negPLogP (1 - t)
    have hcont_negPLogP : Continuous negPLogP := by
      have h1 : Continuous (fun x : ℝ => -(x * Real.log x) / Real.log 2) :=
        ((Real.continuous_mul_log).neg).div_const _
      have heq : negPLogP = fun x => if x ≤ 0 then 0 else -(x * Real.log x) / Real.log 2 := by
        funext x; unfold negPLogP log2; split_ifs <;> ring
      rw [heq]
      refine continuous_iff_continuousAt.mpr fun x => ?_
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · have hev : (fun y => if y ≤ 0 then 0 else -(y * Real.log y) / Real.log 2) =ᶠ[𝓝 x]
            fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy => if_pos (le_of_lt hy)
        exact continuousAt_const.congr hev.symm
      · rw [Metric.continuousAt_iff]
        intro ε hε
        have h0 : ContinuousAt (fun y : ℝ => -(y * Real.log y) / Real.log 2) 0 := h1.continuousAt
        rw [Metric.continuousAt_iff] at h0
        obtain ⟨δ, hδ, hball⟩ := h0 ε hε
        refine ⟨δ, hδ, fun y hy => ?_⟩
        by_cases hy0 : y ≤ 0
        · simp [hy0, hε]
        · simp only [hy0, ↓reduceIte, show (0 : ℝ) ≤ 0 from le_rfl]
          simpa using hball hy
      · have hev : (fun y => if y ≤ 0 then 0 else -(y * Real.log y) / Real.log 2) =ᶠ[𝓝 x]
            fun y => -(y * Real.log y) / Real.log 2 :=
          Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => if_neg (not_le.mpr hy)
        exact h1.continuousAt.congr hev.symm
    exact (hcont_negPLogP.add (hcont_negPLogP.comp (continuous_const.sub continuous_id))).continuousOn
  have hderiv : ∀ t ∈ Ioo 0 (1 - 1 / A),
      HasDerivAt (fun x => x * Real.logb 2 (A - 1) + binaryEntropy x)
        (Real.logb 2 (A - 1) + Real.log ((1 - t) / t) / Real.log 2) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2.trans h1mA_lt
    have h1mt : 0 < 1 - t := sub_pos.mpr ht1
    have hlin : HasDerivAt (fun x => x * Real.logb 2 (A - 1)) (Real.logb 2 (A - 1)) t := by
      simpa using (hasDerivAt_id t).mul_const (Real.logb 2 (A - 1))
    have hbin : HasDerivAt binaryEntropy (Real.log ((1 - t) / t) / Real.log 2) t := by
      have hev : binaryEntropy =ᶠ[𝓝 t]
          fun x => -(x * Real.log x + (1 - x) * Real.log (1 - x)) / Real.log 2 := by
        filter_upwards [Ioo_mem_nhds ht0 ht1] with x hx
        unfold binaryEntropy negPLogP log2
        rw [if_neg (not_le.mpr hx.1), if_neg (not_le.mpr (sub_pos.mpr hx.2))]
        ring
      have hd1 : HasDerivAt (fun x => x * Real.log x) (Real.log t + 1) t := by
        have := (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')
        convert this using 1
        · funext x; rfl
        · simp only [id_eq]; field_simp [ht0.ne']
      have hd2 : HasDerivAt (fun x => (1 - x) * Real.log (1 - x)) (-(Real.log (1 - t) + 1)) t := by
        have hsub : HasDerivAt (fun x => 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
        have hlog : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - t)) t := by
          simpa using hsub.log h1mt.ne'
        have := hsub.mul hlog
        convert this using 1
        field_simp [h1mt.ne']; ring
      have htot := ((hd1.add hd2).neg).div_const (Real.log 2)
      refine (htot.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [Real.log_div h1mt.ne' ht0.ne']
      ring
    exact hlin.add hbin
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 - 1 / A)) hcont ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    exact (hderiv t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hderiv t ht).deriv]
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2.trans h1mA_lt
    have h1mt : 0 < 1 - t := sub_pos.mpr ht1
    rw [Real.logb, ← add_div]
    apply div_nonneg _ hlog2_pos.le
    rw [← Real.log_mul hAm1_pos.ne' (div_pos h1mt ht0).ne']
    apply Real.log_nonneg
    rw [mul_div_assoc', one_le_div ht0]
    have htle : t ≤ 1 - 1 / A := ht.2.le
    have hAt : A * t ≤ A - 1 := by
      have := mul_le_mul_of_nonneg_left htle hApos.le
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hApos.ne'] at this
      exact this
    linarith

/-! ### 4. Conditional entropy representation and continuity under channel perturbation -/

/-- Conditional entropy `H(Y | V)` equals the `P_V`-weighted average of `H(Y | V = v)`. -/
theorem condEntropy_eq_sum_cond {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist (α × β))
    (cond : β → ProbDist α)
    (hcond : ∀ b, P.snd.pmf b ≠ 0 → ∀ a, (cond b).pmf a = P.pmf (a, b) / P.snd.pmf b) :
    condEntropy P = ∑ b : β, P.snd.pmf b * shannonEntropy (cond b) := by
  unfold condEntropy shannonEntropy
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hjoint : shannonEntropy P =
      ∑ b : β, P.snd.pmf b * shannonEntropy (cond b) + shannonEntropy P.snd := by
    unfold shannonEntropy
    rw [Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : P.snd.pmf b = 0
    · have hzero : ∀ a, P.pmf (a, b) = 0 := fun a => by
        have hle : P.pmf (a, b) ≤ ∑ a', P.pmf (a', b) :=
          Finset.single_le_sum (fun a' _ => P.nonneg (a', b)) (Finset.mem_univ a)
        have hsum : ∑ a', P.pmf (a', b) = P.snd.pmf b := rfl
        linarith [P.nonneg (a, b)]
      simp [hb, hzero, negPLogP]
    · have hb_pos : 0 < P.snd.pmf b := lt_of_le_of_ne (P.snd.nonneg b) (Ne.symm hb)
      have hterm : ∀ a : α, negPLogP (P.pmf (a, b)) =
          P.snd.pmf b * negPLogP ((cond b).pmf a) +
            (cond b).pmf a * negPLogP (P.snd.pmf b) := by
        intro a
        have hpa : P.pmf (a, b) = P.snd.pmf b * (cond b).pmf a := by
          rw [hcond b hb a, mul_div_cancel₀ _ hb]
        by_cases hca : (cond b).pmf a = 0
        · simp [hpa, hca, negPLogP]
        · have hca_pos : 0 < (cond b).pmf a :=
            lt_of_le_of_ne ((cond b).nonneg a) (Ne.symm hca)
          have hpa_pos : 0 < P.pmf (a, b) := by rw [hpa]; exact mul_pos hb_pos hca_pos
          unfold negPLogP log2
          rw [if_neg (not_le.mpr hpa_pos), if_neg (not_le.mpr hca_pos),
            if_neg (not_le.mpr hb_pos), hpa, Real.log_mul hb_pos.ne' hca_pos.ne']
          ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        (cond b).sum_one, one_mul]
  unfold shannonEntropy at hjoint
  linarith

/-- Conditional entropy difference under two channels `W, W'` with a common channel-independent
    law `Pin` on `(V, X)` and a post-processing projection `proj : Y → Z` (e.g., `Prod.fst` or `Prod.snd`). -/
theorem condEntropy_channel_perturb_le {V X Y Z : Type*}
    [Fintype V] [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X] [Nonempty Z]
    (Pin : ProbDist (V × X)) (W W' : DMC X Y) (proj : Y → Z)
    {M : ℕ} {k : ℕ} (hk : 1 ≤ k) (hZ : Fintype.card Z ≤ M ^ k)
    {τ : ℝ} (hτ_ge : ∀ x, tvDistance (dmcRow W x) (dmcRow W' x) ≤ (k : ℝ) * τ)
    (hτ0 : 0 ≤ τ) (hτ_half : (k : ℝ) * τ ≤ 1 / 2) :
    let joint (U : DMC X Y) : ProbDist (Z × V) :=
      (ProbDist.mk
        (fun vx_y : (V × X) × Y => Pin.pmf vx_y.1 * U.trans vx_y.1.2 vx_y.2)
        (fun vx_y => mul_nonneg (Pin.nonneg _) (U.nonneg _ _))
        (by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, U.sum_one, mul_one, Pin.sum_one])).map
        (fun vx_y => (proj vx_y.2, vx_y.1.1))
    |condEntropy (joint W) - condEntropy (joint W')| ≤
      (k : ℝ) * τ * ((k : ℝ) * log2 (M : ℝ)) + binaryEntropy ((k : ℝ) * τ) := by
  intro joint
  have hM_ge1 : 1 ≤ M := by
    have hpos : 0 < Fintype.card Z := Fintype.card_pos
    have hMk : 0 < M ^ k := lt_of_lt_of_le hpos hZ
    by_contra hM0
    push_neg at hM0
    have : M = 0 := by omega
    rw [this, zero_pow (by omega)] at hMk
    omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkτ_nonneg : 0 ≤ (k : ℝ) * τ := mul_nonneg hk_pos.le hτ0
  have hbin_nonneg : 0 ≤ binaryEntropy ((k : ℝ) * τ) :=
    add_nonneg (negPLogP_nonneg (by linarith)) (negPLogP_nonneg (by linarith))
  have hlogM_nonneg : 0 ≤ log2 (M : ℝ) := by
    unfold log2
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hM_ge1)) hlog2_pos.le
  by_cases hcard : Fintype.card Z ≤ 1
  · -- When |Z| = 1, both conditional entropies are 0.
    have h0 (U : DMC X Y) : condEntropy (joint U) = 0 := by
      have hge := condEntropy_nonneg (joint U)
      have hle : condEntropy (joint U) ≤ shannonEntropy (joint U).fst :=
        condEntropy_le_shannonEntropy (joint U)
      rw [shannonEntropy_eq_zero_of_card_le_one _ hcard] at hle
      linarith
    rw [h0 W, h0 W', sub_self, abs_zero]
    exact add_nonneg (mul_nonneg hkτ_nonneg (mul_nonneg hk_pos.le hlogM_nonneg)) hbin_nonneg
  · have hcard2 : 2 ≤ Fintype.card Z := by omega
    -- Common V-marginal of joint W and joint W' equals Pin.fst.
    have hsnd (U : DMC X Y) : (joint U).snd = Pin.fst := by
      classical
      refine probDist_ext fun v => ?_
      simp only [joint, ProbDist.snd, ProbDist.fst, ProbDist.map]
      rw [Finset.sum_comm]
      have hsumZ : ∀ vx_y : (V × X) × Y,
          (∑ z : Z, if (proj vx_y.2, vx_y.1.1) = (z, v) then Pin.pmf vx_y.1 * U.trans vx_y.1.2 vx_y.2 else 0) =
          if vx_y.1.1 = v then Pin.pmf vx_y.1 * U.trans vx_y.1.2 vx_y.2 else 0 := by
        intro vx_y
        by_cases hv : vx_y.1.1 = v
        · subst hv
          rw [ite_eq_left rfl]
          rw [Finset.sum_eq_single (proj vx_y.2)]
          · simp
          · intro z _ hz; simp [Prod.ext_iff, Ne.symm hz]
          · simp
        · rw [ite_eq_right hv]
          refine Finset.sum_eq_zero fun z _ => ?_
          simp [Prod.ext_iff, hv]
      simp_rw [hsumZ]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ vx : V × X,
          (∑ y : Y, if vx.1 = v then Pin.pmf vx * U.trans vx.2 y else 0) =
          if vx.1 = v then Pin.pmf vx else 0 := by
        intro vx
        split_ifs
        · rw [← Finset.mul_sum, U.sum_one, mul_one]
        · simp
      simp_rw [hinner]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single v]
      · simp
      · intro v' _ hv'; simp [hv']
      · simp
    -- For each v with Pin.fst.pmf v > 0, define the conditional input law P_{X|V=v}
    -- and conditional output law P^U_{Z|V=v}.
    let condX (v : V) : ProbDist X :=
      if hv : Pin.fst.pmf v = 0 then ProbDist.uniform
      else
        { pmf := fun x => Pin.pmf (v, x) / Pin.fst.pmf v
          nonneg := fun x => div_nonneg (Pin.nonneg (v, x)) (Pin.fst.nonneg v)
          sum_one := by
            rw [← Finset.sum_div]
            exact div_self hv }
    let condZ (U : DMC X Y) (v : V) : ProbDist Z :=
      { pmf := fun z => ∑ x : X, (condX v).pmf x * ((dmcRow U x).map proj).pmf z
        nonneg := fun z => Finset.sum_nonneg fun x _ =>
          mul_nonneg ((condX v).nonneg x) (((dmcRow U x).map proj).nonneg z)
        sum_one := by
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, ((dmcRow U _).map proj).sum_one, mul_one, (condX v).sum_one] }
    have hcondZ_eq (U : DMC X Y) (v : V) (hv : (joint U).snd.pmf v ≠ 0) (z : Z) :
        (condZ U v).pmf z = (joint U).pmf (z, v) / (joint U).snd.pmf v := by
      rw [hsnd U] at hv ⊢
      dsimp only [condZ, condX]
      rw [dif_neg hv]
      dsimp only [joint, ProbDist.map, dmcRow]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single v]
      · simp only [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hpy : proj y = z
        · simp [hpy, mul_div_assoc, div_mul_eq_mul_div]
        · simp [hpy]
      · intro v' _ hv'
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        simp [hv']
      · simp
    have hce (U : DMC X Y) : condEntropy (joint U) =
        ∑ v : V, Pin.fst.pmf v * shannonEntropy (condZ U v) := by
      rw [condEntropy_eq_sum_cond (joint U) (condZ U) (hcondZ_eq U), hsnd U]
    rw [hce W, hce W', ← Finset.sum_sub_distrib]
    have hA_ge2 : (2 : ℝ) ≤ (Fintype.card Z : ℝ) := by exact_mod_cast hcard2
    have h1mA : (1 / 2 : ℝ) ≤ 1 - 1 / (Fintype.card Z : ℝ) := by
      have hpos : (0 : ℝ) < Fintype.card Z := by linarith
      have : 1 / (Fintype.card Z : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hA_ge2
      linarith
    have hlog_le : Real.logb 2 ((Fintype.card Z : ℝ) - 1) ≤ (k : ℝ) * log2 (M : ℝ) := by
      rw [← log2_eq_logb]
      unfold log2
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hlog2_pos.le
      have h1 : ((Fintype.card Z : ℝ) - 1) ≤ (M : ℝ) ^ k := by
        have hcast : (Fintype.card Z : ℝ) ≤ (M : ℝ) ^ k := by exact_mod_cast hZ
        linarith
      calc Real.log ((Fintype.card Z : ℝ) - 1)
          ≤ Real.log ((M : ℝ) ^ k) := Real.log_le_log (by linarith) h1
        _ = (k : ℝ) * Real.log (M : ℝ) := Real.log_pow _ _
    have hpoint (v : V) :
        |shannonEntropy (condZ W v) - shannonEntropy (condZ W' v)| ≤
          (k : ℝ) * τ * ((k : ℝ) * log2 (M : ℝ)) + binaryEntropy ((k : ℝ) * τ) := by
      have htv : tvDistance (condZ W v) (condZ W' v) ≤ (k : ℝ) * τ := by
        calc tvDistance (condZ W v) (condZ W' v)
            ≤ ∑ x : X, (condX v).pmf x *
                tvDistance ((dmcRow W x).map proj) ((dmcRow W' x).map proj) :=
              tvDistance_mixture_le (condX v) _ _ _ _ (fun _ => rfl) (fun _ => rfl)
          _ ≤ ∑ x : X, (condX v).pmf x * tvDistance (dmcRow W x) (dmcRow W' x) :=
              Finset.sum_le_sum fun x _ =>
                mul_le_mul_of_nonneg_left (tvDistance_map_le proj _ _) ((condX v).nonneg x)
          _ ≤ ∑ x : X, (condX v).pmf x * ((k : ℝ) * τ) :=
              Finset.sum_le_sum fun x _ =>
                mul_le_mul_of_nonneg_left (hτ_ge x) ((condX v).nonneg x)
          _ = (k : ℝ) * τ := by rw [← Finset.sum_mul, (condX v).sum_one, one_mul]
      have hmono := audenaert_modulus_monotoneOn hA_ge2
        ⟨tvDistance_nonneg _ _, htv.trans (hτ_half.trans h1mA)⟩
        ⟨hkτ_nonneg, hτ_half.trans h1mA⟩ htv
      calc |shannonEntropy (condZ W v) - shannonEntropy (condZ W' v)|
          ≤ tvDistance (condZ W v) (condZ W' v) * Real.logb 2 ((Fintype.card Z : ℝ) - 1) +
              binaryEntropy (tvDistance (condZ W v) (condZ W' v)) :=
            shannonEntropy_continuity_audenaert _ _ hcard2
        _ ≤ (k : ℝ) * τ * Real.logb 2 ((Fintype.card Z : ℝ) - 1) +
              binaryEntropy ((k : ℝ) * τ) := hmono
        _ ≤ (k : ℝ) * τ * ((k : ℝ) * log2 (M : ℝ)) + binaryEntropy ((k : ℝ) * τ) :=
            add_le_add (mul_le_mul_of_nonneg_left hlog_le hkτ_nonneg) le_rfl
    calc |∑ v : V, (Pin.fst.pmf v * shannonEntropy (condZ W v) -
            Pin.fst.pmf v * shannonEntropy (condZ W' v))|
        ≤ ∑ v : V, |Pin.fst.pmf v * shannonEntropy (condZ W v) -
            Pin.fst.pmf v * shannonEntropy (condZ W' v)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ v : V, Pin.fst.pmf v * |shannonEntropy (condZ W v) - shannonEntropy (condZ W' v)| := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (Pin.fst.nonneg v)]
      _ ≤ ∑ v : V, Pin.fst.pmf v *
            ((k : ℝ) * τ * ((k : ℝ) * log2 (M : ℝ)) + binaryEntropy ((k : ℝ) * τ)) :=
          Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left (hpoint v) (Pin.fst.nonneg v)
      _ = (k : ℝ) * τ * ((k : ℝ) * log2 (M : ℝ)) + binaryEntropy ((k : ℝ) * τ) := by
          rw [← Finset.sum_mul, Pin.fst.sum_one, one_mul]

/-- Conditional mutual information `I(A; Z | B) = H(Z | B) - H(Z | A, B)`. -/
theorem condMutualInfo_eq_sub_condEntropy {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] (P : ProbDist (α × β × γ)) :
    condMutualInfo P =
      condEntropy (P.map (fun t => (t.2.1, t.2.2))) -
      condEntropy (P.map (fun t => (t.2.1, (t.1, t.2.2)))) := by
  classical
  unfold condMutualInfo condEntropy
  have h1 : (P.map (fun t => (t.2.1, t.2.2))).snd = P.map (fun t => t.2.2) := by
    refine probDist_ext fun c => ?_
    simp only [ProbDist.snd, ProbDist.map]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hc : t.2.2 = c
    · subst hc
      rw [ite_eq_left rfl, Finset.sum_eq_single t.2.1]
      · simp
      · intro b _ hb; simp [Prod.ext_iff, Ne.symm hb]
      · simp
    · rw [ite_eq_right hc]
      exact Finset.sum_eq_zero fun b _ => by simp [Prod.ext_iff, hc]
  have h2 : (P.map (fun t => (t.2.1, (t.1, t.2.2)))).snd = P.map (fun t => (t.1, t.2.2)) := by
    refine probDist_ext fun ac => ?_
    simp only [ProbDist.snd, ProbDist.map]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hac : (t.1, t.2.2) = ac
    · subst hac
      rw [ite_eq_left rfl, Finset.sum_eq_single t.2.1]
      · simp
      · intro b _ hb; simp [Prod.ext_iff, Ne.symm hb]
      · simp
    · rw [ite_eq_right hac]
      exact Finset.sum_eq_zero fun b _ => by simp [Prod.ext_iff, hac]
  have h3 : shannonEntropy (P.map (fun t => (t.2.1, (t.1, t.2.2)))) = shannonEntropy P := by
    refine shannonEntropy_map_injective P ?_
    intro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)
  rw [h1, h2, h3]
  ring

/-! ### 5. Euclidean distance, directed excess, and Theorem 2 (Uniform Hausdorff Continuity) -/

/-- Euclidean distance on the rate plane `ℝ × ℝ`. -/
noncomputable def euclidDist (r s : ℝ × ℝ) : ℝ :=
  Real.sqrt ((r.1 - s.1) ^ 2 + (r.2 - s.2) ^ 2)

theorem euclidDist_nonneg (r s : ℝ × ℝ) : 0 ≤ euclidDist r s :=
  Real.sqrt_nonneg _

theorem euclidDist_comm (r s : ℝ × ℝ) : euclidDist r s = euclidDist s r := by
  unfold euclidDist; congr 1; ring

theorem euclidDist_le_of_coord_le {r s : ℝ × ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h1 : |r.1 - s.1| ≤ δ) (h2 : |r.2 - s.2| ≤ δ) :
    euclidDist r s ≤ Real.sqrt 2 * δ := by
  unfold euclidDist
  have hsq1 : (r.1 - s.1) ^ 2 ≤ δ ^ 2 := by nlinarith [sq_abs (r.1 - s.1), abs_nonneg (r.1 - s.1)]
  have hsq2 : (r.2 - s.2) ^ 2 ≤ δ ^ 2 := by nlinarith [sq_abs (r.2 - s.2), abs_nonneg (r.2 - s.2)]
  calc Real.sqrt ((r.1 - s.1) ^ 2 + (r.2 - s.2) ^ 2)
      ≤ Real.sqrt (2 * δ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt 2 * Real.sqrt (δ ^ 2) := Real.sqrt_mul (by norm_num) _
    _ = Real.sqrt 2 * δ := by rw [Real.sqrt_sq hδ]

/-- The explicit auxiliary-free Hausdorff modulus `δ_k(τ)` in bits (eq. (19) of the paper):
    `δ_k(τ) = 6 k τ log₂ M + 6 h₂(k τ) / k`. -/
noncomputable def hkModulus (M k : ℕ) (τ : ℝ) : ℝ :=
  6 * (k : ℝ) * τ * log2 (M : ℝ) + 6 * binaryEntropy ((k : ℝ) * τ) / (k : ℝ)

/-- Helper: conditional entropy perturbation for an arbitrary channel-independent input law
    `PinRaw : ProbDist InType`, input projection `getX : InType → X`, conditioning map `f : InType → V`,
    and output projection `proj : Y → Z`. -/
private theorem condEntropy_icJoint_perturb_le {InType V X Y Z : Type*}
    [Fintype InType] [Fintype V] [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Z]
    (PinRaw : ProbDist InType) (getX : InType → X) (f : InType → V)
    (W W' : DMC X Y) (proj : Y → Z)
    {M k : ℕ} (hk : 1 ≤ k) (hZ : Fintype.card Z ≤ M ^ k)
    {τ : ℝ} (hτ_ge : ∀ x, tvDistance (dmcRow W x) (dmcRow W' x) ≤ (k : ℝ) * τ)
    (hτ0 : 0 ≤ τ) (hτ_half : (k : ℝ) * τ ≤ 1 / 2) :
    let J (U : DMC X Y) : ProbDist (InType × Y) :=
      { pmf := fun sy => PinRaw.pmf sy.1 * U.trans (getX sy.1) sy.2
        nonneg := fun sy => mul_nonneg (PinRaw.nonneg _) (U.nonneg _ _)
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, U.sum_one, mul_one, PinRaw.sum_one] }
    |condEntropy ((J W).map (fun sy => (proj sy.2, f sy.1))) -
     condEntropy ((J W').map (fun sy => (proj sy.2, f sy.1)))| ≤
      (k : ℝ) * τ * ((k : ℝ) * log2 (M : ℝ)) + binaryEntropy ((k : ℝ) * τ) := by
  intro J
  let Pin : ProbDist (V × X) := PinRaw.map (fun s => (f s, getX s))
  have hmap (U : DMC X Y) :
      (J U).map (fun sy => (proj sy.2, f sy.1)) =
      (ProbDist.mk
        (fun vx_y : (V × X) × Y => Pin.pmf vx_y.1 * U.trans vx_y.1.2 vx_y.2)
        (fun vx_y => mul_nonneg (Pin.nonneg _) (U.nonneg _ _))
        (by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, U.sum_one, mul_one, Pin.sum_one])).map
        (fun vx_y => (proj vx_y.2, vx_y.1.1)) := by
    classical
    refine probDist_ext fun ⟨z, v⟩ => ?_
    simp only [ProbDist.map, Pin, J]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    symm
    calc ∑ a : V, ∑ b : X, ∑ y : Y,
          (if (proj y, a) = (z, v) then
            (∑ s : InType, if (f s, getX s) = (a, b) then PinRaw.pmf s * U.trans b y else 0)
          else 0)
        = ∑ a : V, ∑ b : X, ∑ y : Y, ∑ s : InType,
          if (proj y, a) = (z, v) ∧ (f s, getX s) = (a, b) then PinRaw.pmf s * U.trans b y else 0 := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun y _ => ?_
          split_ifs with hya
          · refine Finset.sum_congr rfl fun s _ => by simp [hya]
          · simp [hya]
      _ = ∑ s : InType, ∑ y : Y, ∑ a : V, ∑ b : X,
          if (proj y, a) = (z, v) ∧ (f s, getX s) = (a, b) then PinRaw.pmf s * U.trans b y else 0 := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext y; arg 2; ext b; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ s : InType, ∑ y : Y,
          if (proj y, f s) = (z, v) then PinRaw.pmf s * U.trans (getX s) y else 0 := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_eq_single (f s)]
          · rw [Finset.sum_eq_single (getX s)]
            · simp
            · intro b _ hb; simp [Prod.ext_iff, Ne.symm hb]
            · simp
          · intro a _ ha
            refine Finset.sum_eq_zero fun b _ => ?_
            simp [Prod.ext_iff, Ne.symm ha]
          · simp
  rw [hmap W, hmap W']
  exact condEntropy_channel_perturb_le Pin W W' proj hk hZ hτ_ge hτ0 hτ_half

/-- Helper: conditional mutual information perturbation under channel perturbation. -/
private theorem condMutualInfo_icJoint_perturb_le {InType A B X Y Z : Type*}
    [Fintype InType] [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Z]
    (PinRaw : ProbDist InType) (getX : InType → X) (fA : InType → A) (fB : InType → B)
    (W W' : DMC X Y) (proj : Y → Z)
    {M k : ℕ} (hk : 1 ≤ k) (hZ : Fintype.card Z ≤ M ^ k)
    {τ : ℝ} (hτ_ge : ∀ x, tvDistance (dmcRow W x) (dmcRow W' x) ≤ (k : ℝ) * τ)
    (hτ0 : 0 ≤ τ) (hτ_half : (k : ℝ) * τ ≤ 1 / 2) :
    let J (U : DMC X Y) : ProbDist (InType × Y) :=
      { pmf := fun sy => PinRaw.pmf sy.1 * U.trans (getX sy.1) sy.2
        nonneg := fun sy => mul_nonneg (PinRaw.nonneg _) (U.nonneg _ _)
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, U.sum_one, mul_one, PinRaw.sum_one] }
    |condMutualInfo ((J W).map (fun sy => (fA sy.1, proj sy.2, fB sy.1))) -
     condMutualInfo ((J W').map (fun sy => (fA sy.1, proj sy.2, fB sy.1)))| ≤
      2 * ((k : ℝ) * τ * ((k : ℝ) * log2 (M : ℝ)) + binaryEntropy ((k : ℝ) * τ)) := by
  intro J
  rw [condMutualInfo_eq_sub_condEntropy, condMutualInfo_eq_sub_condEntropy]
  simp only [map_comp_eq, Function.comp_def]
  have h1 := condEntropy_icJoint_perturb_le PinRaw getX fB W W' proj hk hZ hτ_ge hτ0 hτ_half
  have h2 := condEntropy_icJoint_perturb_le PinRaw getX (fun s => (fA s, fB s)) W W' proj hk hZ hτ_ge hτ0 hτ_half
  have htri : ∀ x₁ y₁ x₂ y₂ : ℝ, |(x₁ - y₁) - (x₂ - y₂)| ≤ |x₁ - x₂| + |y₁ - y₂| := fun x₁ y₁ x₂ y₂ => by
    have : (x₁ - y₁) - (x₂ - y₂) = (x₁ - x₂) + (y₂ - y₁) := by ring
    rw [this]
    calc |(x₁ - x₂) + (y₂ - y₁)| ≤ |x₁ - x₂| + |y₂ - y₁| := abs_add_le _ _
      _ = |x₁ - x₂| + |y₁ - y₂| := by rw [abs_sub_comm y₂ y₁]
  dsimp only [J] at h1 h2 ⊢
  exact (htri _ _ _ _).trans (by linarith)

private theorem probDist_map_equiv {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : α ≃ β) (P : ProbDist α) (Q : ProbDist β) (g : α → γ)
    (hPQ : ∀ a, Q.pmf (e a) = P.pmf a) :
    Q.map (fun b => g (e.symm b)) = P.map g := by
  classical
  refine probDist_ext fun c => ?_
  simp only [ProbDist.map]
  exact (Fintype.sum_equiv e _ _ (fun a => by simp [hPQ a])).symm

/-- Core single-point perturbation of `hanKobayashiRegion (icPower W' k)` into
    `hanKobayashiRegion (icPower W k)`. -/
theorem hanKobayashiRegion_icPower_perturb {X₁ X₂ Y₁ Y₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    [Nonempty X₁] [Nonempty X₂] [Nonempty Y₁] [Nonempty Y₂]
    (W W' : InterferenceChannel X₁ X₂ Y₁ Y₂) {k : ℕ} (hk : 1 ≤ k)
    (hτ : (k : ℝ) * icTvDist W W' ≤ 1 / 2)
    {r : ℝ × ℝ} (hr : r ∈ hanKobayashiRegion (icPower W' k)) :
    let M := max (Fintype.card Y₁) (Fintype.card Y₂)
    let δ := 6 * ((k : ℝ) * icTvDist W W' * ((k : ℝ) * log2 (M : ℝ)) +
      binaryEntropy ((k : ℝ) * icTvDist W W'))
    (max (r.1 - δ) 0, max (r.2 - δ) 0) ∈ hanKobayashiRegion (icPower W k) := by
  intro M δ
  obtain ⟨hr1, hr2, kQ, kU₁, kU₂, Pq, P₁, P₂, h7⟩ := hr
  refine ⟨le_max_right _ _, le_max_right _ _, kQ, kU₁, kU₂, Pq, P₁, P₂, ?_⟩
  let τ := icTvDist W W'
  have hτ0 : 0 ≤ τ := icTvDist_nonneg W W'
  have hM1 : Fintype.card (Fin k → Y₁) ≤ M ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_left (le_max_left _ _) k
  have hM2 : Fintype.card (Fin k → Y₂) ≤ M ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_left (le_max_right _ _) k
  let φ := (k : ℝ) * τ * ((k : ℝ) * log2 (M : ℝ)) + binaryEntropy ((k : ℝ) * τ)
  have hφ0 : 0 ≤ φ := by
    have hM_ge1 : 1 ≤ M := le_trans Fintype.card_pos (le_max_left _ _)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogM : 0 ≤ log2 (M : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hM_ge1)) hlog2_pos.le
    have hbin : 0 ≤ binaryEntropy ((k : ℝ) * τ) :=
      add_nonneg (negPLogP_nonneg (by linarith))
        (negPLogP_nonneg (by linarith [mul_nonneg (Nat.cast_nonneg k) hτ0]))
    exact add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hτ0)
      (mul_nonneg (Nat.cast_nonneg k) hlogM)) hbin
  let InType := Fin kQ × (Fin kU₁ × (Fin k → X₁)) × (Fin kU₂ × (Fin k → X₂))
  let PinRaw : ProbDist InType :=
    { pmf := fun t => Pq.pmf t.1 * (P₁ t.1).pmf t.2.1 * (P₂ t.1).pmf t.2.2
      nonneg := fun t => mul_nonneg (mul_nonneg (Pq.nonneg _) ((P₁ _).nonneg _)) ((P₂ _).nonneg _)
      sum_one := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have h2 : ∀ q, ∑ u₂ : Fin kU₂, ∑ x₂ : Fin k → X₂, (P₂ q).pmf (u₂, x₂) = 1 :=
          fun q => by rw [← Fintype.sum_prod_type]; exact (P₂ q).sum_one
        simp_rw [← Finset.mul_sum, h2, mul_one]
        have h1 : ∀ q, ∑ u₁ : Fin kU₁, ∑ x₁ : Fin k → X₁, (P₁ q).pmf (u₁, x₁) = 1 :=
          fun q => by rw [← Fintype.sum_prod_type]; exact (P₁ q).sum_one
        simp_rw [← Finset.mul_sum, h1, mul_one, Pq.sum_one] }
  let getX : InType → (Fin k → X₁) × (Fin k → X₂) := fun s => (s.2.1.2, s.2.2.2)
  let Jpair (U : InterferenceChannel X₁ X₂ Y₁ Y₂) :
      ProbDist (InType × ((Fin k → Y₁) × (Fin k → Y₂))) :=
    { pmf := fun sy => PinRaw.pmf sy.1 * (icPower U k).trans (getX sy.1) sy.2
      nonneg := fun sy => mul_nonneg (PinRaw.nonneg _) ((icPower U k).nonneg _ _)
      sum_one := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, (icPower U k).sum_one, mul_one, PinRaw.sum_one] }
  let J (U : InterferenceChannel X₁ X₂ Y₁ Y₂) :
      ProbDist (Fin kQ × (Fin kU₁ × (Fin k → X₁)) × (Fin kU₂ × (Fin k → X₂)) ×
        ((Fin k → Y₁) × (Fin k → Y₂))) :=
    { pmf := fun t => Pq.pmf t.1 * (P₁ t.1).pmf t.2.1 * (P₂ t.1).pmf t.2.2.1 *
        (icPower U k).trans (t.2.1.2, t.2.2.1.2) t.2.2.2
      nonneg := fun t => mul_nonneg (mul_nonneg (mul_nonneg (Pq.nonneg _)
        ((P₁ _).nonneg _)) ((P₂ _).nonneg _)) ((icPower U k).nonneg _ _)
      sum_one := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have hW : ∀ x₁ x₂, ∑ y₁ : Fin k → Y₁, ∑ y₂ : Fin k → Y₂,
            (icPower U k).trans (x₁, x₂) (y₁, y₂) = 1 :=
          fun x₁ x₂ => by rw [← Fintype.sum_prod_type]; exact (icPower U k).sum_one (x₁, x₂)
        simp_rw [← Finset.mul_sum, hW, mul_one]
        have h2 : ∀ q, ∑ u₂ : Fin kU₂, ∑ x₂ : Fin k → X₂, (P₂ q).pmf (u₂, x₂) = 1 :=
          fun q => by rw [← Fintype.sum_prod_type]; exact (P₂ q).sum_one
        simp_rw [← Finset.mul_sum, h2, mul_one]
        have h1 : ∀ q, ∑ u₁ : Fin kU₁, ∑ x₁ : Fin k → X₁, (P₁ q).pmf (u₁, x₁) = 1 :=
          fun q => by rw [← Fintype.sum_prod_type]; exact (P₁ q).sum_one
        simp_rw [← Finset.mul_sum, h1, mul_one, Pq.sum_one] }
  let eJ : (InType × ((Fin k → Y₁) × (Fin k → Y₂))) ≃
      (Fin kQ × (Fin kU₁ × (Fin k → X₁)) × (Fin kU₂ × (Fin k → X₂)) ×
        ((Fin k → Y₁) × (Fin k → Y₂))) :=
    { toFun := fun ⟨⟨q, ux₁, ux₂⟩, y⟩ => (q, ux₁, ux₂, y)
      invFun := fun ⟨q, ux₁, ux₂, y⟩ => ((q, ux₁, ux₂), y)
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  have heJ (U : InterferenceChannel X₁ X₂ Y₁ Y₂) :
      ∀ a, (J U).pmf (eJ a) = (Jpair U).pmf a := fun ⟨⟨_, _, _⟩, _⟩ => rfl
  have ha1 : |condMutualInfo ((J W).map (fun t => (t.2.1.2, t.2.2.2.1, (t.2.2.1.1, t.1)))) -
      condMutualInfo ((J W').map (fun t => (t.2.1.2, t.2.2.2.1, (t.2.2.1.1, t.1))))| ≤ 2 * φ := by
    have hW := probDist_map_equiv eJ (Jpair W) (J W) (fun sy => (sy.1.2.1.2, sy.2.1, (sy.1.2.2.1, sy.1.1))) (heJ W)
    have hW' := probDist_map_equiv eJ (Jpair W') (J W') (fun sy => (sy.1.2.1.2, sy.2.1, (sy.1.2.2.1, sy.1.1))) (heJ W')
    dsimp only [eJ, Equiv.coe_fn_symm_mk] at hW hW'
    rw [hW, hW']
    exact condMutualInfo_icJoint_perturb_le PinRaw getX (fun s => s.2.1.2) (fun s => (s.2.2.1, s.1))
      (icPower W k) (icPower W' k) Prod.fst hk hM1 (icPower_tvDistance_le W W' k) hτ0 hτ
  have ha2 : |condMutualInfo ((J W).map (fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.1)))) -
      condMutualInfo ((J W').map (fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.1))))| ≤ 2 * φ := by
    have hW := probDist_map_equiv eJ (Jpair W) (J W) (fun sy => (sy.1.2.2.2, sy.2.2, (sy.1.2.1.1, sy.1.1))) (heJ W)
    have hW' := probDist_map_equiv eJ (Jpair W') (J W') (fun sy => (sy.1.2.2.2, sy.2.2, (sy.1.2.1.1, sy.1.1))) (heJ W')
    dsimp only [eJ, Equiv.coe_fn_symm_mk] at hW hW'
    rw [hW, hW']
    exact condMutualInfo_icJoint_perturb_le PinRaw getX (fun s => s.2.2.2) (fun s => (s.2.1.1, s.1))
      (icPower W k) (icPower W' k) Prod.snd hk hM2 (icPower_tvDistance_le W W' k) hτ0 hτ
  have hb1 : |condMutualInfo ((J W).map (fun t => ((t.2.1.2, t.2.2.1.1), t.2.2.2.1, t.1))) -
      condMutualInfo ((J W').map (fun t => ((t.2.1.2, t.2.2.1.1), t.2.2.2.1, t.1)))| ≤ 2 * φ := by
    have hW := probDist_map_equiv eJ (Jpair W) (J W) (fun sy => ((sy.1.2.1.2, sy.1.2.2.1), sy.2.1, sy.1.1)) (heJ W)
    have hW' := probDist_map_equiv eJ (Jpair W') (J W') (fun sy => ((sy.1.2.1.2, sy.1.2.2.1), sy.2.1, sy.1.1)) (heJ W')
    dsimp only [eJ, Equiv.coe_fn_symm_mk] at hW hW'
    rw [hW, hW']
    exact condMutualInfo_icJoint_perturb_le PinRaw getX (fun s => (s.2.1.2, s.2.2.1)) (fun s => s.1)
      (icPower W k) (icPower W' k) Prod.fst hk hM1 (icPower_tvDistance_le W W' k) hτ0 hτ
  have hb2 : |condMutualInfo ((J W).map (fun t => ((t.2.2.1.2, t.2.1.1), t.2.2.2.2, t.1))) -
      condMutualInfo ((J W').map (fun t => ((t.2.2.1.2, t.2.1.1), t.2.2.2.2, t.1)))| ≤ 2 * φ := by
    have hW := probDist_map_equiv eJ (Jpair W) (J W) (fun sy => ((sy.1.2.2.2, sy.1.2.1.1), sy.2.2, sy.1.1)) (heJ W)
    have hW' := probDist_map_equiv eJ (Jpair W') (J W') (fun sy => ((sy.1.2.2.2, sy.1.2.1.1), sy.2.2, sy.1.1)) (heJ W')
    dsimp only [eJ, Equiv.coe_fn_symm_mk] at hW hW'
    rw [hW, hW']
    exact condMutualInfo_icJoint_perturb_le PinRaw getX (fun s => (s.2.2.2, s.2.1.1)) (fun s => s.1)
      (icPower W k) (icPower W' k) Prod.snd hk hM2 (icPower_tvDistance_le W W' k) hτ0 hτ
  have hc1 : |condMutualInfo ((J W).map (fun t => (t.2.1.2, t.2.2.2.1, (t.2.1.1, t.2.2.1.1, t.1)))) -
      condMutualInfo ((J W').map (fun t => (t.2.1.2, t.2.2.2.1, (t.2.1.1, t.2.2.1.1, t.1))))| ≤ 2 * φ := by
    have hW := probDist_map_equiv eJ (Jpair W) (J W) (fun sy => (sy.1.2.1.2, sy.2.1, (sy.1.2.1.1, sy.1.2.2.1, sy.1.1))) (heJ W)
    have hW' := probDist_map_equiv eJ (Jpair W') (J W') (fun sy => (sy.1.2.1.2, sy.2.1, (sy.1.2.1.1, sy.1.2.2.1, sy.1.1))) (heJ W')
    dsimp only [eJ, Equiv.coe_fn_symm_mk] at hW hW'
    rw [hW, hW']
    exact condMutualInfo_icJoint_perturb_le PinRaw getX (fun s => s.2.1.2)
      (fun s => (s.2.1.1, s.2.2.1, s.1))
      (icPower W k) (icPower W' k) Prod.fst hk hM1 (icPower_tvDistance_le W W' k) hτ0 hτ
  have hc2 : |condMutualInfo ((J W).map (fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.2.2.1.1, t.1)))) -
      condMutualInfo ((J W').map (fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.2.2.1.1, t.1))))| ≤ 2 * φ := by
    have hW := probDist_map_equiv eJ (Jpair W) (J W) (fun sy => (sy.1.2.2.2, sy.2.2, (sy.1.2.1.1, sy.1.2.2.1, sy.1.1))) (heJ W)
    have hW' := probDist_map_equiv eJ (Jpair W') (J W') (fun sy => (sy.1.2.2.2, sy.2.2, (sy.1.2.1.1, sy.1.2.2.1, sy.1.1))) (heJ W')
    dsimp only [eJ, Equiv.coe_fn_symm_mk] at hW hW'
    rw [hW, hW']
    exact condMutualInfo_icJoint_perturb_le PinRaw getX (fun s => s.2.2.2)
      (fun s => (s.2.1.1, s.2.2.1, s.1))
      (icPower W k) (icPower W' k) Prod.snd hk hM2 (icPower_tvDistance_le W W' k) hτ0 hτ
  have hd1 : |condMutualInfo ((J W).map (fun t => ((t.2.1.2, t.2.2.1.1), t.2.2.2.1, (t.2.1.1, t.1)))) -
      condMutualInfo ((J W').map (fun t => ((t.2.1.2, t.2.2.1.1), t.2.2.2.1, (t.2.1.1, t.1))))| ≤ 2 * φ := by
    have hW := probDist_map_equiv eJ (Jpair W) (J W) (fun sy => ((sy.1.2.1.2, sy.1.2.2.1), sy.2.1, (sy.1.2.1.1, sy.1.1))) (heJ W)
    have hW' := probDist_map_equiv eJ (Jpair W') (J W') (fun sy => ((sy.1.2.1.2, sy.1.2.2.1), sy.2.1, (sy.1.2.1.1, sy.1.1))) (heJ W')
    dsimp only [eJ, Equiv.coe_fn_symm_mk] at hW hW'
    rw [hW, hW']
    exact condMutualInfo_icJoint_perturb_le PinRaw getX (fun s => (s.2.1.2, s.2.2.1))
      (fun s => (s.2.1.1, s.1))
      (icPower W k) (icPower W' k) Prod.fst hk hM1 (icPower_tvDistance_le W W' k) hτ0 hτ
  have hd2 : |condMutualInfo ((J W).map (fun t => ((t.2.2.1.2, t.2.1.1), t.2.2.2.2, (t.2.2.1.1, t.1)))) -
      condMutualInfo ((J W').map (fun t => ((t.2.2.1.2, t.2.1.1), t.2.2.2.2, (t.2.2.1.1, t.1))))| ≤ 2 * φ := by
    have hW := probDist_map_equiv eJ (Jpair W) (J W) (fun sy => ((sy.1.2.2.2, sy.1.2.1.1), sy.2.2, (sy.1.2.2.1, sy.1.1))) (heJ W)
    have hW' := probDist_map_equiv eJ (Jpair W') (J W') (fun sy => ((sy.1.2.2.2, sy.1.2.1.1), sy.2.2, (sy.1.2.2.1, sy.1.1))) (heJ W')
    dsimp only [eJ, Equiv.coe_fn_symm_mk] at hW hW'
    rw [hW, hW']
    exact condMutualInfo_icJoint_perturb_le PinRaw getX (fun s => (s.2.2.2, s.2.1.1))
      (fun s => (s.2.2.1, s.1))
      (icPower W k) (icPower W' k) Prod.snd hk hM2 (icPower_tvDistance_le W W' k) hτ0 hτ
  have hδ_eq : δ = 6 * φ := rfl
  let a1W := condMutualInfo ((J W).map (fun t => (t.2.1.2, t.2.2.2.1, (t.2.2.1.1, t.1))))
  let a2W := condMutualInfo ((J W).map (fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.1))))
  let b1W := condMutualInfo ((J W).map (fun t => ((t.2.1.2, t.2.2.1.1), t.2.2.2.1, t.1)))
  let b2W := condMutualInfo ((J W).map (fun t => ((t.2.2.1.2, t.2.1.1), t.2.2.2.2, t.1)))
  let c1W := condMutualInfo ((J W).map (fun t => (t.2.1.2, t.2.2.2.1, (t.2.1.1, t.2.2.1.1, t.1))))
  let c2W := condMutualInfo ((J W).map (fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.2.2.1.1, t.1))))
  let d1W := condMutualInfo ((J W).map (fun t => ((t.2.1.2, t.2.2.1.1), t.2.2.2.1, (t.2.1.1, t.1))))
  let d2W := condMutualInfo ((J W).map (fun t => ((t.2.2.1.2, t.2.1.1), t.2.2.2.2, (t.2.2.1.1, t.1))))
  let a1W' := condMutualInfo ((J W').map (fun t => (t.2.1.2, t.2.2.2.1, (t.2.2.1.1, t.1))))
  let a2W' := condMutualInfo ((J W').map (fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.1))))
  let b1W' := condMutualInfo ((J W').map (fun t => ((t.2.1.2, t.2.2.1.1), t.2.2.2.1, t.1)))
  let b2W' := condMutualInfo ((J W').map (fun t => ((t.2.2.1.2, t.2.1.1), t.2.2.2.2, t.1)))
  let c1W' := condMutualInfo ((J W').map (fun t => (t.2.1.2, t.2.2.2.1, (t.2.1.1, t.2.2.1.1, t.1))))
  let c2W' := condMutualInfo ((J W').map (fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.2.2.1.1, t.1))))
  let d1W' := condMutualInfo ((J W').map (fun t => ((t.2.1.2, t.2.2.1.1), t.2.2.2.1, (t.2.1.1, t.1))))
  let d2W' := condMutualInfo ((J W').map (fun t => ((t.2.2.1.2, t.2.1.1), t.2.2.2.2, (t.2.2.1.1, t.1))))
  have ha1' : |a1W - a1W'| ≤ 2 * φ := ha1
  have ha2' : |a2W - a2W'| ≤ 2 * φ := ha2
  have hb1' : |b1W - b1W'| ≤ 2 * φ := hb1
  have hb2' : |b2W - b2W'| ≤ 2 * φ := hb2
  have hc1' : |c1W - c1W'| ≤ 2 * φ := hc1
  have hc2' : |c2W - c2W'| ≤ 2 * φ := hc2
  have hd1' : |d1W - d1W'| ≤ 2 * φ := hd1
  have hd2' : |d2W - d2W'| ≤ 2 * φ := hd2
  have hhr : HKineq a1W' a2W' (b1W' + c2W') (c1W' + b2W') (d1W' + d2W')
      (b1W' + c1W' + d2W') (b2W' + c2W' + d1W') r.1 r.2 := ⟨hr1, hr2, h7⟩
  have hshift := hk_shift (δ := δ) (by linarith)
    (a₁ := a1W) (a₂ := a2W) (s₁ := b1W + c2W) (s₂ := c1W + b2W) (s₃ := d1W + d2W)
    (t₁ := b1W + c1W + d2W) (t₂ := b2W + c2W + d1W)
    ⟨condMutualInfo_nonneg _, condMutualInfo_nonneg _,
      add_nonneg (condMutualInfo_nonneg _) (condMutualInfo_nonneg _),
      add_nonneg (condMutualInfo_nonneg _) (condMutualInfo_nonneg _),
      add_nonneg (condMutualInfo_nonneg _) (condMutualInfo_nonneg _),
      add_nonneg (add_nonneg (condMutualInfo_nonneg _) (condMutualInfo_nonneg _)) (condMutualInfo_nonneg _),
      add_nonneg (add_nonneg (condMutualInfo_nonneg _) (condMutualInfo_nonneg _)) (condMutualInfo_nonneg _)⟩
    ⟨by linarith [(abs_le.mp ha1').1, hδ_eq, hφ0], by linarith [(abs_le.mp ha2').1, hδ_eq, hφ0],
      by linarith [(abs_le.mp hb1').1, (abs_le.mp hc2').1, hδ_eq, hφ0],
      by linarith [(abs_le.mp hc1').1, (abs_le.mp hb2').1, hδ_eq, hφ0],
      by linarith [(abs_le.mp hd1').1, (abs_le.mp hd2').1, hδ_eq, hφ0],
      by linarith [(abs_le.mp hb1').1, (abs_le.mp hc1').1, (abs_le.mp hd2').1, hδ_eq, hφ0],
      by linarith [(abs_le.mp hb2').1, (abs_le.mp hc2').1, (abs_le.mp hd1').1, hδ_eq, hφ0]⟩
    hhr
  exact hshift.2.2

/-- **Theorem 2 (`thm:hausdorff-cont`), directed excess bound**:
    For every `k ≥ 1` and all `W, W'` with `k · τ(W, W') ≤ 1/2`, every `r ∈ H_k(W')`
    lies within Euclidean distance `√2 · δ_k(τ(W, W'))` of some `s ∈ H_k(W)`. -/
theorem thm_hausdorff_cont_directed {X₁ X₂ Y₁ Y₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    [Nonempty X₁] [Nonempty X₂] [Nonempty Y₁] [Nonempty Y₂]
    (W W' : InterferenceChannel X₁ X₂ Y₁ Y₂) {k : ℕ} (hk : 1 ≤ k)
    (hτ : (k : ℝ) * icTvDist W W' ≤ 1 / 2) :
    let M := max (Fintype.card Y₁) (Fintype.card Y₂)
    ∀ r ∈ hanKobayashiKLetterRegion k W',
      ∃ s ∈ hanKobayashiKLetterRegion k W,
        euclidDist r s ≤ Real.sqrt 2 * hkModulus M k (icTvDist W W') := by
  intro M r hr
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let δ := 6 * ((k : ℝ) * icTvDist W W' * ((k : ℝ) * log2 (M : ℝ)) +
    binaryEntropy ((k : ℝ) * icTvDist W W'))
  have hδk : δ / (k : ℝ) = hkModulus M k (icTvDist W W') := by
    dsimp [δ, hkModulus]
    field_simp [hk_pos.ne']
  have hδ0 : 0 ≤ hkModulus M k (icTvDist W W') := by
    have hM_ge1 : 1 ≤ M := le_trans Fintype.card_pos (le_max_left _ _)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogM : 0 ≤ log2 (M : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hM_ge1)) hlog2_pos.le
    have hbin : 0 ≤ binaryEntropy ((k : ℝ) * icTvDist W W') :=
      add_nonneg (negPLogP_nonneg (by linarith))
        (negPLogP_nonneg (by linarith [mul_nonneg hk_pos.le (icTvDist_nonneg W W')]))
    dsimp [hkModulus]
    exact add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hk_pos.le) (icTvDist_nonneg W W')) hlogM)
      (div_nonneg (mul_nonneg (by norm_num) hbin) hk_pos.le)
  let f : ℝ × ℝ → ℝ × ℝ := fun p =>
    (max (p.1 - hkModulus M k (icTvDist W W')) 0, max (p.2 - hkModulus M k (icTvDist W W')) 0)
  have hf_cont : Continuous f :=
    ((continuous_fst.sub continuous_const).max continuous_const).prodMk
      ((continuous_snd.sub continuous_const).max continuous_const)
  have hf_maps : MapsTo f
      { p | ((k : ℝ) * p.1, (k : ℝ) * p.2) ∈ hanKobayashiRegion (icPower W' k) }
      { p | ((k : ℝ) * p.1, (k : ℝ) * p.2) ∈ hanKobayashiRegion (icPower W k) } := by
    intro p hp
    have hpert := hanKobayashiRegion_icPower_perturb W W' hk hτ hp
    show ((k : ℝ) * (f p).1, (k : ℝ) * (f p).2) ∈ hanKobayashiRegion (icPower W k)
    have h1 : (k : ℝ) * max (p.1 - hkModulus M k (icTvDist W W')) 0 = max ((k : ℝ) * p.1 - δ) 0 := by
      rw [← hδk, mul_max_of_nonneg _ _ hk_pos.le, mul_zero, mul_sub, mul_div_cancel₀ _ hk_pos.ne']
    have h2 : (k : ℝ) * max (p.2 - hkModulus M k (icTvDist W W')) 0 = max ((k : ℝ) * p.2 - δ) 0 := by
      rw [← hδk, mul_max_of_nonneg _ _ hk_pos.le, mul_zero, mul_sub, mul_div_cancel₀ _ hk_pos.ne']
    simpa only [f, h1, h2] using hpert
  have hr_nonneg : 0 ≤ r.1 ∧ 0 ≤ r.2 := by
    have hbox := InfoTheory.Known.Certificates.DmInterferenceChannelCapacity.hanKobayashiKLetterRegion_subset_box
      (by omega : 0 < k) W' hr
    exact ⟨hbox.1.1, hbox.2.1⟩
  refine ⟨f r, ?_, ?_⟩
  · exact image_closure_subset_closure_image hf_cont ⟨r, hr, rfl⟩ |>
      fun h => closure_mono hf_maps.image_subset h
  · refine euclidDist_le_of_coord_le hδ0 ?_ ?_
    · dsimp only [f]
      rw [abs_le]
      constructor
      · have hle : max (r.1 - hkModulus M k (icTvDist W W')) 0 ≤ r.1 :=
          max_le (by linarith) hr_nonneg.1
        linarith
      · rcases le_total (r.1 - hkModulus M k (icTvDist W W')) 0 with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
    · dsimp only [f]
      rw [abs_le]
      constructor
      · have hle : max (r.2 - hkModulus M k (icTvDist W W')) 0 ≤ r.2 :=
          max_le (by linarith) hr_nonneg.2
        linarith
      · rcases le_total (r.2 - hkModulus M k (icTvDist W W')) 0 with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith

/-- **Theorem 2 (`thm:hausdorff-cont`)**: Symmetric uniform Hausdorff continuity of `H_k(W)`
    in both Euclidean distance and Mathlib's `Metric.hausdorffDist` on `ℝ × ℝ`. -/
theorem thm_hausdorff_cont {X₁ X₂ Y₁ Y₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    [Nonempty X₁] [Nonempty X₂] [Nonempty Y₁] [Nonempty Y₂]
    (W W' : InterferenceChannel X₁ X₂ Y₁ Y₂) {k : ℕ} (hk : 1 ≤ k)
    (hτ : (k : ℝ) * icTvDist W W' ≤ 1 / 2) :
    let M := max (Fintype.card Y₁) (Fintype.card Y₂)
    (∀ r ∈ hanKobayashiKLetterRegion k W,
      ∃ s ∈ hanKobayashiKLetterRegion k W',
        euclidDist r s ≤ Real.sqrt 2 * hkModulus M k (icTvDist W W')) ∧
    (∀ r ∈ hanKobayashiKLetterRegion k W',
      ∃ s ∈ hanKobayashiKLetterRegion k W,
        euclidDist r s ≤ Real.sqrt 2 * hkModulus M k (icTvDist W W')) := by
  refine ⟨?_, thm_hausdorff_cont_directed W W' hk hτ⟩
  have hcomm := thm_hausdorff_cont_directed W' W hk (by rwa [icTvDist_comm])
  simpa only [icTvDist_comm W' W] using hcomm

end InfoTheory.PaperProofs.DmInterferenceChannelBounds

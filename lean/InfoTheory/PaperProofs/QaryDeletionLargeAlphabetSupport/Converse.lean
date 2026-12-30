import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Counts
import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Finite

/-! The consecutive-distinct-run converse. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open MeasureTheory Real ProbabilityTheory Filter
open scoped ENNReal Topology unitInterval NNReal Nat
namespace InfoTheory.PaperProofs.QaryDeletion

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem runWeight_sum [Nonempty α] (hq : 2 ≤ Fintype.card α) {s w : ℝ} (hs : 0 < s) (hw : 0 < w)
    (k : ℕ) : ∑ y : Fin k → α, runWeight (ztp s) w (List.ofFn y) ≤
      exp (Gst (Fintype.card α) w k) := by
  cases k with
  | zero => simp [runWeight]; exact Gst_nonneg _ _ _
  | succ k =>
    refine runWeight_sum_le (ztp_nonneg hs) (by simp [ztp]) (ztp_sum hs) w k (exp_pos _).le
      fun m hm => ?_
    rw [← Wm_eq _ (by omega)]
    exact Wm_le_Gst hq hw (by omega)

theorem runWeight_le [Nonempty α] (hq : 2 ≤ Fintype.card α) {s w : ℝ} (hs : 0 < s) (hw : 0 < w)
    (y : List α) : runWeight (ztp s) w y ≤ exp (Gst (Fintype.card α) w y.length) := by
  refine le_trans ?_ (runWeight_sum hq hs hw y.length)
  have h := Finset.single_le_sum (f := fun z : Fin y.length → α => runWeight (ztp s) w (List.ofFn z))
    (fun z _ => (runWeight_pos hs hw _).le) (Finset.mem_univ y.get)
  simp only [List.ofFn_get] at h
  exact h

theorem runWeight_abs [Nonempty α] (hq : 2 ≤ Fintype.card α) {s w : ℝ} (hs : 0 < s) (hw : 0 < w) :
    ∃ K : ℝ, ∀ y : List α, |-log (runWeight (ztp s) w y)| ≤ K * ((y.length : ℝ) ^ 2 + 1) := by
  set A := log (Fintype.card α) + log (exp s - 1)
  set D := log (exp s - 1) - log w
  refine ⟨Fintype.card α * (1 + |A| + |D|) + |log s| + w, fun y => ?_⟩
  set L : ℝ := (y.length : ℝ) with hL
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  have hL1 : L ≤ L ^ 2 + 1 := by nlinarith [sq_nonneg (L - 1)]
  have hX : 1 ≤ L ^ 2 + 1 := by nlinarith [sq_nonneg L]
  have h1 := runWeight_cost hs hw y
  have h2 : ∑ a, (log ((y.count a)!) + (if a ∈ y then A else 0) + D * extra a y) ≤
      ∑ _a : α, (1 + |A| + |D|) * (L ^ 2 + 1) := by
    refine Finset.sum_le_sum fun a _ => ?_
    have c1 : (y.count a : ℝ) ≤ L := by rw [hL]; exact_mod_cast List.count_le_length
    have c2 : (extra a y : ℝ) ≤ L := by
      rw [hL]; exact_mod_cast (extra_le_count a y).trans ((Nat.sub_le _ _).trans List.count_le_length)
    have c3 : (0:ℝ) ≤ extra a y := Nat.cast_nonneg _
    have c4 : log ((y.count a)!) ≤ L ^ 2 + 1 := by
      have := (log_fact_le (y.count a)).2
      have := pow_le_pow_left₀ (Nat.cast_nonneg (y.count a)) c1 2
      linarith
    have c5 : (if a ∈ y then A else 0) ≤ |A| * (L ^ 2 + 1) := by
      have : |A| ≤ |A| * (L ^ 2 + 1) := le_mul_of_one_le_right (abs_nonneg _) hX
      split
      · exact (le_abs_self A).trans this
      · exact (abs_nonneg A).trans this
    have c6 : D * extra a y ≤ |D| * (L ^ 2 + 1) :=
      (mul_le_mul_of_nonneg_right (le_abs_self D) c3).trans
        (mul_le_mul_of_nonneg_left (c2.trans hL1) (abs_nonneg D))
    linarith
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  have h3 : -(L * log s) ≤ |log s| * (L ^ 2 + 1) := by
    have : -(L * log s) ≤ L * |log s| := by nlinarith [neg_abs_le (log s)]
    nlinarith [mul_le_mul_of_nonneg_left hL1 (abs_nonneg (log s))]
  have h4 : log (runWeight (ztp s) w y) ≤ L ^ 2 * w := by
    have h5 := log_le_log (runWeight_pos hs hw y) (runWeight_le hq hs hw y)
    rw [log_exp] at h5
    exact h5.trans (Gst_le hq hw _)
  have p1 : 0 ≤ (Fintype.card α : ℝ) * (1 + |A| + |D|) * (L ^ 2 + 1) := by positivity
  have p2 : 0 ≤ |log s| * (L ^ 2 + 1) := by positivity
  have p3 : 0 ≤ w * (L ^ 2 + 1) := by positivity
  rw [abs_le]
  constructor <;> nlinarith

section gibbs
variable {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [DiscreteMeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem Gst_integrable (hq : 2 ≤ Fintype.card α) {w : ℝ} (hw : 0 < w) {K : Ω → ℕ}
    (hK : Integrable (fun ω => (K ω : ℝ) ^ 2) μ) :
    Integrable (fun ω => Gst (Fintype.card α) w (K ω)) μ :=
  (hK.mul_const w).mono' .of_discrete (.of_forall fun ω => by
    rw [norm_eq_abs, abs_of_nonneg (Gst_nonneg _ _ _)]; exact Gst_le hq hw _)

theorem runWeight_integrable [Nonempty α] (hq : 2 ≤ Fintype.card α) {s w : ℝ} (hs : 0 < s)
    (hw : 0 < w) {Y : Ω → List α} (hY : Integrable (fun ω => ((Y ω).length : ℝ) ^ 2) μ) :
    Integrable (fun ω => -log (runWeight (ztp s) w (Y ω))) μ := by
  obtain ⟨K, hK⟩ := runWeight_abs (α := α) hq hs hw
  exact ((hY.add (integrable_const 1)).const_mul K).mono' .of_discrete (.of_forall fun ω => hK _)

/-- Output entropy against the normalized run-length test measure. -/
theorem out_ent [Nonempty α] (hq : 2 ≤ Fintype.card α) {s w : ℝ} (hs : 0 < s) (hw : 0 < w)
    {Y : Ω → List α} (hY : Integrable (fun ω => ((Y ω).length : ℝ) ^ 2) μ) :
    ent μ Y ≤ ent μ (fun ω => (Y ω).length) + ∫ ω, -log (runWeight (ztp s) w (Y ω)) ∂μ +
      ∫ ω, Gst (Fintype.card α) w (Y ω).length ∂μ := by
  set L : Ω → ℕ := fun ω => (Y ω).length with hL
  have hY1 : Integrable (fun ω => (L ω : ℝ)) μ :=
    (hY.add (integrable_const 1)).mono' .of_discrete (.of_forall fun ω => by
      rw [Real.norm_natCast]
      change (L ω : ℝ) ≤ (L ω : ℝ) ^ 2 + 1
      nlinarith [sq_nonneg ((L ω : ℝ) - 1)])
  have hi1 := (finEnt_iff _ _).mp (finEnt_nat hY1)
  have hi2 := runWeight_integrable hq hs hw hY
  have hi3 := Gst_integrable (α := α) hq hw (K := L) hY
  let g : List α → ℝ := fun y => pr μ L y.length * (runWeight (ztp s) w y *
    exp (-Gst (Fintype.card α) w y.length))
  have hr (y : List α) : 0 < runWeight (ztp s) w y * exp (-Gst (Fintype.card α) w y.length) :=
    mul_pos (runWeight_pos hs hw y) (exp_pos _)
  have hle : ∀ y, 0 < pr μ Y y → 0 < pr μ L y.length := fun y hy =>
    hy.trans_le (measureReal_mono (by
      intro ω h; simp only [Set.mem_preimage, Set.mem_singleton_iff] at h ⊢; rw [hL, ← h]))
  have ht : ∑' y : List α, ENNReal.ofReal (g y) ≤ 1 := by
    rw [tsum_words]
    refine le_trans (ENNReal.tsum_le_tsum fun k => ?_) (sum_pr μ L).le
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => mul_nonneg (pr_nonneg _ _ _) (hr _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [g, List.length_ofFn]
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    refine mul_le_of_le_one_right (pr_nonneg _ _ _) ?_
    calc _ ≤ exp (Gst (Fintype.card α) w k) * exp (-Gst (Fintype.card α) w k) :=
          mul_le_mul_of_nonneg_right (runWeight_sum hq hs hw k) (exp_pos _).le
      _ = 1 := by rw [← exp_add]; simp
  have hp : ∀ᵐ ω ∂μ, sur μ L ω + (-log (runWeight (ztp s) w (Y ω)) +
      Gst (Fintype.card α) w (L ω)) = -log (g (Y ω)) := by
    filter_upwards [ae_pr_pos μ L] with ω hω
    change _ = -log (pr μ L (L ω) * _)
    rw [log_mul hω.ne' (hr _).ne', log_mul (runWeight_pos hs hw _).ne' (exp_pos _).ne', log_exp,
      sur]
    ring
  have hi23 : Integrable (fun ω => -log (runWeight (ztp s) w (Y ω)) +
    Gst (Fintype.card α) w (L ω)) μ := hi2.add hi3
  have h := (gibbs μ Y (g := g) (fun y => mul_nonneg (pr_nonneg _ _ _) (hr y).le) ht
    (fun y hy => mul_pos (hle y hy) (hr y)) ((hi1.add hi23).congr hp)).2
  rw [← integral_congr_ae hp, integral_add hi1 hi23, integral_add hi2 hi3, ← ent_eq] at h
  linarith
end gibbs

/-- Per-letter converse exponent. -/
def Phi (B s w x : ℝ) : ℝ :=
  log (x / s) - 1 + (B + log (exp s - 1)) * (1 - rdef x) +
    max (-log w + log (exp s - 1) - exp (-x) / (2 * x)) 0 * rdef x

variable [Nonempty α] [MeasurableSpace α] [DiscreteMeasurableSpace α] {n : ℕ}

theorem sq_transfer (r : ℝ≥0) (n : ℕ) :
    Integrable (fun m : Fin n → ℕ => ((∑ i, m i : ℕ) : ℝ) ^ 2) (iid (poissonMeasure r) n) := by
  have h := (pois_sq (n * r)).1
  rw [← pois_total r n] at h
  exact (integrable_map_measure (f := fun m : Fin n → ℕ => ∑ i, m i)
    (g := fun k : ℕ => (k:ℝ) ^ 2) .of_discrete .of_discrete).mp h

/-- Contribution of one letter to the cost minus its count entropy. -/
theorem letter_term {r : ℝ≥0} (hr : 0 < r) {B s w : ℝ} (hs : 0 < s) (x : Fin n → α) (a : α)
    {M : ℝ} (hM : ∀ y : ℝ, 0 < y → y ≤ n * r → Phi B s w y ≤ M) :
    Integrable (fun m => log ((cnt x m a)!) + (if a ∈ copies x m then B + log (exp s - 1) else 0) +
      (log (exp s - 1) - log w) * extra a (copies x m)) (iid (poissonMeasure r) n) ∧
    ∫ m, (log ((cnt x m a)!) + (if a ∈ copies x m then B + log (exp s - 1) else 0) +
      (log (exp s - 1) - log w) * extra a (copies x m)) ∂(iid (poissonMeasure r) n) -
      ent (iid (poissonMeasure r) n) (fun m => cnt x m a) - Fintype.card (Fb x a) * r * log s ≤
      Fintype.card (Fb x a) * r * M +
      exp (-(r * Fintype.card (Fb x a))) / (2 * (r * Fintype.card (Fb x a))) *
        ∫ m, (extra a (copies x m) : ℝ) ∂(iid (poissonMeasure r) n) := by
  set A := B + log (exp s - 1) with hA
  set D := log (exp s - 1) - log w with hD
  set μ := iid (poissonMeasure r) n
  set X : ℝ≥0 := Fintype.card (Fb x a) * r with hX
  have hlaw : μ.map (fun m => cnt x m a) = poissonMeasure X := cnt_law r x a
  have tr (f : ℕ → ℝ) (hf : Integrable f (poissonMeasure X)) :
      Integrable (fun m => f (cnt x m a)) μ ∧ ∫ m, f (cnt x m a) ∂μ = ∫ k, f k ∂(poissonMeasure X) := by
    rw [← hlaw] at hf ⊢
    exact ⟨(integrable_map_measure .of_discrete .of_discrete).mp hf,
      (integral_map .of_discrete .of_discrete).symm⟩
  obtain ⟨i1, e1⟩ := tr _ (pois_fact_integrable X)
  have hocc : ∀ k : ℕ, (if k = 0 then (0:ℝ) else 1) = 1 - if k = 0 then 1 else 0 := fun k => by
    split <;> simp
  have hz : Integrable (fun k : ℕ => if k = 0 then (1:ℝ) else 0) (poissonMeasure X) :=
    bdd_integrable _ 1 fun k => by split <;> simp
  have hz2 : ∫ k : ℕ, (if k = 0 then (1:ℝ) else 0) ∂(poissonMeasure X) = exp (-X) := by
    rw [← real_eq_integral (fun k : ℕ => k = 0)]
    have : {ω : ℕ | ω = 0} = {0} := by ext; simp
    rw [this, poissonMeasure_real_singleton]; simp
  have g2 : Integrable (fun k : ℕ => if k = 0 then (0:ℝ) else A) (poissonMeasure X) :=
    bdd_integrable _ |A| fun k => by split <;> simp
  obtain ⟨i2, e2⟩ := tr _ g2
  have hmem (m : Fin n → ℕ) : (if a ∈ copies x m then A else 0) =
      if cnt x m a = 0 then 0 else A := by
    rw [cnt_copies]
    by_cases h : a ∈ copies x m
    · have : (copies x m).count a ≠ 0 := (List.count_pos_iff.mpr h).ne'
      simp [h, this]
    · simp [h, List.count_eq_zero_of_not_mem h]
  have e2' : ∫ k : ℕ, (if k = 0 then (0:ℝ) else A) ∂(poissonMeasure X) = A * (1 - exp (-X)) := by
    have : ∀ k : ℕ, (if k = 0 then (0:ℝ) else A) = A * (1 - if k = 0 then 1 else 0) := fun k => by
      split <;> simp
    simp_rw [this]
    rw [integral_const_mul, integral_sub (integrable_const _) hz, hz2]; simp
  have hx1 : ∀ k : ℕ, ((k - 1 : ℕ) : ℝ) = (k:ℝ) - (1 - if k = 0 then 1 else 0) := fun k => by
    rcases k with _ | k <;> simp
  have g3 : Integrable (fun k : ℕ => ((k - 1 : ℕ) : ℝ)) (poissonMeasure X) := by
    simp_rw [hx1]; exact (pois_integrable X).sub ((integrable_const _).sub hz)
  obtain ⟨i3, e3⟩ := tr _ g3
  have e3' : ∫ k : ℕ, ((k - 1 : ℕ) : ℝ) ∂(poissonMeasure X) = X - (1 - exp (-X)) := by
    simp_rw [hx1]
    have i0 : Integrable (fun k : ℕ => (1:ℝ) - if k = 0 then 1 else 0) (poissonMeasure X) :=
      (integrable_const _).sub hz
    rw [integral_sub (pois_integrable X) i0, integral_sub (integrable_const _) hz, hz2]
    have h4 : ∫ k : ℕ, (k:ℝ) ∂(poissonMeasure X) = X := pois_mean X
    rw [h4]; simp
  have hle (m : Fin n → ℕ) : (extra a (copies x m) : ℝ) ≤ ((cnt x m a - 1 : ℕ) : ℝ) := by
    rw [cnt_copies]; exact_mod_cast extra_le_count a _
  have i4 : Integrable (fun m => (extra a (copies x m) : ℝ)) μ :=
    i3.mono' .of_discrete (.of_forall fun m => by rw [Real.norm_natCast]; exact hle m)
  have hE1 : ∫ m, (extra a (copies x m) : ℝ) ∂μ ≤ X - (1 - exp (-X)) := by
    rw [← e3', ← e3]; exact integral_mono i4 i3 hle
  have hE0 : 0 ≤ ∫ m, (extra a (copies x m) : ℝ) ∂μ := integral_nonneg fun m => Nat.cast_nonneg _
  have i12 : Integrable (fun m => log ((cnt x m a)!) + if cnt x m a = 0 then 0 else A) μ := i1.add i2
  have i4' := i4.const_mul D
  simp only [hmem]
  refine ⟨i12.add i4', ?_⟩
  rw [integral_add i12 i4', integral_add i1 i2, e1, e2, e2', integral_const_mul]
  have hent : ent μ (fun m => cnt x m a) = ent (poissonMeasure X) (fun k => k) := by
    refine ent_congr fun k => ?_
    rw [← hlaw, pr_map]
  rw [hent, pois_ent]
  set E := ∫ m, (extra a (copies x m) : ℝ) ∂μ
  have hXc : (X:ℝ) = Fintype.card (Fb x a) * r := by rw [hX]; push_cast; rfl
  rw [mul_comm (r:ℝ), ← hXc]
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  rcases Nat.eq_zero_or_pos (Fintype.card (Fb x a)) with h0 | h0
  · have hX0 : (X:ℝ) = 0 := by rw [hXc, h0]; simp
    rw [hX0] at hE1 ⊢
    have : E = 0 := le_antisymm (by simpa using hE1) hE0
    rw [this]; simp
  · have hXp : (0:ℝ) < X := by rw [hXc]; positivity
    have hXn : (X:ℝ) ≤ n * r := by
      rw [hXc]
      refine mul_le_mul_of_nonneg_right ?_ hr'.le
      have := Fintype.card_subtype_le (fun i : Fin n => x i = a)
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hP := mul_le_mul_of_nonneg_left (hM X hXp hXn) hXp.le
    have r1 : (X:ℝ) * (1 - rdef X) = 1 - exp (-X) := by unfold rdef; field_simp; ring
    have r2 : (X:ℝ) * rdef X = X - (1 - exp (-X)) := by unfold rdef; field_simp
    have eP : (X:ℝ) * Phi B s w X = X * (log X - log s) - X + A * (1 - exp (-X)) +
        max (D - exp (-X) / (2 * X)) 0 * (X - (1 - exp (-X))) := by
      rw [Phi, log_div hXp.ne' hs.ne', ← hA,
        show -log w + log (exp s - 1) = D by rw [hD]; ring]
      linear_combination A * r1 + max (D - exp (-X) / (2 * X)) 0 * r2
    rw [eP] at hP
    have h5 : (D - exp (-X) / (2 * X)) * E ≤
        max (D - exp (-X) / (2 * X)) 0 * (X - (1 - exp (-X))) :=
      (mul_le_mul_of_nonneg_right (le_max_left _ 0) hE0).trans
        (mul_le_mul_of_nonneg_left hE1 (le_max_right _ _))
    linarith

/-- For a fixed input word, the expected test cost exceeds the output entropy by at most `t M`. -/
theorem fixed_word (hq : 2 ≤ Fintype.card α) {r : ℝ≥0} (hr : 0 < r) {s w : ℝ} (hs : 0 < s)
    (hw : 0 < w) {M : ℝ}
    (hM : ∀ y : ℝ, 0 < y → y ≤ n * r → Phi (log (Fintype.card α)) s w y ≤ M) (x : Fin n → α) :
    ∫ m, -log (runWeight (ztp s) w (copies x m)) ∂(iid (poissonMeasure r) n) ≤
      ent (iid (poissonMeasure r) n) (copies x) + n * r * M := by
  set μ := iid (poissonMeasure r) n
  have hsq : Integrable (fun m => ((copies x m).length : ℝ) ^ 2) μ := by
    simp only [copies_length]; exact sq_transfer r n
  have hν := pois_integrable r
  have hT (a : α) := letter_term (B := log (Fintype.card α)) (w := w) hr hs x a hM
  have hlen := (total_integrable hν n).mul_const (log s)
  have hsum := integrable_finsetSum Finset.univ fun a _ => (hT a).1
  have h1 : ∫ m, -log (runWeight (ztp s) w (copies x m)) ∂μ ≤
      ∫ m, (∑ a, (log ((cnt x m a)!) + (if a ∈ copies x m then log (Fintype.card α) +
        log (exp s - 1) else 0) + (log (exp s - 1) - log w) * extra a (copies x m)) -
        ((∑ i, m i : ℕ) : ℝ) * log s) ∂μ := by
    refine integral_mono (runWeight_integrable hq hs hw hsq) (hsum.sub hlen) fun m => ?_
    have := runWeight_cost hs hw (copies x m)
    simp only [cnt_copies, ← copies_length x m]
    exact this
  rw [integral_sub hsum hlen, integral_finsetSum _ fun a _ => (hT a).1, integral_mul_const,
    total_mean hν, pois_mean] at h1
  have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => (hT a).2
  have h3 := landmark hr x
  have h4 := cnt_ent hν x
  have hcard : ∑ a, (Fintype.card (Fb x a) : ℝ) = n := by
    rw [← Nat.cast_sum]
    congr 1
    have := Finset.card_eq_sum_card_fiberwise (f := x) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact (Finset.sum_congr rfl fun a _ => Fintype.card_subtype _).trans this.symm
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul] at h2
  rw [hcard] at h2
  linarith

/-- Converse on a fixed horizon with `n` cells. -/
theorem horizon_info (hq : 2 ≤ Fintype.card α) {t : ℝ≥0} (ht : 0 < t) {s w : ℝ} (hs : 0 < s)
    (hw : 0 < w) {M : ℝ} (hM : ∀ y : ℝ, 0 < y → y ≤ t → Phi (log (Fintype.card α)) s w y ≤ M)
    (hn : 0 < n) (P : Measure (Fin n → α)) [IsProbabilityMeasure P] :
    info P (iid (poissonMeasure (t / n)) n) copies ≤
      t * M + (ent (poissonMeasure t) (fun k => k) +
        ∫ k, Gst (Fintype.card α) w k ∂(poissonMeasure t)) := by
  set r : ℝ≥0 := t / n with hrdef
  have hn' : (0:ℝ≥0) < n := by exact_mod_cast hn
  have hr : 0 < r := div_pos ht hn'
  have hnr : (n:ℝ≥0) * r = t := by rw [hrdef]; field_simp
  have hnr' : (n:ℝ) * r = t := by exact_mod_cast hnr
  have hlaw : (iid (poissonMeasure r) n).map (fun m => ∑ i, m i) = poissonMeasure t := by
    rw [pois_total, hnr]
  set μ := iid (poissonMeasure r) n
  have hsq : Integrable (fun z : (Fin n → α) × (Fin n → ℕ) => ((copies z.1 z.2).length : ℝ) ^ 2)
      (P.prod μ) := by
    simp only [copies_length]
    exact (sq_transfer r n).comp_snd P
  have h1 := out_ent hq hs hw hsq
  have e1 : ent (P.prod μ) (fun z => (copies z.1 z.2).length) =
      ent (poissonMeasure t) (fun k => k) := by
    simp only [copies_length]
    rw [← hlaw]
    refine ent_congr fun k => ?_
    rw [pr_snd (κ := P) (μ := μ) (fun m : Fin n → ℕ => ∑ i, m i) k, pr_map]
  have e2 : ∫ z, Gst (Fintype.card α) w (copies z.1 z.2).length ∂(P.prod μ) =
      ∫ k, Gst (Fintype.card α) w k ∂(poissonMeasure t) := by
    simp only [copies_length]
    rw [← hlaw, integral_map .of_discrete .of_discrete]
    simpa using integral_fun_snd (μ := P) (ν := μ)
      (fun m : Fin n → ℕ => Gst (Fintype.card α) w (∑ i, m i))
  have hRi := runWeight_integrable hq hs hw hsq
  have e3 : ∫ z, -log (runWeight (ztp s) w (copies z.1 z.2)) ∂(P.prod μ) ≤
      ∫ x, ent μ (copies x) ∂P + t * M := by
    rw [integral_prod _ hRi]
    have h2 := integral_mono (μ := P)
      (integral_fin fun x => ∫ m, -log (runWeight (ztp s) w (copies x m)) ∂μ)
      ((integral_fin fun x => ent μ (copies x)).add (integrable_const (t * M)))
      (fun x => by
        have := fixed_word hq hr hs hw (n := n) (by rw [hnr']; exact hM) x
        rwa [hnr'] at this)
    simp only [Pi.add_apply] at h2
    rw [integral_add (integral_fin _) (integrable_const _)] at h2
    simp only [integral_const, probReal_univ, one_smul] at h2
    exact h2
  unfold info
  rw [e1, e2] at h1
  linarith

theorem Phi_bdd {B s w : ℝ} (hs : 0 < s) (t : ℝ) : BddAbove (Phi B s w '' Set.Ioc 0 t) := by
  refine ⟨|log (t / s)| + |B + log (exp s - 1)| + |-log w + log (exp s - 1)|, ?_⟩
  rintro _ ⟨y, ⟨hy, hyt⟩, rfl⟩
  have hr0 := rdef_nonneg hy
  have hr1 := rdef_le_one hy
  have a1 : log (y / s) ≤ |log (t / s)| :=
    (log_le_log (div_pos hy hs) (div_le_div_of_nonneg_right hyt hs.le)).trans (le_abs_self _)
  have a2 : (B + log (exp s - 1)) * (1 - rdef y) ≤ |B + log (exp s - 1)| :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (by linarith))
  have a3 : max (-log w + log (exp s - 1) - exp (-y) / (2 * y)) 0 * rdef y ≤
      |-log w + log (exp s - 1)| := by
    have h : max (-log w + log (exp s - 1) - exp (-y) / (2 * y)) 0 ≤
        |-log w + log (exp s - 1)| := by
      refine max_le ?_ (abs_nonneg _)
      have : 0 ≤ exp (-y) / (2 * y) := by positivity
      linarith [le_abs_self (-log w + log (exp s - 1))]
    exact (mul_le_mul_of_nonneg_right h hr0).trans (mul_le_of_le_one_right (abs_nonneg _) hr1)
  unfold Phi
  linarith

omit [DecidableEq α] in
/-- Converse with an explicit bound on the exponent. -/
theorem converse_of_bound (hq : 2 ≤ Fintype.card α) {s w t M : ℝ} (hs : 0 < s) (hw : 0 < w)
    (ht : 0 < t) (hM : ∀ y : ℝ, 0 < y → y ≤ t → Phi (log (Fintype.card α)) s w y ≤ M) :
    ell α ≤ M + (ent (poissonMeasure t.toNNReal) (fun k => k) +
      ∫ k, Gst (Fintype.card α) w k ∂(poissonMeasure t.toNNReal)) / t := by
  classical
  have ht' : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have hc : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
  have h := horizon (α := α) ht' fun n hn P hP =>
    horizon_info hq ht' hs hw (by rw [hc]; exact hM) hn P
  rw [hc] at h
  rw [← sub_le_iff_le_add', le_div_iff₀ ht]
  linarith

omit [DecidableEq α] in
/-- Consecutive-distinct-run converse for every finite alphabet. -/
theorem converse (hq : 2 ≤ Fintype.card α) {s w t : ℝ} (hs : 0 < s) (hw : 0 < w) (ht : 0 < t) :
    ell α ≤ sSup (Phi (log (Fintype.card α)) s w '' Set.Ioc 0 t) +
      (ent (poissonMeasure t.toNNReal) (fun k => k) +
        ∫ k, Gst (Fintype.card α) w k ∂(poissonMeasure t.toNNReal)) / t :=
  converse_of_bound hq hs hw ht fun y hy hyt => le_csSup (Phi_bdd hs t) ⟨y, ⟨hy, hyt⟩, rfl⟩

end InfoTheory.PaperProofs.QaryDeletion
end

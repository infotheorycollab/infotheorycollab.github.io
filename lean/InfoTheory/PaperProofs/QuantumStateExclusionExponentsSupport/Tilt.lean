module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.TypeBound
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Finset Real Filter Topology
variable {J : Type} [Fintype J] {n : ℕ}

def total (f : J → ℝ) (i : Fin n → J) := ∑ k, f (i k)

theorem mass_law {q : J → ℝ} (hq : law q) (n : ℕ) : law (mass (n := n) q) := by
  refine ⟨mass_nonneg hq.1, ?_⟩
  rw [← show (∑ j, q j)^n = 1 by rw [hq.2, one_pow]]
  exact (Fintype.sum_pow q n).symm

theorem expectation_succ (q f : J → ℝ) (g : ℝ → ℝ) (n : ℕ) :
    ∑ i : Fin (n+1) → J, mass q i * g (total f i) =
      ∑ j, ∑ i : Fin n → J, q j * mass q i * g (f j + total f i) := by
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => J)
    (fun i => mass q i * g (total f i)), Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  simp [mass, total, Fin.consEquiv, Fin.sum_univ_succ, Fin.prod_univ_succ]

theorem second_moment {q f : J → ℝ} (hq : law q) (hf : ∑ j, q j * f j = 0) (n : ℕ) :
    ∑ i : Fin n → J, mass q i * (total f i)^2 = n * ∑ j, q j * (f j)^2 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [expectation_succ q f (fun x => x^2), sum_comm]
    have he (i : Fin n → J) : ∑ j, q j * mass q i * (f j + total f i)^2 =
        mass q i * (∑ j, q j * (f j)^2) + mass q i * (total f i)^2 := by
      calc
        _ = ∑ j, (mass q i * (q j * (f j)^2) +
             (2 * mass q i * total f i) * (q j * f j) + q j * (mass q i * (total f i)^2)) :=
          sum_congr rfl fun j _ => by ring
        _ = _ := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul, hq.2, hf]
          ring
    simp_rw [he]
    rw [sum_add_distrib, ← sum_mul, ih, (mass_law hq n).2, Nat.cast_succ]
    ring

theorem abs_moment {q f : J → ℝ} (hq : law q) (hf : ∑ j, q j * f j = 0) (n : ℕ) :
    ∑ i : Fin n → J, mass q i * |total f i| ≤ √(n * ∑ j, q j * (f j)^2) := by
  have h := mass_law hq n
  have hk : (∑ i : Fin n → J, mass q i * |total f i|)^2 ≤
      (∑ i : Fin n → J, mass q i) * ∑ i : Fin n → J, mass q i * (total f i)^2 := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => h.1 i)
      (fun i _ => mul_nonneg (h.1 i) (sq_nonneg _)) ?_
    intro i _
    rw [mul_pow, sq_abs, sq (mass q i), mul_assoc]
  rw [h.2, one_mul, second_moment hq hf] at hk
  exact le_sqrt_of_sq_le hk

theorem exp_expectation {q f : J → ℝ} (hq : law q) {c : ℝ} (hc : ∑ j, q j * f j ≤ c) :
    exp (-c) ≤ ∑ j, q j * exp (-f j) := by
  calc
    _ ≤ exp (-c) * ((c+1) * ∑ j, q j - ∑ j, q j * f j) := by
      rw [hq.2, mul_one]
      exact le_mul_of_one_le_right (exp_pos _).le (by linarith)
    _ = ∑ j, q j * (exp (-c) * (c - f j + 1)) := by
      rw [mul_sum, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ ≤ _ := by
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hq.1 j)
      apply (mul_le_mul_of_nonneg_left (add_one_le_exp (c - f j)) (exp_pos (-c)).le).trans
      rw [← exp_add, show -c + (c - f j) = -f j by ring]

def partitionSum (W L : J → ℝ) (s : ℝ) := ∑ j, W j * exp (-s * L j)

def tilted (W L : J → ℝ) (s : ℝ) (j : J) := W j * exp (-s * L j) / partitionSum W L s

theorem partition_pos {W : J → ℝ} (hw : ∀ j, 0 ≤ W j) (h : 0 < ∑ j, W j)
    (L : J → ℝ) (s : ℝ) : 0 < partitionSum W L s := by
  obtain ⟨j, hk⟩ : ∃ j, 0 < W j := by
    by_contra! hn
    exact h.not_ge (sum_nonpos fun j _ => hn j)
  exact sum_pos' (fun j _ => mul_nonneg (hw j) (exp_pos _).le)
    ⟨j,mem_univ j,mul_pos hk (exp_pos _)⟩

theorem tilted_law {W : J → ℝ} (hw : ∀ j, 0 ≤ W j) (h : 0 < ∑ j, W j)
    (L : J → ℝ) (s : ℝ) : law (tilted W L s) := by
  have hz := partition_pos hw h L s
  refine ⟨fun j => div_nonneg (mul_nonneg (hw j) (exp_pos _).le) hz.le, ?_⟩
  unfold tilted
  rw [← sum_div]
  exact div_self hz.ne'

theorem minimum_tilt {W : J → ℝ} (hw : ∀ j, 0 ≤ W j) (h : 0 < ∑ j, W j)
    (L : J → ℝ) : ∃ s ∈ Set.Icc (0 : ℝ) 1, IsMinOn (partitionSum W L) (Set.Icc 0 1) s ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (t - s) * (∑ j, tilted W L s j * L j) ≤ 0 := by
  have hc : Continuous (partitionSum W L) := by unfold partitionSum; fun_prop
  obtain ⟨s, hs, hm⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    hc.continuousOn
  refine ⟨s,hs,hm,fun t ht => ?_⟩
  have hd : HasDerivAt (partitionSum W L) (∑ j, W j * (exp (-s * L j) * (-1 * L j))) s := by
    exact HasDerivAt.fun_sum fun j _ =>
      (((hasDerivAt_id' s).neg.mul_const (L j)).exp).const_mul (W j)
  have k := hm.isLocalMinOn.hasFDerivWithinAt_nonneg hd.hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc _ _).segment_subset hs ht))
  have he : ∑ j, W j * (exp (-s * L j) * (-1 * L j)) =
      -partitionSum W L s * (∑ j, tilted W L s j * L j) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold tilted
    have hz := partition_pos hw h L s
    field_simp
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, he] at k
  apply le_of_mul_le_mul_left _ (partition_pos hw h L s)
  linarith

def logistic (W L : J → ℝ) (n : ℕ) :=
  ∑ i : Fin n → J, mass W i / (1 + exp (total L i))

omit [Fintype J] in
theorem mass_tilted_aux (W L : J → ℝ) (s : ℝ) (i : Fin n → J) :
    mass (fun j => W j * exp (-s * L j)) i = mass W i * exp (-s * total L i) := by
  simp only [mass, total, prod_mul_distrib, ← exp_sum, mul_sum]

theorem logistic_upper {W : J → ℝ} (hw : ∀ j, 0 ≤ W j) (L : J → ℝ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    logistic W L n ≤ (partitionSum W L s)^n := by
  rw [partitionSum, Fintype.sum_pow]
  refine sum_le_sum fun i _ => ?_
  change mass W i / _ ≤ mass (fun j => W j * exp (-s * L j)) i
  rw [mass_tilted_aux, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (mass_nonneg hw _)
  rw [neg_mul, exp_neg]
  apply inv_anti₀ (exp_pos _)
  rcases le_total (total L i) 0 with h|h
  · exact (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs.1 h)).trans
      (le_add_of_nonneg_right (exp_pos _).le)
  exact (exp_le_exp.mpr (mul_le_of_le_one_left h hs.2)).trans (le_add_of_nonneg_left zero_le_one)

theorem tilted_change {W : J → ℝ} (hw : ∀ j, 0 ≤ W j) (h : 0 < ∑ j, W j)
    (L : J → ℝ) (s : ℝ) (i : Fin n → J) :
    partitionSum W L s ^ n * mass (tilted W L s) i = mass W i * exp (-s * total L i) := by
  rw [← mass_tilted_aux]
  simp only [mass, tilted, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [mul_div_cancel₀ _ (pow_ne_zero n (partition_pos hw h _ _).ne')]

omit [Fintype J] in
theorem centered_bound {s μ : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t - s) * μ ≤ 0) (L : J → ℝ) (i : Fin n → J) :
    exp (-s * total L i) * exp (-|total (fun j => L j - μ) i|) * (1 + exp (total L i)) ≤ 2 := by
  have he : total (fun j => L j - μ) i = total L i - n * μ := by
    simp [total, sum_sub_distrib]
  rw [he, mul_add, mul_one, ← exp_add, ← exp_add]
  have h₀ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n)
    (hm 0 ⟨le_rfl, zero_le_one⟩)
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n)
    (hm 1 ⟨zero_le_one, le_rfl⟩)
  have hleft := mul_le_mul_of_nonneg_left (neg_le_abs (total L i - n * μ)) hs.1
  have hright := mul_le_mul_of_nonneg_left (le_abs_self (total L i - n * μ))
    (sub_nonneg.mpr hs.2)
  have ha := abs_nonneg (total L i - n * μ)
  have hb := mul_le_of_le_one_left ha hs.2
  have hc := mul_nonneg hs.1 ha
  rw [show (2 : ℝ) = 1 + 1 by norm_num]
  exact add_le_add (exp_le_one_iff.mpr (by linarith)) (exp_le_one_iff.mpr (by linarith))

theorem logistic_lower {W : J → ℝ} (hw : ∀ j, 0 ≤ W j) (h : 0 < ∑ j, W j)
    (L : J → ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t - s) * (∑ j, tilted W L s j * L j) ≤ 0) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ n : ℕ,
    partitionSum W L s ^ n * exp (-√(n * V)) / 2 ≤ logistic W L n := by
  let q := tilted W L s
  let μ := ∑ j, q j * L j
  let f := fun j => L j - μ
  have hq := tilted_law hw h L s
  have hq' : law q := hq
  have hf : ∑ j, q j * f j = 0 := by
    simp only [f, mul_sub, sum_sub_distrib, ← sum_mul, hq'.2, one_mul]
    exact sub_self μ
  refine ⟨∑ j, q j * (f j)^2, sum_nonneg fun j _ => mul_nonneg (hq'.1 j) (sq_nonneg _),
    fun n => ?_⟩
  have hv := exp_expectation (mass_law hq' n) (f := fun i => |total f i|)
    (abs_moment hq' hf n)
  have hz := partition_pos hw h L s
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (pow_nonneg hz.le n))
    (by norm_num : (0 : ℝ) ≤ 2)).trans
  rw [mul_sum, sum_div]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc, tilted_change hw h, div_le_div_iff₀ (by norm_num) (by positivity)]
  have hk := mul_le_mul_of_nonneg_left (centered_bound hs hm L i) (mass_nonneg hw i)
  simpa only [mul_assoc] using hk

theorem sqrt_cost_vanish (V : ℝ) :
    Tendsto (fun n : ℕ => (√(n * V) + log 2) / (n : ℝ)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => √V / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have ht : Tendsto (fun n : ℕ => log 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [← zero_add (0 : ℝ)]
  refine (hs.add ht).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [add_div, sqrt_mul (by positivity : 0 ≤ (n : ℝ))]
  congr 1
  rw [div_eq_div_iff (by positivity) (by positivity)]
  nlinarith [congrArg (fun x : ℝ => x * √V) (sq_sqrt (by positivity : 0 ≤ (n : ℝ)))]

/-- A single tilt controls the full logistic sum even for endpoint optima.
The additive correction is at most a square-root term and log 2. -/
theorem logistic_exponent {W : J → ℝ} (hw : ∀ j, 0 ≤ W j) (h : 0 < ∑ j, W j)
    (L : J → ℝ) {E : ℝ} (he : Tendsto (rate (logistic W L)) atTop (𝓝 E)) :
    IsGreatest ((fun s => -log (partitionSum W L s)) '' Set.Icc (0 : ℝ) 1) E := by
  obtain ⟨s, hs, hm, hk⟩ := minimum_tilt hw h L
  obtain ⟨V, _, hv⟩ := logistic_lower hw h L hs hk
  have hz := partition_pos hw h L s
  have hp n : 0 < logistic W L n :=
    lt_of_lt_of_le (by positivity) (hv n)
  have hlo : -log (partitionSum W L s) ≤ E := by
    apply ge_of_tendsto he
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h₀ := log_le_log (hp n) (logistic_upper hw L hs n)
    rw [log_pow] at h₀
    rw [rate, le_div_iff₀ (by positivity)]
    linarith
  have hhi : E ≤ -log (partitionSum W L s) := by
    have hl := (tendsto_const_nhds (x := -log (partitionSum W L s))).add (sqrt_cost_vanish V)
    rw [add_zero] at hl
    refine le_of_tendsto_of_tendsto he hl ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h₀ := log_le_log (by positivity) (hv n)
    rw [log_div (by positivity) (by norm_num), log_mul (by positivity) (by positivity),
      log_exp, log_pow] at h₀
    rw [rate, div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    linarith
  refine ⟨⟨s, hs, le_antisymm hlo hhi⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact (neg_le_neg (log_le_log hz (hm ht))).trans hlo

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end

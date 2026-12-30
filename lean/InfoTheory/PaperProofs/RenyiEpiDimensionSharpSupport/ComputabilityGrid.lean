import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.ComputabilityR1
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.SteinerApprox

/-!
# Stage 3 Grid Discretization for Theorem 3 (`thm:computable`)

Defines the computable finite grid `gridList d T hT j hj : List (CubeStep d)`, proves the
explicit `L¹` radial discretization bound (`radial_grid_L1_approx`), and derives the
Stage 3 `R_1` grid approximation theorem (`stage3_grid_repi_approx`).
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace InfoTheory.PaperProofs.RenyiEpiDimensionSharp

open InfoTheory InfoTheory.Problems.RenyiEntropyPowerSharp

/-! ## Local Finset-Sum Integrability Helpers -/

private lemma integrable_finset_sum_g {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_g {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_g s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-! ## Computable Enumeration of Finite Cubical Grids `G(T, L, j)` -/

/-- Computable list of all functions `Fin n → α` with values in `xs`. -/
def enumFinTuple {α : Type} : (n : ℕ) → List α → List (Fin n → α)
  | 0, _ => [Fin.elim0]
  | n + 1, xs => xs.flatMap fun a => (enumFinTuple n xs).map fun f => Fin.cons a f

lemma mem_enumFinTuple {α : Type} :
    ∀ (n : ℕ) (xs : List α) (f : Fin n → α),
      (∀ i : Fin n, f i ∈ xs) → f ∈ enumFinTuple n xs := by
  intro n
  induction n with
  | zero =>
    intro xs f _
    simp only [enumFinTuple, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ m ih =>
    intro xs f hf
    simp only [enumFinTuple, List.mem_flatMap, List.mem_map]
    refine ⟨f 0, hf 0, fun i => f i.succ, ih xs (fun i => f i.succ) (fun i => hf i.succ), ?_⟩
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp

/-- Computable list of all integer height assignments `(Fin d → Fin j) → Fin (j + 1)`. -/
def enumGridWeights : (d j : ℕ) → List ((Fin d → Fin j) → Fin (j + 1))
  | 0, j => (List.finRange (j + 1)).map fun v _ => v
  | d + 1, j => (enumFinTuple j (enumGridWeights d j)).map fun F x => F (x 0) (fun i => x i.succ)

lemma mem_enumGridWeights :
    ∀ (d j : ℕ) (c : (Fin d → Fin j) → Fin (j + 1)), c ∈ enumGridWeights d j := by
  intro d
  induction d with
  | zero =>
    intro j c
    simp only [enumGridWeights, List.mem_map]
    refine ⟨c Fin.elim0, List.mem_finRange _, ?_⟩
    funext x
    have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [hx]
  | succ m ih =>
    intro j c
    simp only [enumGridWeights, List.mem_map]
    refine ⟨fun a y => c (Fin.cons a y), mem_enumFinTuple j (enumGridWeights m j) _ (fun a => ih j _), ?_⟩
    funext x
    change c (Fin.cons (x 0) (fun i : Fin m => x i.succ)) = c x
    congr 1
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro k; simp

/-- Normalize a nonzero integer weight map `c : (Fin d → Fin j) → Fin (j + 1)` into a `CubeStep d`
on `[-T, T]^d` with `j` subdivisions per axis. -/
def mkGridStep {d : ℕ} (T : ℚ) (hT : 0 < T) (j : ℕ) (hj : 1 ≤ j)
    (c : (Fin d → Fin j) → Fin (j + 1)) (hpos : 0 < ∑ m : Fin d → Fin j, (c m : ℚ)) :
    CubeStep d where
  R := T
  hR := hT
  N := j
  hN := hj
  w := fun m => (c m : ℚ) / ((2 * T / (j : ℚ)) ^ d * ∑ m' : Fin d → Fin j, (c m' : ℚ))
  hw_nn := fun m => by
    have hh : 0 < (2 * T / (j : ℚ)) ^ d :=
      pow_pos (div_pos (mul_pos (by norm_num) hT) (Nat.cast_pos.mpr hj)) d
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg hh.le hpos.le)
  hw_sum := by
    have hh : 0 < (2 * T / (j : ℚ)) ^ d :=
      pow_pos (div_pos (mul_pos (by norm_num) hT) (Nat.cast_pos.mpr hj)) d
    rw [← Finset.sum_div]
    field_simp [hh.ne', hpos.ne']

/-- Computable finite list of all normalized `CubeStep d` densities in `G_j` on `[-T, T]^d`. -/
def gridList (d : ℕ) (T : ℚ) (hT : 0 < T) (j : ℕ) (hj : 1 ≤ j) : List (CubeStep d) :=
  (enumGridWeights d j).filterMap fun c =>
    if h : 0 < ∑ m : Fin d → Fin j, (c m : ℚ) then
      some (mkGridStep T hT j hj c h)
    else
      none

lemma mem_gridList {d : ℕ} {T : ℚ} (hT : 0 < T) {j : ℕ} (hj : 1 ≤ j)
    (c : (Fin d → Fin j) → Fin (j + 1)) (hpos : 0 < ∑ m : Fin d → Fin j, (c m : ℚ)) :
    mkGridStep T hT j hj c hpos ∈ gridList d T hT j hj := by
  unfold gridList
  rw [List.mem_filterMap]
  refine ⟨c, mem_enumGridWeights d j c, ?_⟩
  simp [hpos]

lemma gridList_ne_nil (d : ℕ) {T : ℚ} (hT : 0 < T) {j : ℕ} (hj : 1 ≤ j) :
    gridList d T hT j hj ≠ [] := by
  let c : (Fin d → Fin j) → Fin (j + 1) := fun _ => ⟨1, by omega⟩
  have hpos : 0 < ∑ _m : Fin d → Fin j, (c _m : ℚ) := by
    have hcard : 0 < Fintype.card (Fin d → Fin j) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact pow_pos hj d
    simp only [c, Fin.val_mk, Nat.cast_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact Nat.cast_pos.mpr hcard
  exact List.ne_nil_of_mem (mem_gridList hT hj c hpos)

lemma gridList_RN {d : ℕ} {T : ℚ} (hT : 0 < T) {j : ℕ} (hj : 1 ≤ j)
    {s : CubeStep d} (hs : s ∈ gridList d T hT j hj) :
    s.R = T ∧ s.N = j := by
  unfold gridList at hs
  rw [List.mem_filterMap] at hs
  obtain ⟨c, _, hc⟩ := hs
  split_ifs at hc with h
  · cases hc; exact ⟨rfl, rfl⟩

/-! ## Shell Volume and Radial `L¹` Discretization -/

private lemma pow_sub_pow_le {d : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b ^ d - a ^ d ≤ (d : ℝ) * (b - a) * b ^ (d - 1) := by
  induction d with
  | zero => simp
  | succ n ih =>
    have hb : 0 ≤ b := le_trans ha hab
    have hdiff : b ^ (n + 1) - a ^ (n + 1) = (b - a) * b ^ n + a * (b ^ n - a ^ n) := by ring
    rw [hdiff]
    have h2 : a * (b ^ n - a ^ n) ≤ (n : ℝ) * (b - a) * b ^ n := by
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
      · simp
      · have hpow : b * b ^ (n - 1) = b ^ n := by
          conv_rhs => rw [← Nat.sub_add_cancel hn]
          rw [pow_succ, mul_comm]
        calc a * (b ^ n - a ^ n)
            ≤ b * ((n : ℝ) * (b - a) * b ^ (n - 1)) :=
              mul_le_mul hab ih (sub_nonneg.mpr (pow_le_pow_left₀ ha hab n)) hb
          _ = (n : ℝ) * (b - a) * (b * b ^ (n - 1)) := by ring
          _ = (n : ℝ) * (b - a) * b ^ n := by rw [hpow]
    have hadd : ((n + 1 : ℕ) : ℝ) * (b - a) * b ^ (n + 1 - 1) =
        (b - a) * b ^ n + (n : ℝ) * (b - a) * b ^ n := by
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
    rw [hadd]; linarith

private lemma euclidBall_vol_enn {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    volume (euclidBall d r) = ENNReal.ofReal (r ^ d * ballVol d) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [zero_pow (by omega), zero_mul, ENNReal.ofReal_zero]
    have hsub : euclidBall d 0 ⊆ ({0} : Set (Fin d → ℝ)) := fun x hx => by
      rw [Set.mem_singleton_iff]
      funext ℓ
      have h1 : (x ℓ) ^ 2 ≤ euclidNormSq x :=
        Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ ℓ)
      have h2 : euclidNormSq x ≤ 0 := by simpa [euclidBall] using hx
      exact sq_eq_zero_iff.mp (le_antisymm (h1.trans h2) (sq_nonneg _))
    have hzero : volume ({0} : Set (Fin d → ℝ)) = 0 := by
      have hpi : ({0} : Set (Fin d → ℝ)) = Set.univ.pi fun _ : Fin d => ({0} : Set ℝ) := by
        ext x; simp [funext_iff]
      rw [hpi]
      change (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) (Set.univ.pi fun _ => ({0} : Set ℝ)) = 0
      rw [Measure.pi_pi]
      simp [Finset.prod_const, zero_pow (by omega : d ≠ 0)]
    exact le_antisymm ((measure_mono hsub).trans (le_of_eq hzero)) bot_le
  · rw [← ENNReal.ofReal_toReal (euclidBall_measure_lt_top d hr).ne,
      euclidBall_volume_scale d hr_pos]

private lemma volume_closed_shell_le {d : ℕ} (hd : 1 ≤ d) {r1 r2 : ℝ} (hr1 : 0 ≤ r1) (h12 : r1 ≤ r2) :
    volume { x : Fin d → ℝ | r1 ≤ euclidNorm x ∧ euclidNorm x ≤ r2 } ≤
      ENNReal.ofReal ((r2 ^ d - r1 ^ d) * ballVol d) := by
  have hr2 : 0 ≤ r2 := le_trans hr1 h12
  rcases eq_or_lt_of_le hr1 with rfl | hr1_pos
  · have hsub : { x : Fin d → ℝ | 0 ≤ euclidNorm x ∧ euclidNorm x ≤ r2 } ⊆ euclidBall d r2 := by
      intro x hx
      change euclidNormSq x ≤ r2 ^ 2
      have hsq : euclidNormSq x = (euclidNorm x) ^ 2 := by
        unfold euclidNorm; exact (Real.sq_sqrt (euclidNormSq_nonneg x)).symm
      rw [hsq]; exact pow_le_pow_left₀ (euclidNorm_nonneg x) hx.2 2
    rw [zero_pow (by omega), sub_zero]
    exact (measure_mono hsub).trans (by rw [euclidBall_vol_enn hd hr2])
  · set S := { x : Fin d → ℝ | r1 ≤ euclidNorm x ∧ euclidNorm x ≤ r2 }
    have hS_fin : volume S ≠ ⊤ := by
      have hsub : S ⊆ euclidBall d r2 := fun x hx => by
        change euclidNormSq x ≤ r2 ^ 2
        have hsq : euclidNormSq x = (euclidNorm x) ^ 2 := (Real.sq_sqrt (euclidNormSq_nonneg x)).symm
        rw [hsq]; exact pow_le_pow_left₀ (euclidNorm_nonneg x) hx.2 2
      exact ne_top_of_le_ne_top (euclidBall_measure_lt_top d hr2).ne (measure_mono hsub)
    rw [← ENNReal.ofReal_toReal hS_fin]
    refine ENNReal.ofReal_le_ofReal ?_
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hcont : ContinuousAt (fun s : ℝ => (r2 ^ d - s ^ d) * ballVol d) r1 := by fun_prop
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont δ hδ
    set s := max (r1 / 2) (r1 - η / 2)
    have hs_nn : 0 ≤ s := le_trans (by positivity) (le_max_left _ _)
    have hs_lt : s < r1 := max_lt (by linarith) (by linarith)
    have hs_le2 : s ≤ r2 := le_trans hs_lt.le h12
    have hsub : S ⊆ euclidBall d r2 \ euclidBall d s := fun x hx => by
      refine ⟨?_, ?_⟩
      · change euclidNormSq x ≤ r2 ^ 2
        have hsq : euclidNormSq x = (euclidNorm x) ^ 2 := (Real.sq_sqrt (euclidNormSq_nonneg x)).symm
        rw [hsq]; exact pow_le_pow_left₀ (euclidNorm_nonneg x) hx.2 2
      · intro hm
        have hsq : (euclidNorm x) ^ 2 ≤ s ^ 2 := by
          unfold euclidNorm; rwa [Real.sq_sqrt (euclidNormSq_nonneg x)]
        have hle : euclidNorm x ≤ s := le_of_sq_le_sq hsq hs_nn
        linarith [hx.1]
    have hball_sub : euclidBall d s ⊆ euclidBall d r2 := fun x hx => by
      change euclidNormSq x ≤ r2 ^ 2
      exact le_trans hx (pow_le_pow_left₀ hs_nn hs_le2 2)
    have hball_meas : MeasurableSet (euclidBall d s) :=
      measurableSet_le (by unfold euclidNormSq; fun_prop : Continuous (euclidNormSq (d := d))).measurable measurable_const
    have hdiff_vol : volume (euclidBall d r2 \ euclidBall d s) = ENNReal.ofReal ((r2 ^ d - s ^ d) * ballVol d) := by
      rw [measure_diff hball_sub hball_meas.nullMeasurableSet
        (euclidBall_measure_lt_top d hs_nn).ne,
        euclidBall_vol_enn hd hr2, euclidBall_vol_enn hd hs_nn,
        ← ENNReal.ofReal_sub _ (mul_nonneg (pow_nonneg hs_nn d) (ballVol_pos d).le)]
      congr 1; ring
    have hS_le_s : (volume S).toReal ≤ (r2 ^ d - s ^ d) * ballVol d := by
      have h1 : volume S ≤ ENNReal.ofReal ((r2 ^ d - s ^ d) * ballVol d) :=
        hdiff_vol ▸ measure_mono hsub
      rw [← ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hs_nn hs_le2 d)) (ballVol_pos d).le)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    have hdist : dist s r1 < η := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      have : r1 - η / 2 ≤ s := le_max_right _ _
      linarith
    have hclose := hη hdist
    rw [Real.dist_eq] at hclose
    linarith [(abs_lt.mp hclose).2]

/-- Floor-quantized integer weights `c_u(m) ∈ {0, ..., j}` for a radial density `u` on `[-T, T]^d`. -/
noncomputable def gridFloorWeights {d : ℕ} (T L : ℚ) (j : ℕ) (u : Density d) :
    (Fin d → Fin j) → Fin (j + 1) := fun m =>
  let h : ℚ := 2 * T / (j : ℚ)
  let x_m : Fin d → ℝ := fun ℓ => -(T : ℝ) + ((m ℓ : ℝ) + 1 / 2) * (h : ℝ)
  ⟨min j (Nat.floor ((j : ℝ) / (L : ℝ) * u.pdf x_m)), by omega⟩

/-- Unnormalized floor-quantized grid step function `u_hat` on `[-T, T]^d`. -/
noncomputable def gridHatPdf {d : ℕ} (T L : ℚ) (j : ℕ) (u : Density d) (x : Fin d → ℝ) : ℝ :=
  ∑ m : Fin d → Fin j, (((gridFloorWeights T L j u m : ℕ) : ℝ) * ((L : ℝ) / (j : ℝ))) *
    (gridCell T j m).indicator (1 : (Fin d → ℝ) → ℝ) x

/-- Core `L¹` grid-discretization bound for a continuous radial nonincreasing density `u` bounded
by `L` and supported in `B_2^d(T)`. -/
lemma radial_grid_L1_approx {d : ℕ} (hd : 1 ≤ d) {T L : ℚ} (hT : 0 < T) (hL : 0 < L)
    {j : ℕ} (hj : 1 ≤ j) {u : Density d}
    (hu_cont : Continuous u.pdf)
    (hu_rad : IsRadialNoninc u.pdf)
    (hu_bdd : ∀ x, u.pdf x ≤ (L : ℝ))
    (hu_supp : ∀ x, (T : ℝ) ≤ euclidNorm x → u.pdf x = 0) :
    let h : ℚ := 2 * T / (j : ℚ)
    let ρ : ℚ := 2 * T * (d : ℚ) / (j : ℚ)
    let e_j : ℚ := 2 * L * (2 : ℚ) ^ d * (d : ℚ) * ρ * (T + ρ) ^ (d - 1) + (2 * T) ^ d * L / (j : ℚ)
    (∀ x, 0 ≤ gridHatPdf T L j u x ∧ gridHatPdf T L j u x ≤ (L : ℝ)) ∧
    Integrable (gridHatPdf T L j u) ∧
    (∫ x, gridHatPdf T L j u x =
      ((h : ℝ) ^ d * ((L : ℝ) / (j : ℝ))) * ∑ m : Fin d → Fin j, ((gridFloorWeights T L j u m : ℕ) : ℝ)) ∧
    (∫ x, |u.pdf x - gridHatPdf T L j u x| ≤ (e_j : ℝ)) := by
  intro h ρ e_j
  set c_u := gridFloorWeights T L j u
  set u_hat := gridHatPdf T L j u
  have hT_pos : (0 : ℝ) < (T : ℝ) := Rat.cast_pos.mpr hT
  have hL_pos : (0 : ℝ) < (L : ℝ) := Rat.cast_pos.mpr hL
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hh_cast : (h : ℝ) = 2 * (T : ℝ) / (j : ℝ) := by dsimp only [h]; push_cast; rfl
  have hh_pos : (0 : ℝ) < (h : ℝ) := by rw [hh_cast]; positivity
  have hρ_cast : (ρ : ℝ) = 2 * (T : ℝ) * (d : ℝ) / (j : ℝ) := by dsimp only [ρ]; push_cast; rfl
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by rw [hρ_cast]; positivity
  let x_center : (Fin d → Fin j) → (Fin d → ℝ) := fun m ℓ => -(T : ℝ) + ((m ℓ : ℝ) + 1 / 2) * (h : ℝ)
  let u_tilde : (Fin d → ℝ) → ℝ := fun x =>
    ∑ m : Fin d → Fin j, u.pdf (x_center m) * (gridCell T j m).indicator (1 : (Fin d → ℝ) → ℝ) x
  have huhat_bounds : ∀ x, 0 ≤ u_hat x ∧ u_hat x ≤ (L : ℝ) := fun x => by
    constructor
    · exact Finset.sum_nonneg fun m _ => mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    · by_cases hex : ∃ m : Fin d → Fin j, x ∈ gridCell T j m
      · obtain ⟨m0, hm0⟩ := hex
        have hother : ∀ m, m ≠ m0 → x ∉ gridCell T j m := fun m hne hx =>
          Set.disjoint_left.mp (gridCell_disjoint hT hj hne) hx hm0
        have heq : u_hat x = ((c_u m0 : ℕ) : ℝ) * ((L : ℝ) / (j : ℝ)) := by
          dsimp only [u_hat, gridHatPdf]
          rw [Finset.sum_eq_single m0]
          · simp [Set.indicator_of_mem hm0, c_u]
          · intro m _ hne; simp [Set.indicator_of_notMem (hother m hne)]
          · intro hm; exact absurd (Finset.mem_univ m0) hm
        rw [heq]
        have hcm_le : ((c_u m0 : ℕ) : ℝ) ≤ (j : ℝ) := by
          have : (c_u m0 : ℕ) ≤ j := Nat.min_le_left _ _
          exact_mod_cast this
        calc ((c_u m0 : ℕ) : ℝ) * ((L : ℝ) / (j : ℝ)) ≤ (j : ℝ) * ((L : ℝ) / (j : ℝ)) :=
              mul_le_mul_of_nonneg_right hcm_le (by positivity)
          _ = (L : ℝ) := mul_div_cancel₀ _ hj_pos.ne'
      · push Not at hex
        have h0 : u_hat x = 0 := Finset.sum_eq_zero fun m _ => by simp [Set.indicator_of_notMem (hex m)]
        rw [h0]; exact hL_pos.le
  have hutilde_bounds : ∀ x, 0 ≤ u_tilde x ∧ u_tilde x ≤ (L : ℝ) := fun x => by
    constructor
    · exact Finset.sum_nonneg fun m _ => mul_nonneg (u.nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    · by_cases hex : ∃ m : Fin d → Fin j, x ∈ gridCell T j m
      · obtain ⟨m0, hm0⟩ := hex
        have hother : ∀ m, m ≠ m0 → x ∉ gridCell T j m := fun m hne hx =>
          Set.disjoint_left.mp (gridCell_disjoint hT hj hne) hx hm0
        have heq : u_tilde x = u.pdf (x_center m0) := by
          dsimp only [u_tilde]
          rw [Finset.sum_eq_single m0]
          · simp [Set.indicator_of_mem hm0]
          · intro m _ hne; simp [Set.indicator_of_notMem (hother m hne)]
          · intro hm; exact absurd (Finset.mem_univ m0) hm
        rw [heq]; exact hu_bdd _
      · push Not at hex
        have h0 : u_tilde x = 0 := Finset.sum_eq_zero fun m _ => by simp [Set.indicator_of_notMem (hex m)]
        rw [h0]; exact hL_pos.le
  have hint_cell : ∀ (c : (Fin d → Fin j) → ℝ),
      Integrable (fun x => ∑ m : Fin d → Fin j, c m * (gridCell T j m).indicator (1 : (Fin d → ℝ) → ℝ) x) := fun c =>
    integrable_finset_sum_g _ _ fun m _ =>
      ((integrable_indicator_iff (gridCell_measurableSet T j m)).mpr
        (integrableOn_const (C := (1 : ℝ)) (by rw [gridCell_volume hT hj m]; exact ENNReal.ofReal_ne_top))).const_mul (c m)
  have huhat_int : Integrable u_hat := hint_cell _
  have hutilde_int : Integrable u_tilde := hint_cell _
  have huhat_integral : ∫ x, u_hat x = ((h : ℝ) ^ d * ((L : ℝ) / (j : ℝ))) * ∑ m : Fin d → Fin j, ((c_u m : ℕ) : ℝ) := by
    dsimp only [u_hat, gridHatPdf]
    rw [integral_finset_sum_g Finset.univ
      (fun m x => (((c_u m : ℕ) : ℝ) * ((L : ℝ) / (j : ℝ))) * (gridCell T j m).indicator (1 : (Fin d → ℝ) → ℝ) x)
      fun m _ => ((integrable_indicator_iff (gridCell_measurableSet T j m)).mpr
        (integrableOn_const (C := (1 : ℝ)) (by rw [gridCell_volume hT hj m]; exact ENNReal.ofReal_ne_top))).const_mul _]
    have hterm : ∀ m : Fin d → Fin j,
        ∫ x, (((c_u m : ℕ) : ℝ) * ((L : ℝ) / (j : ℝ))) * (gridCell T j m).indicator (1 : (Fin d → ℝ) → ℝ) x =
        (((c_u m : ℕ) : ℝ) * ((L : ℝ) / (j : ℝ))) * (h : ℝ) ^ d := fun m => by
      rw [integral_const_mul, integral_indicator_one (gridCell_measurableSet T j m), Measure.real,
        gridCell_volume hT hj m, ← hh_cast, ENNReal.toReal_ofReal (pow_nonneg hh_pos.le d)]
    simp_rw [hterm]
    rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
  -- Step 1: Height-rounding error `∫ |u_tilde - u_hat| ≤ (2 * T)^d * L / j`!
  have hround_err : ∫ x, |u_tilde x - u_hat x| ≤ (2 * (T : ℝ)) ^ d * ((L : ℝ) / (j : ℝ)) := by
    set Q : Set (Fin d → ℝ) := Set.univ.pi fun _ => Ico (-(T : ℝ)) (T : ℝ)
    have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Ico
    have hQ_vol : volume Q = ENNReal.ofReal ((2 * (T : ℝ)) ^ d) := by
      change (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) Q = _
      unfold Q; rw [Measure.pi_pi]
      have h1 : volume (Ico (-(T : ℝ)) (T : ℝ)) = ENNReal.ofReal (2 * (T : ℝ)) := by
        rw [Real.volume_Ico]; congr 1; ring
      simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 * (T : ℝ))]
    have hpt_round : ∀ x, |u_tilde x - u_hat x| ≤ ((L : ℝ) / (j : ℝ)) * Q.indicator (1 : (Fin d → ℝ) → ℝ) x := fun x => by
      by_cases hex : ∃ m : Fin d → Fin j, x ∈ gridCell T j m
      · obtain ⟨m0, hm0⟩ := hex
        have hxQ : x ∈ Q := fun ℓ _ => by
          have hℓ := hm0 ℓ trivial
          have hi1 : (0 : ℝ) ≤ (m0 ℓ : ℝ) := Nat.cast_nonneg _
          have hi2 : (m0 ℓ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (m0 ℓ).isLt
          have hjh : (j : ℝ) * (2 * (T : ℝ) / (j : ℝ)) = 2 * (T : ℝ) := mul_div_cancel₀ _ hj_pos.ne'
          exact ⟨by nlinarith [hℓ.1], by nlinarith [hℓ.2]⟩
        have hother : ∀ m, m ≠ m0 → x ∉ gridCell T j m := fun m hne hx =>
          Set.disjoint_left.mp (gridCell_disjoint hT hj hne) hx hm0
        have ht_eq : u_tilde x = u.pdf (x_center m0) := by
          dsimp only [u_tilde]; rw [Finset.sum_eq_single m0]
          · simp [Set.indicator_of_mem hm0]
          · intro m _ hne; simp [Set.indicator_of_notMem (hother m hne)]
          · intro hm; exact absurd (Finset.mem_univ m0) hm
        have hh_eq : u_hat x = ((c_u m0 : ℕ) : ℝ) * ((L : ℝ) / (j : ℝ)) := by
          dsimp only [u_hat, gridHatPdf]; rw [Finset.sum_eq_single m0]
          · simp [Set.indicator_of_mem hm0, c_u]
          · intro m _ hne; simp [Set.indicator_of_notMem (hother m hne)]
          · intro hm; exact absurd (Finset.mem_univ m0) hm
        rw [Set.indicator_of_mem hxQ, Pi.one_apply, mul_one, ht_eq, hh_eq]
        have hfl_le : Nat.floor ((j : ℝ) / (L : ℝ) * u.pdf (x_center m0)) ≤ j := by
          refine Nat.floor_le_of_le ?_
          calc (j : ℝ) / (L : ℝ) * u.pdf (x_center m0) ≤ (j : ℝ) / (L : ℝ) * (L : ℝ) :=
                mul_le_mul_of_nonneg_left (hu_bdd _) (by positivity)
            _ = (j : ℝ) := div_mul_cancel₀ _ hL_pos.ne'
        have hcm_eq : (c_u m0 : ℕ) = Nat.floor ((j : ℝ) / (L : ℝ) * u.pdf (x_center m0)) :=
          Nat.min_eq_right hfl_le
        rw [hcm_eq]
        have h1 := Nat.floor_le (mul_nonneg (by positivity) (u.nonneg (x_center m0)) :
          0 ≤ (j : ℝ) / (L : ℝ) * u.pdf (x_center m0))
        have h2 := Nat.lt_floor_add_one ((j : ℝ) / (L : ℝ) * u.pdf (x_center m0))
        have hlo : ((Nat.floor ((j : ℝ) / (L : ℝ) * u.pdf (x_center m0)) : ℕ) : ℝ) * ((L : ℝ) / (j : ℝ)) ≤
            u.pdf (x_center m0) := by
          have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (L : ℝ) / (j : ℝ))
          have hcancel : (j : ℝ) / (L : ℝ) * u.pdf (x_center m0) * ((L : ℝ) / (j : ℝ)) = u.pdf (x_center m0) := by
            field_simp [hL_pos.ne', hj_pos.ne']
          linarith
        have hhi : u.pdf (x_center m0) ≤
            ((Nat.floor ((j : ℝ) / (L : ℝ) * u.pdf (x_center m0)) : ℕ) : ℝ) * ((L : ℝ) / (j : ℝ)) + (L : ℝ) / (j : ℝ) := by
          have := mul_le_mul_of_nonneg_right h2.le (by positivity : 0 ≤ (L : ℝ) / (j : ℝ))
          have hcancel : (j : ℝ) / (L : ℝ) * u.pdf (x_center m0) * ((L : ℝ) / (j : ℝ)) = u.pdf (x_center m0) := by
            field_simp [hL_pos.ne', hj_pos.ne']
          linarith
        rw [abs_of_nonneg (by linarith)]; linarith
      · push Not at hex
        have ht0 : u_tilde x = 0 := Finset.sum_eq_zero fun m _ => by simp [Set.indicator_of_notMem (hex m)]
        have hh0 : u_hat x = 0 := Finset.sum_eq_zero fun m _ => by simp [Set.indicator_of_notMem (hex m)]
        rw [ht0, hh0, sub_self, abs_zero]
        exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    calc ∫ x, |u_tilde x - u_hat x|
        ≤ ∫ x, ((L : ℝ) / (j : ℝ)) * Q.indicator (1 : (Fin d → ℝ) → ℝ) x :=
          integral_mono (hutilde_int.sub huhat_int).abs
            (((integrable_indicator_iff hQ_meas).mpr
              (integrableOn_const (C := (1 : ℝ)) (by rw [hQ_vol]; exact ENNReal.ofReal_ne_top))).const_mul _)
            hpt_round
      _ = ((L : ℝ) / (j : ℝ)) * (2 * (T : ℝ)) ^ d := by
          rw [integral_const_mul, integral_indicator_one hQ_meas, Measure.real, hQ_vol,
            ENNReal.toReal_ofReal (by positivity)]
      _ = (2 * (T : ℝ)) ^ d * ((L : ℝ) / (j : ℝ)) := by ring
  -- Step 2: Layer-cake / Fubini bound `∫ |u - u_tilde| ≤ 2 * L * 2^d * d * ρ * (T + ρ)^(d - 1)`!
  have hspatial_err : ∫ x, |u.pdf x - u_tilde x| ≤
      2 * (L : ℝ) * (2 : ℝ) ^ d * (d : ℝ) * (ρ : ℝ) * ((T : ℝ) + (ρ : ℝ)) ^ (d - 1) := by
    have hdiff_nn : ∀ x, 0 ≤ |u.pdf x - u_tilde x| := fun x => abs_nonneg _
    have hdiff_int : Integrable (fun x => |u.pdf x - u_tilde x|) := (u.integrable.sub hutilde_int).abs
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hdiff_nn) hdiff_int.aestronglyMeasurable]
    let symmInd : ℝ → (Fin d → ℝ) → ℝ≥0∞ := fun t x =>
      if ((t < u.pdf x) ∧ ¬(t < u_tilde x)) ∨ (¬(t < u.pdf x) ∧ (t < u_tilde x)) then 1 else 0
    have hpt_cake : ∀ x : Fin d → ℝ,
        ENNReal.ofReal |u.pdf x - u_tilde x| = ∫⁻ t in Ioo (0 : ℝ) (L : ℝ), symmInd t x := fun x => by
      set a := u.pdf x
      set b := u_tilde x
      have ha0 : 0 ≤ a := u.nonneg x
      have haL : a ≤ (L : ℝ) := hu_bdd x
      have hb0 : 0 ≤ b := (hutilde_bounds x).1
      have hbL : b ≤ (L : ℝ) := (hutilde_bounds x).2
      have hset : { t : ℝ | ((t < a) ∧ ¬(t < b)) ∨ (¬(t < a) ∧ (t < b)) } = Ico (min a b) (max a b) := by
        ext t; simp only [mem_setOf_eq, mem_Ico, not_lt]
        rcases le_total a b with hab | hba
        · rw [min_eq_left hab, max_eq_right hab]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · linarith
            · exact ⟨h1, h2⟩
          · intro ⟨h1, h2⟩; exact Or.inr ⟨h1, h2⟩
        · rw [min_eq_right hba, max_eq_left hba]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h2, h1⟩
            · linarith
          · intro ⟨h1, h2⟩; exact Or.inl ⟨h2, h1⟩
      have heq_ind : ∀ t : ℝ, symmInd t x = (Ico (min a b) (max a b)).indicator (1 : ℝ → ℝ≥0∞) t := fun t => by
        dsimp only [symmInd]
        by_cases hm : t ∈ Ico (min a b) (max a b)
        · have hm' : t ∈ { t : ℝ | ((t < a) ∧ ¬(t < b)) ∨ (¬(t < a) ∧ (t < b)) } := by rwa [hset]
          simp only [Set.mem_setOf_eq] at hm'
          rw [if_pos hm', Set.indicator_of_mem hm]; rfl
        · have hm' : t ∉ { t : ℝ | ((t < a) ∧ ¬(t < b)) ∨ (¬(t < a) ∧ (t < b)) } := by rwa [hset]
          simp only [Set.mem_setOf_eq] at hm'
          rw [if_neg hm', Set.indicator_of_notMem hm]
      simp_rw [heq_ind]
      simp only [lintegral_indicator measurableSet_Ico, Pi.one_apply, lintegral_const, one_mul,
        Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Ico]
      have hvol_inter : volume (Ico (min a b) (max a b) ∩ Ioo (0 : ℝ) (L : ℝ)) =
          ENNReal.ofReal (max a b - min a b) := by
        have h1 : Ioo (min a b) (max a b) ⊆ Ico (min a b) (max a b) ∩ Ioo (0 : ℝ) (L : ℝ) := fun t ht =>
          ⟨⟨ht.1.le, ht.2⟩, lt_of_le_of_lt (le_min ha0 hb0) ht.1, lt_of_lt_of_le ht.2 (max_le haL hbL)⟩
        have h2 : Ico (min a b) (max a b) ∩ Ioo (0 : ℝ) (L : ℝ) ⊆ Ico (min a b) (max a b) := inter_subset_left
        apply le_antisymm
        · exact (measure_mono h2).trans (by rw [Real.volume_Ico])
        · exact (by rw [Real.volume_Ioo] : ENNReal.ofReal (max a b - min a b) = volume (Ioo (min a b) (max a b))) ▸
            measure_mono h1
      rw [hvol_inter, max_sub_min_eq_abs, abs_sub_comm]
    simp_rw [hpt_cake]
    have hutilde_meas : Measurable u_tilde :=
      Finset.measurable_sum _ fun m _ =>
        measurable_const.mul (measurable_const.indicator (gridCell_measurableSet T j m))
    have hmeas_symm : Measurable (Function.uncurry symmInd) := by
      have h1 : MeasurableSet { p : ℝ × (Fin d → ℝ) | p.1 < u.pdf p.2 } :=
        measurableSet_lt measurable_fst (hu_cont.measurable.comp measurable_snd)
      have h2 : MeasurableSet { p : ℝ × (Fin d → ℝ) | p.1 < u_tilde p.2 } :=
        measurableSet_lt measurable_fst (hutilde_meas.comp measurable_snd)
      have hS_meas : MeasurableSet { p : ℝ × (Fin d → ℝ) |
          ((p.1 < u.pdf p.2) ∧ ¬(p.1 < u_tilde p.2)) ∨ (¬(p.1 < u.pdf p.2) ∧ (p.1 < u_tilde p.2)) } :=
        (h1.inter h2.compl).union (h1.compl.inter h2)
      exact measurable_const.ite hS_meas measurable_const
    rw [lintegral_lintegral_swap (μ := volume) (ν := volume.restrict (Ioo (0 : ℝ) (L : ℝ)))
      (f := fun x t => symmInd t x) (hmeas_symm.comp measurable_swap).aemeasurable]
    have hlevel_bound : ∀ t ∈ Ioo (0 : ℝ) (L : ℝ),
        ∫⁻ x : Fin d → ℝ, symmInd t x ≤
          ENNReal.ofReal (2 * (2 : ℝ) ^ d * (d : ℝ) * (ρ : ℝ) * ((T : ℝ) + (ρ : ℝ)) ^ (d - 1)) := fun t ht => by
      classical
      set Bset : Set ℝ := { r : ℝ | 0 ≤ r ∧ ∃ x : Fin d → ℝ, euclidNorm x = r ∧ t < u.pdf x }
      set bt : ℝ := if Bset.Nonempty then sSup Bset else 0
      have hB_bdd : BddAbove Bset := ⟨(T : ℝ), fun r hr => by
        obtain ⟨_, x, rfl, htx⟩ := hr
        by_contra hgt; push Not at hgt
        have h0 := hu_supp x hgt.le
        linarith [ht.1]⟩
      have hbt_nn : 0 ≤ bt := by
        dsimp only [bt]; split_ifs with hne
        · obtain ⟨r0, hr0⟩ := hne
          exact le_trans hr0.1 (le_csSup hB_bdd hr0)
        · exact le_refl 0
      have hbt_le_T : bt ≤ (T : ℝ) := by
        dsimp only [bt]; split_ifs with hne
        · exact csSup_le hne fun r hr => by
            obtain ⟨_, x, rfl, htx⟩ := hr
            by_contra hgt; push Not at hgt
            have h0 := hu_supp x hgt.le
            linarith [ht.1]
        · exact hT_pos.le
      have hlt_bt : ∀ x : Fin d → ℝ, euclidNorm x < bt → t < u.pdf x := fun x hx => by
        dsimp only [bt] at hx
        split_ifs at hx with hne
        · obtain ⟨r, hr, hxr⟩ := exists_lt_of_lt_csSup hne hx
          obtain ⟨_, y, rfl, hty⟩ := hr
          exact lt_of_lt_of_le hty (hu_rad x y hxr.le)
        · linarith [euclidNorm_nonneg x]
      have hgt_bt : ∀ x : Fin d → ℝ, bt < euclidNorm x → u.pdf x ≤ t := fun x hx => by
        by_contra hgt; push Not at hgt
        have hmem : euclidNorm x ∈ Bset := ⟨euclidNorm_nonneg x, x, rfl, hgt⟩
        have hne : Bset.Nonempty := ⟨euclidNorm x, hmem⟩
        have hle : euclidNorm x ≤ bt := by
          dsimp only [bt]; rw [if_pos hne]; exact le_csSup hB_bdd hmem
        linarith
      have hcenter_dist : ∀ (m : Fin d → Fin j) (x : Fin d → ℝ), x ∈ gridCell T j m →
          |euclidNorm x - euclidNorm (x_center m)| < (ρ : ℝ) := fun m x hx => by
        have hdiff_sq : euclidNormSq (x - x_center m) ≤ (d : ℝ) * ((h : ℝ) / 2) ^ 2 := by
          unfold euclidNormSq
          calc ∑ ℓ : Fin d, (x ℓ - x_center m ℓ) ^ 2
              ≤ ∑ _ℓ : Fin d, ((h : ℝ) / 2) ^ 2 := by
                refine Finset.sum_le_sum fun ℓ _ => ?_
                have hℓ := hx ℓ trivial
                rw [← hh_cast] at hℓ
                have habs : |x ℓ - x_center m ℓ| ≤ (h : ℝ) / 2 := by
                  dsimp only [x_center]; rw [abs_le]; constructor <;> linarith [hℓ.1, hℓ.2]
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
            _ = (d : ℝ) * ((h : ℝ) / 2) ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hnorm_diff : euclidNorm (x - x_center m) < (ρ : ℝ) := by
          unfold euclidNorm
          have h1 : Real.sqrt (euclidNormSq (x - x_center m)) ≤ Real.sqrt ((d : ℝ) * ((h : ℝ) / 2) ^ 2) :=
            Real.sqrt_le_sqrt hdiff_sq
          have h2 : Real.sqrt ((d : ℝ) * ((h : ℝ) / 2) ^ 2) = Real.sqrt (d : ℝ) * ((h : ℝ) / 2) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]
          have hsqrt_le : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            have : Real.sqrt (d : ℝ) ≤ Real.sqrt ((d : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            rwa [Real.sqrt_sq (Nat.cast_nonneg d)] at this
          have h3 : (d : ℝ) * ((h : ℝ) / 2) = (T : ℝ) * (d : ℝ) / (j : ℝ) := by rw [hh_cast]; ring
          have h4 : (ρ : ℝ) = 2 * ((T : ℝ) * (d : ℝ) / (j : ℝ)) := by rw [hρ_cast]; ring
          have hpos : (0 : ℝ) < (T : ℝ) * (d : ℝ) / (j : ℝ) := by positivity
          have hle : Real.sqrt (d : ℝ) * ((h : ℝ) / 2) ≤ (d : ℝ) * ((h : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
          linarith
        have htri : |euclidNorm x - euclidNorm (x_center m)| ≤ euclidNorm (x - x_center m) := by
          have h1 := euclidNorm_add_le (x - x_center m) (x_center m)
          rw [sub_add_cancel] at h1
          have h2 := euclidNorm_add_le (x_center m - x) x
          rw [sub_add_cancel] at h2
          have hsym : euclidNorm (x_center m - x) = euclidNorm (x - x_center m) := by
            unfold euclidNorm euclidNormSq; congr 1
            refine Finset.sum_congr rfl fun ℓ _ => by simp only [Pi.sub_apply]; ring
          rw [hsym] at h2
          rw [abs_le]; constructor <;> linarith
        exact lt_of_le_of_lt htri hnorm_diff
      set Shell : Set (Fin d → ℝ) := { x : Fin d → ℝ | max 0 (bt - (ρ : ℝ)) ≤ euclidNorm x ∧ euclidNorm x ≤ bt + (ρ : ℝ) }
      have hsymm_le : ∀ x : Fin d → ℝ, symmInd t x ≤ Shell.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) x := fun x => by
        dsimp only [symmInd]
        split_ifs with hdiff
        · have hxShell : x ∈ Shell := by
            refine ⟨?_, ?_⟩
            · refine max_le (euclidNorm_nonneg x) ?_
              by_contra hlt; push Not at hlt
              have hx_lt_bt : euclidNorm x < bt := by linarith
              have hx_lt_T : euclidNorm x < (T : ℝ) := lt_of_lt_of_le hx_lt_bt hbt_le_T
              have hx_in_Q : ∀ ℓ : Fin d, x ℓ ∈ Ico (-(T : ℝ)) (T : ℝ) := fun ℓ => by
                have hsq : (x ℓ) ^ 2 ≤ (euclidNorm x) ^ 2 := by
                  unfold euclidNorm; rw [Real.sq_sqrt (euclidNormSq_nonneg x)]
                  exact Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ ℓ)
                have habs : |x ℓ| ≤ euclidNorm x := by
                  rw [← sq_abs] at hsq; exact le_of_sq_le_sq hsq (euclidNorm_nonneg x)
                have hlt' : |x ℓ| < (T : ℝ) := lt_of_le_of_lt habs hx_lt_T
                exact ⟨(abs_lt.mp hlt').1.le, (abs_lt.mp hlt').2⟩
              have hm_ex : ∀ ℓ : Fin d, ∃ k : Fin j,
                  x ℓ ∈ Ico (-(T : ℝ) + (k : ℝ) * (2 * (T : ℝ) / (j : ℝ)))
                            (-(T : ℝ) + ((k : ℝ) + 1) * (2 * (T : ℝ) / (j : ℝ))) := fun ℓ => by
                have hℓ := hx_in_Q ℓ
                set s := (x ℓ + (T : ℝ)) / (h : ℝ)
                have hs0 : 0 ≤ s := div_nonneg (by linarith [hℓ.1]) hh_pos.le
                have hsj : s < (j : ℝ) := by
                  rw [div_lt_iff₀ hh_pos]
                  have : (j : ℝ) * (h : ℝ) = 2 * (T : ℝ) := by rw [hh_cast, mul_div_cancel₀ _ hj_pos.ne']
                  linarith [hℓ.2]
                refine ⟨⟨Nat.floor s, (Nat.floor_lt hs0).mpr hsj⟩, ?_, ?_⟩
                · rw [← hh_cast]; have := (le_div_iff₀ hh_pos).mp (Nat.floor_le hs0); linarith
                · rw [← hh_cast]; have := (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one s); linarith
              let m0 : Fin d → Fin j := fun ℓ => (hm_ex ℓ).choose
              have hm0 : x ∈ gridCell T j m0 := fun ℓ _ => (hm_ex ℓ).choose_spec
              have hother : ∀ m, m ≠ m0 → x ∉ gridCell T j m := fun m hne hx' =>
                Set.disjoint_left.mp (gridCell_disjoint hT hj hne) hx' hm0
              have ht_eq : u_tilde x = u.pdf (x_center m0) := by
                dsimp only [u_tilde]; rw [Finset.sum_eq_single m0]
                · simp [Set.indicator_of_mem hm0]
                · intro m _ hne; simp [Set.indicator_of_notMem (hother m hne)]
                · intro hm; exact absurd (Finset.mem_univ m0) hm
              have hcd := hcenter_dist m0 x hm0
              have hxm_lt : euclidNorm (x_center m0) < bt := by linarith [(abs_lt.mp hcd).1]
              have h1 := hlt_bt x hx_lt_bt
              have h2 : t < u_tilde x := ht_eq ▸ hlt_bt (x_center m0) hxm_lt
              rcases hdiff with ⟨_, hn⟩ | ⟨hn, _⟩
              · exact hn h2
              · exact hn h1
            · by_contra hgt; push Not at hgt
              have h1 : u.pdf x ≤ t := hgt_bt x (by linarith)
              have h2 : u_tilde x ≤ t := by
                by_cases hex : ∃ m : Fin d → Fin j, x ∈ gridCell T j m
                · obtain ⟨m0, hm0⟩ := hex
                  have hother : ∀ m, m ≠ m0 → x ∉ gridCell T j m := fun m hne hx' =>
                    Set.disjoint_left.mp (gridCell_disjoint hT hj hne) hx' hm0
                  have ht_eq : u_tilde x = u.pdf (x_center m0) := by
                    dsimp only [u_tilde]; rw [Finset.sum_eq_single m0]
                    · simp [Set.indicator_of_mem hm0]
                    · intro m _ hne; simp [Set.indicator_of_notMem (hother m hne)]
                    · intro hm; exact absurd (Finset.mem_univ m0) hm
                  have hcd := hcenter_dist m0 x hm0
                  have hxm_gt : bt < euclidNorm (x_center m0) := by linarith [(abs_lt.mp hcd).2]
                  exact ht_eq ▸ hgt_bt (x_center m0) hxm_gt
                · push Not at hex
                  have ht0 : u_tilde x = 0 := Finset.sum_eq_zero fun m _ => by simp [Set.indicator_of_notMem (hex m)]
                  rw [ht0]; exact ht.1.le
              rcases hdiff with ⟨hl, _⟩ | ⟨_, hr⟩
              · linarith
              · linarith
          simp [Set.indicator_of_mem hxShell]
        · exact bot_le
      have hnorm_meas : Measurable (euclidNorm (d := d)) :=
        (by unfold euclidNorm euclidNormSq; fun_prop : Continuous (euclidNorm (d := d))).measurable
      have hShell_meas : MeasurableSet Shell :=
        (measurableSet_le measurable_const hnorm_meas).inter
          (measurableSet_le hnorm_meas measurable_const)
      calc ∫⁻ x : Fin d → ℝ, symmInd t x
          ≤ ∫⁻ x : Fin d → ℝ, Shell.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) x := lintegral_mono hsymm_le
        _ = volume Shell := by
            simp only [lintegral_indicator hShell_meas, Pi.one_apply, lintegral_const, one_mul,
              Measure.restrict_apply_univ]
        _ ≤ ENNReal.ofReal (((bt + (ρ : ℝ)) ^ d - (max 0 (bt - (ρ : ℝ))) ^ d) * ballVol d) :=
            volume_closed_shell_le hd (le_max_left _ _) (max_le (by linarith) (by linarith))
        _ ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ d * (d : ℝ) * (ρ : ℝ) * ((T : ℝ) + (ρ : ℝ)) ^ (d - 1)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hpow := pow_sub_pow_le (d := d) (a := max 0 (bt - (ρ : ℝ))) (b := bt + (ρ : ℝ))
              (le_max_left _ _) (max_le (by linarith) (by linarith))
            have hgap : (bt + (ρ : ℝ)) - max 0 (bt - (ρ : ℝ)) ≤ 2 * (ρ : ℝ) := by
              have : bt - (ρ : ℝ) ≤ max 0 (bt - (ρ : ℝ)) := le_max_right _ _
              linarith
            have hrad_le : (bt + (ρ : ℝ)) ^ (d - 1) ≤ ((T : ℝ) + (ρ : ℝ)) ^ (d - 1) :=
              pow_le_pow_left₀ (by linarith) (by linarith) (d - 1)
            have hbv : ballVol d ≤ (2 : ℝ) ^ d := ballVol_le_two_pow d
            have hmul1 : (d : ℝ) * ((bt + (ρ : ℝ)) - max 0 (bt - (ρ : ℝ))) ≤ (d : ℝ) * (2 * (ρ : ℝ)) :=
              mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg d)
            have h1 : (bt + (ρ : ℝ)) ^ d - (max 0 (bt - (ρ : ℝ))) ^ d ≤
                (d : ℝ) * (2 * (ρ : ℝ)) * ((T : ℝ) + (ρ : ℝ)) ^ (d - 1) :=
              hpow.trans (mul_le_mul hmul1 hrad_le (pow_nonneg (by linarith) _) (by positivity))
            have h2 := mul_le_mul h1 hbv (ballVol_pos d).le (by positivity)
            linarith
    have hlint_le : ∫⁻ t in Ioo (0 : ℝ) (L : ℝ), ∫⁻ x : Fin d → ℝ, symmInd t x ≤
        ENNReal.ofReal (2 * (L : ℝ) * (2 : ℝ) ^ d * (d : ℝ) * (ρ : ℝ) * ((T : ℝ) + (ρ : ℝ)) ^ (d - 1)) := by
      calc ∫⁻ t in Ioo (0 : ℝ) (L : ℝ), ∫⁻ x : Fin d → ℝ, symmInd t x
          ≤ ∫⁻ _t in Ioo (0 : ℝ) (L : ℝ),
              ENNReal.ofReal (2 * (2 : ℝ) ^ d * (d : ℝ) * (ρ : ℝ) * ((T : ℝ) + (ρ : ℝ)) ^ (d - 1)) :=
            lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hlevel_bound t ht)
        _ = ENNReal.ofReal (2 * (2 : ℝ) ^ d * (d : ℝ) * (ρ : ℝ) * ((T : ℝ) + (ρ : ℝ)) ^ (d - 1)) *
              volume (Ioo (0 : ℝ) (L : ℝ)) := by
            rw [setLIntegral_const]
        _ = ENNReal.ofReal (2 * (L : ℝ) * (2 : ℝ) ^ d * (d : ℝ) * (ρ : ℝ) * ((T : ℝ) + (ρ : ℝ)) ^ (d - 1)) := by
            rw [Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    rw [← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤
      2 * (L : ℝ) * (2 : ℝ) ^ d * (d : ℝ) * (ρ : ℝ) * ((T : ℝ) + (ρ : ℝ)) ^ (d - 1))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
  refine ⟨huhat_bounds, huhat_int, huhat_integral, ?_⟩
  have htri : ∀ x, |u.pdf x - u_hat x| ≤ |u.pdf x - u_tilde x| + |u_tilde x - u_hat x| := fun x =>
    abs_sub_le _ _ _
  calc ∫ x, |u.pdf x - u_hat x|
      ≤ ∫ x, (|u.pdf x - u_tilde x| + |u_tilde x - u_hat x|) :=
        integral_mono (u.integrable.sub huhat_int).abs
          ((u.integrable.sub hutilde_int).abs.add (hutilde_int.sub huhat_int).abs) htri
    _ = (∫ x, |u.pdf x - u_tilde x|) + ∫ x, |u_tilde x - u_hat x| :=
        integral_add (u.integrable.sub hutilde_int).abs (hutilde_int.sub huhat_int).abs
    _ ≤ 2 * (L : ℝ) * (2 : ℝ) ^ d * (d : ℝ) * (ρ : ℝ) * ((T : ℝ) + (ρ : ℝ)) ^ (d - 1) +
          (2 * (T : ℝ)) ^ d * ((L : ℝ) / (j : ℝ)) := add_le_add hspatial_err hround_err
    _ = (e_j : ℝ) := by dsimp only [e_j]; push_cast; ring

/-! ## `L^α` Minkowski and Young Helpers -/

private lemma eLpNorm_toReal_rpow_eq {d : ℕ} {α : ℝ} (hα : 1 < α)
    {φ : (Fin d → ℝ) → ℝ} (hφm : AEStronglyMeasurable φ volume)
    (hφi : Integrable (fun x => |φ x| ^ α)) :
    (eLpNorm φ (ENNReal.ofReal α) volume).toReal = (∫ x, |φ x| ^ α) ^ (1 / α) := by
  have hα0 : 0 < α := by linarith
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hα0).ne' ENNReal.ofReal_ne_top hφm,
    ENNReal.toReal_ofReal hα0.le]
  have heq : (∫⁻ x, ‖φ x‖ₑ ^ α) = ∫⁻ x, ENNReal.ofReal (|φ x| ^ α) :=
    lintegral_congr fun x => by rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hα0.le]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hφi (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) α),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) α) (by positivity),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) α) _)]

private lemma eLpNorm_ne_top_of_rpow {d : ℕ} {α : ℝ} (hα : 1 < α)
    {φ : (Fin d → ℝ) → ℝ} (hφm : AEStronglyMeasurable φ volume)
    (hφi : Integrable (fun x => |φ x| ^ α)) :
    eLpNorm φ (ENNReal.ofReal α) volume ≠ ⊤ := by
  have hα0 : 0 < α := by linarith
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hα0).ne' ENNReal.ofReal_ne_top hφm,
    ENNReal.toReal_ofReal hα0.le]
  refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
  have hlt := hφi.2
  rw [HasFiniteIntegral] at hlt
  have heq : (∫⁻ x, ‖φ x‖ₑ ^ α) = ∫⁻ x, ‖|φ x| ^ α‖ₑ := by
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hα0.le]
  rw [heq]; exact hlt.ne

private lemma Lalpha_add_le {d : ℕ} {α : ℝ} (hα : 1 < α)
    {φ ψ : (Fin d → ℝ) → ℝ}
    (hφm : AEStronglyMeasurable φ volume) (hψm : AEStronglyMeasurable ψ volume)
    (hφi : Integrable (fun x => |φ x| ^ α)) (hψi : Integrable (fun x => |ψ x| ^ α))
    (hsumi : Integrable (fun x => |φ x + ψ x| ^ α)) :
    (∫ x, |φ x + ψ x| ^ α) ^ (1 / α) ≤ (∫ x, |φ x| ^ α) ^ (1 / α) + (∫ x, |ψ x| ^ α) ^ (1 / α) := by
  have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal α := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hα.le
  rw [← eLpNorm_toReal_rpow_eq hα (φ := fun x => φ x + ψ x) (hφm.add hψm) hsumi,
    ← eLpNorm_toReal_rpow_eq hα hφm hφi,
    ← eLpNorm_toReal_rpow_eq hα hψm hψi,
    ← ENNReal.toReal_add (eLpNorm_ne_top_of_rpow hα hφm hφi) (eLpNorm_ne_top_of_rpow hα hψm hψi)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨eLpNorm_ne_top_of_rpow hα hφm hφi, eLpNorm_ne_top_of_rpow hα hψm hψi⟩) ?_
  change eLpNorm (φ + ψ) (ENNReal.ofReal α) volume ≤ _
  exact eLpNorm_add_le (f := φ) (g := ψ) h1le

private lemma integrable_abs_sub_rpow {d : ℕ} {α : ℝ} (hα : 1 < α) {u v : Density d}
    (hu : HasFiniteRenyiEntropy α u) (hv : HasFiniteRenyiEntropy α v) :
    Integrable (fun x => |u.pdf x - v.pdf x| ^ α) := by
  have hα0 : 0 < α := by linarith
  refine Integrable.mono' ((hu.add hv).const_mul ((2 : ℝ) ^ α))
    (((u.integrable.sub v.integrable).abs.aestronglyMeasurable.aemeasurable.pow_const α).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have htri : |u.pdf x - v.pdf x| ≤ 2 * max (u.pdf x) (v.pdf x) := by
    rw [abs_le]; constructor <;> linarith [u.nonneg x, v.nonneg x,
      le_max_left (u.pdf x) (v.pdf x), le_max_right (u.pdf x) (v.pdf x)]
  calc |u.pdf x - v.pdf x| ^ α ≤ (2 * max (u.pdf x) (v.pdf x)) ^ α :=
        Real.rpow_le_rpow (abs_nonneg _) htri hα0.le
    _ = 2 ^ α * (max (u.pdf x) (v.pdf x)) ^ α :=
        Real.mul_rpow (by norm_num) (le_trans (v.nonneg x) (le_max_right _ _))
    _ ≤ 2 ^ α * ((u.pdf x) ^ α + (v.pdf x) ^ α) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total (u.pdf x) (v.pdf x) with hle | hge
        · rw [max_eq_right hle]; linarith [Real.rpow_nonneg (u.nonneg x) α]
        · rw [max_eq_left hge]; linarith [Real.rpow_nonneg (v.nonneg x) α]

private lemma Lalpha_tri_density {d : ℕ} {α : ℝ} (hα : 1 < α) {u v : Density d}
    (hu : HasFiniteRenyiEntropy α u) (hv : HasFiniteRenyiEntropy α v) :
    |(∫ x, |u.pdf x| ^ α) ^ (1 / α) - (∫ x, |v.pdf x| ^ α) ^ (1 / α)| ≤
      (∫ x, |u.pdf x - v.pdf x| ^ α) ^ (1 / α) := by
  have hiu : Integrable (fun x => |u.pdf x| ^ α) := by
    have heq : (fun x => |u.pdf x| ^ α) = fun x => (u.pdf x) ^ α :=
      funext fun x => by rw [abs_of_nonneg (u.nonneg x)]
    rw [heq]; exact hu
  have hiv : Integrable (fun x => |v.pdf x| ^ α) := by
    have heq : (fun x => |v.pdf x| ^ α) = fun x => (v.pdf x) ^ α :=
      funext fun x => by rw [abs_of_nonneg (v.nonneg x)]
    rw [heq]; exact hv
  have hiuv : Integrable (fun x => |u.pdf x - v.pdf x| ^ α) := integrable_abs_sub_rpow hα hu hv
  have h1 : (∫ x, |u.pdf x| ^ α) ^ (1 / α) ≤
      (∫ x, |u.pdf x - v.pdf x| ^ α) ^ (1 / α) + (∫ x, |v.pdf x| ^ α) ^ (1 / α) := by
    have hsum : (fun x => |(u.pdf x - v.pdf x) + v.pdf x| ^ α) = fun x => |u.pdf x| ^ α :=
      funext fun x => by ring_nf
    have hle := Lalpha_add_le hα (φ := fun x => u.pdf x - v.pdf x) (ψ := v.pdf)
      (u.integrable.sub v.integrable).aestronglyMeasurable
      v.integrable.aestronglyMeasurable hiuv hiv (by rw [hsum]; exact hiu)
    rwa [hsum] at hle
  have h2 : (∫ x, |v.pdf x| ^ α) ^ (1 / α) ≤
      (∫ x, |u.pdf x - v.pdf x| ^ α) ^ (1 / α) + (∫ x, |u.pdf x| ^ α) ^ (1 / α) := by
    have hsum : (fun x => |(v.pdf x - u.pdf x) + u.pdf x| ^ α) = fun x => |v.pdf x| ^ α :=
      funext fun x => by ring_nf
    have hivu : Integrable (fun x => |v.pdf x - u.pdf x| ^ α) := integrable_abs_sub_rpow hα hv hu
    have hle := Lalpha_add_le hα (φ := fun x => v.pdf x - u.pdf x) (ψ := u.pdf)
      (v.integrable.sub u.integrable).aestronglyMeasurable
      u.integrable.aestronglyMeasurable hivu hiu (by rw [hsum]; exact hiv)
    have hsym : (∫ x, |v.pdf x - u.pdf x| ^ α) = ∫ x, |u.pdf x - v.pdf x| ^ α :=
      integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [abs_sub_comm])
    rw [hsum, hsym] at hle; exact hle
  rw [abs_le]; constructor <;> linarith

private lemma young_conv_eLpNorm_le {d : ℕ} {α : ℝ} (hα : 1 < α)
    {p_dens : Density d} {φ : (Fin d → ℝ) → ℝ}
    (hp_meas : Measurable p_dens.pdf) (hφ_meas : Measurable φ)
    (hφ_nn : ∀ x, 0 ≤ φ x) (hφ_int : Integrable (fun x => (φ x) ^ α)) :
    eLpNorm (fun x => ∫ y, p_dens.pdf y * φ (x - y)) (ENNReal.ofReal α) volume ≤
      ENNReal.ofReal ((∫ y, (φ y) ^ α) ^ (1 / α)) := by
  have hα0 : 0 < α := by linarith
  have hmeas : AEStronglyMeasurable (fun x => ∫ y, p_dens.pdf y * φ (x - y)) volume := by
    refine (StronglyMeasurable.integral_prod_right ?_).aestronglyMeasurable
    exact ((hp_meas.comp measurable_snd).mul (hφ_meas.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable
  have hy := young_L1_Lalpha_ennreal hα
    (a := fun y => ENNReal.ofReal (p_dens.pdf y))
    (b := fun y => ENNReal.ofReal (φ y))
    hp_meas.ennreal_ofReal.aemeasurable hφ_meas.ennreal_ofReal.aemeasurable
  have ha1 : (∫⁻ y, ENNReal.ofReal (p_dens.pdf y)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal p_dens.integrable (Eventually.of_forall p_dens.nonneg),
      p_dens.integral_one, ENNReal.ofReal_one]
  rw [ha1, ENNReal.one_rpow, one_mul] at hy
  have hy_pow := ENNReal.rpow_le_rpow hy (show 0 ≤ 1 / α by positivity)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hα0).ne' ENNReal.ofReal_ne_top hmeas,
    ENNReal.toReal_ofReal hα0.le]
  refine le_trans (ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by positivity)) (hy_pow.trans ?_)
  · rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (integral_nonneg fun y => mul_nonneg (p_dens.nonneg y) (hφ_nn _))]
    have hmul_eq : (∫⁻ y, ENNReal.ofReal (p_dens.pdf y) * ENNReal.ofReal (φ (x - y))) =
        ∫⁻ y, ENNReal.ofReal (p_dens.pdf y * φ (x - y)) :=
      lintegral_congr fun y => (ENNReal.ofReal_mul (p_dens.nonneg y)).symm
    have hm : AEStronglyMeasurable (fun y => p_dens.pdf y * φ (x - y)) volume :=
      (hp_meas.mul (hφ_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    have hconv_le : ENNReal.ofReal (∫ y, p_dens.pdf y * φ (x - y)) ≤
        ∫⁻ y, ENNReal.ofReal (p_dens.pdf y) * ENNReal.ofReal (φ (x - y)) := by
      rw [hmul_eq, integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun y => mul_nonneg (p_dens.nonneg y) (hφ_nn _)) hm]
      exact ENNReal.ofReal_toReal_le
    exact ENNReal.rpow_le_rpow hconv_le hα0.le
  · refine le_of_eq ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun y => Real.rpow_nonneg (hφ_nn y) _) (by positivity),
      ofReal_integral_eq_lintegral_ofReal hφ_int (Eventually.of_forall fun y => Real.rpow_nonneg (hφ_nn y) _)]
    congr 1; refine lintegral_congr fun y => ENNReal.ofReal_rpow_of_nonneg (hφ_nn y) hα0.le

private lemma Lalpha_conv_sub_le {d : ℕ} {α : ℝ} (hα : 1 < α)
    {f1 g1 f2 g2 : Density d}
    (hf1 : HasFiniteRenyiEntropy α f1) (hg1 : HasFiniteRenyiEntropy α g1)
    (hf2 : HasFiniteRenyiEntropy α f2) (hg2 : HasFiniteRenyiEntropy α g2)
    (hf1_meas : Measurable f1.pdf) (hg1_meas : Measurable g1.pdf)
    (hf2_meas : Measurable f2.pdf) (hg2_meas : Measurable g2.pdf)
    {M : ℝ} (hf1_bdd : ∀ x, f1.pdf x ≤ M) (hg1_bdd : ∀ x, g1.pdf x ≤ M)
    (hf2_bdd : ∀ x, f2.pdf x ≤ M) (hg2_bdd : ∀ x, g2.pdf x ≤ M) :
    (∫ x, |(convDensityD f1 g1).pdf x - (convDensityD f2 g2).pdf x| ^ α) ^ (1 / α) ≤
      (∫ x, |f1.pdf x - f2.pdf x| ^ α) ^ (1 / α) + (∫ x, |g1.pdf x - g2.pdf x| ^ α) ^ (1 / α) := by
  have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal α := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hα.le
  have hH1_fin : HasFiniteRenyiEntropy α (convDensityD f1 g1) := (hasFiniteRenyiEntropy_conv hα hf1 hg1).1
  have hH2_fin : HasFiniteRenyiEntropy α (convDensityD f2 g2) := (hasFiniteRenyiEntropy_conv hα hf2 hg2).1
  have hint_dH := integrable_abs_sub_rpow hα hH1_fin hH2_fin
  have hint_df : Integrable (fun x => |f1.pdf x - f2.pdf x| ^ α) := integrable_abs_sub_rpow hα hf1 hf2
  have hint_dg : Integrable (fun x => |g1.pdf x - g2.pdf x| ^ α) := integrable_abs_sub_rpow hα hg1 hg2
  have hfm : Measurable (fun y => |f1.pdf y - f2.pdf y|) := continuous_abs.measurable.comp (hf1_meas.sub hf2_meas)
  have hgm : Measurable (fun y => |g1.pdf y - g2.pdf y|) := continuous_abs.measurable.comp (hg1_meas.sub hg2_meas)
  have hpt : ∀ x, |(convDensityD f1 g1).pdf x - (convDensityD f2 g2).pdf x| ≤
      (∫ y, g1.pdf y * |f1.pdf (x - y) - f2.pdf (x - y)|) +
      (∫ y, f2.pdf y * |g1.pdf (x - y) - g2.pdf (x - y)|) := fun x => by
    have hcomm : ∫ y, |f1.pdf y - f2.pdf y| * g1.pdf (x - y) =
        ∫ y, g1.pdf y * |f1.pdf (x - y) - f2.pdf (x - y)| := by
      rw [← MeasureTheory.integral_sub_left_eq_self (fun y => |f1.pdf y - f2.pdf y| * g1.pdf (x - y)) volume x]
      refine integral_congr_ae (Eventually.of_forall fun y => by dsimp only; simp only [sub_sub_cancel]; ring)
    rw [← hcomm]
    dsimp only [convDensityD, densityConv]
    have hint_fg1 : Integrable (fun y => f1.pdf y * g1.pdf (x - y)) := by
      refine Integrable.mono' ((g1.integrable.comp_sub_left x).const_mul M)
        ((hf1_meas.mul (hg1_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (f1.nonneg y) (g1.nonneg (x - y)))]
          exact mul_le_mul_of_nonneg_right (hf1_bdd y) (g1.nonneg (x - y)))
    have hint_fg2 : Integrable (fun y => f2.pdf y * g2.pdf (x - y)) := by
      refine Integrable.mono' ((g2.integrable.comp_sub_left x).const_mul M)
        ((hf2_meas.mul (hg2_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (f2.nonneg y) (g2.nonneg (x - y)))]
          exact mul_le_mul_of_nonneg_right (hf2_bdd y) (g2.nonneg (x - y)))
    have hint_t1 : Integrable (fun y => |f1.pdf y - f2.pdf y| * g1.pdf (x - y)) := by
      refine Integrable.mono' ((g1.integrable.comp_sub_left x).const_mul (M + M))
        ((hfm.mul (hg1_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (g1.nonneg (x - y)))]
          refine mul_le_mul_of_nonneg_right ?_ (g1.nonneg (x - y))
          rw [abs_le]; constructor <;> linarith [f1.nonneg y, hf1_bdd y, f2.nonneg y, hf2_bdd y])
    have hint_t2 : Integrable (fun y => f2.pdf y * |g1.pdf (x - y) - g2.pdf (x - y)|) := by
      refine Integrable.mono' (f2.integrable.const_mul (M + M))
        ((hf2_meas.mul (hgm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (f2.nonneg y) (abs_nonneg _)), mul_comm (M + M)]
          refine mul_le_mul_of_nonneg_left ?_ (f2.nonneg y)
          rw [abs_le]; constructor <;> linarith [g1.nonneg (x - y), hg1_bdd (x - y), g2.nonneg (x - y), hg2_bdd (x - y)])
    rw [← integral_sub hint_fg1 hint_fg2]
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_add hint_t1 hint_t2]
    refine integral_mono (hint_fg1.sub hint_fg2).abs (hint_t1.add hint_t2) fun y => ?_
    have hsplit : f1.pdf y * g1.pdf (x - y) - f2.pdf y * g2.pdf (x - y) =
        (f1.pdf y - f2.pdf y) * g1.pdf (x - y) + f2.pdf y * (g1.pdf (x - y) - g2.pdf (x - y)) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (g1.nonneg (x - y)), abs_of_nonneg (f2.nonneg y)]
  have hY1 := young_conv_eLpNorm_le hα (p_dens := g1) hg1_meas hfm (fun _ => abs_nonneg _) hint_df
  have hY2 := young_conv_eLpNorm_le hα (p_dens := f2) hf2_meas hgm (fun _ => abs_nonneg _) hint_dg
  have hY1_meas : AEStronglyMeasurable (fun x => ∫ y, g1.pdf y * |f1.pdf (x - y) - f2.pdf (x - y)|) volume :=
    ((hg1_meas.comp measurable_snd).mul
      (hfm.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hY2_meas : AEStronglyMeasurable (fun x => ∫ y, f2.pdf y * |g1.pdf (x - y) - g2.pdf (x - y)|) volume :=
    ((hf2_meas.comp measurable_snd).mul
      (hgm.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  rw [← eLpNorm_toReal_rpow_eq hα
    (φ := fun x => (convDensityD f1 g1).pdf x - (convDensityD f2 g2).pdf x)
    ((convDensityD f1 g1).integrable.sub (convDensityD f2 g2).integrable).aestronglyMeasurable
    hint_dH]
  have hmono : eLpNorm (fun x => (convDensityD f1 g1).pdf x - (convDensityD f2 g2).pdf x)
      (ENNReal.ofReal α) volume ≤
      eLpNorm ((fun x => ∫ y, g1.pdf y * |f1.pdf (x - y) - f2.pdf (x - y)|) +
        (fun x => ∫ y, f2.pdf y * |g1.pdf (x - y) - g2.pdf (x - y)|)) (ENNReal.ofReal α) volume := by
    refine eLpNorm_mono
      ((convDensityD f1 g1).integrable.sub (convDensityD f2 g2).integrable).aestronglyMeasurable fun x => ?_
    simp only [Pi.add_apply, Real.norm_eq_abs]
    exact (hpt x).trans (le_abs_self _)
  have hle_enn : eLpNorm (fun x => (convDensityD f1 g1).pdf x - (convDensityD f2 g2).pdf x)
      (ENNReal.ofReal α) volume ≤
      ENNReal.ofReal ((∫ y, |f1.pdf y - f2.pdf y| ^ α) ^ (1 / α) + (∫ y, |g1.pdf y - g2.pdf y| ^ α) ^ (1 / α)) := by
    calc _ ≤ eLpNorm _ (ENNReal.ofReal α) volume := hmono
      _ ≤ eLpNorm (fun x => ∫ y, g1.pdf y * |f1.pdf (x - y) - f2.pdf (x - y)|) (ENNReal.ofReal α) volume +
          eLpNorm (fun x => ∫ y, f2.pdf y * |g1.pdf (x - y) - g2.pdf (x - y)|) (ENNReal.ofReal α) volume :=
          eLpNorm_add_le
            (f := fun x => ∫ y, g1.pdf y * |f1.pdf (x - y) - f2.pdf (x - y)|)
            (g := fun x => ∫ y, f2.pdf y * |g1.pdf (x - y) - g2.pdf (x - y)|) h1le
      _ ≤ ENNReal.ofReal ((∫ y, |f1.pdf y - f2.pdf y| ^ α) ^ (1 / α)) +
          ENNReal.ofReal ((∫ y, |g1.pdf y - g2.pdf y| ^ α) ^ (1 / α)) := add_le_add hY1 hY2
      _ = _ := (ENNReal.ofReal_add (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _)
          (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _)).symm
  rw [← ENNReal.toReal_ofReal (add_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _)
    (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _))]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn

/-! ## Stage 3: Explicit Computable `j` and `R_1` Grid Approximation Theorem -/

/-- Explicit computable upper bound constant `C_e` such that `e_j ≤ C_e / j` for all `j ≥ 1`. -/
def stage3Ce (d : ℕ) (T L : ℚ) : ℚ :=
  2 * L * (2 : ℚ) ^ d * (d : ℚ) * (2 * T * (d : ℚ)) * (T + 2 * T * (d : ℚ)) ^ (d - 1) + (2 * T) ^ d * L

/-- Explicit computable grid resolution `j ≥ 1` guaranteeing Stage 3 error `|R_1(f_bar, g_bar) - c_d(α)| ≤ ε / 2`. -/
def stage3GridJ (d : ℕ) (T L : ℚ) (p _q : ℕ) (ε : ℚ) : ℕ :=
  let M_L : ℚ := max 1 L
  let J_rat : ℚ := (2 * p : ℚ) * (2 : ℚ) ^ (2 * p + 1)
  let b_target : ℚ := min (1 / 4) (min (1 / (5 * J_rat)) (ε / (16 * J_rat)))
  let η_b : ℚ := min (1 / 2) (b_target / (4 * M_L ^ p))
  let e_target : ℚ := min (1 / 4) (η_b ^ p)
  max 1 (Nat.ceil (stage3Ce d T L / e_target))

lemma stage3GridJ_pos (d : ℕ) (T L : ℚ) (p q : ℕ) (ε : ℚ) : 1 ≤ stage3GridJ d T L p q ε :=
  le_max_left 1 _

/-- Abstract `L^α` error bound for `u_bar = u_hat / m_hat` relative to `u`. -/
private lemma Lalpha_normalized_sub_le {d : ℕ} {α : ℝ} (hα : 1 < α)
    {u u_bar : Density d} (hu : HasFiniteRenyiEntropy α u) (hubar : HasFiniteRenyiEntropy α u_bar)
    {u_hat : (Fin d → ℝ) → ℝ} (huhat_int : Integrable u_hat)
    (hint_diff : Integrable (fun x => |u_hat x - u.pdf x| ^ α))
    {m_hat : ℝ} (hm_ge : 1 / 2 < m_hat)
    (heq : ∀ x, u_bar.pdf x = u_hat x / m_hat) :
    (∫ x, |u_bar.pdf x - u.pdf x| ^ α) ^ (1 / α) ≤
      2 * (∫ x, |u_hat x - u.pdf x| ^ α) ^ (1 / α) +
      2 * |1 - m_hat| * (∫ x, |u.pdf x| ^ α) ^ (1 / α) := by
  have hα0 : 0 < α := by linarith
  have hint2 : Integrable (fun x => |u.pdf x| ^ α) := by
    have h : (fun x => |u.pdf x| ^ α) = fun x => (u.pdf x) ^ α :=
      funext fun x => by rw [abs_of_nonneg (u.nonneg x)]
    rw [h]; exact hu
  have hint_c1 : Integrable (fun x => |(1 / m_hat) * (u_hat x - u.pdf x)| ^ α) := by
    have h : (fun x => |(1 / m_hat) * (u_hat x - u.pdf x)| ^ α) =
        fun x => (|1 / m_hat| ^ α) * |u_hat x - u.pdf x| ^ α := by
      funext x; rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [h]; exact hint_diff.const_mul _
  have hint_c2 : Integrable (fun x => |((1 - m_hat) / m_hat) * u.pdf x| ^ α) := by
    have h : (fun x => |((1 - m_hat) / m_hat) * u.pdf x| ^ α) =
        fun x => (|(1 - m_hat) / m_hat| ^ α) * |u.pdf x| ^ α := by
      funext x; rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [h]; exact hint2.const_mul _
  have hint_lhs : Integrable (fun x => |u_bar.pdf x - u.pdf x| ^ α) :=
    integrable_abs_sub_rpow hα hubar hu
  have hsplit : (fun x => |(1 / m_hat) * (u_hat x - u.pdf x) + ((1 - m_hat) / m_hat) * u.pdf x| ^ α) =
      fun x => |u_bar.pdf x - u.pdf x| ^ α := by
    funext x; congr 1
    have h1 : (1 / m_hat) * (u_hat x - u.pdf x) + ((1 - m_hat) / m_hat) * u.pdf x = u_hat x / m_hat - u.pdf x := by
      have hm0 : m_hat ≠ 0 := by linarith
      field_simp [hm0]; ring
    rw [h1, heq x]
  have hnorm_sum : (∫ x, |u_bar.pdf x - u.pdf x| ^ α) ^ (1 / α) ≤
      (∫ x, |(1 / m_hat) * (u_hat x - u.pdf x)| ^ α) ^ (1 / α) +
      (∫ x, |((1 - m_hat) / m_hat) * u.pdf x| ^ α) ^ (1 / α) := by
    have hle := Lalpha_add_le hα
      (φ := fun x => (1 / m_hat) * (u_hat x - u.pdf x))
      (ψ := fun x => ((1 - m_hat) / m_hat) * u.pdf x)
      ((huhat_int.sub u.integrable).const_mul (1 / m_hat)).aestronglyMeasurable
      (u.integrable.const_mul ((1 - m_hat) / m_hat)).aestronglyMeasurable
      hint_c1 hint_c2 (by rw [hsplit]; exact hint_lhs)
    rwa [hsplit] at hle
  have hscale : ∀ (c : ℝ) (φ : (Fin d → ℝ) → ℝ),
      (∫ x, |c * φ x| ^ α) ^ (1 / α) = |c| * (∫ x, |φ x| ^ α) ^ (1 / α) := fun c φ => by
    have h1 : (fun x => |c * φ x| ^ α) = fun x => |c| ^ α * |φ x| ^ α := by
      funext x; rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [h1, integral_const_mul,
      Real.mul_rpow (by positivity) (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hα0.ne', Real.rpow_one]
  rw [hscale, hscale, abs_of_pos (by positivity : 0 < 1 / m_hat), abs_div, abs_of_pos (by linarith : 0 < m_hat)] at hnorm_sum
  have h1m_le2 : 1 / m_hat ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h2m_le : |1 - m_hat| / m_hat ≤ 2 * |1 - m_hat| := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [abs_nonneg (1 - m_hat)]
  have ht1 : 1 / m_hat * (∫ x, |u_hat x - u.pdf x| ^ α) ^ (1 / α) ≤
      2 * (∫ x, |u_hat x - u.pdf x| ^ α) ^ (1 / α) :=
    mul_le_mul_of_nonneg_right h1m_le2 (Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg (u_hat x - u.pdf x)) α) (1 / α))
  have ht2 : |1 - m_hat| / m_hat * (∫ x, |u.pdf x| ^ α) ^ (1 / α) ≤
      2 * |1 - m_hat| * (∫ x, |u.pdf x| ^ α) ^ (1 / α) :=
    mul_le_mul_of_nonneg_right h2m_le (Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg (u.pdf x)) α) (1 / α))
  linarith

/-- Discretize a single continuous radial nonincreasing density `u` to `u_bar ∈ gridList` with
`‖u_bar - u‖_α ≤ b_target`. -/
private lemma stage3_disc_one {d : ℕ} (hd : 1 ≤ d) {T L : ℚ} (hT : 0 < T) (hL : 0 < L)
    {p q : ℕ} (hq : 1 ≤ q) (hpq : q < p) {ε : ℚ} (hε : 0 < ε)
    {u : Density d} (hu : HasFiniteRenyiEntropy ((p : ℝ) / (q : ℝ)) u)
    (hu_cont : Continuous u.pdf) (hu_rad : IsRadialNoninc u.pdf)
    (hu_bdd : ∀ x, u.pdf x ≤ (L : ℝ)) (hu_supp : ∀ x, (T : ℝ) ≤ euclidNorm x → u.pdf x = 0) :
    let j := stage3GridJ d T L p q ε
    let J_rat : ℚ := (2 * p : ℚ) * (2 : ℚ) ^ (2 * p + 1)
    let b_target : ℚ := min (1 / 4) (min (1 / (5 * J_rat)) (ε / (16 * J_rat)))
    ∃ u_bar : CubeStep d, u_bar ∈ gridList d T hT j (stage3GridJ_pos d T L p q ε) ∧
      (∫ x, |u_bar.pdf x - u.pdf x| ^ ((p : ℝ) / (q : ℝ))) ^ (1 / ((p : ℝ) / (q : ℝ))) ≤ (b_target : ℝ) := by
  intro j J_rat b_target
  have hj : 1 ≤ j := stage3GridJ_pos d T L p q ε
  have hp : 1 ≤ p := by omega
  have hα_gt1 : (1 : ℝ) < (p : ℝ) / (q : ℝ) := (one_lt_div (Nat.cast_pos.mpr hq)).mpr (by exact_mod_cast hpq)
  have hα_pos : (0 : ℝ) < (p : ℝ) / (q : ℝ) := by linarith
  set α : ℝ := (p : ℝ) / (q : ℝ)
  set h : ℚ := 2 * T / (j : ℚ)
  set ρ : ℚ := 2 * T * (d : ℚ) / (j : ℚ)
  set e_j : ℚ := 2 * L * (2 : ℚ) ^ d * (d : ℚ) * ρ * (T + ρ) ^ (d - 1) + (2 * T) ^ d * L / (j : ℚ)
  set M_L : ℚ := max 1 L
  set η_b : ℚ := min (1 / 2) (b_target / (4 * M_L ^ p))
  set e_target : ℚ := min (1 / 4) (η_b ^ p)
  have hML_ge1 : (1 : ℚ) ≤ M_L := le_max_left 1 L
  have hML_geL : L ≤ M_L := le_max_right 1 L
  have hJ_pos : 0 < J_rat := mul_pos (by positivity) (by positivity)
  have hbt_pos : 0 < b_target := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hηb_pos : 0 < η_b := lt_min (by norm_num) (div_pos hbt_pos (by positivity))
  have het_pos : 0 < e_target := lt_min (by norm_num) (pow_pos hηb_pos p)
  have hej_le_et : e_j ≤ e_target := by
    have hρ_le : ρ ≤ 2 * T * (d : ℚ) := by
      dsimp only [ρ]; exact div_le_self (by positivity) (by exact_mod_cast hj)
    have hej_le_Ce : e_j ≤ stage3Ce d T L / (j : ℚ) := by
      dsimp only [e_j, ρ, stage3Ce]
      have hj_pos_Q : (0 : ℚ) < (j : ℚ) := Nat.cast_pos.mpr hj
      have hpow_le : (T + 2 * T * (d : ℚ) / (j : ℚ)) ^ (d - 1) ≤ (T + 2 * T * (d : ℚ)) ^ (d - 1) :=
        pow_le_pow_left₀ (by positivity) (add_le_add_right hρ_le T) (d - 1)
      have h1 : 2 * L * (2 : ℚ) ^ d * (d : ℚ) * (2 * T * (d : ℚ) / (j : ℚ)) *
            (T + 2 * T * (d : ℚ) / (j : ℚ)) ^ (d - 1) ≤
          2 * L * (2 : ℚ) ^ d * (d : ℚ) * (2 * T * (d : ℚ)) * (T + 2 * T * (d : ℚ)) ^ (d - 1) / (j : ℚ) := by
        have hrew1 : 2 * L * (2 : ℚ) ^ d * (d : ℚ) * (2 * T * (d : ℚ) / (j : ℚ)) *
            (T + 2 * T * (d : ℚ) / (j : ℚ)) ^ (d - 1) =
            (2 * L * (2 : ℚ) ^ d * (d : ℚ) * (2 * T * (d : ℚ)) *
            (T + 2 * T * (d : ℚ) / (j : ℚ)) ^ (d - 1)) / (j : ℚ) := by ring
        rw [hrew1]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hj_pos_Q.le
      rw [add_div]; exact add_le_add_left h1 _
    have hj_ge : stage3Ce d T L / e_target ≤ (j : ℚ) := by
      have h1 : (Nat.ceil (stage3Ce d T L / e_target) : ℚ) ≤ (j : ℚ) := by
        exact_mod_cast le_max_right 1 (Nat.ceil (stage3Ce d T L / e_target))
      exact (Nat.le_ceil _).trans h1
    have hCe_div : stage3Ce d T L / (j : ℚ) ≤ e_target := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hj)]
      have := (div_le_iff₀ het_pos).mp hj_ge
      linarith
    exact hej_le_Ce.trans hCe_div
  have hej_le_quarter : (e_j : ℝ) ≤ 1 / 4 := by
    have h1 : e_j ≤ 1 / 4 := hej_le_et.trans (min_le_left _ _)
    have h2 : (e_j : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by exact_mod_cast h1
    simpa using h2
  have hej_le_ηbp : (e_j : ℝ) ≤ (η_b : ℝ) ^ p := by
    have h1 : e_j ≤ η_b ^ p := hej_le_et.trans (min_le_right _ _)
    have h2 : (e_j : ℝ) ≤ ((η_b ^ p : ℚ) : ℝ) := by exact_mod_cast h1
    simpa using h2
  have hej_nn : (0 : ℝ) ≤ (e_j : ℝ) := by
    have : (0 : ℚ) ≤ e_j := by dsimp only [e_j, ρ]; positivity
    exact_mod_cast this
  have ⟨huhat_b, huhat_int, huhat_m, huhat_L1⟩ :=
    radial_grid_L1_approx hd hT hL hj hu_cont hu_rad hu_bdd hu_supp
  set c_u := gridFloorWeights T L j u
  set u_hat := gridHatPdf T L j u
  set m_hat : ℝ := ∫ x, u_hat x
  have h1m : |1 - m_hat| ≤ (e_j : ℝ) := by
    rw [← u.integral_one]; dsimp only [m_hat]
    rw [← integral_sub u.integrable huhat_int]
    exact abs_integral_le_integral_abs.trans huhat_L1
  have hm_ge : 1 / 2 < m_hat := by linarith [(abs_le.mp h1m).2]
  have hsum_c_pos : 0 < ∑ m : Fin d → Fin j, (c_u m : ℚ) := by
    have hcast_pos : (0 : ℝ) < ∑ m : Fin d → Fin j, ((c_u m : ℕ) : ℝ) := by
      have hpos_coef : (0 : ℝ) < (h : ℝ) ^ d * ((L : ℝ) / (j : ℝ)) := by
        have hh_pos : (0 : ℝ) < (h : ℝ) := by dsimp only [h]; push_cast; positivity
        positivity
      have hm_pos : 0 < m_hat := by linarith
      rw [huhat_m] at hm_pos
      exact pos_of_mul_pos_right hm_pos hpos_coef.le
    exact_mod_cast hcast_pos
  let u_bar : CubeStep d := mkGridStep T hT j hj c_u hsum_c_pos
  have hubar_mem : u_bar ∈ gridList d T hT j hj := mem_gridList hT hj c_u hsum_c_pos
  have huhat_m' : m_hat = ((h : ℝ) ^ d * ((L : ℝ) / (j : ℝ))) * ∑ m : Fin d → Fin j, ((c_u m : ℕ) : ℝ) := huhat_m
  have hubar_eq : ∀ x, u_bar.pdf x = u_hat x / m_hat := fun x => by
    dsimp only [CubeStep.pdf, u_hat, gridHatPdf]
    rw [huhat_m', Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hL_pos_R : (0 : ℝ) < (L : ℝ) := Rat.cast_pos.mpr hL
    have hj_pos_R : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
    have hh_pos_R : (0 : ℝ) < (h : ℝ) := by dsimp only [h]; push_cast; positivity
    have hsum_R : (0 : ℝ) < ∑ m' : Fin d → Fin j, ((c_u m' : ℕ) : ℝ) := by exact_mod_cast hsum_c_pos
    have hh_eq : (h : ℝ) = 2 * (T : ℝ) / (j : ℝ) := by dsimp only [h]; push_cast; rfl
    have hw_cast : ((u_bar.w m : ℚ) : ℝ) =
        ((c_u m : ℕ) : ℝ) / ((h : ℝ) ^ d * ∑ m' : Fin d → Fin j, ((c_u m' : ℕ) : ℝ)) := by
      dsimp only [u_bar, mkGridStep]
      rw [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_sum]
      simp only [Rat.cast_natCast, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, ← hh_eq]
    rw [hw_cast]
    field_simp [hL_pos_R.ne', hj_pos_R.ne', hh_pos_R.ne', hsum_R.ne']
    rfl
  have hint1 : Integrable (fun x => |u_hat x - u.pdf x| ^ α) := by
    refine Integrable.mono' ((u.integrable.sub huhat_int).abs.const_mul ((M_L : ℝ) ^ (α - 1))) ?_ ?_
    · exact ((huhat_int.sub u.integrable).abs.aestronglyMeasurable.aemeasurable.pow_const α).aestronglyMeasurable
    · exact Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_sub_comm (u_hat x)]
        have habs_le : |u.pdf x - u_hat x| ≤ (M_L : ℝ) := by
          have hL_le : (L : ℝ) ≤ (M_L : ℝ) := by exact_mod_cast hML_geL
          rw [abs_le]; constructor <;> linarith [u.nonneg x, hu_bdd x, (huhat_b x).1, (huhat_b x).2]
        rcases eq_or_lt_of_le (abs_nonneg (u.pdf x - u_hat x)) with h0 | hpos
        · rw [← h0, Real.zero_rpow hα_pos.ne']; positivity
        · change |u.pdf x - u_hat x| ^ α ≤ (M_L : ℝ) ^ (α - 1) * |u.pdf x - u_hat x|
          rw [show |u.pdf x - u_hat x| ^ α = |u.pdf x - u_hat x| ^ (α - 1) * |u.pdf x - u_hat x| by
            rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le habs_le (by linarith)) hpos.le
  have hLα_hat : (∫ x, |u_hat x - u.pdf x| ^ α) ^ (1 / α) ≤ (M_L : ℝ) ^ p * (η_b : ℝ) := by
    have hpt : ∀ x, |u_hat x - u.pdf x| ^ α ≤ (M_L : ℝ) ^ (α - 1) * |u.pdf x - u_hat x| := fun x => by
      rw [abs_sub_comm (u_hat x)]
      have habs_le : |u.pdf x - u_hat x| ≤ (M_L : ℝ) := by
        have hL_le : (L : ℝ) ≤ (M_L : ℝ) := by exact_mod_cast hML_geL
        rw [abs_le]; constructor <;> linarith [u.nonneg x, hu_bdd x, (huhat_b x).1, (huhat_b x).2]
      rcases eq_or_lt_of_le (abs_nonneg (u.pdf x - u_hat x)) with h0 | hpos
      · rw [← h0, Real.zero_rpow hα_pos.ne', mul_zero]
      · rw [show |u.pdf x - u_hat x| ^ α = |u.pdf x - u_hat x| ^ (α - 1) * |u.pdf x - u_hat x| by
          rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le habs_le (by linarith)) hpos.le
    have hint_le : ∫ x, |u_hat x - u.pdf x| ^ α ≤ (M_L : ℝ) ^ (α - 1) * (e_j : ℝ) := by
      calc ∫ x, |u_hat x - u.pdf x| ^ α
          ≤ ∫ x, (M_L : ℝ) ^ (α - 1) * |u.pdf x - u_hat x| :=
            integral_mono hint1 ((u.integrable.sub huhat_int).abs.const_mul _) hpt
        _ = (M_L : ℝ) ^ (α - 1) * ∫ x, |u.pdf x - u_hat x| := integral_const_mul _ _
        _ ≤ (M_L : ℝ) ^ (α - 1) * (e_j : ℝ) := mul_le_mul_of_nonneg_left huhat_L1 (by positivity)
    have hML_ge1_R : (1 : ℝ) ≤ (M_L : ℝ) := by exact_mod_cast hML_ge1
    have hηb_le1_R : (η_b : ℝ) ≤ 1 := by
      have h1 : η_b ≤ 1 / 2 := min_le_left _ _
      have h2 : (η_b : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast h1
      norm_num at h2; linarith
    calc (∫ x, |u_hat x - u.pdf x| ^ α) ^ (1 / α)
        ≤ ((M_L : ℝ) ^ (α - 1) * (e_j : ℝ)) ^ (1 / α) :=
          Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) hint_le (by positivity)
      _ = ((M_L : ℝ) ^ (α - 1)) ^ (1 / α) * (e_j : ℝ) ^ (1 / α) :=
          Real.mul_rpow (by positivity) hej_nn
      _ ≤ (M_L : ℝ) ^ p * (η_b : ℝ) := by
          have h1 : ((M_L : ℝ) ^ (α - 1)) ^ (1 / α) ≤ (M_L : ℝ) ^ p := by
            rw [← Real.rpow_mul (by linarith), ← Real.rpow_natCast]
            refine Real.rpow_le_rpow_of_exponent_le hML_ge1_R ?_
            have : (α - 1) * (1 / α) ≤ 1 := by rw [mul_one_div, div_le_one hα_pos]; linarith
            have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
            linarith
          have h2 : (e_j : ℝ) ^ (1 / α) ≤ (η_b : ℝ) := by
            calc (e_j : ℝ) ^ (1 / α) ≤ ((η_b : ℝ) ^ p) ^ (1 / α) :=
                  Real.rpow_le_rpow hej_nn hej_le_ηbp (by positivity)
              _ = (η_b : ℝ) ^ ((p : ℝ) * (1 / α)) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (Rat.cast_nonneg.mpr hηb_pos.le)]
              _ ≤ (η_b : ℝ) ^ (1 : ℝ) := by
                  have hq_ge1 : (1 : ℝ) ≤ (p : ℝ) * (1 / α) := by
                    dsimp only [α]
                    have hp0 : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
                    have hq0 : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
                    have : (p : ℝ) * (1 / ((p : ℝ) / (q : ℝ))) = (q : ℝ) := by field_simp [hp0, hq0]
                    rw [this]; exact_mod_cast hq
                  exact Real.rpow_le_rpow_of_exponent_ge (Rat.cast_pos.mpr hηb_pos) hηb_le1_R hq_ge1
              _ = (η_b : ℝ) := Real.rpow_one _
          exact mul_le_mul h1 h2 (Real.rpow_nonneg hej_nn _) (by positivity)
  have hu_Lα : (∫ x, |u.pdf x| ^ α) ^ (1 / α) ≤ (M_L : ℝ) := by
    have h1 : ∫ x, |u.pdf x| ^ α ≤ (M_L : ℝ) ^ α := by
      calc ∫ x, |u.pdf x| ^ α = ∫ x, (u.pdf x) ^ α :=
            integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [abs_of_nonneg (u.nonneg x)])
        _ ≤ ∫ x, (M_L : ℝ) ^ (α - 1) * u.pdf x := by
            refine integral_mono hu (u.integrable.const_mul _) fun x => ?_
            have hle : u.pdf x ≤ (M_L : ℝ) := (hu_bdd x).trans (by exact_mod_cast hML_geL)
            rcases eq_or_lt_of_le (u.nonneg x) with h0 | hpos
            · rw [← h0, Real.zero_rpow hα_pos.ne', mul_zero]
            · rw [show (u.pdf x) ^ α = (u.pdf x) ^ (α - 1) * u.pdf x by
                rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]]
              exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le hle (by linarith)) hpos.le
        _ = (M_L : ℝ) ^ (α - 1) := by rw [integral_const_mul, u.integral_one, mul_one]
        _ ≤ (M_L : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hML_ge1) (by linarith)
    have h2 := Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) h1 (by positivity : 0 ≤ 1 / α)
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hα_pos.ne', Real.rpow_one] at h2
  refine ⟨u_bar, hubar_mem, ?_⟩
  have hnorm_sum := Lalpha_normalized_sub_le hα_gt1 hu (u_bar.hasFiniteRenyiEntropy hα_pos)
    huhat_int hint1 hm_ge hubar_eq
  have hej_le_ηb : (e_j : ℝ) ≤ (η_b : ℝ) := by
    have hηb_le1 : (η_b : ℝ) ≤ 1 := by
      have h1 : η_b ≤ 1 / 2 := min_le_left _ _
      have h2 : (η_b : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast h1
      norm_num at h2; linarith
    exact hej_le_ηbp.trans (pow_le_of_le_one (Rat.cast_nonneg.mpr hηb_pos.le) hηb_le1 (by omega))
  have hML_le_p : (M_L : ℝ) ≤ (M_L : ℝ) ^ p := le_self_pow₀ (by exact_mod_cast hML_ge1) (by omega)
  have hηb_bound : 4 * (M_L : ℝ) ^ p * (η_b : ℝ) ≤ (b_target : ℝ) := by
    have h1 : η_b ≤ b_target / (4 * M_L ^ p) := min_le_right _ _
    have h2 : (η_b : ℝ) ≤ (b_target : ℝ) / (4 * (M_L : ℝ) ^ p) := by
      have hcast : ((b_target / (4 * M_L ^ p) : ℚ) : ℝ) = (b_target : ℝ) / (4 * (M_L : ℝ) ^ p) := by
        push_cast; rfl
      rw [← hcast]; exact_mod_cast h1
    have h3 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (M_L : ℝ) ^ p)).mp h2
    linarith
  have hterm2 : 2 * |1 - m_hat| * (∫ x, |u.pdf x| ^ α) ^ (1 / α) ≤ 2 * (M_L : ℝ) ^ p * (η_b : ℝ) := by
    have h1 : |1 - m_hat| * (∫ x, |u.pdf x| ^ α) ^ (1 / α) ≤ (e_j : ℝ) * (M_L : ℝ) :=
      mul_le_mul h1m hu_Lα (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _) hej_nn
    have h2 : (e_j : ℝ) * (M_L : ℝ) ≤ (η_b : ℝ) * (M_L : ℝ) ^ p :=
      mul_le_mul hej_le_ηb hML_le_p (by positivity) (Rat.cast_nonneg.mpr hηb_pos.le)
    linarith
  change (∫ x, |u_bar.pdf x - u.pdf x| ^ α) ^ (1 / α) ≤ _ at hnorm_sum
  linarith [hnorm_sum, hLα_hat, hterm2, hηb_bound]

/-- Stage 3 grid approximation theorem: if `(f, g)` is a continuous radial nonincreasing minimizer
with `N_α(f) + N_α(g) = 1`, `f, g ≤ L`, and `supp(f), supp(g) ⊆ B_2^d(T)`, then for
`j = stage3GridJ d T L p q ε`, there exist `f_bar, g_bar ∈ gridList d T hT j hj` with
`|repiRatio α 1 f_bar.toDensity g_bar.toDensity - optLinearConst d α| ≤ ε / 2`. -/
lemma stage3_grid_repi_approx {d : ℕ} (hd : 1 ≤ d) {T L : ℚ} (hT : 0 < T) (hL : 0 < L)
    {p q : ℕ} (hq : 1 ≤ q) (hpq : q < p) {ε : ℚ} (hε : 0 < ε)
    {f g : Density d} (hf : HasFiniteRenyiEntropy ((p : ℝ) / (q : ℝ)) f)
    (hg : HasFiniteRenyiEntropy ((p : ℝ) / (q : ℝ)) g)
    (hf_cont : Continuous f.pdf) (hg_cont : Continuous g.pdf)
    (hf_rad : IsRadialNoninc f.pdf) (hg_rad : IsRadialNoninc g.pdf)
    (hnorm : renyiPower ((p : ℝ) / (q : ℝ)) f + renyiPower ((p : ℝ) / (q : ℝ)) g = 1)
    (hrat : repiRatio ((p : ℝ) / (q : ℝ)) 1 f g = optLinearConst d ((p : ℝ) / (q : ℝ)))
    (hf_bdd : ∀ x, f.pdf x ≤ (L : ℝ)) (hg_bdd : ∀ x, g.pdf x ≤ (L : ℝ))
    (hf_supp : ∀ x, (T : ℝ) ≤ euclidNorm x → f.pdf x = 0)
    (hg_supp : ∀ x, (T : ℝ) ≤ euclidNorm x → g.pdf x = 0) :
    let j := stage3GridJ d T L p q ε
    ∃ f_bar g_bar : CubeStep d,
      f_bar ∈ gridList d T hT j (stage3GridJ_pos d T L p q ε) ∧
      g_bar ∈ gridList d T hT j (stage3GridJ_pos d T L p q ε) ∧
      |repiRatio ((p : ℝ) / (q : ℝ)) 1 f_bar.toDensity g_bar.toDensity -
        optLinearConst d ((p : ℝ) / (q : ℝ))| ≤ (ε : ℝ) / 2 := by
  intro j
  have hp : 1 ≤ p := by omega
  have hα_gt1 : (1 : ℝ) < (p : ℝ) / (q : ℝ) := (one_lt_div (Nat.cast_pos.mpr hq)).mpr (by exact_mod_cast hpq)
  have hα_pos : (0 : ℝ) < (p : ℝ) / (q : ℝ) := by linarith
  set α : ℝ := (p : ℝ) / (q : ℝ)
  set J_rat : ℚ := (2 * p : ℚ) * (2 : ℚ) ^ (2 * p + 1)
  set b_target : ℚ := min (1 / 4) (min (1 / (5 * J_rat)) (ε / (16 * J_rat)))
  have hJ_pos : 0 < J_rat := mul_pos (by positivity) (by positivity)
  obtain ⟨f_bar, hfbar_mem, hf_err⟩ := stage3_disc_one hd hT hL hq hpq hε hf hf_cont hf_rad hf_bdd hf_supp
  obtain ⟨g_bar, hgbar_mem, hg_err⟩ := stage3_disc_one hd hT hL hq hpq hε hg hg_cont hg_rad hg_bdd hg_supp
  refine ⟨f_bar, g_bar, hfbar_mem, hgbar_mem, ?_⟩
  have hconv_err : (∫ x, |(convDensityD f_bar.toDensity g_bar.toDensity).pdf x - (convDensityD f g).pdf x| ^ α) ^ (1 / α) ≤
      2 * (b_target : ℝ) := by
    let M : ℝ := max (L : ℝ) (max (f_bar.wMax : ℝ) (g_bar.wMax : ℝ))
    have h1 := Lalpha_conv_sub_le hα_gt1
      (f_bar.hasFiniteRenyiEntropy hα_pos) (g_bar.hasFiniteRenyiEntropy hα_pos) hf hg
      f_bar.pdf_measurable g_bar.pdf_measurable hf_cont.measurable hg_cont.measurable
      (M := M)
      (fun x => (f_bar.pdf_le_wMax x).trans ((le_max_left _ _).trans (le_max_right _ _)))
      (fun x => (g_bar.pdf_le_wMax x).trans ((le_max_right _ _).trans (le_max_right _ _)))
      (fun x => (hf_bdd x).trans (le_max_left _ _))
      (fun x => (hg_bdd x).trans (le_max_left _ _))
    change (∫ x, |(convDensityD f_bar.toDensity g_bar.toDensity).pdf x - (convDensityD f g).pdf x| ^ α) ^ (1 / α) ≤
      (∫ x, |f_bar.pdf x - f.pdf x| ^ α) ^ (1 / α) + (∫ x, |g_bar.pdf x - g.pdf x| ^ α) ^ (1 / α) at h1
    have hf_err' : (∫ x, |f_bar.pdf x - f.pdf x| ^ α) ^ (1 / α) ≤ (b_target : ℝ) := hf_err
    have hg_err' : (∫ x, |g_bar.pdf x - g.pdf x| ^ α) ^ (1 / α) ≤ (b_target : ℝ) := hg_err
    linarith
  set k' : ℝ := 2 * α / ((d : ℝ) * (α - 1))
  have hk'_pos : 0 < k' := div_pos (by linarith) (mul_pos (Nat.cast_pos.mpr hd) (by linarith))
  have hk'_le : k' ≤ 2 * (p : ℝ) := by
    dsimp only [k', α]
    have hpmq : (1 : ℝ) ≤ (p : ℝ) - (q : ℝ) := by
      have : (q : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hpq
      linarith
    have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have heq : 2 * ((p : ℝ) / (q : ℝ)) / ((d : ℝ) * ((p : ℝ) / (q : ℝ) - 1)) =
        2 * (p : ℝ) / ((d : ℝ) * ((p : ℝ) - (q : ℝ))) := by field_simp [hq0.ne']
    rw [heq]
    exact div_le_self (by positivity) (by nlinarith)
  have hJ_ge : k' * ((1 / 2 : ℝ) ^ (-(k' + 1))) ≤ (J_rat : ℝ) := by
    have hpow_eq : (1 / 2 : ℝ) ^ (-(k' + 1)) = (2 : ℝ) ^ (k' + 1) := by
      rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]; norm_num
    rw [hpow_eq]
    have h2pow : (2 : ℝ) ^ (k' + 1) ≤ (2 : ℝ) ^ (2 * p + 1) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast; linarith
    dsimp only [J_rat]; push_cast
    exact mul_le_mul hk'_le h2pow (by positivity) (by positivity)
  have hN_from_Lα : ∀ (u : Density d), HasFiniteRenyiEntropy α u →
      renyiPower α u = ((∫ x, |u.pdf x| ^ α) ^ (1 / α)) ^ (-k') := fun u hu => by
    rw [renyiPower_eq_rpow hd hα_gt1 hu]
    have heq : (∫ x, |u.pdf x| ^ α) = renyiNormPow α u := by
      unfold renyiNormPow
      exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [abs_of_nonneg (u.nonneg x)])
    rw [heq, ← Real.rpow_mul (renyiNormPow_pos hα_pos hu).le]
    congr 1; dsimp only [k']; field_simp [hα_pos.ne']
  have hLα_ge1 : ∀ (u : Density d), HasFiniteRenyiEntropy α u → renyiPower α u ≤ 1 →
      1 ≤ (∫ x, |u.pdf x| ^ α) ^ (1 / α) := fun u hu hle1 => by
    rw [hN_from_Lα u hu] at hle1
    by_contra hlt; push Not at hlt
    have hpos : 0 < (∫ x, |u.pdf x| ^ α) ^ (1 / α) := by
      have heq : (∫ x, |u.pdf x| ^ α) = renyiNormPow α u := by
        unfold renyiNormPow
        exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [abs_of_nonneg (u.nonneg x)])
      rw [heq]; exact Real.rpow_pos_of_pos (renyiNormPow_pos hα_pos hu) _
    have hgt1 : 1 < ((∫ x, |u.pdf x| ^ α) ^ (1 / α)) ^ (-k') := by
      rw [Real.rpow_neg hpos.le, one_lt_inv₀ (Real.rpow_pos_of_pos hpos k')]
      exact Real.rpow_lt_one hpos.le hlt hk'_pos
    linarith
  have hbt_le14 : (b_target : ℝ) ≤ 1 / 4 := by
    have h1 : b_target ≤ 1 / 4 := min_le_left _ _
    have h2 : (b_target : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by exact_mod_cast h1
    simpa using h2
  have hNf_le1 : renyiPower α f ≤ 1 := by linarith [renyiPower_pos α g]
  have hNg_le1 : renyiPower α g ≤ 1 := by linarith [renyiPower_pos α f]
  have hNH_le1 : renyiPower α (convDensityD f g) ≤ 1 := by
    have h1 := optLinearConst_le_one hd hα_gt1
    rw [← hrat] at h1
    unfold repiRatio at h1
    rw [powerMean_one (renyiPower_pos α f).le (renyiPower_pos α g).le, hnorm, div_one] at h1
    exact h1
  have hN_err : ∀ (u v : Density d) (hu : HasFiniteRenyiEntropy α u) (hv : HasFiniteRenyiEntropy α v)
      (δ : ℝ), renyiPower α v ≤ 1 → δ ≤ 1 / 2 → (∫ x, |u.pdf x - v.pdf x| ^ α) ^ (1 / α) ≤ δ →
      |renyiPower α u - renyiPower α v| ≤ (J_rat : ℝ) * δ := fun u v hu hv δ hv1 hδ hdiff => by
    rw [hN_from_Lα u hu, hN_from_Lα v hv]
    have hv_ge1 := hLα_ge1 v hv hv1
    have htri := (Lalpha_tri_density hα_gt1 hu hv).trans hdiff
    have hu_ge_half : 1 / 2 ≤ (∫ x, |u.pdf x| ^ α) ^ (1 / α) := by linarith [(abs_le.mp htri).1]
    have hlip := abs_rpow_neg_sub_le hk'_pos (by norm_num : (0 : ℝ) < 1 / 2) hu_ge_half
      (by linarith : (1 / 2 : ℝ) ≤ (∫ x, |v.pdf x| ^ α) ^ (1 / α))
    calc _ ≤ k' * ((1 / 2 : ℝ) ^ (-(k' + 1))) * |(∫ x, |u.pdf x| ^ α) ^ (1 / α) - (∫ x, |v.pdf x| ^ α) ^ (1 / α)| := hlip
      _ ≤ (J_rat : ℝ) * δ := mul_le_mul hJ_ge htri (abs_nonneg _) (Rat.cast_nonneg.mpr hJ_pos.le)
  have hH1_fin : HasFiniteRenyiEntropy α (convDensityD f_bar.toDensity g_bar.toDensity) :=
    (hasFiniteRenyiEntropy_conv hα_gt1 (f_bar.hasFiniteRenyiEntropy hα_pos) (g_bar.hasFiniteRenyiEntropy hα_pos)).1
  have hH2_fin : HasFiniteRenyiEntropy α (convDensityD f g) := (hasFiniteRenyiEntropy_conv hα_gt1 hf hg).1
  have hNf_err := hN_err f_bar.toDensity f (f_bar.hasFiniteRenyiEntropy hα_pos) hf (b_target : ℝ) hNf_le1 (by linarith) hf_err
  have hNg_err := hN_err g_bar.toDensity g (g_bar.hasFiniteRenyiEntropy hα_pos) hg (b_target : ℝ) hNg_le1 (by linarith) hg_err
  have hNH_err := hN_err (convDensityD f_bar.toDensity g_bar.toDensity) (convDensityD f g) hH1_fin hH2_fin
    (2 * (b_target : ℝ)) hNH_le1 (by linarith) hconv_err
  have hJb_le : (J_rat : ℝ) * (b_target : ℝ) ≤ 1 / 5 := by
    have h1 : b_target ≤ 1 / (5 * J_rat) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : (b_target : ℝ) ≤ 1 / (5 * (J_rat : ℝ)) := by
      have hcast : ((1 / (5 * J_rat) : ℚ) : ℝ) = 1 / (5 * (J_rat : ℝ)) := by push_cast; rfl
      rw [← hcast]; exact_mod_cast h1
    have h3 := (le_div_iff₀ (by positivity : (0 : ℝ) < 5 * (J_rat : ℝ))).mp h2
    linarith
  have h8Jb_le : 8 * (J_rat : ℝ) * (b_target : ℝ) ≤ (ε : ℝ) / 2 := by
    have h1 : b_target ≤ ε / (16 * J_rat) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : (b_target : ℝ) ≤ (ε : ℝ) / (16 * (J_rat : ℝ)) := by
      have hcast : ((ε / (16 * J_rat) : ℚ) : ℝ) = (ε : ℝ) / (16 * (J_rat : ℝ)) := by push_cast; rfl
      rw [← hcast]; exact_mod_cast h1
    have h3 := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (J_rat : ℝ))).mp h2
    linarith
  have hsum_ge : 1 / 2 < renyiPower α f_bar.toDensity + renyiPower α g_bar.toDensity := by
    have h1 := (abs_le.mp hNf_err).1
    have h2 := (abs_le.mp hNg_err).1
    linarith
  have hcd_eq : optLinearConst d α = renyiPower α (convDensityD f g) := by
    rw [← hrat]; unfold repiRatio
    rw [powerMean_one (renyiPower_pos α f).le (renyiPower_pos α g).le, hnorm, div_one]
  have hcd_nn : 0 ≤ optLinearConst d α := hcd_eq ▸ (renyiPower_pos α _).le
  have hcd_le1 : optLinearConst d α ≤ 1 := optLinearConst_le_one hd hα_gt1
  unfold repiRatio
  rw [powerMean_one (renyiPower_pos α _).le (renyiPower_pos α _).le]
  set Sbar := renyiPower α f_bar.toDensity + renyiPower α g_bar.toDensity
  have hdiff_rat : renyiPower α (convDensityD f_bar.toDensity g_bar.toDensity) / Sbar - optLinearConst d α =
      ((renyiPower α (convDensityD f_bar.toDensity g_bar.toDensity) - renyiPower α (convDensityD f g)) +
        optLinearConst d α * (1 - Sbar)) / Sbar := by
    rw [← hcd_eq]; field_simp [(by linarith : Sbar ≠ 0)]; ring
  rw [hdiff_rat, abs_div, abs_of_pos (by linarith : 0 < Sbar)]
  have hSbar_err : |1 - Sbar| ≤ 2 * (J_rat : ℝ) * (b_target : ℝ) := by
    have hrew : 1 - Sbar = (renyiPower α f - renyiPower α f_bar.toDensity) + (renyiPower α g - renyiPower α g_bar.toDensity) := by
      dsimp only [Sbar]; linarith
    rw [hrew]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm (renyiPower α f), abs_sub_comm (renyiPower α g)]
    linarith
  have hnum_le : |(renyiPower α (convDensityD f_bar.toDensity g_bar.toDensity) - renyiPower α (convDensityD f g)) +
      optLinearConst d α * (1 - Sbar)| ≤ 4 * (J_rat : ℝ) * (b_target : ℝ) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hcd_nn]
    have h2 : optLinearConst d α * |1 - Sbar| ≤ 1 * (2 * (J_rat : ℝ) * (b_target : ℝ)) :=
      mul_le_mul hcd_le1 hSbar_err (abs_nonneg _) zero_le_one
    linarith
  calc _ ≤ (4 * (J_rat : ℝ) * (b_target : ℝ)) / (1 / 2) :=
        div_le_div₀ (by positivity) hnum_le (by norm_num) hsum_ge.le
    _ = 8 * (J_rat : ℝ) * (b_target : ℝ) := by ring
    _ ≤ (ε : ℝ) / 2 := h8Jb_le

end InfoTheory.PaperProofs.RenyiEpiDimensionSharp

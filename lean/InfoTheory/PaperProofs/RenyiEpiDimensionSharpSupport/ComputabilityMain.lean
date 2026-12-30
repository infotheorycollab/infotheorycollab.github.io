import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.ComputabilityGrid
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.EulerLagrange
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.LinearAndPowerGaps

/-!
# Theorem 3 (`thm:computable`): Effective Computability of `c_d(α)`

Provides a genuinely computable (non-`noncomputable`) Lean 4 algorithm
`computeOptLinearConst d hd p q hq hpq ε hε : ℚ` following the three effective stages of
Theorem 3 in the paper, together with the certified theorem
`thm_computable : |(computeOptLinearConst d hd p q hq hpq ε hε : ℝ) - optLinearConst d (p / q)| ≤ ε`.
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace InfoTheory.PaperProofs.RenyiEpiDimensionSharp

open InfoTheory InfoTheory.Problems.RenyiEntropyPowerSharp

/-! ## Finite-Grid Minimization -/

/-- Minimum of `evalR1Step f g p q η` over all pairs `(f, g) ∈ gs × gs` (for nonempty `gs`). -/
def minEvalGrid {d : ℕ} (gs : List (CubeStep d)) (p q : ℕ) (η : ℚ) : ℚ :=
  match gs with
  | [] => 1
  | g0 :: _ =>
    let init := evalR1Step g0 g0 p q η
    gs.foldl (fun acc f => gs.foldl (fun acc' g => min acc' (evalR1Step f g p q η)) acc) init

lemma minEvalGrid_le {d : ℕ} {gs : List (CubeStep d)} (p q : ℕ) (η : ℚ)
    {f g : CubeStep d} (hf : f ∈ gs) (hg : g ∈ gs) :
    minEvalGrid gs p q η ≤ evalR1Step f g p q η := by
  have hfold_le : ∀ {α : Type} (xs : List α) (F : α → ℚ) (init : ℚ),
      (xs.foldl (fun acc x => min acc (F x)) init ≤ init) ∧
      (∀ x ∈ xs, xs.foldl (fun acc x => min acc (F x)) init ≤ F x) := by
    intro α xs F
    induction xs with
    | nil => intro init; exact ⟨le_refl _, fun _ h => absurd h (List.not_mem_nil)⟩
    | cons a tl ih =>
      intro init
      have ⟨h1, h2⟩ := ih (min init (F a))
      refine ⟨h1.trans (min_le_left _ _), fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | htl
      · exact h1.trans (min_le_right _ _)
      · exact h2 x htl
  cases gs with
  | nil => exact absurd hf List.not_mem_nil
  | cons g0 tl =>
    unfold minEvalGrid
    dsimp only []
    set L := g0 :: tl
    have hstep_le : ∀ (f' : CubeStep d) (acc : ℚ),
        L.foldl (fun acc' g' => min acc' (evalR1Step f' g' p q η)) acc ≤ acc := fun f' acc =>
      (hfold_le L (fun g' => evalR1Step f' g' p q η) acc).1
    have houter_le : ∀ (xs : List (CubeStep d)) (init : ℚ),
        (xs.foldl (fun acc f' => L.foldl (fun acc' g' => min acc' (evalR1Step f' g' p q η)) acc) init ≤ init) ∧
        (∀ f' ∈ xs, ∀ g' ∈ L,
          xs.foldl (fun acc f' => L.foldl (fun acc' g' => min acc' (evalR1Step f' g' p q η)) acc) init ≤
            evalR1Step f' g' p q η) := by
      intro xs
      induction xs with
      | nil => intro init; exact ⟨le_refl _, fun _ h => absurd h List.not_mem_nil⟩
      | cons a tl' ih =>
        intro init
        set mid := L.foldl (fun acc' g' => min acc' (evalR1Step a g' p q η)) init
        have ⟨h1, h2⟩ := ih mid
        refine ⟨h1.trans (hstep_le a init), fun f' hf' g' hg' => ?_⟩
        rcases List.mem_cons.mp hf' with rfl | htl'
        · exact h1.trans ((hfold_le L (fun g' => evalR1Step f' g' p q η) init).2 g' hg')
        · exact h2 f' htl' g' hg'
    exact (houter_le L (evalR1Step g0 g0 p q η)).2 f hf g hg

lemma minEvalGrid_mem {d : ℕ} {gs : List (CubeStep d)} (hne : gs ≠ []) (p q : ℕ) (η : ℚ) :
    ∃ f g : CubeStep d, f ∈ gs ∧ g ∈ gs ∧ minEvalGrid gs p q η = evalR1Step f g p q η := by
  have hinner_mem : ∀ (xs : List (CubeStep d)) (f : CubeStep d) (init : ℚ),
      (xs.foldl (fun acc' g' => min acc' (evalR1Step f g' p q η)) init = init) ∨
      (∃ g' ∈ xs, xs.foldl (fun acc' g' => min acc' (evalR1Step f g' p q η)) init = evalR1Step f g' p q η) := by
    intro xs f
    induction xs with
    | nil => intro init; exact Or.inl rfl
    | cons a tl ih =>
      intro init
      rcases ih (min init (evalR1Step f a p q η)) with heq | ⟨g', hg', heq⟩
      · rcases min_choice init (evalR1Step f a p q η) with hm | hm
        · exact Or.inl (heq.trans hm)
        · exact Or.inr ⟨a, List.mem_cons_self .., heq.trans hm⟩
      · exact Or.inr ⟨g', List.mem_cons_of_mem a hg', heq⟩
  cases gs with
  | nil => exact absurd rfl hne
  | cons g0 tl =>
    unfold minEvalGrid; dsimp only []
    set L := g0 :: tl
    have houter_mem : ∀ (xs : List (CubeStep d)) (init : ℚ),
        (xs.foldl (fun acc f' => L.foldl (fun acc' g' => min acc' (evalR1Step f' g' p q η)) acc) init = init) ∨
        (∃ f' ∈ xs, ∃ g' ∈ L,
          xs.foldl (fun acc f' => L.foldl (fun acc' g' => min acc' (evalR1Step f' g' p q η)) acc) init =
            evalR1Step f' g' p q η) := by
      intro xs
      induction xs with
      | nil => intro init; exact Or.inl rfl
      | cons a tl' ih =>
        intro init
        set mid := L.foldl (fun acc' g' => min acc' (evalR1Step a g' p q η)) init
        rcases ih mid with heq | ⟨f', hf', g', hg', heq⟩
        · rcases hinner_mem L a init with hm | ⟨g', hg', hm⟩
          · exact Or.inl (heq.trans hm)
          · exact Or.inr ⟨a, List.mem_cons_self .., g', hg', heq.trans hm⟩
        · exact Or.inr ⟨f', List.mem_cons_of_mem a hf', g', hg', heq⟩
    rcases houter_mem L (evalR1Step g0 g0 p q η) with heq | ⟨f', hf', g', hg', heq⟩
    · exact ⟨g0, g0, List.mem_cons_self .., List.mem_cons_self .., heq⟩
    · exact ⟨f', g', hf', hg', heq⟩

/-! ## Stage 1: Certified Rational Upper Bound `r ∈ (c_d(α), 1)` -/

/-- Stage 1 probe at search index `k`: grid on `[-(k+1), k+1]^d` with `j = stage3GridJ` and
tolerance `η = 1 / (4 * (k + 1))`. -/
def stage1Probe (d p q k : ℕ) : ℚ :=
  let T : ℚ := ((k + 1 : ℕ) : ℚ)
  let hT : 0 < T := Nat.cast_pos.mpr (Nat.succ_pos k)
  let εk : ℚ := 1 / ((k + 1 : ℕ) : ℚ)
  let j : ℕ := stage3GridJ d T T p q εk
  let gs := gridList d T hT j (stage3GridJ_pos d T T p q εk)
  let η : ℚ := 1 / (4 * ((k + 1 : ℕ) : ℚ))
  minEvalGrid gs p q η + η

lemma stage1_terminates {d : ℕ} (hd : 1 ≤ d) {p q : ℕ} (hq : 1 ≤ q) (hpq : q < p) :
    ∃ k : ℕ, stage1Probe d p q k < 1 := by
  have hα_gt1 : (1 : ℝ) < (p : ℝ) / (q : ℝ) := (one_lt_div (Nat.cast_pos.mpr hq)).mpr (by exact_mod_cast hpq)
  set α : ℝ := (p : ℝ) / (q : ℝ)
  obtain ⟨⟨_, hc_lt_one⟩, ⟨f0, g0, hf0_fin, hg0_fin, hf0_cont, hg0_cont, hf0_cs, hg0_cs,
    ⟨Bf, hBf⟩, ⟨Bg, hBg⟩, hf0_rad, hg0_rad, hrat0⟩, _⟩ := thm_linear_gap hd hα_gt1
  set S := renyiPower α f0 + renyiPower α g0
  have hS_pos : 0 < S := add_pos (renyiPower_pos α f0) (renyiPower_pos α g0)
  set σ : ℝ := (Real.sqrt S)⁻¹
  have hσ_pos : 0 < σ := inv_pos.mpr (Real.sqrt_pos.mpr hS_pos)
  let f := dilateDensity σ hσ_pos f0
  let g := dilateDensity σ hσ_pos g0
  have hf_fin : HasFiniteRenyiEntropy α f := hasFiniteRenyiEntropy_dilate σ hσ_pos hf0_fin
  have hg_fin : HasFiniteRenyiEntropy α g := hasFiniteRenyiEntropy_dilate σ hσ_pos hg0_fin
  have hnorm : renyiPower α f + renyiPower α g = 1 := by
    rw [renyiPower_dilate hd hα_gt1 σ hσ_pos hf0_fin, renyiPower_dilate hd hα_gt1 σ hσ_pos hg0_fin, ← mul_add]
    have hsq : σ ^ 2 = S⁻¹ := by dsimp only [σ]; rw [inv_pow, Real.sq_sqrt hS_pos.le]
    rw [hsq, inv_mul_cancel₀ hS_pos.ne']
  have hrat : repiRatio α 1 f g = optLinearConst d α := by
    rw [repiRatio_dilate hd hα_gt1 one_ne_zero σ hσ_pos hf0_fin hg0_fin, hrat0]
  have hcont_dil : ∀ (u : Density d), Continuous u.pdf → Continuous (dilateDensity σ hσ_pos u).pdf := fun u hu => by
    dsimp only [dilateDensity]
    exact continuous_const.mul (hu.comp (by fun_prop))
  have hrad_dil : ∀ (u : Density d), IsRadialNoninc u.pdf → IsRadialNoninc (dilateDensity σ hσ_pos u).pdf := fun u hu x y hxy => by
    dsimp only [dilateDensity]
    refine mul_le_mul_of_nonneg_left (hu _ _ ?_) (by positivity)
    have hnd : ∀ z : Fin d → ℝ, euclidNorm (fun i => z i / σ) = σ⁻¹ * euclidNorm z := fun z => by
      unfold euclidNorm euclidNormSq
      have hsq : (∑ i : Fin d, (z i / σ) ^ 2) = (σ⁻¹) ^ 2 * ∑ i : Fin d, (z i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hσ_pos.le)]
    rw [hnd, hnd]; exact mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hσ_pos.le)
  obtain ⟨Rf, hRf⟩ := hf0_cs.isCompact.isBounded.subset_closedBall (0 : Fin d → ℝ)
  obtain ⟨Rg, hRg⟩ := hg0_cs.isCompact.isBounded.subset_closedBall (0 : Fin d → ℝ)
  set T0 : ℝ := σ * (max (max Rf Rg) 0 + 1) * (d : ℝ) + 1
  set L0 : ℝ := (σ ^ d)⁻¹ * max (max Bf Bg) 0 + 1
  set gap : ℝ := 1 - optLinearConst d α
  have hgap_pos : 0 < gap := sub_pos.mpr hc_lt_one
  set k : ℕ := max (Nat.ceil (max T0 L0)) (Nat.ceil (2 / gap))
  refine ⟨k, ?_⟩
  have hk_ge_T0 : T0 ≤ ((k + 1 : ℕ) : ℝ) := by
    have h1 : T0 ≤ max T0 L0 := le_max_left _ _
    have h2 : max T0 L0 ≤ (Nat.ceil (max T0 L0) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (max T0 L0) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (le_max_left _ _).trans (Nat.le_succ k)
    linarith
  have hk_ge_L0 : L0 ≤ ((k + 1 : ℕ) : ℝ) := by
    have h1 : L0 ≤ max T0 L0 := le_max_right _ _
    have h2 : max T0 L0 ≤ (Nat.ceil (max T0 L0) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (max T0 L0) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (le_max_left _ _).trans (Nat.le_succ k)
    linarith
  have hk_gap : 1 / ((k + 1 : ℕ) : ℝ) < gap := by
    have h1 : 2 / gap ≤ (Nat.ceil (2 / gap) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 / gap) : ℝ) < ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast lt_of_le_of_lt (le_max_right _ _) (Nat.lt_succ_self k)
    have h3 : 2 / gap < ((k + 1 : ℕ) : ℝ) := lt_of_le_of_lt h1 h2
    rw [div_lt_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos k))]
    have h4 := (div_lt_iff₀ hgap_pos).mp h3
    linarith
  set Tk : ℚ := ((k + 1 : ℕ) : ℚ)
  have hTk_R : (Tk : ℝ) = ((k + 1 : ℕ) : ℝ) := by dsimp only [Tk]; push_cast; rfl
  have hf_bdd : ∀ x, f.pdf x ≤ (Tk : ℝ) := fun x => by
    rw [hTk_R]; dsimp only [f, dilateDensity]
    have h1 : f0.pdf (fun i => x i / σ) ≤ max (max Bf Bg) 0 :=
      (hBf _).trans ((le_max_left Bf Bg).trans (le_max_left _ _))
    have h2 : (σ ^ d)⁻¹ * f0.pdf (fun i => x i / σ) ≤ L0 := by
      have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (pow_nonneg hσ_pos.le d))
      dsimp only [L0]; linarith
    have hpow : σ ^ (-(d : ℤ)) = (σ ^ d)⁻¹ := by rw [zpow_neg, zpow_natCast]
    rw [hpow]
    exact h2.trans hk_ge_L0
  have hg_bdd : ∀ x, g.pdf x ≤ (Tk : ℝ) := fun x => by
    rw [hTk_R]; dsimp only [g, dilateDensity]
    have h1 : g0.pdf (fun i => x i / σ) ≤ max (max Bf Bg) 0 :=
      (hBg _).trans ((le_max_right Bf Bg).trans (le_max_left _ _))
    have h2 : (σ ^ d)⁻¹ * g0.pdf (fun i => x i / σ) ≤ L0 := by
      have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (pow_nonneg hσ_pos.le d))
      dsimp only [L0]; linarith
    have hpow : σ ^ (-(d : ℤ)) = (σ ^ d)⁻¹ := by rw [zpow_neg, zpow_natCast]
    rw [hpow]
    exact h2.trans hk_ge_L0
  have hsupp_dil : ∀ (u : Density d) (Ru : ℝ), tsupport u.pdf ⊆ Metric.closedBall (0 : Fin d → ℝ) Ru →
      Ru ≤ max (max Rf Rg) 0 →
      ∀ x, (Tk : ℝ) ≤ euclidNorm x → (dilateDensity σ hσ_pos u).pdf x = 0 := fun u Ru hRu hRu_le x hx => by
    dsimp only [dilateDensity]
    suffices h0 : u.pdf (fun i => x i / σ) = 0 by rw [h0, mul_zero]
    by_contra hne
    have hmem : (fun i => x i / σ) ∈ Metric.closedBall (0 : Fin d → ℝ) Ru :=
      hRu (subset_tsupport _ (Function.mem_support.mpr hne))
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hnorm_le : euclidNorm (fun i => x i / σ) ≤ (d : ℝ) * ‖fun i => x i / σ‖ := by
      unfold euclidNorm euclidNormSq
      have hsq : ∑ i : Fin d, (x i / σ) ^ 2 ≤ (d : ℝ) * ‖fun i => x i / σ‖ ^ 2 := by
        calc ∑ i : Fin d, (x i / σ) ^ 2 ≤ ∑ _i : Fin d, ‖fun i => x i / σ‖ ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hi : |x i / σ| ≤ ‖fun j => x j / σ‖ := by
                have := norm_le_pi_norm (fun j => x j / σ) i
                rwa [Real.norm_eq_abs] at this
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hi 2
          _ = (d : ℝ) * ‖fun i => x i / σ‖ ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc Real.sqrt (∑ i : Fin d, (x i / σ) ^ 2) ≤ Real.sqrt ((d : ℝ) * ‖fun i => x i / σ‖ ^ 2) :=
            Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (d : ℝ) * ‖fun i => x i / σ‖ := by
            rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (norm_nonneg _)]
        _ ≤ (d : ℝ) * ‖fun i => x i / σ‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            have := Real.sqrt_le_sqrt (show (d : ℝ) ≤ (d : ℝ) ^ 2 by nlinarith)
            rwa [Real.sqrt_sq (Nat.cast_nonneg d)] at this
    have hnd : euclidNorm (fun i => x i / σ) = σ⁻¹ * euclidNorm x := by
      unfold euclidNorm euclidNormSq
      have hsq : (∑ i : Fin d, (x i / σ) ^ 2) = (σ⁻¹) ^ 2 * ∑ i : Fin d, (x i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hσ_pos.le)]
    rw [hnd] at hnorm_le
    have hx_le : euclidNorm x ≤ σ * ((d : ℝ) * Ru) := by
      have h1 := mul_le_mul_of_nonneg_left (hnorm_le.trans (mul_le_mul_of_nonneg_left hmem (Nat.cast_nonneg d))) hσ_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hσ_pos.ne', one_mul] at h1
    have hT0_gt : σ * ((d : ℝ) * Ru) < T0 := by
      dsimp only [T0]
      have h1 : Ru ≤ max (max Rf Rg) 0 + 1 := by linarith
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)) hσ_pos.le
      linarith
    have hx_ge : T0 ≤ euclidNorm x := hk_ge_T0.trans (hTk_R ▸ hx)
    linarith
  have hf_supp : ∀ x, (Tk : ℝ) ≤ euclidNorm x → f.pdf x = 0 :=
    hsupp_dil f0 Rf hRf ((le_max_left Rf Rg).trans (le_max_left _ _))
  have hg_supp : ∀ x, (Tk : ℝ) ≤ euclidNorm x → g.pdf x = 0 :=
    hsupp_dil g0 Rg hRg ((le_max_right Rf Rg).trans (le_max_left _ _))
  have hTk : 0 < Tk := Nat.cast_pos.mpr (Nat.succ_pos k)
  set εk : ℚ := 1 / ((k + 1 : ℕ) : ℚ)
  have hεk : 0 < εk := div_pos one_pos (Nat.cast_pos.mpr (Nat.succ_pos k))
  set jk : ℕ := stage3GridJ d Tk Tk p q εk
  have hjk : 1 ≤ jk := stage3GridJ_pos d Tk Tk p q εk
  obtain ⟨f_bar, g_bar, hfbar_mem, hgbar_mem, hbar_err⟩ :=
    stage3_grid_repi_approx hd hTk hTk hq hpq hεk hf_fin hg_fin
      (hcont_dil f0 hf0_cont) (hcont_dil g0 hg0_cont) (hrad_dil f0 hf0_rad) (hrad_dil g0 hg0_rad)
      hnorm hrat hf_bdd hg_bdd hf_supp hg_supp
  set ηk : ℚ := 1 / (4 * ((k + 1 : ℕ) : ℚ))
  have hηk : 0 < ηk := div_pos one_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.succ_pos k)))
  have hmin_le : minEvalGrid (gridList d Tk hTk jk hjk) p q ηk ≤ evalR1Step f_bar g_bar p q ηk :=
    minEvalGrid_le p q ηk hfbar_mem hgbar_mem
  have ⟨hRf', hNf'⟩ := gridList_RN hTk hjk hfbar_mem
  have ⟨hRg', hNg'⟩ := gridList_RN hTk hjk hgbar_mem
  have heval_err := evalR1Step_spec hd f_bar g_bar (hRf'.trans hRg'.symm) (hNf'.trans hNg'.symm) hq hpq hηk
  have hprobe_R : ((stage1Probe d p q k : ℚ) : ℝ) < 1 := by
    have hprobe_eq : stage1Probe d p q k = minEvalGrid (gridList d Tk hTk jk hjk) p q ηk + ηk := rfl
    rw [hprobe_eq, Rat.cast_add]
    have hmin_le_R : ((minEvalGrid (gridList d Tk hTk jk hjk) p q ηk : ℚ) : ℝ) ≤
        ((evalR1Step f_bar g_bar p q ηk : ℚ) : ℝ) := by exact_mod_cast hmin_le
    have h1 := (abs_le.mp heval_err).2
    have h2 := (abs_le.mp hbar_err).2
    have hη_eq : (ηk : ℝ) = (1 / 4 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)) := by
      dsimp only [ηk]; push_cast; field_simp
    have hε_eq : (εk : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by dsimp only [εk]; push_cast; rfl
    linarith
  exact_mod_cast hprobe_R

/-- Stage 1 computable rational upper bound `r ∈ (c_d(α), 1)` (using `Nat.find` on `stage1Probe < 1`). -/
def stage1UpperBound (d : ℕ) (hd : 1 ≤ d) (p q : ℕ) (hq : 1 ≤ q) (hpq : q < p) : ℚ :=
  let k := Nat.find (stage1_terminates hd hq hpq)
  (stage1Probe d p q k + 1) / 2

lemma stage1UpperBound_spec {d : ℕ} (hd : 1 ≤ d) {p q : ℕ} (hq : 1 ≤ q) (hpq : q < p) :
    optLinearConst d ((p : ℝ) / (q : ℝ)) < (stage1UpperBound d hd p q hq hpq : ℝ) ∧
    (stage1UpperBound d hd p q hq hpq : ℝ) < 1 := by
  have hα_gt1 : (1 : ℝ) < (p : ℝ) / (q : ℝ) := (one_lt_div (Nat.cast_pos.mpr hq)).mpr (by exact_mod_cast hpq)
  have hα_pos : (0 : ℝ) < (p : ℝ) / (q : ℝ) := by linarith
  set k := Nat.find (stage1_terminates hd hq hpq)
  have hk_lt1 : stage1Probe d p q k < 1 := Nat.find_spec (stage1_terminates hd hq hpq)
  set Tk : ℚ := ((k + 1 : ℕ) : ℚ)
  have hTk : 0 < Tk := Nat.cast_pos.mpr (Nat.succ_pos k)
  set εk : ℚ := 1 / ((k + 1 : ℕ) : ℚ)
  set jk : ℕ := stage3GridJ d Tk Tk p q εk
  have hjk : 1 ≤ jk := stage3GridJ_pos d Tk Tk p q εk
  set ηk : ℚ := 1 / (4 * ((k + 1 : ℕ) : ℚ))
  have hηk : 0 < ηk := div_pos one_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.succ_pos k)))
  obtain ⟨f, g, hf_mem, hg_mem, hmin_eq⟩ := minEvalGrid_mem (gridList_ne_nil d hTk hjk) p q ηk
  have ⟨hRf, hNf⟩ := gridList_RN hTk hjk hf_mem
  have ⟨hRg, hNg⟩ := gridList_RN hTk hjk hg_mem
  have heval_err := evalR1Step_spec hd f g (hRf.trans hRg.symm) (hNf.trans hNg.symm) hq hpq hηk
  have hcd_le : optLinearConst d ((p : ℝ) / (q : ℝ)) ≤ repiRatio ((p : ℝ) / (q : ℝ)) 1 f.toDensity g.toDensity := by
    refine csInf_le ⟨1 / 2, ?_⟩ ⟨f.toDensity, g.toDensity, f.hasFiniteRenyiEntropy hα_pos, g.hasFiniteRenyiEntropy hα_pos, rfl⟩
    rintro y ⟨f', g', hf', hg', rfl⟩
    exact repiRatio_one_ge_half hd hα_gt1 hf' hg'
  have hprobe_ge : optLinearConst d ((p : ℝ) / (q : ℝ)) ≤ (stage1Probe d p q k : ℝ) := by
    have hprobe_eq : stage1Probe d p q k = minEvalGrid (gridList d Tk hTk jk hjk) p q ηk + ηk := rfl
    rw [hprobe_eq, hmin_eq, Rat.cast_add]
    have h1 := (abs_le.mp heval_err).1
    linarith
  have hprobe_lt1 : (stage1Probe d p q k : ℝ) < 1 := by exact_mod_cast hk_lt1
  unfold stage1UpperBound; dsimp only []; push_cast
  constructor <;> linarith

/-! ## Main Computable Algorithm & Theorem 3 (`thm:computable`) -/

/-- **Main computable algorithm (Theorem 3, `thm:computable`):**
Given `d ≥ 1`, rational `α = p / q > 1`, and rational `ε > 0`, computes a rational approximation
`c_hat` satisfying `|c_hat - c_d(α)| ≤ ε`. -/
def computeOptLinearConst (d : ℕ) (hd : 1 ≤ d) (p q : ℕ) (hq : 1 ≤ q) (hpq : q < p)
    (ε : ℚ) (_hε : 0 < ε) : ℚ :=
  let r : ℚ := stage1UpperBound d hd p q hq hpq
  let δ : ℚ := 1 - r
  let D_rat : ℚ := (1 / δ) ^ d
  let V_rat : ℚ := (D_rat ^ p / δ) ^ q
  let T : ℚ := (d : ℚ) * (V_rat + 1)
  let L : ℚ := (D_rat ^ (2 * p) / δ) ^ q + 1
  let j : ℕ := stage3GridJ d T L p q ε
  have hT_pos : 0 < T := by
    have hr_lt1 : r < 1 := by exact_mod_cast (stage1UpperBound_spec hd hq hpq).2
    have hδ_pos : 0 < δ := sub_pos.mpr hr_lt1
    have hD_pos : 0 < D_rat := pow_pos (div_pos one_pos hδ_pos) d
    have hV_pos : 0 < V_rat := pow_pos (div_pos (pow_pos hD_pos p) hδ_pos) q
    exact mul_pos (Nat.cast_pos.mpr hd) (by linarith)
  let gs := gridList d T hT_pos j (stage3GridJ_pos d T L p q ε)
  minEvalGrid gs p q (ε / 2)

/-- **Theorem 3 (`thm:computable`):**
For every integer `d ≥ 1` and every rational order `α = p / q > 1`, the terminating computable
algorithm `computeOptLinearConst` takes any rational precision `ε > 0` and outputs a rational `c_hat`
satisfying `|c_hat - c_d(α)| ≤ ε`. -/
theorem thm_computable {d : ℕ} (hd : 1 ≤ d) {p q : ℕ} (hq : 1 ≤ q) (hpq : q < p)
    {ε : ℚ} (hε : 0 < ε) :
    |((computeOptLinearConst d hd p q hq hpq ε hε : ℚ) : ℝ) -
      optLinearConst d ((p : ℝ) / (q : ℝ))| ≤ (ε : ℝ) := by
  have hp : 1 ≤ p := by omega
  have hα_gt1 : (1 : ℝ) < (p : ℝ) / (q : ℝ) := (one_lt_div (Nat.cast_pos.mpr hq)).mpr (by exact_mod_cast hpq)
  have hα_pos : (0 : ℝ) < (p : ℝ) / (q : ℝ) := by linarith
  set α : ℝ := (p : ℝ) / (q : ℝ)
  set r : ℚ := stage1UpperBound d hd p q hq hpq
  have ⟨hr_gt, hr_lt1⟩ := stage1UpperBound_spec hd hq hpq
  set δ : ℚ := 1 - r
  have hδ_pos_Q : 0 < δ := sub_pos.mpr (by exact_mod_cast hr_lt1)
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := Rat.cast_pos.mpr hδ_pos_Q
  have hδ_lt1 : (δ : ℝ) < 1 := by
    have hc_ge : (1 / 2 : ℝ) < optLinearConst d α :=
      lt_trans (cStar_gt_half hα_gt1) (thm_linear_gap hd hα_gt1).1.1
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    dsimp only [δ]; push_cast; linarith
  set D_rat : ℚ := (1 / δ) ^ d
  set V_rat : ℚ := (D_rat ^ p / δ) ^ q
  set T : ℚ := (d : ℚ) * (V_rat + 1)
  set L : ℚ := (D_rat ^ (2 * p) / δ) ^ q + 1
  have hD_ge1 : (1 : ℝ) ≤ (D_rat : ℝ) := by
    dsimp only [D_rat]; push_cast
    exact one_le_pow₀ ((one_le_div hδ_pos).mpr hδ_lt1.le)
  have hV_pos_Q : 0 < V_rat := pow_pos (div_pos (pow_pos (pow_pos (div_pos one_pos hδ_pos_Q) d) p) hδ_pos_Q) q
  have hV_pos_R : (0 : ℝ) < (V_rat : ℝ) := Rat.cast_pos.mpr hV_pos_Q
  have hT_pos : 0 < T := mul_pos (Nat.cast_pos.mpr hd) (by linarith)
  have hL_pos : 0 < L := by
    have : 0 < (D_rat ^ (2 * p) / δ) ^ q := pow_pos (div_pos (pow_pos (pow_pos (div_pos one_pos hδ_pos_Q) d) (2 * p)) hδ_pos_Q) q
    linarith
  set j : ℕ := stage3GridJ d T L p q ε
  have hj : 1 ≤ j := stage3GridJ_pos d T L p q ε
  set gs := gridList d T hT_pos j hj
  obtain ⟨_, ⟨f0, g0, hf0_fin, hg0_fin, hf0_cont, hg0_cont, _, _, _, _, hf0_rad, hg0_rad, hrat0⟩, _⟩ :=
    thm_linear_gap hd hα_gt1
  set S := renyiPower α f0 + renyiPower α g0
  have hS_pos : 0 < S := add_pos (renyiPower_pos α f0) (renyiPower_pos α g0)
  set σ : ℝ := (Real.sqrt S)⁻¹
  have hσ_pos : 0 < σ := inv_pos.mpr (Real.sqrt_pos.mpr hS_pos)
  let f := dilateDensity σ hσ_pos f0
  let g := dilateDensity σ hσ_pos g0
  have hf_fin : HasFiniteRenyiEntropy α f := hasFiniteRenyiEntropy_dilate σ hσ_pos hf0_fin
  have hg_fin : HasFiniteRenyiEntropy α g := hasFiniteRenyiEntropy_dilate σ hσ_pos hg0_fin
  have hf_cont : Continuous f.pdf := by
    dsimp only [f, dilateDensity]
    exact continuous_const.mul (hf0_cont.comp (by fun_prop))
  have hg_cont : Continuous g.pdf := by
    dsimp only [g, dilateDensity]
    exact continuous_const.mul (hg0_cont.comp (by fun_prop))
  have hf_rad : IsRadialNoninc f.pdf := fun x y hxy => by
    dsimp only [f, dilateDensity]
    refine mul_le_mul_of_nonneg_left (hf0_rad _ _ ?_) (by positivity)
    have hnd : ∀ z : Fin d → ℝ, euclidNorm (fun i => z i / σ) = σ⁻¹ * euclidNorm z := fun z => by
      unfold euclidNorm euclidNormSq
      have hsq : (∑ i : Fin d, (z i / σ) ^ 2) = (σ⁻¹) ^ 2 * ∑ i : Fin d, (z i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hσ_pos.le)]
    rw [hnd, hnd]; exact mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hσ_pos.le)
  have hg_rad : IsRadialNoninc g.pdf := fun x y hxy => by
    dsimp only [g, dilateDensity]
    refine mul_le_mul_of_nonneg_left (hg0_rad _ _ ?_) (by positivity)
    have hnd : ∀ z : Fin d → ℝ, euclidNorm (fun i => z i / σ) = σ⁻¹ * euclidNorm z := fun z => by
      unfold euclidNorm euclidNormSq
      have hsq : (∑ i : Fin d, (z i / σ) ^ 2) = (σ⁻¹) ^ 2 * ∑ i : Fin d, (z i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hσ_pos.le)]
    rw [hnd, hnd]; exact mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hσ_pos.le)
  have hnorm : renyiPower α f + renyiPower α g = 1 := by
    rw [renyiPower_dilate hd hα_gt1 σ hσ_pos hf0_fin, renyiPower_dilate hd hα_gt1 σ hσ_pos hg0_fin, ← mul_add]
    have hsq : σ ^ 2 = S⁻¹ := by dsimp only [σ]; rw [inv_pow, Real.sq_sqrt hS_pos.le]
    rw [hsq, inv_mul_cancel₀ hS_pos.ne']
  have hrat : repiRatio α 1 f g = optLinearConst d α := by
    rw [repiRatio_dilate hd hα_gt1 one_ne_zero σ hσ_pos hf0_fin hg0_fin, hrat0]
  have hmin : ∀ f' g' : Density d, HasFiniteRenyiEntropy α f' → HasFiniteRenyiEntropy α g' →
      repiRatio α 1 f g ≤ repiRatio α 1 f' g' := fun f' g' hf' hg' => by
    rw [hrat]
    refine csInf_le ⟨1 / 2, ?_⟩ ⟨f', g', hf', hg', rfl⟩
    rintro y ⟨u, v, hu, hv, rfl⟩
    exact repiRatio_one_ge_half hd hα_gt1 hu hv
  have hap := prop_apriori hd hα_gt1 hr_gt.le hr_lt1 hf_fin hg_fin hf_cont hg_cont hf_rad hg_rad hnorm hmin
  have hδ_eq : (1 : ℝ) - (r : ℝ) = (δ : ℝ) := by dsimp only [δ]; push_cast; rfl
  set k_ap := 2 * α / ((d : ℝ) * (α - 1))
  set D_ap := (1 - (r : ℝ)) ^ (-(1 / k_ap))
  set s_ap := max 1 (1 / (α - 1))
  have hD_le : D_ap ≤ (D_rat : ℝ) := by
    dsimp only [D_ap, D_rat]; rw [hδ_eq]; push_cast
    rw [Real.rpow_neg hδ_pos.le, ← Real.inv_rpow hδ_pos.le, ← one_div, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le ((one_le_div hδ_pos).mpr hδ_lt1.le) ?_
    have h1k : 1 / k_ap = (d : ℝ) * (α - 1) / (2 * α) := by dsimp only [k_ap]; rw [one_div_div]
    rw [h1k, div_le_iff₀ (by linarith)]
    have : (d : ℝ) * (α - 1) ≤ (d : ℝ) * (2 * α) := by nlinarith
    linarith
  have hs_le_q : s_ap ≤ (q : ℝ) := by
    refine max_le (by exact_mod_cast hq) ?_
    dsimp only [α]
    have hpmq : (1 : ℝ) ≤ (p : ℝ) - (q : ℝ) := by
      have : (q : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hpq
      linarith
    have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have heq : 1 / ((p : ℝ) / (q : ℝ) - 1) = (q : ℝ) / ((p : ℝ) - (q : ℝ)) := by field_simp [hq0.ne']
    rw [heq]; exact div_le_self hq0.le hpmq
  have hα_le_p : α ≤ (p : ℝ) := div_le_self (Nat.cast_nonneg p) (by exact_mod_cast hq)
  have hV_strict : (D_ap ^ (α - 1) / (1 - (r : ℝ))) ^ s_ap < ballVol d * (T : ℝ) ^ d := by
    have hD_ap_ge1 : 1 ≤ D_ap := hap.2.2.1.le
    have hbase_le : D_ap ^ (α - 1) / (1 - (r : ℝ)) ≤ (D_rat : ℝ) ^ p / (δ : ℝ) := by
      rw [hδ_eq]
      refine div_le_div_of_nonneg_right ?_ hδ_pos.le
      calc D_ap ^ (α - 1) ≤ (D_rat : ℝ) ^ (α - 1) := Real.rpow_le_rpow (by linarith) hD_le (by linarith)
        _ ≤ (D_rat : ℝ) ^ p := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hD_ge1 (by linarith)
    have hbase_ge1 : (1 : ℝ) ≤ (D_rat : ℝ) ^ p / (δ : ℝ) := by
      rw [one_le_div hδ_pos]; exact le_trans hδ_lt1.le (one_le_pow₀ hD_ge1)
    have hlhs_le : (D_ap ^ (α - 1) / (1 - (r : ℝ))) ^ s_ap ≤ (V_rat : ℝ) := by
      calc (D_ap ^ (α - 1) / (1 - (r : ℝ))) ^ s_ap
          ≤ ((D_rat : ℝ) ^ p / (δ : ℝ)) ^ s_ap :=
            Real.rpow_le_rpow (div_nonneg (by positivity) (by linarith)) hbase_le (le_trans zero_le_one (le_max_left _ _))
        _ ≤ ((D_rat : ℝ) ^ p / (δ : ℝ)) ^ q := by
            conv_rhs => rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le hbase_ge1 hs_le_q
        _ = (V_rat : ℝ) := by dsimp only [V_rat]; push_cast; rfl
    have hrhs_ge : (V_rat : ℝ) + 1 ≤ ballVol d * (T : ℝ) ^ d := by
      have hbv := two_div_d_pow_le_ballVol hd
      have hd0 : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
      have hmul : ((2 : ℝ) / (d : ℝ)) ^ d * (T : ℝ) ^ d = (2 * ((V_rat : ℝ) + 1)) ^ d := by
        rw [← mul_pow]; congr 1; dsimp only [T]; push_cast; field_simp [hd0]
      have h1 : (V_rat : ℝ) + 1 ≤ 2 * ((V_rat : ℝ) + 1) := by linarith
      have h2 : 2 * ((V_rat : ℝ) + 1) ≤ (2 * ((V_rat : ℝ) + 1)) ^ d :=
        le_self_pow₀ (by linarith) (by omega)
      calc (V_rat : ℝ) + 1 ≤ (2 * ((V_rat : ℝ) + 1)) ^ d := h1.trans h2
        _ = ((2 : ℝ) / (d : ℝ)) ^ d * (T : ℝ) ^ d := hmul.symm
        _ ≤ ballVol d * (T : ℝ) ^ d := mul_le_mul_of_nonneg_right hbv (pow_nonneg (Rat.cast_nonneg.mpr hT_pos.le) d)
    linarith
  have hL_strict : (D_ap ^ (2 * α) / (1 - (r : ℝ))) ^ (1 / (α - 1)) < (L : ℝ) := by
    have hD_ap_ge1 : 1 ≤ D_ap := hap.2.2.1.le
    have hbase_le : D_ap ^ (2 * α) / (1 - (r : ℝ)) ≤ (D_rat : ℝ) ^ (2 * p) / (δ : ℝ) := by
      rw [hδ_eq]
      refine div_le_div_of_nonneg_right ?_ hδ_pos.le
      calc D_ap ^ (2 * α) ≤ (D_rat : ℝ) ^ (2 * α) := Real.rpow_le_rpow (by linarith) hD_le (by positivity)
        _ ≤ (D_rat : ℝ) ^ (2 * p) := by
            rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hD_ge1 (by push_cast; linarith)
    have hbase_ge1 : (1 : ℝ) ≤ (D_rat : ℝ) ^ (2 * p) / (δ : ℝ) := by
      rw [one_le_div hδ_pos]; exact le_trans hδ_lt1.le (one_le_pow₀ hD_ge1)
    have hlhs_le : (D_ap ^ (2 * α) / (1 - (r : ℝ))) ^ (1 / (α - 1)) ≤ ((D_rat : ℝ) ^ (2 * p) / (δ : ℝ)) ^ q := by
      calc (D_ap ^ (2 * α) / (1 - (r : ℝ))) ^ (1 / (α - 1))
          ≤ ((D_rat : ℝ) ^ (2 * p) / (δ : ℝ)) ^ (1 / (α - 1)) :=
            Real.rpow_le_rpow (div_nonneg (by positivity) (by linarith)) hbase_le (by positivity)
        _ ≤ ((D_rat : ℝ) ^ (2 * p) / (δ : ℝ)) ^ q := by
            conv_rhs => rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le hbase_ge1 ((le_max_right 1 _).trans hs_le_q)
    dsimp only [L]; push_cast; linarith
  obtain ⟨hf_bdd, hg_bdd, hf_supp, hg_supp⟩ :=
    hap.2.2.2.2.2.2.2 (T : ℝ) (L : ℝ) (Rat.cast_pos.mpr hT_pos) (Rat.cast_pos.mpr hL_pos) hV_strict hL_strict
  obtain ⟨f_bar, g_bar, hfbar_mem, hgbar_mem, hbar_err⟩ :=
    stage3_grid_repi_approx hd hT_pos hL_pos hq hpq hε hf_fin hg_fin hf_cont hg_cont hf_rad hg_rad
      hnorm hrat hf_bdd hg_bdd hf_supp hg_supp
  have hupper : ((minEvalGrid gs p q (ε / 2) : ℚ) : ℝ) ≤ optLinearConst d α + (ε : ℝ) := by
    have hmin_le : ((minEvalGrid gs p q (ε / 2) : ℚ) : ℝ) ≤
        ((evalR1Step f_bar g_bar p q (ε / 2) : ℚ) : ℝ) := by
      exact_mod_cast minEvalGrid_le p q (ε / 2) hfbar_mem hgbar_mem
    have ⟨hRf, hNf⟩ := gridList_RN hT_pos hj hfbar_mem
    have ⟨hRg, hNg⟩ := gridList_RN hT_pos hj hgbar_mem
    have hev := evalR1Step_spec hd f_bar g_bar (hRf.trans hRg.symm) (hNf.trans hNg.symm) hq hpq (half_pos hε)
    have h1 := (abs_le.mp hev).2
    have h2 := (abs_le.mp hbar_err).2
    have hε2 : ((ε / 2 : ℚ) : ℝ) = (ε : ℝ) / 2 := by push_cast; rfl
    linarith
  have hlower : optLinearConst d α - (ε : ℝ) ≤ ((minEvalGrid gs p q (ε / 2) : ℚ) : ℝ) := by
    obtain ⟨fs, gs', hfs_mem, hgs_mem, hmin_eq⟩ := minEvalGrid_mem (gridList_ne_nil d hT_pos hj) p q (ε / 2)
    have ⟨hRf, hNf⟩ := gridList_RN hT_pos hj hfs_mem
    have ⟨hRg, hNg⟩ := gridList_RN hT_pos hj hgs_mem
    have hev := evalR1Step_spec hd fs gs' (hRf.trans hRg.symm) (hNf.trans hNg.symm) hq hpq (half_pos hε)
    have hcd_le : optLinearConst d α ≤ repiRatio α 1 fs.toDensity gs'.toDensity := by
      refine csInf_le ⟨1 / 2, ?_⟩ ⟨fs.toDensity, gs'.toDensity, fs.hasFiniteRenyiEntropy hα_pos, gs'.hasFiniteRenyiEntropy hα_pos, rfl⟩
      rintro y ⟨u, v, hu, hv, rfl⟩
      exact repiRatio_one_ge_half hd hα_gt1 hu hv
    have h1 := (abs_le.mp hev).1
    have hε2 : ((ε / 2 : ℚ) : ℝ) = (ε : ℝ) / 2 := by push_cast; rfl
    have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    rw [hmin_eq]; linarith
  have hcomp_eq : computeOptLinearConst d hd p q hq hpq ε hε = minEvalGrid gs p q (ε / 2) := rfl
  rw [hcomp_eq, abs_le]
  constructor <;> linarith

end InfoTheory.PaperProofs.RenyiEpiDimensionSharp

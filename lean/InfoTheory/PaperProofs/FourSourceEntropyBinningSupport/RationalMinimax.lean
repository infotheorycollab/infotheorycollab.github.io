import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.BinningClosure
import Mathlib.Data.Rat.Floor
import Lean.Util.CollectAxioms

/-!
Rational oracle evaluations for Theorem 1(f). On the output plane, the uniform-sign cases
use explicit entropy formulas and the mixed-sign case uses a strict mixed-sign query.
For two positive output weights and a negative input weight, the grid size uses the
product of the output alphabet sizes as an upper bound on its base-two logarithm.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-- Number of equal-width intervals used by the rational minimax grid. -/
def rationalMinimaxIntervals (d : ℕ) (a ε : ℚ) : ℕ :=
  ⌈(6 * (d : ℚ) * a / ε)⌉₊ + 1

/-- Rational grid search given approximate conditional entropies and an output-plane oracle. -/
def rationalMinimaxApprox (d : ℕ) (a ε : ℚ) (w : Fin 3 → ℚ) (j k : Fin 3)
    (Hj Hk : ℚ) (query : (Fin 3 → ℚ) → ℚ) : ℚ :=
  let N := rationalMinimaxIntervals d a ε
  Finset.univ.inf' Finset.univ_nonempty fun i : Fin (N + 1) =>
    let t : ℚ := (i.val : ℚ) * a / (N : ℚ)
    t * Hj + (a - t) * Hk + query (w - Pi.single j t - Pi.single k (a - t))

theorem log2_nat_le_self (d : ℕ) (hd : 0 < d) : log2 (d : ℝ) ≤ d := by
  have hpow : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.lt_two_pow_self.le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold log2
  apply (div_le_iff₀ hlog2).mpr
  simpa only [Real.log_pow] using Real.log_le_log (by exact_mod_cast hd) hpow

/-- Give each zero output weight a small positive rational weight. -/
def perturbZeroOutput (δ : ℚ) (w : Fin 3 → ℚ) : Fin 3 → ℚ :=
  fun j => if w j = 0 then δ else w j

/-- A mixed-sign output objective with a zero weight can be evaluated by one query to a strict
mixed-sign output objective. The perturbation uses only rational arithmetic and alphabet sizes. -/
theorem perturbZeroOutput_error {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ j, Fintype (Y j)] (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (w : Fin 3 → ℚ) {ε : ℚ} (hε : 0 < ε)
    (hpos : ∃ j, 0 < w j) (hneg : ∃ j, w j < 0) :
    let d := ∑ j : Fin 3, Fintype.card (Y j)
    let u := perturbZeroOutput (ε / (2 * (d : ℚ))) w
    (∀ j, u j ≠ 0) ∧ (∃ j, 0 < u j) ∧ (∃ j, u j < 0) ∧
      ∀ approx : ℚ,
        |(approx : ℝ) - kSourceSupport P (Fin.cases 0 fun j => (u j : ℝ))| ≤ (ε : ℝ) / 2 →
        |(approx : ℝ) - kSourceSupport P (Fin.cases 0 fun j => (w j : ℝ))| ≤ (ε : ℝ) := by
  intro d u
  obtain ⟨⟨_, ys⟩⟩ := probDist_nonempty P
  have hcard (j : Fin 3) : 0 < Fintype.card (Y j) := Fintype.card_pos_iff.mpr ⟨ys j⟩
  have hd : 0 < d := (hcard 0).trans_le (Finset.single_le_sum
    (fun j _ => Nat.zero_le (Fintype.card (Y j))) (Finset.mem_univ 0))
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  let δ : ℚ := ε / (2 * (d : ℚ))
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact div_pos hε (mul_pos (by norm_num) (by exact_mod_cast hd))
  have hδR : 0 < (δ : ℝ) := by exact_mod_cast hδ
  obtain ⟨j, hj⟩ := hpos
  obtain ⟨k, hk⟩ := hneg
  refine ⟨?_, ⟨j, by simpa [u, perturbZeroOutput, hj.ne'] using hj⟩,
    ⟨k, by simpa [u, perturbZeroOutput, hk.ne] using hk⟩, ?_⟩
  · intro i
    by_cases hi : w i = 0
    · simpa [u, perturbZeroOutput, hi, δ] using hδ.ne'
    · simpa [u, perturbZeroOutput, hi] using hi
  · intro approx happrox
    let W : Fin 4 → ℝ := Fin.cases 0 fun i => (w i : ℝ)
    let U : Fin 4 → ℝ := Fin.cases 0 fun i => (u i : ℝ)
    have hdot (v : Fin 4 → ℝ) (hv : v ∈ kSourceRegion P) :
        0 ≤ dot U v - dot W v ∧ dot U v - dot W v ≤ (ε : ℝ) / 2 := by
      have hsum : dot U v - dot W v = ∑ i : Fin 3, ((u i : ℝ) - (w i : ℝ)) * v i.succ := by
        simp only [dot, Fin.sum_univ_succ, W, U, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add,
          sub_mul, Finset.sum_sub_distrib]
      have hstep (i : Fin 3) :
          0 ≤ ((u i : ℝ) - (w i : ℝ)) * v i.succ ∧
            ((u i : ℝ) - (w i : ℝ)) * v i.succ ≤ (δ : ℝ) * Fintype.card (Y i) := by
        have hb := (kSourceRegion_universal_bounds P hv).2.1 i
        have hv0 := (condEntropy_nonneg _).trans hb.1
        haveI : Nonempty (Y i) := ⟨ys i⟩
        have hv1 : v i.succ ≤ (Fintype.card (Y i) : ℝ) :=
          hb.2.trans ((shannonEntropy_le_log2_card _).trans (log2_nat_le_self _ (hcard i)))
        by_cases hi : w i = 0
        · simpa [u, perturbZeroOutput, hi, δ, Rat.cast_div] using
            And.intro (mul_nonneg hδR.le hv0) (mul_le_mul_of_nonneg_left hv1 hδR.le)
        · simpa [u, perturbZeroOutput, hi] using
            (mul_nonneg hδR.le (Nat.cast_nonneg (α := ℝ) (Fintype.card (Y i))))
      rw [hsum]
      refine ⟨Finset.sum_nonneg fun i _ => (hstep i).1, ?_⟩
      calc ∑ i : Fin 3, ((u i : ℝ) - (w i : ℝ)) * v i.succ
          ≤ ∑ i : Fin 3, (δ : ℝ) * Fintype.card (Y i) := Finset.sum_le_sum fun i _ => (hstep i).2
        _ = (ε : ℝ) / 2 := by
          have hcastd : (∑ i : Fin 3, (Fintype.card (Y i) : ℝ)) = (d : ℝ) := by
            simp only [d, Nat.cast_sum]
          rw [← Finset.mul_sum, hcastd]
          simp only [δ, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
          field_simp [hdR.ne'] <;> ring
    obtain ⟨vW, hvW, hW⟩ := kSourceSupport_attained P W
    obtain ⟨vU, hvU, hU⟩ := kSourceSupport_attained P U
    have hleft : kSourceSupport P W ≤ kSourceSupport P U := by
      linarith [(hdot vW hvW).1, dot_le_kSourceSupport P U hvW]
    have hright : kSourceSupport P U - kSourceSupport P W ≤ (ε : ℝ) / 2 := by
      linarith [(hdot vU hvU).2, dot_le_kSourceSupport P W hvU]
    change |(approx : ℝ) - kSourceSupport P U| ≤ (ε : ℝ) / 2 at happrox
    change |(approx : ℝ) - kSourceSupport P W| ≤ (ε : ℝ)
    rw [abs_le] at happrox ⊢
    exact ⟨by linarith [happrox.1], by linarith [happrox.2]⟩

/-- Evaluate a rational direction on the zero input-weight plane. -/
def rationalOutputPlaneApprox (d : ℕ) (ε : ℚ) (w HY HYX : Fin 3 → ℚ)
    (query : (Fin 3 → ℚ) → ℚ) : ℚ :=
  if ∀ j : Fin 3, 0 ≤ w j then ∑ j, w j * HY j
  else if ∀ j : Fin 3, w j ≤ 0 then ∑ j, w j * HYX j
  else query (perturbZeroOutput (ε / (2 * (d : ℚ))) w)

/-- The entire output plane reduces to strict mixed-sign rational queries and entropies. -/
theorem rationalOutputPlaneApprox_error {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ j, Fintype (Y j)] (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    {ε : ℚ} (hε : 0 < ε) (w HY HYX : Fin 3 → ℚ) (query : (Fin 3 → ℚ) → ℚ)
    (hHY : ∀ j, |(w j : ℝ) * ((HY j : ℝ) - sourceHY P j)| ≤ (ε : ℝ) / 3)
    (hHYX : ∀ j, |(w j : ℝ) * ((HYX j : ℝ) - sourceHYGivenX P j)| ≤ (ε : ℝ) / 3)
    (hquery : ∀ u, (∀ j, u j ≠ 0) → (∃ j, 0 < u j) → (∃ j, u j < 0) →
        |(query u : ℝ) - kSourceSupport P (Fin.cases 0 fun j => (u j : ℝ))| ≤ (ε : ℝ) / 2) :
    |(rationalOutputPlaneApprox (∑ j : Fin 3, Fintype.card (Y j)) ε w HY HYX query : ℝ) -
      kSourceSupport P (Fin.cases 0 fun j => (w j : ℝ))| ≤ (ε : ℝ) := by
  have hsum (f : Fin 3 → ℚ) (g : Fin 3 → ℝ)
      (h : ∀ j, |(w j : ℝ) * ((f j : ℝ) - g j)| ≤ (ε : ℝ) / 3) :
      |((∑ j, w j * f j : ℚ) : ℝ) - ∑ j, (w j : ℝ) * g j| ≤ (ε : ℝ) := by
    push_cast
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    calc _ ≤ ∑ j : Fin 3, |(w j : ℝ) * ((f j : ℝ) - g j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin 3, (ε : ℝ) / 3 := Finset.sum_le_sum fun j _ => h j
      _ = (ε : ℝ) := by rw [Fin.sum_univ_three]; ring
  classical
  unfold rationalOutputPlaneApprox
  by_cases hpos : ∀ j, 0 ≤ w j
  · rw [if_pos hpos]
    let W : Fin 4 → ℝ := Fin.cases 0 fun j => (w j : ℝ)
    have hnonneg (j : Fin 3) : 0 ≤ W j.succ := by
      change 0 ≤ (w j : ℝ)
      exact_mod_cast hpos j
    have hempty : Finset.univ.filter (fun j : Fin 3 => W j.succ < 0) = ∅ := by
      ext j; simp [not_lt.mpr (hnonneg j)]
    have hsupport := kSourceSupport_large_pos_w0 P W (by rw [hempty, Finset.sum_empty]; exact le_rfl)
    change kSourceSupport P W = 0 * sourceHX P + ∑ j, (w j : ℝ) * sourceHY P j at hsupport
    rw [zero_mul, zero_add] at hsupport
    change |((∑ j, w j * HY j : ℚ) : ℝ) - kSourceSupport P W| ≤ (ε : ℝ)
    rw [hsupport]
    exact hsum HY (sourceHY P) hHY
  · rw [if_neg hpos]
    by_cases hneg : ∀ j, w j ≤ 0
    · rw [if_pos hneg]
      have hsupport := kSourceSupport_neg_w0_nonpos_out P (a₀ := 0) le_rfl
        (fun j => (w j : ℝ)) (fun j => by exact_mod_cast hneg j)
      rw [neg_zero] at hsupport
      rw [hsupport]
      exact hsum HYX (sourceHYGivenX P) hHYX
    · rw [if_neg hneg]
      obtain ⟨j, hj⟩ := not_forall.mp hneg
      obtain ⟨k, hk⟩ := not_forall.mp hpos
      obtain ⟨hne, hj', hk', herr⟩ :=
        perturbZeroOutput_error P w hε ⟨j, lt_of_not_ge hj⟩ ⟨k, lt_of_not_ge hk⟩
      exact herr _ (hquery _ hne hj' hk')

/-- Choose entropy and strict mixed-sign query tolerances for an output-plane direction. -/
def rationalOutputPlaneAt (d : ℕ) (ε : ℚ) (w : Fin 3 → ℚ)
    (HY HYX : Fin 3 → ℚ → ℚ) (query : (Fin 3 → ℚ) → ℚ → ℚ) : ℚ :=
  let τ := ε / (3 * (1 + ∑ j, |w j|))
  rationalOutputPlaneApprox d ε w (fun j => HY j τ) (fun j => HYX j τ) (fun u => query u (ε / 2))

/-- The output-plane algorithm attains the requested accuracy using entropy approximation and
    a strict mixed-sign support oracle at the explicitly chosen tolerances. -/
theorem rationalOutputPlaneAt_error {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ j, Fintype (Y j)] (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    {ε : ℚ} (hε : 0 < ε) (w : Fin 3 → ℚ) (HY HYX : Fin 3 → ℚ → ℚ)
    (query : (Fin 3 → ℚ) → ℚ → ℚ)
    (hHY : ∀ j t, 0 < t → |(HY j t : ℝ) - sourceHY P j| ≤ (t : ℝ))
    (hHYX : ∀ j t, 0 < t → |(HYX j t : ℝ) - sourceHYGivenX P j| ≤ (t : ℝ))
    (hquery : ∀ u t, 0 < t → (∀ j, u j ≠ 0) → (∃ j, 0 < u j) → (∃ j, u j < 0) →
        |(query u t : ℝ) - kSourceSupport P (Fin.cases 0 fun j => (u j : ℝ))| ≤ (t : ℝ)) :
    |(rationalOutputPlaneAt (∑ j : Fin 3, Fintype.card (Y j)) ε w HY HYX query : ℝ) -
      kSourceSupport P (Fin.cases 0 fun j => (w j : ℝ))| ≤ (ε : ℝ) := by
  let M : ℚ := 1 + ∑ j, |w j|
  let τ := ε / (3 * M)
  have hM : 0 < M := by
    dsimp [M]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ => abs_nonneg (w j)]
  have hτ : 0 < τ := div_pos hε (mul_pos (by norm_num) hM)
  have hweight (j : Fin 3) : |(w j : ℝ)| * (τ : ℝ) ≤ (ε : ℝ) / 3 := by
    have hwj : |w j| ≤ M :=
      (Finset.single_le_sum (fun k _ => abs_nonneg (w k)) (Finset.mem_univ j)).trans
        (by dsimp only [M]; linarith)
    have hbound : |w j| * τ ≤ ε / 3 := by
      refine (mul_le_mul_of_nonneg_right hwj hτ.le).trans ?_
      exact le_of_eq (by dsimp only [τ]; field_simp [hM.ne'] <;> ring)
    exact_mod_cast hbound
  unfold rationalOutputPlaneAt
  apply rationalOutputPlaneApprox_error P hε w
  · intro j
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hHY j τ hτ) (abs_nonneg _)).trans (hweight j)
  · intro j
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hHYX j τ hτ) (abs_nonneg _)).trans (hweight j)
  · intro u hne hp hn
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hquery u (ε / 2) (by positivity) hne hp hn

/-- Scores at the five explicit breakpoints for nonnegative output weights. -/
def rationalBreakpointScore (a HX : ℚ) (w HY HYX : Fin 3 → ℚ) (i : Fin 5) : ℚ := by
  let t : ℚ := Fin.cases 0 (fun k : Fin 4 => Fin.cases HX (fun j : Fin 3 => HY j - HYX j) k) i
  exact -a * t + ∑ j : Fin 3, w j * min (HY j) (HYX j + t)

/-- The all-nonnegative output case uses five rational scores and no output-plane queries. -/
theorem rationalNonnegOutputApprox_error {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ j, Fintype (Y j)] (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    {a HX ε : ℚ} (ha : 0 ≤ a) (hε : 0 < ε) (w HY HYX : Fin 3 → ℚ) (hw : ∀ j, 0 ≤ w j)
    (hHX : |(HX : ℝ) - sourceHX P| ≤ (ε : ℝ) / (1 + 2 * (a : ℝ) + 3 * ∑ j, (w j : ℝ)))
    (hHY : ∀ j, |(HY j : ℝ) - sourceHY P j| ≤ (ε : ℝ) / (1 + 2 * (a : ℝ) + 3 * ∑ k, (w k : ℝ)))
    (hHYX : ∀ j, |(HYX j : ℝ) - sourceHYGivenX P j| ≤ (ε : ℝ) / (1 + 2 * (a : ℝ) + 3 * ∑ k, (w k : ℝ))) :
    |((Finset.univ.sup' Finset.univ_nonempty (rationalBreakpointScore a HX w HY HYX) : ℚ) : ℝ) -
      kSourceSupport P (Fin.cases (-(a : ℝ)) fun j => (w j : ℝ))| ≤ (ε : ℝ) := by
  let W : Fin 4 → ℝ := Fin.cases (-(a : ℝ)) fun j => (w j : ℝ)
  let D : ℝ := 1 + 2 * (a : ℝ) + 3 * ∑ j, (w j : ℝ)
  let δ : ℝ := (ε : ℝ) / D
  let T : Fin 5 → ℝ := Fin.cases 0 (Fin.cases (sourceHX P) (sourceIXY P))
  let TQ : Fin 5 → ℚ := Fin.cases 0 (Fin.cases HX fun j => HY j - HYX j)
  let score (t : ℝ) := -(a : ℝ) * t + ∑ j : Fin 3, (w j : ℝ) * min (sourceHY P j) (sourceHYGivenX P j + t)
  have haR : 0 ≤ (a : ℝ) := by exact_mod_cast ha
  have hwR (j : Fin 3) : 0 ≤ (w j : ℝ) := by exact_mod_cast hw j
  have hεR : 0 < (ε : ℝ) := by exact_mod_cast hε
  have hD : 0 < D := by
    dsimp only [D]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ => hwR j]
  have hδ : 0 ≤ δ := div_nonneg hεR.le hD.le
  have hδD : D * δ = (ε : ℝ) := by dsimp only [δ]; field_simp [hD.ne'] <;> ring
  have hXnn : 0 ≤ sourceHX P := shannonEntropy_nonneg _
  have hmi (j : Fin 3) : sourceIXY P j = sourceHY P j - sourceHYGivenX P j := by
    unfold sourceIXY sourceHY sourceHYGivenX
    rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond', InfoTheory.Bridge.map_comp_eq]
    have hproj : (P.map (fun t => (t.2 j, t.1))).fst = P.map (fun t => t.2 j) := by
      rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
    change shannonEntropy (P.map (fun t => (t.2 j, t.1))).fst - _ = _
    rw [hproj]
    rfl
  have hT (i : Fin 5) : 0 ≤ T i ∧ T i ≤ sourceHX P := by
    refine Fin.cases ⟨le_rfl, hXnn⟩ (Fin.cases ⟨hXnn, le_rfl⟩ ?_) i
    intro j
    change 0 ≤ sourceIXY P j ∧ sourceIXY P j ≤ sourceHX P
    unfold sourceIXY
    refine ⟨InfoTheory.Bridge.mutualInfo_nonneg _, ?_⟩
    have hproj : (P.map (fun t => (t.1, t.2 j))).fst = P.fst := by
      rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq, fst_eq_map]; rfl
    rw [mutualInfo_eq_shannon_sub_cond', hproj]
    exact sub_le_self _ (condEntropy_nonneg _)
  have hTQ (i : Fin 5) : |(TQ i : ℝ) - T i| ≤ 2 * δ := by
    refine Fin.cases ?_ (Fin.cases ?_ ?_) i
    · change |((0 : ℚ) : ℝ) - 0| ≤ 2 * δ
      simpa only [Rat.cast_zero, sub_zero, abs_zero] using mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hδ
    · change |(HX : ℝ) - sourceHX P| ≤ 2 * δ
      exact hHX.trans (by linarith)
    · intro j
      change |((HY j - HYX j : ℚ) : ℝ) - sourceIXY P j| ≤ 2 * δ
      rw [Rat.cast_sub, hmi]
      have h : (HY j : ℝ) - (HYX j : ℝ) - (sourceHY P j - sourceHYGivenX P j) =
          ((HY j : ℝ) - sourceHY P j) + -((HYX j : ℝ) - sourceHYGivenX P j) := by ring
      rw [h]
      exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [hHY j, hHYX j])
  have hscores (i : Fin 5) : |(rationalBreakpointScore a HX w HY HYX i : ℝ) - score (T i)| ≤ (ε : ℝ) := by
    change |((-(a : ℚ) * TQ i + ∑ j : Fin 3, w j * min (HY j) (HYX j + TQ i) : ℚ) : ℝ) - score (T i)| ≤ _
    simp only [Rat.cast_add, Rat.cast_neg, Rat.cast_mul, Rat.cast_sum, Rat.cast_min, score]
    have hmin (j : Fin 3) :
        |min (HY j : ℝ) ((HYX j : ℝ) + (TQ i : ℝ)) - min (sourceHY P j) (sourceHYGivenX P j + T i)| ≤ 3 * δ := by
      refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by linarith [hHY j]) ?_)
      rw [add_sub_add_comm]
      exact (abs_add_le _ _).trans (by linarith [hHYX j, hTQ i])
    have hfirst : |-(a : ℝ) * (TQ i : ℝ) - -(a : ℝ) * T i| ≤ 2 * (a : ℝ) * δ := by
      rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg haR]
      nlinarith [mul_le_mul_of_nonneg_left (hTQ i) haR]
    have hsum : |(∑ j : Fin 3, (w j : ℝ) * min (HY j : ℝ) ((HYX j : ℝ) + (TQ i : ℝ))) -
        ∑ j : Fin 3, (w j : ℝ) * min (sourceHY P j) (sourceHYGivenX P j + T i)| ≤
        3 * (∑ j : Fin 3, (w j : ℝ)) * δ := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [← mul_sub]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ j : Fin 3, (w j : ℝ) * (3 * δ) := Finset.sum_le_sum fun j _ => by
            rw [abs_mul, abs_of_nonneg (hwR j)]
            exact mul_le_mul_of_nonneg_left (hmin j) (hwR j)
        _ = _ := by rw [← Finset.sum_mul]; ring
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (by dsimp only [D] at hδD; nlinarith)
  obtain ⟨hboundary, hopt⟩ := kSourceSupport_nonneg_out P
  obtain ⟨t, ht, _, _, hs⟩ := hopt W hwR
  have hsupp (i : Fin 5) : score (T i) ≤ kSourceSupport P W := by
    have hmem := (hboundary (T i) (hT i).1 (hT i).2).1
    have hle := dot_le_kSourceSupport P W hmem
    simpa [score, dot, Fin.sum_univ_succ, W] using hle
  have harg : ∃ i : Fin 5, T i = t := by
    rcases ht with ht0 | htX | ⟨j, hj⟩
    · exact ⟨0, ht0.symm⟩
    · exact ⟨(0 : Fin 4).succ, htX.symm⟩
    · exact ⟨j.succ.succ, hj.symm⟩
  obtain ⟨i, hi⟩ := harg
  have heq : kSourceSupport P W = score (T i) := by rw [hi]; exact hs
  rw [Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty (fun q : ℚ => (q : ℝ)) Rat.cast_max]
  change |Finset.univ.sup' Finset.univ_nonempty (fun i => (rationalBreakpointScore a HX w HY HYX i : ℝ)) -
    kSourceSupport P W| ≤ (ε : ℝ)
  rw [abs_le]
  constructor
  · have hle := Finset.le_sup' (fun i => (rationalBreakpointScore a HX w HY HYX i : ℝ)) (Finset.mem_univ i)
    linarith [(abs_le.mp (hscores i)).1]
  · have hbound : Finset.univ.sup' Finset.univ_nonempty (fun i => (rationalBreakpointScore a HX w HY HYX i : ℝ)) ≤
        kSourceSupport P W + (ε : ℝ) := by
      rw [Finset.sup'_le_iff]
      intro i _
      linarith [(abs_le.mp (hscores i)).2, hsupp i]
    linarith

/-- One positive output weight requires one rational query on the output plane. -/
theorem rationalSingletonApprox_error {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ i, Fintype (Y i)] (P : ProbDist (X × (∀ i : Fin 3, Y i)))
    {a ε : ℚ} (ha : 0 < a) (w : Fin 3 → ℚ) (j : Fin 3) (hj : 0 < w j)
    (hother : ∀ i, i ≠ j → w i ≤ 0) (Hj : ℚ)
    (hHj : |(Hj : ℝ) - sourceHYGivenX P j| ≤ (ε : ℝ) / (2 * (a : ℝ)))
    (q : ℚ)
    (hq : |(q : ℝ) - kSourceSupport P (Fin.cases 0 fun i => ((w - Pi.single j a : Fin 3 → ℚ) i : ℝ))| ≤ (ε : ℝ) / 2) :
    |((a * Hj + q : ℚ) : ℝ) - kSourceSupport P (Fin.cases (-(a : ℝ)) fun i => (w i : ℝ))| ≤ (ε : ℝ) := by
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hpos : 0 < (w j : ℝ) := by exact_mod_cast hj
  have hotherR (i : Fin 3) (hi : i ≠ j) : (w i : ℝ) ≤ 0 := by exact_mod_cast hother i hi
  have haffine : (fun i => ((w - Pi.single j a : Fin 3 → ℚ) i : ℝ)) =
      (fun i => (w i : ℝ)) - Pi.single j (a : ℝ) := by
    funext i
    simp only [Pi.sub_apply, Rat.cast_sub]
    by_cases hi : i = j <;> simp [Pi.single_apply, hi]
  have h := kSourceSupport_neg_w0_singleton P haR (fun i => (w i : ℝ)) j hpos hotherR
  rw [haffine] at hq
  rw [Rat.cast_add, Rat.cast_mul, h, add_sub_add_comm, ← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg haR.le]
  refine (add_le_add (mul_le_mul_of_nonneg_left hHj haR.le) hq).trans ?_
  exact le_of_eq (by field_simp [haR.ne'] <;> ring)

/-- With two positive output weights, the rational grid approximates the support to accuracy
`ε` using finitely many rational queries at zero input weight. The entropy inputs only need
accuracy `ε / (6a)` and the oracle only needs accuracy `ε / 6`. -/
theorem rationalMinimaxApprox_error {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ i, Fintype (Y i)] (P : ProbDist (X × (∀ i : Fin 3, Y i)))
    {a ε : ℚ} (ha : 0 < a) (hε : 0 < ε) (w : Fin 3 → ℚ) (j k : Fin 3) (hjk : j ≠ k)
    (hpositives : Finset.univ.filter (fun i : Fin 3 => 0 < (w i : ℝ)) = {j, k})
    (Hj Hk : ℚ)
    (hj : |(Hj : ℝ) - sourceHYGivenX P j| ≤ (ε : ℝ) / (6 * (a : ℝ)))
    (hk : |(Hk : ℝ) - sourceHYGivenX P k| ≤ (ε : ℝ) / (6 * (a : ℝ)))
    (query : (Fin 3 → ℚ) → ℚ)
    (hq : ∀ u, |(query u : ℝ) - kSourceSupport P (Fin.cases 0 fun i => (u i : ℝ))| ≤ (ε : ℝ) / 6) :
    |(rationalMinimaxApprox (Fintype.card (Y j) * Fintype.card (Y k)) a ε w j k Hj Hk query : ℝ) -
      kSourceSupport P (Fin.cases (-(a : ℝ)) fun i => (w i : ℝ))| ≤ (ε : ℝ) := by
  let d := Fintype.card (Y j) * Fintype.card (Y k)
  let N := rationalMinimaxIntervals d a ε
  let tQ (i : Fin (N + 1)) : ℚ := (i.val : ℚ) * a / (N : ℚ)
  let tR (i : Fin (N + 1)) : ℝ := (i.val : ℝ) * (a : ℝ) / (N : ℝ)
  let u (i : Fin (N + 1)) : Fin 3 → ℚ := w - Pi.single j (tQ i) - Pi.single k (a - tQ i)
  let ghat (i : Fin (N + 1)) : ℚ := tQ i * Hj + (a - tQ i) * Hk + query (u i)
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hεR : 0 < (ε : ℝ) := by exact_mod_cast hε
  have hN : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hd : 0 < d := by
    obtain ⟨⟨_, ys⟩⟩ := probDist_nonempty P
    exact Nat.mul_pos (Fintype.card_pos_iff.mpr ⟨ys j⟩) (Fintype.card_pos_iff.mpr ⟨ys k⟩)
  have hNscale : 6 * (d : ℝ) * (a : ℝ) / (ε : ℝ) ≤ (N : ℝ) := by
    have hh : (6 * d * a / ε : ℚ) ≤ (N : ℚ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
    exact_mod_cast hh
  have hgrid : (a : ℝ) * (2 * log2 ((Fintype.card (Y j) : ℝ) * Fintype.card (Y k))) /
      (N : ℝ) ≤ (ε : ℝ) / 3 := by
    have hlog : log2 ((Fintype.card (Y j) : ℝ) * Fintype.card (Y k)) ≤ (d : ℝ) := by
      simpa only [d, Nat.cast_mul] using log2_nat_le_self d hd
    rw [div_le_iff₀ hNR]
    have hscale := (div_le_iff₀ hεR).mp hNscale
    nlinarith [mul_le_mul_of_nonneg_left hlog haR.le]
  have hcastt (i : Fin (N + 1)) : (tQ i : ℝ) = tR i := by
    simp only [tQ, tR, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast]
  have hcastu (i : Fin (N + 1)) :
      (fun k' => (u i k' : ℝ)) = (fun k' => (w k' : ℝ)) - Pi.single j (tR i) - Pi.single k ((a : ℝ) - tR i) := by
    funext k'
    have single_cast (l : Fin 3) (x : ℚ) : ((Pi.single l x : Fin 3 → ℚ) k' : ℝ) =
        (Pi.single l (x : ℝ) : Fin 3 → ℝ) k' := by
      by_cases h : k' = l <;> simp [Pi.single_apply, h]
    simp only [u, Pi.sub_apply, Rat.cast_sub, single_cast, hcastt]
  have hadd (i : Fin (N + 1)) :
      |(ghat i : ℝ) - (tR i * sourceHYGivenX P j + ((a : ℝ) - tR i) * sourceHYGivenX P k +
        kSourceSupport P (Fin.cases 0 ((fun k' => (w k' : ℝ)) - Pi.single j (tR i) -
          Pi.single k ((a : ℝ) - tR i))))| ≤ (ε : ℝ) / 3 := by
    have ht0 : 0 ≤ tR i := by dsimp [tR]; positivity
    have hta : tR i ≤ (a : ℝ) := by
      dsimp [tR]; rw [div_le_iff₀ hNR]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt) haR.le).trans_eq (mul_comm _ _)
    have h1 := mul_le_mul_of_nonneg_left hj ht0
    have h2 := mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr hta)
    have h3 := hq (u i)
    rw [hcastu] at h3
    simp only [ghat, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, hcastt]
    have heq : ∀ (x y p A B S : ℝ),
        tR i * x + ((a : ℝ) - tR i) * y + p - (tR i * A + ((a : ℝ) - tR i) * B + S) =
        (tR i * (x - A) + ((a : ℝ) - tR i) * (y - B)) + (p - S) := by intros; ring
    rw [heq]
    have hEntropy : |tR i * ((Hj : ℝ) - sourceHYGivenX P j) +
        ((a : ℝ) - tR i) * ((Hk : ℝ) - sourceHYGivenX P k)| ≤
        tR i * ((ε : ℝ) / (6 * (a : ℝ))) + ((a : ℝ) - tR i) * ((ε : ℝ) / (6 * (a : ℝ))) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr hta)]
      exact add_le_add h1 h2
    refine (abs_add_le _ _).trans ((add_le_add hEntropy h3).trans ?_)
    exact le_of_eq (by field_simp [haR.ne'] <;> ring)
  have hs := (kSourceSupport_neg_w0_grid_approx P haR (fun i => (w i : ℝ)) j k hjk hpositives).2.2
    (ε : ℝ) hεR N hN hgrid (fun i => (ghat i : ℝ)) hadd
  change |((Finset.univ.inf' Finset.univ_nonempty ghat : ℚ) : ℝ) - _| ≤ (ε : ℝ)
  rw [Finset.apply_inf'_eq_inf'_comp Finset.univ_nonempty (fun q : ℚ => (q : ℝ)) Rat.cast_min]
  exact hs

/-- The negative-input half-plane evaluator of Theorem 1(f), for input weight `-a`. -/
def rationalNonpositiveInputAt (sizes : Fin 3 → ℕ) (a ε : ℚ) (w : Fin 3 → ℚ)
    (HX : ℚ → ℚ) (HY HYX : Fin 3 → ℚ → ℚ) (query : (Fin 3 → ℚ) → ℚ → ℚ) : ℚ :=
  let outputAt := fun t u => rationalOutputPlaneAt (∑ j, sizes j) t u HY HYX query
  if a = 0 ∨ ∀ j, w j ≤ 0 then outputAt ε w
  else if ∀ j, 0 ≤ w j then
    let τ := ε / (1 + 2 * a + 3 * ∑ j, w j)
    Finset.univ.sup' Finset.univ_nonempty (rationalBreakpointScore a (HX τ) w (fun j => HY j τ) (fun j => HYX j τ))
  else
    let S := Finset.univ.filter fun j : Fin 3 => 0 < w j
    if hS : S.Nonempty then
      let j := S.min' hS
      let rest := S.erase j
      if hrest : rest.Nonempty then
        let k := rest.min' hrest
        let τ := ε / (6 * a)
        rationalMinimaxApprox (sizes j * sizes k) a ε w j k (HYX j τ) (HYX k τ) (outputAt (ε / 6))
      else a * HYX j (ε / (2 * a)) + outputAt (ε / 2) (w - Pi.single j a)
    else 0

set_option maxHeartbeats 600000 in
/-- Rational support evaluation on `w₀ ≤ 0` reduces to entropy evaluation and strict
    mixed-sign output-plane queries, with a uniform effective choice of tolerances. -/
theorem rationalNonpositiveInputAt_error {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ j, Fintype (Y j)] (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    {a ε : ℚ} (ha : 0 ≤ a) (hε : 0 < ε) (w : Fin 3 → ℚ)
    (HX : ℚ → ℚ) (HY HYX : Fin 3 → ℚ → ℚ) (query : (Fin 3 → ℚ) → ℚ → ℚ)
    (hHX : ∀ t, 0 < t → |(HX t : ℝ) - sourceHX P| ≤ (t : ℝ))
    (hHY : ∀ j t, 0 < t → |(HY j t : ℝ) - sourceHY P j| ≤ (t : ℝ))
    (hHYX : ∀ j t, 0 < t → |(HYX j t : ℝ) - sourceHYGivenX P j| ≤ (t : ℝ))
    (hquery : ∀ u t, 0 < t → (∀ j, u j ≠ 0) → (∃ j, 0 < u j) → (∃ j, u j < 0) →
        |(query u t : ℝ) - kSourceSupport P (Fin.cases 0 fun j => (u j : ℝ))| ≤ (t : ℝ)) :
    |(rationalNonpositiveInputAt (fun j => Fintype.card (Y j)) a ε w HX HY HYX query : ℝ) -
      kSourceSupport P (Fin.cases (-(a : ℝ)) fun j => (w j : ℝ))| ≤ (ε : ℝ) := by
  let outputAt := fun t u => rationalOutputPlaneAt (∑ j, Fintype.card (Y j)) t u HY HYX query
  have houtput {t : ℚ} (ht : 0 < t) (u : Fin 3 → ℚ) :
      |(outputAt t u : ℝ) - kSourceSupport P (Fin.cases 0 fun j => (u j : ℝ))| ≤ (t : ℝ) :=
    rationalOutputPlaneAt_error P ht u HY HYX query hHY hHYX hquery
  classical
  unfold rationalNonpositiveInputAt
  by_cases hwzero : a = 0 ∨ ∀ j, w j ≤ 0
  · rw [if_pos hwzero]
    rcases hwzero with rfl | hneg
    · simpa only [Rat.cast_zero, neg_zero] using houtput hε w
    · have hnegR : ∀ j, (w j : ℝ) ≤ 0 := fun j => by exact_mod_cast hneg j
      have haR : 0 ≤ (a : ℝ) := by exact_mod_cast ha
      have h0 := kSourceSupport_neg_w0_nonpos_out P (a₀ := 0) le_rfl (fun j => (w j : ℝ)) hnegR
      rw [neg_zero] at h0
      rw [kSourceSupport_neg_w0_nonpos_out P haR (fun j => (w j : ℝ)) hnegR, ← h0]
      exact houtput hε w
  rw [if_neg hwzero]
  have ha' : 0 < a := lt_of_le_of_ne ha (fun h => hwzero (Or.inl h.symm))
  by_cases hnonneg : ∀ j, 0 ≤ w j
  · rw [if_pos hnonneg]
    let τ := ε / (1 + 2 * a + 3 * ∑ j, w j)
    have hτ : 0 < τ := by
      dsimp only [τ]
      exact div_pos hε (by linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ => hnonneg j])
    have hcast : (τ : ℝ) = (ε : ℝ) / (1 + 2 * (a : ℝ) + 3 * ∑ j, (w j : ℝ)) := by
      simp only [τ, Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one, Rat.cast_sum]
    refine rationalNonnegOutputApprox_error P ha hε w (fun j => HY j τ) (fun j => HYX j τ) hnonneg ?_ ?_ ?_
    · simpa only [hcast] using hHX τ hτ
    · intro j; simpa only [hcast] using hHY j τ hτ
    · intro j; simpa only [hcast] using hHYX j τ hτ
  rw [if_neg hnonneg]
  let S := Finset.univ.filter fun j : Fin 3 => 0 < w j
  obtain ⟨p, hp⟩ := not_forall.mp (fun h => hwzero (Or.inr h))
  have hS : S.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, lt_of_not_ge hp⟩⟩
  rw [dif_pos hS]
  let j := S.min' hS
  let rest := S.erase j
  have hjS : j ∈ S := Finset.min'_mem S hS
  have hj : 0 < w j := (Finset.mem_filter.mp hjS).2
  by_cases hrest : rest.Nonempty
  · rw [dif_pos hrest]
    let k := rest.min' hrest
    have hkRest : k ∈ rest := Finset.min'_mem rest hrest
    obtain ⟨hkj, hkS⟩ := Finset.mem_erase.mp hkRest
    obtain ⟨n, hn⟩ := not_forall.mp hnonneg
    have hnS : n ∉ S := fun h => hn ((Finset.mem_filter.mp h).2.le)
    have hcard : S.card ≤ 2 := by
      have hne : S ≠ Finset.univ := fun h => hnS (by rw [h]; exact Finset.mem_univ n)
      have hproper : S ⊂ Finset.univ := (Finset.ssubset_iff_subset_ne).mpr ⟨Finset.subset_univ _, hne⟩
      have hlt : S.card < 3 := by simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hproper
      omega
    have hpair : S = {j, k} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ (hcard.trans_eq (Finset.card_pair_eq_two_iff.mpr hkj.symm).symm)
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption
    have hposR : Finset.univ.filter (fun i : Fin 3 => 0 < (w i : ℝ)) = {j, k} := by
      rw [← hpair]
      ext i
      simp [S, Rat.cast_pos]
    let τ := ε / (6 * a)
    have hτ : 0 < τ := by dsimp only [τ]; positivity
    have hcast : (τ : ℝ) = (ε : ℝ) / (6 * (a : ℝ)) := by
      simp only [τ, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat]
    refine rationalMinimaxApprox_error P ha' hε w j k hkj.symm hposR
      (HYX j τ) (HYX k τ) ?_ ?_ (outputAt (ε / 6)) ?_
    · simpa only [hcast] using hHYX j τ hτ
    · simpa only [hcast] using hHYX k τ hτ
    · intro u
      simpa only [Rat.cast_div, Rat.cast_ofNat] using houtput (t := ε / 6) (by positivity) u
  · rw [dif_neg hrest]
    have hother (i : Fin 3) (hi : i ≠ j) : w i ≤ 0 := by
      by_contra! hw
      exact hrest ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hw⟩⟩⟩
    let τ := ε / (2 * a)
    have hτ : 0 < τ := by dsimp only [τ]; positivity
    have hcast : (τ : ℝ) = (ε : ℝ) / (2 * (a : ℝ)) := by
      simp only [τ, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat]
    let u : Fin 3 → ℚ := w - Pi.single j a
    have hHj : |(HYX j τ : ℝ) - sourceHYGivenX P j| ≤ (ε : ℝ) / (2 * (a : ℝ)) := by
      simpa only [hcast] using hHYX j τ hτ
    have hq : |(outputAt (ε / 2) u : ℝ) - kSourceSupport P (Fin.cases 0 fun i => (u i : ℝ))| ≤
        (ε : ℝ) / 2 := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using houtput (t := ε / 2) (by positivity) u
    change |((a * HYX j τ + outputAt (ε / 2) u : ℚ) : ℝ) -
      kSourceSupport P (Fin.cases (-(a : ℝ)) fun i => (w i : ℝ))| ≤ (ε : ℝ)
    exact rationalSingletonApprox_error P (a := a) (ε := ε) ha' w j hj hother (HYX j τ) hHj
      (outputAt (ε / 2) u) hq

open Lean in
run_cmd do
  for decl in [``perturbZeroOutput_error, ``rationalOutputPlaneApprox_error,
      ``rationalNonnegOutputApprox_error, ``rationalSingletonApprox_error,
      ``rationalMinimaxApprox_error, ``rationalOutputPlaneAt_error,
      ``rationalNonpositiveInputAt_error] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FourSourceEntropyBinning
